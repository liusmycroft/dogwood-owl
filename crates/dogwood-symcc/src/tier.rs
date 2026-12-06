use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use cedar_policy_symcc::term::Term;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, Condition, ConditionKind, Term as TemporalTerm, Type as TemporalType,
    WithinSpec,
};
use serde::{Deserialize, Serialize};

use crate::bundle::{CompiledDogwoodBundle, ExecutableTemporalLeaf};
use crate::config::{
    AnalysisConfig, ClockDiscipline, DecisionMode, EngineMode, MirrorMode, QueryDomain,
    RequestEnvSummary, Result,
};
use crate::witness::{DecisionKind, DeploymentSchedule, ProviderModelTier, TraceWitness};

/// 统一四级可判定性层级（对应数学规范 §2.1）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TierLevel {
    /// 零历史单点代数特化（$\tau = \emptyset$）。
    Tier0ZeroHistory,
    /// 自由叶位 + Provider 上界 + 全域必要引理的保守过近似。
    Tier1AbstractOver,
    /// 带完备证书的扁平重数、命题自动机或时钟密度完备片段。
    Tier2ExactDecidable,
    /// 最多 $K$ 个历史槽的有界逐事件编码与 CEGAR 精化。
    Tier3BoundedK(usize),
}

/// Tier-2 完备性依据分类。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DecidableFragment {
    /// 扁平单点重数聚合片段（定理 4）。
    FlatMultiplicity,
    /// 有限命题时序自动机片段。
    PropositionalAutomaton,
    /// 地平线裁剪 + 录入密度完备界（定理 2）。
    HorizonDensityBounded { complete_k: usize },
}

/// Tier-2 惰性重数槽加宽计划（落实 M-2：$1 \to d \to J$）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiplicitySlotSchedule {
    /// 贡献向量维度 $d$（含常数 1 分量、桶容量位、局部计数与求和分量）。
    pub dimension_d: usize,
    /// 收缩后的贡献幅值上界 $\Delta \ge 1$。
    pub delta_bound: u64,
    /// 有符号 Carathéodory 理论满槽界 $J = 2d\lceil\log_2(4d\Delta)\rceil$。
    pub full_slots_j: usize,
    /// 惰性加宽阶梯，按序执行并在提前产出 SAT 时终止。
    pub stages: Vec<usize>,
}

impl MultiplicitySlotSchedule {
    /// 根据维数 $d$ 与幅值上界 $\Delta$ 计算理论槽界 $J$ 并构造 $1 \to d \to J$ 加宽序列。
    pub fn build(dimension_d: usize, delta_bound: u64, lazy: bool) -> Self {
        let d = dimension_d.max(1);
        let delta = delta_bound.max(1);
        let product = (4u128)
            .saturating_mul(d as u128)
            .saturating_mul(delta as u128);
        let ceil_log2 = if product <= 1 {
            1usize
        } else {
            (128 - (product - 1).leading_zeros()) as usize
        };
        let full_slots_j = 2usize.saturating_mul(d).saturating_mul(ceil_log2);
        let stages = if lazy {
            let mut s = vec![1usize];
            if d > 1 && d < full_slots_j {
                s.push(d);
            }
            if full_slots_j > 1 {
                s.push(full_slots_j);
            }
            s
        } else {
            vec![full_slots_j]
        };
        Self {
            dimension_d: d,
            delta_bound: delta,
            full_slots_j,
            stages,
        }
    }

    /// 对纯存在/计数片段收紧无界满槽上界至 $\min(J, |\text{buckets}| \cdot 2^q)$（数学规范 §2.3）。
    pub fn tighten_for_exists_count(mut self, bucket_count: usize, feature_count: usize) -> Self {
        if feature_count <= 10 {
            let cap = bucket_count.saturating_mul(1usize << feature_count).max(1);
            if cap < self.full_slots_j {
                self.full_slots_j = cap;
                self.stages.retain(|&s| s <= cap);
                if self.stages.last().copied() != Some(cap) {
                    self.stages.push(cap);
                }
            }
        }
        self
    }
}

/// 未饱和无符号数学年龄区间 $[min\_age, max\_age] \subseteq [0, 2^{64}-1]$（落实 m-3）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct BucketAgeRange {
    pub min_age: u64,
    pub max_age: u64,
}

impl BucketAgeRange {
    /// 在当前时间戳 $s_n$ 与时钟纪律下计算非负年龄区间内落入合法范围的可用 tick 数。
    pub fn available_ticks(&self, current_ts: i64, clock: ClockDiscipline) -> u128 {
        let max_valid_age = (current_ts as i128 - i64::MIN as i128) as u64;
        let min_valid_age = match clock {
            ClockDiscipline::StrictTicks => 1u64,
            ClockDiscipline::Nondecreasing | ClockDiscipline::Arrival => 0u64,
        };
        let lo = self.min_age.max(min_valid_age);
        let hi = self.max_age.min(max_valid_age);
        if lo > hi {
            0
        } else {
            (hi as u128) - (lo as u128) + 1
        }
    }

    /// 计算 `Arrival` 模式下未来时间戳区间 $(s_n, \mathrm{i64::MAX}]$ 的可用 tick 数（落实 m-1）。
    pub fn future_ticks_for_arrival(current_ts: i64) -> u128 {
        (i64::MAX as i128 - current_ts as i128) as u128
    }

    /// 计算该桶在时钟纪律与单 tick 录入密度上限 `density_per_tick`（$d_0$）下可容纳的最大历史事件数（落实 m-1）。
    pub fn max_history_capacity(
        &self,
        current_ts: i64,
        clock: ClockDiscipline,
        density_per_tick: Option<u64>,
    ) -> Option<u128> {
        let ticks = self.available_ticks(current_ts, clock);
        if ticks == 0 {
            return Some(0);
        }
        let effective_d0 = match clock {
            ClockDiscipline::StrictTicks => Some(density_per_tick.map_or(1, |d| d.min(1))),
            ClockDiscipline::Nondecreasing | ClockDiscipline::Arrival => density_per_tick,
        };
        let d0 = effective_d0?;
        let gross = ticks.saturating_mul(d0 as u128);
        let includes_current_tick =
            clock != ClockDiscipline::StrictTicks && self.min_age == 0;
        let net = if includes_current_tick {
            gross.saturating_sub(1)
        } else {
            gross
        };
        Some(net)
    }
}

/// 四级分类产物证书。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TierCertificate {
    pub tier: TierLevel,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fragment: Option<DecidableFragment>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub horizon_secs: Option<u128>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub density_cap: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slot_schedule: Option<MultiplicitySlotSchedule>,
    pub notes: Vec<String>,
}

/// 证明结论的有效域声明（对应数学规范 §2.1 `ProofScope`）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofScope {
    pub domain: QueryDomain,
    pub clock: ClockDiscipline,
    pub mirror: MirrorMode,
    pub decision_mode: DecisionMode,
    pub engine_mode: EngineMode,
    pub provider_tier: ProviderModelTier,
    pub tier_used: TierLevel,
    /// `None` 表示全域无界证明；`Some(k)` 表示有限历史界 $\Omega_k$ 证明。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub history_bound: Option<usize>,
}

impl ProofScope {
    /// 基于当前配置、Provider 模型层与求解层级构造 `ProofScope`。
    pub fn from_config(
        config: &AnalysisConfig,
        provider_tier: ProviderModelTier,
        tier_used: TierLevel,
    ) -> Self {
        let history_bound = match tier_used {
            TierLevel::Tier0ZeroHistory => Some(0),
            TierLevel::Tier3BoundedK(k) => Some(k),
            TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable => None,
        };
        Self {
            domain: config.domain,
            clock: config.clock,
            mirror: config.mirror,
            decision_mode: config.decision_mode,
            engine_mode: config.engine_mode,
            provider_tier,
            tier_used,
            history_bound,
        }
    }
}

/// 单次符号验证查询的标准结果（严格隔离已重放反例与未重放符号可满足状态）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum CheckOutcome {
    /// 坏状态公式在声明域 `scope` 上不可满足（性质成立）。
    Proved { scope: ProofScope },
    /// 产出已通过原生 `Authorizer::submit` 重放核验的反例。
    Counterexample { witness: TraceWitness },
    /// 数学域精确求解 SAT，但超出重放预算或无法物化，保留符号模型见证信息（`WitnessStatus::SymbolicSatOverBudget`）。
    SymbolicSat {
        scope: ProofScope,
        required_len: u128,
        reason: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        witness: Option<TraceWitness>,
    },
    /// 超时、不支持片段、或 Provider 原生单次 Rhai 复核不符导致保守降级。
    Unknown { reason: String },
}

impl CheckOutcome {
    /// 判定该 `Unknown` 结论是否源于保守抽象/决策 1A 复核未决（区别于求解器超时或运行时异常）。
    pub fn is_conservative_unknown(&self) -> bool {
        match self {
            Self::Unknown { reason } => {
                reason.contains("UninterpretedCongruence")
                    || reason.contains("保守回退")
                    || reason.contains("Tier-1 过近似可满足")
            }
            _ => false,
        }
    }
}

/// 单环境自定义断言查询的求解模式（供 Phase 4 `DualOracle` 与静态缺陷检测复用）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum EnvQueryMode {
    /// Tier-0 零历史精确求解（仅当前决策步，含 Observe-Before-Decide）。
    ZeroHistory,
    /// Tier-1 全域过近似求解（自由叶位 + 单调/偏序引理；UNSAT 为全域证明，SAT 仅候选不重放）。
    OverApproxTier1,
    /// 自动选择精确层（Tier-0/Tier-2）或有界展开（Tier-3），并对 SAT 执行原生重放验真。
    ExactOrBounded,
}

/// 单环境自定义断言求解请求。
#[derive(Debug, Clone)]
pub struct CustomEnvQuery {
    /// 附加到 `enforce_terms` 之上的 Cedar 布尔目标公式列表（合取）。
    pub target_terms: Vec<Term>,
    /// 求解模式。
    pub mode: EnvQueryMode,
    /// 若为 `Some(expected)`，原生重放时核验最终裁决等于该值。
    pub expected_decision: Option<DecisionKind>,
    /// 若为 `true`，原生重放时核验最终决策包含至少一条诊断错误。
    pub expect_error: bool,
    /// 期望原生重放末步各时序叶的布尔真值（支持同时校验正叶与负叶）。
    pub expected_leaves: BTreeMap<String, bool>,
}

impl CustomEnvQuery {
    /// 追加一条时序叶期望真值约束。
    pub fn with_expected_leaf(mut self, leaf_id: impl Into<String>, expected: bool) -> Self {
        self.expected_leaves.insert(leaf_id.into(), expected);
        self
    }
}

/// 双策略集关系验证类型（落实 M-3）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ComparisonKind {
    Implies,
    Equivalent,
    Disjoint,
}

impl fmt::Display for ComparisonKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Implies => f.write_str("CheckImplies / CheckNoNewAccess"),
            Self::Equivalent => f.write_str("CheckEquivalent"),
            Self::Disjoint => f.write_str("CheckDisjoint"),
        }
    }
}

/// 单个 `RequestEnv` 的双策略比较结果（落实 M-3）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvComparisonOutcome {
    pub env: RequestEnvSummary,
    pub outcome: CheckOutcome,
}

/// 覆盖两侧策略集全部 `RequestEnv` 并集的逐环境比较报告（落实 M-3）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComparisonReport {
    pub kind: ComparisonKind,
    pub passed: bool,
    pub env_outcomes: Vec<EnvComparisonOutcome>,
}

impl ComparisonReport {
    /// 由已按 `RequestEnvSummary` 排序的逐环境结果构造聚合报告。
    pub fn from_env_outcomes(
        kind: ComparisonKind,
        env_outcomes: Vec<EnvComparisonOutcome>,
    ) -> Self {
        let passed = !env_outcomes.is_empty()
            && env_outcomes
                .iter()
                .all(|entry| matches!(entry.outcome, CheckOutcome::Proved { .. }));
        Self {
            kind,
            passed,
            env_outcomes,
        }
    }
}

impl fmt::Display for ComparisonReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "{}: {}",
            self.kind,
            if self.passed { "PASS" } else { "FAIL" }
        )?;
        for entry in &self.env_outcomes {
            writeln!(f, "- {}: {:?}", entry.env, entry.outcome)?;
        }
        Ok(())
    }
}

/// 扁平重数片段分类统计结果（自动去重相同特征并收集字面整数阈值）。
#[derive(Debug, Clone, Default)]
pub(crate) struct FlatFragmentStats {
    pub windows: BTreeSet<u64>,
    pub exists_count_keys: BTreeSet<String>,
    pub sum_keys: BTreeSet<String>,
    pub max_abs_literal: Option<u64>,
}

impl FlatFragmentStats {
    pub fn exists_count_features(&self) -> usize {
        self.exists_count_keys.len()
    }

    pub fn sum_features(&self) -> usize {
        self.sum_keys.len()
    }

    fn record_literal(&mut self, n: i64) {
        let mag = n.unsigned_abs();
        self.max_abs_literal = Some(self.max_abs_literal.map_or(mag, |prev| prev.max(mag)));
    }
}

/// 依据编译产物与配置执行四级可判定分类，输出证书与惰性槽位加宽计划。
pub fn classify_bundle(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    classify_leaves(
        bundle.executable_leaves(),
        bundle.max_horizon_secs(),
        false,
        config,
    )
}

/// 针对双策略对比执行联合四级可判定分类。
pub fn classify_bundles_pair(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    let mut leaves = Vec::with_capacity(
        lhs.executable_leaves().len() + rhs.executable_leaves().len(),
    );
    leaves.extend_from_slice(lhs.executable_leaves());
    leaves.extend_from_slice(rhs.executable_leaves());
    let max_h = lhs.max_horizon_secs().max(rhs.max_horizon_secs());
    let force_step_indexed = matches!(schedule, DeploymentSchedule::LiveUpdate { switch_at } if switch_at > 0);
    classify_leaves(&leaves, max_h, force_step_indexed, config)
}

pub(crate) fn classify_leaves(
    leaves: &[ExecutableTemporalLeaf],
    max_horizon: u128,
    force_step_indexed: bool,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    config.validate()?;
    if leaves.is_empty() {
        return Ok(TierCertificate {
            tier: TierLevel::Tier0ZeroHistory,
            fragment: None,
            horizon_secs: Some(0),
            density_cap: None,
            slot_schedule: None,
            notes: vec!["策略不含时序叶，采用 Tier-0 零历史精确编码".into()],
        });
    }

    if !force_step_indexed {
        let mut stats = FlatFragmentStats::default();
        if leaves
            .iter()
            .all(|leaf| analyze_flat_condition(&leaf.condition, &mut stats))
        {
            let bucket_count = stats.windows.len()
                + 1
                + usize::from(config.clock == ClockDiscipline::Arrival);
            let total_features = stats.exists_count_features() + stats.sum_features();
            let d = 1 + bucket_count + total_features;
            let delta = if stats.sum_features() == 0 {
                1u64
            } else if config.tier2.shrink_delta_from_literals
                && let Some(max_lit) = stats.max_abs_literal
            {
                max_lit.saturating_add(1).max(1)
            } else {
                i64::MAX as u64
            };
            let mut schedule =
                MultiplicitySlotSchedule::build(d, delta, config.tier2.lazy_slot_widening);
            if stats.sum_features() == 0 {
                schedule = schedule.tighten_for_exists_count(bucket_count, total_features);
            }
            return Ok(TierCertificate {
                tier: TierLevel::Tier2ExactDecidable,
                fragment: Some(DecidableFragment::FlatMultiplicity),
                horizon_secs: Some(max_horizon),
                density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
                slot_schedule: Some(schedule),
                notes: vec![format!(
                    "全部 {} 条时序叶属于扁平重数片段（特征数={total_features}，桶数={bucket_count}）",
                    leaves.len()
                )],
            });
        }
    }

    if config.clock == ClockDiscipline::StrictTicks
        && max_horizon <= config.max_history_k as u128
    {
        let complete_k = max_horizon as usize;
        return Ok(TierCertificate {
            tier: TierLevel::Tier2ExactDecidable,
            fragment: Some(DecidableFragment::HorizonDensityBounded { complete_k }),
            horizon_secs: Some(max_horizon),
            density_cap: Some(1),
            slot_schedule: None,
            notes: vec![format!(
                "StrictTicks 密度 d_0=1 且地平线 {max_horizon}s <= max_history_k，有界 K={complete_k} 完备"
            )],
        });
    }

    Ok(TierCertificate {
        tier: TierLevel::Tier3BoundedK(config.max_history_k),
        fragment: None,
        horizon_secs: Some(max_horizon),
        density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
        slot_schedule: None,
        notes: vec![format!(
            "含序依赖/跨事件绑定/热更新日程，采用 Tier-3 有界 K={} 步守卫事件展开",
            config.max_history_k
        )],
    })
}

/// 判定条件是否属于扁平重数片段，并收集窗口与特征计数。
pub(crate) fn analyze_flat_condition(cond: &Condition, stats: &mut FlatFragmentStats) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            analyze_flat_condition(left, stats) && analyze_flat_condition(right, stats)
        }
        ConditionKind::Not { inner } => analyze_flat_condition(inner, stats),
        ConditionKind::Formerly { within, body } => {
            let Some(w) = concrete_window_u64(within) else {
                return false;
            };
            if !is_single_event_condition(body, &BTreeSet::new()) {
                return false;
            }
            collect_cond_int_literals(body, stats);
            stats.windows.insert(w);
            let fkey = format!(
                "F|{w}|{}",
                crate::encoder::tier01::canonical_cond_key(body, &BTreeMap::new(), &BTreeSet::new())
            );
            stats.exists_count_keys.insert(fkey);
            true
        }
        ConditionKind::Comparison { left, right, .. } => {
            analyze_flat_term(left, stats) && analyze_flat_term(right, stats)
        }
        ConditionKind::Predicate(p) => {
            for a in &p.args {
                collect_term_int_literals(&a.value, stats);
            }
            p.args.iter().all(|a| is_flat_scalar_term(&a.value))
        }
        ConditionKind::Exists { var, body } => {
            // 支持 `bind(n, agg, body)` 展开的 `exists (n: Long). (agg == n && rest)`。
            if let Some((bound_expr, rest)) = match_let_bind(var.name(), body) {
                analyze_flat_term(bound_expr, stats) && analyze_flat_condition(rest, stats)
            } else {
                false
            }
        }
        ConditionKind::Previous { .. }
        | ConditionKind::Since { .. }
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. }
        | ConditionKind::Refine { .. } => false,
    }
}

pub(crate) fn match_let_bind<'a>(
    var_name: &str,
    body: &'a Condition,
) -> Option<(&'a TemporalTerm, &'a Condition)> {
    let ConditionKind::And { left, right } = &body.kind else {
        return None;
    };
    let ConditionKind::Comparison {
        op: dogwood_language::temporal_ast::CmpOp::Eq,
        left: l,
        right: r,
    } = &left.kind
    else {
        return None;
    };
    match (l, r) {
        (TemporalTerm::Var(v), expr) if v == var_name => Some((expr, right)),
        (expr, TemporalTerm::Var(v)) if v == var_name => Some((expr, right)),
        _ => None,
    }
}

fn analyze_flat_term(term: &TemporalTerm, stats: &mut FlatFragmentStats) -> bool {
    match term {
        TemporalTerm::Integer(n) => {
            stats.record_literal(*n);
            true
        }
        TemporalTerm::Agg(agg) => analyze_flat_agg(agg, stats),
        TemporalTerm::Arith { left, right, .. } => {
            analyze_flat_term(left, stats) && analyze_flat_term(right, stats)
        }
        TemporalTerm::Array(items) => items.iter().all(|i| analyze_flat_term(i, stats)),
        other => is_flat_scalar_term(other),
    }
}

fn analyze_flat_agg(agg: &AggExpr, stats: &mut FlatFragmentStats) -> bool {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            if for_vars.len() != 1 || for_vars[0].ty != TemporalType::Timepoint {
                return false;
            }
            let tp_name = for_vars[0].name();
            let Some((w, inner)) = strip_formerly_tp(body, tp_name) else {
                return false;
            };
            if !is_single_event_condition(inner, &BTreeSet::new()) {
                return false;
            }
            collect_cond_int_literals(inner, stats);
            stats.windows.insert(w);
            let fkey = format!(
                "C|{w}|{}",
                crate::encoder::tier01::canonical_cond_key(inner, &BTreeMap::new(), &BTreeSet::new())
            );
            stats.exists_count_keys.insert(fkey);
            true
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            if for_vars.len() != 2 {
                return false;
            }
            let Some(tp_var) = for_vars.iter().find(|v| v.ty == TemporalType::Timepoint) else {
                return false;
            };
            let Some(val_var) = for_vars.iter().find(|v| v.name() == bound_var.name()) else {
                return false;
            };
            if tp_var.name() == val_var.name() {
                return false;
            }
            let Some((w, inner)) = strip_formerly_tp(body, tp_var.name()) else {
                return false;
            };
            let allowed = BTreeSet::from([val_var.name().to_string()]);
            if !is_single_event_condition(inner, &allowed) {
                return false;
            }
            // C-3 守卫：Tier-2 扁平重数仅接纳求和变量由单一正 Predicate 绑定的 Sum；
            // 含 Comparison 等式产生器或 Or 分支绑定的 Sum 回退 Tier-3 精确展开。
            if !sum_var_bound_by_single_positive_pred(inner, val_var.name()) {
                return false;
            }
            collect_cond_int_literals(inner, stats);
            stats.windows.insert(w);
            let fkey = format!(
                "S|{w}|{}|{}",
                val_var.name(),
                crate::encoder::tier01::canonical_cond_key(inner, &BTreeMap::new(), &BTreeSet::new())
            );
            stats.sum_keys.insert(fkey);
            true
        }
        AggExprKind::Call(_) => false,
    }
}

/// 检验 `Sum` 体中求和变量是否由顶层正合取链上的单一 `Predicate` 参数绑定，且无 `Or` 分支绑定。
pub(crate) fn sum_var_bound_by_single_positive_pred(cond: &Condition, var: &str) -> bool {
    let mut pos_binds = 0usize;
    count_positive_pred_binds(cond, var, &mut pos_binds);
    pos_binds == 1 && !or_branch_binds_pred_var(cond, var)
}

fn count_positive_pred_binds(cond: &Condition, var: &str, count: &mut usize) {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            if p.args
                .iter()
                .any(|a| matches!(&a.value, TemporalTerm::Var(v) if v == var))
            {
                *count += 1;
            }
        }
        ConditionKind::And { left, right } => {
            count_positive_pred_binds(left, var, count);
            count_positive_pred_binds(right, var, count);
        }
        _ => {}
    }
}

fn or_branch_binds_pred_var(cond: &Condition, var: &str) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            or_branch_binds_pred_var(left, var) || or_branch_binds_pred_var(right, var)
        }
        ConditionKind::Or { left, right } => {
            subtree_has_pred_var(left, var) || subtree_has_pred_var(right, var)
        }
        ConditionKind::Not { inner } => or_branch_binds_pred_var(inner, var),
        _ => false,
    }
}

fn subtree_has_pred_var(cond: &Condition, var: &str) -> bool {
    match &cond.kind {
        ConditionKind::Predicate(p) => p
            .args
            .iter()
            .any(|a| matches!(&a.value, TemporalTerm::Var(v) if v == var)),
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            subtree_has_pred_var(left, var) || subtree_has_pred_var(right, var)
        }
        ConditionKind::Not { inner } => subtree_has_pred_var(inner, var),
        _ => false,
    }
}

fn collect_cond_int_literals(cond: &Condition, stats: &mut FlatFragmentStats) {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            for a in &p.args {
                collect_term_int_literals(&a.value, stats);
            }
        }
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            collect_cond_int_literals(left, stats);
            collect_cond_int_literals(right, stats);
        }
        ConditionKind::Not { inner } => collect_cond_int_literals(inner, stats),
        ConditionKind::Comparison { left, right, .. } => {
            collect_term_int_literals(left, stats);
            collect_term_int_literals(right, stats);
        }
        _ => {}
    }
}

fn collect_term_int_literals(term: &TemporalTerm, stats: &mut FlatFragmentStats) {
    match term {
        TemporalTerm::Integer(n) => stats.record_literal(*n),
        TemporalTerm::Arith { left, right, .. } => {
            collect_term_int_literals(left, stats);
            collect_term_int_literals(right, stats);
        }
        TemporalTerm::Array(items) => {
            for i in items {
                collect_term_int_literals(i, stats);
            }
        }
        _ => {}
    }
}

/// 剥离 `formerly within W (inner && tp(tp_name))` 或 `formerly within W (tp(tp_name) && inner)`。
pub(crate) fn strip_formerly_tp<'a>(
    cond: &'a Condition,
    tp_name: &str,
) -> Option<(u64, &'a Condition)> {
    let ConditionKind::Formerly { within, body } = &cond.kind else {
        return None;
    };
    let w = concrete_window_u64(within)?;
    let ConditionKind::And { left, right } = &body.kind else {
        return None;
    };
    match (&left.kind, &right.kind) {
        (ConditionKind::Tp { var }, _) if var.name() == tp_name => Some((w, right)),
        (_, ConditionKind::Tp { var }) if var.name() == tp_name => Some((w, left)),
        _ => None,
    }
}

/// 检查条件是否仅引用单个历史事件（不含嵌套时序算子、聚合或 `tp`）。
pub(crate) fn is_single_event_condition(
    cond: &Condition,
    allowed_vars: &BTreeSet<String>,
) -> bool {
    match &cond.kind {
        ConditionKind::Predicate(p) => p.args.iter().all(|a| match &a.value {
            TemporalTerm::Var(v) => allowed_vars.contains(v),
            other => is_flat_scalar_term(other),
        }),
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            is_single_event_condition(left, allowed_vars)
                && is_single_event_condition(right, allowed_vars)
        }
        ConditionKind::Not { inner } => is_single_event_condition(inner, allowed_vars),
        ConditionKind::Comparison { left, right, .. } => {
            is_single_event_term(left, allowed_vars) && is_single_event_term(right, allowed_vars)
        }
        _ => false,
    }
}

fn is_single_event_term(term: &TemporalTerm, allowed_vars: &BTreeSet<String>) -> bool {
    match term {
        TemporalTerm::Var(v) => allowed_vars.contains(v),
        TemporalTerm::Arith { left, right, .. } => {
            is_single_event_term(left, allowed_vars) && is_single_event_term(right, allowed_vars)
        }
        TemporalTerm::Array(items) => items.iter().all(|i| is_single_event_term(i, allowed_vars)),
        other => is_flat_scalar_term(other),
    }
}

fn is_flat_scalar_term(term: &TemporalTerm) -> bool {
    matches!(
        term,
        TemporalTerm::Entity { .. }
            | TemporalTerm::Integer(_)
            | TemporalTerm::Decimal(_)
            | TemporalTerm::String(_)
            | TemporalTerm::Bool(_)
            | TemporalTerm::ContextField(_)
            | TemporalTerm::ScopeField(_)
            | TemporalTerm::Wildcard
            | TemporalTerm::Var(_)
    )
}

pub(crate) fn concrete_window_u64(within: &WithinSpec) -> Option<u64> {
    let WithinSpec::Concrete(interval) = within else {
        return None;
    };
    let secs = interval.checked_seconds()?;
    if secs <= 0 {
        None
    } else if secs == i64::MAX {
        Some(u64::MAX)
    } else {
        Some(secs as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn m1_bucket_age_range_future_ticks_and_density_current_deduction() {
        let pos_bucket = BucketAgeRange {
            min_age: 1,
            max_age: 10,
        };
        assert_eq!(pos_bucket.available_ticks(i64::MIN, ClockDiscipline::Arrival), 0);
        assert_eq!(
            BucketAgeRange::future_ticks_for_arrival(i64::MIN),
            u64::MAX as u128
        );
        assert_eq!(BucketAgeRange::future_ticks_for_arrival(i64::MAX), 0);

        let zero_bucket = BucketAgeRange {
            min_age: 0,
            max_age: 2,
        };
        assert_eq!(
            zero_bucket.max_history_capacity(100, ClockDiscipline::Nondecreasing, Some(3)),
            Some(8)
        );
        assert_eq!(
            zero_bucket.max_history_capacity(100, ClockDiscipline::Nondecreasing, None),
            None
        );
        assert_eq!(
            zero_bucket.max_history_capacity(100, ClockDiscipline::StrictTicks, Some(5)),
            Some(2)
        );
    }
}
