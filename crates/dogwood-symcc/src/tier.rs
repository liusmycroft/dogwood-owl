use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use cedar_policy_symcc::term::Term;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, BinderSlot, Condition, ConditionKind, Term as TemporalTerm,
    Type as TemporalType, WithinSpec,
};
use serde::{Deserialize, Serialize};

use crate::bundle::{
    CompiledDogwoodBundle, ExecutableTemporalLeaf, LeafScopeConstraint, compute_horizon_secs,
};
use crate::classifier::{
    BoundCertificate, LeafPolarity, QueryContributionSpec, all_leaves_bipolar,
    build_sound_slot_schedule, classify_mem0_pair, classify_mem0_single, compute_integer_cone_j,
    compute_sound_flat_bound, derive_proven_sum_field_bounds,
    derive_proven_sum_field_bounds_with_universe_and_mirror, domain_was_narrowed,
    effective_symbolic_domain, scan_comparison_leaf_polarities,
};
use crate::config::{
    AnalysisConfig, ClockDiscipline, DecisionMode, EngineMode, MirrorMode, QueryDomain,
    RequestEnvSummary, Result,
};
use crate::encoder::EventUniverse;
use crate::encoder::bapa_distinct::{BapaDistinctPlan, analyze_bapa_distinct_leaves_with_mirror};
use crate::encoder::clock_monitor::compile_conditions_to_monitor_with_partition_keys;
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

/// Tier-2 完备性依据分类（按四级路由统一分类）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DecidableFragment {
    /// 扁平单点重数聚合片段（经整数凸箱 `J_box` 或健全整数锥 `J_cert` 认证）。
    FlatMultiplicity,
    /// 扁平大阈值 `count_distinct_within`（可具体化为事件序列的 BAPA 匿名值池）。
    BapaDistinct {
        basic_classes: usize,
        profile_count: usize,
    },
    /// 无记忆左部顺序护栏 $\mathcal{F}_{\rm mem0}$（紧界 $K_{\rm history} \le m + s$）。
    SmallTraceMem0 {
        expanded_occurrences_m: usize,
        switch_offset_s: usize,
        complete_k: usize,
    },
    /// 单调时钟过去时序 `MTL[0, W]` 单锚时钟监视器与整数 DBM 区可达性（含 `b`-近因 / `b`-LRU）。
    PropositionalClockMonitor {
        num_clocks: usize,
        state_bits: usize,
        has_recency_counters: bool,
        has_lru_registers: bool,
    },
    /// 嵌套 `since` 搭配末端定权有符号聚合（年龄分桶自动机 Parikh 像）。
    ParikhTerminal {
        bucket_count: usize,
        state_count: usize,
        edge_count: usize,
    },
    /// 兼容保留：有限命题时序自动机片段旧变体。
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
        let full_slots_j = compute_integer_cone_j(d, delta);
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
        let includes_current_tick = clock != ClockDiscipline::StrictTicks && self.min_age == 0;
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bound_certificate: Option<BoundCertificate>,
    pub notes: Vec<String>,
}

/// 证明结论的有效域声明（对应数学规范 §2.1 `ProofScope` 与 P0 硬化规范）。
///
/// 在未实现外层坏数据（`SubmitDomain`）与转换错误（`RequestDomain`）分支的显式符号编码前，
/// `domain` 严格签发实际编码域 `QueryDomain::TypedImageDomain`；若调用方请求了更宽域，
/// 记录于 `requested_domain` 以便审计与映射 AWS Greenlight 条件验证状态。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofScope {
    pub domain: QueryDomain,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requested_domain: Option<QueryDomain>,
    pub clock: ClockDiscipline,
    pub mirror: MirrorMode,
    pub decision_mode: DecisionMode,
    pub engine_mode: EngineMode,
    pub provider_tier: ProviderModelTier,
    pub tier_used: TierLevel,
    /// `None` 表示全域无界证明；`Some(k)` 表示有限历史界 $\Omega_k$ 证明。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub history_bound: Option<usize>,
    /// 参与 Tier-1 / Tier-2 计数与总重数语义约束的物理历史长度上限 $M_{\rm phys}$。
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_phys_history: Option<u64>,
    /// 生效的部署日程（单策略查询默认为 `ColdStart`，双策略比较记录实际日程）。
    #[serde(default)]
    pub schedule: DeploymentSchedule,
    /// 支撑 Tier-2 完备性或有界回退的数学界证书。
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bound_certificate: Option<BoundCertificate>,
    /// 生效的宿主平台事件契约公理开关。
    #[serde(default)]
    pub platform_contract: crate::session::PlatformContractConfig,
}

impl ProofScope {
    /// 基于当前配置、Provider 模型层与求解层级构造诚实的 `ProofScope`。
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
        let max_phys_history = match tier_used {
            TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable => {
                Some(config.tier2.max_phys_history)
            }
            TierLevel::Tier0ZeroHistory | TierLevel::Tier3BoundedK(_) => None,
        };
        let requested_domain = domain_was_narrowed(config.domain).then_some(config.domain);
        Self {
            domain: effective_symbolic_domain(config.domain),
            requested_domain,
            clock: config.clock,
            mirror: config.mirror,
            decision_mode: config.decision_mode,
            engine_mode: config.engine_mode,
            provider_tier,
            tier_used,
            history_bound,
            max_phys_history,
            schedule: DeploymentSchedule::ColdStart,
            bound_certificate: None,
            platform_contract: config.tier2.platform_contract.clone(),
        }
    }

    pub fn with_schedule(mut self, schedule: DeploymentSchedule) -> Self {
        self.schedule = schedule;
        self
    }

    pub fn with_bound_certificate(mut self, cert: Option<BoundCertificate>) -> Self {
        self.bound_certificate = cert;
        self
    }

    pub fn is_domain_narrowed(&self) -> bool {
        self.requested_domain.is_some()
    }

    pub fn is_phys_history_restricted(&self) -> bool {
        self.max_phys_history
            .is_some_and(|cap| cap < crate::config::DEFAULT_MAX_PHYS_HISTORY)
    }

    pub fn is_unbounded_global_proof(&self) -> bool {
        !matches!(self.tier_used, TierLevel::Tier3BoundedK(_))
            && self
                .bound_certificate
                .as_ref()
                .is_none_or(|c| c.is_unbounded_complete())
            && !self.is_domain_narrowed()
            && !matches!(self.provider_tier, ProviderModelTier::ContractOverApprox)
            && !self.is_phys_history_restricted()
    }

    pub fn is_bounded_or_unbounded_proof_without_narrowing(&self) -> bool {
        !self.is_domain_narrowed()
            && !matches!(self.provider_tier, ProviderModelTier::ContractOverApprox)
    }

    /// 满足交换律与结合律地合并两条 `ProofScope`（严格保留任意 `BoundedFallback`、
    /// 取更弱层级、更紧物理/有限历史界、对称规范化作用域字段并取平台契约并集）。
    pub fn merged(self, other: Self) -> Self {
        fn bounded_k(scope: &ProofScope) -> Option<usize> {
            match (scope.tier_used, &scope.bound_certificate) {
                (
                    TierLevel::Tier3BoundedK(k),
                    Some(BoundCertificate::BoundedFallback { max_history_k }),
                ) => Some(k.min(*max_history_k)),
                (TierLevel::Tier3BoundedK(k), _) => Some(k),
                (_, Some(BoundCertificate::BoundedFallback { max_history_k })) => {
                    Some(*max_history_k)
                }
                _ => None,
            }
        }
        fn is_t0_bounded_zero(scope: &ProofScope) -> bool {
            scope.tier_used == TierLevel::Tier0ZeroHistory && bounded_k(scope) == Some(0)
        }
        fn unbounded_tier_rank(tier: TierLevel) -> u8 {
            match tier {
                TierLevel::Tier0ZeroHistory => 0,
                TierLevel::Tier1AbstractOver => 1,
                TierLevel::Tier2ExactDecidable => 2,
                TierLevel::Tier3BoundedK(_) => 3,
            }
        }
        fn provider_weakness(tier: ProviderModelTier) -> u8 {
            match tier {
                ProviderModelTier::None => 0,
                ProviderModelTier::ExactKnown => 1,
                ProviderModelTier::PointRefined => 2,
                ProviderModelTier::UninterpretedCongruence => 3,
                ProviderModelTier::ContractOverApprox => 4,
            }
        }
        fn domain_rank(d: QueryDomain) -> u8 {
            match d {
                QueryDomain::TypedImageDomain => 0,
                QueryDomain::RequestDomain => 1,
                QueryDomain::SubmitDomain => 2,
            }
        }
        fn clock_rank(c: ClockDiscipline) -> u8 {
            match c {
                ClockDiscipline::StrictTicks => 0,
                ClockDiscipline::Nondecreasing => 1,
                ClockDiscipline::Arrival => 2,
            }
        }
        fn mirror_rank(m: MirrorMode) -> u8 {
            match m {
                MirrorMode::Strict => 0,
                MirrorMode::Current => 1,
                MirrorMode::Unchecked => 2,
            }
        }
        fn decision_mode_rank(m: DecisionMode) -> u8 {
            match m {
                DecisionMode::HostStrict => 0,
                DecisionMode::CedarRaw => 1,
            }
        }
        fn engine_mode_rank(m: EngineMode) -> u8 {
            match m {
                EngineMode::Global => 0,
                EngineMode::Partitioned => 1,
            }
        }
        fn schedule_key(s: DeploymentSchedule) -> (u8, usize) {
            match s {
                DeploymentSchedule::ColdStart => (0, 0),
                DeploymentSchedule::LiveUpdate { switch_at } => (1, switch_at),
            }
        }
        fn min_opt_usize(a: Option<usize>, b: Option<usize>) -> Option<usize> {
            match (a, b) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            }
        }
        fn min_opt_u64(a: Option<u64>, b: Option<u64>) -> Option<u64> {
            match (a, b) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            }
        }

        let (tier_used, history_bound, bound_certificate, max_phys_history) =
            match (bounded_k(&self), bounded_k(&other)) {
                (Some(k1), Some(k2)) => {
                    let min_k = k1.min(k2);
                    let tier = if is_t0_bounded_zero(&self) && is_t0_bounded_zero(&other) {
                        TierLevel::Tier0ZeroHistory
                    } else {
                        TierLevel::Tier3BoundedK(min_k)
                    };
                    (
                        tier,
                        Some(min_k),
                        Some(BoundCertificate::BoundedFallback {
                            max_history_k: min_k,
                        }),
                        None,
                    )
                }
                (Some(k), None) | (None, Some(k)) => (
                    TierLevel::Tier3BoundedK(k),
                    Some(k),
                    Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                    None,
                ),
                (None, None) => {
                    let pr = unbounded_tier_rank(self.tier_used);
                    let nr = unbounded_tier_rank(other.tier_used);
                    let (tier, hb, cert) = if nr > pr {
                        (
                            other.tier_used,
                            other.history_bound,
                            other.bound_certificate,
                        )
                    } else if pr > nr {
                        (self.tier_used, self.history_bound, self.bound_certificate)
                    } else {
                        let cert = if self.bound_certificate == other.bound_certificate {
                            self.bound_certificate
                        } else {
                            None
                        };
                        (
                            self.tier_used,
                            min_opt_usize(self.history_bound, other.history_bound),
                            cert,
                        )
                    };
                    (
                        tier,
                        hb,
                        cert,
                        min_opt_u64(self.max_phys_history, other.max_phys_history),
                    )
                }
            };

        let domain = if domain_rank(self.domain) <= domain_rank(other.domain) {
            self.domain
        } else {
            other.domain
        };
        let requested_domain = match (self.requested_domain, other.requested_domain) {
            (None, r) | (r, None) => r,
            (Some(a), Some(b)) => {
                if domain_rank(a) >= domain_rank(b) {
                    Some(a)
                } else {
                    Some(b)
                }
            }
        };
        let clock = if clock_rank(self.clock) <= clock_rank(other.clock) {
            self.clock
        } else {
            other.clock
        };
        let mirror = if mirror_rank(self.mirror) <= mirror_rank(other.mirror) {
            self.mirror
        } else {
            other.mirror
        };
        let decision_mode =
            if decision_mode_rank(self.decision_mode) <= decision_mode_rank(other.decision_mode) {
                self.decision_mode
            } else {
                other.decision_mode
            };
        let engine_mode =
            if engine_mode_rank(self.engine_mode) <= engine_mode_rank(other.engine_mode) {
                self.engine_mode
            } else {
                other.engine_mode
            };
        let schedule = if schedule_key(self.schedule) >= schedule_key(other.schedule) {
            self.schedule
        } else {
            other.schedule
        };
        let provider_tier =
            if provider_weakness(other.provider_tier) > provider_weakness(self.provider_tier) {
                other.provider_tier
            } else {
                self.provider_tier
            };
        let mut platform_contract = self.platform_contract;
        platform_contract.require_response_after_allowed_request |= other
            .platform_contract
            .require_response_after_allowed_request;
        platform_contract.require_at_most_one_outcome_per_request |= other
            .platform_contract
            .require_at_most_one_outcome_per_request;
        platform_contract.require_unique_request_key |=
            other.platform_contract.require_unique_request_key;

        Self {
            domain,
            requested_domain,
            clock,
            mirror,
            decision_mode,
            engine_mode,
            provider_tier,
            tier_used,
            history_bound,
            max_phys_history,
            schedule,
            bound_certificate,
            platform_contract,
        }
    }

    /// 将 `next` 以交换律/结合律语义并入 `prev`。
    pub fn merge_into(prev: &mut Option<Self>, next: Self) {
        *prev = Some(match prev.take() {
            None => next,
            Some(p) => p.merged(next),
        });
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
                    || reason.contains("platform_contract:")
                    || reason.contains("保守降级为 Unknown")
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
    #[serde(default)]
    pub inconclusive: bool,
    pub env_outcomes: Vec<EnvComparisonOutcome>,
}

impl ComparisonReport {
    /// 由已按 `RequestEnvSummary` 排序的逐环境结果构造聚合报告。
    pub fn from_env_outcomes(
        kind: ComparisonKind,
        env_outcomes: Vec<EnvComparisonOutcome>,
    ) -> Self {
        let has_violation = env_outcomes.iter().any(|e| {
            matches!(
                e.outcome,
                CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            )
        });
        let passed = !env_outcomes.is_empty()
            && env_outcomes.iter().all(|e| {
                matches!(
                    &e.outcome,
                    CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
                )
            });
        let inconclusive = !passed && !has_violation;
        Self {
            kind,
            passed,
            inconclusive,
            env_outcomes,
        }
    }

    pub fn all_proved_allowing_bounded(&self) -> bool {
        !self.env_outcomes.is_empty()
            && self.env_outcomes.iter().all(|e| {
                matches!(
                    &e.outcome,
                    CheckOutcome::Proved { scope }
                        if scope.is_bounded_or_unbounded_proof_without_narrowing()
                )
            })
    }
}

impl fmt::Display for ComparisonReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let status = if self.passed {
            "PASS"
        } else if self.inconclusive {
            "INCONCLUSIVE"
        } else {
            "FAIL"
        };
        writeln!(f, "{}: {status}", self.kind)?;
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

/// 为 `Global` 分区局部化等价成立的场景提取未相对化的局部时序叶列表。
pub(crate) fn localized_monitor_leaves(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Vec<ExecutableTemporalLeaf> {
    let has_pks = !bundle.lowered().partition_keys().is_empty();
    let global_localized = (config.engine_mode == EngineMode::Global
        || bundle.engine_mode() == EngineMode::Global)
        && has_pks
        && config.clock != ClockDiscipline::Arrival
        && config.mirror == MirrorMode::Strict;
    if !global_localized {
        return bundle.executable_leaves().to_vec();
    }
    bundle
        .lowered()
        .nonrelativized_temporal_fields()
        .map(|f| {
            let cond = f.condition.condition.clone();
            let horizon_secs = compute_horizon_secs(&cond);
            let existing = bundle.executable_leaves().iter().find(|l| l.id == f.id);
            ExecutableTemporalLeaf {
                id: f.id.clone(),
                content_hash: f.content_hash(),
                relativized: false,
                body_span: f.condition.span.start..f.condition.span.end,
                principal: existing
                    .map(|l| l.principal.clone())
                    .unwrap_or(LeafScopeConstraint::Any),
                resource: existing
                    .map(|l| l.resource.clone())
                    .unwrap_or(LeafScopeConstraint::Any),
                target_actions: f.target_actions.clone(),
                condition: cond,
                horizon_secs,
            }
        })
        .collect()
}

/// 构造与具体 `RequestEnv` 解耦的 Schema 级 `EventUniverse`（用于无外部 `universe` 时的
/// `FlatMultiplicity` / `ConvexBox` / `BapaDistinct` / `PropositionalClockMonitor` 完备分类；
/// 清空 `current_decision_sigs`）。
fn build_schema_universe(bundles: &[&CompiledDogwoodBundle]) -> Option<EventUniverse> {
    let req_env = bundles.iter().find_map(|b| b.envs().first())?.env();
    let mut univ = EventUniverse::build(bundles, req_env);
    univ.current_decision_sigs.clear();
    Some(univ)
}

fn build_bapa_distinct_certificate(
    plan: &BapaDistinctPlan,
    max_horizon: u128,
    clock: ClockDiscipline,
    dual: bool,
) -> TierCertificate {
    let basic_classes = plan.basic_classes.len();
    let keyed_classes = plan
        .basic_classes
        .iter()
        .filter(|c| c.has_key_field)
        .count();
    let profile_count = u32::try_from(keyed_classes)
        .ok()
        .and_then(|s| 1usize.checked_shl(s))
        .map_or(usize::MAX, |n| n.saturating_sub(1));
    let named_keys = plan.named_keys.len();
    let prefix = if dual { "双侧" } else { "" };
    TierCertificate {
        tier: TierLevel::Tier2ExactDecidable,
        fragment: Some(DecidableFragment::BapaDistinct {
            basic_classes,
            profile_count,
        }),
        horizon_secs: Some(max_horizon),
        density_cap: (clock == ClockDiscipline::StrictTicks).then_some(1),
        slot_schedule: None,
        bound_certificate: Some(BoundCertificate::BapaDistinct {
            basic_classes,
            profile_count,
            named_keys,
        }),
        notes: vec![format!(
            "{prefix}扁平 count_distinct_within 命中事件可具体化 BAPA 值池（基本类={basic_classes}，Venn 剖面={profile_count}，具名键={named_keys}）"
        )],
    }
}

/// 依据完整查询联合贡献描述计算健全的 Tier-2 扁平重数槽计划与证书（供 `queries.rs` 扩展查询复用）。
pub(crate) fn compute_extended_flat_schedule(
    leaves: &[ExecutableTemporalLeaf],
    universe: Option<&EventUniverse>,
    side_count: usize,
    extra_windows: &[u64],
    extra_features: usize,
    config: &AnalysisConfig,
) -> Option<(MultiplicitySlotSchedule, BoundCertificate, Vec<String>)> {
    if config.tier2.platform_contract.is_any_enabled() {
        return None;
    }
    let mut stats = FlatFragmentStats::default();
    if !leaves
        .iter()
        .all(|leaf| analyze_flat_condition(&leaf.condition, &mut stats))
    {
        return None;
    }
    stats.windows.extend(extra_windows.iter().copied());
    let bucket_count =
        stats.windows.len() + 1 + usize::from(config.clock == ClockDiscipline::Arrival);

    let mut box_analysis = match universe {
        Some(u) => {
            derive_proven_sum_field_bounds_with_universe_and_mirror(leaves, u, config.mirror)
        }
        None => derive_proven_sum_field_bounds(leaves),
    };
    if universe.is_none() {
        box_analysis.box_eligible = false;
        box_analysis.ineligible_reason =
            Some("EventUniverse unavailable; ConvexBox requires full signature schema".into());
    }
    if !config.tier2.enable_convex_box_bound {
        box_analysis.box_eligible = false;
        box_analysis.ineligible_reason =
            Some("config.tier2.enable_convex_box_bound = false".into());
    }
    let distinct_sig_count = universe
        .map(|u| u.signatures.len().max(1))
        .unwrap_or_else(|| box_analysis.sum_fields_per_sig.len().max(1));
    let spec = QueryContributionSpec {
        bucket_count,
        exists_count_features: stats.exists_count_features(),
        sum_features: stats.sum_features(),
        side_count: side_count.max(1),
        extra_features,
        distinct_signature_count: distinct_sig_count,
        has_distinct_value_agg: box_analysis.has_distinct_value_agg,
        proven_sum_bounds: box_analysis.proven_sum_bounds.clone(),
    };
    let bound = compute_sound_flat_bound(&spec, &box_analysis);
    let schedule = build_sound_slot_schedule(&bound, config.tier2.lazy_slot_widening);
    Some((schedule, bound.certificate, bound.notes))
}

/// 依据编译产物与配置执行四级可判定分类，输出健全证书与惰性槽位加宽计划。
pub fn classify_bundle(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    let bipolar = all_leaves_bipolar(bundle.executable_leaves());
    let universe = build_schema_universe(&[bundle]);
    classify_bundle_for_query(bundle, universe.as_ref(), &bipolar, config)
}

/// 带环境事件宇宙与精确查询极性的单策略四级可判定分类（按 4 级路由完整分类）。
pub fn classify_bundle_for_query(
    bundle: &CompiledDogwoodBundle,
    universe: Option<&EventUniverse>,
    polarities: &BTreeMap<String, LeafPolarity>,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    config.validate()?;
    let leaves = bundle.executable_leaves();
    let max_horizon = bundle.max_horizon_secs();
    if leaves.is_empty() {
        return Ok(TierCertificate {
            tier: TierLevel::Tier0ZeroHistory,
            fragment: None,
            horizon_secs: Some(0),
            density_cap: None,
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::ZeroHistory),
            notes: vec!["策略不含时序叶，采用 Tier-0 零历史精确编码".into()],
        });
    }

    if config.tier2.platform_contract.is_any_enabled() {
        return Ok(TierCertificate {
            tier: TierLevel::Tier3BoundedK(config.max_history_k),
            fragment: None,
            horizon_secs: Some(max_horizon),
            density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::BoundedFallback {
                max_history_k: config.max_history_k,
            }),
            notes: vec![format!(
                "platform contract axioms disable unbounded Tier-2 completeness certificates; falling back to Tier-3 bounded K={}",
                config.max_history_k
            )],
        });
    }

    // 路由 A：扁平单点重数聚合片段（健全整数凸箱 J_box 与 Eisenbrand-Shmonin 整数锥 J_cert 取较小值）。
    let fallback_universe = if universe.is_none() {
        build_schema_universe(&[bundle])
    } else {
        None
    };
    let effective_universe = universe.or(fallback_universe.as_ref());
    if let Some((schedule, cert, mut notes)) =
        compute_extended_flat_schedule(leaves, effective_universe, 1, &[], 0, config)
    {
        notes.insert(
            0,
            format!(
                "全部 {} 条时序叶属于扁平重数片段（d={}，delta_cert={}，full_slots_j={}）",
                leaves.len(),
                schedule.dimension_d,
                schedule.delta_bound,
                schedule.full_slots_j,
            ),
        );
        return Ok(TierCertificate {
            tier: TierLevel::Tier2ExactDecidable,
            fragment: Some(DecidableFragment::FlatMultiplicity),
            horizon_secs: Some(max_horizon),
            density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
            slot_schedule: Some(schedule),
            bound_certificate: Some(cert),
            notes,
        });
    }

    // 路由 B：扁平大阈值 `count_distinct_within`（事件可具体化 BAPA 匿名值池）。
    if config.tier2.enable_bapa_distinct
        && let Some(u) = effective_universe
        && let Some(plan) =
            analyze_bapa_distinct_leaves_with_mirror(leaves, u, config.clock, config.mirror)
    {
        return Ok(build_bapa_distinct_certificate(
            &plan,
            max_horizon,
            config.clock,
            false,
        ));
    }

    // 路由 C：无记忆左部片段 F_mem0 紧界短迹快路径（K_history <= m，按展开 AST 出现次数计界）。
    let localized_pks = !bundle.lowered().partition_keys().is_empty()
        && (bundle.engine_mode() == EngineMode::Partitioned
            || (config.mirror == MirrorMode::Strict && config.clock != ClockDiscipline::Arrival));
    let has_pks = localized_pks
        || effective_universe
            .is_some_and(|u| u.side_partition_keys.first().is_some_and(|p| !p.is_empty()));
    let mut notes_accum = Vec::new();
    match classify_mem0_single(
        bundle,
        polarities,
        has_pks,
        config,
        config.tier2.mem0_complete_k_cap,
    ) {
        Ok(mem0) if !mem0.exceeds_expansion_cap => {
            let bcert = mem0.to_certificate();
            return Ok(TierCertificate {
                tier: TierLevel::Tier2ExactDecidable,
                fragment: Some(DecidableFragment::SmallTraceMem0 {
                    expanded_occurrences_m: mem0.expanded_occurrences_m,
                    switch_offset_s: mem0.switch_offset_s,
                    complete_k: mem0.complete_k,
                }),
                horizon_secs: Some(max_horizon),
                density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
                slot_schedule: None,
                bound_certificate: Some(bcert),
                notes: mem0.notes,
            });
        }
        Ok(mem0) => {
            notes_accum.push(format!(
                "F_mem0 完备界 complete_k={} 超过 mem0_complete_k_cap={}，继续尝试后续路由",
                mem0.complete_k, config.tier2.mem0_complete_k_cap
            ));
        }
        Err(reason) => {
            notes_accum.push(format!("F_mem0 不适用: {reason}"));
        }
    }

    // 路由 D：单调时钟过去时序 MTL[0, W] 单锚确定性时钟监视器（含小常数阈值 b-近因与 b-LRU）。
    if config.tier2.enable_clock_monitor
        && let Some(u) = effective_universe
    {
        let mon_leaves = localized_monitor_leaves(bundle, config);
        match compile_conditions_to_monitor_with_partition_keys(
            &[mon_leaves.as_slice()],
            u,
            &[has_pks],
            config,
        ) {
            Ok(compiled) => {
                let st = compiled.stats;
                return Ok(TierCertificate {
                    tier: TierLevel::Tier2ExactDecidable,
                    fragment: Some(DecidableFragment::PropositionalClockMonitor {
                        num_clocks: st.num_clocks,
                        state_bits: st.estimated_state_bits,
                        has_recency_counters: st.has_recency_counters,
                        has_lru_registers: st.has_lru_registers,
                    }),
                    horizon_secs: Some(max_horizon),
                    density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
                    slot_schedule: None,
                    bound_certificate: Some(BoundCertificate::ClockMonitorDta {
                        num_clocks: st.num_clocks,
                        state_bits: st.estimated_state_bits,
                        max_window_secs: st.max_window_secs,
                        has_recency_counters: st.has_recency_counters,
                        has_lru_registers: st.has_lru_registers,
                    }),
                    notes: vec![format!(
                        "单调时钟过去时序监视器就绪（clocks={}，nodes={}，bits={}，recency={}，lru={}）",
                        st.num_clocks,
                        st.num_nodes,
                        st.estimated_state_bits,
                        st.has_recency_counters,
                        st.has_lru_registers,
                    )],
                });
            }
            Err(reason) => {
                notes_accum.push(format!("时钟监视器不适用: {reason}"));
            }
        }
    }

    // 路由 E：StrictTicks 密度 d_0=1 且地平线不超过 max_history_k。
    if config.clock == ClockDiscipline::StrictTicks && max_horizon <= config.max_history_k as u128 {
        let complete_k = max_horizon as usize;
        return Ok(TierCertificate {
            tier: TierLevel::Tier2ExactDecidable,
            fragment: Some(DecidableFragment::HorizonDensityBounded { complete_k }),
            horizon_secs: Some(max_horizon),
            density_cap: Some(1),
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::HorizonDensity {
                horizon_secs: max_horizon,
                complete_k,
            }),
            notes: vec![format!(
                "StrictTicks 密度 d_0=1 且地平线 {max_horizon}s <= max_history_k，有界 K={complete_k} 完备"
            )],
        });
    }

    notes_accum.push(format!(
        "含序依赖/跨事件绑定/复杂数据约束，回退 Tier-3 有界 K={} 步守卫事件展开",
        config.max_history_k
    ));
    Ok(TierCertificate {
        tier: TierLevel::Tier3BoundedK(config.max_history_k),
        fragment: None,
        horizon_secs: Some(max_horizon),
        density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
        slot_schedule: None,
        bound_certificate: Some(BoundCertificate::BoundedFallback {
            max_history_k: config.max_history_k,
        }),
        notes: notes_accum,
    })
}

/// 针对双策略对比执行联合四级可判定分类（保守双极性入口，保持公开签名兼容）。
pub fn classify_bundles_pair(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    classify_bundles_pair_for_query(lhs, rhs, None, ComparisonKind::Equivalent, schedule, config)
}

/// 带事件宇宙与比较性质精确极性的双策略联合四级分类。
pub fn classify_bundles_pair_for_query(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    universe: Option<&EventUniverse>,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<TierCertificate> {
    config.validate()?;
    let mut leaves =
        Vec::with_capacity(lhs.executable_leaves().len() + rhs.executable_leaves().len());
    leaves.extend_from_slice(lhs.executable_leaves());
    leaves.extend_from_slice(rhs.executable_leaves());
    let max_h = lhs.max_horizon_secs().max(rhs.max_horizon_secs());

    // Matches `Authorizer::update` (`dogwood-language/src/authorize/mod.rs:545-553`):
    // when partitioned evaluation is requested (by config, `lhs`, or pre-update `rhs`),
    // live-updating to a policy set with different `partition_keys()` fails with
    // `Err(PartitionKeysChanged)`. Do not emit an optimistic unbounded certificate.
    let partition_requested = config.engine_mode == EngineMode::Partitioned
        || lhs.engine_mode() == EngineMode::Partitioned
        || rhs.engine_mode() == EngineMode::Partitioned;
    if matches!(schedule, DeploymentSchedule::LiveUpdate { .. })
        && partition_requested
        && lhs.lowered().partition_keys() != rhs.lowered().partition_keys()
    {
        return Ok(TierCertificate {
            tier: TierLevel::Tier3BoundedK(config.max_history_k),
            fragment: None,
            horizon_secs: Some(max_h),
            density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::BoundedFallback {
                max_history_k: config.max_history_k,
            }),
            notes: vec![format!(
                "LiveUpdate under Partitioned mode rejects changed partition_keys() (Authorizer::update_policies returns PartitionKeysChanged); disabling unbounded certificate and falling back to Tier-3 bounded K={}",
                config.max_history_k
            )],
        });
    }

    let force_step_indexed =
        matches!(schedule, DeploymentSchedule::LiveUpdate { switch_at } if switch_at > 0);
    if leaves.is_empty() && !force_step_indexed {
        return Ok(TierCertificate {
            tier: TierLevel::Tier0ZeroHistory,
            fragment: None,
            horizon_secs: Some(0),
            density_cap: None,
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::ZeroHistory),
            notes: vec!["双侧策略均不含时序叶，采用 Tier-0 零历史精确编码".into()],
        });
    }

    if config.tier2.platform_contract.is_any_enabled() {
        return Ok(TierCertificate {
            tier: TierLevel::Tier3BoundedK(config.max_history_k),
            fragment: None,
            horizon_secs: Some(max_h),
            density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::BoundedFallback {
                max_history_k: config.max_history_k,
            }),
            notes: vec![format!(
                "platform contract axioms disable unbounded Tier-2 completeness certificates; falling back to dual-side Tier-3 bounded K={}",
                config.max_history_k
            )],
        });
    }

    let fallback_universe = if !force_step_indexed && universe.is_none() {
        build_schema_universe(&[lhs, rhs])
    } else {
        None
    };
    let flat_universe = universe.or(fallback_universe.as_ref());
    if !force_step_indexed
        && let Some((schedule_plan, cert, mut notes)) =
            compute_extended_flat_schedule(&leaves, flat_universe, 2, &[], 0, config)
    {
        notes.insert(
            0,
            format!(
                "双侧共 {} 条时序叶属于扁平重数片段（d={}，delta_cert={}，full_slots_j={}）",
                leaves.len(),
                schedule_plan.dimension_d,
                schedule_plan.delta_bound,
                schedule_plan.full_slots_j,
            ),
        );
        return Ok(TierCertificate {
            tier: TierLevel::Tier2ExactDecidable,
            fragment: Some(DecidableFragment::FlatMultiplicity),
            horizon_secs: Some(max_h),
            density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
            slot_schedule: Some(schedule_plan),
            bound_certificate: Some(cert),
            notes,
        });
    }

    // 双侧路由 B：扁平大阈值 `count_distinct_within`（事件可具体化 BAPA 匿名值池）。
    if !force_step_indexed
        && config.tier2.enable_bapa_distinct
        && let Some(u) = flat_universe
        && let Some(plan) =
            analyze_bapa_distinct_leaves_with_mirror(&leaves, u, config.clock, config.mirror)
    {
        return Ok(build_bapa_distinct_certificate(
            &plan,
            max_h,
            config.clock,
            true,
        ));
    }

    // 双侧 F_mem0：按实际坏状态极性分别计界并取和，LiveUpdate 追加 switch_at 偏移。
    let (lhs_pols, rhs_pols) = scan_comparison_leaf_polarities(lhs, rhs, kind);
    let can_localize_global =
        config.mirror == MirrorMode::Strict && config.clock != ClockDiscipline::Arrival;
    let lhs_has_pks = (!lhs.lowered().partition_keys().is_empty()
        && (lhs.engine_mode() == EngineMode::Partitioned || can_localize_global))
        || flat_universe
            .is_some_and(|u| u.side_partition_keys.first().is_some_and(|p| !p.is_empty()));
    let rhs_has_pks = (!rhs.lowered().partition_keys().is_empty()
        && (rhs.engine_mode() == EngineMode::Partitioned || can_localize_global))
        || flat_universe
            .is_some_and(|u| u.side_partition_keys.get(1).is_some_and(|p| !p.is_empty()));
    let mut notes_accum = Vec::new();
    match classify_mem0_pair(
        lhs,
        rhs,
        &lhs_pols,
        &rhs_pols,
        lhs_has_pks,
        rhs_has_pks,
        schedule,
        config,
        config.tier2.mem0_complete_k_cap,
    ) {
        Ok(mem0) if !mem0.exceeds_expansion_cap => {
            let bcert = mem0.to_certificate();
            return Ok(TierCertificate {
                tier: TierLevel::Tier2ExactDecidable,
                fragment: Some(DecidableFragment::SmallTraceMem0 {
                    expanded_occurrences_m: mem0.expanded_occurrences_m,
                    switch_offset_s: mem0.switch_offset_s,
                    complete_k: mem0.complete_k,
                }),
                horizon_secs: Some(max_h),
                density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
                slot_schedule: None,
                bound_certificate: Some(bcert),
                notes: mem0.notes,
            });
        }
        Ok(mem0) => {
            notes_accum.push(format!(
                "双侧 F_mem0 完备界 complete_k={} 超过 mem0_complete_k_cap={}",
                mem0.complete_k, config.tier2.mem0_complete_k_cap
            ));
        }
        Err(reason) => {
            notes_accum.push(format!("双侧 F_mem0 不适用: {reason}"));
        }
    }

    // 双侧 ColdStart 单调时钟监视器路由。
    if !force_step_indexed
        && config.tier2.enable_clock_monitor
        && let Some(u) = flat_universe
    {
        let lhs_mon = localized_monitor_leaves(lhs, config);
        let rhs_mon = localized_monitor_leaves(rhs, config);
        match compile_conditions_to_monitor_with_partition_keys(
            &[lhs_mon.as_slice(), rhs_mon.as_slice()],
            u,
            &[lhs_has_pks, rhs_has_pks],
            config,
        ) {
            Ok(compiled) => {
                let st = compiled.stats;
                return Ok(TierCertificate {
                    tier: TierLevel::Tier2ExactDecidable,
                    fragment: Some(DecidableFragment::PropositionalClockMonitor {
                        num_clocks: st.num_clocks,
                        state_bits: st.estimated_state_bits,
                        has_recency_counters: st.has_recency_counters,
                        has_lru_registers: st.has_lru_registers,
                    }),
                    horizon_secs: Some(max_h),
                    density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
                    slot_schedule: None,
                    bound_certificate: Some(BoundCertificate::ClockMonitorDta {
                        num_clocks: st.num_clocks,
                        state_bits: st.estimated_state_bits,
                        max_window_secs: st.max_window_secs,
                        has_recency_counters: st.has_recency_counters,
                        has_lru_registers: st.has_lru_registers,
                    }),
                    notes: vec![format!(
                        "双侧单调时钟监视器就绪（clocks={}，nodes={}，bits={}）",
                        st.num_clocks, st.num_nodes, st.estimated_state_bits
                    )],
                });
            }
            Err(reason) => {
                notes_accum.push(format!("双侧时钟监视器不适用: {reason}"));
            }
        }
    }

    if !force_step_indexed
        && config.clock == ClockDiscipline::StrictTicks
        && max_h <= config.max_history_k as u128
    {
        let complete_k = max_h as usize;
        return Ok(TierCertificate {
            tier: TierLevel::Tier2ExactDecidable,
            fragment: Some(DecidableFragment::HorizonDensityBounded { complete_k }),
            horizon_secs: Some(max_h),
            density_cap: Some(1),
            slot_schedule: None,
            bound_certificate: Some(BoundCertificate::HorizonDensity {
                horizon_secs: max_h,
                complete_k,
            }),
            notes: vec![format!(
                "StrictTicks 密度 d_0=1 且地平线 {max_h}s <= max_history_k，有界 K={complete_k} 完备"
            )],
        });
    }

    notes_accum.push(format!(
        "双侧含序依赖/跨事件绑定/热更新日程，采用 Tier-3 有界 K={} 步守卫事件展开",
        config.max_history_k
    ));
    Ok(TierCertificate {
        tier: TierLevel::Tier3BoundedK(config.max_history_k),
        fragment: None,
        horizon_secs: Some(max_h),
        density_cap: (config.clock == ClockDiscipline::StrictTicks).then_some(1),
        slot_schedule: None,
        bound_certificate: Some(BoundCertificate::BoundedFallback {
            max_history_k: config.max_history_k,
        }),
        notes: notes_accum,
    })
}

/// 判定条件是否属于扁平重数片段，并收集窗口与特征计数。
pub(crate) fn analyze_flat_condition(cond: &Condition, stats: &mut FlatFragmentStats) -> bool {
    analyze_flat_condition_inner(cond, &BTreeSet::new(), &BTreeMap::new(), stats)
}

fn analyze_flat_condition_inner(
    cond: &Condition,
    bound_vars: &BTreeSet<String>,
    bound_keys: &BTreeMap<String, String>,
    stats: &mut FlatFragmentStats,
) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            analyze_flat_condition_inner(left, bound_vars, bound_keys, stats)
                && analyze_flat_condition_inner(right, bound_vars, bound_keys, stats)
        }
        ConditionKind::Not { inner } => {
            analyze_flat_condition_inner(inner, bound_vars, bound_keys, stats)
        }
        ConditionKind::Formerly { within, body } => {
            let Some(w) = concrete_window_u64(within) else {
                return false;
            };
            if !is_single_event_condition(body, bound_vars) {
                return false;
            }
            collect_cond_int_literals(body, stats);
            stats.windows.insert(w);
            let fkey = format!(
                "F|{w}|{}",
                crate::encoder::tier01::canonical_cond_key_with_let_exprs(
                    body,
                    bound_keys,
                    &BTreeSet::new(),
                )
            );
            stats.exists_count_keys.insert(fkey);
            true
        }
        ConditionKind::Comparison { left, right, .. } => {
            analyze_flat_term(left, bound_vars, bound_keys, stats)
                && analyze_flat_term(right, bound_vars, bound_keys, stats)
        }
        ConditionKind::Predicate(p) => {
            for a in &p.args {
                collect_term_int_literals(&a.value, stats);
            }
            p.args
                .iter()
                .all(|a| is_flat_scalar_term(&a.value, bound_vars))
        }
        ConditionKind::Exists { var, body } => {
            // 支持 `bind(n, agg, body)` 以及右延伸 `exists (n: T). (agg == n && r1) && r2`。
            let Some(vname) = binder_slot_name(&var.slot) else {
                return false;
            };
            if let Some((bound_expr, rest)) = match_let_bind(vname, body) {
                if !analyze_flat_term(bound_expr, bound_vars, bound_keys, stats) {
                    return false;
                }
                let bound_key = crate::encoder::tier01::canonical_term_key_with_let_exprs(
                    bound_expr,
                    bound_keys,
                    &BTreeSet::new(),
                );
                let mut next_vars = bound_vars.clone();
                next_vars.insert(vname.to_string());
                let mut next_keys = bound_keys.clone();
                next_keys.insert(vname.to_string(), bound_key);
                rest.iter()
                    .all(|c| analyze_flat_condition_inner(c, &next_vars, &next_keys, stats))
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

/// Safely returns the concrete identifier of a [`BinderSlot`], or `None` for unexpanded
/// macro sigils (`ParamRef` / `BinderRef`) without panicking.
pub(crate) fn binder_slot_name(slot: &BinderSlot) -> Option<&str> {
    match slot {
        BinderSlot::Name(name) => Some(name.as_str()),
        BinderSlot::ParamRef(_) | BinderSlot::BinderRef(_) => None,
    }
}

fn flatten_and_conjuncts<'a>(cond: &'a Condition, out: &mut Vec<&'a Condition>) {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            flatten_and_conjuncts(left, out);
            flatten_and_conjuncts(right, out);
        }
        _ => out.push(cond),
    }
}

fn term_mentions_free_var(term: &TemporalTerm, var_name: &str) -> bool {
    match term {
        TemporalTerm::Var(v) => v == var_name,
        TemporalTerm::Arith { left, right, .. } => {
            term_mentions_free_var(left, var_name) || term_mentions_free_var(right, var_name)
        }
        TemporalTerm::Array(items) => items.iter().any(|i| term_mentions_free_var(i, var_name)),
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                if for_vars.iter().any(|b| binder_slot_name(&b.slot).is_none()) {
                    return true;
                }
                !for_vars
                    .iter()
                    .any(|b| binder_slot_name(&b.slot) == Some(var_name))
                    && cond_mentions_free_var(body, var_name)
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                let Some(bound_name) = binder_slot_name(bound_var) else {
                    return true;
                };
                if for_vars.iter().any(|b| binder_slot_name(&b.slot).is_none()) {
                    return true;
                }
                let shadows = for_vars
                    .iter()
                    .any(|b| binder_slot_name(&b.slot) == Some(var_name));
                !shadows && (bound_name == var_name || cond_mentions_free_var(body, var_name))
            }
            AggExprKind::Call(_) => true,
        },
        TemporalTerm::ParamRef(_) | TemporalTerm::BinderRef(_) => true,
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Wildcard => false,
    }
}

pub(crate) fn cond_mentions_free_var(cond: &Condition, var_name: &str) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            cond_mentions_free_var(left, var_name) || cond_mentions_free_var(right, var_name)
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. } => cond_mentions_free_var(inner, var_name),
        ConditionKind::Since { left, right, .. } => {
            cond_mentions_free_var(left, var_name) || cond_mentions_free_var(right, var_name)
        }
        ConditionKind::Predicate(p) => p
            .args
            .iter()
            .any(|a| term_mentions_free_var(&a.value, var_name)),
        ConditionKind::Comparison { left, right, .. } => {
            term_mentions_free_var(left, var_name) || term_mentions_free_var(right, var_name)
        }
        ConditionKind::Exists { var, body } => match binder_slot_name(&var.slot) {
            Some(name) => name != var_name && cond_mentions_free_var(body, var_name),
            None => true,
        },
        ConditionKind::Tp { var } => match binder_slot_name(var) {
            Some(name) => name == var_name,
            None => true,
        },
        ConditionKind::Call(_) | ConditionKind::SigilRef { .. } | ConditionKind::Refine { .. } => {
            true
        }
    }
}

/// 匹配 `exists (v: T). φ` 中的 `let` 等式绑定（兼容 Dogwood 语法中 `exists` 作用域向右最大延伸形成的左结合 `And` 链），
/// 拒绝被绑定表达式自引用 `v` 的循环等式，且仅当 `0..idx` 中无前置合取项自由引用 `v` 时才提升该等式。
pub(crate) fn match_let_bind<'a>(
    var_name: &str,
    body: &'a Condition,
) -> Option<(&'a TemporalTerm, Vec<&'a Condition>)> {
    let mut conjuncts = Vec::new();
    flatten_and_conjuncts(body, &mut conjuncts);
    if conjuncts.len() < 2 {
        return None;
    }
    for (idx, c) in conjuncts.iter().enumerate() {
        let ConditionKind::Comparison {
            op: dogwood_language::temporal_ast::CmpOp::Eq,
            left: l,
            right: r,
        } = &c.kind
        else {
            if cond_mentions_free_var(c, var_name) {
                return None;
            }
            continue;
        };
        let bound_expr = match (l, r) {
            (TemporalTerm::Var(v), expr)
                if v == var_name && !term_mentions_free_var(expr, var_name) =>
            {
                expr
            }
            (expr, TemporalTerm::Var(v))
                if v == var_name && !term_mentions_free_var(expr, var_name) =>
            {
                expr
            }
            _ => {
                if cond_mentions_free_var(c, var_name) {
                    return None;
                }
                continue;
            }
        };
        conjuncts.remove(idx);
        return Some((bound_expr, conjuncts));
    }
    None
}

fn analyze_flat_term(
    term: &TemporalTerm,
    bound_vars: &BTreeSet<String>,
    bound_keys: &BTreeMap<String, String>,
    stats: &mut FlatFragmentStats,
) -> bool {
    match term {
        TemporalTerm::Integer(n) => {
            stats.record_literal(*n);
            true
        }
        TemporalTerm::Agg(agg) => analyze_flat_agg(agg, bound_vars, bound_keys, stats),
        TemporalTerm::Arith { left, right, .. } => {
            analyze_flat_term(left, bound_vars, bound_keys, stats)
                && analyze_flat_term(right, bound_vars, bound_keys, stats)
        }
        TemporalTerm::Array(items) => items
            .iter()
            .all(|i| analyze_flat_term(i, bound_vars, bound_keys, stats)),
        other => is_flat_scalar_term(other, bound_vars),
    }
}

fn analyze_flat_agg(
    agg: &AggExpr,
    bound_vars: &BTreeSet<String>,
    bound_keys: &BTreeMap<String, String>,
    stats: &mut FlatFragmentStats,
) -> bool {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            if for_vars.len() != 1 || for_vars[0].ty != TemporalType::Timepoint {
                return false;
            }
            let Some(tp_name) = binder_slot_name(&for_vars[0].slot) else {
                return false;
            };
            let Some((w, inner)) = strip_formerly_tp_cow(body, tp_name) else {
                return false;
            };
            let mut inner_vars = bound_vars.clone();
            inner_vars.remove(tp_name);
            if !is_single_event_condition(&inner, &inner_vars) {
                return false;
            }
            collect_cond_int_literals(&inner, stats);
            stats.windows.insert(w);
            let shadowed = BTreeSet::from([tp_name.to_string()]);
            let fkey = format!(
                "C|{w}|{}",
                crate::encoder::tier01::canonical_cond_key_with_let_exprs(
                    &inner, bound_keys, &shadowed,
                )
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
            let Some(bound_name) = binder_slot_name(bound_var) else {
                return false;
            };
            let Some(tp_var) = for_vars.iter().find(|v| v.ty == TemporalType::Timepoint) else {
                return false;
            };
            let Some(tp_name) = binder_slot_name(&tp_var.slot) else {
                return false;
            };
            let has_val_var = for_vars
                .iter()
                .any(|v| binder_slot_name(&v.slot) == Some(bound_name));
            if !has_val_var || tp_name == bound_name {
                return false;
            }
            let Some((w, inner)) = strip_formerly_tp_cow(body, tp_name) else {
                return false;
            };
            let mut allowed = bound_vars.clone();
            allowed.remove(tp_name);
            allowed.insert(bound_name.to_string());
            if !is_single_event_condition(&inner, &allowed) {
                return false;
            }
            // C-3 守卫：Tier-2 扁平重数仅接纳求和变量由单一正 Predicate 绑定的 Sum；
            // 含 Comparison 等式产生器或 Or 分支绑定的 Sum 回退 Tier-3 精确展开。
            if !sum_var_bound_by_single_positive_pred(&inner, bound_name) {
                return false;
            }
            collect_cond_int_literals(&inner, stats);
            stats.windows.insert(w);
            let fkey = crate::encoder::tier01::canonical_sum_feature_key(
                w, bound_name, tp_name, &inner, bound_keys,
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

/// 剥离 `formerly within W (...)` 中顶层或嵌套 `And` 合取链上的 `tp(tp_name)`（零分配借用版）。
/// 保留原有 `&'a Condition` 签名；当剥离后仅剩单个合取项或位于最外层二元 `And` 一侧时返回 `Some`。
pub(crate) fn strip_formerly_tp<'a>(
    cond: &'a Condition,
    tp_name: &str,
) -> Option<(u64, &'a Condition)> {
    match strip_formerly_tp_cow(cond, tp_name)? {
        (w, Cow::Borrowed(inner)) => Some((w, inner)),
        (_, Cow::Owned(_)) => None,
    }
}

/// 剥离 `formerly within W (...)` 中任意嵌套 `And` 合取链上的 `tp(tp_name)`
/// （兼容 `P && tp(t) && a > 10` 及 `Global` 相对化 `And(mu, And(inner, tp(t)))`）。
/// 对最外层二元 `And` 走零分配借用快路径，并拒绝残余子式中仍自由引用 `tp_name` 的情形。
pub(crate) fn strip_formerly_tp_cow<'a>(
    cond: &'a Condition,
    tp_name: &str,
) -> Option<(u64, Cow<'a, Condition>)> {
    let ConditionKind::Formerly { within, body } = &cond.kind else {
        return None;
    };
    let w = concrete_window_u64(within)?;
    let ConditionKind::And { left, right } = &body.kind else {
        return None;
    };
    match (&left.kind, &right.kind) {
        (ConditionKind::Tp { var }, _)
            if binder_slot_name(var) == Some(tp_name)
                && !cond_mentions_free_var(right, tp_name) =>
        {
            return Some((w, Cow::Borrowed(right)));
        }
        (_, ConditionKind::Tp { var })
            if binder_slot_name(var) == Some(tp_name) && !cond_mentions_free_var(left, tp_name) =>
        {
            return Some((w, Cow::Borrowed(left)));
        }
        _ => {}
    }

    let mut conjuncts = Vec::new();
    flatten_and_conjuncts(body, &mut conjuncts);
    let mut found_tp = false;
    let mut remaining: Vec<&'a Condition> = Vec::with_capacity(conjuncts.len());
    for c in conjuncts {
        if let ConditionKind::Tp { var } = &c.kind
            && binder_slot_name(var) == Some(tp_name)
        {
            found_tp = true;
        } else {
            remaining.push(c);
        }
    }
    if !found_tp
        || remaining.is_empty()
        || remaining.iter().any(|c| cond_mentions_free_var(c, tp_name))
    {
        return None;
    }
    if remaining.len() == 1 {
        return Some((w, Cow::Borrowed(remaining[0])));
    }
    let mut iter = remaining.into_iter();
    let mut acc = iter.next()?.clone();
    for next in iter {
        acc = Condition {
            span: body.span,
            kind: ConditionKind::And {
                left: Box::new(acc),
                right: Box::new(next.clone()),
            },
        };
    }
    Some((w, Cow::Owned(acc)))
}

/// 检查条件是否仅引用单个历史事件（不含嵌套时序算子、聚合或 `tp`）。
pub(crate) fn is_single_event_condition(cond: &Condition, allowed_vars: &BTreeSet<String>) -> bool {
    match &cond.kind {
        ConditionKind::Predicate(p) => p
            .args
            .iter()
            .all(|a| is_flat_scalar_term(&a.value, allowed_vars)),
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
        TemporalTerm::Arith { left, right, .. } => {
            is_single_event_term(left, allowed_vars) && is_single_event_term(right, allowed_vars)
        }
        TemporalTerm::Array(items) => items.iter().all(|i| is_single_event_term(i, allowed_vars)),
        other => is_flat_scalar_term(other, allowed_vars),
    }
}

fn is_flat_scalar_term(term: &TemporalTerm, allowed_vars: &BTreeSet<String>) -> bool {
    match term {
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Wildcard => true,
        TemporalTerm::Var(v) => allowed_vars.contains(v),
        _ => false,
    }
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
        assert_eq!(
            pos_bucket.available_ticks(i64::MIN, ClockDiscipline::Arrival),
            0
        );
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

    #[test]
    fn match_let_bind_guards_sigils_and_earlier_free_reads() -> std::result::Result<(), String> {
        use dogwood_language::temporal_ast::{CmpOp, TypedBinder};

        let base =
            dogwood_language::temporal_ast::parse_condition(r#"Owl::Action::"T"::request{}"#)
                .map_err(|e| e.to_string())?;
        let sp = base.span;
        let mk_cmp = |op: CmpOp, left: TemporalTerm, right: TemporalTerm| Condition {
            span: sp,
            kind: ConditionKind::Comparison { op, left, right },
        };
        let mk_and = |l: Condition, r: Condition| Condition {
            span: sp,
            kind: ConditionKind::And {
                left: Box::new(l),
                right: Box::new(r),
            },
        };

        // Earlier conjunct reading `x` free prevents lifting later `x == 5`.
        let read_first = mk_and(
            mk_cmp(
                CmpOp::Gt,
                TemporalTerm::Var("x".into()),
                TemporalTerm::Integer(0),
            ),
            mk_cmp(
                CmpOp::Eq,
                TemporalTerm::Var("x".into()),
                TemporalTerm::Integer(5),
            ),
        );
        assert!(match_let_bind("x", &read_first).is_none());

        // Independent earlier conjunct permits lifting `x == 5`.
        let indep_first = mk_and(
            mk_cmp(
                CmpOp::Eq,
                TemporalTerm::Integer(1),
                TemporalTerm::Integer(1),
            ),
            mk_cmp(
                CmpOp::Eq,
                TemporalTerm::Var("x".into()),
                TemporalTerm::Integer(5),
            ),
        );
        assert!(match_let_bind("x", &indep_first).is_some());

        // Unexpanded `BinderSlot::ParamRef` sigils never panic and are treated conservatively.
        let sigil_exists = Condition {
            span: sp,
            kind: ConditionKind::Exists {
                var: TypedBinder {
                    slot: BinderSlot::ParamRef("p".into()),
                    ty: TemporalType::Named(vec!["Long".into()]),
                },
                body: Box::new(base),
            },
        };
        let sigil_tp = Condition {
            span: sp,
            kind: ConditionKind::Tp {
                var: BinderSlot::BinderRef("t".into()),
            },
        };
        assert!(cond_mentions_free_var(&sigil_exists, "x"));
        assert!(cond_mentions_free_var(&sigil_tp, "x"));
        let sigil_before = mk_and(
            sigil_exists,
            mk_cmp(
                CmpOp::Eq,
                TemporalTerm::Var("x".into()),
                TemporalTerm::Integer(5),
            ),
        );
        assert!(match_let_bind("x", &sigil_before).is_none());

        // ProofScope records active platform contract configuration.
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.platform_contract = crate::session::PlatformContractConfig::all_enabled();
        let scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(8));
        assert!(scope.platform_contract.is_any_enabled());
        Ok(())
    }

    #[test]
    fn s10_compute_extended_flat_schedule_returns_none_with_platform_contract()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema, UNPINNED_EVENT_SCHEMA};

        let svc = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
                action "Approve" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
                action "Transfer" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let mut cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
            when { temporal { formerly within 1h Owl::Action::"Approve"::request{} } };
            "#,
            &svc,
            &ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        let univ = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        assert!(
            compute_extended_flat_schedule(
                bundle.executable_leaves(),
                Some(&univ),
                1,
                &[],
                0,
                &cfg,
            )
            .is_some()
        );

        cfg.tier2.platform_contract = crate::session::PlatformContractConfig::all_enabled();
        assert!(
            compute_extended_flat_schedule(
                bundle.executable_leaves(),
                Some(&univ),
                1,
                &[],
                0,
                &cfg,
            )
            .is_none()
        );
        Ok(())
    }

    #[test]
    fn s12_classify_bundle_and_pair_never_undercount_convex_box_without_universe()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { amount: Long } },
                };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
            when { temporal { sum_within(a, 1h, Owl::Action::"Transfer"::request{ input.amount: a }) >= 10 } };
            "#,
            &svc,
            &ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        let univ = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let bipolar = all_leaves_bipolar(bundle.executable_leaves());

        let cert_pub = classify_bundle(&bundle, &cfg).map_err(|e| e.to_string())?;
        let cert_with_u = classify_bundle_for_query(&bundle, Some(&univ), &bipolar, &cfg)
            .map_err(|e| e.to_string())?;
        let j_pub = cert_pub
            .slot_schedule
            .as_ref()
            .ok_or("missing slot schedule")?
            .full_slots_j;
        let j_with_u = cert_with_u
            .slot_schedule
            .as_ref()
            .ok_or("missing slot schedule")?
            .full_slots_j;
        assert!(j_pub >= 6, "expected J_box >= 6, got {j_pub}");
        assert!(j_pub >= j_with_u);
        assert_eq!(j_pub, j_with_u);

        let dual_univ = EventUniverse::build(&[&bundle, &bundle], bundle.envs()[0].env());
        let pair_pub = classify_bundles_pair(&bundle, &bundle, DeploymentSchedule::ColdStart, &cfg)
            .map_err(|e| e.to_string())?;
        let pair_with_u = classify_bundles_pair_for_query(
            &bundle,
            &bundle,
            Some(&dual_univ),
            ComparisonKind::Equivalent,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        let pj_pub = pair_pub
            .slot_schedule
            .as_ref()
            .ok_or("missing pair slot schedule")?
            .full_slots_j;
        let pj_with_u = pair_with_u
            .slot_schedule
            .as_ref()
            .ok_or("missing pair slot schedule")?
            .full_slots_j;
        assert!(pj_pub >= 6, "expected dual J_box >= 6, got {pj_pub}");
        assert_eq!(pj_pub, pj_with_u);

        // Direct `compute_extended_flat_schedule` with `universe = None` disables `ConvexBox`.
        let (_, no_u_cert, _) =
            compute_extended_flat_schedule(bundle.executable_leaves(), None, 1, &[], 0, &cfg)
                .ok_or("expected flat schedule")?;
        assert!(matches!(no_u_cert, BoundCertificate::IntegerCone { .. }));
        Ok(())
    }

    #[test]
    fn ap_b_c7_proof_scope_merged_preserves_bounded_fallback_commutes_and_associates() {
        let cfg = AnalysisConfig::default();

        // K=0 `BoundedFallback` on `Tier0ZeroHistory` must NEVER be upgraded to unbounded `Tier2`.
        let s_inc =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        let s_t2 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        )
        .with_bound_certificate(Some(BoundCertificate::ClockMonitorDta {
            num_clocks: 2,
            state_bits: 8,
            max_window_secs: 60,
            has_recency_counters: false,
            has_lru_registers: false,
        }));
        let m1 = s_inc.clone().merged(s_t2.clone());
        let m2 = s_t2.clone().merged(s_inc.clone());
        assert_eq!(m1, m2);
        assert_eq!(m1.tier_used, TierLevel::Tier3BoundedK(0));
        assert_eq!(m1.history_bound, Some(0));
        assert_eq!(m1.max_phys_history, None);
        assert_eq!(
            m1.bound_certificate,
            Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
        );

        // Homogeneous `Tier0ZeroHistory + BoundedFallback(0)` stays `Tier0ZeroHistory`.
        let same_inc = s_inc.clone().merged(s_inc.clone());
        assert_eq!(same_inc.tier_used, TierLevel::Tier0ZeroHistory);
        assert_eq!(same_inc.history_bound, Some(0));
        assert_eq!(
            same_inc.bound_certificate,
            Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
        );

        // Same-tier heterogeneous merge must preserve `BoundedFallback` instead of wiping to `None`.
        let s_t0_zero =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        let het_lr = s_inc.clone().merged(s_t0_zero.clone());
        let het_rl = s_t0_zero.clone().merged(s_inc.clone());
        assert_eq!(het_lr, het_rl);
        assert_eq!(
            het_lr.bound_certificate,
            Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
        );

        // Exhaustive commutativity and associativity over diverse scopes (including Tier0 with
        // `Some(max_phys_history)` and differing `domain`/`clock`/`mirror`/`engine_mode`/`schedule`).
        let mut s_t0_phys = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ExactKnown,
            TierLevel::Tier0ZeroHistory,
        );
        s_t0_phys.max_phys_history = Some(10);
        s_t0_phys.domain = QueryDomain::RequestDomain;
        s_t0_phys.requested_domain = Some(QueryDomain::SubmitDomain);
        s_t0_phys.clock = ClockDiscipline::StrictTicks;
        s_t0_phys.mirror = MirrorMode::Current;
        s_t0_phys.engine_mode = EngineMode::Partitioned;
        s_t0_phys.schedule = DeploymentSchedule::LiveUpdate { switch_at: 3 };

        let mut s_t1 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::UninterpretedCongruence,
            TierLevel::Tier1AbstractOver,
        );
        s_t1.max_phys_history = Some(100);
        s_t1.decision_mode = DecisionMode::CedarRaw;
        s_t1.requested_domain = Some(QueryDomain::RequestDomain);
        s_t1.schedule = DeploymentSchedule::LiveUpdate { switch_at: 10 };

        let mut s_t3_5 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::PointRefined,
            TierLevel::Tier3BoundedK(5),
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 5 }));
        s_t3_5.platform_contract.require_unique_request_key = true;

        let mut s_t3_2 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(2))
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        s_t3_2.clock = ClockDiscipline::Arrival;
        s_t3_2.mirror = MirrorMode::Unchecked;
        s_t3_2.domain = QueryDomain::SubmitDomain;

        let samples = [s_inc, s_t0_zero, s_t0_phys, s_t1, s_t2, s_t3_5, s_t3_2];
        for a in &samples {
            for b in &samples {
                assert_eq!(a.clone().merged(b.clone()), b.clone().merged(a.clone()));
                for c in &samples {
                    let left = a.clone().merged(b.clone()).merged(c.clone());
                    let right = a.clone().merged(b.clone().merged(c.clone()));
                    assert_eq!(
                        left, right,
                        "non-associative merge for a={a:?}, b={b:?}, c={c:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn ap_b_c9_live_update_partition_keys_changed_disables_unbounded_cert()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Agent], resource: [Account], context: { input: {} } };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account], context: { input: {} } };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let svc_one = ServiceSchema::builder()
            .event_schema_str(
                r#"decision event <A>::request { pin actor: principalType(A) = principal, }"#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let svc_two = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin actor: principalType(A) = principal,
                    pin target: resourceType(A) = resource,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let pol = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#;
        let cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            max_history_k: 4,
            ..AnalysisConfig::default()
        };
        let lhs = CompiledDogwoodBundle::from_source(pol, &svc_two, &ps, &cfg)
            .map_err(|e| e.to_string())?;
        let rhs = CompiledDogwoodBundle::from_source(pol, &svc_one, &ps, &cfg)
            .map_err(|e| e.to_string())?;
        let cert = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Equivalent,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert_eq!(cert.tier, TierLevel::Tier3BoundedK(4));
        assert_eq!(
            cert.bound_certificate,
            Some(BoundCertificate::BoundedFallback { max_history_k: 4 })
        );
        Ok(())
    }

    #[test]
    fn ap_b_minor3_strip_formerly_tp_cow_flattens_nested_and() -> std::result::Result<(), String> {
        let extract_agg_body = |src: &str| -> std::result::Result<Condition, String> {
            let cond =
                dogwood_language::temporal_ast::parse_condition(src).map_err(|e| e.to_string())?;
            let ConditionKind::Comparison { left, .. } = &cond.kind else {
                return Err(format!("expected comparison AST for `{src}`"));
            };
            let dogwood_language::temporal_ast::Term::Agg(agg) = left else {
                return Err(format!("expected agg term for `{src}`"));
            };
            match &agg.kind {
                AggExprKind::Sum { body, .. } | AggExprKind::Count { body, .. } => {
                    Ok(body.as_ref().clone())
                }
                AggExprKind::Call(_) => Err("unexpected agg call".into()),
            }
        };
        let nested_mid = extract_agg_body(
            r#"(sum a for (t: Timepoint), (a: Long). where (formerly within 10m (Owl::Action::"T"::request{ input.a: a } && tp(t) && a > 10))) >= 0"#,
        )?;
        let (w1, inner1) =
            strip_formerly_tp_cow(&nested_mid, "t").ok_or("expected nested tp strip")?;
        assert_eq!(w1, 600);
        assert!(!cond_mentions_free_var(&inner1, "t"));

        let nested_rel = extract_agg_body(
            r#"(count for (t: Timepoint). where (formerly within 5m (Owl::Action::"M"::request{} && (Owl::Action::"T"::request{} && tp(t))))) >= 0"#,
        )?;
        let (w2, inner2) =
            strip_formerly_tp_cow(&nested_rel, "t").ok_or("expected relativized tp strip")?;
        assert_eq!(w2, 300);
        assert!(!cond_mentions_free_var(&inner2, "t"));

        let simple = extract_agg_body(
            r#"(count for (t: Timepoint). where (formerly within 1m (Owl::Action::"T"::request{} && tp(t)))) >= 0"#,
        )?;
        assert!(strip_formerly_tp(&simple, "t").is_some());
        Ok(())
    }

    #[test]
    fn r2_b_live_update_lhs_partitioned_with_global_config_disables_unbounded_cert()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema, UNPINNED_EVENT_SCHEMA};

        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Agent], resource: [Account], context: { input: {} } };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account], context: { input: {} } };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let svc_pinned = ServiceSchema::builder()
            .event_schema_str(
                r#"decision event <A>::request { pin actor: principalType(A) = principal, }"#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let svc_unpinned = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| e.to_string())?;
        let pol = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#;
        let part_cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            max_history_k: 4,
            ..AnalysisConfig::default()
        };
        let lhs = CompiledDogwoodBundle::from_source(pol, &svc_pinned, &ps, &part_cfg)
            .map_err(|e| e.to_string())?;
        let rhs = CompiledDogwoodBundle::from_source(pol, &svc_unpinned, &ps, &part_cfg)
            .map_err(|e| e.to_string())?;
        assert_eq!(lhs.engine_mode(), EngineMode::Partitioned);
        assert_eq!(rhs.engine_mode(), EngineMode::Global);

        let global_cfg = AnalysisConfig {
            engine_mode: EngineMode::Global,
            max_history_k: 4,
            ..AnalysisConfig::default()
        };
        let cert = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Equivalent,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &global_cfg,
        )
        .map_err(|e| e.to_string())?;
        assert_eq!(cert.tier, TierLevel::Tier3BoundedK(4));
        assert_eq!(
            cert.bound_certificate,
            Some(BoundCertificate::BoundedFallback { max_history_k: 4 })
        );
        Ok(())
    }

    #[test]
    fn r2_b_is_conservative_unknown_and_schedule_build_match_cone_j() {
        assert!(
            CheckOutcome::Unknown {
                reason: "platform_contract: candidate response step relies on an unencoded/temporal or denied prior request decision".into(),
            }
            .is_conservative_unknown()
        );
        assert!(
            CheckOutcome::Unknown {
                reason:
                    "单侧 RequestEnv 暂不支持 LiveUpdate(switch_at=1) 日程编码，保守降级为 Unknown"
                        .into(),
            }
            .is_conservative_unknown()
        );
        assert!(
            !CheckOutcome::Unknown {
                reason: "cvc5 solver timeout".into(),
            }
            .is_conservative_unknown()
        );

        for (d, delta) in [(1, 1), (3, 100), (13, 100), (usize::MAX, u64::MAX)] {
            assert_eq!(
                MultiplicitySlotSchedule::build(d, delta, true).full_slots_j,
                compute_integer_cone_j(d, delta)
            );
        }
    }

    #[test]
    fn r2_b_analyze_flat_condition_propagates_let_vars_and_rejects_unbound()
    -> std::result::Result<(), String> {
        use dogwood_language::temporal_ast::{CmpOp, NamedArg, Predicate};

        let let_formerly = dogwood_language::temporal_ast::parse_condition(
            r#"exists (k: Long). (k == 7 && formerly within 10m Owl::Action::"T"::request{ input.a: k })"#,
        )
        .map_err(|e| e.to_string())?;
        let mut stats = FlatFragmentStats::default();
        assert!(analyze_flat_condition(&let_formerly, &mut stats));
        assert_eq!(stats.exists_count_features(), 1);

        let let_count = dogwood_language::temporal_ast::parse_condition(
            r#"exists (k: Long). (k == 7 && (count for (t: Timepoint). where (formerly within 10m (Owl::Action::"T"::request{ input.a: k } && tp(t)))) >= 2)"#,
        )
        .map_err(|e| e.to_string())?;
        let mut stats_cnt = FlatFragmentStats::default();
        assert!(analyze_flat_condition(&let_count, &mut stats_cnt));
        assert_eq!(stats_cnt.exists_count_features(), 1);

        let let_sum = dogwood_language::temporal_ast::parse_condition(
            r#"exists (k: Long). (k == 7 && (sum a for (t: Timepoint), (a: Long). where (formerly within 10m (Owl::Action::"T"::request{ input.a: a, input.tag: k } && tp(t)))) >= 10)"#,
        )
        .map_err(|e| e.to_string())?;
        let mut stats_sum = FlatFragmentStats::default();
        assert!(analyze_flat_condition(&let_sum, &mut stats_sum));
        assert_eq!(stats_sum.sum_features(), 1);

        // Distinct `exists (k: Long)` bindings with the same name must keep distinct feature keys.
        let k1 = dogwood_language::temporal_ast::parse_condition(
            r#"exists (k: Long). (k == 1 && formerly within 10m Owl::Action::"T"::request{ input.a: k })"#,
        )
        .map_err(|e| e.to_string())?;
        let k2 = dogwood_language::temporal_ast::parse_condition(
            r#"exists (k: Long). (k == 2 && formerly within 10m Owl::Action::"T"::request{ input.a: k })"#,
        )
        .map_err(|e| e.to_string())?;
        let sp = k1.span;
        let both = Condition {
            span: sp,
            kind: ConditionKind::And {
                left: Box::new(k1),
                right: Box::new(k2),
            },
        };
        let mut stats_both = FlatFragmentStats::default();
        assert!(analyze_flat_condition(&both, &mut stats_both));
        assert_eq!(stats_both.exists_count_features(), 2);

        // Unbound `TemporalTerm::Var` must be rejected by `is_flat_scalar_term`.
        let free_cmp = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Ge,
                left: TemporalTerm::Var("free_x".into()),
                right: TemporalTerm::Integer(1),
            },
        };
        assert!(!analyze_flat_condition(
            &free_cmp,
            &mut FlatFragmentStats::default()
        ));

        let free_pred = Condition {
            span: sp,
            kind: ConditionKind::Predicate(Predicate {
                span: sp,
                namespace: vec!["Owl".into(), "Action".into()],
                action: "T".into(),
                kind: "request".into(),
                args: vec![NamedArg {
                    name: "input.a".into(),
                    value: TemporalTerm::Var("free_x".into()),
                }],
            }),
        };
        assert!(!analyze_flat_condition(
            &free_pred,
            &mut FlatFragmentStats::default()
        ));
        Ok(())
    }

    #[test]
    fn p0_1_five_leaf_exists_does_not_collapse_and_avoids_string_literal_collision()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        let mut stats = FlatFragmentStats::default();
        for k in 1..=5 {
            let src = format!(
                r#"exists (x: Long). (x == {k} && formerly within 1h Owl::Action::"Notice"::request{{ input.a: x }})"#
            );
            let cond =
                dogwood_language::temporal_ast::parse_condition(&src).map_err(|e| e.to_string())?;
            assert!(analyze_flat_condition(&cond, &mut stats));
        }
        assert_eq!(stats.exists_count_features(), 5);

        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
                action "Notice" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { a: Long } },
                };
                action "Check" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let clauses: Vec<String> = (1..=5)
            .map(|k| {
                format!(
                    r#"when temporal {{ exists (x: Long). (x == {k} && formerly within 1h Owl::Action::"Notice"::request{{ input.a: x }}) }}"#
                )
            })
            .collect();
        let pol = format!(
            r#"permit(principal is Owl::Agent, action == Owl::Action::"Check", resource is Owl::Gateway) {};"#,
            clauses.join("\n")
        );
        let cfg = AnalysisConfig::default();
        let bundle =
            CompiledDogwoodBundle::from_source(&pol, &svc, &ps, &cfg).map_err(|e| e.to_string())?;
        assert_eq!(bundle.executable_leaves().len(), 5);
        let cert = classify_bundle(&bundle, &cfg).map_err(|e| e.to_string())?;
        assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
        assert_eq!(cert.fragment, Some(DecidableFragment::FlatMultiplicity));
        let sched = cert.slot_schedule.as_ref().ok_or("missing slot schedule")?;
        assert!(
            sched.full_slots_j >= 5,
            "expected full_slots_j >= 5, got {}",
            sched.full_slots_j
        );
        assert_eq!(
            cert.bound_certificate,
            Some(BoundCertificate::ExistsCountFinite {
                bucket_count: 2,
                feature_count: 5,
                full_slots_j: 64,
            })
        );

        // Literal string `"(let-val 1)"` must never collide with `let x = 1`.
        let lit_cond = dogwood_language::temporal_ast::parse_condition(
            r#"formerly within 1h Owl::Action::"Notice"::request{ input.a: "(let-val 1)" }"#,
        )
        .map_err(|e| e.to_string())?;
        let let_int = dogwood_language::temporal_ast::parse_condition(
            r#"exists (x: Long). (x == 1 && formerly within 1h Owl::Action::"Notice"::request{ input.a: x })"#,
        )
        .map_err(|e| e.to_string())?;
        let let_str = dogwood_language::temporal_ast::parse_condition(
            r#"exists (x: String). (x == "(let-val 1)" && formerly within 1h Owl::Action::"Notice"::request{ input.a: x })"#,
        )
        .map_err(|e| e.to_string())?;
        let mut col_stats = FlatFragmentStats::default();
        assert!(analyze_flat_condition(&lit_cond, &mut col_stats));
        assert!(analyze_flat_condition(&let_int, &mut col_stats));
        assert!(analyze_flat_condition(&let_str, &mut col_stats));
        assert_eq!(col_stats.exists_count_features(), 3);
        Ok(())
    }

    #[test]
    fn p0_1_thirty_three_leaf_let_bound_sum_preserves_features_and_bound()
    -> std::result::Result<(), String> {
        let mut leaves = Vec::with_capacity(33);
        let mut stats = FlatFragmentStats::default();
        for i in 1..=33 {
            let src = format!(
                r#"exists (k: Long). (k == {i} && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{{ input.tag: k, input.amt: v }} && v >= 0 && v <= 1 && tp(t)))) >= 1)"#
            );
            let cond =
                dogwood_language::temporal_ast::parse_condition(&src).map_err(|e| e.to_string())?;
            assert!(analyze_flat_condition(&cond, &mut stats));
            leaves.push(ExecutableTemporalLeaf {
                id: format!("leaf_{i}"),
                content_hash: String::new(),
                relativized: false,
                body_span: 0..0,
                principal: LeafScopeConstraint::Any,
                resource: LeafScopeConstraint::Any,
                target_actions: Vec::new(),
                condition: cond,
                horizon_secs: 3600,
            });
        }
        assert_eq!(stats.sum_features(), 33);

        let box_analysis = derive_proven_sum_field_bounds(&leaves);
        assert_eq!(box_analysis.sum_feature_count, 33);
        assert_eq!(box_analysis.proven_sum_bounds.len(), 33);
        assert!(
            box_analysis.box_eligible,
            "unexpected ConvexBox rejection: {:?}",
            box_analysis.ineligible_reason
        );

        let cfg = AnalysisConfig::default();
        let (sched, _, _) = compute_extended_flat_schedule(&leaves, None, 1, &[], 0, &cfg)
            .ok_or("expected flat schedule")?;
        assert_eq!(sched.delta_bound, 1);
        assert!(
            sched.full_slots_j >= 33,
            "expected full_slots_j >= 33, got {}",
            sched.full_slots_j
        );
        Ok(())
    }

    #[test]
    fn p1_2_classify_bundle_without_universe_routes_bapa_and_clock_monitor()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .map_err(|e| e.to_string())?;
        let cfg = AnalysisConfig::default();

        let distinct_ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Gateway;
                entity Agent;
                action "Login" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { user: String } },
                };
                action "Alert" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let bapa_bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
            when temporal {
                exists (d: Long). (
                    (count_distinct_within(u, 1h, Owl::Action::"Login"::request{ input.user: u })) == d
                    && d >= 5
                )
            };
            "#,
            &svc,
            &distinct_ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;

        let bapa_cert = classify_bundle(&bapa_bundle, &cfg).map_err(|e| e.to_string())?;
        assert_eq!(bapa_cert.tier, TierLevel::Tier2ExactDecidable);
        assert!(matches!(
            bapa_cert.fragment,
            Some(DecidableFragment::BapaDistinct { .. })
        ));
        assert!(matches!(
            bapa_cert.bound_certificate,
            Some(BoundCertificate::BapaDistinct { .. })
        ));

        let dual_bapa_cert = classify_bundles_pair(
            &bapa_bundle,
            &bapa_bundle,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert_eq!(dual_bapa_cert.tier, TierLevel::Tier2ExactDecidable);
        assert!(matches!(
            dual_bapa_cert.fragment,
            Some(DecidableFragment::BapaDistinct { .. })
        ));

        let live_bapa_cert = classify_bundles_pair(
            &bapa_bundle,
            &bapa_bundle,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert!(!matches!(
            live_bapa_cert.fragment,
            Some(DecidableFragment::BapaDistinct { .. })
        ));

        let mtl_ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Gateway;
                entity Agent;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
                action "Tick" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let since_bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
            when temporal {
                (previous within 1s (!(!(Owl::Action::"Tick"::request{}) && !(Owl::Action::"Approve"::request{}))))
                since within 24h
                Owl::Action::"Approve"::request{}
            };
            "#,
            &svc,
            &mtl_ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;

        let since_cert = classify_bundle(&since_bundle, &cfg).map_err(|e| e.to_string())?;
        assert_eq!(since_cert.tier, TierLevel::Tier2ExactDecidable);
        assert!(matches!(
            since_cert.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ));
        Ok(())
    }

    #[test]
    fn p0_8_and_p0_12_comparison_report_marks_bounded_narrowed_and_contract_overapprox_inconclusive()
     {
        let cfg = AnalysisConfig::default();
        let env = RequestEnvSummary {
            principal: "Owl::Agent".into(),
            action: r#"Owl::Action::"Transfer""#.into(),
            resource: "Owl::Gateway".into(),
        };

        let bounded_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(8))
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 8,
                }));
        assert!(!bounded_scope.is_unbounded_global_proof());
        assert!(bounded_scope.is_bounded_or_unbounded_proof_without_narrowing());
        let bounded_rep = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: bounded_scope,
                },
            }],
        );
        assert!(!bounded_rep.passed);
        assert!(bounded_rep.inconclusive);
        assert!(bounded_rep.all_proved_allowing_bounded());
        assert!(bounded_rep.to_string().contains(": INCONCLUSIVE"));

        let narrowed_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let narrowed_scope = ProofScope::from_config(
            &narrowed_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        assert!(narrowed_scope.is_domain_narrowed());
        assert!(!narrowed_scope.is_unbounded_global_proof());
        assert!(!narrowed_scope.is_bounded_or_unbounded_proof_without_narrowing());
        let narrowed_rep = ComparisonReport::from_env_outcomes(
            ComparisonKind::Equivalent,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: narrowed_scope,
                },
            }],
        );
        assert!(!narrowed_rep.passed);
        assert!(narrowed_rep.inconclusive);
        assert!(!narrowed_rep.all_proved_allowing_bounded());
        assert!(narrowed_rep.to_string().contains(": INCONCLUSIVE"));

        let contract_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ContractOverApprox,
            TierLevel::Tier2ExactDecidable,
        );
        assert!(!contract_scope.is_unbounded_global_proof());
        assert!(!contract_scope.is_bounded_or_unbounded_proof_without_narrowing());
        let contract_rep = ComparisonReport::from_env_outcomes(
            ComparisonKind::Disjoint,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: contract_scope,
                },
            }],
        );
        assert!(!contract_rep.passed);
        assert!(contract_rep.inconclusive);
        assert!(!contract_rep.all_proved_allowing_bounded());
        assert!(contract_rep.to_string().contains(": INCONCLUSIVE"));

        let global_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ExactKnown,
            TierLevel::Tier2ExactDecidable,
        );
        assert!(global_scope.is_unbounded_global_proof());
        let pass_rep = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: global_scope,
                },
            }],
        );
        assert!(pass_rep.passed);
        assert!(!pass_rep.inconclusive);
        assert!(pass_rep.to_string().contains(": PASS"));

        let sym_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let fail_rep = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env,
                outcome: CheckOutcome::SymbolicSat {
                    scope: sym_scope,
                    required_len: 100,
                    reason: "over budget".into(),
                    witness: None,
                },
            }],
        );
        assert!(!fail_rep.passed);
        assert!(!fail_rep.inconclusive);
        assert!(fail_rep.to_string().contains(": FAIL"));
    }

    #[test]
    fn p0_4_dual_live_update_switch_at_ge_1_disables_tier0_zero_history()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema, UNPINNED_EVENT_SCHEMA};

        let svc = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let cfg = AnalysisConfig::default();
        let lhs = CompiledDogwoodBundle::from_source(
            r#"permit(principal is Owl::Agent, action == Owl::Action::"Go", resource is Owl::Gateway);"#,
            &svc,
            &ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        let rhs = CompiledDogwoodBundle::from_source(
            r#"forbid(principal is Owl::Agent, action == Owl::Action::"Go", resource is Owl::Gateway);"#,
            &svc,
            &ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert!(lhs.executable_leaves().is_empty());
        assert!(rhs.executable_leaves().is_empty());

        let cold = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Implies,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert_eq!(cold.tier, TierLevel::Tier0ZeroHistory);

        let live_0 = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Implies,
            DeploymentSchedule::LiveUpdate { switch_at: 0 },
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert_eq!(live_0.tier, TierLevel::Tier0ZeroHistory);

        let live_1 = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Implies,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert_ne!(live_1.tier, TierLevel::Tier0ZeroHistory);
        assert_eq!(live_1.tier, TierLevel::Tier2ExactDecidable);
        assert_eq!(
            live_1.fragment,
            Some(DecidableFragment::SmallTraceMem0 {
                expanded_occurrences_m: 0,
                switch_offset_s: 1,
                complete_k: 1,
            })
        );

        let mut cfg_no_mem0 = cfg;
        cfg_no_mem0.tier2.mem0_complete_k_cap = 0;
        let live_1_bounded = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Implies,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &cfg_no_mem0,
        )
        .map_err(|e| e.to_string())?;
        assert_eq!(
            live_1_bounded.tier,
            TierLevel::Tier3BoundedK(cfg_no_mem0.max_history_k)
        );
        Ok(())
    }

    #[test]
    fn r2_04_phys_history_restriction_gates_unbounded_global_proof() {
        let default_cfg = AnalysisConfig::default();
        assert_eq!(
            default_cfg.tier2.max_phys_history,
            crate::config::DEFAULT_MAX_PHYS_HISTORY
        );
        let env = RequestEnvSummary {
            principal: "Owl::Agent".into(),
            action: r#"Owl::Action::"Transfer""#.into(),
            resource: "Owl::Gateway".into(),
        };

        let global_scope = ProofScope::from_config(
            &default_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        assert_eq!(
            global_scope.max_phys_history,
            Some(crate::config::DEFAULT_MAX_PHYS_HISTORY)
        );
        assert!(!global_scope.is_phys_history_restricted());
        assert!(global_scope.is_unbounded_global_proof());
        assert!(global_scope.is_bounded_or_unbounded_proof_without_narrowing());

        for cap in [0u64, 42u64] {
            let mut restricted_cfg = AnalysisConfig::default();
            restricted_cfg.tier2.max_phys_history = cap;
            let scope = ProofScope::from_config(
                &restricted_cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            );
            assert_eq!(scope.max_phys_history, Some(cap));
            assert!(scope.is_phys_history_restricted());
            assert!(!scope.is_unbounded_global_proof());
            assert!(scope.is_bounded_or_unbounded_proof_without_narrowing());

            let rep = ComparisonReport::from_env_outcomes(
                ComparisonKind::Implies,
                vec![EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: CheckOutcome::Proved {
                        scope: scope.clone(),
                    },
                }],
            );
            assert!(!rep.passed);
            assert!(rep.inconclusive);
            assert!(rep.all_proved_allowing_bounded());

            let merged_lr = global_scope.clone().merged(scope.clone());
            let merged_rl = scope.merged(global_scope.clone());
            assert_eq!(merged_lr.max_phys_history, Some(cap));
            assert_eq!(merged_rl.max_phys_history, Some(cap));
            assert!(merged_lr.is_phys_history_restricted());
            assert!(merged_rl.is_phys_history_restricted());
            assert!(!merged_lr.is_unbounded_global_proof());
            assert!(!merged_rl.is_unbounded_global_proof());
        }
    }
}
