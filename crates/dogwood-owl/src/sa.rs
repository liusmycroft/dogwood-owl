use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use cedar_policy::EntityUid;
use cedar_policy_core::ast::{
    BinaryOp, EntityReference, Expr, ExprKind, Literal, Policy as CorePolicy,
    PrincipalOrResourceConstraint, Var,
};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::type_abbrevs::Attr;
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, CmpOp, Condition, ConditionKind, Predicate, Term as TemporalTerm,
    WithinSpec,
};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle, CompiledEnvBundle,
    CustomEnvQuery, EnvQueryMode, Error, ExecutableTemporalLeaf, ProofScope, ProviderModelTier,
    RequestEnvSummary, Result, TierLevel, TraceWitness, WitnessStatus, classify_bundle,
    solve_env_custom_query,
};
use serde::{Deserialize, Serialize};

/// 五族分层抽象坐标分类（对应数学规范 §4.1：$\mathcal L_P \times \mathcal L_A \times \mathcal L_R \times \mathcal L_C \times \mathcal L_T$）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AxisFamily {
    Principal,
    Action,
    Resource,
    Context,
    Temporal,
}

/// 时序坐标树构造形态（对应数学规范 §4.1）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TemporalLatticeKind {
    /// 同一聚合项与窗口的半开整数区间树（含缺值分支）。
    IntegerIntervalTree,
    /// 同体同域且具备蕴含证据的窗口包含链（乱序 Global 的 `previous`/`since` 禁止默认串链）。
    WindowChain,
    /// 有序 Shannon 正负条件分支。
    ShannonBranch,
    /// 静态等值、CIDR 或经核验单亲实体层级树。
    StaticTree,
}

/// 格节点的预编译符号项缓存（落实 M-2：禁止在 BFS 查询循环中重新解析或类型检查合成掩码 `PolicySet`）。
#[derive(Debug, Clone)]
pub struct CompiledPredicateTerm {
    pub node_id: usize,
    pub cedar_or_temporal_term: Term,
}

/// 单个维度树节点（下标 0 恒为 `TOP`）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LatticeNode {
    pub id: usize,
    pub label: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parent: Option<usize>,
    pub children: Vec<usize>,
}

/// 单轴有限有根树（涵盖静态四族与时序坐标）。
#[derive(Debug, Clone)]
pub struct TemporalLattice {
    pub key: String,
    pub family: AxisFamily,
    pub kind: TemporalLatticeKind,
    /// 节点 0 为顶元 `TOP`，兄弟节点指称两两互斥。
    pub nodes: Vec<LatticeNode>,
    /// 与 `nodes` 索引对应的预编译 `Term` 缓存（`None` 表示 `TOP` 恒真）。
    pub compiled_terms: Vec<Option<CompiledPredicateTerm>>,
}

impl TemporalLattice {
    /// 返回 `child <= ancestor` 是否在该维度树序中成立。
    pub fn refines(&self, mut child: usize, ancestor: usize) -> bool {
        if ancestor == 0 || child == ancestor {
            return true;
        }
        while let Some(parent) = self.nodes.get(child).and_then(|n| n.parent) {
            if parent == ancestor {
                return true;
            }
            child = parent;
        }
        false
    }
}

/// 三类暴露面摘要口径（对应数学规范 §4.4）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SigmaKind {
    /// $\Sigma_{\rm zero}$：静态四族 + Tier-0 零历史允许投影。
    Zero,
    /// $\Sigma_{\rm may}$：静态四族 + 存在共享历史的静态投影。
    May,
    /// $\Sigma_{\rm cond}$：完整五族条件暴露面 $(c_S \mid c_T)$。
    Cond,
}

impl fmt::Display for SigmaKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Zero => f.write_str("Sigma_zero"),
            Self::May => f.write_str("Sigma_may"),
            Self::Cond => f.write_str("Sigma_cond"),
        }
    }
}

/// 摘要立方体的可信标签（对应数学规范 §4.2–4.3 与决策 2A）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CubeStatus {
    /// 已取得残余 $\mathsf R_c \cap T$ 的原生重放见证，确认不可约。
    VerifiedIrreducible,
    /// 有界下界未能证真或混合残余下保守保留的覆盖立方体。
    May,
    /// 达到查询预算上限时保留的安全过近似覆盖立方体（决策 2A，零漏报）。
    BudgetCappedOverApprox,
}

/// 摘要中的单条访问立方体。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SummaryCube {
    /// 静态四族坐标标签 `c_S`。
    pub static_predicates: BTreeMap<String, String>,
    /// 时序坐标标签 `c_T`（`SigmaKind::Cond` 非空）。
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub temporal_predicates: BTreeMap<String, String>,
    pub status: CubeStatus,
    /// 是否经全域独占区域核验确认不可删（M2）。
    pub semantically_minimal: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witnesses: Vec<TraceWitness>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

/// 分层抽象查询预算配置。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AccessSummaryBudget {
    pub max_dims: usize,
    pub max_queries: usize,
}

impl Default for AccessSummaryBudget {
    fn default() -> Self {
        Self {
            max_dims: 8,
            max_queries: 512,
        }
    }
}

/// 单个 `RequestEnv` 与摘要口径的完整暴露面报告。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AccessSummaryResult {
    pub env: RequestEnvSummary,
    pub sigma_kind: SigmaKind,
    pub dimensions: Vec<String>,
    pub cubes: Vec<SummaryCube>,
    pub queries_used: usize,
    pub truncated: bool,
    /// 仅在所有保留立方体均通过全域独占点核验（M2）时为 `true`。
    pub global_minimality_certified: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
}

impl fmt::Display for AccessSummaryResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "{} @ {} (dims={}, cubes={}, queries={}, minimal={}{})",
            self.sigma_kind,
            self.env,
            self.dimensions.len(),
            self.cubes.len(),
            self.queries_used,
            self.global_minimality_certified,
            if self.truncated { ", truncated" } else { "" }
        )?;
        for (idx, cube) in self.cubes.iter().enumerate() {
            writeln!(
                f,
                "  C{}: static={:?} temporal={:?} ({:?})",
                idx + 1,
                cube.static_predicates,
                cube.temporal_predicates,
                cube.status
            )?;
        }
        Ok(())
    }
}

/// 双轨预言机（对应数学规范 §4.2）。
///
/// `over_unsat` 只在全域过近似不可满足时返回证书；`under_sat_replayed` 只返回经原生重放验真的见证。
#[derive(Debug)]
pub struct DualOracle<'a> {
    bundle: &'a CompiledDogwoodBundle,
    config: &'a AnalysisConfig,
    sigma_kind: SigmaKind,
}

enum ProbeResult {
    Unsat(ProofScope),
    Witness(TraceWitness),
    Unknown,
}

impl<'a> DualOracle<'a> {
    pub fn new(bundle: &'a CompiledDogwoodBundle, config: &'a AnalysisConfig) -> Self {
        Self {
            bundle,
            config,
            sigma_kind: SigmaKind::Cond,
        }
    }

    pub fn with_sigma_kind(
        bundle: &'a CompiledDogwoodBundle,
        config: &'a AnalysisConfig,
        sigma_kind: SigmaKind,
    ) -> Self {
        Self {
            bundle,
            config,
            sigma_kind,
        }
    }

    pub fn bundle(&self) -> &'a CompiledDogwoodBundle {
        self.bundle
    }

    pub fn config(&self) -> &'a AnalysisConfig {
        self.config
    }

    pub fn sigma_kind(&self) -> SigmaKind {
        self.sigma_kind
    }

    fn find_env_bundle(&self, env: &RequestEnvSummary) -> Result<&'a CompiledEnvBundle> {
        self.bundle
            .envs()
            .iter()
            .find(|e| e.env_summary() == env)
            .ok_or_else(|| Error::InvalidArgs(format!("策略集中不存在 RequestEnv `{env}`")))
    }

    /// 内部探测：同时返回全域 UNSAT 证书或已重放见证，减少同一立方体的重复求解。
    async fn probe_unsat_or_witness(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
        want_witness: bool,
    ) -> Result<ProbeResult> {
        let env_bundle = self.find_env_bundle(env)?;
        if *formula == Term::from(false) {
            return Ok(ProbeResult::Unsat(ProofScope::from_config(
                self.config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )));
        }

        let expected_leaves = extract_expected_leaves(self.bundle, env_bundle, formula);
        if self.sigma_kind == SigmaKind::Zero {
            let q = CustomEnvQuery {
                target_terms: vec![formula.clone()],
                mode: EnvQueryMode::ZeroHistory,
                expected_decision: None,
                expect_error: false,
                expected_leaves,
            };
            return match solve_env_custom_query(self.bundle, env_bundle, &q, self.config).await? {
                CheckOutcome::Proved { scope } => Ok(ProbeResult::Unsat(scope)),
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay =>
                {
                    Ok(ProbeResult::Witness(witness))
                }
                _ => Ok(ProbeResult::Unknown),
            };
        }

        // May / Cond：先走 Tier-1 极速全域过近似预检。
        let q1 = CustomEnvQuery {
            target_terms: vec![formula.clone()],
            mode: EnvQueryMode::OverApproxTier1,
            expected_decision: None,
            expect_error: false,
            expected_leaves: expected_leaves.clone(),
        };
        match solve_env_custom_query(self.bundle, env_bundle, &q1, self.config).await? {
            CheckOutcome::Proved { scope } => return Ok(ProbeResult::Unsat(scope)),
            CheckOutcome::Counterexample { witness }
                if witness.status == WitnessStatus::VerifiedReplay =>
            {
                return Ok(ProbeResult::Witness(witness));
            }
            _ => {}
        }

        let cert = classify_bundle(self.bundle, self.config)?;
        let exact_decidable = matches!(
            cert.tier,
            TierLevel::Tier0ZeroHistory | TierLevel::Tier2ExactDecidable
        );
        if !exact_decidable && !want_witness {
            // Tier-3 有界 UNSAT 不可当作全域 over_unsat 证书。
            return Ok(ProbeResult::Unknown);
        }

        let q2 = CustomEnvQuery {
            target_terms: vec![formula.clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: None,
            expect_error: false,
            expected_leaves,
        };
        match solve_env_custom_query(self.bundle, env_bundle, &q2, self.config).await? {
            CheckOutcome::Proved { scope }
                if scope.history_bound.is_none()
                    || matches!(
                        scope.tier_used,
                        TierLevel::Tier0ZeroHistory
                            | TierLevel::Tier1AbstractOver
                            | TierLevel::Tier2ExactDecidable
                    ) =>
            {
                Ok(ProbeResult::Unsat(scope))
            }
            CheckOutcome::Counterexample { witness }
                if witness.status == WitnessStatus::VerifiedReplay =>
            {
                Ok(ProbeResult::Witness(witness))
            }
            _ => Ok(ProbeResult::Unknown),
        }
    }

    /// 全域上界不可满足检查 `OverUNSAT(Target, psi)`：仅全域 UNSAT 返回 `Some(ProofScope)`。
    pub async fn over_unsat(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
    ) -> Result<Option<ProofScope>> {
        match self.probe_unsat_or_witness(env, formula, false).await? {
            ProbeResult::Unsat(scope) => Ok(Some(scope)),
            _ => Ok(None),
        }
    }

    /// 有界下界可满足检查 `UnderSAT_K(Target, psi)`：仅经原生 `Authorizer::submit` 重放通过返回 `Some(TraceWitness)`。
    pub async fn under_sat_replayed(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
    ) -> Result<Option<TraceWitness>> {
        match self.probe_unsat_or_witness(env, formula, true).await? {
            ProbeResult::Witness(w) => Ok(Some(w)),
            _ => Ok(None),
        }
    }
}

/// 运行五维时序分层抽象（输出 $\Sigma_{\rm zero}$、$\Sigma_{\rm may}$ 或 $\Sigma_{\rm cond}$）。
pub async fn summarize_access(
    bundle: &CompiledDogwoodBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> Result<Vec<AccessSummaryResult>> {
    config.validate()?;
    let mut results = Vec::with_capacity(bundle.envs().len());
    for env_bundle in bundle.envs() {
        let res = summarize_single_env(bundle, env_bundle, sigma_kind, budget, config).await?;
        results.push(res);
    }
    Ok(results)
}

async fn summarize_single_env(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> Result<AccessSummaryResult> {
    let env_summary = env_bundle.env_summary().clone();
    if !bundle.env_has_decision_sig(env_bundle) {
        return Ok(AccessSummaryResult {
            env: env_summary,
            sigma_kind,
            dimensions: Vec::new(),
            cubes: Vec::new(),
            queries_used: 0,
            truncated: false,
            global_minimality_certified: true,
            proof_scope: Some(ProofScope::from_config(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )),
        });
    }

    let dims = build_env_lattices(bundle, env_bundle, sigma_kind, budget.max_dims, config);
    let dim_names: Vec<String> = dims.iter().map(|d| d.key.clone()).collect();
    let oracle = DualOracle::with_sigma_kind(bundle, config, sigma_kind);
    let allow_term = env_bundle.decision_term(config.decision_mode).clone();

    let mut queued: VecDeque<Vec<usize>> = VecDeque::new();
    queued.push_back(vec![0usize; dims.len()]);
    let mut accepted: Vec<(Vec<usize>, SummaryCube)> = Vec::new();
    let mut queries_used: usize = 0;
    let mut truncated = false;
    let mut proof_scope: Option<ProofScope> = None;

    while let Some(coords) = queued.pop_front() {
        if queries_used >= budget.max_queries {
            push_budget_capped(&dims, &env_summary, coords, &mut accepted);
            while let Some(rem) = queued.pop_front() {
                push_budget_capped(&dims, &env_summary, rem, &mut accepted);
            }
            truncated = true;
            break;
        }

        let chi_c = cube_conjunction_term(&dims, &coords);
        let allow_in_c = term_factory::and(allow_term.clone(), chi_c.clone());
        queries_used += 1;
        let cached_witness = match oracle
            .probe_unsat_or_witness(&env_summary, &allow_in_c, false)
            .await?
        {
            ProbeResult::Unsat(scope) => {
                proof_scope = Some(merge_scope(proof_scope, scope));
                continue;
            }
            ProbeResult::Witness(w) => Some(w),
            ProbeResult::Unknown => None,
        };

        if queries_used >= budget.max_queries {
            push_budget_capped(&dims, &env_summary, coords, &mut accepted);
            while let Some(rem) = queued.pop_front() {
                push_budget_capped(&dims, &env_summary, rem, &mut accepted);
            }
            truncated = true;
            break;
        }

        // 检查整个立方体是否恒 Allow（chi_c && !A_P 为全域 UNSAT）。
        let deny_in_c = term_factory::and(term_factory::not(allow_term.clone()), chi_c.clone());
        queries_used += 1;
        if let Some(scope) = oracle.over_unsat(&env_summary, &deny_in_c).await? {
            proof_scope = Some(merge_scope(proof_scope, scope));
            let witness = match cached_witness {
                Some(w) => Some(w),
                None if queries_used < budget.max_queries => {
                    queries_used += 1;
                    oracle.under_sat_replayed(&env_summary, &allow_in_c).await?
                }
                None => {
                    truncated = true;
                    None
                }
            };
            let (status, witnesses) = match witness {
                Some(w) => (CubeStatus::VerifiedIrreducible, vec![w]),
                None if truncated => (CubeStatus::BudgetCappedOverApprox, Vec::new()),
                None => (CubeStatus::May, Vec::new()),
            };
            accepted.push((
                coords.clone(),
                build_summary_cube(&dims, &env_summary, &coords, status, witnesses, None),
            ));
            continue;
        }

        // 沿首个可拆维度分裂为互斥子立方体入队。
        if let Some(split_dim) = dims
            .iter()
            .enumerate()
            .find(|(d, lat)| !lat.nodes[coords[*d]].children.is_empty())
            .map(|(d, _)| d)
        {
            for &child_id in &dims[split_dim].nodes[coords[split_dim]].children {
                let mut child = coords.clone();
                child[split_dim] = child_id;
                queued.push_back(child);
            }
            continue;
        }

        // 全部维度已到叶节点仍混合 Allow/Deny：调用重放见证以保守保留覆盖立方体。
        let witness = match cached_witness {
            Some(w) => Some(w),
            None if queries_used < budget.max_queries => {
                queries_used += 1;
                oracle.under_sat_replayed(&env_summary, &allow_in_c).await?
            }
            None => {
                truncated = true;
                None
            }
        };
        let status = if truncated && witness.is_none() {
            CubeStatus::BudgetCappedOverApprox
        } else {
            CubeStatus::May
        };
        let note = Some("叶级混合放行/拒绝残余，保守保留以保证覆盖性".to_string());
        accepted.push((
            coords.clone(),
            build_summary_cube(
                &dims,
                &env_summary,
                &coords,
                status,
                witness.into_iter().collect(),
                note,
            ),
        ));
    }

    let antichain = m1_keep_maximal_antichain(&dims, accepted);
    let remaining_budget = budget.max_queries.saturating_sub(queries_used);
    let (cubes, m2_used, m2_truncated, m2_minimal) = m2_serial_prune_inner(
        &oracle,
        env_bundle,
        &dims,
        antichain,
        Some(remaining_budget),
    )
    .await?;
    queries_used += m2_used;
    truncated |= m2_truncated;

    Ok(AccessSummaryResult {
        env: env_summary,
        sigma_kind,
        dimensions: dim_names,
        cubes,
        queries_used,
        truncated,
        global_minimality_certified: m2_minimal && !truncated,
        proof_scope,
    })
}

/// M1 后置归约：按坐标树序去重、折叠完整恒放行兄弟并保留结构极大元，迁移被吸收立方体见证。
pub fn m1_keep_maximal_antichain(
    dims: &[TemporalLattice],
    accepted: Vec<(Vec<usize>, SummaryCube)>,
) -> Vec<(Vec<usize>, SummaryCube)> {
    // 1. 相同坐标去重并合并见证。
    let mut by_coords: BTreeMap<Vec<usize>, SummaryCube> = BTreeMap::new();
    for (coords, cube) in accepted {
        by_coords
            .entry(coords)
            .and_modify(|existing| merge_cube_into(existing, cube.clone()))
            .or_insert(cube);
    }

    // 2. 折叠父节点下全部互斥兄弟均为 VerifiedIrreducible 的完整分支。
    fold_complete_verified_siblings(dims, &mut by_coords);

    // 3. 过滤结构极大元，将被吸收立方体的见证迁移到覆盖它的极大元上。
    let entries: Vec<(Vec<usize>, SummaryCube)> = by_coords.into_iter().collect();
    let mut absorbed_by: Vec<Option<usize>> = vec![None; entries.len()];
    for i in 0..entries.len() {
        for j in 0..entries.len() {
            if i != j && cube_refines(dims, &entries[i].0, &entries[j].0) {
                absorbed_by[i] = Some(j);
                break;
            }
        }
    }

    let mut result_map: BTreeMap<usize, (Vec<usize>, SummaryCube)> = BTreeMap::new();
    for (idx, (coords, cube)) in entries.iter().enumerate() {
        if absorbed_by[idx].is_none() {
            result_map.insert(idx, (coords.clone(), cube.clone()));
        }
    }
    for (idx, target_opt) in absorbed_by.iter().enumerate() {
        let Some(mut target) = *target_opt else {
            continue;
        };
        while let Some(next) = absorbed_by[target] {
            target = next;
        }
        if let Some((_, keeper)) = result_map.get_mut(&target) {
            for w in &entries[idx].1.witnesses {
                if !keeper.witnesses.contains(w) {
                    keeper.witnesses.push(w.clone());
                }
            }
        }
    }
    result_map.into_values().collect()
}

/// M2 后置归约（落实 M-3）：按固定顺序**串行**更新活跃集 $\Sigma \leftarrow \Sigma \setminus \{c\}$，
/// 仅在全域 $\Omega$ 证空 $\operatorname{Excl}(c,\Sigma)$ 时删减，禁止相对初始集并行批量删减。
pub async fn m2_serial_prune_redundant(
    oracle: &DualOracle<'_>,
    env_bundle: &CompiledEnvBundle,
    dims: &[TemporalLattice],
    antichain: Vec<(Vec<usize>, SummaryCube)>,
) -> Result<(Vec<SummaryCube>, bool)> {
    let (cubes, _, _, minimal) =
        m2_serial_prune_inner(oracle, env_bundle, dims, antichain, None).await?;
    Ok((cubes, minimal))
}

async fn m2_serial_prune_inner(
    oracle: &DualOracle<'_>,
    env_bundle: &CompiledEnvBundle,
    dims: &[TemporalLattice],
    mut active: Vec<(Vec<usize>, SummaryCube)>,
    max_queries: Option<usize>,
) -> Result<(Vec<SummaryCube>, usize, bool, bool)> {
    if active.is_empty() {
        return Ok((Vec::new(), 0, false, true));
    }
    let env = env_bundle.env_summary();
    let allow_term = env_bundle.decision_term(oracle.config.decision_mode).clone();
    let mut used = 0usize;
    let mut truncated = false;

    // 按固定确定性顺序串行遍历活跃集，逐项核验 Excl(c, active)。
    let mut idx = 0usize;
    while idx < active.len() {
        let is_budget_capped = active[idx].1.status == CubeStatus::BudgetCappedOverApprox;
        if is_budget_capped {
            active[idx].1.semantically_minimal = false;
            idx += 1;
            continue;
        }

        // 若该立方体与当前活跃集其余全部立方体在坐标树上结构互斥，且已有原生重放见证，则独占点已成立。
        let disjoint_from_others = active.iter().enumerate().all(|(j, (other_coords, _))| {
            j == idx || cubes_structurally_disjoint(dims, &active[idx].0, other_coords)
        });
        let has_verified_witness = active[idx]
            .1
            .witnesses
            .iter()
            .any(|w| w.status == WitnessStatus::VerifiedReplay);
        if disjoint_from_others && has_verified_witness {
            active[idx].1.semantically_minimal = true;
            idx += 1;
            continue;
        }

        if max_queries.is_some_and(|cap| used >= cap) {
            active[idx].1.semantically_minimal = false;
            truncated = true;
            idx += 1;
            continue;
        }

        let chi_c = cube_conjunction_term(dims, &active[idx].0);
        let mut excl = term_factory::and(allow_term.clone(), chi_c);
        for (j, (other_coords, _)) in active.iter().enumerate() {
            if j != idx {
                let chi_d = cube_conjunction_term(dims, other_coords);
                excl = term_factory::and(excl, term_factory::not(chi_d));
            }
        }

        used += 1;
        match oracle.probe_unsat_or_witness(env, &excl, true).await? {
            ProbeResult::Unsat(_) => {
                // 全域 UNSAT 证明该立方体语义冗余：立即串行删减并丢弃局部见证，禁止向未核验存活立方体盲目迁移。
                active.remove(idx);
            }
            ProbeResult::Witness(w) => {
                active[idx].1.semantically_minimal = true;
                if !active[idx].1.witnesses.contains(&w) {
                    active[idx].1.witnesses.push(w);
                }
                idx += 1;
            }
            ProbeResult::Unknown => {
                active[idx].1.semantically_minimal = false;
                idx += 1;
            }
        }
    }

    let cubes: Vec<SummaryCube> = active.into_iter().map(|(_, c)| c).collect();
    let all_minimal = cubes.iter().all(|c| c.semantically_minimal);
    Ok((cubes, used, truncated, all_minimal))
}

fn cube_refines(dims: &[TemporalLattice], child: &[usize], ancestor: &[usize]) -> bool {
    child.len() == dims.len()
        && ancestor.len() == dims.len()
        && dims
            .iter()
            .enumerate()
            .all(|(i, lat)| lat.refines(child[i], ancestor[i]))
}

fn cubes_structurally_disjoint(dims: &[TemporalLattice], a: &[usize], b: &[usize]) -> bool {
    dims.iter()
        .enumerate()
        .any(|(i, lat)| !lat.refines(a[i], b[i]) && !lat.refines(b[i], a[i]))
}

fn status_rank(s: CubeStatus) -> u8 {
    match s {
        CubeStatus::VerifiedIrreducible => 2,
        CubeStatus::May => 1,
        CubeStatus::BudgetCappedOverApprox => 0,
    }
}

fn merge_cube_into(target: &mut SummaryCube, other: SummaryCube) {
    if status_rank(other.status) > status_rank(target.status) {
        target.status = other.status;
    }
    for w in other.witnesses {
        if !target.witnesses.contains(&w) {
            target.witnesses.push(w);
        }
    }
    if target.note.is_none() {
        target.note = other.note;
    }
}

struct SiblingFoldTarget {
    dim_idx: usize,
    parent_id: usize,
    parent_coords: Vec<usize>,
    sib_keys: Vec<Vec<usize>>,
}

fn fold_complete_verified_siblings(
    dims: &[TemporalLattice],
    by_coords: &mut BTreeMap<Vec<usize>, SummaryCube>,
) {
    loop {
        let mut fold_target: Option<SiblingFoldTarget> = None;
        for (coords, cube) in by_coords.iter() {
            if cube.status != CubeStatus::VerifiedIrreducible {
                continue;
            }
            for (d, lat) in dims.iter().enumerate() {
                let Some(parent_id) = lat.nodes.get(coords[d]).and_then(|n| n.parent) else {
                    continue;
                };
                let children = &lat.nodes[parent_id].children;
                if children.len() < 2 {
                    continue;
                }
                let sib_keys: Vec<Vec<usize>> = children
                    .iter()
                    .map(|&cid| {
                        let mut k = coords.clone();
                        k[d] = cid;
                        k
                    })
                    .collect();
                let all_verified = sib_keys.iter().all(|k| {
                    by_coords
                        .get(k)
                        .is_some_and(|c| c.status == CubeStatus::VerifiedIrreducible)
                });
                if all_verified {
                    let mut parent_coords = coords.clone();
                    parent_coords[d] = parent_id;
                    fold_target = Some(SiblingFoldTarget {
                        dim_idx: d,
                        parent_id,
                        parent_coords,
                        sib_keys,
                    });
                    break;
                }
            }
            if fold_target.is_some() {
                break;
            }
        }
        let Some(SiblingFoldTarget {
            dim_idx: d,
            parent_id,
            parent_coords,
            sib_keys,
        }) = fold_target
        else {
            break;
        };
        let mut merged_witnesses = Vec::new();
        let mut base_cube: Option<SummaryCube> = None;
        for sk in sib_keys {
            if let Some(c) = by_coords.remove(&sk) {
                for w in &c.witnesses {
                    if !merged_witnesses.contains(w) {
                        merged_witnesses.push(w.clone());
                    }
                }
                if base_cube.is_none() {
                    base_cube = Some(c);
                }
            }
        }
        if let Some(mut parent_cube) = base_cube {
            let lat = &dims[d];
            let target_map = if lat.family == AxisFamily::Temporal {
                &mut parent_cube.temporal_predicates
            } else {
                &mut parent_cube.static_predicates
            };
            if parent_id == 0 {
                target_map.remove(&lat.key);
            } else {
                target_map.insert(lat.key.clone(), lat.nodes[parent_id].label.clone());
            }
            parent_cube.status = CubeStatus::VerifiedIrreducible;
            parent_cube.witnesses = merged_witnesses;
            by_coords
                .entry(parent_coords)
                .and_modify(|existing| merge_cube_into(existing, parent_cube.clone()))
                .or_insert(parent_cube);
        }
    }
}

fn push_budget_capped(
    dims: &[TemporalLattice],
    env: &RequestEnvSummary,
    coords: Vec<usize>,
    accepted: &mut Vec<(Vec<usize>, SummaryCube)>,
) {
    let cube = build_summary_cube(
        dims,
        env,
        &coords,
        CubeStatus::BudgetCappedOverApprox,
        Vec::new(),
        Some("查询达到 max_queries 上限，安全过近似保留该未拆细立方体以确保零漏报".into()),
    );
    accepted.push((coords, cube));
}

fn build_summary_cube(
    dims: &[TemporalLattice],
    env: &RequestEnvSummary,
    coords: &[usize],
    status: CubeStatus,
    witnesses: Vec<TraceWitness>,
    note: Option<String>,
) -> SummaryCube {
    let mut static_predicates = BTreeMap::new();
    static_predicates.insert("action".to_string(), env.action.clone());
    let mut temporal_predicates = BTreeMap::new();
    for (dim, &node_id) in dims.iter().zip(coords.iter()) {
        if node_id == 0 {
            continue;
        }
        let label = dim.nodes[node_id].label.clone();
        if dim.family == AxisFamily::Temporal {
            temporal_predicates.insert(dim.key.clone(), label);
        } else {
            static_predicates.insert(dim.key.clone(), label);
        }
    }
    SummaryCube {
        static_predicates,
        temporal_predicates,
        status,
        semantically_minimal: false,
        witnesses,
        note,
    }
}

fn cube_conjunction_term(dims: &[TemporalLattice], coords: &[usize]) -> Term {
    let mut acc = Term::from(true);
    for (dim, &node_id) in dims.iter().zip(coords.iter()) {
        if let Some(compiled) = dim.compiled_terms.get(node_id).and_then(Option::as_ref) {
            acc = term_factory::and(acc, compiled.cedar_or_temporal_term.clone());
        }
    }
    acc
}

fn merge_scope(prev: Option<ProofScope>, next: ProofScope) -> ProofScope {
    match prev {
        None => next,
        Some(mut p) => {
            if next.tier_used > p.tier_used {
                p.tier_used = next.tier_used;
                p.history_bound = next.history_bound;
            }
            if next.provider_tier == ProviderModelTier::UninterpretedCongruence {
                p.provider_tier = ProviderModelTier::UninterpretedCongruence;
            }
            p
        }
    }
}

/// 从 `Term` 顶层合取提取对时序叶 `context.<leaf_id>` 的期望真值，供重放验证核查。
fn extract_expected_leaves(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
) -> BTreeMap<String, bool> {
    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    let ctx_term = &env_bundle.symenv().request.context;
    let mut out = BTreeMap::new();
    collect_leaf_lits(term, ctx_term, &leaf_ids, &mut out);
    out
}

fn collect_leaf_lits(
    term: &Term,
    ctx_term: &Term,
    leaf_ids: &BTreeSet<&str>,
    out: &mut BTreeMap<String, bool>,
) {
    match term {
        Term::App {
            op: Op::And, args, ..
        } => {
            for a in args.iter() {
                collect_leaf_lits(a, ctx_term, leaf_ids, out);
            }
        }
        Term::App {
            op: Op::Not, args, ..
        } if args.len() == 1 => {
            if let Some(lid) = match_leaf_get(&args[0], ctx_term, leaf_ids) {
                out.insert(lid, false);
            }
        }
        other => {
            if let Some(lid) = match_leaf_get(other, ctx_term, leaf_ids) {
                out.insert(lid, true);
            }
        }
    }
}

fn match_leaf_get(term: &Term, ctx_term: &Term, leaf_ids: &BTreeSet<&str>) -> Option<String> {
    if let Term::App {
        op: Op::RecordGet(attr),
        args,
        ..
    } = term
        && args.len() == 1
        && &args[0] == ctx_term
        && leaf_ids.contains(attr.as_str())
    {
        return Some(attr.to_string());
    }
    None
}

// ---------------------------------------------------------------------------
// 五族坐标格提取与预编译 Term 缓存（落实 M-2）
// ---------------------------------------------------------------------------

#[derive(Default)]
struct StaticAtoms {
    principal_eqs: BTreeSet<EntityUid>,
    principal_ins: BTreeSet<EntityUid>,
    resource_eqs: BTreeSet<EntityUid>,
    resource_ins: BTreeSet<EntityUid>,
    /// `(root_var, attr_path)` -> collected split points
    attr_splits: BTreeMap<(AtomRoot, Vec<String>), ScalarSplitAtoms>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AtomRoot {
    Principal,
    Resource,
    Context,
}

#[derive(Default)]
struct ScalarSplitAtoms {
    int_cuts: BTreeSet<i128>,
    str_vals: BTreeSet<String>,
    ent_vals: BTreeSet<EntityUid>,
    is_bool: bool,
}

fn build_env_lattices(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    sigma_kind: SigmaKind,
    max_dims: usize,
    config: &AnalysisConfig,
) -> Vec<TemporalLattice> {
    if max_dims == 0 {
        return Vec::new();
    }
    let symenv = env_bundle.symenv();
    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();

    let mut atoms = StaticAtoms::default();
    for policy in bundle.lowered().as_cedar().policies() {
        let pid = policy.id().to_string();
        if env_bundle.rule_match_term(&pid) == Some(Term::from(false)) {
            continue;
        }
        let core: &CorePolicy = policy.as_ref();
        collect_scope_atoms(core.principal_constraint().as_inner(), true, env_bundle, &mut atoms);
        collect_scope_atoms(core.resource_constraint().as_inner(), false, env_bundle, &mut atoms);
        if let Some(expr) = core.non_scope_constraints() {
            collect_expr_atoms(expr, env_bundle, &leaf_ids, &mut atoms);
        }
    }

    let mut temporal_dims = Vec::new();
    if sigma_kind == SigmaKind::Cond {
        temporal_dims = build_temporal_lattices(bundle, env_bundle, config);
    }

    let mut entity_dims = Vec::new();
    if let Some(lat) = build_entity_eq_lattice(
        "principal",
        AxisFamily::Principal,
        &symenv.request.principal,
        &atoms.principal_eqs,
        symenv,
    ) {
        entity_dims.push(lat);
    }
    for group in &atoms.principal_ins {
        if let Some(lat) = build_entity_in_lattice(
            "principal",
            AxisFamily::Principal,
            &symenv.request.principal,
            group,
            symenv,
        ) {
            entity_dims.push(lat);
        }
    }
    if let Some(lat) = build_entity_eq_lattice(
        "resource",
        AxisFamily::Resource,
        &symenv.request.resource,
        &atoms.resource_eqs,
        symenv,
    ) {
        entity_dims.push(lat);
    }
    for group in &atoms.resource_ins {
        if let Some(lat) = build_entity_in_lattice(
            "resource",
            AxisFamily::Resource,
            &symenv.request.resource,
            group,
            symenv,
        ) {
            entity_dims.push(lat);
        }
    }

    let mut attr_dims = Vec::new();
    for ((root, path), splits) in &atoms.attr_splits {
        if let Some(lat) = build_attr_lattice(*root, path, splits, symenv) {
            attr_dims.push(lat);
        }
    }

    // 优先保留时序维（Cond 模式），其次主体/资源维，再次上下文与属性维，受 max_dims 封顶。
    let mut dims = Vec::new();
    dims.extend(temporal_dims);
    dims.extend(entity_dims);
    dims.extend(attr_dims);
    dims.truncate(max_dims);
    dims
}

fn collect_scope_atoms(
    c: &PrincipalOrResourceConstraint,
    is_principal: bool,
    env_bundle: &CompiledEnvBundle,
    atoms: &mut StaticAtoms,
) {
    let expected_ety = if is_principal {
        env_bundle.env().principal().to_string()
    } else {
        env_bundle.env().resource().to_string()
    };
    match c {
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(uid)) => {
            if uid.entity_type().to_string() == expected_ety {
                let api_uid = EntityUid::from((**uid).clone());
                if is_principal {
                    atoms.principal_eqs.insert(api_uid);
                } else {
                    atoms.resource_eqs.insert(api_uid);
                }
            }
        }
        PrincipalOrResourceConstraint::In(EntityReference::EUID(uid))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(uid)) => {
            let api_uid = EntityUid::from((**uid).clone());
            if is_principal {
                atoms.principal_ins.insert(api_uid);
            } else {
                atoms.resource_ins.insert(api_uid);
            }
        }
        _ => {}
    }
}

fn extract_attr_chain(expr: &Expr) -> Option<(AtomRoot, Vec<String>)> {
    match expr.expr_kind() {
        ExprKind::Var(Var::Principal) => Some((AtomRoot::Principal, Vec::new())),
        ExprKind::Var(Var::Resource) => Some((AtomRoot::Resource, Vec::new())),
        ExprKind::Var(Var::Context) => Some((AtomRoot::Context, Vec::new())),
        ExprKind::GetAttr { expr: base, attr } => {
            let (root, mut path) = extract_attr_chain(base)?;
            path.push(attr.to_string());
            Some((root, path))
        }
        _ => None,
    }
}

fn collect_expr_atoms(
    expr: &Expr,
    env_bundle: &CompiledEnvBundle,
    leaf_ids: &BTreeSet<&str>,
    atoms: &mut StaticAtoms,
) {
    for sub in expr.subexpressions() {
        match sub.expr_kind() {
            ExprKind::BinaryApp { op, arg1, arg2 } => {
                handle_binary_atom(*op, arg1, arg2, env_bundle, leaf_ids, atoms);
            }
            ExprKind::GetAttr { .. } => {
                if let Some((root, path)) = extract_attr_chain(sub)
                    && !path.is_empty()
                    && !is_hoisted_ctx_path(root, &path, leaf_ids)
                    && let Some(ty) = resolve_attr_leaf_type(root, &path, env_bundle.symenv())
                    && matches!(unwrap_opt_type(&ty), TermType::Bool)
                {
                    atoms.attr_splits.entry((root, path)).or_default().is_bool = true;
                }
            }
            _ => {}
        }
    }
}

fn is_hoisted_ctx_path(root: AtomRoot, path: &[String], leaf_ids: &BTreeSet<&str>) -> bool {
    root == AtomRoot::Context
        && path
            .first()
            .is_some_and(|h| h == "providers" || leaf_ids.contains(h.as_str()))
}

fn handle_binary_atom(
    op: BinaryOp,
    arg1: &Expr,
    arg2: &Expr,
    env_bundle: &CompiledEnvBundle,
    leaf_ids: &BTreeSet<&str>,
    atoms: &mut StaticAtoms,
) {
    if op == BinaryOp::In {
        if let (Some((root, path)), ExprKind::Lit(Literal::EntityUID(uid))) =
            (extract_attr_chain(arg1), arg2.expr_kind())
            && path.is_empty()
        {
            let api_uid = EntityUid::from((**uid).clone());
            match root {
                AtomRoot::Principal => {
                    atoms.principal_ins.insert(api_uid);
                }
                AtomRoot::Resource => {
                    atoms.resource_ins.insert(api_uid);
                }
                AtomRoot::Context => {}
            }
        }
        return;
    }

    let Some((chain_expr, lit, flipped)) = (match (arg1.expr_kind(), arg2.expr_kind()) {
        (_, ExprKind::Lit(l)) => Some((arg1, l, false)),
        (ExprKind::Lit(l), _) => Some((arg2, l, true)),
        _ => None,
    }) else {
        return;
    };
    let Some((root, path)) = extract_attr_chain(chain_expr) else {
        return;
    };
    if is_hoisted_ctx_path(root, &path, leaf_ids) {
        return;
    }

    if path.is_empty() {
        if op == BinaryOp::Eq
            && let Literal::EntityUID(uid) = lit
        {
            let expected = match root {
                AtomRoot::Principal => env_bundle.env().principal().to_string(),
                AtomRoot::Resource => env_bundle.env().resource().to_string(),
                AtomRoot::Context => return,
            };
            if uid.entity_type().to_string() == expected {
                let api_uid = EntityUid::from((**uid).clone());
                if root == AtomRoot::Principal {
                    atoms.principal_eqs.insert(api_uid);
                } else {
                    atoms.resource_eqs.insert(api_uid);
                }
            }
        }
        return;
    }

    let entry = atoms.attr_splits.entry((root, path)).or_default();
    match (op, lit) {
        (BinaryOp::Eq, Literal::Bool(_)) => entry.is_bool = true,
        (BinaryOp::Eq, Literal::String(s)) => {
            entry.str_vals.insert(s.to_string());
        }
        (BinaryOp::Eq, Literal::EntityUID(uid)) => {
            entry.ent_vals.insert(EntityUid::from((**uid).clone()));
        }
        (BinaryOp::Eq, Literal::Long(n)) => {
            let v = i128::from(*n);
            entry.int_cuts.insert(v);
            entry.int_cuts.insert(v + 1);
        }
        (BinaryOp::Less, Literal::Long(n)) => {
            let v = i128::from(*n);
            // x < n -> 切点 n；n < x (x > n) -> 切点 n + 1
            entry.int_cuts.insert(if flipped { v + 1 } else { v });
        }
        (BinaryOp::LessEq, Literal::Long(n)) => {
            let v = i128::from(*n);
            // x <= n -> 切点 n + 1；n <= x (x >= n) -> 切点 n
            entry.int_cuts.insert(if flipped { v } else { v + 1 });
        }
        _ => {}
    }
}

fn unwrap_opt_type(ty: &TermType) -> &TermType {
    match ty {
        TermType::Option { ty } => ty.as_ref(),
        other => other,
    }
}

fn resolve_attr_term(root: AtomRoot, path: &[String], symenv: &SymEnv) -> Option<(Term, Option<Term>)> {
    let mut cur = match root {
        AtomRoot::Context => symenv.request.context.clone(),
        AtomRoot::Principal => {
            let TermType::Entity { ety } = symenv.request.principal.type_of() else {
                return None;
            };
            let uf = symenv.entities.attrs(&ety)?;
            term_factory::app(uf.clone(), symenv.request.principal.clone())
        }
        AtomRoot::Resource => {
            let TermType::Entity { ety } = symenv.request.resource.type_of() else {
                return None;
            };
            let uf = symenv.entities.attrs(&ety)?;
            term_factory::app(uf.clone(), symenv.request.resource.clone())
        }
    };

    let mut pres: Option<Term> = None;
    for seg in path {
        if let TermType::Option { ty } = cur.type_of() {
            let is_s = term_factory::is_some(cur.clone());
            pres = Some(match pres {
                Some(p) => term_factory::and(p, is_s),
                None => is_s,
            });
            cur = term_factory::ite(
                term_factory::is_some(cur.clone()),
                term_factory::option_get(cur),
                ty.default_literal(symenv),
            );
        }
        let TermType::Record { rty } = cur.type_of() else {
            return None;
        };
        if !rty.contains_key(seg.as_str()) {
            return None;
        }
        cur = term_factory::record_get(cur, &Attr::new(seg));
    }
    if let TermType::Option { ty } = cur.type_of() {
        let is_s = term_factory::is_some(cur.clone());
        pres = Some(match pres {
            Some(p) => term_factory::and(p, is_s),
            None => is_s,
        });
        cur = term_factory::ite(
            term_factory::is_some(cur.clone()),
            term_factory::option_get(cur),
            ty.default_literal(symenv),
        );
    }
    Some((cur, pres))
}

fn resolve_attr_leaf_type(root: AtomRoot, path: &[String], symenv: &SymEnv) -> Option<TermType> {
    resolve_attr_term(root, path, symenv).map(|(t, _)| t.type_of())
}

fn make_flat_lattice(
    key: String,
    family: AxisFamily,
    kind: TemporalLatticeKind,
    children: Vec<(String, Term)>,
) -> Option<TemporalLattice> {
    if children.is_empty() {
        return None;
    }
    let child_ids: Vec<usize> = (1..=children.len()).collect();
    let mut nodes = Vec::with_capacity(children.len() + 1);
    let mut compiled_terms = Vec::with_capacity(children.len() + 1);
    nodes.push(LatticeNode {
        id: 0,
        label: "any".to_string(),
        parent: None,
        children: child_ids,
    });
    compiled_terms.push(None);
    for (idx, (label, term)) in children.into_iter().enumerate() {
        let id = idx + 1;
        nodes.push(LatticeNode {
            id,
            label,
            parent: Some(0),
            children: Vec::new(),
        });
        compiled_terms.push(Some(CompiledPredicateTerm {
            node_id: id,
            cedar_or_temporal_term: term,
        }));
    }
    Some(TemporalLattice {
        key,
        family,
        kind,
        nodes,
        compiled_terms,
    })
}

fn build_entity_eq_lattice(
    key: &str,
    family: AxisFamily,
    var_term: &Term,
    eqs: &BTreeSet<EntityUid>,
    symenv: &SymEnv,
) -> Option<TemporalLattice> {
    if eqs.is_empty() {
        return None;
    }
    let mut branches = Vec::new();
    let mut other_guard = Term::from(true);
    for uid in eqs {
        if !symenv.entities.is_valid_entity_uid(uid) {
            continue;
        }
        let eq_t = term_factory::eq(var_term.clone(), Term::from(uid.clone()));
        other_guard = term_factory::and(other_guard, term_factory::not(eq_t.clone()));
        branches.push((format!("== {uid}"), eq_t));
    }
    if branches.is_empty() {
        return None;
    }
    branches.push(("other".to_string(), other_guard));
    make_flat_lattice(key.to_string(), family, TemporalLatticeKind::StaticTree, branches)
}

fn build_entity_in_term(var_term: &Term, group: &EntityUid, symenv: &SymEnv) -> Option<Term> {
    let TermType::Entity { ety } = var_term.type_of() else {
        return None;
    };
    if !symenv.entities.is_valid_entity_uid(group) {
        return None;
    }
    let g_term = Term::from(group.clone());
    let g_ety = group.type_name();
    let mut res = if &ety == g_ety {
        term_factory::eq(var_term.clone(), g_term.clone())
    } else {
        Term::from(false)
    };
    if let Some(anc_uf) = symenv.entities.ancestors_of_type(&ety, g_ety) {
        let anc_set = term_factory::app(anc_uf.clone(), var_term.clone());
        let mem = term_factory::set_member(g_term, anc_set);
        res = term_factory::or(res, mem);
    }
    if res == Term::from(false) {
        None
    } else {
        Some(res)
    }
}

fn build_entity_in_lattice(
    prefix: &str,
    family: AxisFamily,
    var_term: &Term,
    group: &EntityUid,
    symenv: &SymEnv,
) -> Option<TemporalLattice> {
    let in_t = build_entity_in_term(var_term, group, symenv)?;
    let not_in_t = term_factory::not(in_t.clone());
    make_flat_lattice(
        format!("{prefix} in {group}"),
        family,
        TemporalLatticeKind::ShannonBranch,
        vec![
            (format!("in {group}"), in_t),
            (format!("not in {group}"), not_in_t),
        ],
    )
}

fn build_attr_lattice(
    root: AtomRoot,
    path: &[String],
    splits: &ScalarSplitAtoms,
    symenv: &SymEnv,
) -> Option<TemporalLattice> {
    let (val_term, pres_term) = resolve_attr_term(root, path, symenv)?;
    let (root_name, family) = match root {
        AtomRoot::Principal => ("principal", AxisFamily::Principal),
        AtomRoot::Resource => ("resource", AxisFamily::Resource),
        AtomRoot::Context => ("context", AxisFamily::Context),
    };
    let key = format!("{root_name}.{}", path.join("."));
    let wrap_pres = |pred: Term| -> Term {
        match &pres_term {
            Some(p) => term_factory::and(p.clone(), pred),
            None => pred,
        }
    };

    let mut branches: Vec<(String, Term)> = Vec::new();
    let kind = match val_term.type_of() {
        TermType::Bitvec { n } if n.get() == 64 && !splits.int_cuts.is_empty() => {
            let cuts: Vec<i128> = splits
                .int_cuts
                .iter()
                .copied()
                .filter(|&c| c > i128::from(i64::MIN) && c <= i128::from(i64::MAX))
                .collect();
            if cuts.is_empty() {
                return None;
            }
            for idx in 0..=cuts.len() {
                let lo = if idx == 0 { None } else { Some(cuts[idx - 1]) };
                let hi = cuts.get(idx).copied();
                let (label, pred) = build_bv64_interval(&val_term, lo, hi);
                branches.push((label, wrap_pres(pred)));
            }
            TemporalLatticeKind::IntegerIntervalTree
        }
        TermType::Bool if splits.is_bool => {
            branches.push(("== true".into(), wrap_pres(val_term.clone())));
            branches.push(("== false".into(), wrap_pres(term_factory::not(val_term))));
            TemporalLatticeKind::StaticTree
        }
        TermType::String if !splits.str_vals.is_empty() => {
            let mut other = Term::from(true);
            for s in &splits.str_vals {
                let eq_t = term_factory::eq(val_term.clone(), Term::from(Attr::new(s)));
                other = term_factory::and(other, term_factory::not(eq_t.clone()));
                branches.push((format!("== \"{s}\""), wrap_pres(eq_t)));
            }
            branches.push(("other".into(), wrap_pres(other)));
            TemporalLatticeKind::StaticTree
        }
        TermType::Entity { .. } if !splits.ent_vals.is_empty() => {
            let mut other = Term::from(true);
            for uid in &splits.ent_vals {
                if !symenv.entities.is_valid_entity_uid(uid) {
                    continue;
                }
                let eq_t = term_factory::eq(val_term.clone(), Term::from(uid.clone()));
                other = term_factory::and(other, term_factory::not(eq_t.clone()));
                branches.push((format!("== {uid}"), wrap_pres(eq_t)));
            }
            if branches.is_empty() {
                return None;
            }
            branches.push(("other".into(), wrap_pres(other)));
            TemporalLatticeKind::StaticTree
        }
        _ => return None,
    };

    if let Some(p) = pres_term {
        branches.push(("absent".into(), term_factory::not(p)));
    }
    make_flat_lattice(key, family, kind, branches)
}

fn build_bv64_interval(val: &Term, lo: Option<i128>, hi: Option<i128>) -> (String, Term) {
    match (lo, hi) {
        (None, Some(h)) => {
            let h64 = h as i64;
            (format!("< {h64}"), term_factory::bvslt(val.clone(), Term::from(h64)))
        }
        (Some(l), None) => {
            let l64 = l as i64;
            (format!(">= {l64}"), term_factory::bvsle(Term::from(l64), val.clone()))
        }
        (Some(l), Some(h)) if l + 1 == h => {
            let l64 = l as i64;
            (format!("== {l64}"), term_factory::eq(val.clone(), Term::from(l64)))
        }
        (Some(l), Some(h)) => {
            let l64 = l as i64;
            let h64 = h as i64;
            let ge = term_factory::bvsle(Term::from(l64), val.clone());
            let lt = term_factory::bvslt(val.clone(), Term::from(h64));
            (format!("[{l64}, {h64})"), term_factory::and(ge, lt))
        }
        (None, None) => ("any".into(), Term::from(true)),
    }
}

struct AggThresholdLeaf {
    agg_key: String,
    label: String,
    non_negative: bool,
    op: CmpOp,
    lit: i64,
    leaf_term: Term,
}

struct WindowChainLeaf {
    group_key: String,
    label_prefix: String,
    window_secs: u64,
    positive_term: Term,
}

fn build_temporal_lattices(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    config: &AnalysisConfig,
) -> Vec<TemporalLattice> {
    let ctx_term = &env_bundle.symenv().request.context;
    let TermType::Record { rty } = ctx_term.type_of() else {
        return Vec::new();
    };

    let mut agg_groups: BTreeMap<String, Vec<AggThresholdLeaf>> = BTreeMap::new();
    let mut win_groups: BTreeMap<String, Vec<WindowChainLeaf>> = BTreeMap::new();
    let mut fallback_leaves: Vec<(&ExecutableTemporalLeaf, Term)> = Vec::new();

    for leaf in bundle.executable_leaves() {
        if !rty.contains_key(leaf.id.as_str()) {
            continue;
        }
        let leaf_term = term_factory::record_get(ctx_term.clone(), &Attr::new(&leaf.id));
        if let Some(info) = classify_agg_threshold_leaf(leaf, &leaf_term) {
            agg_groups
                .entry(info.agg_key.clone())
                .or_default()
                .push(info);
            continue;
        }
        if let Some(info) = classify_window_chain_leaf(leaf, &leaf_term, config.clock) {
            win_groups
                .entry(info.group_key.clone())
                .or_default()
                .push(info);
            continue;
        }
        fallback_leaves.push((leaf, leaf_term));
    }

    let mut out = Vec::new();

    // 1. 同体同窗 count/sum 阈值 -> 互斥半开整数区间树 IntegerIntervalTree。
    for (_key, group) in agg_groups {
        if let Some(lat) = build_agg_interval_lattice(&group) {
            out.push(lat);
        }
    }

    // 2. 同体可证单调多窗 -> WindowChain；单窗则构造有序 ShannonBranch。
    for (_key, mut group) in win_groups {
        group.sort_by_key(|g| g.window_secs);
        // 合并相同窗口的重复叶。
        let mut by_win: BTreeMap<u64, Vec<Term>> = BTreeMap::new();
        let label_prefix = group[0].label_prefix.clone();
        for item in group {
            by_win
                .entry(item.window_secs)
                .or_default()
                .push(item.positive_term);
        }
        let ordered: Vec<(u64, Vec<Term>)> = by_win.into_iter().collect();
        if ordered.len() >= 2 {
            let mut branches = Vec::with_capacity(ordered.len() + 1);
            for stratum in 0..=ordered.len() {
                let mut t = Term::from(true);
                for (i, (_, terms)) in ordered.iter().enumerate() {
                    for pt in terms {
                        let lit = if i >= stratum {
                            pt.clone()
                        } else {
                            term_factory::not(pt.clone())
                        };
                        t = term_factory::and(t, lit);
                    }
                }
                let label = if stratum == 0 {
                    format!("within {}s", ordered[0].0)
                } else if stratum == ordered.len() {
                    format!("!within {}s", ordered[ordered.len() - 1].0)
                } else {
                    format!(
                        "within {}s && !within {}s",
                        ordered[stratum].0,
                        ordered[stratum - 1].0
                    )
                };
                branches.push((label, t));
            }
            if let Some(lat) = make_flat_lattice(
                format!("temporal:{label_prefix}"),
                AxisFamily::Temporal,
                TemporalLatticeKind::WindowChain,
                branches,
            ) {
                out.push(lat);
            }
        } else {
            let (w, terms) = &ordered[0];
            let pos = terms
                .iter()
                .cloned()
                .fold(Term::from(true), term_factory::and);
            let neg = term_factory::not(pos.clone());
            if let Some(lat) = make_flat_lattice(
                format!("temporal:{label_prefix}@{w}s"),
                AxisFamily::Temporal,
                TemporalLatticeKind::ShannonBranch,
                vec![(format!("within {w}s"), pos), (format!("!within {w}s"), neg)],
            ) {
                out.push(lat);
            }
        }
    }

    // 3. 其余时序叶 -> 有序正负 ShannonBranch。
    for (leaf, leaf_term) in fallback_leaves {
        let neg = term_factory::not(leaf_term.clone());
        if let Some(lat) = make_flat_lattice(
            format!("temporal:{}", leaf.id),
            AxisFamily::Temporal,
            TemporalLatticeKind::ShannonBranch,
            vec![("true".into(), leaf_term), ("false".into(), neg)],
        ) {
            out.push(lat);
        }
    }

    out
}

fn build_agg_interval_lattice(group: &[AggThresholdLeaf]) -> Option<TemporalLattice> {
    let mut cuts: BTreeSet<i128> = BTreeSet::new();
    for item in group {
        let v = i128::from(item.lit);
        match item.op {
            CmpOp::Lt | CmpOp::Ge => {
                cuts.insert(v);
            }
            CmpOp::Le | CmpOp::Gt => {
                cuts.insert(v + 1);
            }
            CmpOp::Eq | CmpOp::NotEq => {
                cuts.insert(v);
                cuts.insert(v + 1);
            }
        }
    }
    let non_neg = group.iter().all(|g| g.non_negative);
    let cut_vec: Vec<i128> = cuts
        .into_iter()
        .filter(|&c| !non_neg || c > 0)
        .collect();
    if cut_vec.is_empty() {
        return None;
    }

    let mut branches = Vec::with_capacity(cut_vec.len() + 1);
    for idx in 0..=cut_vec.len() {
        let lo = if idx == 0 {
            if non_neg { Some(0) } else { None }
        } else {
            Some(cut_vec[idx - 1])
        };
        let hi = cut_vec.get(idx).copied();
        let sample = match (lo, hi) {
            (Some(l), _) => l,
            (None, Some(h)) => h - 1,
            (None, None) => 0,
        };
        let mut t = Term::from(true);
        for item in group {
            let holds = eval_int_cmp(sample, item.op, i128::from(item.lit));
            let lit = if holds {
                item.leaf_term.clone()
            } else {
                term_factory::not(item.leaf_term.clone())
            };
            t = term_factory::and(t, lit);
        }
        let label = match (lo, hi) {
            (None, Some(h)) => format!("< {h}"),
            (Some(0), Some(h)) if non_neg => format!("< {h}"),
            (Some(l), None) => format!(">= {l}"),
            (Some(l), Some(h)) if l + 1 == h => format!("== {l}"),
            (Some(l), Some(h)) => format!("[{l}, {h})"),
            (None, None) => "any".into(),
        };
        branches.push((label, t));
    }

    make_flat_lattice(
        format!("temporal:{}", group[0].label),
        AxisFamily::Temporal,
        TemporalLatticeKind::IntegerIntervalTree,
        branches,
    )
}

fn eval_int_cmp(lhs: i128, op: CmpOp, rhs: i128) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::NotEq => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        other => other,
    }
}

fn negate_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::NotEq,
        CmpOp::NotEq => CmpOp::Eq,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

fn classify_agg_threshold_leaf(
    leaf: &ExecutableTemporalLeaf,
    leaf_term: &Term,
) -> Option<AggThresholdLeaf> {
    let (cond, neg) = match &leaf.condition.kind {
        ConditionKind::Not { inner } => (inner.as_ref(), true),
        _ => (&leaf.condition, false),
    };
    let (agg, mut op, lit) = extract_agg_cmp(cond)?;
    if neg {
        op = negate_cmp(op);
    }
    let non_negative = matches!(&agg.kind, AggExprKind::Count { .. });
    let agg_key = canonical_agg_sig(agg);
    let label = short_agg_label(agg);
    Some(AggThresholdLeaf {
        agg_key,
        label,
        non_negative,
        op,
        lit,
        leaf_term: leaf_term.clone(),
    })
}

fn extract_agg_cmp(cond: &Condition) -> Option<(&AggExpr, CmpOp, i64)> {
    match &cond.kind {
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TemporalTerm::Agg(agg), TemporalTerm::Integer(n)) => Some((agg, *op, *n)),
            (TemporalTerm::Integer(n), TemporalTerm::Agg(agg)) => Some((agg, flip_cmp(*op), *n)),
            _ => None,
        },
        ConditionKind::Exists { var, body } => {
            let ConditionKind::And { left, right } = &body.kind else {
                return None;
            };
            let ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: bl,
                right: br,
            } = &left.kind
            else {
                return None;
            };
            let agg = match (bl, br) {
                (TemporalTerm::Agg(a), TemporalTerm::Var(v)) if v == var.name() => a.as_ref(),
                (TemporalTerm::Var(v), TemporalTerm::Agg(a)) if v == var.name() => a.as_ref(),
                _ => return None,
            };
            let ConditionKind::Comparison {
                op,
                left: cl,
                right: cr,
            } = &right.kind
            else {
                return None;
            };
            match (cl, cr) {
                (TemporalTerm::Var(v), TemporalTerm::Integer(n)) if v == var.name() => {
                    Some((agg, *op, *n))
                }
                (TemporalTerm::Integer(n), TemporalTerm::Var(v)) if v == var.name() => {
                    Some((agg, flip_cmp(*op), *n))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn classify_window_chain_leaf(
    leaf: &ExecutableTemporalLeaf,
    leaf_term: &Term,
    clock: ClockDiscipline,
) -> Option<WindowChainLeaf> {
    let (cond, negated) = match &leaf.condition.kind {
        ConditionKind::Not { inner } => (inner.as_ref(), true),
        _ => (&leaf.condition, false),
    };
    let positive_term = if negated {
        term_factory::not(leaf_term.clone())
    } else {
        leaf_term.clone()
    };
    let allow_mono_ordered = clock != ClockDiscipline::Arrival || !leaf.relativized;
    match &cond.kind {
        ConditionKind::Formerly { within, body } => {
            let w = within_concrete_u64(within)?;
            Some(WindowChainLeaf {
                group_key: format!("F|{}", canonical_cond_sig(body)),
                label_prefix: format!("formerly({})", short_cond_label(body)),
                window_secs: w,
                positive_term,
            })
        }
        ConditionKind::Previous { within, body } if allow_mono_ordered => {
            let w = within_concrete_u64(within)?;
            Some(WindowChainLeaf {
                group_key: format!("P|{}", canonical_cond_sig(body)),
                label_prefix: format!("previous({})", short_cond_label(body)),
                window_secs: w,
                positive_term,
            })
        }
        ConditionKind::Since {
            left,
            within,
            right,
        } if allow_mono_ordered => {
            let w = within_concrete_u64(within)?;
            Some(WindowChainLeaf {
                group_key: format!(
                    "S|{}|{}",
                    canonical_cond_sig(left),
                    canonical_cond_sig(right)
                ),
                label_prefix: format!(
                    "since({},{})",
                    short_cond_label(left),
                    short_cond_label(right)
                ),
                window_secs: w,
                positive_term,
            })
        }
        _ => None,
    }
}

fn within_concrete_u64(within: &WithinSpec) -> Option<u64> {
    let WithinSpec::Concrete(iv) = within else {
        return None;
    };
    let secs = iv.checked_seconds()?;
    if secs <= 0 {
        None
    } else {
        Some(secs as u64)
    }
}

fn canonical_agg_sig(agg: &AggExpr) -> String {
    canonical_agg_sig_env(agg, &mut Vec::new())
}

fn canonical_agg_sig_env(agg: &AggExpr, env: &mut Vec<String>) -> String {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            let base = env.len();
            let mut vs = Vec::with_capacity(for_vars.len());
            for (offset, v) in for_vars.iter().enumerate() {
                env.push(v.name().to_string());
                vs.push(format!("_bv{}:{}", base + offset, v.ty.render()));
            }
            let body_sig = canonical_cond_sig_env(body, env);
            env.truncate(base);
            format!("cnt[{}]({})", vs.join(","), body_sig)
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            let base = env.len();
            let mut vs = Vec::with_capacity(for_vars.len());
            for (offset, v) in for_vars.iter().enumerate() {
                env.push(v.name().to_string());
                vs.push(format!("_bv{}:{}", base + offset, v.ty.render()));
            }
            let bv_sig = lookup_alpha_var(env, bound_var.name());
            let body_sig = canonical_cond_sig_env(body, env);
            env.truncate(base);
            format!("sum({bv_sig})[{}]({body_sig})", vs.join(","))
        }
        AggExprKind::Call(c) => format!("call({})", c.name),
    }
}

fn lookup_alpha_var(env: &[String], name: &str) -> String {
    env.iter()
        .rposition(|bound| bound == name)
        .map(|idx| format!("_bv{idx}"))
        .unwrap_or_else(|| name.to_string())
}

fn short_agg_label(agg: &AggExpr) -> String {
    match &agg.kind {
        AggExprKind::Count { body, .. } => format!("count({})", short_cond_label(body)),
        AggExprKind::Sum {
            bound_var, body, ..
        } => format!("sum({}, {})", bound_var.name(), short_cond_label(body)),
        AggExprKind::Call(c) => c.name.clone(),
    }
}

fn short_cond_label(cond: &Condition) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => format!("{}::{}", p.action, p.kind),
        ConditionKind::Formerly { within, body } => {
            let w = within_concrete_u64(within).unwrap_or(0);
            format!("{}@{w}s", short_cond_label(body))
        }
        ConditionKind::And { left, right } => {
            if matches!(left.kind, ConditionKind::Tp { .. }) {
                short_cond_label(right)
            } else if matches!(right.kind, ConditionKind::Tp { .. }) {
                short_cond_label(left)
            } else {
                format!("{}&&{}", short_cond_label(left), short_cond_label(right))
            }
        }
        ConditionKind::Not { inner } => format!("!{}", short_cond_label(inner)),
        _ => "cond".to_string(),
    }
}

fn canonical_cond_sig(cond: &Condition) -> String {
    canonical_cond_sig_env(cond, &mut Vec::new())
}

fn canonical_cond_sig_env(cond: &Condition, env: &mut Vec<String>) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => canonical_pred_sig_env(p, env),
        ConditionKind::And { left, right } => format!(
            "(&& {} {})",
            canonical_cond_sig_env(left, env),
            canonical_cond_sig_env(right, env)
        ),
        ConditionKind::Or { left, right } => format!(
            "(|| {} {})",
            canonical_cond_sig_env(left, env),
            canonical_cond_sig_env(right, env)
        ),
        ConditionKind::Not { inner } => format!("(! {})", canonical_cond_sig_env(inner, env)),
        ConditionKind::Formerly { within, body } => format!(
            "(F {:?} {})",
            within_concrete_u64(within),
            canonical_cond_sig_env(body, env)
        ),
        ConditionKind::Previous { within, body } => format!(
            "(P {:?} {})",
            within_concrete_u64(within),
            canonical_cond_sig_env(body, env)
        ),
        ConditionKind::Since {
            left,
            within,
            right,
        } => format!(
            "(S {:?} {} {})",
            within_concrete_u64(within),
            canonical_cond_sig_env(left, env),
            canonical_cond_sig_env(right, env)
        ),
        ConditionKind::Comparison { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_sig_env(left, env),
            canonical_term_sig_env(right, env)
        ),
        ConditionKind::Tp { var } => format!("(tp {})", lookup_alpha_var(env, var.name())),
        ConditionKind::Exists { var, body } => {
            let idx = env.len();
            env.push(var.name().to_string());
            let body_sig = canonical_cond_sig_env(body, env);
            env.pop();
            format!("(E _bv{idx}:{} {body_sig})", var.ty.render())
        }
        other => format!("{other:?}"),
    }
}

fn canonical_pred_sig_env(p: &Predicate, env: &mut Vec<String>) -> String {
    let mut args: Vec<String> = p
        .args
        .iter()
        .map(|a| format!("{}={}", a.name, canonical_term_sig_env(&a.value, env)))
        .collect();
    args.sort();
    format!(
        "{}::{}::{}[{}]",
        p.namespace.join("::"),
        p.action,
        p.kind,
        args.join(",")
    )
}

fn canonical_term_sig_env(term: &TemporalTerm, env: &mut Vec<String>) -> String {
    match term {
        TemporalTerm::Var(name) => format!("Var({})", lookup_alpha_var(env, name)),
        TemporalTerm::Array(items) => {
            let elems: Vec<String> = items
                .iter()
                .map(|it| canonical_term_sig_env(it, env))
                .collect();
            format!("[{}]", elems.join(","))
        }
        TemporalTerm::Agg(agg) => canonical_agg_sig_env(agg, env),
        TemporalTerm::Arith { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_sig_env(left, env),
            canonical_term_sig_env(right, env)
        ),
        other => format!("{other:?}"),
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use dogwood_language::{PolicySchema, ServiceSchema};

    use super::*;

    fn fixture_dir(rel: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures")
            .join(rel)
    }

    fn load_fixture_bundle(rel: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
        let dir = fixture_dir(rel);
        let schema_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读 schema");
        let events_src = fs::read_to_string(dir.join("events.dwschema")).expect("读 events");
        let pol_src = fs::read_to_string(dir.join("policies.dw")).expect("读 policies");
        let policy_schema = PolicySchema::from_cedarschema_str(&schema_src).expect("解析 schema");
        let service_schema = ServiceSchema::builder()
            .event_schema_str(&events_src)
            .build()
            .expect("构建 service schema");
        CompiledDogwoodBundle::from_source(&pol_src, &service_schema, &policy_schema, cfg)
            .expect("编译夹具策略成功")
    }

    #[tokio::test]
    async fn sa_fixture01_zero_may_cond_separation() {
        let cfg = AnalysisConfig::default();
        let bundle = load_fixture_bundle("01_zero_history_cold_start", &cfg);
        let budget = AccessSummaryBudget::default();

        // Sigma_zero：Read 放行，Transfer 因空历史审批叶为假被剪枝。
        let zero = summarize_access(&bundle, SigmaKind::Zero, &budget, &cfg)
            .await
            .expect("Sigma_zero 求解成功");
        let z_read = zero
            .iter()
            .find(|r| r.env.action.contains("Read"))
            .expect("含 Read 环境");
        let z_transfer = zero
            .iter()
            .find(|r| r.env.action.contains("Transfer"))
            .expect("含 Transfer 环境");
        assert_eq!(z_read.cubes.len(), 1);
        assert_eq!(z_read.cubes[0].status, CubeStatus::VerifiedIrreducible);
        assert!(z_read.global_minimality_certified);
        assert!(z_transfer.cubes.is_empty(), "Transfer 在空历史下必须为空");

        // Sigma_may：Transfer 在存在历史下可达。
        let may = summarize_access(&bundle, SigmaKind::May, &budget, &cfg)
            .await
            .expect("Sigma_may 求解成功");
        let m_transfer = may
            .iter()
            .find(|r| r.env.action.contains("Transfer"))
            .expect("含 Transfer 环境");
        assert_eq!(m_transfer.cubes.len(), 1);
        assert!(
            m_transfer.cubes[0]
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay),
            "Sigma_may 的 Transfer 应带原生重放见证"
        );

        // Sigma_cond：Transfer 保留完整五维条件立方体并剪除负分支。
        let cond = summarize_access(&bundle, SigmaKind::Cond, &budget, &cfg)
            .await
            .expect("Sigma_cond 求解成功");
        let c_transfer = cond
            .iter()
            .find(|r| r.env.action.contains("Transfer"))
            .expect("含 Transfer 环境");
        assert_eq!(c_transfer.cubes.len(), 1);
        assert_eq!(c_transfer.cubes[0].status, CubeStatus::VerifiedIrreducible);
        assert!(!c_transfer.cubes[0].temporal_predicates.is_empty());
        assert!(c_transfer.global_minimality_certified);
    }

    #[tokio::test]
    async fn sa_decision_2a_budget_capped_over_approx_zero_fn() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { level: Long } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.level >= 10 };
            permit(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource)
            when { context.input.level < 5 };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");

        // 预算极小（max_queries = 1）：必须不报错，置 truncated = true，保留 budget-capped-over-approx。
        let tight_budget = AccessSummaryBudget {
            max_dims: 8,
            max_queries: 1,
        };
        let res = summarize_access(&bundle, SigmaKind::Cond, &tight_budget, &cfg)
            .await
            .expect("超预算严禁返回错误");
        assert_eq!(res.len(), 1);
        let summary = &res[0];
        assert!(summary.truncated, "触顶必须置 truncated = true");
        assert!(!summary.global_minimality_certified);
        assert!(!summary.cubes.is_empty(), "预算封顶必须保留未拆细立方体实现零漏报");
        assert!(
            summary
                .cubes
                .iter()
                .all(|c| c.status == CubeStatus::BudgetCappedOverApprox)
        );
        let json = serde_json::to_string(summary).expect("JSON 序列化成功");
        assert!(
            json.contains("\"budget-capped-over-approx\""),
            "CubeStatus::BudgetCappedOverApprox 必须序列化为 budget-capped-over-approx: {json}"
        );
    }

    #[tokio::test]
    async fn sa_m1_antichain_folding_and_m2_serial_pruning_preserves_coverage() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { tag: String } }
                };
            }
        "#;
        // 仅允许 principal == alice && tag == "a"：
        // 立方体 c1 = (principal == alice, TOP) 与 c2 = (TOP, tag == "a") 构成结构反链，
        // 但允许交集完全重合；串行 M2 删去 c1 后必须保留 c2（若并行批量删减会错删二者丢失覆盖性）。
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.tag == "a" };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");
        let env_bundle = &bundle.envs()[0];
        let dims = build_env_lattices(&bundle, env_bundle, SigmaKind::Cond, 8, &cfg);
        assert_eq!(dims.len(), 2, "应提取 principal 与 context.input.tag 两维");

        let env_sum = env_bundle.env_summary().clone();
        // M1 测试：构造重复坐标 + 被覆盖子立方体，验证仅保留结构极大元。
        let c1 = build_summary_cube(&dims, &env_sum, &[1, 0], CubeStatus::May, vec![], None);
        let c2 = build_summary_cube(&dims, &env_sum, &[0, 1], CubeStatus::May, vec![], None);
        let c_sub = build_summary_cube(&dims, &env_sum, &[1, 1], CubeStatus::May, vec![], None);
        let antichain = m1_keep_maximal_antichain(
            &dims,
            vec![(vec![1, 0], c1), (vec![0, 1], c2), (vec![1, 1], c_sub)],
        );
        assert_eq!(antichain.len(), 2, "M1 应吸收 [1,1] 并保留极大反链 [1,0] 与 [0,1]");

        // M2 串行测试：语义重合的 [1,0] 与 [0,1] 只能删去其一，必须保留另一条以确保覆盖性。
        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let (pruned, certified) =
            m2_serial_prune_redundant(&oracle, env_bundle, &dims, antichain)
                .await
                .expect("串行 M2 执行成功");
        assert_eq!(pruned.len(), 1, "串行 M2 删去冗余立方体后必须保留 1 条以保持覆盖");
        assert!(certified, "剩余唯一立方体具备真实独占见证，全局极小性成立");
    }

    #[test]
    fn sa_temporal_interval_tree_window_chain_and_arrival_guardrail() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Acc;
                action "Approve" appliesTo { principal: [Agent], resource: [Acc] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Acc] };
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Demo::Action::"Transfer", resource)
            when {
                temporal { formerly within 5m Demo::Action::"Approve"::request{} }
                || temporal { formerly within 1h Demo::Action::"Approve"::request{} }
            };
            forbid(principal, action == Demo::Action::"Transfer", resource)
            when {
                temporal {
                    exists (n: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Demo::Action::"Transfer"::request{} && tp(t))
                        )) == n && n >= 100
                    )
                }
                || temporal {
                    exists (n: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Demo::Action::"Transfer"::request{} && tp(t))
                        )) == n && n >= 500
                    )
                }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("含 Transfer 环境");
        let dims = build_env_lattices(&bundle, transfer_env, SigmaKind::Cond, 8, &cfg);
        assert!(
            dims.iter()
                .any(|d| d.kind == TemporalLatticeKind::WindowChain && d.nodes.len() == 4),
            "同体双窗 formerly 应构造 3 层互斥 WindowChain（含 TOP 共 4 节点）"
        );
        assert!(
            dims.iter()
                .any(|d| d.kind == TemporalLatticeKind::IntegerIntervalTree && d.nodes.len() == 4),
            "同体同窗双阈值 count 应构造 3 段半开整数区间树（<100, [100,500), >=500）"
        );

        // Arrival 乱序模式下 relativized previous 严禁按窗长串链为 WindowChain。
        let prev_pol = r#"
            permit(principal, action == Demo::Action::"Transfer", resource)
            when {
                temporal { previous within 5s Demo::Action::"Approve"::request{} }
                || temporal { previous within 10s Demo::Action::"Approve"::request{} }
            };
        "#;
        let arr_cfg = AnalysisConfig {
            clock: ClockDiscipline::Arrival,
            ..AnalysisConfig::default()
        };
        let arr_bundle =
            CompiledDogwoodBundle::from_source(prev_pol, &ss, &ps, &arr_cfg).expect("编译成功");
        let arr_env = arr_bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("含 Transfer 环境");
        let arr_dims = build_env_lattices(&arr_bundle, arr_env, SigmaKind::Cond, 8, &arr_cfg);
        assert!(
            arr_dims.iter().all(|d| d.kind != TemporalLatticeKind::WindowChain),
            "Arrival 乱序模式相对化 previous 禁止默认串链为 WindowChain"
        );
    }

    #[tokio::test]
    async fn regression_c1_m2_no_blind_witness_migration_forging_minimality() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { tag: String } }
                };
            }
        "#;
        // 规则 1 仅放行 alice && tag=="a"；规则 2 含 Tier-3 since 永假条件（Observe-Before-Decide 使当前步为 Read）。
        // 构造反链 [c0=(alice,TOP), c1=(bob,"b"), c2=(TOP,"a")]：c0 被 c2 覆盖且持 alice 的已重放见证；
        // M2 删去 c0 后严禁将其见证盲目迁入与 c2 互斥的空立方体 c1，避免 c1 逃逸或伪造全局极小性证书。
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.tag == "a" };
            permit(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource)
            when {
                context.input.tag == "b"
                && temporal {
                    !(Demo::Action::"Read"::request{}) since within 10s Demo::Action::"Approve"::request{}
                }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");
        let read_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Read"))
            .expect("含 Read 环境");
        let dims = build_env_lattices(&bundle, read_env, SigmaKind::May, 8, &cfg);
        let p_dim = dims
            .iter()
            .position(|d| d.family == AxisFamily::Principal)
            .expect("含 principal 维");
        let c_dim = dims
            .iter()
            .position(|d| d.family == AxisFamily::Context)
            .expect("含 tag 维");
        let alice_node = dims[p_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("alice"))
            .expect("含 alice 节点")
            .id;
        let bob_node = dims[p_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("bob"))
            .expect("含 bob 节点")
            .id;
        let tag_a = dims[c_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("\"a\""))
            .expect("含 tag=a 节点")
            .id;
        let tag_b = dims[c_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("\"b\""))
            .expect("含 tag=b 节点")
            .id;

        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::May);
        let env_sum = read_env.env_summary();
        let mut c0_coords = vec![0usize; dims.len()];
        c0_coords[p_dim] = alice_node;
        let mut c1_coords = vec![0usize; dims.len()];
        c1_coords[p_dim] = bob_node;
        c1_coords[c_dim] = tag_b;
        let mut c2_coords = vec![0usize; dims.len()];
        c2_coords[c_dim] = tag_a;

        let allow_c0 = term_factory::and(
            read_env.decision_term(cfg.decision_mode).clone(),
            cube_conjunction_term(&dims, &c0_coords),
        );
        let w0 = oracle
            .under_sat_replayed(env_sum, &allow_c0)
            .await
            .expect("求见证成功")
            .expect("c0 具备真实重放见证");
        assert_eq!(w0.status, WitnessStatus::VerifiedReplay);

        let c0 = build_summary_cube(&dims, env_sum, &c0_coords, CubeStatus::May, vec![w0], None);
        let c1 = build_summary_cube(&dims, env_sum, &c1_coords, CubeStatus::May, vec![], None);
        let c2 = build_summary_cube(&dims, env_sum, &c2_coords, CubeStatus::May, vec![], None);

        let (pruned, certified) = m2_serial_prune_redundant(
            &oracle,
            read_env,
            &dims,
            vec![(c0_coords, c0), (c1_coords, c1), (c2_coords, c2)],
        )
        .await
        .expect("M2 执行成功");

        assert!(!certified, "未证空的 Tier-3 立方体 c1 不可签发全局极小性证书");
        let c1_after = pruned
            .iter()
            .find(|c| {
                c.static_predicates
                    .values()
                    .any(|v| v.contains("bob"))
            })
            .expect("Tier-3 保守保留 c1");
        assert!(
            !c1_after.semantically_minimal,
            "c1 不应因错误迁移见证而短路置 semantically_minimal = true"
        );
        assert!(
            c1_after.witnesses.is_empty(),
            "严禁向不匹配的 c1 迁移 c0 的 alice 见证"
        );
    }

    #[tokio::test]
    async fn regression_m1_alpha_norm_binders_and_explicit_m2_env() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity AgentA;
                entity AgentB;
                entity Doc;
                action "Read" appliesTo {
                    principal: [AgentA, AgentB],
                    resource: [Doc]
                };
            }
        "#;
        // 两条规则使用不同局部绑定变量名 (t1,n1) vs (t2,n2)：α-归一化须合并为单一 IntegerIntervalTree。
        let pol_src = r#"
            permit(principal is Demo::AgentA, action == Demo::Action::"Read", resource)
            when temporal {
                exists (n1: Long). (
                    (count for (t1: Timepoint). where (
                        formerly within 1h (Demo::Action::"Read"::request{} && tp(t1))
                    )) == n1 && n1 >= 10
                )
            };
            forbid(principal is Demo::AgentA, action == Demo::Action::"Read", resource)
            when temporal {
                exists (n2: Long). (
                    (count for (t2: Timepoint). where (
                        formerly within 1h (Demo::Action::"Read"::request{} && tp(t2))
                    )) == n2 && n2 >= 50
                )
            };
            permit(principal == Demo::AgentB::"b1", action == Demo::Action::"Read", resource);
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");

        let env_a = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().principal.contains("AgentA"))
            .expect("含 AgentA 环境");
        let dims_a = build_env_lattices(&bundle, env_a, SigmaKind::Cond, 8, &cfg);
        assert!(
            dims_a
                .iter()
                .any(|d| d.kind == TemporalLatticeKind::IntegerIntervalTree && d.nodes.len() == 4),
            "不同局部绑定变量名 t1/t2 的同体聚合须经 α-归一化合并为单一 3 段区间树"
        );

        // 同动作多主体类型场景：显式向 M2 传入 AgentB 环境，验证不串用 AgentA 环境。
        let env_b = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().principal.contains("AgentB"))
            .expect("含 AgentB 环境");
        let dims_b = build_env_lattices(&bundle, env_b, SigmaKind::Cond, 8, &cfg);
        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let top_cube = build_summary_cube(
            &dims_b,
            env_b.env_summary(),
            &vec![0usize; dims_b.len()],
            CubeStatus::May,
            vec![],
            None,
        );
        let (pruned, certified) = m2_serial_prune_redundant(
            &oracle,
            env_b,
            &dims_b,
            vec![(vec![0usize; dims_b.len()], top_cube)],
        )
        .await
        .expect("显式 env_bundle M2 执行成功");
        assert_eq!(pruned.len(), 1);
        assert!(certified);
        assert!(
            pruned[0].witnesses[0]
                .events
                .last()
                .and_then(|e| e.principal.as_deref())
                .is_some_and(|p| p.contains("AgentB::\"b1\"")),
            "显式传入 AgentB 环境必须产出 AgentB::\"b1\" 见证"
        );
    }
}
