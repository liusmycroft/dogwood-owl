use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::sync::{Mutex, MutexGuard};

use cedar_policy::{RequestEnv, Validator};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::term_factory;
use cedar_policy_symcc::term_type::TermType;
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, CompiledEnvBundle, CustomEnvQuery,
    DecisionKind, EnvCustomQuerySession, EnvQueryMode, Error, ProofScope, ProviderModelTier,
    RequestEnvSummary, Result, SessionMetrics, TierLevel, TraceWitness, UnsatCoreStatus,
    WitnessStatus, solve_env_custom_query_with_session,
};

use super::ceiling::collect_required_entity_attr_has_tests_for_env;
use super::enhancements::{
    MinimalityCertificate, MinimalityMode, RefineDecision, ancestor_lift_candidates,
    build_dim_exclusion_assumptions, compute_deepest_coords,
    compute_dual_mode_cube_exclusivity_term, project_cond_to_may, select_refine_dims_from_core,
};
use super::single_parent::{collect_single_parent_axioms_for_envs, validate_single_parent_types};
#[cfg(test)]
use super::static_lattice::build_static_env_lattices;
use super::static_lattice::{build_static_env_lattices_with_validator, collect_bundle_leaf_ids};
use super::temporal_lattice::build_temporal_lattices;
use super::types::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, BfsStepTrace, CubeStatus, DimensionTrace,
    EnvLatticeBundle, EnvTrace, SaTraceReport, SigmaKind, SummaryCube, TOP_LABEL, TemporalLattice,
    TemporalLatticeKind,
};

const BUDGET_CAP_NOTE: &str = "查询达到 max_queries 上限，安全过近似保留该未拆细立方体以确保零漏报";
const MAY_GAP_NOTE: &str = "上下界间隙或无法重放，保守保留以保证全域覆盖性";
/// 仅在乘积格状态空间大于该阈值时启用模型驱动见证抬升，避免在极小格（如 3x3）引入多余抬升查询并保持标准 BFS 轨迹。
const WITNESS_LIFT_MIN_STATE_SPACE: u128 = 16;
/// 单环境见证抬升阶段最多直接抬升的极大立方体轮数；超出后平滑移交 BFS（保留已验真立方体）。
const MAX_WITNESS_LIFT_CUBES: usize = 64;

#[derive(Debug)]
struct EnvSessionEntry {
    session: EnvCustomQuerySession,
    term_index: Option<BTreeMap<Term, usize>>,
}

#[derive(Debug, Clone, Copy)]
enum NodeProbeSlot {
    Const(bool),
    Registered { reg_idx: usize, negated: bool },
}

#[derive(Debug, Clone)]
pub(crate) struct LatticeProbeMap {
    node_slots: Vec<Vec<Option<NodeProbeSlot>>>,
}

impl LatticeProbeMap {
    fn eval(&self, probed_bools: &[Option<bool>], dim_idx: usize, node_id: usize) -> Option<bool> {
        let slot = self.node_slots.get(dim_idx)?.get(node_id).copied()??;
        match slot {
            NodeProbeSlot::Const(b) => Some(b),
            NodeProbeSlot::Registered { reg_idx, negated } => probed_bools
                .get(reg_idx)
                .copied()
                .flatten()
                .map(|v| if negated { !v } else { v }),
        }
    }
}

fn lock_unpoisoned<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    match mutex.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

fn accumulate_metrics(acc: &mut SessionMetrics, delta: &SessionMetrics) {
    acc.user_probes = acc.user_probes.saturating_add(delta.user_probes);
    acc.check_sat_calls = acc.check_sat_calls.saturating_add(delta.check_sat_calls);
    acc.replays = acc.replays.saturating_add(delta.replays);
    acc.process_spawns = acc.process_spawns.saturating_add(delta.process_spawns);
    acc.rebuilds_on_error = acc
        .rebuilds_on_error
        .saturating_add(delta.rebuilds_on_error);
    acc.core_cache_hits = acc.core_cache_hits.saturating_add(delta.core_cache_hits);
    acc.unknown_fallbacks = acc
        .unknown_fallbacks
        .saturating_add(delta.unknown_fallbacks);
}

fn unwrap_leading_nots(mut term: &Term) -> (&Term, bool) {
    let mut negated = false;
    while let Term::App {
        op: Op::Not, args, ..
    } = term
    {
        if args.len() != 1 {
            break;
        }
        term = &args[0];
        negated = !negated;
    }
    (term, negated)
}

fn register_bool_atom(
    term: &Term,
    out: &mut Vec<Term>,
    index: &mut BTreeMap<Term, usize>,
) -> Option<NodeProbeSlot> {
    if *term == Term::from(true) {
        return Some(NodeProbeSlot::Const(true));
    }
    if *term == Term::from(false) {
        return Some(NodeProbeSlot::Const(false));
    }
    if term.type_of() != TermType::Bool {
        return None;
    }
    let (base, negated) = unwrap_leading_nots(term);
    if *base == Term::from(true) {
        return Some(NodeProbeSlot::Const(!negated));
    }
    if *base == Term::from(false) {
        return Some(NodeProbeSlot::Const(negated));
    }
    let reg_idx = match index.entry(base.clone()) {
        Entry::Occupied(occ) => *occ.get(),
        Entry::Vacant(vac) => {
            let idx = out.len();
            out.push(base.clone());
            vac.insert(idx);
            idx
        }
    };
    Some(NodeProbeSlot::Registered { reg_idx, negated })
}

fn register_bool_conjuncts(term: &Term, out: &mut Vec<Term>, index: &mut BTreeMap<Term, usize>) {
    match term {
        Term::App {
            op: Op::And, args, ..
        } if args.len() == 2 => {
            register_bool_conjuncts(&args[0], out, index);
            register_bool_conjuncts(&args[1], out, index);
        }
        other => {
            let _ = register_bool_atom(other, out, index);
        }
    }
}

fn resolve_probe_slot(term: &Term, index: &BTreeMap<Term, usize>) -> Option<NodeProbeSlot> {
    if *term == Term::from(true) {
        return Some(NodeProbeSlot::Const(true));
    }
    if *term == Term::from(false) {
        return Some(NodeProbeSlot::Const(false));
    }
    if term.type_of() != TermType::Bool {
        return None;
    }
    let (base, negated) = unwrap_leading_nots(term);
    if *base == Term::from(true) {
        return Some(NodeProbeSlot::Const(!negated));
    }
    if *base == Term::from(false) {
        return Some(NodeProbeSlot::Const(negated));
    }
    index
        .get(base)
        .copied()
        .map(|reg_idx| NodeProbeSlot::Registered { reg_idx, negated })
}

fn build_probe_map_from_index(
    dims: &[TemporalLattice],
    index: &BTreeMap<Term, usize>,
) -> Option<LatticeProbeMap> {
    let mut node_slots = Vec::with_capacity(dims.len());
    for dim in dims {
        let mut slots = Vec::with_capacity(dim.nodes.len());
        for node_id in 0..dim.nodes.len() {
            if node_id == 0 {
                slots.push(Some(NodeProbeSlot::Const(true)));
                continue;
            }
            let Some(compiled) = dim.compiled_terms.get(node_id).and_then(Option::as_ref) else {
                slots.push(None);
                continue;
            };
            let term = &compiled.cedar_or_temporal_term;
            let slot = resolve_probe_slot(term, index);
            if term.type_of() == TermType::Bool && slot.is_none() {
                return None;
            }
            slots.push(slot);
        }
        node_slots.push(slots);
    }
    Some(LatticeProbeMap { node_slots })
}

fn register_lattice_dims(
    dims: &[TemporalLattice],
    registered: &mut Vec<Term>,
    index: &mut BTreeMap<Term, usize>,
) {
    for dim in dims {
        for node_id in 1..dim.nodes.len() {
            let Some(compiled) = dim.compiled_terms.get(node_id).and_then(Option::as_ref) else {
                continue;
            };
            let term = &compiled.cedar_or_temporal_term;
            let _ = register_bool_atom(term, registered, index);
            if term.type_of() == TermType::Bool {
                let neg = term_factory::not(term.clone());
                let (base_pos, _) = unwrap_leading_nots(term);
                let (base_neg, _) = unwrap_leading_nots(&neg);
                if base_neg != base_pos {
                    let _ = register_bool_atom(&neg, registered, index);
                }
            }
            for enf in &compiled.extra_enforce_terms {
                register_bool_conjuncts(enf, registered, index);
            }
        }
    }
}

fn collect_multi_lattice_registration_terms(
    dim_sets: &[&[TemporalLattice]],
    extra_terms: &[Term],
) -> (Vec<Term>, BTreeMap<Term, usize>) {
    let mut registered = Vec::new();
    let mut index: BTreeMap<Term, usize> = BTreeMap::new();
    for dims in dim_sets {
        register_lattice_dims(dims, &mut registered, &mut index);
    }
    for extra in extra_terms {
        register_bool_conjuncts(extra, &mut registered, &mut index);
    }
    (registered, index)
}

/// 双轨预言机（对应数学规范 §4.2）。
///
/// 按 `RequestEnv` 懒加载并复用持久化 [`EnvCustomQuerySession`]（内含单进程 `cvc5`、缓存的
/// `EventUniverse` 与 `TierCertificate`、`ScopedCoreCache` 及确定性逐点 Rhai 引理）；
/// `over_unsat` 只在全域过近似不可满足时返回证书，`under_sat_replayed` 只返回经原生重放验真的见证。
#[derive(Debug)]
pub struct DualOracle<'a> {
    bundle: &'a CompiledDogwoodBundle,
    config: &'a AnalysisConfig,
    sigma_kind: SigmaKind,
    sessions: Mutex<BTreeMap<RequestEnvSummary, EnvSessionEntry>>,
    closed_metrics: Mutex<BTreeMap<RequestEnvSummary, SessionMetrics>>,
}

/// 内部探测四态结果，将求解器超时与保守上下界间隙显式区分。
#[derive(Debug, Clone)]
pub(crate) enum ProbeResult {
    Unsat(ProofScope),
    Witness(TraceWitness),
    Timeout(String),
    Unknown,
}

impl<'a> DualOracle<'a> {
    pub fn new(bundle: &'a CompiledDogwoodBundle, config: &'a AnalysisConfig) -> Self {
        Self::with_sigma_kind(bundle, config, SigmaKind::Cond)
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
            sessions: Mutex::new(BTreeMap::new()),
            closed_metrics: Mutex::new(BTreeMap::new()),
        }
    }

    /// 构造预热了指定 `env_bundle` 持久化增量会话与预注册布尔项表的 [`DualOracle`]。
    pub async fn with_session(
        bundle: &'a CompiledDogwoodBundle,
        config: &'a AnalysisConfig,
        sigma_kind: SigmaKind,
        env_bundle: &CompiledEnvBundle,
        registered_bool_terms: &[Term],
    ) -> Result<Self> {
        let oracle = Self::with_sigma_kind(bundle, config, sigma_kind);
        let session =
            EnvCustomQuerySession::new(bundle, env_bundle, registered_bool_terms, config).await?;
        lock_unpoisoned(&oracle.sessions).insert(
            env_bundle.env_summary().clone(),
            EnvSessionEntry {
                session,
                term_index: None,
            },
        );
        Ok(oracle)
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

    pub(crate) fn set_sigma_kind(&mut self, sigma_kind: SigmaKind) {
        self.sigma_kind = sigma_kind;
    }

    /// 读取指定 `RequestEnv` 累计的增量会话指标（包含已通过 [`Self::shutdown`] 关闭的会话）。
    pub fn session_metrics(&self, env: &RequestEnvSummary) -> Option<SessionMetrics> {
        let live = lock_unpoisoned(&self.sessions)
            .get(env)
            .map(|entry| entry.session.metrics().clone());
        let closed = lock_unpoisoned(&self.closed_metrics).get(env).cloned();
        match (live, closed) {
            (None, None) => None,
            (Some(m), None) | (None, Some(m)) => Some(m),
            (Some(mut m), Some(c)) => {
                accumulate_metrics(&mut m, &c);
                Some(m)
            }
        }
    }

    /// 优雅关闭当前缓存的全部持久化 `cvc5` 会话，同时保留累计 [`SessionMetrics`]。
    pub async fn shutdown(&self) {
        let drained: Vec<(RequestEnvSummary, EnvSessionEntry)> = {
            let mut guard = lock_unpoisoned(&self.sessions);
            std::mem::take(&mut *guard).into_iter().collect()
        };
        for (env, mut entry) in drained {
            entry.session.shutdown().await;
            let mut closed = lock_unpoisoned(&self.closed_metrics);
            let acc = closed.entry(env).or_default();
            accumulate_metrics(acc, entry.session.metrics());
        }
    }

    fn find_env_bundle(&self, env: &RequestEnvSummary) -> Result<&'a CompiledEnvBundle> {
        self.bundle
            .envs()
            .iter()
            .find(|e| e.env_summary() == env)
            .ok_or_else(|| Error::InvalidArgs(format!("策略集中不存在 RequestEnv `{env}`")))
    }

    async fn take_or_init_session(
        &self,
        env_bundle: &CompiledEnvBundle,
    ) -> Result<EnvSessionEntry> {
        let existing = {
            let mut guard = lock_unpoisoned(&self.sessions);
            guard.remove(env_bundle.env_summary())
        };
        match existing {
            Some(entry) => Ok(entry),
            None => Ok(EnvSessionEntry {
                session: EnvCustomQuerySession::new(self.bundle, env_bundle, &[], self.config)
                    .await?,
                term_index: None,
            }),
        }
    }

    async fn return_session(&self, env: RequestEnvSummary, entry: EnvSessionEntry) {
        let displaced = {
            let mut guard = lock_unpoisoned(&self.sessions);
            match guard.entry(env) {
                Entry::Occupied(occ) => Some((occ.key().clone(), entry.session)),
                Entry::Vacant(vac) => {
                    vac.insert(entry);
                    None
                }
            }
        };
        if let Some((env_key, mut extra)) = displaced {
            extra.shutdown().await;
            let mut closed = lock_unpoisoned(&self.closed_metrics);
            let acc = closed.entry(env_key).or_default();
            accumulate_metrics(acc, extra.metrics());
        }
    }

    /// 跨多套维度格（如 `Cond` 与 `Zero`/`May` 共享同一环境）一次性预注册全部布尔项并预热单进程会话。
    pub(crate) async fn prepare_env_lattice_session_multi(
        &self,
        env_bundle: &CompiledEnvBundle,
        dim_sets: &[&[TemporalLattice]],
        extra_terms: &[Term],
    ) -> Result<()> {
        let key = env_bundle.env_summary();
        if lock_unpoisoned(&self.sessions).contains_key(key) {
            return Ok(());
        }
        let (registered, index) = collect_multi_lattice_registration_terms(dim_sets, extra_terms);
        let session =
            EnvCustomQuerySession::new(self.bundle, env_bundle, &registered, self.config).await?;
        let inserted = {
            let mut guard = lock_unpoisoned(&self.sessions);
            match guard.entry(key.clone()) {
                Entry::Occupied(_) => Err(session),
                Entry::Vacant(vac) => {
                    vac.insert(EnvSessionEntry {
                        session,
                        term_index: Some(index),
                    });
                    Ok(())
                }
            }
        };
        if let Err(mut extra) = inserted {
            extra.shutdown().await;
            let mut closed = lock_unpoisoned(&self.closed_metrics);
            let acc = closed.entry(key.clone()).or_default();
            accumulate_metrics(acc, extra.metrics());
        }
        Ok(())
    }

    /// 若 `env_bundle` 尚未建立会话，则一次性预注册 `dims` 全部格节点谓词与 `extra_terms`
    /// 并返回 1-to-1 索引映射 `Some(LatticeProbeMap)`；若已有预索引会话且覆盖 `dims` 全部布尔节点，
    /// 直接复用该持久化会话并重建映射，否则返回 `None`。
    pub(crate) async fn prepare_env_lattice_session(
        &self,
        env_bundle: &CompiledEnvBundle,
        dims: &[TemporalLattice],
        extra_terms: &[Term],
    ) -> Result<Option<LatticeProbeMap>> {
        let key = env_bundle.env_summary();
        if let Some(existing) = lock_unpoisoned(&self.sessions).get(key) {
            return Ok(existing
                .term_index
                .as_ref()
                .and_then(|index| build_probe_map_from_index(dims, index)));
        }
        let (registered, index) = collect_multi_lattice_registration_terms(&[dims], extra_terms);
        let probe_map = build_probe_map_from_index(dims, &index);
        let session =
            EnvCustomQuerySession::new(self.bundle, env_bundle, &registered, self.config).await?;
        let inserted = {
            let mut guard = lock_unpoisoned(&self.sessions);
            match guard.entry(key.clone()) {
                Entry::Occupied(_) => Err(session),
                Entry::Vacant(vac) => {
                    vac.insert(EnvSessionEntry {
                        session,
                        term_index: Some(index),
                    });
                    Ok(())
                }
            }
        };
        match inserted {
            Ok(()) => Ok(probe_map),
            Err(mut extra) => {
                extra.shutdown().await;
                let mut closed = lock_unpoisoned(&self.closed_metrics);
                let acc = closed.entry(key.clone()).or_default();
                accumulate_metrics(acc, extra.metrics());
                Ok(None)
            }
        }
    }

    pub(crate) async fn env_supports_witness_lifting(
        &self,
        env_bundle: &CompiledEnvBundle,
    ) -> Result<bool> {
        if self.sigma_kind == SigmaKind::Zero || self.bundle.executable_leaves().is_empty() {
            return Ok(true);
        }
        let entry = self.take_or_init_session(env_bundle).await?;
        let exact = matches!(
            entry.session.tier_certificate().tier,
            TierLevel::Tier0ZeroHistory | TierLevel::Tier2ExactDecidable
        );
        self.return_session(env_bundle.env_summary().clone(), entry)
            .await;
        Ok(exact)
    }

    async fn execute_on_session(
        &self,
        env_bundle: &CompiledEnvBundle,
        mut entry: EnvSessionEntry,
        base_query: &CustomEnvQuery,
        assumption_terms: &[(String, Term)],
        require_unbounded: bool,
        probe_registered_bools: bool,
    ) -> Result<(ProbeResult, UnsatCoreStatus, Vec<Option<bool>>)> {
        let res = Box::pin(solve_env_custom_query_with_session(
            &mut entry.session,
            self.bundle,
            env_bundle,
            base_query,
            assumption_terms,
            probe_registered_bools,
            self.config,
        ))
        .await;
        self.return_session(env_bundle.env_summary().clone(), entry)
            .await;
        let out = match res {
            Ok(out) => out,
            Err(err) if err.is_solver_unknown() => {
                let reason = err.to_string();
                return Ok((
                    ProbeResult::Timeout(reason.clone()),
                    UnsatCoreStatus::Unavailable { reason },
                    Vec::new(),
                ));
            }
            Err(err) => return Err(err),
        };

        let probe = map_outcome_to_probe(out.outcome, require_unbounded);
        let (core, probed_bools) = match &probe {
            ProbeResult::Unsat(_) => (out.core_status, Vec::new()),
            ProbeResult::Witness(_) => (
                UnsatCoreStatus::Unavailable {
                    reason: "query returned witness (SAT)".to_string(),
                },
                if probe_registered_bools {
                    out.probed_bools
                } else {
                    Vec::new()
                },
            ),
            ProbeResult::Timeout(reason) => (
                UnsatCoreStatus::Unavailable {
                    reason: reason.clone(),
                },
                Vec::new(),
            ),
            ProbeResult::Unknown => (
                UnsatCoreStatus::Unavailable {
                    reason: "query returned unknown or bounded Tier-3 UNSAT".to_string(),
                },
                Vec::new(),
            ),
        };
        Ok((probe, core, probed_bools))
    }

    /// 带不可满足核追踪的 `Reduce(sigma)` 探测：`base_formula` 为 `allow_with_axioms /\ chi_sigma`，
    /// `dim_assumptions` 为各活跃维度的 `(dim_index, assumption_name, exclusion_term)`。
    ///
    /// 在 `May`/`Cond` 下直接派发 `EnvQueryMode::ExactOrBounded`（由 `EnvCustomQuerySession` 内部
    /// 执行单次增量 Tier-1 过近似预检并在需要时无缝衔接精确/有界层），避免重复 `OverApproxTier1`
    /// 预检；绝不将 Tier-3 有界 UNSAT 当作全域 `ProbeResult::Unsat` 或用于裁剪精化维度。
    pub(crate) async fn probe_reduce_with_core(
        &self,
        env: &RequestEnvSummary,
        base_formula: &Term,
        dim_assumptions: &[(usize, String, Term)],
        extra_enforce: &[Term],
    ) -> Result<(ProbeResult, UnsatCoreStatus)> {
        let env_bundle = self.find_env_bundle(env)?;
        if *base_formula == Term::from(false)
            || extra_enforce.iter().any(|t| *t == Term::from(false))
        {
            return Ok((
                ProbeResult::Unsat(ProofScope::from_config(
                    self.config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                )),
                UnsatCoreStatus::ConfirmedEmpty,
            ));
        }

        if let Some((_, name, _)) = dim_assumptions
            .iter()
            .find(|(_, _, term)| *term == Term::from(false))
        {
            return Ok((
                ProbeResult::Unsat(ProofScope::from_config(
                    self.config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                )),
                UnsatCoreStatus::Assumptions(vec![name.clone()]),
            ));
        }

        if dim_assumptions.is_empty() {
            let probe = self
                .probe_unsat_or_witness_with_enforce(
                    env,
                    base_formula,
                    extra_enforce,
                    true,
                    Some(DecisionKind::Allow),
                )
                .await?;
            let core = if matches!(probe, ProbeResult::Unsat(_)) {
                UnsatCoreStatus::ConfirmedEmpty
            } else {
                UnsatCoreStatus::Unavailable {
                    reason: "leaf state has no dimension exclusion assumptions".to_string(),
                }
            };
            return Ok((probe, core));
        }

        let mut expected_leaves = extract_expected_leaves(self.bundle, env_bundle, base_formula);
        let assumption_terms: Vec<(String, Term)> = dim_assumptions
            .iter()
            .map(|(_, name, term)| {
                let mut leaf_map = extract_expected_leaves(self.bundle, env_bundle, term);
                expected_leaves.append(&mut leaf_map);
                (name.clone(), term.clone())
            })
            .collect();
        let target_terms = build_target_terms(base_formula, extra_enforce);
        let (mode, require_unbounded) = if self.sigma_kind == SigmaKind::Zero {
            (EnvQueryMode::ZeroHistory, false)
        } else {
            (EnvQueryMode::ExactOrBounded, true)
        };
        let query = CustomEnvQuery {
            target_terms,
            mode,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves,
        };
        let session = self.take_or_init_session(env_bundle).await?;
        let (probe, core, _) = self
            .execute_on_session(
                env_bundle,
                session,
                &query,
                &assumption_terms,
                require_unbounded,
                false,
            )
            .await?;
        Ok((probe, core))
    }

    /// 内部探测：同时附加去重后的 `extra_enforce` 层级足迹约束，仅从 `formula` 提取 `expected_leaves`。
    ///
    /// 底层 `solve_env_custom_query_with_session` 始终以 `allow_pre_cedar_fail_closed = false` 在
    /// `Omega_cedar`（断言非可选 Provider 无运行时报错 `(not err_smt)`）上求解并复核 `target_terms`，
    /// 因此即使 `expected_decision == None`（如 M2 `Domain` 模式 `Excl_Omega` 或 `over_unsat`）
    /// 也不会在可报错已编译 Rhai Provider 上触发 `Error::ReplayMismatch`。
    /// 依据会话缓存的 `TierCertificate`（带完整 `EventUniverse`）：凡 `want_witness || exact_decidable`
    /// 直接派发 `ExactOrBounded`，仅在 `!want_witness && !exact_decidable` 时走 `OverApproxTier1`。
    /// 绝不将 Tier-3 有界 UNSAT 当作全域 `ProbeResult::Unsat`。
    pub(crate) async fn probe_unsat_or_witness_with_enforce(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
        extra_enforce: &[Term],
        want_witness: bool,
        expected_decision: Option<DecisionKind>,
    ) -> Result<ProbeResult> {
        let (probe, _) = self
            .probe_unsat_or_witness_with_probing(
                env,
                formula,
                extra_enforce,
                want_witness,
                expected_decision,
                false,
            )
            .await?;
        Ok(probe)
    }

    pub(crate) async fn probe_unsat_or_witness_with_probing(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
        extra_enforce: &[Term],
        want_witness: bool,
        expected_decision: Option<DecisionKind>,
        probe_registered_bools: bool,
    ) -> Result<(ProbeResult, Vec<Option<bool>>)> {
        let env_bundle = self.find_env_bundle(env)?;
        if *formula == Term::from(false) || extra_enforce.iter().any(|t| *t == Term::from(false)) {
            return Ok((
                ProbeResult::Unsat(ProofScope::from_config(
                    self.config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                )),
                Vec::new(),
            ));
        }

        let expected_leaves = extract_expected_leaves(self.bundle, env_bundle, formula);
        let target_terms = build_target_terms(formula, extra_enforce);
        let entry = self.take_or_init_session(env_bundle).await?;
        let (mode, require_unbounded) = if self.sigma_kind == SigmaKind::Zero {
            (EnvQueryMode::ZeroHistory, false)
        } else if self.bundle.executable_leaves().is_empty() {
            (EnvQueryMode::ExactOrBounded, true)
        } else {
            let exact_decidable = matches!(
                entry.session.tier_certificate().tier,
                TierLevel::Tier0ZeroHistory | TierLevel::Tier2ExactDecidable
            );
            if want_witness || exact_decidable {
                (EnvQueryMode::ExactOrBounded, true)
            } else {
                (EnvQueryMode::OverApproxTier1, true)
            }
        };

        let query = CustomEnvQuery {
            target_terms,
            mode,
            expected_decision,
            expect_error: false,
            expected_leaves,
        };
        let (probe, _, probed_bools) = self
            .execute_on_session(
                env_bundle,
                entry,
                &query,
                &[],
                require_unbounded,
                probe_registered_bools,
            )
            .await?;
        Ok((probe, probed_bools))
    }

    /// 复用当前环境的持久化 [`EnvCustomQuerySession`] 复核不含 Provider/时序叶的排他公式在
    /// pre-Cedar 报错域（不假设 `sess_prov_ok`）上是否仍不可满足，避免每次派生一次性 `cvc5` 子进程。
    async fn check_raw_cedar_excl_unsat(
        &self,
        env_bundle: &CompiledEnvBundle,
        excl: &Term,
        extra_enforce: &[Term],
    ) -> Result<RawCedarCheck> {
        if *excl == Term::from(false) || extra_enforce.iter().any(|t| *t == Term::from(false)) {
            return Ok(RawCedarCheck::Unsat);
        }
        let mut entry = self.take_or_init_session(env_bundle).await?;
        if !entry.session.universe().has_decision_sig() {
            self.return_session(env_bundle.env_summary().clone(), entry)
                .await;
            return Ok(RawCedarCheck::Sat);
        }
        let target_terms = build_target_terms(excl, extra_enforce);
        let mode = if self.bundle.executable_leaves().is_empty() {
            EnvQueryMode::ZeroHistory
        } else {
            EnvQueryMode::OverApproxTier1
        };
        let query = CustomEnvQuery {
            target_terms,
            mode,
            expected_decision: None,
            expect_error: true,
            expected_leaves: BTreeMap::new(),
        };
        let res = Box::pin(solve_env_custom_query_with_session(
            &mut entry.session,
            self.bundle,
            env_bundle,
            &query,
            &[],
            false,
            self.config,
        ))
        .await;
        self.return_session(env_bundle.env_summary().clone(), entry)
            .await;
        match res {
            Ok(out) => match out.outcome {
                CheckOutcome::Proved { scope }
                    if scope.provider_tier != ProviderModelTier::ContractOverApprox =>
                {
                    Ok(RawCedarCheck::Unsat)
                }
                CheckOutcome::Proved { .. } | CheckOutcome::Counterexample { .. } => {
                    Ok(RawCedarCheck::Sat)
                }
                other => match timeout_reason_from_outcome(&other) {
                    Some(reason) => Ok(RawCedarCheck::Timeout(reason)),
                    None => Ok(RawCedarCheck::Sat),
                },
            },
            Err(Error::ReplayMismatch { .. }) => Ok(RawCedarCheck::Sat),
            Err(err) if err.is_solver_unknown() => Ok(RawCedarCheck::Timeout(err.to_string())),
            Err(err) => Err(err),
        }
    }

    /// 全域上界不可满足检查 `OverUNSAT(Target, psi)`（域为 `Omega_cedar`）：仅全域 UNSAT 返回 `Some(ProofScope)`。
    pub async fn over_unsat(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
    ) -> Result<Option<ProofScope>> {
        match self
            .probe_unsat_or_witness_with_enforce(env, formula, &[], false, None)
            .await?
        {
            ProbeResult::Unsat(scope) => Ok(Some(scope)),
            ProbeResult::Witness(_) | ProbeResult::Timeout(_) | ProbeResult::Unknown => Ok(None),
        }
    }

    /// 有界下界可满足检查 `UnderSAT_K(Target, psi)`：仅经原生 `Authorizer::submit` 重放通过返回 `Some(TraceWitness)`。
    pub async fn under_sat_replayed(
        &self,
        env: &RequestEnvSummary,
        formula: &Term,
    ) -> Result<Option<TraceWitness>> {
        match self
            .probe_unsat_or_witness_with_enforce(env, formula, &[], true, None)
            .await?
        {
            ProbeResult::Witness(witness) => Ok(Some(witness)),
            ProbeResult::Unsat(_) | ProbeResult::Timeout(_) | ProbeResult::Unknown => Ok(None),
        }
    }
}

fn map_outcome_to_probe(outcome: CheckOutcome, require_unbounded: bool) -> ProbeResult {
    match outcome {
        CheckOutcome::Proved { scope }
            if !require_unbounded || is_unbounded_proof_scope(&scope) =>
        {
            ProbeResult::Unsat(scope)
        }
        CheckOutcome::Counterexample { witness }
            if witness.status == WitnessStatus::VerifiedReplay =>
        {
            ProbeResult::Witness(witness)
        }
        other => match timeout_reason_from_outcome(&other) {
            Some(reason) => ProbeResult::Timeout(reason),
            None => ProbeResult::Unknown,
        },
    }
}

fn is_unbounded_proof_scope(scope: &ProofScope) -> bool {
    !matches!(scope.tier_used, TierLevel::Tier3BoundedK(_))
        && scope
            .bound_certificate
            .as_ref()
            .is_none_or(|c| c.is_unbounded_complete())
}

fn timeout_reason_from_outcome(outcome: &CheckOutcome) -> Option<String> {
    if outcome.is_conservative_unknown() {
        return None;
    }
    if let CheckOutcome::Unknown { reason } = outcome {
        if reason.contains("保守降级") || reason.contains("platform_contract:") {
            return None;
        }
        let lower = reason.to_ascii_lowercase();
        let trimmed = lower.trim();
        if lower.contains("timeout")
            || lower.contains("timed out")
            || lower.contains("tlimit")
            || lower.contains("returned unknown")
            || lower.contains("solver unknown")
            || reason.contains("返回 unknown")
            || trimmed == "unknown"
            || reason.contains("超时")
        {
            return Some(reason.clone());
        }
    }
    None
}

fn build_target_terms(formula: &Term, extra_enforce: &[Term]) -> Vec<Term> {
    let mut target_terms = Vec::with_capacity(extra_enforce.len() + 1);
    let mut seen: BTreeSet<&Term> = BTreeSet::new();
    for term in extra_enforce {
        if *term != Term::from(true) && seen.insert(term) {
            target_terms.push(term.clone());
        }
    }
    if seen.insert(formula) {
        target_terms.push(formula.clone());
    }
    target_terms
}

#[derive(Debug, Clone)]
struct StaticEnvLatticeCache {
    dims: Vec<TemporalLattice>,
    single_parent_axioms: Vec<String>,
    single_parent_axiom_terms: Vec<Term>,
    axiom_enforce_terms: Vec<Term>,
}

impl StaticEnvLatticeCache {
    #[cfg(test)]
    fn build(
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        single_parent_types: &[String],
    ) -> Self {
        let (dims, single_parent_axioms, single_parent_axiom_terms, axiom_enforce_terms) =
            build_static_env_lattices(bundle, env_bundle, single_parent_types);
        Self {
            dims,
            single_parent_axioms,
            single_parent_axiom_terms,
            axiom_enforce_terms,
        }
    }

    fn build_with_validator(
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        validator: &Validator,
        leaf_ids: &BTreeSet<&str>,
        single_parent_types: &[String],
        precomputed_raw_axioms: Option<Vec<String>>,
    ) -> Self {
        let (dims, single_parent_axioms, single_parent_axiom_terms, axiom_enforce_terms) =
            build_static_env_lattices_with_validator(
                bundle,
                env_bundle,
                validator,
                leaf_ids,
                single_parent_types,
                precomputed_raw_axioms,
            );
        Self {
            dims,
            single_parent_axioms,
            single_parent_axiom_terms,
            axiom_enforce_terms,
        }
    }

    fn build_static_bundle(&self, budget: &AccessSummaryBudget) -> EnvLatticeBundle {
        finalize_env_lattice_bundle(
            self.dims.clone(),
            self.single_parent_axioms.clone(),
            self.single_parent_axiom_terms.clone(),
            self.axiom_enforce_terms.clone(),
            SigmaKind::Zero,
            budget,
        )
    }

    fn into_env_lattice_bundle(
        self,
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        sigma_kind: SigmaKind,
        budget: &AccessSummaryBudget,
        config: &AnalysisConfig,
    ) -> EnvLatticeBundle {
        let mut dims = self.dims;
        if sigma_kind == SigmaKind::Cond {
            dims.extend(build_temporal_lattices(bundle, env_bundle, config));
        }
        finalize_env_lattice_bundle(
            dims,
            self.single_parent_axioms,
            self.single_parent_axiom_terms,
            self.axiom_enforce_terms,
            sigma_kind,
            budget,
        )
    }
}

fn finalize_env_lattice_bundle(
    mut dims: Vec<TemporalLattice>,
    single_parent_axioms: Vec<String>,
    single_parent_axiom_terms: Vec<Term>,
    axiom_enforce_terms: Vec<Term>,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
) -> EnvLatticeBundle {
    if let Some(focus_list) = &budget.focus_dims {
        let focus_set: BTreeSet<&str> = focus_list.iter().map(String::as_str).collect();
        dims.retain(|d| focus_set.contains(d.key.as_str()));
    }

    let mut dims_truncated = false;
    if dims.len() > budget.max_dims {
        dims.sort_by(|a, b| {
            let a_rank =
                u8::from(!(sigma_kind == SigmaKind::Cond && a.family == AxisFamily::Temporal));
            let b_rank =
                u8::from(!(sigma_kind == SigmaKind::Cond && b.family == AxisFamily::Temporal));
            a.priority
                .cmp(&b.priority)
                .then_with(|| a_rank.cmp(&b_rank))
                .then_with(|| a.key.cmp(&b.key))
        });
        dims.truncate(budget.max_dims);
        dims_truncated = true;
    }

    // 最终按 `dim.key` 字典序稳定排序（对齐 `cedar-owl`）。
    dims.sort_by(|a, b| a.key.cmp(&b.key));

    EnvLatticeBundle {
        dims,
        single_parent_axioms,
        single_parent_axiom_terms,
        axiom_enforce_terms,
        dims_truncated,
    }
}

/// 组装单个 `RequestEnv` 的静态与时序维度格束，执行白名单过滤、`max_dims` 优先级截断与字典序稳定排序。
#[cfg(test)]
pub(crate) fn build_env_lattice_bundle(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> EnvLatticeBundle {
    StaticEnvLatticeCache::build(bundle, env_bundle, &budget.single_parent_types)
        .into_env_lattice_bundle(bundle, env_bundle, sigma_kind, budget, config)
}

/// 运行完整五维时序分层抽象（CAV 2020 Fig. 4 + 双轨预言机 BFS）。
pub async fn summarize_access(
    bundle: &CompiledDogwoodBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> Result<Vec<AccessSummaryResult>> {
    let (results, _) = summarize_access_inner(bundle, sigma_kind, budget, config, false).await?;
    Ok(results)
}

/// 运行完整五维时序分层抽象，并记录每个 `RequestEnv` 的格结构与 BFS 执行轨迹。
pub async fn summarize_access_with_trace(
    bundle: &CompiledDogwoodBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> Result<(Vec<AccessSummaryResult>, SaTraceReport)> {
    summarize_access_inner(bundle, sigma_kind, budget, config, true).await
}

/// 联合计算三层暴露面摘要（按 `Sigma_zero`、`Sigma_may`、`Sigma_cond` 顺序输出）。
///
/// 当 `budget.enable_zero_query_may_projection` 为 `true` 且某环境的 `Sigma_cond` 未截断、
/// 静态维度词表与单亲公理域与 `Sigma_may` 完全一致、且全部条件立方体均为已验真
/// `VerifiedIrreducible` 时，通过 `project_cond_to_may` 在 0 次 SMT 查询内直接导出
/// `Sigma_may`；否则对该环境回退执行独立 `Sigma_may` 求解以保持精度。
pub async fn summarize_all_tiers(
    bundle: &CompiledDogwoodBundle,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> Result<Vec<AccessSummaryResult>> {
    let (results, _) = summarize_all_tiers_inner(bundle, budget, config, false).await?;
    Ok(results)
}

/// 联合计算三层暴露面摘要并记录完整 `SaTraceReport`（按 `Sigma_zero`、`Sigma_may`、`Sigma_cond` 顺序输出）。
pub async fn summarize_all_tiers_with_trace(
    bundle: &CompiledDogwoodBundle,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
) -> Result<(Vec<AccessSummaryResult>, SaTraceReport)> {
    summarize_all_tiers_inner(bundle, budget, config, true).await
}

type TierSummaryPair = (AccessSummaryResult, Option<EnvTrace>);

#[allow(clippy::too_many_arguments)]
async fn summarize_stateful_env_all_tiers(
    oracle: &mut DualOracle<'_>,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    static_lat: EnvLatticeBundle,
    cond_lat: EnvLatticeBundle,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
    record_trace: bool,
) -> Result<(TierSummaryPair, TierSummaryPair, TierSummaryPair)> {
    // 预热单一持久化会话并注册 Cond 与 static 两套维度格的并集，跨 Cond / May(回退) / Zero 共享同一 `cvc5` 进程与 `sess_zero_hist`。
    if budget.max_queries > 0 {
        let mut extra_terms = Vec::with_capacity(
            cond_lat.single_parent_axiom_terms.len() + cond_lat.axiom_enforce_terms.len(),
        );
        extra_terms.extend(cond_lat.single_parent_axiom_terms.iter().cloned());
        extra_terms.extend(cond_lat.axiom_enforce_terms.iter().cloned());
        oracle
            .prepare_env_lattice_session_multi(
                env_bundle,
                &[cond_lat.dims.as_slice(), static_lat.dims.as_slice()],
                &extra_terms,
            )
            .await?;
    }

    oracle.set_sigma_kind(SigmaKind::Cond);
    let cond_ctx = EnvSummaryCtx {
        bundle,
        env_bundle,
        sigma_kind: SigmaKind::Cond,
        budget,
        config,
        record_trace,
        allow_witness_lifting: true,
    };
    let (cond_res, cond_trace) =
        summarize_single_env_with_oracle(oracle, &cond_ctx, cond_lat.clone()).await?;

    let may_pair = match try_zero_query_may_projection(
        &cond_res,
        &cond_lat,
        &static_lat,
        budget,
        record_trace,
    ) {
        Some(projected) => projected,
        None => {
            oracle.set_sigma_kind(SigmaKind::May);
            let may_ctx = EnvSummaryCtx {
                bundle,
                env_bundle,
                sigma_kind: SigmaKind::May,
                budget,
                config,
                record_trace,
                allow_witness_lifting: true,
            };
            summarize_single_env_with_oracle(oracle, &may_ctx, static_lat.clone()).await?
        }
    };

    oracle.set_sigma_kind(SigmaKind::Zero);
    let zero_ctx = EnvSummaryCtx {
        bundle,
        env_bundle,
        sigma_kind: SigmaKind::Zero,
        budget,
        config,
        record_trace,
        allow_witness_lifting: true,
    };
    let zero_pair = summarize_single_env_with_oracle(oracle, &zero_ctx, static_lat).await?;

    Ok((zero_pair, may_pair, (cond_res, cond_trace)))
}

async fn summarize_all_tiers_inner(
    bundle: &CompiledDogwoodBundle,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
    record_trace: bool,
) -> Result<(Vec<AccessSummaryResult>, SaTraceReport)> {
    config.validate()?;
    validate_single_parent_types(
        bundle.augmented_schema().as_ref(),
        &budget.single_parent_types,
    )?;
    let env_count = bundle.envs().len();
    let is_pure_cedar = bundle.executable_leaves().is_empty();
    let validator = Validator::new(bundle.augmented_schema().clone());
    let leaf_ids = collect_bundle_leaf_ids(bundle);
    let active_envs: Vec<bool> = bundle
        .envs()
        .iter()
        .map(|env_bundle| bundle.env_has_decision_sig(env_bundle))
        .collect();
    let active_env_refs: Vec<&RequestEnv> = bundle
        .envs()
        .iter()
        .zip(active_envs.iter())
        .filter(|(_, active)| **active)
        .map(|(env_bundle, _)| env_bundle.env())
        .collect();
    let mut precomputed_axioms = collect_single_parent_axioms_for_envs(
        bundle.augmented_schema().as_ref(),
        &validator,
        &active_env_refs,
        &[bundle.lowered().as_cedar()],
        &budget.single_parent_types,
        &leaf_ids,
    )
    .into_iter();

    let mut zero_results = Vec::with_capacity(env_count);
    let mut may_results = Vec::with_capacity(env_count);
    let mut cond_results = Vec::with_capacity(env_count);
    let mut zero_traces = Vec::new();
    let mut may_traces = Vec::new();
    let mut cond_traces = Vec::new();

    for (env_bundle, has_sig) in bundle.envs().iter().zip(active_envs) {
        if !has_sig {
            for (kind, out_res, out_trace) in [
                (SigmaKind::Zero, &mut zero_results, &mut zero_traces),
                (SigmaKind::May, &mut may_results, &mut may_traces),
                (SigmaKind::Cond, &mut cond_results, &mut cond_traces),
            ] {
                let (res, trace_opt) =
                    no_decision_sig_summary(env_bundle, kind, budget, config, record_trace);
                out_res.push(res);
                if let Some(trace) = trace_opt {
                    out_trace.push(trace);
                }
            }
            continue;
        }

        // 每环境仅构造一次静态树格，并复用整包共享 `Validator` 与预校验单亲公理。
        let static_cache = StaticEnvLatticeCache::build_with_validator(
            bundle,
            env_bundle,
            &validator,
            &leaf_ids,
            &budget.single_parent_types,
            precomputed_axioms.next(),
        );

        if is_pure_cedar {
            let static_lat = static_cache.into_env_lattice_bundle(
                bundle,
                env_bundle,
                SigmaKind::Zero,
                budget,
                config,
            );
            let trace_dims = if record_trace {
                static_lat.dims.clone()
            } else {
                Vec::new()
            };
            let zero_ctx = EnvSummaryCtx {
                bundle,
                env_bundle,
                sigma_kind: SigmaKind::Zero,
                budget,
                config,
                record_trace,
                allow_witness_lifting: true,
            };
            let (zero_res, zero_trace) =
                Box::pin(summarize_single_env_with_lattice(&zero_ctx, static_lat)).await?;
            let (may_res, may_trace) =
                clone_zero_tier_summary(&zero_res, &trace_dims, SigmaKind::May, record_trace);
            let (cond_res, cond_trace) =
                clone_zero_tier_summary(&zero_res, &trace_dims, SigmaKind::Cond, record_trace);

            zero_results.push(zero_res);
            if let Some(trace) = zero_trace {
                zero_traces.push(trace);
            }
            may_results.push(may_res);
            if let Some(trace) = may_trace {
                may_traces.push(trace);
            }
            cond_results.push(cond_res);
            if let Some(trace) = cond_trace {
                cond_traces.push(trace);
            }
            continue;
        }

        let static_lat = static_cache.build_static_bundle(budget);
        let cond_lat = static_cache.into_env_lattice_bundle(
            bundle,
            env_bundle,
            SigmaKind::Cond,
            budget,
            config,
        );

        let mut shared_oracle = DualOracle::with_sigma_kind(bundle, config, SigmaKind::Cond);
        let tier_res = Box::pin(summarize_stateful_env_all_tiers(
            &mut shared_oracle,
            bundle,
            env_bundle,
            static_lat,
            cond_lat,
            budget,
            config,
            record_trace,
        ))
        .await;
        shared_oracle.shutdown().await;
        let ((zero_res, zero_trace), (may_res, may_trace), (cond_res, cond_trace)) = tier_res?;

        zero_results.push(zero_res);
        if let Some(trace) = zero_trace {
            zero_traces.push(trace);
        }
        may_results.push(may_res);
        if let Some(trace) = may_trace {
            may_traces.push(trace);
        }
        cond_results.push(cond_res);
        if let Some(trace) = cond_trace {
            cond_traces.push(trace);
        }
    }

    let mut results = Vec::with_capacity(env_count * 3);
    results.extend(zero_results);
    results.extend(may_results);
    results.extend(cond_results);

    let mut env_traces = Vec::with_capacity(if record_trace { env_count * 3 } else { 0 });
    env_traces.extend(zero_traces);
    env_traces.extend(may_traces);
    env_traces.extend(cond_traces);

    Ok((results, SaTraceReport { envs: env_traces }))
}

fn clone_zero_tier_summary(
    zero_res: &AccessSummaryResult,
    dims: &[TemporalLattice],
    target_kind: SigmaKind,
    record_trace: bool,
) -> (AccessSummaryResult, Option<EnvTrace>) {
    let mut res = zero_res.clone();
    res.sigma_kind = target_kind;
    res.queries_used = 0;
    let trace = if record_trace {
        let mut acc = TraceAccumulator::new(true, dims);
        acc.push_step(
            "pure_cedar_reuse",
            BTreeMap::new(),
            None,
            "reused_from_zero",
        );
        acc.finish(&res)
    } else {
        None
    };
    (res, trace)
}

fn try_zero_query_may_projection(
    cond_res: &AccessSummaryResult,
    cond_lat: &EnvLatticeBundle,
    may_lat: &EnvLatticeBundle,
    budget: &AccessSummaryBudget,
    record_trace: bool,
) -> Option<(AccessSummaryResult, Option<EnvTrace>)> {
    if !budget.enable_zero_query_may_projection || cond_res.truncated {
        return None;
    }
    if may_lat.dims_truncated
        || cond_lat.dims_truncated
        || cond_lat.single_parent_axioms != may_lat.single_parent_axioms
        || !static_lattices_match(&cond_lat.dims, &may_lat.dims)
    {
        return None;
    }
    let proj = project_cond_to_may(cond_res, &may_lat.dims);
    if !proj.exact_zero_query || !proj.result.global_minimality_certified {
        return None;
    }
    if proj
        .result
        .minimality_cert
        .as_ref()
        .is_some_and(|c| c.mode != budget.minimality_mode)
    {
        return None;
    }
    let projected_trace = if record_trace {
        let mut trace = TraceAccumulator::new(true, &may_lat.dims);
        trace.push_step(
            "zero_query_projection",
            BTreeMap::new(),
            None,
            "projected_from_cond",
        );
        trace.finish(&proj.result)
    } else {
        None
    };
    Some((proj.result, projected_trace))
}

fn static_lattices_match(cond_dims: &[TemporalLattice], may_dims: &[TemporalLattice]) -> bool {
    let cond_static: Vec<&TemporalLattice> = cond_dims
        .iter()
        .filter(|d| d.family != AxisFamily::Temporal)
        .collect();
    if cond_static.len() != may_dims.len() {
        return false;
    }
    cond_static.iter().zip(may_dims.iter()).all(|(c, m)| {
        c.key == m.key && c.family == m.family && c.kind == m.kind && c.nodes == m.nodes
    })
}

async fn summarize_access_inner(
    bundle: &CompiledDogwoodBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
    record_trace: bool,
) -> Result<(Vec<AccessSummaryResult>, SaTraceReport)> {
    config.validate()?;
    validate_single_parent_types(
        bundle.augmented_schema().as_ref(),
        &budget.single_parent_types,
    )?;
    let env_count = bundle.envs().len();
    let validator = Validator::new(bundle.augmented_schema().clone());
    let leaf_ids = collect_bundle_leaf_ids(bundle);
    let active_envs: Vec<bool> = bundle
        .envs()
        .iter()
        .map(|env_bundle| bundle.env_has_decision_sig(env_bundle))
        .collect();
    let active_env_refs: Vec<&RequestEnv> = bundle
        .envs()
        .iter()
        .zip(active_envs.iter())
        .filter(|(_, active)| **active)
        .map(|(env_bundle, _)| env_bundle.env())
        .collect();
    let mut precomputed_axioms = collect_single_parent_axioms_for_envs(
        bundle.augmented_schema().as_ref(),
        &validator,
        &active_env_refs,
        &[bundle.lowered().as_cedar()],
        &budget.single_parent_types,
        &leaf_ids,
    )
    .into_iter();

    let mut results = Vec::with_capacity(env_count);
    let mut env_traces = if record_trace {
        Vec::with_capacity(env_count)
    } else {
        Vec::new()
    };

    for (env_bundle, has_sig) in bundle.envs().iter().zip(active_envs) {
        let (res, trace_opt) = if !has_sig {
            no_decision_sig_summary(env_bundle, sigma_kind, budget, config, record_trace)
        } else {
            let env_lat = StaticEnvLatticeCache::build_with_validator(
                bundle,
                env_bundle,
                &validator,
                &leaf_ids,
                &budget.single_parent_types,
                precomputed_axioms.next(),
            )
            .into_env_lattice_bundle(bundle, env_bundle, sigma_kind, budget, config);
            let ctx = EnvSummaryCtx {
                bundle,
                env_bundle,
                sigma_kind,
                budget,
                config,
                record_trace,
                allow_witness_lifting: true,
            };
            Box::pin(summarize_single_env_with_lattice(&ctx, env_lat)).await?
        };
        results.push(res);
        if let Some(trace) = trace_opt {
            env_traces.push(trace);
        }
    }

    Ok((results, SaTraceReport { envs: env_traces }))
}

#[derive(Debug, Clone)]
struct AcceptedEntry {
    coords: Vec<usize>,
    cube: SummaryCube,
    has_residual_witness: bool,
}

struct AxiomContext<'a> {
    axioms_term: &'a Term,
    enforce_terms: &'a [Term],
}

#[derive(Debug, Clone, Copy)]
struct M2PruneOptions {
    max_queries: Option<usize>,
    mode: MinimalityMode,
    trust_bfs_witness_shortcuts: bool,
}

#[derive(Clone, Copy)]
struct EnvSummaryCtx<'a> {
    bundle: &'a CompiledDogwoodBundle,
    env_bundle: &'a CompiledEnvBundle,
    sigma_kind: SigmaKind,
    budget: &'a AccessSummaryBudget,
    config: &'a AnalysisConfig,
    record_trace: bool,
    allow_witness_lifting: bool,
}

struct WitnessLiftInput<'a, 'b> {
    oracle: &'a DualOracle<'b>,
    env_summary: &'a RequestEnvSummary,
    dims: &'a [TemporalLattice],
    probe_map: &'a LatticeProbeMap,
    allow_with_axioms: &'a Term,
    axiom_enforce_terms: &'a [Term],
    single_parent_axioms: &'a [String],
    budget: &'a AccessSummaryBudget,
    total_state_space: u128,
}

struct WitnessLiftProgress<'a> {
    queries_used: &'a mut usize,
    truncated: &'a mut bool,
    proof_scope: &'a mut Option<ProofScope>,
    accepted: &'a mut Vec<AcceptedEntry>,
    accepted_coords: &'a mut Vec<Vec<usize>>,
    trace: &'a mut TraceAccumulator,
}

impl WitnessLiftProgress<'_> {
    fn handle_timeout_or_handoff(
        &mut self,
        dims: &[TemporalLattice],
        env_summary: &RequestEnvSummary,
        sigma_top: &[usize],
        max_queries: usize,
        reason: &str,
    ) -> bool {
        if !self.accepted.is_empty() && *self.queries_used < max_queries {
            if self.trace.enabled {
                self.trace.push_step(
                    "witness_lift",
                    state_map(dims, sigma_top),
                    None,
                    "timeout_handoff_bfs",
                );
            }
            return false;
        }
        self.record_timeout(dims, env_summary, sigma_top, reason);
        true
    }

    fn record_timeout(
        &mut self,
        dims: &[TemporalLattice],
        env_summary: &RequestEnvSummary,
        sigma_top: &[usize],
        reason: &str,
    ) {
        *self.truncated = true;
        if self.trace.enabled {
            self.trace.push_step(
                "witness_lift",
                state_map(dims, sigma_top),
                None,
                "timeout_approximate",
            );
        }
        let cube = build_summary_cube(
            dims,
            env_summary,
            sigma_top,
            CubeStatus::BudgetCappedOverApprox,
            Vec::new(),
            Some(format!("求解器超时，安全过近似保留: {reason}")),
        );
        self.accepted_coords.push(sigma_top.to_vec());
        self.accepted.push(AcceptedEntry {
            coords: sigma_top.to_vec(),
            cube,
            has_residual_witness: false,
        });
    }
}

struct M2PruneOutcome {
    cubes: Vec<SummaryCube>,
    queries_used: usize,
    truncated: bool,
    all_minimal: bool,
    proof_scope: Option<ProofScope>,
    certificate: MinimalityCertificate,
}

type StateMap = BTreeMap<String, String>;

struct RefineTrace {
    enqueued: Vec<StateMap>,
    pruned: Vec<StateMap>,
}

struct TraceAccumulator {
    enabled: bool,
    dimensions: Vec<DimensionTrace>,
    total_state_space: u128,
    steps: Vec<BfsStepTrace>,
}

impl TraceAccumulator {
    fn new(enabled: bool, dims: &[TemporalLattice]) -> Self {
        if !enabled {
            return Self {
                enabled: false,
                dimensions: Vec::new(),
                total_state_space: 1,
                steps: Vec::new(),
            };
        }
        let dimensions = dims.iter().map(TemporalLattice::to_trace).collect();
        let total_state_space = dims
            .iter()
            .fold(1u128, |acc, d| acc.saturating_mul(d.nodes.len() as u128));
        Self {
            enabled: true,
            dimensions,
            total_state_space,
            steps: Vec::new(),
        }
    }

    fn push_step(
        &mut self,
        kind: &str,
        state: StateMap,
        reduce_expr: Option<String>,
        outcome: &str,
    ) {
        if !self.enabled {
            return;
        }
        let step = self.steps.len() + 1;
        self.steps.push(BfsStepTrace {
            step,
            kind: kind.to_string(),
            state,
            reduce_expr,
            outcome: outcome.to_string(),
            enqueued_children: Vec::new(),
            pruned_children: Vec::new(),
        });
    }

    fn push_refine_step(
        &mut self,
        kind: &str,
        state: StateMap,
        reduce_expr: Option<String>,
        refined: RefineTrace,
    ) {
        if !self.enabled {
            return;
        }
        let step = self.steps.len() + 1;
        self.steps.push(BfsStepTrace {
            step,
            kind: kind.to_string(),
            state,
            reduce_expr,
            outcome: "disjoint_refined".to_string(),
            enqueued_children: refined.enqueued,
            pruned_children: refined.pruned,
        });
    }

    fn push_prune_step(
        &mut self,
        kind: &str,
        state: StateMap,
        reduce_expr: Option<String>,
        pruned_children: Vec<StateMap>,
    ) {
        if !self.enabled {
            return;
        }
        let step = self.steps.len() + 1;
        self.steps.push(BfsStepTrace {
            step,
            kind: kind.to_string(),
            state,
            reduce_expr,
            outcome: "subtree_pruned".to_string(),
            enqueued_children: Vec::new(),
            pruned_children,
        });
    }

    fn finish(self, result: &AccessSummaryResult) -> Option<EnvTrace> {
        if !self.enabled {
            return None;
        }
        Some(EnvTrace {
            env: result.env.clone(),
            sigma_kind: result.sigma_kind,
            dimensions: self.dimensions,
            single_parent_axioms: result.single_parent_axioms.clone(),
            total_state_space: self.total_state_space,
            steps: self.steps,
            cubes: result.cubes.clone(),
            queries_used: result.queries_used,
            truncated: result.truncated,
        })
    }
}

fn no_decision_sig_summary(
    env_bundle: &CompiledEnvBundle,
    sigma_kind: SigmaKind,
    budget: &AccessSummaryBudget,
    config: &AnalysisConfig,
    record_trace: bool,
) -> (AccessSummaryResult, Option<EnvTrace>) {
    let mut trace = TraceAccumulator::new(record_trace, &[]);
    if trace.enabled {
        trace.push_step(
            "fast_no_decision_sig",
            BTreeMap::new(),
            None,
            "always_denies",
        );
    }
    let result = AccessSummaryResult {
        env: env_bundle.env_summary().clone(),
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
        single_parent_axioms: Vec::new(),
        required_entity_attr_has_tests: Vec::new(),
        minimality_cert: Some(MinimalityCertificate::from_outcome(
            budget.minimality_mode,
            true,
            true,
        )),
    };
    let env_trace = trace.finish(&result);
    (result, env_trace)
}

async fn summarize_single_env_with_lattice(
    ctx: &EnvSummaryCtx<'_>,
    env_lat: EnvLatticeBundle,
) -> Result<(AccessSummaryResult, Option<EnvTrace>)> {
    if !ctx.bundle.env_has_decision_sig(ctx.env_bundle) {
        return Ok(no_decision_sig_summary(
            ctx.env_bundle,
            ctx.sigma_kind,
            ctx.budget,
            ctx.config,
            ctx.record_trace,
        ));
    }
    let oracle = DualOracle::with_sigma_kind(ctx.bundle, ctx.config, ctx.sigma_kind);
    let out = summarize_single_env_with_oracle(&oracle, ctx, env_lat).await;
    oracle.shutdown().await;
    out
}

async fn summarize_single_env_with_oracle(
    oracle: &DualOracle<'_>,
    ctx: &EnvSummaryCtx<'_>,
    env_lat: EnvLatticeBundle,
) -> Result<(AccessSummaryResult, Option<EnvTrace>)> {
    let env_bundle = ctx.env_bundle;
    let sigma_kind = ctx.sigma_kind;
    let budget = ctx.budget;
    let config = ctx.config;
    let env_summary = env_bundle.env_summary().clone();
    let required_entity_attr_has_tests = collect_required_entity_attr_has_tests_for_env(
        ctx.bundle.lowered().as_cedar(),
        ctx.bundle.augmented_schema().as_ref(),
        env_bundle.env(),
    );

    let dims = env_lat.dims;
    let dim_names: Vec<String> = dims.iter().map(|d| d.key.clone()).collect();
    let single_parent_axioms = env_lat.single_parent_axioms;
    let axiom_enforce_terms = env_lat.axiom_enforce_terms;
    let mut truncated = env_lat.dims_truncated;
    let axioms_term = fold_and(&env_lat.single_parent_axiom_terms);
    let allow_term = env_bundle.decision_term(config.decision_mode).clone();
    let allow_with_axioms = conjoin(allow_term, axioms_term.clone());
    let sigma_top = vec![0usize; dims.len()];
    let total_state_space = dims
        .iter()
        .fold(1u128, |acc, d| acc.saturating_mul(d.nodes.len() as u128));
    let mut trace = TraceAccumulator::new(ctx.record_trace, &dims);

    // 3. 零查询预算：直接将 sigma_top 保守输出为 BudgetCappedOverApprox。
    if budget.max_queries == 0 {
        if trace.enabled {
            trace.push_step(
                "budget_exhausted",
                state_map(&dims, &sigma_top),
                None,
                "approximate_finding",
            );
        }
        let top_cube = build_summary_cube(
            &dims,
            &env_summary,
            &sigma_top,
            CubeStatus::BudgetCappedOverApprox,
            Vec::new(),
            Some(BUDGET_CAP_NOTE.to_string()),
        );
        let result = AccessSummaryResult {
            env: env_summary,
            sigma_kind,
            dimensions: dim_names,
            cubes: vec![top_cube],
            queries_used: 0,
            truncated: true,
            global_minimality_certified: false,
            proof_scope: None,
            single_parent_axioms,
            required_entity_attr_has_tests,
            minimality_cert: Some(MinimalityCertificate::from_outcome(
                budget.minimality_mode,
                true,
                false,
            )),
        };
        let env_trace = trace.finish(&result);
        return Ok((result, env_trace));
    }

    // 预注册本环境全部格节点布尔项与单亲公理/层级足迹约束，跨 fast_all_deny / 见证抬升 / BFS / M2 复用单进程会话。
    let mut session_extra_terms =
        Vec::with_capacity(env_lat.single_parent_axiom_terms.len() + axiom_enforce_terms.len());
    session_extra_terms.extend(env_lat.single_parent_axiom_terms.iter().cloned());
    session_extra_terms.extend(axiom_enforce_terms.iter().cloned());
    let probe_map = oracle
        .prepare_env_lattice_session(env_bundle, &dims, &session_extra_terms)
        .await?;

    let mut queries_used: usize = 0;
    let mut proof_scope: Option<ProofScope> = None;

    // 4. 零维度快速路径（单次查询即可定性 TOP）。
    if dims.is_empty() {
        let fast_reduce = if trace.enabled {
            Some(format_conjuncts(&single_parent_axioms))
        } else {
            None
        };
        queries_used += 1;
        let (cubes, m2_minimal) = match oracle
            .probe_unsat_or_witness_with_enforce(
                &env_summary,
                &allow_with_axioms,
                &axiom_enforce_terms,
                true,
                Some(DecisionKind::Allow),
            )
            .await?
        {
            ProbeResult::Unsat(scope) => {
                ProofScope::merge_into(&mut proof_scope, scope);
                trace.push_step(
                    "empty_dims_check",
                    BTreeMap::new(),
                    fast_reduce,
                    "always_denies",
                );
                (Vec::new(), true)
            }
            ProbeResult::Witness(witness) => {
                let top_scope_tier =
                    if sigma_kind == SigmaKind::Zero || ctx.bundle.executable_leaves().is_empty() {
                        TierLevel::Tier0ZeroHistory
                    } else {
                        TierLevel::Tier2ExactDecidable
                    };
                ProofScope::merge_into(
                    &mut proof_scope,
                    ProofScope::from_config(config, ProviderModelTier::None, top_scope_tier),
                );
                trace.push_step(
                    "empty_dims_check",
                    BTreeMap::new(),
                    fast_reduce,
                    "finding_accepted",
                );
                let mut cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma_top,
                    CubeStatus::VerifiedIrreducible,
                    vec![witness],
                    None,
                );
                // 零维场景下 TOP 的残余即全域自身，已持原生重放见证。
                cube.semantically_minimal = true;
                (vec![cube], true)
            }
            ProbeResult::Timeout(reason) => {
                truncated = true;
                trace.push_step(
                    "empty_dims_check",
                    BTreeMap::new(),
                    fast_reduce,
                    "timeout_approximate",
                );
                let cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma_top,
                    CubeStatus::BudgetCappedOverApprox,
                    Vec::new(),
                    Some(format!("求解器超时，安全过近似保留: {reason}")),
                );
                (vec![cube], false)
            }
            ProbeResult::Unknown => {
                trace.push_step(
                    "empty_dims_check",
                    BTreeMap::new(),
                    fast_reduce,
                    "may_gap_accepted",
                );
                let cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma_top,
                    CubeStatus::May,
                    Vec::new(),
                    Some(MAY_GAP_NOTE.to_string()),
                );
                (vec![cube], false)
            }
        };
        let result = AccessSummaryResult {
            env: env_summary,
            sigma_kind,
            dimensions: dim_names,
            cubes,
            queries_used,
            truncated,
            global_minimality_certified: m2_minimal && !truncated,
            proof_scope,
            single_parent_axioms,
            required_entity_attr_has_tests,
            minimality_cert: Some(MinimalityCertificate::from_outcome(
                budget.minimality_mode,
                true,
                m2_minimal,
            )),
        };
        let env_trace = trace.finish(&result);
        return Ok((result, env_trace));
    }

    let want_lift_probe = ctx.allow_witness_lifting
        && budget.enable_core_guided_refine
        && total_state_space > WITNESS_LIFT_MIN_STATE_SPACE
        && probe_map.is_some()
        && oracle.env_supports_witness_lifting(env_bundle).await?;
    let mut initial_probed_bools: Option<Vec<Option<bool>>> = None;

    // 5. 多维度快速全拒检查（仅在有剩余预算时执行，全拒环境仅耗 1 次查询；SAT 时保留同模型探测值供见证抬升）。
    if queries_used < budget.max_queries {
        let fast_reduce = if trace.enabled {
            Some(format_conjuncts(&single_parent_axioms))
        } else {
            None
        };
        queries_used += 1;
        let (fast_probe, fast_probed) = oracle
            .probe_unsat_or_witness_with_probing(
                &env_summary,
                &allow_with_axioms,
                &axiom_enforce_terms,
                false,
                Some(DecisionKind::Allow),
                want_lift_probe,
            )
            .await?;
        match fast_probe {
            ProbeResult::Unsat(scope) => {
                ProofScope::merge_into(&mut proof_scope, scope);
                if trace.enabled {
                    trace.push_step(
                        "fast_all_deny",
                        state_map(&dims, &sigma_top),
                        fast_reduce,
                        "always_denies",
                    );
                }
                let result = AccessSummaryResult {
                    env: env_summary,
                    sigma_kind,
                    dimensions: dim_names,
                    cubes: Vec::new(),
                    queries_used,
                    truncated,
                    global_minimality_certified: !truncated,
                    proof_scope,
                    single_parent_axioms,
                    required_entity_attr_has_tests,
                    minimality_cert: Some(MinimalityCertificate::from_outcome(
                        budget.minimality_mode,
                        true,
                        true,
                    )),
                };
                let env_trace = trace.finish(&result);
                return Ok((result, env_trace));
            }
            ProbeResult::Timeout(reason) => {
                truncated = true;
                if trace.enabled {
                    trace.push_step(
                        "fast_all_deny",
                        state_map(&dims, &sigma_top),
                        fast_reduce,
                        "timeout_approximate",
                    );
                }
                let top_cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma_top,
                    CubeStatus::BudgetCappedOverApprox,
                    Vec::new(),
                    Some(format!("求解器超时，安全过近似保留: {reason}")),
                );
                let result = AccessSummaryResult {
                    env: env_summary,
                    sigma_kind,
                    dimensions: dim_names,
                    cubes: vec![top_cube],
                    queries_used,
                    truncated,
                    global_minimality_certified: false,
                    proof_scope,
                    single_parent_axioms,
                    required_entity_attr_has_tests,
                    minimality_cert: Some(MinimalityCertificate::from_outcome(
                        budget.minimality_mode,
                        true,
                        false,
                    )),
                };
                let env_trace = trace.finish(&result);
                return Ok((result, env_trace));
            }
            ProbeResult::Witness(_) => {
                if !fast_probed.is_empty() {
                    initial_probed_bools = Some(fast_probed);
                }
                if trace.enabled {
                    trace.push_step(
                        "fast_all_deny",
                        state_map(&dims, &sigma_top),
                        fast_reduce,
                        "satisfiable",
                    );
                }
            }
            ProbeResult::Unknown => {
                if trace.enabled {
                    trace.push_step(
                        "fast_all_deny",
                        state_map(&dims, &sigma_top),
                        fast_reduce,
                        "unknown",
                    );
                }
            }
        }
    }

    let mut accepted: Vec<AcceptedEntry> = Vec::new();
    let mut accepted_coords: Vec<Vec<usize>> = Vec::new();

    // 5b. 模型驱动见证抬升（从 `fast_all_deny` 及后续未覆盖 SAT 见证的 `p(w)` 沿 `ancestor_lift_candidates` 贪心上爬，
    // 每条被接受的候选均经 `probe_reduce_with_core` 验证 `Allow /\ Reduce(c')` 与原生重放）。
    let mut fully_covered = false;
    if want_lift_probe
        && queries_used < budget.max_queries
        && let (Some(pmap), Some(init_probed)) = (probe_map.as_ref(), initial_probed_bools)
    {
        let lift_input = WitnessLiftInput {
            oracle,
            env_summary: &env_summary,
            dims: &dims,
            probe_map: pmap,
            allow_with_axioms: &allow_with_axioms,
            axiom_enforce_terms: &axiom_enforce_terms,
            single_parent_axioms: &single_parent_axioms,
            budget,
            total_state_space,
        };
        let mut lift_progress = WitnessLiftProgress {
            queries_used: &mut queries_used,
            truncated: &mut truncated,
            proof_scope: &mut proof_scope,
            accepted: &mut accepted,
            accepted_coords: &mut accepted_coords,
            trace: &mut trace,
        };
        fully_covered = Box::pin(run_witness_lifting_phase(
            &lift_input,
            init_probed,
            &mut lift_progress,
        ))
        .await?;
    }

    // 6. 标准 CAV 2020 Fig. 4 FIFO BFS 主循环（若见证抬升已证全覆盖则直接跳过）。
    let can_use_mask = dims_have_root_top(&dims);
    let mut accepted_masks: Vec<u128> = if can_use_mask {
        accepted_coords.iter().map(|c| fixed_dims_mask(c)).collect()
    } else {
        Vec::new()
    };
    let mut wkl: VecDeque<Vec<usize>> = if fully_covered {
        VecDeque::new()
    } else {
        VecDeque::from([sigma_top.clone()])
    };
    let mut visited: HashSet<Vec<usize>> = if fully_covered {
        HashSet::new()
    } else {
        HashSet::from([sigma_top])
    };

    while let Some(sigma) = wkl.pop_front() {
        // 出队包含剪枝（先用固定维度 u128 位掩码快速拒绝不可能覆盖的祖先）。
        if is_covered_with_masks(
            &dims,
            &sigma,
            &accepted_coords,
            &accepted_masks,
            can_use_mask,
        ) {
            if trace.enabled {
                trace.push_step(
                    "dequeue_pruned",
                    state_map(&dims, &sigma),
                    None,
                    "covered_by_finding",
                );
            }
            continue;
        }

        // 预算上限检查：入 `accepted` 与 `accepted_coords`，使队列中被覆盖的后继自动剪枝。
        if queries_used >= budget.max_queries {
            truncated = true;
            if trace.enabled {
                trace.push_step(
                    "budget_exhausted",
                    state_map(&dims, &sigma),
                    None,
                    "approximate_finding",
                );
            }
            let cube = build_summary_cube(
                &dims,
                &env_summary,
                &sigma,
                CubeStatus::BudgetCappedOverApprox,
                Vec::new(),
                Some(BUDGET_CAP_NOTE.to_string()),
            );
            if can_use_mask {
                accepted_masks.push(fixed_dims_mask(&sigma));
            }
            accepted_coords.push(sigma.clone());
            accepted.push(AcceptedEntry {
                coords: sigma,
                cube,
                has_residual_witness: false,
            });
            continue;
        }

        // 构造基公式 `allow_with_axioms /\ chi_sigma` 及按维排除假设（或全量 Reduce(sigma)）。
        let chi_sigma = cube_conjunction_term(&dims, &sigma);
        let base_formula = conjoin(allow_with_axioms.clone(), chi_sigma);
        let dim_assumptions = if budget.enable_core_guided_refine {
            build_dim_exclusion_assumptions(&dims, &sigma, "sa")
        } else {
            Vec::new()
        };
        let reduce_str = if trace.enabled {
            Some(build_reduce_expr_str(&dims, &sigma, &single_parent_axioms))
        } else {
            None
        };

        // 基公式结构永假：整棵子树为空，不消耗查询且直接剪枝。
        if base_formula == Term::from(false) {
            ProofScope::merge_into(
                &mut proof_scope,
                ProofScope::from_config(
                    config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                ),
            );
            if trace.enabled {
                let pruned = all_immediate_children(&dims, &sigma);
                trace.push_prune_step(
                    "structural_empty_subtree",
                    state_map(&dims, &sigma),
                    reduce_str,
                    pruned,
                );
            }
            continue;
        }

        let structural_false_dim = if budget.enable_core_guided_refine {
            dim_assumptions
                .iter()
                .find(|(_, _, term)| *term == Term::from(false))
                .map(|(k, _, _)| *k)
        } else {
            None
        };
        let mut reduce_term = Term::from(true);
        if !budget.enable_core_guided_refine {
            for (k, dim) in dims.iter().enumerate() {
                reduce_term = conjoin(reduce_term, dim.reduce_pred_term(sigma[k]));
                if reduce_term == Term::from(false) {
                    break;
                }
            }
        }

        // 结构空残余：不消耗查询，直接执行 Refine(sigma)。
        if structural_false_dim.is_some() || reduce_term == Term::from(false) {
            ProofScope::merge_into(
                &mut proof_scope,
                ProofScope::from_config(
                    config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                ),
            );
            let selected_dims = structural_false_dim.as_ref().map(std::slice::from_ref);
            let refined = refine_dims_into_worklist(
                &dims,
                &sigma,
                selected_dims,
                &mut visited,
                &mut wkl,
                &accepted_coords,
                &accepted_masks,
                can_use_mask,
                trace.enabled,
            );
            if trace.enabled {
                trace.push_refine_step(
                    "structural_empty_residual",
                    state_map(&dims, &sigma),
                    reduce_str,
                    refined,
                );
            }
            continue;
        }

        let mut extra_enforce = axiom_enforce_terms.clone();
        for (k, dim) in dims.iter().enumerate() {
            dim.collect_reduce_enforce_terms(sigma[k], &mut extra_enforce);
        }
        queries_used += 1;

        let (probe_result, core_opt) = if budget.enable_core_guided_refine {
            let (probe, core_status) = oracle
                .probe_reduce_with_core(
                    &env_summary,
                    &base_formula,
                    &dim_assumptions,
                    &extra_enforce,
                )
                .await?;
            (probe, Some(core_status))
        } else {
            let query_formula = conjoin(allow_with_axioms.clone(), reduce_term);
            let probe = oracle
                .probe_unsat_or_witness_with_enforce(
                    &env_summary,
                    &query_formula,
                    &extra_enforce,
                    true,
                    Some(DecisionKind::Allow),
                )
                .await?;
            (probe, None)
        };

        match probe_result {
            ProbeResult::Unsat(scope) => {
                ProofScope::merge_into(&mut proof_scope, scope);
                let mut decision = match &core_opt {
                    Some(core_status) => {
                        let pairs: Vec<(usize, String)> = dim_assumptions
                            .iter()
                            .map(|(k, name, _)| (*k, name.clone()))
                            .collect();
                        select_refine_dims_from_core(core_status, &pairs)
                    }
                    None => RefineDecision::AllActiveDims,
                };
                if decision == RefineDecision::PruneSubtree && !dim_assumptions.is_empty() {
                    let confirmed = if queries_used < budget.max_queries {
                        let mut base_enforce = axiom_enforce_terms.clone();
                        for (k, dim) in dims.iter().enumerate() {
                            dim.collect_node_enforce_terms(sigma[k], &mut base_enforce);
                        }
                        queries_used += 1;
                        match oracle
                            .probe_unsat_or_witness_with_enforce(
                                &env_summary,
                                &base_formula,
                                &base_enforce,
                                false,
                                Some(DecisionKind::Allow),
                            )
                            .await?
                        {
                            ProbeResult::Unsat(base_scope) => {
                                ProofScope::merge_into(&mut proof_scope, base_scope);
                                true
                            }
                            ProbeResult::Witness(_)
                            | ProbeResult::Timeout(_)
                            | ProbeResult::Unknown => false,
                        }
                    } else {
                        false
                    };
                    if !confirmed {
                        decision = RefineDecision::AllActiveDims;
                    }
                }
                match decision {
                    RefineDecision::PruneSubtree => {
                        if trace.enabled {
                            let pruned = all_immediate_children(&dims, &sigma);
                            trace.push_prune_step(
                                "bfs_query",
                                state_map(&dims, &sigma),
                                reduce_str,
                                pruned,
                            );
                        }
                    }
                    RefineDecision::Dims(selected) => {
                        let refined = refine_dims_into_worklist(
                            &dims,
                            &sigma,
                            Some(&selected),
                            &mut visited,
                            &mut wkl,
                            &accepted_coords,
                            &accepted_masks,
                            can_use_mask,
                            trace.enabled,
                        );
                        if trace.enabled {
                            trace.push_refine_step(
                                "bfs_query",
                                state_map(&dims, &sigma),
                                reduce_str,
                                refined,
                            );
                        }
                    }
                    RefineDecision::AllActiveDims => {
                        let refined = refine_dims_into_worklist(
                            &dims,
                            &sigma,
                            None,
                            &mut visited,
                            &mut wkl,
                            &accepted_coords,
                            &accepted_masks,
                            can_use_mask,
                            trace.enabled,
                        );
                        if trace.enabled {
                            trace.push_refine_step(
                                "bfs_query",
                                state_map(&dims, &sigma),
                                reduce_str,
                                refined,
                            );
                        }
                    }
                }
            }
            ProbeResult::Witness(witness) => {
                if trace.enabled {
                    trace.push_step(
                        "bfs_query",
                        state_map(&dims, &sigma),
                        reduce_str,
                        "finding_accepted",
                    );
                }
                let cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma,
                    CubeStatus::VerifiedIrreducible,
                    vec![witness],
                    None,
                );
                if can_use_mask {
                    accepted_masks.push(fixed_dims_mask(&sigma));
                }
                accepted_coords.push(sigma.clone());
                accepted.push(AcceptedEntry {
                    coords: sigma,
                    cube,
                    has_residual_witness: true,
                });
            }
            ProbeResult::Timeout(reason) => {
                truncated = true;
                if trace.enabled {
                    trace.push_step(
                        "bfs_query",
                        state_map(&dims, &sigma),
                        reduce_str,
                        "timeout_approximate",
                    );
                }
                let cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma,
                    CubeStatus::BudgetCappedOverApprox,
                    Vec::new(),
                    Some(format!("求解器超时，安全过近似保留: {reason}")),
                );
                if can_use_mask {
                    accepted_masks.push(fixed_dims_mask(&sigma));
                }
                accepted_coords.push(sigma.clone());
                accepted.push(AcceptedEntry {
                    coords: sigma,
                    cube,
                    has_residual_witness: false,
                });
            }
            ProbeResult::Unknown => {
                if trace.enabled {
                    trace.push_step(
                        "bfs_query",
                        state_map(&dims, &sigma),
                        reduce_str,
                        "may_gap_accepted",
                    );
                }
                let cube = build_summary_cube(
                    &dims,
                    &env_summary,
                    &sigma,
                    CubeStatus::May,
                    Vec::new(),
                    Some(MAY_GAP_NOTE.to_string()),
                );
                if can_use_mask {
                    accepted_masks.push(fixed_dims_mask(&sigma));
                }
                accepted_coords.push(sigma.clone());
                accepted.push(AcceptedEntry {
                    coords: sigma,
                    cube,
                    has_residual_witness: false,
                });
            }
        }
    }

    // 7. M1 结构极大反链归约与 M2 串行语义冗余剪枝。
    let antichain = m1_keep_maximal_entries(&dims, accepted);
    let remaining_budget = budget.max_queries.saturating_sub(queries_used);
    let axiom_ctx = AxiomContext {
        axioms_term: &axioms_term,
        enforce_terms: &axiom_enforce_terms,
    };
    let m2 = m2_serial_prune_internal(
        oracle,
        env_bundle,
        &dims,
        &axiom_ctx,
        antichain,
        M2PruneOptions {
            max_queries: Some(remaining_budget),
            mode: budget.minimality_mode,
            trust_bfs_witness_shortcuts: true,
        },
    )
    .await?;
    queries_used += m2.queries_used;
    truncated |= m2.truncated;
    if let Some(scope) = m2.proof_scope {
        ProofScope::merge_into(&mut proof_scope, scope);
    }
    if proof_scope.is_none()
        && m2.cubes.iter().any(|cube| {
            cube.status == CubeStatus::VerifiedIrreducible
                && cube.static_cedar_exprs.is_empty()
                && cube.temporal_predicates.is_empty()
                && cube.static_predicates.keys().all(|k| k == "action")
        })
    {
        let top_scope_tier =
            if sigma_kind == SigmaKind::Zero || ctx.bundle.executable_leaves().is_empty() {
                TierLevel::Tier0ZeroHistory
            } else {
                TierLevel::Tier2ExactDecidable
            };
        ProofScope::merge_into(
            &mut proof_scope,
            ProofScope::from_config(config, ProviderModelTier::None, top_scope_tier),
        );
    }

    let result = AccessSummaryResult {
        env: env_summary,
        sigma_kind,
        dimensions: dim_names,
        cubes: m2.cubes,
        queries_used,
        truncated,
        global_minimality_certified: m2.all_minimal && !truncated,
        proof_scope,
        single_parent_axioms,
        required_entity_attr_has_tests,
        minimality_cert: Some(m2.certificate),
    };
    let env_trace = trace.finish(&result);
    Ok((result, env_trace))
}

fn resolve_deepest_coords_strict(
    dims: &[TemporalLattice],
    probe_map: &LatticeProbeMap,
    probed_bools: &[Option<bool>],
) -> Option<Vec<usize>> {
    if probed_bools.is_empty() {
        return None;
    }
    let coords = compute_deepest_coords(dims, &|dim_idx, node_id| {
        probe_map.eval(probed_bools, dim_idx, node_id) == Some(true)
    });
    if coords.len() != dims.len() {
        return None;
    }
    for (dim_idx, (dim, &leaf_id)) in dims.iter().zip(coords.iter()).enumerate() {
        if leaf_id >= dim.nodes.len() {
            return None;
        }
        let mut cur = leaf_id;
        let mut steps = 0usize;
        while cur != 0 {
            if steps >= dim.nodes.len() {
                return None;
            }
            steps += 1;
            if probe_map.eval(probed_bools, dim_idx, cur) != Some(true) {
                return None;
            }
            let parent = dim.nodes[cur].parent?;
            if parent >= dim.nodes.len() || parent == cur {
                return None;
            }
            for &sib in dim.idom(parent) {
                if sib != cur && probe_map.eval(probed_bools, dim_idx, sib) != Some(false) {
                    return None;
                }
            }
            cur = parent;
        }
        for &child_id in dim.idom(leaf_id) {
            if probe_map.eval(probed_bools, dim_idx, child_id) != Some(false) {
                return None;
            }
        }
    }
    Some(coords)
}

async fn run_witness_lifting_phase(
    input: &WitnessLiftInput<'_, '_>,
    initial_probed_bools: Vec<Option<bool>>,
    progress: &mut WitnessLiftProgress<'_>,
) -> Result<bool> {
    let dims = input.dims;
    let sigma_top = vec![0usize; dims.len()];
    let max_lift_cubes =
        usize::try_from((input.total_state_space / 2).min(MAX_WITNESS_LIFT_CUBES as u128))
            .unwrap_or(MAX_WITNESS_LIFT_CUBES)
            .max(1);
    let mut cur_probed = initial_probed_bools;
    let mut probed_unsat: HashSet<Vec<usize>> = HashSet::new();

    for _ in 0..max_lift_cubes {
        if *progress.queries_used >= input.budget.max_queries {
            return Ok(false);
        }
        let Some(start_coords) = resolve_deepest_coords_strict(dims, input.probe_map, &cur_probed)
        else {
            return Ok(false);
        };
        if is_covered(dims, &start_coords, progress.accepted_coords) {
            return Ok(false);
        }

        let mut cur = start_coords;
        let mut cur_witness: Option<TraceWitness> = None;

        // 贪心沿单轴直接父节点上爬，仅接受通过 `Allow /\ Reduce(cand)` 原生重放验真的祖先。
        loop {
            let candidates = ancestor_lift_candidates(dims, &cur, &sigma_top);
            let mut advanced = false;
            for cand in candidates {
                if probed_unsat.contains(&cand) || is_covered(dims, &cand, progress.accepted_coords)
                {
                    continue;
                }
                let chi_cand = cube_conjunction_term(dims, &cand);
                let base_formula = conjoin(input.allow_with_axioms.clone(), chi_cand);
                if base_formula == Term::from(false) {
                    probed_unsat.insert(cand);
                    continue;
                }
                let dim_assumptions = build_dim_exclusion_assumptions(dims, &cand, "lift");
                if dim_assumptions
                    .iter()
                    .any(|(_, _, t)| *t == Term::from(false))
                {
                    probed_unsat.insert(cand);
                    continue;
                }
                if *progress.queries_used >= input.budget.max_queries {
                    return Ok(false);
                }
                let mut extra_enforce = input.axiom_enforce_terms.to_vec();
                for (k, dim) in dims.iter().enumerate() {
                    dim.collect_reduce_enforce_terms(cand[k], &mut extra_enforce);
                }
                *progress.queries_used += 1;
                let (probe, _) = input
                    .oracle
                    .probe_reduce_with_core(
                        input.env_summary,
                        &base_formula,
                        &dim_assumptions,
                        &extra_enforce,
                    )
                    .await?;
                match probe {
                    ProbeResult::Witness(w_lift) => {
                        cur = cand;
                        cur_witness = Some(w_lift);
                        advanced = true;
                        break;
                    }
                    ProbeResult::Unsat(scope) => {
                        ProofScope::merge_into(progress.proof_scope, scope);
                        probed_unsat.insert(cand);
                    }
                    ProbeResult::Timeout(reason) => {
                        if let Some(w_verified) = cur_witness.take() {
                            if progress.trace.enabled {
                                let reduce_str =
                                    build_reduce_expr_str(dims, &cur, input.single_parent_axioms);
                                progress.trace.push_step(
                                    "witness_lift",
                                    state_map(dims, &cur),
                                    Some(reduce_str),
                                    "finding_accepted",
                                );
                            }
                            let cube = build_summary_cube(
                                dims,
                                input.env_summary,
                                &cur,
                                CubeStatus::VerifiedIrreducible,
                                vec![w_verified],
                                None,
                            );
                            progress.accepted_coords.push(cur.clone());
                            progress.accepted.push(AcceptedEntry {
                                coords: cur,
                                cube,
                                has_residual_witness: true,
                            });
                        }
                        return Ok(progress.handle_timeout_or_handoff(
                            dims,
                            input.env_summary,
                            &sigma_top,
                            input.budget.max_queries,
                            &reason,
                        ));
                    }
                    ProbeResult::Unknown => {
                        return Ok(false);
                    }
                }
            }
            if !advanced {
                break;
            }
        }

        // 若未发生任何父节点抬升，显式对 `p(w)` 自身执行 `Allow /\ Reduce(p(w))` 重放核验。
        if cur_witness.is_none() {
            if probed_unsat.contains(&cur) {
                return Ok(false);
            }
            let chi_cur = cube_conjunction_term(dims, &cur);
            let base_formula = conjoin(input.allow_with_axioms.clone(), chi_cur);
            let dim_assumptions = build_dim_exclusion_assumptions(dims, &cur, "lift");
            if base_formula == Term::from(false)
                || dim_assumptions
                    .iter()
                    .any(|(_, _, t)| *t == Term::from(false))
            {
                return Ok(false);
            }
            if *progress.queries_used >= input.budget.max_queries {
                return Ok(false);
            }
            let mut extra_enforce = input.axiom_enforce_terms.to_vec();
            for (k, dim) in dims.iter().enumerate() {
                dim.collect_reduce_enforce_terms(cur[k], &mut extra_enforce);
            }
            *progress.queries_used += 1;
            let (probe, _) = input
                .oracle
                .probe_reduce_with_core(
                    input.env_summary,
                    &base_formula,
                    &dim_assumptions,
                    &extra_enforce,
                )
                .await?;
            match probe {
                ProbeResult::Witness(w_cur) => {
                    cur_witness = Some(w_cur);
                }
                ProbeResult::Unsat(scope) => {
                    ProofScope::merge_into(progress.proof_scope, scope);
                    return Ok(false);
                }
                ProbeResult::Timeout(reason) => {
                    return Ok(progress.handle_timeout_or_handoff(
                        dims,
                        input.env_summary,
                        &sigma_top,
                        input.budget.max_queries,
                        &reason,
                    ));
                }
                ProbeResult::Unknown => {
                    return Ok(false);
                }
            }
        }

        let Some(w_verified) = cur_witness else {
            return Ok(false);
        };
        if progress.trace.enabled {
            let reduce_str = build_reduce_expr_str(dims, &cur, input.single_parent_axioms);
            progress.trace.push_step(
                "witness_lift",
                state_map(dims, &cur),
                Some(reduce_str),
                "finding_accepted",
            );
        }
        let cube = build_summary_cube(
            dims,
            input.env_summary,
            &cur,
            CubeStatus::VerifiedIrreducible,
            vec![w_verified],
            None,
        );
        let reached_top = cur == sigma_top;
        progress.accepted_coords.push(cur.clone());
        progress.accepted.push(AcceptedEntry {
            coords: cur,
            cube,
            has_residual_witness: true,
        });
        if reached_top {
            return Ok(true);
        }

        // 仅用当前已接受集合的极大反链构造阻断公式 `Allow /\ axioms /\ /\_{c} !chi_c`。
        let can_use_mask = dims_have_root_top(dims);
        let coord_masks: Vec<u128> = if can_use_mask {
            progress
                .accepted_coords
                .iter()
                .map(|c| fixed_dims_mask(c))
                .collect()
        } else {
            Vec::new()
        };
        let maximal_indices: Vec<usize> = (0..progress.accepted_coords.len())
            .filter(|&i| {
                !progress
                    .accepted_coords
                    .iter()
                    .enumerate()
                    .any(|(j, other)| {
                        if j == i || (can_use_mask && (coord_masks[j] & !coord_masks[i]) != 0) {
                            false
                        } else if progress.accepted_coords[i] == *other {
                            j < i
                        } else {
                            cube_refines(dims, &progress.accepted_coords[i], other)
                        }
                    })
            })
            .collect();
        let mut uncovered = input.allow_with_axioms.clone();
        let mut block_enforce = input.axiom_enforce_terms.to_vec();
        for &idx in &maximal_indices {
            let coords = &progress.accepted_coords[idx];
            let chi = cube_conjunction_term(dims, coords);
            let neg_chi = if chi == Term::from(true) {
                Term::from(false)
            } else if chi == Term::from(false) {
                Term::from(true)
            } else {
                term_factory::not(chi)
            };
            uncovered = conjoin(uncovered, neg_chi);
            for (k, dim) in dims.iter().enumerate() {
                dim.collect_node_enforce_terms(coords[k], &mut block_enforce);
            }
            if uncovered == Term::from(false) {
                break;
            }
        }
        if uncovered == Term::from(false) {
            return Ok(true);
        }
        if *progress.queries_used >= input.budget.max_queries {
            return Ok(false);
        }
        *progress.queries_used += 1;
        let (next_probe, next_probed) = input
            .oracle
            .probe_unsat_or_witness_with_probing(
                input.env_summary,
                &uncovered,
                &block_enforce,
                true,
                Some(DecisionKind::Allow),
                true,
            )
            .await?;
        match next_probe {
            ProbeResult::Unsat(scope) => {
                ProofScope::merge_into(progress.proof_scope, scope);
                if progress.trace.enabled {
                    progress.trace.push_step(
                        "witness_lift_complete",
                        state_map(dims, &sigma_top),
                        None,
                        "all_covered",
                    );
                }
                return Ok(true);
            }
            ProbeResult::Witness(_) => {
                cur_probed = next_probed;
            }
            ProbeResult::Timeout(reason) => {
                return Ok(progress.handle_timeout_or_handoff(
                    dims,
                    input.env_summary,
                    &sigma_top,
                    input.budget.max_queries,
                    &reason,
                ));
            }
            ProbeResult::Unknown => {
                return Ok(false);
            }
        }
    }

    Ok(false)
}

fn all_immediate_children(dims: &[TemporalLattice], sigma: &[usize]) -> Vec<StateMap> {
    let mut out = Vec::new();
    for (k, dim) in dims.iter().enumerate() {
        for &child_id in dim.idom(sigma[k]) {
            let mut next = sigma.to_vec();
            next[k] = child_id;
            out.push(state_map(dims, &next));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn refine_dims_into_worklist(
    dims: &[TemporalLattice],
    sigma: &[usize],
    selected_dims: Option<&[usize]>,
    visited: &mut HashSet<Vec<usize>>,
    wkl: &mut VecDeque<Vec<usize>>,
    accepted_coords: &[Vec<usize>],
    accepted_masks: &[u128],
    can_use_mask: bool,
    record_trace: bool,
) -> RefineTrace {
    let mut enqueued = Vec::new();
    let mut pruned = Vec::new();
    for (k, dim) in dims.iter().enumerate() {
        let dim_selected = selected_dims.is_none_or(|sel| sel.contains(&k));
        for &child_id in dim.idom(sigma[k]) {
            let mut next = sigma.to_vec();
            next[k] = child_id;
            if dim_selected
                && !visited.contains(&next)
                && !is_covered_with_masks(
                    dims,
                    &next,
                    accepted_coords,
                    accepted_masks,
                    can_use_mask,
                )
            {
                if record_trace {
                    enqueued.push(state_map(dims, &next));
                }
                visited.insert(next.clone());
                wkl.push_back(next);
            } else if record_trace {
                pruned.push(state_map(dims, &next));
            }
        }
    }
    RefineTrace { enqueued, pruned }
}

/// M1 后置归约：合并相同坐标并保留结构极大反链。
///
/// 因维度格保留隐式残余，子节点并不构成父节点完备划分，严禁执行兄弟折叠；
/// 被吸收子立方体仅向覆盖它的极大元迁移 `witnesses`，不升级父节点状态或残余见证标记。
pub fn m1_keep_maximal_antichain(
    dims: &[TemporalLattice],
    accepted: Vec<(Vec<usize>, SummaryCube)>,
) -> Vec<(Vec<usize>, SummaryCube)> {
    let entries = accepted
        .into_iter()
        .map(|(coords, cube)| AcceptedEntry {
            coords,
            cube,
            has_residual_witness: false,
        })
        .collect();
    m1_keep_maximal_entries(dims, entries)
        .into_iter()
        .map(|entry| (entry.coords, entry.cube))
        .collect()
}

fn m1_keep_maximal_entries(
    dims: &[TemporalLattice],
    accepted: Vec<AcceptedEntry>,
) -> Vec<AcceptedEntry> {
    // 1. 相同坐标去重，保留较高 status_rank 并合并见证。
    let mut by_coords: BTreeMap<Vec<usize>, AcceptedEntry> = BTreeMap::new();
    for entry in accepted {
        match by_coords.entry(entry.coords.clone()) {
            Entry::Occupied(mut occ) => merge_entry_into(occ.get_mut(), entry),
            Entry::Vacant(vac) => {
                vac.insert(entry);
            }
        }
    }

    // 2. 过滤结构极大元，严禁折叠非完备兄弟（先以固定维度 u128 位掩码预过滤）。
    let entries: Vec<AcceptedEntry> = by_coords.into_values().collect();
    let can_use_mask = dims_have_root_top(dims);
    let masks: Vec<u128> = if can_use_mask {
        entries.iter().map(|e| fixed_dims_mask(&e.coords)).collect()
    } else {
        Vec::new()
    };
    let mut absorbed_by: Vec<Option<usize>> = vec![None; entries.len()];
    for (i, ei) in entries.iter().enumerate() {
        if let Some((j, _)) = entries.iter().enumerate().find(|(j, ej)| {
            *j != i
                && (!can_use_mask || (masks[*j] & !masks[i]) == 0)
                && cube_refines(dims, &ei.coords, &ej.coords)
        }) {
            absorbed_by[i] = Some(j);
        }
    }

    let mut result_map: BTreeMap<usize, AcceptedEntry> = BTreeMap::new();
    for (idx, entry) in entries.iter().enumerate() {
        if absorbed_by[idx].is_none() {
            result_map.insert(idx, entry.clone());
        }
    }

    // 3. 仅迁移被吸收子立方体的 witnesses，严禁升级父节点的 status 或 has_residual_witness。
    for (idx, target_opt) in absorbed_by.iter().enumerate() {
        let Some(mut target) = *target_opt else {
            continue;
        };
        while let Some(next) = absorbed_by[target] {
            target = next;
        }
        if let Some(keeper) = result_map.get_mut(&target) {
            for witness in &entries[idx].cube.witnesses {
                if !keeper.cube.witnesses.contains(witness) {
                    keeper.cube.witnesses.push(witness.clone());
                }
            }
        }
    }

    result_map.into_values().collect()
}

fn validate_m2_candidates(
    dims: &[TemporalLattice],
    candidates: &[(Vec<usize>, SummaryCube)],
) -> Result<()> {
    for (cand_idx, (coords, _)) in candidates.iter().enumerate() {
        if coords.len() != dims.len() {
            return Err(Error::InvalidArgs(format!(
                "candidates[{cand_idx}] 坐标长度 {} 与 dims 长度 {} 不匹配",
                coords.len(),
                dims.len()
            )));
        }
        for (dim_idx, (dim, &node_id)) in dims.iter().zip(coords.iter()).enumerate() {
            if node_id >= dim.nodes.len() {
                return Err(Error::InvalidArgs(format!(
                    "candidates[{cand_idx}] 在维度 `{}`（索引 {dim_idx}）的节点索引 {node_id} 越界（nodes.len() = {}）",
                    dim.key,
                    dim.nodes.len()
                )));
            }
        }
    }
    Ok(())
}

/// M2 双模后置归约：按固定顺序串行更新活跃集，仅在全域证空独占区域时删减，
/// 并返回区分删减保持性质与保留立方体不可约性的 [`MinimalityCertificate`]。
///
/// 公开入口严格校验 `coords` 长度与节点下标边界，不信任调用方自行标记的 `VerifiedIrreducible`
/// 或结构互斥快路径，并拒绝缺少显式单亲互斥公理的 [`TemporalLatticeKind::SingleParentTree`] 维度
/// （此类场景请改用 [`m2_serial_prune_with_bundle`]）。
pub async fn m2_serial_prune_with_mode(
    oracle: &DualOracle<'_>,
    env_bundle: &CompiledEnvBundle,
    dims: &[TemporalLattice],
    candidates: Vec<(Vec<usize>, SummaryCube)>,
    mode: MinimalityMode,
) -> Result<(Vec<SummaryCube>, bool, MinimalityCertificate)> {
    if let Some(dim) = dims
        .iter()
        .find(|d| d.kind == TemporalLatticeKind::SingleParentTree)
    {
        return Err(Error::InvalidArgs(format!(
            "维度 `{}` 为 SingleParentTree，必须通过 `m2_serial_prune_with_bundle` 提供显式单亲互斥公理",
            dim.key
        )));
    }
    validate_m2_candidates(dims, &candidates)?;
    let entries = candidates
        .into_iter()
        .map(|(coords, cube)| AcceptedEntry {
            coords,
            cube,
            has_residual_witness: false,
        })
        .collect();
    let true_term = Term::from(true);
    let axiom_ctx = AxiomContext {
        axioms_term: &true_term,
        enforce_terms: &[],
    };
    let outcome = m2_serial_prune_internal(
        oracle,
        env_bundle,
        dims,
        &axiom_ctx,
        entries,
        M2PruneOptions {
            max_queries: None,
            mode,
            trust_bfs_witness_shortcuts: false,
        },
    )
    .await?;
    Ok((outcome.cubes, outcome.all_minimal, outcome.certificate))
}

/// M2 双模后置归约（显式 [`EnvLatticeBundle`] 入口）：携带核验通过的单亲互斥公理与层级足迹约束，
/// 适用于包含 [`TemporalLatticeKind::SingleParentTree`] 维度的场景。
///
/// 与 [`m2_serial_prune_with_mode`] 一致，严格校验 `coords` 边界且不盲信调用方传入的见证短路标记。
pub async fn m2_serial_prune_with_bundle(
    oracle: &DualOracle<'_>,
    env_bundle: &CompiledEnvBundle,
    lattice_bundle: &EnvLatticeBundle,
    candidates: Vec<(Vec<usize>, SummaryCube)>,
    mode: MinimalityMode,
) -> Result<(Vec<SummaryCube>, bool, MinimalityCertificate)> {
    validate_m2_candidates(&lattice_bundle.dims, &candidates)?;
    let entries = candidates
        .into_iter()
        .map(|(coords, cube)| AcceptedEntry {
            coords,
            cube,
            has_residual_witness: false,
        })
        .collect();
    let axioms_term = fold_and(&lattice_bundle.single_parent_axiom_terms);
    let axiom_ctx = AxiomContext {
        axioms_term: &axioms_term,
        enforce_terms: &lattice_bundle.axiom_enforce_terms,
    };
    let outcome = m2_serial_prune_internal(
        oracle,
        env_bundle,
        &lattice_bundle.dims,
        &axiom_ctx,
        entries,
        M2PruneOptions {
            max_queries: None,
            mode,
            trust_bfs_witness_shortcuts: false,
        },
    )
    .await?;
    Ok((outcome.cubes, outcome.all_minimal, outcome.certificate))
}

/// M2 后置归约（兼容入口）：委托 [`m2_serial_prune_with_mode`] 使用 [`MinimalityMode::TargetAllow`]。
pub async fn m2_serial_prune_redundant(
    oracle: &DualOracle<'_>,
    env_bundle: &CompiledEnvBundle,
    dims: &[TemporalLattice],
    antichain: Vec<(Vec<usize>, SummaryCube)>,
) -> Result<(Vec<SummaryCube>, bool)> {
    let (cubes, all_minimal, _) = m2_serial_prune_with_mode(
        oracle,
        env_bundle,
        dims,
        antichain,
        MinimalityMode::TargetAllow,
    )
    .await?;
    Ok((cubes, all_minimal))
}

enum RawCedarCheck {
    Unsat,
    Sat,
    Timeout(String),
}

fn env_has_non_optional_provider(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> bool {
    let mut pfs = bundle.lowered().provider_fields().peekable();
    if pfs.peek().is_none() {
        return false;
    }
    let ctx_ty = env_bundle.symenv().request.context.type_of();
    let prov_rty = match &ctx_ty {
        TermType::Record { rty } => match rty.get("providers") {
            Some(TermType::Record { rty: prov_rty }) => Some(prov_rty),
            _ => None,
        },
        _ => None,
    };
    pfs.any(|pf| {
        !prov_rty
            .and_then(|rty| rty.get(pf.id.as_str()))
            .is_some_and(|ty| matches!(ty, TermType::Option { .. }))
    })
}

fn term_mentions_providers_or_leaves(
    term: &Term,
    env_bundle: &CompiledEnvBundle,
    bundle: &CompiledDogwoodBundle,
) -> bool {
    let mut leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    leaf_ids.extend(bundle.lowered().temporal_fields().map(|f| f.id.as_str()));
    leaf_ids.extend(
        bundle
            .lowered()
            .nonrelativized_temporal_fields()
            .map(|f| f.id.as_str()),
    );
    let ctx_term = &env_bundle.symenv().request.context;
    let mut visited: BTreeSet<&Term> = BTreeSet::new();
    term_mentions_providers_or_leaves_rec(term, ctx_term, &leaf_ids, &mut visited)
}

fn term_mentions_providers_or_leaves_rec<'a>(
    term: &'a Term,
    ctx_term: &Term,
    leaf_ids: &BTreeSet<&str>,
    visited: &mut BTreeSet<&'a Term>,
) -> bool {
    if !visited.insert(term) {
        return false;
    }
    if term == ctx_term {
        return true;
    }
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => {
            attr.as_str() == "providers" || leaf_ids.contains(attr.as_str())
        }
        Term::App { args, .. } => args
            .iter()
            .any(|arg| term_mentions_providers_or_leaves_rec(arg, ctx_term, leaf_ids, visited)),
        Term::Some(inner) => {
            term_mentions_providers_or_leaves_rec(inner, ctx_term, leaf_ids, visited)
        }
        Term::Set { elts, .. } => elts
            .iter()
            .any(|elt| term_mentions_providers_or_leaves_rec(elt, ctx_term, leaf_ids, visited)),
        Term::Record(rec) => rec
            .values()
            .any(|val| term_mentions_providers_or_leaves_rec(val, ctx_term, leaf_ids, visited)),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => false,
    }
}

async fn m2_serial_prune_internal(
    oracle: &DualOracle<'_>,
    env_bundle: &CompiledEnvBundle,
    dims: &[TemporalLattice],
    axiom_ctx: &AxiomContext<'_>,
    mut active: Vec<AcceptedEntry>,
    options: M2PruneOptions,
) -> Result<M2PruneOutcome> {
    let mode = options.mode;
    let max_queries = options.max_queries;
    if active.is_empty() {
        return Ok(M2PruneOutcome {
            cubes: Vec::new(),
            queries_used: 0,
            truncated: false,
            all_minimal: true,
            proof_scope: None,
            certificate: MinimalityCertificate::from_outcome(mode, true, true),
        });
    }

    let env = env_bundle.env_summary();
    let allow_term = env_bundle
        .decision_term(oracle.config.decision_mode)
        .clone();
    let mut used = 0usize;
    let mut truncated = false;
    let mut proof_scope: Option<ProofScope> = None;
    let mut session_prepared = false;

    let mut idx = 0usize;
    while idx < active.len() {
        if active[idx].cube.status == CubeStatus::BudgetCappedOverApprox {
            active[idx].cube.semantically_minimal = false;
            idx += 1;
            continue;
        }

        if options.trust_bfs_witness_shortcuts {
            let has_verified_witness = active[idx]
                .cube
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay);

            // 强 M2 残余引理快路径（数学规范 §4.3 L358）：处于反链中且持有经 BFS/抬升核验的自身原生重放残余见证时，
            // 由单维树序三分律有 `T /\ R_c <= T /\ E_c <= E_c`，在 Domain 与 TargetAllow 下均 0 查询通过。
            let can_use_mask = dims_have_root_top(dims);
            let cur_mask = if can_use_mask {
                fixed_dims_mask(&active[idx].coords)
            } else {
                0
            };
            let not_covered_by_other = active.iter().enumerate().all(|(j, other)| {
                j == idx
                    || (can_use_mask && (fixed_dims_mask(&other.coords) & !cur_mask) != 0)
                    || !cube_refines(dims, &active[idx].coords, &other.coords)
            });
            if active[idx].has_residual_witness && has_verified_witness && not_covered_by_other {
                active[idx].cube.semantically_minimal = true;
                idx += 1;
                continue;
            }

            // 结构互斥快路径：仅对内部 BFS 产物启用，与其余活跃立方体两两结构互斥且已有原生重放见证。
            let exact_mask_width = can_use_mask && dims.len() <= 128;
            let disjoint_from_others = active.iter().enumerate().all(|(j, other)| {
                if j == idx {
                    return true;
                }
                if exact_mask_width && (fixed_dims_mask(&other.coords) & cur_mask) == 0 {
                    return false;
                }
                cubes_structurally_disjoint(dims, &active[idx].coords, &other.coords)
            });
            if disjoint_from_others && has_verified_witness {
                active[idx].cube.semantically_minimal = true;
                idx += 1;
                continue;
            }
        }

        if max_queries.is_some_and(|cap| used >= cap) {
            active[idx].cube.semantically_minimal = false;
            active[idx]
                .cube
                .note
                .get_or_insert_with(|| BUDGET_CAP_NOTE.to_string());
            truncated = true;
            idx += 1;
            continue;
        }

        if !session_prepared {
            let mut extra = Vec::with_capacity(axiom_ctx.enforce_terms.len() + 1);
            if *axiom_ctx.axioms_term != Term::from(true) {
                extra.push(axiom_ctx.axioms_term.clone());
            }
            extra.extend(axiom_ctx.enforce_terms.iter().cloned());
            let _ = oracle
                .prepare_env_lattice_session(env_bundle, dims, &extra)
                .await?;
            session_prepared = true;
        }

        let active_coords: Vec<Vec<usize>> =
            active.iter().map(|entry| entry.coords.clone()).collect();
        let raw_excl = compute_dual_mode_cube_exclusivity_term(
            dims,
            &active_coords,
            idx,
            Some(&allow_term),
            mode,
        );
        let excl = conjoin(axiom_ctx.axioms_term.clone(), raw_excl);

        let mut extra_enforce = axiom_ctx.enforce_terms.to_vec();
        for entry in &active {
            for (dim, &node_id) in dims.iter().zip(entry.coords.iter()) {
                dim.collect_node_enforce_terms(node_id, &mut extra_enforce);
            }
        }

        let expected_decision = match mode {
            MinimalityMode::TargetAllow => Some(DecisionKind::Allow),
            MinimalityMode::Domain => None,
        };
        used += 1;
        match oracle
            .probe_unsat_or_witness_with_enforce(
                env,
                &excl,
                &extra_enforce,
                true,
                expected_decision,
            )
            .await?
        {
            ProbeResult::Unsat(scope) => {
                // 在 `Domain` 模式下，上述探针运行于 `Omega_cedar`（排除了非可选 Provider 的 pre-Cedar 报错输入）。
                // 若存在非可选 Provider 且排他项非结构永假：
                // - 当 `excl` 与 `extra_enforce` 均不引用 `context.providers.*` 或时序叶时，追加原始 Cedar
                //   `TypedImageDomain` UNSAT 复核；
                // - 否则无法在 `Omega \ Omega_cedar` 上验证冗余性，保守保留该立方体并置
                //   `semantically_minimal = false`，确保 `DomainUnionPreserved` 证书严格成立。
                let structurally_false = excl == Term::from(false)
                    || extra_enforce.iter().any(|t| *t == Term::from(false));
                let needs_pre_cedar_domain_check = mode == MinimalityMode::Domain
                    && !structurally_false
                    && env_has_non_optional_provider(oracle.bundle, env_bundle);
                if needs_pre_cedar_domain_check {
                    let can_check_raw_cedar =
                        !term_mentions_providers_or_leaves(&excl, env_bundle, oracle.bundle)
                            && !extra_enforce.iter().any(|t| {
                                term_mentions_providers_or_leaves(t, env_bundle, oracle.bundle)
                            });
                    if !can_check_raw_cedar {
                        active[idx].cube.semantically_minimal = false;
                        active[idx].cube.note.get_or_insert_with(|| {
                            "存在非可选 Provider 且排他项涉及时序叶或 Provider 字段，无法复核 pre-Cedar 报错域，已保守保留以保持 DomainUnionPreserved".to_string()
                        });
                        idx += 1;
                        continue;
                    }
                    if max_queries.is_some_and(|cap| used >= cap) {
                        active[idx].cube.semantically_minimal = false;
                        active[idx]
                            .cube
                            .note
                            .get_or_insert_with(|| BUDGET_CAP_NOTE.to_string());
                        truncated = true;
                        idx += 1;
                        continue;
                    }
                    used += 1;
                    match oracle
                        .check_raw_cedar_excl_unsat(env_bundle, &excl, &extra_enforce)
                        .await?
                    {
                        RawCedarCheck::Unsat => {
                            ProofScope::merge_into(&mut proof_scope, scope);
                            active.remove(idx);
                        }
                        RawCedarCheck::Sat => {
                            active[idx].cube.semantically_minimal = false;
                            idx += 1;
                        }
                        RawCedarCheck::Timeout(reason) => {
                            active[idx].cube.semantically_minimal = false;
                            active[idx].cube.note.get_or_insert_with(|| {
                                format!("求解器超时，未能完成极小性核验: {reason}")
                            });
                            truncated = true;
                            idx += 1;
                        }
                    }
                } else {
                    ProofScope::merge_into(&mut proof_scope, scope);
                    // 全域 UNSAT 证明语义冗余：立即串行删减并丢弃局部见证，严禁盲目迁移。
                    active.remove(idx);
                }
            }
            ProbeResult::Witness(witness) => {
                active[idx].cube.semantically_minimal = true;
                let is_allow_witness = !witness.verdicts.is_empty()
                    && witness
                        .verdicts
                        .iter()
                        .all(|v| v.decision == DecisionKind::Allow);
                if is_allow_witness && !active[idx].cube.witnesses.contains(&witness) {
                    active[idx].cube.witnesses.push(witness);
                }
                idx += 1;
            }
            ProbeResult::Timeout(reason) => {
                active[idx].cube.semantically_minimal = false;
                active[idx]
                    .cube
                    .note
                    .get_or_insert_with(|| format!("求解器超时，未能完成极小性核验: {reason}"));
                truncated = true;
                idx += 1;
            }
            ProbeResult::Unknown => {
                active[idx].cube.semantically_minimal = false;
                idx += 1;
            }
        }
    }

    let cubes: Vec<SummaryCube> = active.into_iter().map(|entry| entry.cube).collect();
    let all_minimal = cubes.iter().all(|c| c.semantically_minimal);
    let certificate = MinimalityCertificate::from_outcome(mode, true, all_minimal);
    Ok(M2PruneOutcome {
        cubes,
        queries_used: used,
        truncated,
        all_minimal,
        proof_scope,
        certificate,
    })
}

/// 构造 `SummaryCube`，同时填充 `static_predicates`、`static_cedar_exprs` 与 `temporal_predicates`。
pub(crate) fn build_summary_cube(
    dims: &[TemporalLattice],
    env: &RequestEnvSummary,
    coords: &[usize],
    status: CubeStatus,
    witnesses: Vec<TraceWitness>,
    note: Option<String>,
) -> SummaryCube {
    let mut static_predicates = BTreeMap::new();
    static_predicates.insert("action".to_string(), env.action.clone());
    let mut static_cedar_exprs = BTreeMap::new();
    let mut temporal_predicates = BTreeMap::new();

    for (dim, &node_id) in dims.iter().zip(coords.iter()) {
        if node_id == 0 {
            continue;
        }
        let node = &dim.nodes[node_id];
        if dim.family == AxisFamily::Temporal {
            temporal_predicates.insert(dim.key.clone(), node.label.clone());
        } else {
            static_predicates.insert(dim.key.clone(), node.label.clone());
            if dim.key != "action"
                && let Some(expr) = &node.cedar_expr
            {
                static_cedar_exprs.insert(dim.key.clone(), expr.clone());
            }
        }
    }

    SummaryCube {
        static_predicates,
        static_cedar_exprs,
        temporal_predicates,
        status,
        semantically_minimal: false,
        witnesses,
        note,
    }
}

/// 构造坐标向量对应的合取特征项 `chi_c`。
pub(crate) fn cube_conjunction_term(dims: &[TemporalLattice], coords: &[usize]) -> Term {
    let mut acc = Term::from(true);
    for (dim, &node_id) in dims.iter().zip(coords.iter()) {
        if let Some(compiled) = dim.compiled_terms.get(node_id).and_then(Option::as_ref) {
            acc = conjoin(acc, compiled.cedar_or_temporal_term.clone());
            if acc == Term::from(false) {
                break;
            }
        }
    }
    acc
}

/// 判定坐标 `child` 是否在逐维树序下细化 `ancestor`（`child <= ancestor`）。
pub(crate) fn cube_refines(dims: &[TemporalLattice], child: &[usize], ancestor: &[usize]) -> bool {
    child.len() == dims.len()
        && ancestor.len() == dims.len()
        && dims
            .iter()
            .enumerate()
            .all(|(i, lat)| lat.refines(child[i], ancestor[i]))
}

/// 检查所有维度格的根节点 `0`（`TOP`）均无父节点，以确保 `node != 0` 位掩码预过滤严格保真。
#[inline]
fn dims_have_root_top(dims: &[TemporalLattice]) -> bool {
    dims.iter()
        .all(|dim| dim.nodes.first().is_none_or(|n| n.parent.is_none()))
}

/// 计算前 128 维中非 `TOP`（已固定）维度的 `u128` 位掩码签名。
///
/// 对任意满足 `dims_have_root_top(dims)` 的树格，若 `child <= ancestor`，则必有
/// `(fixed_dims_mask(ancestor) & !fixed_dims_mask(child)) == 0`；反之可 $O(1)$ 安全剪除。
#[inline]
fn fixed_dims_mask(coords: &[usize]) -> u128 {
    let mut mask = 0u128;
    for (i, &node_id) in coords.iter().enumerate().take(128) {
        if node_id != 0 {
            mask |= 1u128 << i;
        }
    }
    mask
}

/// 判定坐标 `sigma` 是否已被 `accepted` 中任意坐标覆盖（复用预计算的 `accepted_masks` 位掩码）。
fn is_covered_with_masks(
    dims: &[TemporalLattice],
    sigma: &[usize],
    accepted: &[Vec<usize>],
    accepted_masks: &[u128],
    can_use_mask: bool,
) -> bool {
    if accepted.is_empty() || sigma.len() != dims.len() {
        return false;
    }
    if can_use_mask && accepted_masks.len() == accepted.len() {
        let sigma_mask = fixed_dims_mask(sigma);
        return accepted
            .iter()
            .zip(accepted_masks.iter())
            .any(|(acc, &acc_mask)| {
                (acc_mask & !sigma_mask) == 0 && cube_refines(dims, sigma, acc)
            });
    }
    accepted.iter().any(|acc| cube_refines(dims, sigma, acc))
}

/// 判定坐标 `sigma` 是否已被 `accepted` 中任意坐标覆盖（内置 `u128` 固定维度位掩码预过滤）。
pub(crate) fn is_covered(
    dims: &[TemporalLattice],
    sigma: &[usize],
    accepted: &[Vec<usize>],
) -> bool {
    if accepted.is_empty() || sigma.len() != dims.len() {
        return false;
    }
    let can_use_mask = dims_have_root_top(dims);
    if !can_use_mask {
        return accepted.iter().any(|acc| cube_refines(dims, sigma, acc));
    }
    let sigma_mask = fixed_dims_mask(sigma);
    accepted
        .iter()
        .any(|acc| (fixed_dims_mask(acc) & !sigma_mask) == 0 && cube_refines(dims, sigma, acc))
}

/// 判定两个坐标是否至少在一个维度上处于不可比的互斥子树中。
pub(crate) fn cubes_structurally_disjoint(
    dims: &[TemporalLattice],
    a: &[usize],
    b: &[usize],
) -> bool {
    a.len() == dims.len()
        && b.len() == dims.len()
        && dims
            .iter()
            .enumerate()
            .any(|(i, lat)| !lat.refines(a[i], b[i]) && !lat.refines(b[i], a[i]))
}

fn status_rank(status: CubeStatus) -> u8 {
    match status {
        CubeStatus::VerifiedIrreducible => 2,
        CubeStatus::May => 1,
        CubeStatus::BudgetCappedOverApprox => 0,
    }
}

fn merge_entry_into(target: &mut AcceptedEntry, other: AcceptedEntry) {
    let target_rank = status_rank(target.cube.status);
    let other_rank = status_rank(other.cube.status);
    if other_rank > target_rank {
        target.cube.status = other.cube.status;
        target.cube.note = other.cube.note;
    } else if other_rank == target_rank && target.cube.note.is_none() {
        target.cube.note = other.cube.note;
    }
    target.has_residual_witness |= other.has_residual_witness;
    for witness in other.cube.witnesses {
        if !target.cube.witnesses.contains(&witness) {
            target.cube.witnesses.push(witness);
        }
    }
}

fn fold_and(terms: &[Term]) -> Term {
    let mut acc = Term::from(true);
    for term in terms {
        acc = conjoin(acc, term.clone());
        if acc == Term::from(false) {
            break;
        }
    }
    acc
}

fn conjoin(a: Term, b: Term) -> Term {
    if a == Term::from(false) || b == Term::from(false) {
        Term::from(false)
    } else if a == Term::from(true) {
        b
    } else if b == Term::from(true) {
        a
    } else {
        term_factory::and(a, b)
    }
}

fn format_conjuncts(conjuncts: &[String]) -> String {
    match conjuncts {
        [] => "true".to_string(),
        [single] => single.clone(),
        many => many
            .iter()
            .map(|c| format!("({c})"))
            .collect::<Vec<_>>()
            .join(" && "),
    }
}

fn build_reduce_expr_str(
    dims: &[TemporalLattice],
    coords: &[usize],
    single_parent_axioms: &[String],
) -> String {
    let mut parts = Vec::new();
    for (k, dim) in dims.iter().enumerate() {
        dim.push_reduce_exprs(coords[k], &mut parts);
    }
    parts.extend(single_parent_axioms.iter().cloned());
    format_conjuncts(&parts)
}

fn state_map(dims: &[TemporalLattice], coords: &[usize]) -> StateMap {
    dims.iter()
        .enumerate()
        .map(|(k, dim)| {
            let id = coords[k];
            let label = if id == 0 {
                TOP_LABEL.to_string()
            } else {
                dim.nodes[id]
                    .cedar_expr
                    .clone()
                    .unwrap_or_else(|| dim.nodes[id].label.clone())
            };
            (dim.key.clone(), label)
        })
        .collect()
}

/// 从 `Term` 顶层合取提取对时序叶 `context.<leaf_id>` 的期望真值，供重放验证核查。
pub(crate) fn extract_expected_leaves(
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
            for arg in args.iter() {
                collect_leaf_lits(arg, ctx_term, leaf_ids, out);
            }
        }
        Term::App {
            op: Op::Not, args, ..
        } if args.len() == 1 => match &args[0] {
            Term::App {
                op: Op::Not,
                args: inner,
                ..
            } if inner.len() == 1 => {
                collect_leaf_lits(&inner[0], ctx_term, leaf_ids, out);
            }
            inner => {
                if let Some(lid) = match_leaf_get(inner, ctx_term, leaf_ids) {
                    out.insert(lid, false);
                }
            }
        },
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

#[cfg(test)]
mod tests {
    use cedar_policy::Policy;
    use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
    use dogwood_symcc::BoundCertificate;

    use super::super::types::{CompiledPredicateTerm, DimPriority, LatticeNode};
    use super::*;

    fn compile_simple_bundle(
        schema_src: &str,
        pol_src: &str,
        cfg: &AnalysisConfig,
    ) -> CompiledDogwoodBundle {
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("parse policy schema");
        let ss = ServiceSchema::defaults();
        CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, cfg).expect("compile bundle")
    }

    type CanonicalCubeKey = (
        BTreeMap<String, String>,
        BTreeMap<String, String>,
        CubeStatus,
    );

    fn canonical_cubes(res: &AccessSummaryResult) -> BTreeSet<CanonicalCubeKey> {
        res.cubes
            .iter()
            .map(|c| {
                (
                    c.static_predicates.clone(),
                    c.static_cedar_exprs.clone(),
                    c.status,
                )
            })
            .collect()
    }

    fn single_child_static_dim(
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        key: &str,
        label: &str,
        cedar_expr: &str,
    ) -> TemporalLattice {
        let env = env_bundle.env();
        let pol = Policy::parse(
            None,
            format!(
                "permit(principal is {}, action == {}, resource is {}) when {{ {cedar_expr} }};",
                env.principal(),
                env.action(),
                env.resource(),
            ),
        )
        .expect("parse single-child predicate");
        let term = bundle
            .compile_policy_match_term(&pol, env)
            .expect("compile single-child predicate");
        TemporalLattice {
            key: key.to_string(),
            family: AxisFamily::Context,
            kind: TemporalLatticeKind::StaticTree,
            priority: DimPriority::High,
            nodes: vec![
                LatticeNode {
                    id: 0,
                    label: TOP_LABEL.to_string(),
                    cedar_expr: None,
                    parent: None,
                    children: vec![1],
                },
                LatticeNode {
                    id: 1,
                    label: label.to_string(),
                    cedar_expr: Some(cedar_expr.to_string()),
                    parent: Some(0),
                    children: Vec::new(),
                },
            ],
            compiled_terms: vec![None, Some(CompiledPredicateTerm::new(1, term))],
        }
    }

    #[test]
    fn merge_scope_ranks_provider_tiers_drops_stale_certs_and_unions_platform_contract() {
        let cfg = AnalysisConfig::default();
        let mut t2 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ExactKnown,
            TierLevel::Tier2ExactDecidable,
        )
        .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        t2.platform_contract.require_unique_request_key = true;

        let mut t3 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::PointRefined,
            TierLevel::Tier3BoundedK(4),
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 4 }));
        t3.platform_contract.require_response_after_allowed_request = true;

        let mut merged = Some(t2.clone());
        ProofScope::merge_into(&mut merged, t3.clone());
        let merged = merged.expect("merged scope");
        assert_eq!(merged.tier_used, TierLevel::Tier3BoundedK(4));
        assert_eq!(merged.history_bound, Some(4));
        assert_eq!(merged.max_phys_history, None);
        assert_eq!(
            merged.bound_certificate,
            Some(BoundCertificate::BoundedFallback { max_history_k: 4 })
        );
        assert_eq!(merged.provider_tier, ProviderModelTier::PointRefined);
        assert!(merged.platform_contract.require_unique_request_key);
        assert!(
            merged
                .platform_contract
                .require_response_after_allowed_request
        );
        assert!(
            !merged
                .platform_contract
                .require_at_most_one_outcome_per_request
        );

        let rev = t3.merged(t2);
        assert_eq!(rev, merged);
    }

    #[test]
    fn s29_proof_scope_merge_is_commutative_across_tiers_and_max_phys_history() {
        let cfg = AnalysisConfig::default();
        let tiers = [
            TierLevel::Tier0ZeroHistory,
            TierLevel::Tier1AbstractOver,
            TierLevel::Tier2ExactDecidable,
            TierLevel::Tier3BoundedK(2),
            TierLevel::Tier3BoundedK(5),
        ];
        let prov_tiers = [
            ProviderModelTier::None,
            ProviderModelTier::ExactKnown,
            ProviderModelTier::PointRefined,
            ProviderModelTier::ContractOverApprox,
            ProviderModelTier::UninterpretedCongruence,
        ];
        let phys_caps = [None, Some(10u64), Some(100u64)];
        let certs = [
            None,
            Some(BoundCertificate::ZeroHistory),
            Some(BoundCertificate::BoundedFallback { max_history_k: 2 }),
        ];

        let mut samples = Vec::new();
        for &tier in &tiers {
            for &phys in &phys_caps {
                for &ptier in &prov_tiers {
                    for cert in &certs {
                        let mut s = ProofScope::from_config(&cfg, ptier, tier)
                            .with_bound_certificate(cert.clone());
                        s.max_phys_history = phys;
                        samples.push(s);
                    }
                }
            }
        }

        for a in &samples {
            for b in &samples {
                let ab = a.clone().merged(b.clone());
                let ba = b.clone().merged(a.clone());
                assert_eq!(ab, ba, "non-commutative merge for a={a:?}, b={b:?}");
            }
        }

        // Verify Tier1(100) + Tier2(200) takes min(100, 200) and retains Some(a) over None.
        let mut s1 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver);
        s1.max_phys_history = Some(100);
        let mut s2 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        s2.max_phys_history = Some(200);
        assert_eq!(s1.clone().merged(s2.clone()).max_phys_history, Some(100));
        assert_eq!(s2.merged(s1.clone()).max_phys_history, Some(100));

        let mut s2_none = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        s2_none.max_phys_history = None;
        assert_eq!(
            s1.clone().merged(s2_none.clone()).max_phys_history,
            Some(100)
        );
        assert_eq!(s2_none.merged(s1).max_phys_history, Some(100));
    }

    #[tokio::test]
    async fn s11_fallible_compiled_rhai_domain_mode_no_replay_mismatch() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                            y: Long,
                            z: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("parse provider decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("build service schema");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("parse policy schema");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Div(context.input.d) >= 1 && context.input.y == 1 };
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Div(context.input.d) >= 1 && context.input.z == 1 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("compile bundle with fallible provider");

        let budget = AccessSummaryBudget {
            minimality_mode: MinimalityMode::Domain,
            ..AccessSummaryBudget::default()
        };
        let summaries = summarize_access(&bundle, SigmaKind::Cond, &budget, &cfg)
            .await
            .expect("summarize_access under Domain mode must not fail with ReplayMismatch");
        assert_eq!(summaries.len(), 1);
        assert_eq!(summaries[0].cubes.len(), 2);
        assert!(summaries[0].global_minimality_certified);

        // Direct Domain-mode M2 `Excl_Omega` probes with `expected_decision: None` and overlapping cubes.
        let env_bundle = &bundle.envs()[0];
        let env_sum = env_bundle.env_summary();
        let y_dim = single_child_static_dim(
            &bundle,
            env_bundle,
            "context.input.y",
            "== 1",
            "context.input.y == 1",
        );
        let z_dim = single_child_static_dim(
            &bundle,
            env_bundle,
            "context.input.z",
            "== 1",
            "context.input.z == 1",
        );
        let yz_dims = vec![y_dim, z_dim];
        let c_y = build_summary_cube(&yz_dims, env_sum, &[1, 0], CubeStatus::May, vec![], None);
        let c_z = build_summary_cube(&yz_dims, env_sum, &[0, 1], CubeStatus::May, vec![], None);

        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::May);
        let (dom_cubes, dom_minimal, _) = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &yz_dims,
            vec![(vec![1, 0], c_y), (vec![0, 1], c_z)],
            MinimalityMode::Domain,
        )
        .await
        .expect("M2 Domain probe must not fail with ReplayMismatch");
        assert_eq!(dom_cubes.len(), 2);
        assert!(dom_minimal);

        let y_term = yz_dims[0].compiled_terms[1]
            .as_ref()
            .expect("y term")
            .cedar_or_temporal_term
            .clone();
        let over = oracle
            .over_unsat(env_sum, &y_term)
            .await
            .expect("over_unsat must not fail with ReplayMismatch");
        assert!(
            over.is_none(),
            "y == 1 is satisfiable on Omega_cedar (d != 0)"
        );

        // Pure-static cube `d == 0` fails closed pre-Cedar: retained in Domain mode, pruned in TargetAllow mode.
        let d_dim = single_child_static_dim(
            &bundle,
            env_bundle,
            "context.input.d",
            "== 0",
            "context.input.d == 0",
        );
        let d_dims = vec![d_dim];
        let c_d0 = build_summary_cube(&d_dims, env_sum, &[1], CubeStatus::May, vec![], None);
        let (d_dom, _, _) = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &d_dims,
            vec![(vec![1], c_d0.clone())],
            MinimalityMode::Domain,
        )
        .await
        .expect("Domain M2 on d == 0");
        assert_eq!(
            d_dom.len(),
            1,
            "d == 0 is nonempty in raw TypedImageDomain and must not be deleted in Domain mode"
        );
        let (d_tgt, d_tgt_min, _) = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &d_dims,
            vec![(vec![1], c_d0)],
            MinimalityMode::TargetAllow,
        )
        .await
        .expect("TargetAllow M2 on d == 0");
        assert!(
            d_tgt.is_empty(),
            "d == 0 fails closed to Deny and must be pruned in TargetAllow"
        );
        assert!(d_tgt_min);
        oracle.shutdown().await;
    }

    #[tokio::test]
    async fn s12_over_unsat_uses_cached_universe_for_clock_monitor_tier2() {
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.mem0_complete_k_cap = 0;
        cfg.tier2.enable_clock_monitor = true;
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Read" appliesTo { principal: [Agent], resource: [Doc] };
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Demo::Action::"Read", resource)
            when {
                temporal {
                    !(Demo::Action::"Read"::request{}) since within 10s Demo::Action::"Approve"::request{}
                }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("parse policy schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("build unpinned event schema");
        let bundle =
            CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("compile bundle");
        let read_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Read"))
            .expect("Read env");
        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let scope = oracle
            .over_unsat(
                read_env.env_summary(),
                read_env.decision_term(cfg.decision_mode),
            )
            .await
            .expect("over_unsat query")
            .expect("cached EventUniverse enables exact Tier-2 classification for over_unsat");
        assert!(matches!(
            scope.tier_used,
            TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable
        ));
        oracle.shutdown().await;
    }

    #[tokio::test]
    async fn s13_public_m2_validates_coords_rejects_unaxiomed_single_parent_and_ignores_forged_witnesses()
     {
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
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.tag == "a" };
            forbid(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource)
            when { context.input.tag == "b" };
        "#;
        let bundle = compile_simple_bundle(schema_src, pol_src, &cfg);
        let env_bundle = &bundle.envs()[0];
        let env_sum = env_bundle.env_summary();
        let budget = AccessSummaryBudget::default();
        let dims =
            build_env_lattice_bundle(&bundle, env_bundle, SigmaKind::Zero, &budget, &cfg).dims;
        let p_dim = dims
            .iter()
            .position(|d| d.family == AxisFamily::Principal)
            .expect("principal dim");
        let c_dim = dims
            .iter()
            .position(|d| d.family == AxisFamily::Context)
            .expect("tag dim");
        let alice = dims[p_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("alice"))
            .expect("alice node")
            .id;
        let bob = dims[p_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("bob"))
            .expect("bob node")
            .id;
        let tag_a = dims[c_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("\"a\""))
            .expect("tag a node")
            .id;
        let tag_b = dims[c_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("\"b\""))
            .expect("tag b node")
            .id;

        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Zero);

        // 1. Mismatched `coords.len()` is rejected with `Error::InvalidArgs`.
        let dummy_cube = build_summary_cube(&dims, env_sum, &[0, 0], CubeStatus::May, vec![], None);
        let bad_len = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &dims,
            vec![(vec![0], dummy_cube.clone())],
            MinimalityMode::TargetAllow,
        )
        .await;
        assert!(matches!(bad_len, Err(Error::InvalidArgs(_))));

        // 2. Out-of-bounds `node_id` is rejected with `Error::InvalidArgs`.
        let oob = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &dims,
            vec![(vec![dims[0].nodes.len(), 0], dummy_cube)],
            MinimalityMode::TargetAllow,
        )
        .await;
        assert!(matches!(oob, Err(Error::InvalidArgs(_))));

        // 3. Forged `VerifiedIrreducible` shared witness `(alice, "a")` on `c = (alice, TOP)` and `d = (TOP, "a")`.
        let shared_w = oracle
            .under_sat_replayed(env_sum, env_bundle.decision_term(cfg.decision_mode))
            .await
            .expect("witness query")
            .expect("alice/a witness");
        assert_eq!(shared_w.status, WitnessStatus::VerifiedReplay);

        let mut c_coords = vec![0usize; dims.len()];
        c_coords[p_dim] = alice;
        let mut d_coords = vec![0usize; dims.len()];
        d_coords[c_dim] = tag_a;
        let c_forged = build_summary_cube(
            &dims,
            env_sum,
            &c_coords,
            CubeStatus::VerifiedIrreducible,
            vec![shared_w.clone()],
            None,
        );
        let d_forged = build_summary_cube(
            &dims,
            env_sum,
            &d_coords,
            CubeStatus::VerifiedIrreducible,
            vec![shared_w.clone()],
            None,
        );
        let (pruned, all_min, _) = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &dims,
            vec![(c_coords, c_forged), (d_coords, d_forged)],
            MinimalityMode::TargetAllow,
        )
        .await
        .expect("M2 pruning must run SMT and succeed");
        assert_eq!(
            pruned.len(),
            1,
            "must NOT trust forged VerifiedIrreducible shared witness to short-circuit"
        );
        assert!(all_min);

        // 4. Forged witness on structurally disjoint empty cube `(bob, "b")` must NOT short-circuit.
        let mut bob_coords = vec![0usize; dims.len()];
        bob_coords[p_dim] = bob;
        bob_coords[c_dim] = tag_b;
        let mut alice_coords = vec![0usize; dims.len()];
        alice_coords[p_dim] = alice;
        alice_coords[c_dim] = tag_a;
        let bob_forged = build_summary_cube(
            &dims,
            env_sum,
            &bob_coords,
            CubeStatus::VerifiedIrreducible,
            vec![shared_w.clone()],
            None,
        );
        let alice_cube = build_summary_cube(
            &dims,
            env_sum,
            &alice_coords,
            CubeStatus::VerifiedIrreducible,
            vec![shared_w],
            None,
        );
        let (disjoint_pruned, disjoint_min, _) = m2_serial_prune_with_mode(
            &oracle,
            env_bundle,
            &dims,
            vec![(bob_coords, bob_forged), (alice_coords, alice_cube)],
            MinimalityMode::TargetAllow,
        )
        .await
        .expect("M2 disjoint check");
        assert_eq!(disjoint_pruned.len(), 1);
        assert!(disjoint_min);
        assert!(
            disjoint_pruned[0]
                .static_predicates
                .values()
                .any(|v| v.contains("alice"))
        );
        oracle.shutdown().await;

        // 5. Reject `SingleParentTree` without explicit axioms; accept via `m2_serial_prune_with_bundle`.
        let sp_schema = r#"
            namespace Demo {
                entity Org;
                entity User in [Org];
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc] };
            }
        "#;
        let sp_pol = r#"
            permit(principal in Demo::Org::"o-1", action == Demo::Action::"Read", resource);
            forbid(principal in Demo::Org::"o-2", action == Demo::Action::"Read", resource);
        "#;
        let sp_bundle = compile_simple_bundle(sp_schema, sp_pol, &cfg);
        let sp_env = &sp_bundle.envs()[0];
        let sp_budget = AccessSummaryBudget {
            single_parent_types: vec!["Demo::Org".to_string()],
            ..AccessSummaryBudget::default()
        };
        let sp_lat =
            build_env_lattice_bundle(&sp_bundle, sp_env, SigmaKind::Cond, &sp_budget, &cfg);
        assert!(
            sp_lat
                .dims
                .iter()
                .any(|d| d.kind == TemporalLatticeKind::SingleParentTree)
        );
        let sp_oracle = DualOracle::with_sigma_kind(&sp_bundle, &cfg, SigmaKind::Cond);
        assert!(matches!(
            m2_serial_prune_with_mode(
                &sp_oracle,
                sp_env,
                &sp_lat.dims,
                Vec::new(),
                MinimalityMode::Domain,
            )
            .await,
            Err(Error::InvalidArgs(_))
        ));
        assert!(matches!(
            m2_serial_prune_redundant(&sp_oracle, sp_env, &sp_lat.dims, Vec::new()).await,
            Err(Error::InvalidArgs(_))
        ));
        let sp_dim_idx = sp_lat
            .dims
            .iter()
            .position(|d| d.kind == TemporalLatticeKind::SingleParentTree)
            .expect("single-parent dim");
        let o1_id = sp_lat.dims[sp_dim_idx]
            .nodes
            .iter()
            .find(|n| n.label.contains("o-1"))
            .expect("o-1 node")
            .id;
        let mut o1_coords = vec![0usize; sp_lat.dims.len()];
        o1_coords[sp_dim_idx] = o1_id;
        let o1_cube = build_summary_cube(
            &sp_lat.dims,
            sp_env.env_summary(),
            &o1_coords,
            CubeStatus::May,
            vec![],
            None,
        );
        let (sp_cubes, sp_min, _) = m2_serial_prune_with_bundle(
            &sp_oracle,
            sp_env,
            &sp_lat,
            vec![(o1_coords, o1_cube)],
            MinimalityMode::TargetAllow,
        )
        .await
        .expect("m2_serial_prune_with_bundle succeeds");
        assert_eq!(sp_cubes.len(), 1);
        assert!(sp_min);
        sp_oracle.shutdown().await;
    }

    #[tokio::test]
    async fn p1_p2_dual_oracle_reuses_single_cvc5_process_and_core_cache() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { d0: String, d1: String } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Demo::Action::"Read", resource)
            when { context.input.d0 == "v0" };
            permit(principal, action == Demo::Action::"Read", resource)
            when { context.input.d0 == "v0" && context.input.d1 == "v1" };
        "#;
        let bundle = compile_simple_bundle(schema_src, pol_src, &cfg);
        let env_bundle = &bundle.envs()[0];
        let env_sum = env_bundle.env_summary();
        let budget = AccessSummaryBudget::default();
        let dims =
            build_env_lattice_bundle(&bundle, env_bundle, SigmaKind::Cond, &budget, &cfg).dims;
        let d0_idx = dims
            .iter()
            .position(|d| d.key == "context.input.d0")
            .expect("d0 dim");
        let d1_idx = dims
            .iter()
            .position(|d| d.key == "context.input.d1")
            .expect("d1 dim");
        let d0_term = dims[d0_idx].compiled_terms[1]
            .as_ref()
            .expect("d0 term")
            .cedar_or_temporal_term
            .clone();
        let d1_term = dims[d1_idx].compiled_terms[1]
            .as_ref()
            .expect("d1 term")
            .cedar_or_temporal_term
            .clone();
        let allow = env_bundle.decision_term(cfg.decision_mode).clone();

        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let probe_map = oracle
            .prepare_env_lattice_session(env_bundle, &dims, &[])
            .await
            .expect("prepare session");
        assert!(probe_map.is_some());

        // Probe 1: UNSAT (`Allow && !(d0 == "v0")`), populates ScopedCoreCache.
        let (p1, c1) = oracle
            .probe_reduce_with_core(
                env_sum,
                &allow,
                &[(
                    d0_idx,
                    "dim_0".to_string(),
                    term_factory::not(d0_term.clone()),
                )],
                &[],
            )
            .await
            .expect("probe 1");
        assert!(matches!(p1, ProbeResult::Unsat(_)));
        assert_eq!(c1, UnsatCoreStatus::Assumptions(vec!["dim_0".to_string()]));

        // Probe 2: subsumed UNSAT (`Allow && !(d0 == "v0") && !(d1 == "v1")`), served from ScopedCoreCache.
        let (p2, c2) = oracle
            .probe_reduce_with_core(
                env_sum,
                &allow,
                &[
                    (
                        d0_idx,
                        "dim_0".to_string(),
                        term_factory::not(d0_term.clone()),
                    ),
                    (d1_idx, "dim_1".to_string(), term_factory::not(d1_term)),
                ],
                &[],
            )
            .await
            .expect("probe 2");
        assert!(matches!(p2, ProbeResult::Unsat(_)));
        assert_eq!(c2, UnsatCoreStatus::Assumptions(vec!["dim_0".to_string()]));

        // Probe 3 & 4: `over_unsat` and `under_sat_replayed` on registered terms reuse same session.
        let unsat_scope = oracle
            .over_unsat(
                env_sum,
                &term_factory::and(allow.clone(), term_factory::not(d0_term.clone())),
            )
            .await
            .expect("probe 3");
        assert!(unsat_scope.is_some());
        let witness = oracle
            .under_sat_replayed(env_sum, &term_factory::and(allow, d0_term))
            .await
            .expect("probe 4");
        assert!(witness.is_some());

        oracle.shutdown().await;
        let metrics = oracle
            .session_metrics(env_sum)
            .expect("metrics retained after shutdown");
        assert_eq!(
            metrics.process_spawns, 1,
            "expected single persistent cvc5 spawn across all probes, got {metrics:?}"
        );
        assert!(
            metrics.core_cache_hits >= 1,
            "expected at least one zero-SMT ScopedCoreCache hit, got {metrics:?}"
        );
    }

    #[tokio::test]
    async fn p3_witness_lifting_reduces_queries_and_preserves_exact_cover() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: {
                        input: {
                            d0: String,
                            d1: String,
                            d2: String,
                            d3: String,
                        }
                    }
                };
            }
        "#;
        // 4 dims x 5 concrete values (6^4 = 1296 states), unique allowed cell `(v0, v0, v0, v0)`.
        let deep_pol = r#"
            permit(principal, action == Demo::Action::"Read", resource)
            when {
                context.input.d0 == "v0"
                && context.input.d1 == "v0"
                && context.input.d2 == "v0"
                && context.input.d3 == "v0"
            };
            permit(principal, action == Demo::Action::"Read", resource)
            when {
                context.input.d0 == "v1" || context.input.d0 == "v2"
                || context.input.d0 == "v3" || context.input.d0 == "v4"
                || context.input.d1 == "v1" || context.input.d1 == "v2"
                || context.input.d1 == "v3" || context.input.d1 == "v4"
                || context.input.d2 == "v1" || context.input.d2 == "v2"
                || context.input.d2 == "v3" || context.input.d2 == "v4"
                || context.input.d3 == "v1" || context.input.d3 == "v2"
                || context.input.d3 == "v3" || context.input.d3 == "v4"
            };
            forbid(principal, action == Demo::Action::"Read", resource)
            when {
                context.input.d0 != "v0"
                || context.input.d1 != "v0"
                || context.input.d2 != "v0"
                || context.input.d3 != "v0"
            };
        "#;
        let bundle = compile_simple_bundle(schema_src, deep_pol, &cfg);
        let env_bundle = &bundle.envs()[0];
        let budget = AccessSummaryBudget {
            max_queries: 2048,
            ..AccessSummaryBudget::default()
        };
        let env_lat = build_env_lattice_bundle(&bundle, env_bundle, SigmaKind::Zero, &budget, &cfg);
        assert_eq!(env_lat.dims.len(), 4);

        let bfs_ctx = EnvSummaryCtx {
            bundle: &bundle,
            env_bundle,
            sigma_kind: SigmaKind::Zero,
            budget: &budget,
            config: &cfg,
            record_trace: false,
            allow_witness_lifting: false,
        };
        let lift_ctx = EnvSummaryCtx {
            allow_witness_lifting: true,
            ..bfs_ctx
        };
        let (bfs_res, _) = summarize_single_env_with_lattice(&bfs_ctx, env_lat.clone())
            .await
            .expect("BFS summary");
        let (lift_res, _) = summarize_single_env_with_lattice(&lift_ctx, env_lat)
            .await
            .expect("lifted summary");

        assert_eq!(canonical_cubes(&lift_res), canonical_cubes(&bfs_res));
        assert_eq!(lift_res.cubes.len(), 1);
        assert!(lift_res.global_minimality_certified);
        assert!(
            lift_res.queries_used < bfs_res.queries_used,
            "expected witness lifting to use strictly fewer queries (lift={}, bfs={})",
            lift_res.queries_used,
            bfs_res.queries_used
        );

        // Also check upward lifting across decoy dimensions produces exact `(v0, v0, TOP, TOP)`.
        let climb_pol = r#"
            permit(principal, action == Demo::Action::"Read", resource)
            when { context.input.d0 == "v0" && context.input.d1 == "v0" };
            permit(principal, action == Demo::Action::"Read", resource)
            when {
                context.input.d0 == "v0"
                && context.input.d1 == "v0"
                && (context.input.d2 == "v1" || context.input.d2 == "v2"
                    || context.input.d3 == "v1" || context.input.d3 == "v2")
            };
        "#;
        let climb_bundle = compile_simple_bundle(schema_src, climb_pol, &cfg);
        let climb_env = &climb_bundle.envs()[0];
        let climb_lat =
            build_env_lattice_bundle(&climb_bundle, climb_env, SigmaKind::Zero, &budget, &cfg);
        let climb_bfs_ctx = EnvSummaryCtx {
            bundle: &climb_bundle,
            env_bundle: climb_env,
            sigma_kind: SigmaKind::Zero,
            budget: &budget,
            config: &cfg,
            record_trace: false,
            allow_witness_lifting: false,
        };
        let climb_lift_ctx = EnvSummaryCtx {
            allow_witness_lifting: true,
            ..climb_bfs_ctx
        };
        let (climb_bfs, _) = summarize_single_env_with_lattice(&climb_bfs_ctx, climb_lat.clone())
            .await
            .expect("climb BFS");
        let (climb_lift, _) = summarize_single_env_with_lattice(&climb_lift_ctx, climb_lat)
            .await
            .expect("climb lifted");
        assert_eq!(canonical_cubes(&climb_lift), canonical_cubes(&climb_bfs));
        assert_eq!(climb_lift.cubes.len(), 1);
        assert!(climb_lift.global_minimality_certified);
    }

    #[tokio::test]
    async fn p5_pure_cedar_summarize_all_tiers_reuses_zero_summary() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { tier: String } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.tier == "gold" };
            permit(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource);
        "#;
        let bundle = compile_simple_bundle(schema_src, pol_src, &cfg);
        assert!(bundle.executable_leaves().is_empty());

        let budget = AccessSummaryBudget::default();
        let (all, trace) = summarize_all_tiers_with_trace(&bundle, &budget, &cfg)
            .await
            .expect("summarize_all_tiers_with_trace");
        assert_eq!(all.len(), 3);
        assert_eq!(trace.envs.len(), 3);

        let zero = &all[0];
        let may = &all[1];
        let cond = &all[2];
        assert_eq!(zero.sigma_kind, SigmaKind::Zero);
        assert_eq!(may.sigma_kind, SigmaKind::May);
        assert_eq!(cond.sigma_kind, SigmaKind::Cond);

        assert!(zero.queries_used >= 1);
        assert_eq!(may.queries_used, 0);
        assert_eq!(cond.queries_used, 0);
        assert_eq!(may.cubes, zero.cubes);
        assert_eq!(cond.cubes, zero.cubes);
        assert_eq!(may.dimensions, zero.dimensions);
        assert_eq!(cond.dimensions, zero.dimensions);
        assert_eq!(may.proof_scope, zero.proof_scope);
        assert_eq!(cond.proof_scope, zero.proof_scope);
        assert_eq!(may.minimality_cert, zero.minimality_cert);
        assert_eq!(cond.minimality_cert, zero.minimality_cert);
        assert_eq!(
            may.global_minimality_certified,
            zero.global_minimality_certified
        );
        assert_eq!(
            cond.global_minimality_certified,
            zero.global_minimality_certified
        );

        assert_eq!(trace.envs[1].sigma_kind, SigmaKind::May);
        assert_eq!(trace.envs[1].queries_used, 0);
        assert!(
            trace.envs[1]
                .steps
                .iter()
                .any(|s| s.kind == "pure_cedar_reuse" && s.outcome == "reused_from_zero")
        );
        assert_eq!(trace.envs[2].sigma_kind, SigmaKind::Cond);
        assert_eq!(trace.envs[2].queries_used, 0);
        assert!(
            trace.envs[2]
                .steps
                .iter()
                .any(|s| s.kind == "pure_cedar_reuse" && s.outcome == "reused_from_zero")
        );
    }

    #[test]
    fn c7_is_unbounded_proof_scope_rejects_bounded_fallback_k0() {
        let cfg = AnalysisConfig::default();
        let k0_none =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
        let k0_exact = k0_none
            .clone()
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        let k0_fallback = k0_none
            .clone()
            .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 0 }));
        let t1_fallback =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        let t2_exact = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let t2_fallback = t2_exact
            .clone()
            .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 2 }));
        let t3 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(4));

        assert!(is_unbounded_proof_scope(&k0_none));
        assert!(is_unbounded_proof_scope(&k0_exact));
        assert!(!is_unbounded_proof_scope(&k0_fallback));
        assert!(!is_unbounded_proof_scope(&t1_fallback));
        assert!(is_unbounded_proof_scope(&t2_exact));
        assert!(!is_unbounded_proof_scope(&t2_fallback));
        assert!(!is_unbounded_proof_scope(&t3));

        assert!(matches!(
            map_outcome_to_probe(
                CheckOutcome::Proved {
                    scope: k0_fallback.clone(),
                },
                true,
            ),
            ProbeResult::Unknown
        ));
        assert!(matches!(
            map_outcome_to_probe(CheckOutcome::Proved { scope: k0_fallback }, false),
            ProbeResult::Unsat(_)
        ));
    }

    #[tokio::test]
    async fn c8_m2_domain_retains_temporal_leaf_cube_with_fallible_non_opt_provider() {
        use super::super::enhancements::{MinimalityDeletionGuarantee, MinimalityIrredundancyCert};

        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                            b: Long,
                        },
                    },
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                            b: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("parse provider decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("build service schema");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("parse policy schema");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when {
                Risk::Div(context.input.d) >= 1
                && context.input.b == 1
                && temporal { formerly within 10m Demo::Action::"Approve"::request{} }
            };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("compile bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let env_sum = transfer_env.env_summary();
        let d_dim = single_child_static_dim(
            &bundle,
            transfer_env,
            "context.input.d",
            "== 0",
            "context.input.d == 0",
        );
        let b_dim = single_child_static_dim(
            &bundle,
            transfer_env,
            "context.input.b",
            "== 1",
            "context.input.b == 1",
        );
        let leaf_dim = build_env_lattice_bundle(
            &bundle,
            transfer_env,
            SigmaKind::Cond,
            &AccessSummaryBudget::default(),
            &cfg,
        )
        .dims
        .into_iter()
        .find(|d| d.family == AxisFamily::Temporal)
        .expect("temporal dim");
        assert!(leaf_dim.nodes.len() >= 2);
        let dims = vec![d_dim, b_dim, leaf_dim];

        // c1 = (d == 0, TOP_b, L0) is empty on Omega_cedar (d != 0) but nonempty on (d = 0, b = 0, L0 = true).
        let c1_coords = vec![1, 0, 1];
        let c2_coords = vec![0, 1, 0];
        let c1 = build_summary_cube(&dims, env_sum, &c1_coords, CubeStatus::May, vec![], None);
        let c2 = build_summary_cube(&dims, env_sum, &c2_coords, CubeStatus::May, vec![], None);

        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let (dom_cubes, dom_all_min, dom_cert) = m2_serial_prune_with_mode(
            &oracle,
            transfer_env,
            &dims,
            vec![
                (c1_coords.clone(), c1.clone()),
                (c2_coords.clone(), c2.clone()),
            ],
            MinimalityMode::Domain,
        )
        .await
        .expect("Domain M2 succeeds");
        assert_eq!(
            dom_cubes.len(),
            2,
            "Domain mode must retain temporal-leaf cube when pre-Cedar error domain cannot be rechecked"
        );
        assert!(!dom_all_min);
        assert_eq!(dom_cert.mode, MinimalityMode::Domain);
        assert_eq!(
            dom_cert.deletion_guarantee,
            MinimalityDeletionGuarantee::DomainUnionPreserved
        );
        assert_eq!(
            dom_cert.irredundancy,
            MinimalityIrredundancyCert::Unverified
        );
        assert!(!dom_cert.also_domain_irredundant);

        let (tgt_cubes, tgt_all_min, tgt_cert) = m2_serial_prune_with_mode(
            &oracle,
            transfer_env,
            &dims,
            vec![(c1_coords, c1), (c2_coords, c2)],
            MinimalityMode::TargetAllow,
        )
        .await
        .expect("TargetAllow M2 succeeds");
        assert_eq!(tgt_cubes.len(), 1, "TargetAllow may prune fail-closed cube");
        assert!(tgt_all_min);
        assert_eq!(tgt_cert.mode, MinimalityMode::TargetAllow);
        assert_eq!(
            tgt_cert.deletion_guarantee,
            MinimalityDeletionGuarantee::TargetCoveragePreserved
        );
        oracle.shutdown().await;
    }

    #[test]
    fn minor2_witness_lift_timeout_hands_off_to_bfs_when_verified_cube_exists() {
        let env_sum = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Doc".into(),
        };
        let dims: Vec<TemporalLattice> = Vec::new();
        let sigma_top: Vec<usize> = Vec::new();

        // 1. No verified cube yet: record timeout over-approx on `sigma_top` and stop lifting.
        let mut q1 = 1usize;
        let mut trunc1 = false;
        let mut scope1 = None;
        let mut acc1 = Vec::new();
        let mut coords1 = Vec::new();
        let mut trace1 = TraceAccumulator::new(true, &dims);
        let mut p1 = WitnessLiftProgress {
            queries_used: &mut q1,
            truncated: &mut trunc1,
            proof_scope: &mut scope1,
            accepted: &mut acc1,
            accepted_coords: &mut coords1,
            trace: &mut trace1,
        };
        assert!(p1.handle_timeout_or_handoff(&dims, &env_sum, &sigma_top, 10, "tlimit"));
        assert!(trunc1);
        assert_eq!(acc1.len(), 1);
        assert_eq!(acc1[0].cube.status, CubeStatus::BudgetCappedOverApprox);

        // 2. Existing verified cube with remaining budget: hand off to BFS without pushing `sigma_top`.
        let verified_entry = AcceptedEntry {
            coords: Vec::new(),
            cube: build_summary_cube(
                &dims,
                &env_sum,
                &sigma_top,
                CubeStatus::VerifiedIrreducible,
                Vec::new(),
                None,
            ),
            has_residual_witness: true,
        };
        let mut q2 = 2usize;
        let mut trunc2 = false;
        let mut scope2 = None;
        let mut acc2 = vec![verified_entry.clone()];
        let mut coords2 = vec![Vec::new()];
        let mut trace2 = TraceAccumulator::new(true, &dims);
        let mut p2 = WitnessLiftProgress {
            queries_used: &mut q2,
            truncated: &mut trunc2,
            proof_scope: &mut scope2,
            accepted: &mut acc2,
            accepted_coords: &mut coords2,
            trace: &mut trace2,
        };
        assert!(!p2.handle_timeout_or_handoff(&dims, &env_sum, &sigma_top, 10, "tlimit"));
        assert!(!trunc2);
        assert_eq!(acc2.len(), 1);
        assert_eq!(acc2[0].cube.status, CubeStatus::VerifiedIrreducible);

        // 3. Budget exhausted: must emit `sigma_top` as BudgetCappedOverApprox to keep zero-FN.
        let mut q3 = 10usize;
        let mut trunc3 = false;
        let mut scope3 = None;
        let mut acc3 = vec![verified_entry];
        let mut coords3 = vec![Vec::new()];
        let mut trace3 = TraceAccumulator::new(false, &dims);
        let mut p3 = WitnessLiftProgress {
            queries_used: &mut q3,
            truncated: &mut trunc3,
            proof_scope: &mut scope3,
            accepted: &mut acc3,
            accepted_coords: &mut coords3,
            trace: &mut trace3,
        };
        assert!(p3.handle_timeout_or_handoff(&dims, &env_sum, &sigma_top, 10, "tlimit"));
        assert!(trunc3);
        assert_eq!(acc3.len(), 2);
        assert_eq!(acc3[1].cube.status, CubeStatus::BudgetCappedOverApprox);
    }

    #[test]
    fn r2_m9_conservative_unknown_is_not_misclassified_as_solver_timeout() {
        for reason in [
            "单侧 RequestEnv 暂不支持 LiveUpdate(switch_at=1) 日程编码，保守降级为 Unknown",
            "时钟监视器超预算候选路径来自无末端镜像约束的回退搜索，无法确认与当前 Cedar 请求一致，保守降级 Unknown: len=5000",
            "platform_contract: candidate response step relies on an unencoded/temporal or denied prior request decision",
            "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核未复现候选模型",
            "unsupported expression contains unknown operator",
        ] {
            let outcome = CheckOutcome::Unknown {
                reason: reason.to_string(),
            };
            assert_eq!(
                timeout_reason_from_outcome(&outcome),
                None,
                "reason must not be classified as timeout: {reason}"
            );
            assert!(
                matches!(map_outcome_to_probe(outcome, true), ProbeResult::Unknown),
                "reason must map to ProbeResult::Unknown: {reason}"
            );
        }

        for timeout_reason in [
            "cvc5 返回 unknown（可能触发 --tlimit-per 超时）",
            "cvc5 returned unknown (possible --tlimit-per timeout)",
            "cvc5 stdin write timed out after 5000ms",
            "cvc5 returned unknown",
            "solver timeout",
            "unknown",
        ] {
            let outcome = CheckOutcome::Unknown {
                reason: timeout_reason.to_string(),
            };
            assert!(
                timeout_reason_from_outcome(&outcome).is_some(),
                "reason must be classified as timeout: {timeout_reason}"
            );
            assert!(
                matches!(map_outcome_to_probe(outcome, true), ProbeResult::Timeout(_)),
                "reason must map to ProbeResult::Timeout: {timeout_reason}"
            );
        }
    }

    #[tokio::test]
    async fn p1_2_summarize_rejects_invalid_single_parent_types() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Org;
                entity User in [Org];
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc] };
            }
        "#;
        let pol_src = r#"
            permit(principal in Demo::Org::"o-1", action == Demo::Action::"Read", resource);
        "#;
        let bundle = compile_simple_bundle(schema_src, pol_src, &cfg);

        for (bad_entry, expected_substr) in [
            ("Demo::NonExistent", "Demo::NonExistent"),
            ("Org", "Demo::Org"),
        ] {
            let budget = AccessSummaryBudget {
                single_parent_types: vec![bad_entry.to_string()],
                ..AccessSummaryBudget::default()
            };
            let err_single = summarize_access(&bundle, SigmaKind::Cond, &budget, &cfg)
                .await
                .expect_err("summarize_access must reject unknown single_parent_types");
            assert!(matches!(err_single, Error::InvalidArgs(_)));
            assert!(err_single.to_string().contains(expected_substr));

            let err_all = summarize_all_tiers(&bundle, &budget, &cfg)
                .await
                .expect_err("summarize_all_tiers must reject unknown single_parent_types");
            assert!(matches!(err_all, Error::InvalidArgs(_)));
            assert!(err_all.to_string().contains(expected_substr));
        }
    }

    #[test]
    fn p2_7_bitmask_prefilter_matches_naive_is_covered_across_dims_and_cycles() {
        let make_chain_dim = |key: String| TemporalLattice {
            key,
            family: AxisFamily::Context,
            kind: TemporalLatticeKind::CidrTree,
            priority: DimPriority::High,
            nodes: vec![
                LatticeNode {
                    id: 0,
                    label: TOP_LABEL.to_string(),
                    cedar_expr: None,
                    parent: None,
                    children: vec![1, 3],
                },
                LatticeNode {
                    id: 1,
                    label: "a".to_string(),
                    cedar_expr: None,
                    parent: Some(0),
                    children: vec![2],
                },
                LatticeNode {
                    id: 2,
                    label: "a_sub".to_string(),
                    cedar_expr: None,
                    parent: Some(1),
                    children: Vec::new(),
                },
                LatticeNode {
                    id: 3,
                    label: "b".to_string(),
                    cedar_expr: None,
                    parent: Some(0),
                    children: Vec::new(),
                },
            ],
            compiled_terms: vec![None; 4],
        };

        let naive = |dims: &[TemporalLattice], sigma: &[usize], accepted: &[Vec<usize>]| {
            accepted.iter().any(|acc| cube_refines(dims, sigma, acc))
        };

        // D = 0
        assert!(!is_covered(&[], &[], &[]));
        assert!(is_covered(&[], &[], &[Vec::new()]));

        // D = 5 exhaustive-style pseudo-random cross-check
        let dims_5: Vec<TemporalLattice> =
            (0..5).map(|i| make_chain_dim(format!("d{i}"))).collect();
        let accepted_5 = vec![
            vec![1, 0, 0, 3, 0],
            vec![0, 2, 1, 0, 0],
            vec![0, 0, 0, 0, 1],
            vec![3, 1, 0, 0, 0],
        ];
        let masks_5: Vec<u128> = accepted_5.iter().map(|c| fixed_dims_mask(c)).collect();
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    for d in 0..4 {
                        for e in 0..4 {
                            let sigma = vec![a, b, c, d, e];
                            let want = naive(&dims_5, &sigma, &accepted_5);
                            assert_eq!(is_covered(&dims_5, &sigma, &accepted_5), want);
                            assert_eq!(
                                is_covered_with_masks(&dims_5, &sigma, &accepted_5, &masks_5, true),
                                want
                            );
                        }
                    }
                }
            }
        }

        // D = 128 boundary and D = 140 (> 128 overflow dimensions)
        for dim_count in [128usize, 140usize] {
            let dims: Vec<TemporalLattice> = (0..dim_count)
                .map(|i| make_chain_dim(format!("d{i}")))
                .collect();
            let mut acc_last = vec![0usize; dim_count];
            acc_last[dim_count - 1] = 1;
            let mut acc_low_high = vec![0usize; dim_count];
            acc_low_high[0] = 1;
            acc_low_high[dim_count - 1] = 3;
            let accepted = vec![acc_last, acc_low_high];
            let masks: Vec<u128> = accepted.iter().map(|c| fixed_dims_mask(c)).collect();

            let top = vec![0usize; dim_count];
            let mut match_last = vec![0usize; dim_count];
            match_last[dim_count - 1] = 2;
            let mut miss_low = vec![0usize; dim_count];
            miss_low[dim_count - 1] = 3;
            let mut match_both = vec![0usize; dim_count];
            match_both[0] = 2;
            match_both[dim_count - 1] = 3;

            for sigma in [top, match_last, miss_low, match_both] {
                let want = naive(&dims, &sigma, &accepted);
                assert_eq!(is_covered(&dims, &sigma, &accepted), want);
                assert_eq!(
                    is_covered_with_masks(&dims, &sigma, &accepted, &masks, true),
                    want
                );
            }
        }

        // Degenerate cyclic root `0` falls back cleanly without false rejection.
        let cyclic_dim = TemporalLattice {
            key: "cyc".to_string(),
            family: AxisFamily::Context,
            kind: TemporalLatticeKind::StaticTree,
            priority: DimPriority::High,
            nodes: vec![
                LatticeNode {
                    id: 0,
                    label: TOP_LABEL.to_string(),
                    cedar_expr: None,
                    parent: Some(1),
                    children: vec![1],
                },
                LatticeNode {
                    id: 1,
                    label: "n1".to_string(),
                    cedar_expr: None,
                    parent: Some(0),
                    children: vec![0],
                },
            ],
            compiled_terms: vec![None; 2],
        };
        let cyc_dims = vec![cyclic_dim];
        assert!(!dims_have_root_top(&cyc_dims));
        assert_eq!(
            is_covered(&cyc_dims, &[0], &[vec![1]]),
            naive(&cyc_dims, &[0], &[vec![1]])
        );
    }

    #[tokio::test]
    async fn p2_6_shared_session_reuses_cvc5_across_cond_and_zero_tiers() {
        let cfg = AnalysisConfig::default();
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
                temporal { formerly within 30m Demo::Action::"Approve"::request{} }
            };
        "#;
        let bundle = compile_simple_bundle(schema_src, pol_src, &cfg);
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let budget = AccessSummaryBudget::default();
        let static_cache = StaticEnvLatticeCache::build(&bundle, transfer_env, &[]);
        let static_lat = static_cache.build_static_bundle(&budget);
        let cond_lat = static_cache.into_env_lattice_bundle(
            &bundle,
            transfer_env,
            SigmaKind::Cond,
            &budget,
            &cfg,
        );

        let mut shared_oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        shared_oracle
            .prepare_env_lattice_session_multi(
                transfer_env,
                &[cond_lat.dims.as_slice(), static_lat.dims.as_slice()],
                &[],
            )
            .await
            .expect("prewarm shared session");

        let cond_ctx = EnvSummaryCtx {
            bundle: &bundle,
            env_bundle: transfer_env,
            sigma_kind: SigmaKind::Cond,
            budget: &budget,
            config: &cfg,
            record_trace: false,
            allow_witness_lifting: true,
        };
        let (cond_res, _) =
            summarize_single_env_with_oracle(&shared_oracle, &cond_ctx, cond_lat.clone())
                .await
                .expect("Cond tier succeeds");
        let spawns_after_cond = shared_oracle
            .session_metrics(transfer_env.env_summary())
            .expect("metrics after Cond")
            .process_spawns;

        shared_oracle.set_sigma_kind(SigmaKind::Zero);
        let zero_ctx = EnvSummaryCtx {
            bundle: &bundle,
            env_bundle: transfer_env,
            sigma_kind: SigmaKind::Zero,
            budget: &budget,
            config: &cfg,
            record_trace: false,
            allow_witness_lifting: true,
        };
        let (zero_res, _) = summarize_single_env_with_oracle(&shared_oracle, &zero_ctx, static_lat)
            .await
            .expect("Zero tier succeeds");
        let spawns_after_zero = shared_oracle
            .session_metrics(transfer_env.env_summary())
            .expect("metrics after Zero")
            .process_spawns;
        shared_oracle.shutdown().await;

        assert_eq!(
            spawns_after_zero, spawns_after_cond,
            "Zero tier must reuse Cond's persistent EnvCustomQuerySession without spawning a new cvc5 process"
        );
        assert!(
            zero_res.cubes.is_empty(),
            "Transfer denied at empty history"
        );
        assert_eq!(cond_res.cubes.len(), 1);
        assert!(!cond_res.cubes[0].temporal_predicates.is_empty());

        // Cross-check `summarize_all_tiers` preserves [Zero, May, Cond] ordering and results.
        let all = summarize_all_tiers(&bundle, &budget, &cfg)
            .await
            .expect("summarize_all_tiers succeeds");
        let all_zero = all
            .iter()
            .find(|r| r.sigma_kind == SigmaKind::Zero && r.env == *transfer_env.env_summary())
            .expect("Zero Transfer");
        let all_may = all
            .iter()
            .find(|r| r.sigma_kind == SigmaKind::May && r.env == *transfer_env.env_summary())
            .expect("May Transfer");
        let all_cond = all
            .iter()
            .find(|r| r.sigma_kind == SigmaKind::Cond && r.env == *transfer_env.env_summary())
            .expect("Cond Transfer");
        assert!(all_zero.cubes.is_empty());
        assert_eq!(all_may.cubes.len(), 1);
        assert_eq!(all_cond.cubes.len(), 1);
    }
}
