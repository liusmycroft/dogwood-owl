//! Persistent per-environment incremental `cvc5` SMT session, strict unsat-core parsing,
//! scoped conflict core cache, and optional AWS Greenlight platform event contract axioms.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::process::Stdio;
use std::sync::Arc;
use std::time::Duration;

use cedar_policy_symcc::solver::SolverError;
use serde::{Deserialize, Serialize};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader, BufWriter};
use tokio::process::{Child, ChildStdin, ChildStdout};

use crate::config::{
    ClockDiscipline, DecisionMode, EngineMode, Error, MirrorMode, QueryDomain, RequestEnvSummary,
    Result,
};
use crate::encoder::{SmtEmitter, smt_and_many, smt_or_many};
use crate::sexpr::{
    CedarScriptIndex, SExpr, filter_model_for_symcc, index_cedar_items, parse_get_value_pairs,
    parse_single_sexpr, parse_smt_items, strip_smt_inline_comments,
};
use crate::solver::{
    Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, DOGWOOD_EXT_PREFIX, JoinedProxySolver,
    ProxyCheckResult, SmtFrame, compute_wire_timeout,
};
use crate::tier::ComparisonKind;
use crate::witness::{DeploymentSchedule, ProviderModelTier};

const FNV1A_128_OFFSET_BASIS: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
const FNV1A_128_PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;

pub(crate) const STRIPPED_BASE_HEADS: &[&str] = &[
    "reset",
    "reset-assertions",
    "set-logic",
    "set-option",
    "push",
    "pop",
    "echo",
    "check-sat",
    "check-sat-assuming",
    "get-model",
    "get-value",
    "get-unsat-assumptions",
    "exit",
];

const FORBIDDEN_FRAME_HEADS: &[&str] = &[
    "reset",
    "reset-assertions",
    "set-logic",
    "set-option",
    "push",
    "pop",
    "echo",
    "check-sat",
    "check-sat-assuming",
    "get-model",
    "get-value",
    "get-unsat-assumptions",
    "exit",
];

const PASSTHROUGH_COMMAND_HEADS: &[&str] = &[
    "assert",
    "declare-const",
    "declare-fun",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "declare-datatype",
    "declare-datatypes",
    "declare-sort",
    "define-sort",
];

fn solver_err(msg: impl Into<String>) -> Error {
    Error::Symcc(Box::new(cedar_policy_symcc::err::Error::SolverError(
        SolverError::Solver(msg.into()),
    )))
}

fn is_smt_error_response(raw: &str) -> bool {
    let clean = strip_smt_inline_comments(raw);
    let trimmed = clean.trim_start();
    let Some(rest) = trimmed.strip_prefix("(error") else {
        return false;
    };
    rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_whitespace() || c == '"')
}

/// Parses an SMT-LIB2 `(get-info :reason-unknown)` response such as `(:reason-unknown timeout)`
/// or `(:reason-unknown incomplete)`.
pub(crate) fn parse_reason_unknown(raw: &str) -> Option<String> {
    let clean = strip_smt_inline_comments(raw);
    let trimmed = clean.trim();
    if trimmed.is_empty() || trimmed == "unsupported" || is_smt_error_response(trimmed) {
        return None;
    }
    let expr = parse_single_sexpr(trimmed).ok()?;
    let parts = expr.as_list()?;
    if parts.len() != 2 || parts[0].as_symbol() != Some(":reason-unknown") {
        return None;
    }
    match &parts[1] {
        SExpr::Symbol(s) | SExpr::StringLit(s) => {
            let v = s.trim();
            (!v.is_empty()).then(|| v.to_string())
        }
        other => {
            let rendered = other.render();
            let v = rendered.trim();
            (!v.is_empty()).then(|| v.to_string())
        }
    }
}

fn is_timeout_or_resource_unknown_reason(reason: &str) -> bool {
    let low = reason.trim().to_ascii_lowercase();
    matches!(
        low.as_str(),
        "timeout"
            | "resourceout"
            | "memout"
            | "canceled"
            | "cancelled"
            | "interrupted"
            | "unknown"
            | "other"
    ) || low.contains("timeout")
        || low.contains("time limit")
        || low.contains("tlimit")
        || low.contains("resource")
        || low.contains("memout")
        || low.contains("memory")
}

/// Formats an `unknown` solver result, distinguishing timeout/resource exhaustion
/// (non-conservative, mapped to CLI `EXIT_ERROR`) from theory incompleteness
/// (conservative `CheckOutcome::Unknown`).
pub(crate) fn format_unknown_reason(reason_unknown: Option<&str>) -> String {
    match reason_unknown {
        Some(r) if is_timeout_or_resource_unknown_reason(r) => {
            format!("cvc5 返回 unknown（:reason-unknown = {r}，可能触发 --tlimit-per 超时）")
        }
        Some(r) => format!("保守回退（cvc5 理论未决 :reason-unknown = {r}）"),
        None => "cvc5 返回 unknown（可能触发 --tlimit-per 超时）".to_string(),
    }
}

fn is_smt_error_list(items: &[SExpr]) -> bool {
    matches!(
        items,
        [SExpr::Symbol(head), SExpr::StringLit(_), ..] if head == "error"
    )
}

// ---------------------------------------------------------------------------
// 1. Strict unsat-assumptions core status
// ---------------------------------------------------------------------------

/// Verified result of `(get-unsat-assumptions)` distinguishing a genuine empty core `()`
/// from protocol errors, parse failures, missing requests, or unrecognized literals.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum UnsatCoreStatus {
    /// Truly received `()` from `(get-unsat-assumptions)` with zero parse error — base formula alone is UNSAT.
    ConfirmedEmpty,
    /// Every returned literal was verified to belong to the exact set of sent assumptions.
    Assumptions(Vec<String>),
    /// Parse error, `(error ...)`, empty/truncated stream, `(get-unsat-assumptions)` not requested, or unknown literal returned.
    /// Callers MUST fall back conservatively (e.g., refine ALL active dimensions) and NEVER treat this as `ConfirmedEmpty`.
    Unavailable { reason: String },
}

/// Strictly parses a raw SMT-LIB2 `(get-unsat-assumptions)` response and validates every returned
/// literal against `sent_assumptions`.
///
/// Any empty string, `(error ...)` reply, parse error, trailing garbage token, non-list expression,
/// or literal not present in `sent_assumptions` produces [`UnsatCoreStatus::Unavailable`].
pub fn parse_unsat_assumptions_strict(
    raw_response: &str,
    sent_assumptions: &[String],
) -> UnsatCoreStatus {
    let trimmed = raw_response.trim();
    if trimmed.is_empty() {
        return UnsatCoreStatus::Unavailable {
            reason: "empty response from (get-unsat-assumptions)".to_string(),
        };
    }
    if is_smt_error_response(trimmed) {
        return UnsatCoreStatus::Unavailable {
            reason: format!("solver returned error from (get-unsat-assumptions): {trimmed}"),
        };
    }

    let parsed = match parse_single_sexpr(trimmed) {
        Ok(expr) => expr,
        Err(err) => {
            return UnsatCoreStatus::Unavailable {
                reason: format!("failed to parse (get-unsat-assumptions) response: {err}"),
            };
        }
    };

    // Guard against trailing unparsed tokens such as `() (error "...")` or `() junk`.
    match parse_smt_items(trimmed) {
        Ok(top_items) if top_items.len() == 1 => {}
        Ok(top_items) => {
            return UnsatCoreStatus::Unavailable {
                reason: format!(
                    "expected single S-expression from (get-unsat-assumptions), got {}",
                    top_items.len()
                ),
            };
        }
        Err(err) => {
            return UnsatCoreStatus::Unavailable {
                reason: format!("malformed trailing tokens in (get-unsat-assumptions): {err}"),
            };
        }
    }

    let SExpr::List(items) = parsed else {
        return UnsatCoreStatus::Unavailable {
            reason: format!(
                "expected S-expression list from (get-unsat-assumptions), got `{}`",
                parsed.render()
            ),
        };
    };

    if is_smt_error_list(&items) {
        return UnsatCoreStatus::Unavailable {
            reason: format!(
                "solver returned error list: {}",
                SExpr::List(items).render()
            ),
        };
    }

    if items.is_empty() {
        return UnsatCoreStatus::ConfirmedEmpty;
    }

    // Build exact membership table keyed by exact sent string and canonical rendered S-expression
    // form (so minor whitespace variations such as `(not  a)` still map back to the exact sent literal).
    let mut exact_sent: BTreeSet<&str> = BTreeSet::new();
    let mut canonical_to_sent: BTreeMap<String, &str> = BTreeMap::new();
    for assumption in sent_assumptions {
        exact_sent.insert(assumption.as_str());
        if let Ok(top) = parse_smt_items(assumption)
            && top.len() == 1
        {
            canonical_to_sent
                .entry(top[0].expr.render())
                .or_insert(assumption.as_str());
        }
    }

    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut validated = Vec::with_capacity(items.len());
    for item in items {
        let rendered = item.render();
        let matched = if exact_sent.contains(rendered.as_str()) {
            rendered
        } else if let Some(&orig) = canonical_to_sent.get(&rendered) {
            orig.to_string()
        } else {
            return UnsatCoreStatus::Unavailable {
                reason: format!(
                    "unrecognized literal `{rendered}` in (get-unsat-assumptions) response"
                ),
            };
        };
        if seen.insert(matched.clone()) {
            validated.push(matched);
        }
    }

    UnsatCoreStatus::Assumptions(validated)
}

// ---------------------------------------------------------------------------
// 2. Scoped conflict core cache
// ---------------------------------------------------------------------------

/// Full semantic scope key isolating cached conflict cores across policy versions, environments,
/// effective proof domains, clock/mirror/decision/engine semantics, physical history caps,
/// deployment schedules, provider modeling tiers, active platform contract flags, dual-policy
/// comparison kind, pointwise provider observation digest, and pure-Rhai compilation mode.
///
/// `PartialOrd` and `Ord` are implemented manually via deterministic discriminant ranks matching
/// `Eq` so `CoreScopeKey` works in both `BTreeMap` and `HashMap` without requiring `Ord` derives
/// on `crate::config`, `crate::tier`, or `crate::witness` enums.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CoreScopeKey {
    pub policy_fingerprint: String,
    pub env: RequestEnvSummary,
    pub effective_domain: QueryDomain,
    pub clock: ClockDiscipline,
    pub mirror: MirrorMode,
    pub decision_mode: DecisionMode,
    pub engine_mode: EngineMode,
    pub max_phys_history: u64,
    pub schedule: DeploymentSchedule,
    pub provider_tier: ProviderModelTier,
    #[serde(default)]
    pub platform_contract: PlatformContractConfig,
    #[serde(default)]
    pub comparison_kind: Option<ComparisonKind>,
    #[serde(default)]
    pub pointwise_digest: u64,
    #[serde(default)]
    pub compile_pure_rhai: bool,
}

impl CoreScopeKey {
    /// Returns a copy of this scope key with `comparison_kind` set.
    pub fn with_comparison_kind(mut self, comparison_kind: Option<ComparisonKind>) -> Self {
        self.comparison_kind = comparison_kind;
        self
    }

    /// Returns a copy of this scope key with `pointwise_digest` set.
    pub fn with_pointwise_digest(mut self, pointwise_digest: u64) -> Self {
        self.pointwise_digest = pointwise_digest;
        self
    }

    /// Returns a copy of this scope key with `compile_pure_rhai` set.
    pub fn with_compile_pure_rhai(mut self, compile_pure_rhai: bool) -> Self {
        self.compile_pure_rhai = compile_pure_rhai;
        self
    }
}

fn query_domain_rank(domain: QueryDomain) -> u8 {
    match domain {
        QueryDomain::TypedImageDomain => 0,
        QueryDomain::RequestDomain => 1,
        QueryDomain::SubmitDomain => 2,
    }
}

fn clock_discipline_rank(clock: ClockDiscipline) -> u8 {
    match clock {
        ClockDiscipline::Nondecreasing => 0,
        ClockDiscipline::Arrival => 1,
        ClockDiscipline::StrictTicks => 2,
    }
}

fn mirror_mode_rank(mirror: MirrorMode) -> u8 {
    match mirror {
        MirrorMode::Strict => 0,
        MirrorMode::Current => 1,
        MirrorMode::Unchecked => 2,
    }
}

fn decision_mode_rank(mode: DecisionMode) -> u8 {
    match mode {
        DecisionMode::HostStrict => 0,
        DecisionMode::CedarRaw => 1,
    }
}

fn engine_mode_rank(mode: EngineMode) -> u8 {
    match mode {
        EngineMode::Global => 0,
        EngineMode::Partitioned => 1,
    }
}

fn deployment_schedule_rank(schedule: DeploymentSchedule) -> (u8, usize) {
    match schedule {
        DeploymentSchedule::ColdStart => (0, 0),
        DeploymentSchedule::LiveUpdate { switch_at } => (1, switch_at),
    }
}

fn provider_tier_rank(tier: ProviderModelTier) -> u8 {
    match tier {
        ProviderModelTier::None => 0,
        ProviderModelTier::ExactKnown => 1,
        ProviderModelTier::UninterpretedCongruence => 2,
        ProviderModelTier::ContractOverApprox => 3,
        ProviderModelTier::PointRefined => 4,
    }
}

fn comparison_kind_rank(kind: Option<ComparisonKind>) -> u8 {
    match kind {
        None => 0,
        Some(ComparisonKind::Implies) => 1,
        Some(ComparisonKind::Equivalent) => 2,
        Some(ComparisonKind::Disjoint) => 3,
    }
}

impl PartialOrd for CoreScopeKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CoreScopeKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.policy_fingerprint
            .cmp(&other.policy_fingerprint)
            .then_with(|| self.env.cmp(&other.env))
            .then_with(|| {
                query_domain_rank(self.effective_domain)
                    .cmp(&query_domain_rank(other.effective_domain))
            })
            .then_with(|| {
                clock_discipline_rank(self.clock).cmp(&clock_discipline_rank(other.clock))
            })
            .then_with(|| mirror_mode_rank(self.mirror).cmp(&mirror_mode_rank(other.mirror)))
            .then_with(|| {
                decision_mode_rank(self.decision_mode).cmp(&decision_mode_rank(other.decision_mode))
            })
            .then_with(|| {
                engine_mode_rank(self.engine_mode).cmp(&engine_mode_rank(other.engine_mode))
            })
            .then_with(|| self.max_phys_history.cmp(&other.max_phys_history))
            .then_with(|| {
                deployment_schedule_rank(self.schedule)
                    .cmp(&deployment_schedule_rank(other.schedule))
            })
            .then_with(|| {
                provider_tier_rank(self.provider_tier).cmp(&provider_tier_rank(other.provider_tier))
            })
            .then_with(|| self.platform_contract.cmp(&other.platform_contract))
            .then_with(|| {
                comparison_kind_rank(self.comparison_kind)
                    .cmp(&comparison_kind_rank(other.comparison_kind))
            })
            .then_with(|| self.pointwise_digest.cmp(&other.pointwise_digest))
            .then_with(|| self.compile_pure_rhai.cmp(&other.compile_pure_rhai))
    }
}

/// Trace-length validity domain of a learned conflict core.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CoreValidity {
    /// Holds over all finite histories (sound for unbounded queries and every `<= K` bound).
    Unbounded,
    /// Holds only over histories of length `<= k` (sound only for `BoundedK(q)` with `q <= k`).
    BoundedK(usize),
}

impl CoreValidity {
    /// Returns `true` iff a conflict core valid under `self` is sound to reuse for `target`.
    ///
    /// - `Unbounded` applies to `Unbounded` and every `BoundedK(k)` (including `k = 0`).
    /// - `BoundedK(k_core)` applies to `BoundedK(k_query)` iff `k_query <= k_core`.
    /// - `BoundedK(_)` NEVER applies to `Unbounded`.
    pub fn applies_to(self, target: CoreValidity) -> bool {
        match (self, target) {
            (Self::Unbounded, _) => true,
            (Self::BoundedK(k_core), Self::BoundedK(k_query)) => k_query <= k_core,
            (Self::BoundedK(_), Self::Unbounded) => false,
        }
    }
}

/// Learned blocked conjunction `!(l_1 && ... && l_k)`, equivalent to SMT clause
/// `(or (not l_1) ... (not l_k))`. An empty `clause_literals` means the base formula alone is UNSAT.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LearnedCore {
    pub clause_literals: Vec<String>,
    pub validity: CoreValidity,
}

impl LearnedCore {
    /// Renders this core as the SMT-LIB2 blocking clause `(or (not l_1) ... (not l_k))`.
    pub fn to_smt_blocking_clause(&self) -> String {
        match self.clause_literals.as_slice() {
            [] => "false".to_string(),
            [single] => format!("(not {single})"),
            many => {
                let negated: Vec<String> = many.iter().map(|lit| format!("(not {lit})")).collect();
                format!("(or {})", negated.join(" "))
            }
        }
    }
}

/// Scope-isolated conflict core cache supporting exact deduplication, subsumption pruning,
/// validity-checked retrieval, and zero-SMT assignment blocking checks.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ScopedCoreCache {
    scopes: BTreeMap<CoreScopeKey, Vec<LearnedCore>>,
}

impl ScopedCoreCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts a learned conflict core if not already subsumed by an existing core of equal or
    /// stronger validity. Removes any existing cores strictly subsumed by the inserted core.
    ///
    /// Returns `true` if the core was inserted, `false` if skipped as duplicate or subsumed.
    pub fn insert_core(
        &mut self,
        key: CoreScopeKey,
        blocked_assumptions: Vec<String>,
        validity: CoreValidity,
    ) -> bool {
        let canonical: Vec<String> = blocked_assumptions
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();

        let bucket = self.scopes.entry(key).or_default();
        let already_subsumed = bucket.iter().any(|existing| {
            existing.validity.applies_to(validity)
                && is_sorted_subset(&existing.clause_literals, &canonical)
        });
        if already_subsumed {
            return false;
        }

        bucket.retain(|existing| {
            !(validity.applies_to(existing.validity)
                && is_sorted_subset(&canonical, &existing.clause_literals))
        });
        bucket.push(LearnedCore {
            clause_literals: canonical,
            validity,
        });
        true
    }

    /// Returns all cached cores in `key` that are sound for `target` validity.
    pub fn applicable_cores(&self, key: &CoreScopeKey, target: CoreValidity) -> Vec<&LearnedCore> {
        self.scopes
            .get(key)
            .map(|cores| {
                cores
                    .iter()
                    .filter(|core| core.validity.applies_to(target))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Finds the first applicable core whose literals are all contained in `active_literals`.
    pub fn find_blocking_core(
        &self,
        key: &CoreScopeKey,
        active_literals: &BTreeSet<String>,
        target: CoreValidity,
    ) -> Option<&LearnedCore> {
        self.scopes.get(key)?.iter().find(|core| {
            core.validity.applies_to(target)
                && core
                    .clause_literals
                    .iter()
                    .all(|lit| active_literals.contains(lit))
        })
    }

    /// Returns `true` if `active_literals` is already refuted by a sound cached core under `target`.
    pub fn is_assignment_blocked(
        &self,
        key: &CoreScopeKey,
        active_literals: &BTreeSet<String>,
        target: CoreValidity,
    ) -> bool {
        self.find_blocking_core(key, active_literals, target)
            .is_some()
    }

    /// Total number of stored [`LearnedCore`] entries across all scopes.
    pub fn len(&self) -> usize {
        self.scopes.values().map(Vec::len).sum()
    }

    /// Returns `true` when no conflict cores are cached in any scope.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Removes all cached cores for `key`.
    pub fn clear_scope(&mut self, key: &CoreScopeKey) {
        self.scopes.remove(key);
    }
}

fn is_sorted_subset(sub: &[String], sup: &[String]) -> bool {
    if sub.len() > sup.len() {
        return false;
    }
    let mut sup_idx = 0usize;
    for item in sub {
        while sup_idx < sup.len() && sup[sup_idx] < *item {
            sup_idx += 1;
        }
        if sup_idx >= sup.len() || sup[sup_idx] != *item {
            return false;
        }
        sup_idx += 1;
    }
    true
}

/// Computes a deterministic, length-delimited 128-bit FNV-1a lowercase hex fingerprint.
pub fn compute_fingerprint(parts: &[&str]) -> String {
    let mut hash = FNV1A_128_OFFSET_BASIS;
    let feed = |h: &mut u128, bytes: &[u8]| {
        for &b in bytes {
            *h ^= u128::from(b);
            *h = h.wrapping_mul(FNV1A_128_PRIME);
        }
    };
    feed(&mut hash, &(parts.len() as u64).to_le_bytes());
    for part in parts {
        feed(&mut hash, &(part.len() as u64).to_le_bytes());
        feed(&mut hash, &[0xff]);
        feed(&mut hash, part.as_bytes());
    }
    format!("{hash:032x}")
}

// ---------------------------------------------------------------------------
// 3. Persistent per-env incremental SMT session
// ---------------------------------------------------------------------------

/// Separate accounting of user-level probes, actual `check-sat` solver calls, native replays,
/// child process spawns, error-triggered rebuilds, zero-SMT core cache hits, and non-incremental
/// fallbacks triggered after an incremental `unknown` response.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SessionMetrics {
    pub user_probes: usize,
    pub check_sat_calls: usize,
    pub replays: usize,
    pub process_spawns: usize,
    pub rebuilds_on_error: usize,
    pub core_cache_hits: usize,
    #[serde(default)]
    pub unknown_fallbacks: usize,
}

/// Result of a single scoped incremental query inside `(push 1) ... (pop 1)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IncrementalCheckResult {
    Unsat {
        core: UnsatCoreStatus,
    },
    Sat {
        raw_model: String,
        filtered_cedar_model: String,
        extracted_values: Vec<(String, String)>,
    },
    Unknown {
        reason: String,
    },
}

impl IncrementalCheckResult {
    /// Converts this incremental result into a [`ProxyCheckResult`] and optional raw model text
    /// for callers sharing decoding paths with [`JoinedProxySolver`].
    pub fn into_proxy_result(self) -> (ProxyCheckResult, Option<String>) {
        match self {
            Self::Unsat { core } => {
                let unsat_assumptions = match &core {
                    UnsatCoreStatus::Assumptions(lits) => lits.clone(),
                    UnsatCoreStatus::ConfirmedEmpty | UnsatCoreStatus::Unavailable { .. } => {
                        Vec::new()
                    }
                };
                (
                    ProxyCheckResult::Unsat {
                        unsat_assumptions,
                        core_status: core,
                    },
                    None,
                )
            }
            Self::Sat {
                raw_model,
                filtered_cedar_model,
                extracted_values,
            } => {
                let raw = if raw_model.is_empty() {
                    None
                } else {
                    Some(raw_model)
                };
                (
                    ProxyCheckResult::Sat {
                        filtered_cedar_model,
                        extracted_values,
                    },
                    raw,
                )
            }
            Self::Unknown { reason } => (ProxyCheckResult::Unknown { reason }, None),
        }
    }
}

async fn with_wire_timeout<T, F>(limit: Option<Duration>, op: &str, fut: F) -> Result<T>
where
    F: std::future::Future<Output = Result<T>>,
{
    match limit {
        Some(dur) => tokio::time::timeout(dur, fut)
            .await
            .map_err(|_| solver_err(format!("cvc5 {op} timed out after {}ms", dur.as_millis())))?,
        None => fut.await,
    }
}

#[derive(Debug)]
struct ChildProcess {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    wire_timeout: Option<Duration>,
}

impl ChildProcess {
    fn spawn(cfg: &Cvc5ProcessConfig) -> Result<Self> {
        let mut cmd = cfg.build_command();
        cmd.kill_on_drop(true)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        let mut child = cmd
            .spawn()
            .map_err(|e| Error::SolverNotFound(format!("failed to spawn cvc5: {e}")))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| Error::SolverNotFound("failed to capture cvc5 stdin".into()))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| Error::SolverNotFound("failed to capture cvc5 stdout".into()))?;
        Ok(Self {
            child,
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
            wire_timeout: compute_wire_timeout(cfg.timeout_ms),
        })
    }

    async fn send_all(&mut self, text: &str) -> Result<()> {
        if let Some(status) = self
            .child
            .try_wait()
            .map_err(|e| solver_err(format!("failed to poll cvc5 process status: {e}")))?
        {
            return Err(solver_err(format!(
                "cvc5 process exited unexpectedly with status {:?}",
                status.code()
            )));
        }
        let limit = self.wire_timeout;
        let stdin = &mut self.stdin;
        let res = with_wire_timeout(limit, "stdin write", async {
            stdin
                .write_all(text.as_bytes())
                .await
                .map_err(|e| solver_err(format!("failed writing to cvc5 stdin: {e}")))?;
            stdin
                .flush()
                .await
                .map_err(|e| solver_err(format!("failed flushing cvc5 stdin: {e}")))?;
            Ok(())
        })
        .await;
        if res.is_err() {
            self.kill().await;
        }
        res
    }

    /// Reads one complete SMT-LIB2 response atom or balanced S-expression, skipping `;` comments
    /// and respecting SMT-LIB2 `""` string escapes and `|...|` quoted symbols.
    async fn read_balanced_response(&mut self) -> Result<String> {
        let limit = self.wire_timeout;
        let stdout = &mut self.stdout;
        let res =
            with_wire_timeout(limit, "stdout read", read_balanced_response_inner(stdout)).await;
        if res.is_err() {
            self.kill().await;
        }
        res
    }

    async fn expect_sync(&mut self, token: &str) -> Result<()> {
        let resp = self.read_balanced_response().await?;
        let resp_clean = strip_smt_inline_comments(&resp);
        let expected = format!("\"{token}\"");
        if resp_clean.trim() != expected {
            return Err(solver_err(format!(
                "cvc5 sync mismatch: expected {expected}, got `{}`",
                resp.trim()
            )));
        }
        Ok(())
    }

    async fn kill(&mut self) {
        let _ = self.child.kill().await;
    }
}

async fn read_balanced_response_inner(stdout: &mut BufReader<ChildStdout>) -> Result<String> {
    let mut buf = String::new();
    let mut depth: i32 = 0;
    let mut started = false;
    let mut in_str = false;
    let mut in_quoted = false;

    loop {
        let start_len = buf.len();
        let n = stdout
            .read_line(&mut buf)
            .await
            .map_err(|e| solver_err(format!("failed reading from cvc5 stdout: {e}")))?;
        if n == 0 {
            return Err(solver_err("unexpected EOF from cvc5 stdout"));
        }

        let line = &buf[start_len..];
        let bytes = line.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            if in_str {
                if b == b'"' {
                    if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                        i += 2;
                        continue;
                    }
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if in_quoted {
                if b == b'|' {
                    in_quoted = false;
                }
                i += 1;
                continue;
            }
            match b {
                b';' => break,
                b'"' => {
                    started = true;
                    in_str = true;
                }
                b'|' => {
                    started = true;
                    in_quoted = true;
                }
                b'(' => {
                    started = true;
                    depth += 1;
                }
                b')' => {
                    depth -= 1;
                    if depth < 0 {
                        return Err(solver_err("unbalanced closing parenthesis in cvc5 output"));
                    }
                }
                c if !c.is_ascii_whitespace() => {
                    started = true;
                }
                _ => {}
            }
            i += 1;
        }

        if !started {
            // Discard leading blank or comment-only lines so response parsing sees the exact item.
            buf.truncate(start_len);
            continue;
        }
        if !in_str && !in_quoted && depth == 0 {
            break;
        }
    }

    Ok(buf)
}

/// Pre-sanitized, indexed base SMT-LIB2 script shared across persistent incremental sessions
/// and multi-stage proxy solves without re-parsing unchanged Cedar preambles.
#[derive(Debug, Clone)]
pub struct CompiledBaseScript {
    sanitized_script: String,
    fingerprint: String,
    index: CedarScriptIndex,
}

impl CompiledBaseScript {
    /// Parses, indexes, and strips session-control commands (`STRIPPED_BASE_HEADS`) from `raw`,
    /// producing a deterministic 128-bit FNV-1a fingerprint over the sanitized script.
    pub fn compile(raw: &str) -> Result<Self> {
        sanitize_base_script(raw)
    }

    /// Returns the sanitized SMT-LIB2 base commands (newline-terminated when non-empty).
    pub fn sanitized_script(&self) -> &str {
        &self.sanitized_script
    }

    /// Returns the deterministic 32-char lowercase hex fingerprint of the sanitized base script.
    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }

    /// Returns the parsed symbol, entity, record, and UUF index extracted from the base script.
    pub fn index(&self) -> &CedarScriptIndex {
        &self.index
    }

    /// Returns `true` when the sanitized base script contains no retained commands.
    pub fn is_empty(&self) -> bool {
        self.sanitized_script.is_empty()
    }
}

fn sanitize_base_script(raw: &str) -> Result<CompiledBaseScript> {
    if raw.trim().is_empty() {
        return Ok(CompiledBaseScript {
            sanitized_script: String::new(),
            fingerprint: compute_fingerprint(&[""]),
            index: CedarScriptIndex::default(),
        });
    }
    let items = parse_smt_items(raw)?;
    let index = index_cedar_items(&items);
    let mut sanitized = String::with_capacity(raw.len());
    for item in &items {
        if let Some(head) = item
            .expr
            .as_list()
            .and_then(|list| list.first())
            .and_then(SExpr::as_symbol)
            && STRIPPED_BASE_HEADS.contains(&head)
        {
            continue;
        }
        sanitized.push_str(&item.expr.render());
        sanitized.push('\n');
    }
    let fingerprint = compute_fingerprint(&[sanitized.as_str()]);
    Ok(CompiledBaseScript {
        sanitized_script: sanitized,
        fingerprint,
        index,
    })
}

pub(crate) fn resolve_anchor_placeholders(text: &str, index: &CedarScriptIndex) -> String {
    const PREFIX: &str = "{{anchor:";
    const SUFFIX: &str = "}}";
    let Some(first) = text.find(PREFIX) else {
        return text.to_string();
    };
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0usize;
    let mut search_from = first;
    while let Some(rel_start) = text[search_from..].find(PREFIX) {
        let start = search_from + rel_start;
        let id_start = start + PREFIX.len();
        let Some(rel_end) = text[id_start..].find(SUFFIX) else {
            break;
        };
        let end = id_start + rel_end;
        let var_id = &text[id_start..end];
        if let Some((smt_name, _)) = index.vars.get(var_id) {
            out.push_str(&text[cursor..start]);
            out.push_str(smt_name);
            cursor = end + SUFFIX.len();
            search_from = cursor;
        } else {
            search_from = id_start;
        }
    }
    out.push_str(&text[cursor..]);
    out
}

fn resolve_anchor_placeholders_owned(text: String, index: &CedarScriptIndex) -> String {
    if !text.contains("{{anchor:") {
        return text;
    }
    resolve_anchor_placeholders(&text, index)
}

fn normalize_smt_command(raw: String, label: &str) -> Result<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(Error::InvalidArgs(format!(
            "{label} must not be empty or whitespace-only"
        )));
    }
    let items = parse_smt_items(trimmed)?;
    if items.len() != 1 {
        return Err(Error::InvalidArgs(format!(
            "{label} must contain exactly one SMT-LIB2 S-expression, found {}",
            items.len()
        )));
    }
    let head = items[0]
        .expr
        .as_list()
        .and_then(|list| list.first())
        .and_then(SExpr::as_symbol);
    if let Some(h) = head {
        if FORBIDDEN_FRAME_HEADS.contains(&h) {
            return Err(Error::InvalidArgs(format!(
                "{label} must not contain session-control command `{h}`"
            )));
        }
        if PASSTHROUGH_COMMAND_HEADS.contains(&h) {
            return Ok(if trimmed.len() == raw.len() {
                raw
            } else {
                trimmed.to_string()
            });
        }
    }
    Ok(format!("(assert {trimmed})"))
}

enum CoreCacheTarget<'a> {
    Internal,
    External(&'a mut ScopedCoreCache),
    Disabled,
}

struct ScopedCheckRequest<'a> {
    frame_assertions: &'a [String],
    assumptions: &'a [String],
    value_queries: &'a [String],
    want_model: bool,
    validity: CoreValidity,
}

struct ScopedProtocolArgs<'a> {
    framed_check_script: &'a str,
    assumptions: &'a [String],
    orig_value_queries: &'a [String],
    resolved_value_queries: &'a [String],
    want_model: bool,
    produce_unsat_assumptions: bool,
    pop_token: &'a str,
}

fn cache_unsat_core(
    cache: &mut ScopedCoreCache,
    scope_key: &CoreScopeKey,
    core: &UnsatCoreStatus,
    validity: CoreValidity,
) {
    match core {
        UnsatCoreStatus::ConfirmedEmpty => {
            cache.insert_core(scope_key.clone(), Vec::new(), validity);
        }
        UnsatCoreStatus::Assumptions(lits) => {
            cache.insert_core(scope_key.clone(), lits.clone(), validity);
        }
        UnsatCoreStatus::Unavailable { .. } => {}
    }
}

/// Persistent per-environment incremental `cvc5` session that loads stable Cedar declarations,
/// sorts, entity axioms, request anchors, and named global predicates ONCE without issuing
/// `(reset)` between queries.
///
/// Query-local assertions and bounded `<= K` encodings are executed strictly inside
/// `(push 1) ... (pop 1)`. Permanent unbounded lemmas added via [`Self::add_global_lemma`] live
/// at base scope and are replayed automatically if the child process crashes and respawns.
///
/// Async I/O moves the child handle out of `self.child` for the duration of the command, so task
/// cancellation drops the process immediately (via `kill_on_drop(true)`) and forces a clean respawn
/// on the next call.
#[derive(Debug)]
pub struct EnvIncrementalSession {
    process_config: Cvc5ProcessConfig,
    scope_key: CoreScopeKey,
    raw_base_script: String,
    compiled_base: Option<Arc<CompiledBaseScript>>,
    global_lemmas: Vec<String>,
    core_cache: ScopedCoreCache,
    metrics: SessionMetrics,
    next_sync_seq: u64,
    child: Option<ChildProcess>,
}

impl EnvIncrementalSession {
    /// Creates a lazy incremental session; `base_script` is sanitized and loaded on first use.
    pub fn new(
        process_config: Cvc5ProcessConfig,
        scope_key: CoreScopeKey,
        base_script: String,
    ) -> Self {
        Self {
            process_config,
            scope_key,
            raw_base_script: base_script,
            compiled_base: None,
            global_lemmas: Vec::new(),
            core_cache: ScopedCoreCache::new(),
            metrics: SessionMetrics::default(),
            next_sync_seq: 0,
            child: None,
        }
    }

    /// Creates a lazy incremental session backed by a shared pre-sanitized [`CompiledBaseScript`].
    pub fn from_compiled_base(
        process_config: Cvc5ProcessConfig,
        scope_key: CoreScopeKey,
        compiled_base: Arc<CompiledBaseScript>,
    ) -> Self {
        Self {
            process_config,
            scope_key,
            raw_base_script: String::new(),
            compiled_base: Some(compiled_base),
            global_lemmas: Vec::new(),
            core_cache: ScopedCoreCache::new(),
            metrics: SessionMetrics::default(),
            next_sync_seq: 0,
            child: None,
        }
    }

    /// Runs a scoped SMT check inside `(push 1) ... (pop 1)` without resetting the base context.
    ///
    /// - When `frame_assertions` is empty and `assumptions` is non-empty, checks `core_cache` first.
    /// - Reads `(get-model)`, `(get-value (...))`, or `(get-unsat-assumptions)` strictly before `(pop 1)`.
    /// - Caches validated `ConfirmedEmpty` / `Assumptions` cores ONLY when `frame_assertions` is empty.
    /// - On any I/O error, `(error ...)`, or malformed/partial response, kills the child process,
    ///   increments `rebuilds_on_error`, and returns `Err` so the next call respawns cleanly.
    pub async fn check_scoped(
        &mut self,
        frame_assertions: &[String],
        assumptions: &[String],
        value_queries: &[String],
        want_model: bool,
        validity: CoreValidity,
    ) -> Result<IncrementalCheckResult> {
        self.check_scoped_impl(
            ScopedCheckRequest {
                frame_assertions,
                assumptions,
                value_queries,
                want_model,
                validity,
            },
            CoreCacheTarget::Internal,
        )
        .await
    }

    /// Executes an [`SmtFrame`] inside `(push 1) ... (pop 1)` with optional external
    /// [`ScopedCoreCache`] lookup and insertion (`None` disables core caching for this frame).
    ///
    /// Core lookup/insertion occurs only when `frame.extension_script` is empty so frame-local
    /// assertions never leak into shared cache entries.
    pub async fn check_scoped_frame(
        &mut self,
        frame: &SmtFrame,
        want_model: bool,
        validity: CoreValidity,
        cache: Option<&mut ScopedCoreCache>,
    ) -> Result<IncrementalCheckResult> {
        let target = match cache {
            Some(ext) => CoreCacheTarget::External(ext),
            None => CoreCacheTarget::Disabled,
        };
        self.check_scoped_impl(
            ScopedCheckRequest {
                frame_assertions: &frame.extension_script,
                assumptions: &frame.assumptions,
                value_queries: &frame.value_queries,
                want_model,
                validity,
            },
            target,
        )
        .await
    }

    /// Executes an [`SmtFrame`] inside `(push 1) ... (pop 1)`, falling back to a one-shot
    /// non-incremental solve on `fallback_proxy` (replaying any `global_lemmas`) when the
    /// incremental solver returns [`IncrementalCheckResult::Unknown`].
    ///
    /// Increments [`SessionMetrics::unknown_fallbacks`] and [`SessionMetrics::check_sat_calls`]
    /// whenever the fallback executes.
    pub async fn check_scoped_frame_or_fallback(
        &mut self,
        frame: &SmtFrame,
        want_model: bool,
        validity: CoreValidity,
        mut cache: Option<&mut ScopedCoreCache>,
        fallback_proxy: &mut JoinedProxySolver,
    ) -> Result<IncrementalCheckResult> {
        let primary = self
            .check_scoped_frame(frame, want_model, validity, cache.as_deref_mut())
            .await?;
        if !matches!(primary, IncrementalCheckResult::Unknown { .. }) {
            return Ok(primary);
        }

        self.metrics.unknown_fallbacks += 1;
        self.metrics.check_sat_calls += 1;
        let base = Arc::clone(self.ensure_compiled_base()?);
        let mut fallback_ext =
            Vec::with_capacity(self.global_lemmas.len() + frame.extension_script.len());
        fallback_ext.extend(self.global_lemmas.iter().cloned());
        for raw_assertion in &frame.extension_script {
            let resolved = resolve_anchor_placeholders(raw_assertion, base.index());
            fallback_ext.push(normalize_smt_command(resolved, "frame assertion")?);
        }
        let fallback_frame = SmtFrame {
            frame_id: frame.frame_id,
            fresh_anchors: frame.fresh_anchors.clone(),
            extension_script: fallback_ext,
            value_queries: frame.value_queries.clone(),
            assumptions: frame.assumptions.clone(),
        };

        let proxy_res = fallback_proxy
            .execute_compiled_frame_with_model_opt(&base, &fallback_frame, want_model)
            .await?;
        let result = match proxy_res {
            ProxyCheckResult::Unsat { core_status, .. } => {
                if frame.extension_script.is_empty()
                    && let Some(ext_cache) = cache
                {
                    cache_unsat_core(ext_cache, &self.scope_key, &core_status, validity);
                }
                IncrementalCheckResult::Unsat { core: core_status }
            }
            ProxyCheckResult::Sat {
                filtered_cedar_model,
                extracted_values,
            } => IncrementalCheckResult::Sat {
                raw_model: fallback_proxy
                    .last_raw_model()
                    .unwrap_or_default()
                    .to_string(),
                filtered_cedar_model,
                extracted_values,
            },
            ProxyCheckResult::Unknown { reason } => IncrementalCheckResult::Unknown { reason },
        };
        Ok(result)
    }

    async fn check_scoped_impl(
        &mut self,
        req: ScopedCheckRequest<'_>,
        cache_target: CoreCacheTarget<'_>,
    ) -> Result<IncrementalCheckResult> {
        self.metrics.user_probes += 1;

        if req.frame_assertions.is_empty() && !req.assumptions.is_empty() {
            let active: BTreeSet<String> = req.assumptions.iter().cloned().collect();
            let blocking = match &cache_target {
                CoreCacheTarget::Internal => self
                    .core_cache
                    .find_blocking_core(&self.scope_key, &active, req.validity)
                    .cloned(),
                CoreCacheTarget::External(cache) => cache
                    .find_blocking_core(&self.scope_key, &active, req.validity)
                    .cloned(),
                CoreCacheTarget::Disabled => None,
            };
            if let Some(blocking) = blocking {
                self.metrics.core_cache_hits += 1;
                let core = if blocking.clause_literals.is_empty() {
                    UnsatCoreStatus::ConfirmedEmpty
                } else {
                    UnsatCoreStatus::Assumptions(blocking.clause_literals)
                };
                return Ok(IncrementalCheckResult::Unsat { core });
            }
        }

        if req.want_model && !self.process_config.produce_models {
            return Err(Error::InvalidArgs(
                "want_model requires Cvc5ProcessConfig::produce_models == true".to_string(),
            ));
        }

        // Validate and compile the frame script before mutating or touching the live child.
        let base = Arc::clone(self.ensure_compiled_base()?);
        let index = base.index();
        let mut frame_cmds = Vec::with_capacity(req.frame_assertions.len());
        for raw_assertion in req.frame_assertions {
            let resolved = resolve_anchor_placeholders(raw_assertion, index);
            frame_cmds.push(normalize_smt_command(resolved, "frame assertion")?);
        }
        let resolved_value_queries: Vec<String> = req
            .value_queries
            .iter()
            .map(|q| resolve_anchor_placeholders(q, index))
            .collect();

        let mut script = String::with_capacity(256 + frame_cmds.len() * 64);
        script.push_str("(push 1)\n");
        for cmd in &frame_cmds {
            script.push_str(cmd);
            script.push('\n');
        }
        if req.assumptions.is_empty() {
            script.push_str("(check-sat)\n");
        } else {
            script.push_str("(check-sat-assuming (");
            script.push_str(&req.assumptions.join(" "));
            script.push_str("))\n");
        }

        let mut proc = self.take_or_spawn_child().await?;
        let pop_token = self.next_sync_token();
        self.metrics.check_sat_calls += 1;

        let proto_args = ScopedProtocolArgs {
            framed_check_script: &script,
            assumptions: req.assumptions,
            orig_value_queries: req.value_queries,
            resolved_value_queries: &resolved_value_queries,
            want_model: req.want_model,
            produce_unsat_assumptions: self.process_config.produce_unsat_assumptions,
            pop_token: &pop_token,
        };
        let outcome = execute_scoped_protocol(&mut proc, &proto_args).await;

        match outcome {
            Ok(result) => {
                self.child = Some(proc);
                if req.frame_assertions.is_empty()
                    && let IncrementalCheckResult::Unsat { core } = &result
                {
                    match cache_target {
                        CoreCacheTarget::Internal => {
                            cache_unsat_core(
                                &mut self.core_cache,
                                &self.scope_key,
                                core,
                                req.validity,
                            );
                        }
                        CoreCacheTarget::External(cache) => {
                            cache_unsat_core(cache, &self.scope_key, core, req.validity);
                        }
                        CoreCacheTarget::Disabled => {}
                    }
                }
                Ok(result)
            }
            Err(err) => {
                proc.kill().await;
                self.metrics.rebuilds_on_error += 1;
                Err(err)
            }
        }
    }

    /// Asserts a permanent **unbounded** clause or declaration at base level outside `(push 1)`
    /// and records it for replay if the `cvc5` child process ever restarts.
    ///
    /// Validates and applies the command against a live `cvc5` process (spawning lazily if
    /// needed) before committing it to `global_lemmas`, so a rejected command is never retained
    /// to poison subsequent respawns.
    ///
    /// Callers MUST NOT pass bounded `<= K` assertions here; pass those inside `check_scoped`.
    pub async fn add_global_lemma(&mut self, smt_clause: String) -> Result<()> {
        let base = Arc::clone(self.ensure_compiled_base()?);
        let resolved = resolve_anchor_placeholders_owned(smt_clause, base.index());
        let cmd = normalize_smt_command(resolved, "global lemma")?;
        if self.global_lemmas.contains(&cmd) {
            return Ok(());
        }

        let mut proc = self.take_or_spawn_child().await?;
        let lemma_token = self.next_sync_token();
        let wire = format!("{cmd}\n(echo \"{lemma_token}\")\n");
        let sync_res = match proc.send_all(&wire).await {
            Ok(()) => proc.expect_sync(&lemma_token).await,
            Err(err) => Err(err),
        };
        if let Err(err) = sync_res {
            proc.kill().await;
            self.metrics.rebuilds_on_error += 1;
            return Err(err);
        }

        self.child = Some(proc);
        self.global_lemmas.push(cmd);
        Ok(())
    }

    /// Independently rechecks an allegedly empty unsat core without assumptions inside
    /// `(push 1) ... (pop 1)`. Returns `Ok(true)` iff the base plus `frame_assertions` alone is UNSAT.
    pub async fn recheck_empty_core(&mut self, frame_assertions: &[String]) -> Result<bool> {
        match self
            .check_scoped(frame_assertions, &[], &[], false, CoreValidity::Unbounded)
            .await?
        {
            IncrementalCheckResult::Unsat { .. } => Ok(true),
            IncrementalCheckResult::Sat { .. } | IncrementalCheckResult::Unknown { .. } => {
                Ok(false)
            }
        }
    }

    pub fn process_config(&self) -> &Cvc5ProcessConfig {
        &self.process_config
    }

    /// Compiles (if constructed via [`Self::new`]) and returns a shared handle to the sanitized
    /// base SMT script.
    pub fn compiled_base(&mut self) -> Result<Arc<CompiledBaseScript>> {
        Ok(Arc::clone(self.ensure_compiled_base()?))
    }

    pub fn metrics(&self) -> &SessionMetrics {
        &self.metrics
    }

    pub fn record_replay(&mut self) {
        self.metrics.replays += 1;
    }

    /// Records a caller-initiated non-incremental fallback after an incremental `Unknown` verdict.
    pub fn record_unknown_fallback(&mut self) {
        self.metrics.unknown_fallbacks += 1;
    }

    pub fn core_cache(&self) -> &ScopedCoreCache {
        &self.core_cache
    }

    pub fn core_cache_mut(&mut self) -> &mut ScopedCoreCache {
        &mut self.core_cache
    }

    pub fn scope_key(&self) -> &CoreScopeKey {
        &self.scope_key
    }

    /// Updates the semantic [`CoreScopeKey`] used for subsequent core cache lookups and insertions
    /// (for example after adding deterministic pointwise provider lemmas via [`Self::add_global_lemma`]).
    pub fn set_scope_key(&mut self, scope_key: CoreScopeKey) {
        self.scope_key = scope_key;
    }

    /// Returns the permanent unbounded lemmas registered at base scope.
    pub fn global_lemmas(&self) -> &[String] {
        &self.global_lemmas
    }

    /// Terminates any running `cvc5` child process cleanly without losing cached cores or lemmas.
    pub async fn close(&mut self) {
        self.kill_child().await;
    }

    fn next_sync_token(&mut self) -> String {
        let seq = self.next_sync_seq;
        self.next_sync_seq = self.next_sync_seq.wrapping_add(1);
        format!("dw_sync_{seq}")
    }

    async fn kill_child(&mut self) {
        if let Some(mut proc) = self.child.take() {
            proc.kill().await;
        }
    }

    fn ensure_compiled_base(&mut self) -> Result<&Arc<CompiledBaseScript>> {
        if self.compiled_base.is_none() {
            let compiled = sanitize_base_script(&self.raw_base_script)?;
            self.raw_base_script = String::new();
            self.compiled_base = Some(Arc::new(compiled));
        }
        self.compiled_base
            .as_ref()
            .ok_or_else(|| solver_err("failed to initialize compiled base SMT script"))
    }

    async fn take_or_spawn_child(&mut self) -> Result<ChildProcess> {
        if let Some(mut existing) = self.child.take() {
            match existing.child.try_wait() {
                Ok(None) => return Ok(existing),
                Ok(Some(_)) | Err(_) => {
                    existing.kill().await;
                    self.metrics.rebuilds_on_error += 1;
                }
            }
        }

        let base = Arc::clone(self.ensure_compiled_base()?);
        let base_script = base.sanitized_script();
        let mut proc = ChildProcess::spawn(&self.process_config)?;
        self.metrics.process_spawns += 1;

        let ready_token = self.next_sync_token();
        let mut init = String::with_capacity(base_script.len() + 256);
        init.push_str("(set-option :incremental true)\n");
        if self.process_config.produce_models {
            init.push_str("(set-option :produce-models true)\n");
        }
        if self.process_config.produce_unsat_assumptions {
            init.push_str("(set-option :produce-unsat-assumptions true)\n");
        }
        init.push_str("(set-logic ALL)\n");
        if !base_script.is_empty() {
            init.push_str(base_script);
            if !base_script.ends_with('\n') {
                init.push('\n');
            }
        }
        for lemma in &self.global_lemmas {
            init.push_str(lemma);
            init.push('\n');
        }
        init.push_str("(echo \"");
        init.push_str(&ready_token);
        init.push_str("\")\n");

        let init_res = match proc.send_all(&init).await {
            Ok(()) => proc.expect_sync(&ready_token).await,
            Err(err) => Err(err),
        };
        if let Err(err) = init_res {
            proc.kill().await;
            self.metrics.rebuilds_on_error += 1;
            return Err(err);
        }

        Ok(proc)
    }
}

async fn execute_scoped_protocol(
    proc: &mut ChildProcess,
    args: &ScopedProtocolArgs<'_>,
) -> Result<IncrementalCheckResult> {
    proc.send_all(args.framed_check_script).await?;
    let status_raw = proc.read_balanced_response().await?;
    let status_clean = strip_smt_inline_comments(&status_raw);
    let status = status_clean.trim();

    let result = match status {
        "unsat" => {
            let core = if args.assumptions.is_empty() {
                UnsatCoreStatus::Unavailable {
                    reason: "(get-unsat-assumptions) not requested for assumption-free check-sat"
                        .to_string(),
                }
            } else if !args.produce_unsat_assumptions {
                UnsatCoreStatus::Unavailable {
                    reason:
                        "(get-unsat-assumptions) disabled because process_config.produce_unsat_assumptions is false"
                            .to_string(),
                }
            } else {
                proc.send_all("(get-unsat-assumptions)\n").await?;
                let core_raw = proc.read_balanced_response().await?;
                if is_smt_error_response(&core_raw) {
                    return Err(solver_err(core_raw.trim().to_string()));
                }
                parse_unsat_assumptions_strict(&core_raw, args.assumptions)
            };
            IncrementalCheckResult::Unsat { core }
        }
        "sat" => {
            let mut raw_model = String::new();
            let mut filtered_cedar_model = String::from("(\n)\n");
            if args.want_model {
                proc.send_all("(get-model)\n").await?;
                raw_model = proc.read_balanced_response().await?;
                if is_smt_error_response(&raw_model) {
                    return Err(solver_err(raw_model.trim().to_string()));
                }
                filtered_cedar_model = filter_model_for_symcc(
                    &raw_model,
                    &[DOGWOOD_EXT_PREFIX, DOGWOOD_ANCHOR_PREFIX],
                )?;
            }

            let mut extracted_values = Vec::with_capacity(args.orig_value_queries.len());
            if !args.resolved_value_queries.is_empty() {
                let cmd = format!("(get-value ({}))\n", args.resolved_value_queries.join(" "));
                proc.send_all(&cmd).await?;
                let val_raw = proc.read_balanced_response().await?;
                if is_smt_error_response(&val_raw) {
                    return Err(solver_err(val_raw.trim().to_string()));
                }
                let pairs = parse_get_value_pairs(&val_raw)?;
                if pairs.len() != args.orig_value_queries.len() {
                    return Err(solver_err(format!(
                        "(get-value) returned {} entries for {} queries",
                        pairs.len(),
                        args.orig_value_queries.len()
                    )));
                }
                for (orig_key, (_, val_sexpr)) in args.orig_value_queries.iter().zip(pairs) {
                    extracted_values.push((orig_key.clone(), val_sexpr.render()));
                }
            }

            IncrementalCheckResult::Sat {
                raw_model,
                filtered_cedar_model,
                extracted_values,
            }
        }
        "unknown" => {
            proc.send_all("(get-info :reason-unknown)\n").await?;
            let info_raw = proc.read_balanced_response().await?;
            let reason_unknown = parse_reason_unknown(&info_raw);
            IncrementalCheckResult::Unknown {
                reason: format_unknown_reason(reason_unknown.as_deref()),
            }
        }
        other => return Err(solver_err(other.to_string())),
    };

    // Always pop the scoped frame strictly AFTER model / get-value / unsat-assumptions reads,
    // and verify the pop completed cleanly before returning the child handle to the session.
    proc.send_all(&format!("(pop 1)\n(echo \"{}\")\n", args.pop_token))
        .await?;
    proc.expect_sync(args.pop_token).await?;

    Ok(result)
}

// ---------------------------------------------------------------------------
// 4. Optional AWS Greenlight platform event contract axioms
// ---------------------------------------------------------------------------

/// Optional host-platform event ingestion contract flags aligned with AWS Greenlight's
/// documented platform assumptions.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(default)]
pub struct PlatformContractConfig {
    /// Successful response follows an earlier active allowed request with the same request key
    /// and copied input; error follows an earlier active request (allowed or denied) with the same key.
    pub require_response_after_allowed_request: bool,
    /// At most one outcome (`response` or `error`) may occur per request key across active steps.
    pub require_at_most_one_outcome_per_request: bool,
    /// Distinct active request steps must carry distinct request keys.
    pub require_unique_request_key: bool,
}

impl PlatformContractConfig {
    /// Returns a configuration with every platform contract axiom enabled.
    pub fn all_enabled() -> Self {
        Self {
            require_response_after_allowed_request: true,
            require_at_most_one_outcome_per_request: true,
            require_unique_request_key: true,
        }
    }

    /// Returns `true` if at least one platform contract axiom is enabled.
    pub fn is_any_enabled(&self) -> bool {
        self.require_response_after_allowed_request
            || self.require_at_most_one_outcome_per_request
            || self.require_unique_request_key
    }
}

/// Per-step SMT-LIB2 variable expressions describing an event slot's platform lifecycle role.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepPlatformVars {
    pub active: String,
    pub is_request: String,
    pub is_response: String,
    pub is_error: String,
    pub allowed: String,
    pub req_key: String,
    /// Pairwise input-equality SMT boolean formulas `(earlier_step_idx, eq_expr)` used to require
    /// a `response` step to copy the input payload of its matching earlier allowed `request`.
    pub input_eq: Vec<(usize, String)>,
}

fn emit_implication(em: &mut SmtEmitter, antecedent: &str, consequent: &str) {
    if antecedent == "false" || consequent == "true" {
        return;
    }
    if antecedent == "true" {
        em.assert(consequent);
    } else if consequent == "false" {
        em.assert(format!("(not {antecedent})"));
    } else {
        em.assert(format!("(=> {antecedent} {consequent})"));
    }
}

/// Emits pairwise step-indexed SMT-LIB2 axioms encoding the enabled AWS Greenlight platform
/// event contract assumptions into `em`.
pub fn emit_platform_contract_axioms(
    cfg: &PlatformContractConfig,
    steps: &[StepPlatformVars],
    em: &mut SmtEmitter,
) {
    if !cfg.is_any_enabled() || steps.is_empty() {
        return;
    }

    if cfg.require_response_after_allowed_request {
        for (j, sj) in steps.iter().enumerate() {
            // Response must follow an earlier active, allowed request with the same key and copied input.
            let resp_lhs = smt_and_many(&[&sj.active, &sj.is_response]);
            if resp_lhs != "false" {
                let mut resp_matches = Vec::with_capacity(j);
                for (i, si) in steps.iter().enumerate().take(j) {
                    let key_eq = format!("(= {} {})", si.req_key, sj.req_key);
                    let mut conjuncts: Vec<&str> = vec![
                        si.active.as_str(),
                        si.is_request.as_str(),
                        si.allowed.as_str(),
                        key_eq.as_str(),
                    ];
                    for (src_idx, eq_expr) in &sj.input_eq {
                        if *src_idx == i {
                            conjuncts.push(eq_expr.as_str());
                        }
                    }
                    resp_matches.push(smt_and_many(&conjuncts));
                }
                let refs: Vec<&str> = resp_matches.iter().map(String::as_str).collect();
                let resp_rhs = smt_or_many(&refs);
                emit_implication(em, &resp_lhs, &resp_rhs);
            }

            // Error must follow an earlier active request (allowed or denied) with the same key.
            let err_lhs = smt_and_many(&[&sj.active, &sj.is_error]);
            if err_lhs != "false" {
                let mut err_matches = Vec::with_capacity(j);
                for si in steps.iter().take(j) {
                    let key_eq = format!("(= {} {})", si.req_key, sj.req_key);
                    err_matches.push(smt_and_many(&[
                        si.active.as_str(),
                        si.is_request.as_str(),
                        key_eq.as_str(),
                    ]));
                }
                let refs: Vec<&str> = err_matches.iter().map(String::as_str).collect();
                let err_rhs = smt_or_many(&refs);
                emit_implication(em, &err_lhs, &err_rhs);
            }
        }
    }

    if cfg.require_at_most_one_outcome_per_request {
        for sj in steps {
            let both_outcomes = smt_and_many(&[&sj.active, &sj.is_response, &sj.is_error]);
            emit_implication(em, &both_outcomes, "false");
        }
        for (j, sj) in steps.iter().enumerate() {
            let outcome_j = smt_or_many(&[&sj.is_response, &sj.is_error]);
            let active_outcome_j = smt_and_many(&[&sj.active, &outcome_j]);
            if active_outcome_j == "false" {
                continue;
            }
            for si in steps.iter().take(j) {
                let outcome_i = smt_or_many(&[&si.is_response, &si.is_error]);
                let pair_active = smt_and_many(&[&si.active, &outcome_i, &sj.active, &outcome_j]);
                let distinct_keys = format!("(not (= {} {}))", si.req_key, sj.req_key);
                emit_implication(em, &pair_active, &distinct_keys);
            }
        }
    }

    if cfg.require_unique_request_key {
        for (j, sj) in steps.iter().enumerate() {
            let active_req_j = smt_and_many(&[&sj.active, &sj.is_request]);
            if active_req_j == "false" {
                continue;
            }
            for si in steps.iter().take(j) {
                let pair_reqs =
                    smt_and_many(&[&si.active, &si.is_request, &sj.active, &sj.is_request]);
                let distinct_keys = format!("(not (= {} {}))", si.req_key, sj.req_key);
                emit_implication(em, &pair_reqs, &distinct_keys);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_scope(policy_fp: &str) -> CoreScopeKey {
        CoreScopeKey {
            policy_fingerprint: policy_fp.to_string(),
            env: RequestEnvSummary {
                principal: "Demo::Agent".to_string(),
                action: "Demo::Action::\"Transfer\"".to_string(),
                resource: "Demo::Account".to_string(),
            },
            effective_domain: QueryDomain::TypedImageDomain,
            clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict,
            decision_mode: DecisionMode::HostStrict,
            engine_mode: EngineMode::Global,
            max_phys_history: 1024,
            schedule: DeploymentSchedule::ColdStart,
            provider_tier: ProviderModelTier::None,
            platform_contract: PlatformContractConfig::default(),
            comparison_kind: None,
            pointwise_digest: 0,
            compile_pure_rhai: false,
        }
    }

    #[test]
    fn strict_unsat_core_parsing_separates_empty_from_failures() {
        let sent = [
            "a".to_string(),
            "(not b)".to_string(),
            "error_flag".to_string(),
        ];

        assert_eq!(
            parse_unsat_assumptions_strict("()", &sent),
            UnsatCoreStatus::ConfirmedEmpty
        );
        assert_eq!(
            parse_unsat_assumptions_strict("  (  ) \n", &sent),
            UnsatCoreStatus::ConfirmedEmpty
        );
        assert_eq!(
            parse_unsat_assumptions_strict("(a (not b) a)", &sent),
            UnsatCoreStatus::Assumptions(vec!["a".to_string(), "(not b)".to_string()])
        );
        assert_eq!(
            parse_unsat_assumptions_strict("(error_flag)", &sent),
            UnsatCoreStatus::Assumptions(vec!["error_flag".to_string()])
        );
        assert!(matches!(
            parse_unsat_assumptions_strict("", &sent),
            UnsatCoreStatus::Unavailable { .. }
        ));
        assert!(matches!(
            parse_unsat_assumptions_strict("(error \"unsat assumptions not enabled\")", &sent),
            UnsatCoreStatus::Unavailable { .. }
        ));
        assert!(matches!(
            parse_unsat_assumptions_strict("(a", &sent),
            UnsatCoreStatus::Unavailable { .. }
        ));
        assert!(matches!(
            parse_unsat_assumptions_strict("unsupported", &sent),
            UnsatCoreStatus::Unavailable { .. }
        ));
        assert!(matches!(
            parse_unsat_assumptions_strict("() (error \"late\")", &sent),
            UnsatCoreStatus::Unavailable { .. }
        ));
        assert!(matches!(
            parse_unsat_assumptions_strict("(a unknown_lit)", &sent),
            UnsatCoreStatus::Unavailable { .. }
        ));
    }

    #[test]
    fn core_validity_blocks_bounded_leak_to_unbounded() {
        assert!(CoreValidity::Unbounded.applies_to(CoreValidity::Unbounded));
        assert!(CoreValidity::Unbounded.applies_to(CoreValidity::BoundedK(0)));
        assert!(CoreValidity::Unbounded.applies_to(CoreValidity::BoundedK(64)));

        assert!(CoreValidity::BoundedK(8).applies_to(CoreValidity::BoundedK(8)));
        assert!(CoreValidity::BoundedK(8).applies_to(CoreValidity::BoundedK(4)));
        assert!(CoreValidity::BoundedK(8).applies_to(CoreValidity::BoundedK(0)));
        assert!(!CoreValidity::BoundedK(8).applies_to(CoreValidity::BoundedK(9)));
        assert!(!CoreValidity::BoundedK(8).applies_to(CoreValidity::Unbounded));
    }

    #[test]
    fn scoped_core_cache_subsumption_and_isolation() {
        let mut cache = ScopedCoreCache::new();
        let k1 = sample_scope("p1");
        let k2 = sample_scope("p2");
        assert!(cache.is_empty());

        assert!(cache.insert_core(
            k1.clone(),
            vec!["b".to_string(), "a".to_string(), "a".to_string()],
            CoreValidity::BoundedK(4),
        ));
        assert_eq!(cache.len(), 1);

        // Duplicate or weaker superset is skipped.
        assert!(!cache.insert_core(
            k1.clone(),
            vec!["a".to_string(), "b".to_string(), "c".to_string()],
            CoreValidity::BoundedK(2),
        ));

        // Stronger validity subset subsumes earlier BoundedK(4) entry.
        assert!(cache.insert_core(k1.clone(), vec!["a".to_string()], CoreValidity::Unbounded));
        assert_eq!(cache.len(), 1);

        let active: BTreeSet<String> = ["a", "z"].into_iter().map(str::to_string).collect();
        assert!(cache.is_assignment_blocked(&k1, &active, CoreValidity::Unbounded));
        assert!(cache.is_assignment_blocked(&k1, &active, CoreValidity::BoundedK(0)));
        assert!(!cache.is_assignment_blocked(&k2, &active, CoreValidity::Unbounded));

        // Bounded core in k2 does not leak into unbounded queries on k2.
        assert!(cache.insert_core(k2.clone(), vec!["z".to_string()], CoreValidity::BoundedK(5),));
        assert!(cache.is_assignment_blocked(&k2, &active, CoreValidity::BoundedK(3)));
        assert!(!cache.is_assignment_blocked(&k2, &active, CoreValidity::BoundedK(6)));
        assert!(!cache.is_assignment_blocked(&k2, &active, CoreValidity::Unbounded));

        cache.clear_scope(&k1);
        assert_eq!(cache.len(), 1);
        assert!(
            cache
                .applicable_cores(&k1, CoreValidity::Unbounded)
                .is_empty()
        );

        // Platform contract configuration isolates cached cores in the same environment.
        let mut k_contract = sample_scope("p2");
        k_contract.platform_contract = PlatformContractConfig::all_enabled();
        assert_ne!(k2, k_contract);
        assert!(k2 < k_contract);
        assert!(!cache.is_assignment_blocked(&k_contract, &active, CoreValidity::BoundedK(3)));
    }

    #[test]
    fn fingerprint_is_deterministic_and_length_delimited() {
        let fp1 = compute_fingerprint(&["ab", "c"]);
        let fp2 = compute_fingerprint(&["a", "bc"]);
        assert_eq!(fp1.len(), 32);
        assert_eq!(fp1, compute_fingerprint(&["ab", "c"]));
        assert_ne!(fp1, fp2);
    }

    #[test]
    fn platform_contract_axioms_emit_expected_constraints() {
        let steps = [
            StepPlatformVars {
                active: "h0".to_string(),
                is_request: "req0".to_string(),
                is_response: "resp0".to_string(),
                is_error: "err0".to_string(),
                allowed: "allow0".to_string(),
                req_key: "k0".to_string(),
                input_eq: Vec::new(),
            },
            StepPlatformVars {
                active: "h1".to_string(),
                is_request: "req1".to_string(),
                is_response: "resp1".to_string(),
                is_error: "err1".to_string(),
                allowed: "allow1".to_string(),
                req_key: "k1".to_string(),
                input_eq: vec![(0, "in_eq_1_0".to_string())],
            },
        ];
        let mut em = SmtEmitter::new(0);
        emit_platform_contract_axioms(&PlatformContractConfig::all_enabled(), &steps, &mut em);

        assert!(
            em.lines
                .contains(&"(assert (not (and h0 resp0)))".to_string())
        );
        assert!(
            em.lines
                .contains(&"(assert (not (and h0 err0)))".to_string())
        );
        assert!(em.lines.contains(
            &"(assert (=> (and h1 resp1) (and h0 req0 allow0 (= k0 k1) in_eq_1_0)))".to_string()
        ));
        assert!(
            em.lines
                .contains(&"(assert (=> (and h1 err1) (and h0 req0 (= k0 k1))))".to_string())
        );
        assert!(
            em.lines.contains(
                &"(assert (=> (and h0 (or resp0 err0) h1 (or resp1 err1)) (not (= k0 k1))))"
                    .to_string()
            )
        );
        assert!(
            em.lines
                .contains(&"(assert (=> (and h0 req0 h1 req1) (not (= k0 k1))))".to_string())
        );
    }

    #[test]
    fn stripped_base_heads_filters_echo_push_pop_and_reset_assertions() {
        let raw = "\
            (reset)\n\
            (set-logic ALL)\n\
            (echo \"dw_ready\")\n\
            (push 1)\n\
            (declare-const x Int)\n\
            (assert (>= x 0))\n\
            (pop 1)\n\
            (reset-assertions)\n\
            (echo \"dw_sync_0\")\n\
            (check-sat)\n\
            (exit)\n";
        let compiled = CompiledBaseScript::compile(raw).expect("compile base script");
        assert_eq!(
            compiled.sanitized_script(),
            "(declare-const x Int)\n(assert (>= x 0))\n"
        );
        let canonical = CompiledBaseScript::compile("(declare-const x Int)\n(assert (>= x 0))\n")
            .expect("compile canonical base script");
        assert_eq!(compiled.fingerprint(), canonical.fingerprint());
        assert_eq!(compiled.fingerprint().len(), 32);
        assert!(!compiled.is_empty());

        let empty = CompiledBaseScript::compile("(echo \"only\")\n(reset-assertions)\n")
            .expect("compile stripped-to-empty script");
        assert!(empty.is_empty());
        assert_eq!(empty.fingerprint(), compute_fingerprint(&[""]));

        assert!(normalize_smt_command("(echo \"spoof\")".to_string(), "frame").is_err());
        assert!(normalize_smt_command("(reset-assertions)".to_string(), "lemma").is_err());
    }

    #[test]
    fn core_scope_key_separates_comparison_pointwise_and_pure_rhai() {
        use std::collections::HashSet;

        let base = sample_scope("p1");
        let k_implies = base
            .clone()
            .with_comparison_kind(Some(ComparisonKind::Implies));
        let k_equiv = base
            .clone()
            .with_comparison_kind(Some(ComparisonKind::Equivalent));
        let k_disjoint = base
            .clone()
            .with_comparison_kind(Some(ComparisonKind::Disjoint));
        let k_pw = base.clone().with_pointwise_digest(0xdead_beef);
        let k_rhai = base.clone().with_compile_pure_rhai(true);

        assert!(base < k_implies);
        assert!(k_implies < k_equiv);
        assert!(k_equiv < k_disjoint);
        assert!(base < k_pw);
        assert!(base < k_rhai);

        let all = [
            base.clone(),
            k_implies.clone(),
            k_equiv.clone(),
            k_disjoint.clone(),
            k_pw.clone(),
            k_rhai.clone(),
        ];
        let unique: HashSet<CoreScopeKey> = all.iter().cloned().collect();
        assert_eq!(unique.len(), all.len());

        let mut cache = ScopedCoreCache::new();
        assert!(cache.insert_core(
            k_implies.clone(),
            vec!["a".to_string()],
            CoreValidity::Unbounded
        ));
        let active: BTreeSet<String> = ["a".to_string()].into_iter().collect();
        assert!(cache.is_assignment_blocked(&k_implies, &active, CoreValidity::Unbounded));
        assert!(!cache.is_assignment_blocked(&base, &active, CoreValidity::Unbounded));
        assert!(!cache.is_assignment_blocked(&k_equiv, &active, CoreValidity::Unbounded));
        assert!(!cache.is_assignment_blocked(&k_disjoint, &active, CoreValidity::Unbounded));
        assert!(!cache.is_assignment_blocked(&k_pw, &active, CoreValidity::Unbounded));
        assert!(!cache.is_assignment_blocked(&k_rhai, &active, CoreValidity::Unbounded));
    }

    #[cfg(unix)]
    mod unix_mock_tests {
        use std::path::{Path, PathBuf};
        use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

        use super::*;

        static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

        struct TempFileGuard(PathBuf);

        impl TempFileGuard {
            fn path(&self) -> &Path {
                &self.0
            }
        }

        impl Drop for TempFileGuard {
            fn drop(&mut self) {
                let _ = std::fs::remove_file(&self.0);
            }
        }

        fn unique_temp_path(tag: &str, ext: &str) -> PathBuf {
            let seq = NEXT_TMP_ID.fetch_add(1, AtomicOrdering::Relaxed);
            std::env::temp_dir().join(format!(
                "dogwood_session_{tag}_{}_{seq}.{ext}",
                std::process::id()
            ))
        }

        fn sh_single_quote(path: &Path) -> String {
            path.to_string_lossy().replace('\'', "'\\''")
        }

        fn write_mock_script(tag: &str, body: &str) -> TempFileGuard {
            use std::io::Write as _;
            use std::process::{Command, Stdio};
            let path = unique_temp_path(tag, "sh");
            let mut child = Command::new("/bin/sh")
                .arg("-c")
                .arg("cat > \"$1\" && chmod 0755 \"$1\"")
                .arg("sh")
                .arg(&path)
                .stdin(Stdio::piped())
                .spawn()
                .expect("spawn mock script writer");
            if let Some(mut stdin) = child.stdin.take() {
                stdin
                    .write_all(body.as_bytes())
                    .expect("write mock script body");
            }
            let status = child.wait().expect("wait mock script writer");
            assert!(status.success(), "mock script writer failed: {status}");
            TempFileGuard(path)
        }

        #[tokio::test]
        async fn monotonic_sync_tokens_and_process_config_flags_are_honored() {
            let log = TempFileGuard(unique_temp_path("wire_log", "txt"));
            let quoted_log = sh_single_quote(log.path());
            let body = format!(
                "#!/bin/sh\n\
                 LOG='{quoted_log}'\n\
                 while IFS= read -r line; do\n\
                   printf '%s\\n' \"$line\" >> \"$LOG\"\n\
                   case \"$line\" in\n\
                     \"(echo \"*)\n\
                       rest=${{line#*\\\"}}\n\
                       tok=${{rest%\\\"*}}\n\
                       printf '\"%s\"\\n' \"$tok\"\n\
                       ;;\n\
                     \"(check-sat)\"|\"(check-sat-assuming \"*)\n\
                       printf 'unsat\\n'\n\
                       ;;\n\
                   esac\n\
                 done\n"
            );
            let script = write_mock_script("sync_and_flags", &body);
            let cfg = Cvc5ProcessConfig {
                binary_path: script.path().to_path_buf(),
                timeout_ms: 5_000,
                produce_models: false,
                produce_unsat_assumptions: false,
            };
            let mut session = EnvIncrementalSession::new(
                cfg,
                sample_scope("flags"),
                "(declare-const a Bool)\n(declare-const b Bool)\n".to_string(),
            );

            // Requesting a model when `produce_models == false` fails fast without spawning.
            let model_err = session
                .check_scoped(&[], &[], &[], true, CoreValidity::Unbounded)
                .await;
            assert!(matches!(model_err, Err(Error::InvalidArgs(_))));
            assert_eq!(session.metrics().process_spawns, 0);

            let r1 = session
                .check_scoped(&[], &["a".to_string()], &[], false, CoreValidity::Unbounded)
                .await
                .expect("first unsat");
            assert!(matches!(
                r1,
                IncrementalCheckResult::Unsat {
                    core: UnsatCoreStatus::Unavailable { .. }
                }
            ));

            let r2 = session
                .check_scoped(&[], &["b".to_string()], &[], false, CoreValidity::Unbounded)
                .await
                .expect("second unsat");
            assert!(matches!(
                r2,
                IncrementalCheckResult::Unsat {
                    core: UnsatCoreStatus::Unavailable { .. }
                }
            ));
            assert_eq!(session.metrics().process_spawns, 1);
            session.close().await;

            let wire = std::fs::read_to_string(log.path()).expect("read wire log");
            assert!(!wire.contains(":produce-models"));
            assert!(!wire.contains(":produce-unsat-assumptions"));
            assert!(!wire.contains("(get-unsat-assumptions)"));

            let echoes: Vec<&str> = wire
                .lines()
                .filter(|line| line.starts_with("(echo "))
                .collect();
            assert_eq!(
                echoes,
                vec![
                    "(echo \"dw_sync_0\")",
                    "(echo \"dw_sync_1\")",
                    "(echo \"dw_sync_2\")",
                ]
            );
        }

        #[tokio::test]
        async fn failing_lazy_add_global_lemma_rolls_back_without_poisoning_respawn() {
            let log = TempFileGuard(unique_temp_path("lemma_log", "txt"));
            let quoted_log = sh_single_quote(log.path());
            let body = format!(
                "#!/bin/sh\n\
                 LOG='{quoted_log}'\n\
                 while IFS= read -r line; do\n\
                   printf '%s\\n' \"$line\" >> \"$LOG\"\n\
                   case \"$line\" in\n\
                     \"(assert __bad_sym)\")\n\
                       printf '(error \"unknown symbol __bad_sym\")\\n'\n\
                       ;;\n\
                     \"(echo \"*)\n\
                       rest=${{line#*\\\"}}\n\
                       tok=${{rest%\\\"*}}\n\
                       printf '\"%s\"\\n' \"$tok\"\n\
                       ;;\n\
                     \"(check-sat)\"|\"(check-sat-assuming \"*)\n\
                       printf 'sat\\n'\n\
                       ;;\n\
                   esac\n\
                 done\n"
            );
            let script = write_mock_script("lazy_lemma_rollback", &body);
            let cfg = Cvc5ProcessConfig {
                binary_path: script.path().to_path_buf(),
                timeout_ms: 5_000,
                produce_models: true,
                produce_unsat_assumptions: true,
            };

            let mut session = EnvIncrementalSession::new(
                cfg,
                sample_scope("lemma_rollback"),
                "(declare-const x Int)\n".to_string(),
            );
            // Fresh session with child == None rejects bad lemma without retaining it.
            assert!(
                session
                    .add_global_lemma("(assert __bad_sym)".to_string())
                    .await
                    .is_err()
            );
            assert!(session.global_lemmas().is_empty());
            assert_eq!(session.metrics().rebuilds_on_error, 1);

            // Valid lemma commits and survives close() + subsequent rejected lazy lemma.
            session
                .add_global_lemma("(assert (>= x 0))".to_string())
                .await
                .expect("valid lemma commits");
            assert_eq!(session.global_lemmas(), &["(assert (>= x 0))".to_string()]);
            session.close().await;

            assert!(
                session
                    .add_global_lemma("(assert __bad_sym)".to_string())
                    .await
                    .is_err()
            );
            assert_eq!(session.global_lemmas(), &["(assert (>= x 0))".to_string()]);

            std::fs::write(log.path(), "").expect("truncate wire log");
            let res = session
                .check_scoped(&[], &[], &[], false, CoreValidity::Unbounded)
                .await
                .expect("fresh respawn succeeds without poisoned lemma");
            assert!(matches!(res, IncrementalCheckResult::Sat { .. }));
            session.close().await;

            let respawn_wire = std::fs::read_to_string(log.path()).expect("read respawn wire log");
            assert!(respawn_wire.contains("(assert (>= x 0))"));
            assert!(!respawn_wire.contains("__bad_sym"));
        }

        #[tokio::test]
        async fn compiled_base_script_reuses_session_across_frames_and_cache() {
            let script = write_mock_script(
                "compiled_reuse",
                "#!/bin/sh\n\
                 while IFS= read -r line; do\n\
                   case \"$line\" in\n\
                     \"(echo \"*)\n\
                       rest=${line#*\\\"}\n\
                       tok=${rest%\\\"*}\n\
                       printf '\"%s\"\\n' \"$tok\"\n\
                       ;;\n\
                     \"(check-sat-assuming \"*)\n\
                       dd if=/dev/zero bs=4096 count=36 2>/dev/null | tr '\\000' 'w' >&2\n\
                       printf 'unsat\\n'\n\
                       ;;\n\
                     \"(get-unsat-assumptions)\")\n\
                       printf '(a)\\n'\n\
                       ;;\n\
                     \"(check-sat)\")\n\
                       printf 'sat\\n'\n\
                       ;;\n\
                   esac\n\
                 done\n",
            );
            let cfg = Cvc5ProcessConfig {
                binary_path: script.path().to_path_buf(),
                timeout_ms: 5_000,
                produce_models: true,
                produce_unsat_assumptions: true,
            };
            let base = Arc::new(
                CompiledBaseScript::compile(
                    "(reset)\n(echo \"dw_ready\")\n(declare-const a Bool)\n(declare-const b Bool)\n(declare-const c Bool)\n",
                )
                .expect("compile base"),
            );
            let mut session = EnvIncrementalSession::from_compiled_base(
                cfg,
                sample_scope("reuse"),
                Arc::clone(&base),
            );
            assert_eq!(
                session
                    .compiled_base()
                    .expect("compiled base accessor")
                    .fingerprint(),
                base.fingerprint()
            );
            let mut ext_cache = ScopedCoreCache::new();

            let frame1 = SmtFrame {
                frame_id: 0,
                assumptions: vec!["a".to_string(), "b".to_string()],
                ..SmtFrame::default()
            };
            let r1 = session
                .check_scoped_frame(
                    &frame1,
                    false,
                    CoreValidity::Unbounded,
                    Some(&mut ext_cache),
                )
                .await
                .expect("frame 1");
            assert_eq!(
                r1,
                IncrementalCheckResult::Unsat {
                    core: UnsatCoreStatus::Assumptions(vec!["a".to_string()])
                }
            );
            assert_eq!(session.metrics().process_spawns, 1);
            assert_eq!(session.metrics().check_sat_calls, 1);
            assert_eq!(session.metrics().core_cache_hits, 0);
            assert_eq!(ext_cache.len(), 1);

            // Second frame is subsumed by cached core `(a)` without calling `check-sat`.
            let frame2 = SmtFrame {
                frame_id: 1,
                assumptions: vec!["a".to_string(), "c".to_string()],
                ..SmtFrame::default()
            };
            let r2 = session
                .check_scoped_frame(
                    &frame2,
                    false,
                    CoreValidity::BoundedK(4),
                    Some(&mut ext_cache),
                )
                .await
                .expect("frame 2 cache hit");
            assert_eq!(
                r2,
                IncrementalCheckResult::Unsat {
                    core: UnsatCoreStatus::Assumptions(vec!["a".to_string()])
                }
            );
            assert_eq!(session.metrics().process_spawns, 1);
            assert_eq!(session.metrics().check_sat_calls, 1);
            assert_eq!(session.metrics().core_cache_hits, 1);

            // Third frame includes a frame-local assertion and reuses the same live child process.
            let frame3 = SmtFrame {
                frame_id: 2,
                extension_script: vec!["(assert b)".to_string()],
                ..SmtFrame::default()
            };
            let r3 = session
                .check_scoped_frame(
                    &frame3,
                    false,
                    CoreValidity::Unbounded,
                    Some(&mut ext_cache),
                )
                .await
                .expect("frame 3");
            assert!(matches!(r3, IncrementalCheckResult::Sat { .. }));
            assert_eq!(session.metrics().process_spawns, 1);
            assert_eq!(session.metrics().check_sat_calls, 2);
            assert_eq!(session.metrics().user_probes, 3);
            session.close().await;
        }

        #[tokio::test]
        async fn check_scoped_frame_or_fallback_replays_global_lemmas_and_counts_metric() {
            let log = TempFileGuard(unique_temp_path("fallback_log", "txt"));
            let quoted_log = sh_single_quote(log.path());
            let body = format!(
                "#!/bin/sh\n\
                 LOG='{quoted_log}'\n\
                 INC=0\n\
                 while IFS= read -r line; do\n\
                   printf '%s\\n' \"$line\" >> \"$LOG\"\n\
                   case \"$line\" in\n\
                     \"(set-option :incremental true)\")\n\
                       INC=1\n\
                       ;;\n\
                     \"(reset)\")\n\
                       INC=0\n\
                       ;;\n\
                     \"(echo \"*)\n\
                       rest=${{line#*\\\"}}\n\
                       tok=${{rest%\\\"*}}\n\
                       printf '\"%s\"\\n' \"$tok\"\n\
                       ;;\n\
                     \"(check-sat)\"|\"(check-sat-assuming \"*)\n\
                       if [ \"$INC\" -eq 1 ]; then\n\
                         printf 'unknown\\n'\n\
                       else\n\
                         printf 'sat\\n'\n\
                       fi\n\
                       ;;\n\
                     \"(get-info :reason-unknown)\")\n\
                       printf '(:reason-unknown incomplete)\\n'\n\
                       ;;\n\
                     \"(get-value \"*)\n\
                       printf '((x 7))\\n'\n\
                       ;;\n\
                   esac\n\
                 done\n"
            );
            let script = write_mock_script("unknown_fallback", &body);
            let cfg = Cvc5ProcessConfig {
                binary_path: script.path().to_path_buf(),
                timeout_ms: 5_000,
                produce_models: true,
                produce_unsat_assumptions: true,
            };
            let base =
                Arc::new(CompiledBaseScript::compile("(declare-const x Int)\n").expect("compile"));
            let mut session = EnvIncrementalSession::from_compiled_base(
                cfg.clone(),
                sample_scope("fallback"),
                base,
            );
            session
                .add_global_lemma("(assert (>= x 7))".to_string())
                .await
                .expect("add lemma");

            let mut fallback_proxy = JoinedProxySolver::new(cfg);
            let frame = SmtFrame {
                frame_id: 0,
                value_queries: vec!["x".to_string()],
                ..SmtFrame::default()
            };
            let res = session
                .check_scoped_frame_or_fallback(
                    &frame,
                    false,
                    CoreValidity::Unbounded,
                    None,
                    &mut fallback_proxy,
                )
                .await
                .expect("fallback sat");
            assert_eq!(
                res,
                IncrementalCheckResult::Sat {
                    raw_model: String::new(),
                    filtered_cedar_model: "(\n)\n".to_string(),
                    extracted_values: vec![("x".to_string(), "7".to_string())],
                }
            );
            assert_eq!(session.metrics().unknown_fallbacks, 1);
            assert_eq!(session.metrics().check_sat_calls, 2);
            assert_eq!(fallback_proxy.process_spawns(), 1);
            session.close().await;
            fallback_proxy.clean_up().await;

            let wire = std::fs::read_to_string(log.path()).expect("read fallback wire log");
            let lemma_occurrences = wire
                .lines()
                .filter(|line| *line == "(assert (>= x 7))")
                .count();
            assert_eq!(lemma_occurrences, 2);
        }
    }

    #[test]
    fn resolve_anchor_placeholders_single_pass_handles_hits_misses_and_nested_prefixes() {
        let mut index = CedarScriptIndex::default();
        index.vars.insert(
            "principal".to_string(),
            ("c_p".to_string(), "E0".to_string()),
        );
        index
            .vars
            .insert("ctx".to_string(), ("c_ctx".to_string(), "R0".to_string()));

        assert_eq!(
            resolve_anchor_placeholders("(assert true)", &index),
            "(assert true)"
        );
        assert_eq!(
            resolve_anchor_placeholders("(assert (= {{anchor:principal}} {{anchor:ctx}}))", &index),
            "(assert (= c_p c_ctx))"
        );
        assert_eq!(
            resolve_anchor_placeholders("{{anchor:missing}} {{anchor:principal}}", &index),
            "{{anchor:missing}} c_p"
        );
        assert_eq!(
            resolve_anchor_placeholders("{{anchor:open {{anchor:ctx}} tail", &index),
            "{{anchor:open c_ctx tail"
        );
        assert_eq!(
            resolve_anchor_placeholders("{{anchor:unclosed", &index),
            "{{anchor:unclosed"
        );
        assert_eq!(
            resolve_anchor_placeholders_owned(
                "(= {{anchor:ctx}} {{anchor:ctx}})".to_string(),
                &index
            ),
            "(= c_ctx c_ctx)"
        );
    }

    #[test]
    fn p4_5_strip_smt_inline_comments_and_reason_unknown_classification() {
        assert_eq!(
            strip_smt_inline_comments("sat ; inline comment\n").trim(),
            "sat"
        );
        assert_eq!(
            strip_smt_inline_comments("unsat;tight comment\n").trim(),
            "unsat"
        );
        assert_eq!(
            strip_smt_inline_comments("unknown ; theory incomplete\n").trim(),
            "unknown"
        );
        assert_eq!(
            strip_smt_inline_comments("\"dw_sync_0\" ; ack\n").trim(),
            "\"dw_sync_0\""
        );
        // Preserve semicolons inside string literals (with `""` escapes) and `|...|` quoted symbols.
        assert_eq!(
            strip_smt_inline_comments("\"a;b\"\" ; c\" ; trailing\n").trim(),
            "\"a;b\"\" ; c\""
        );
        assert_eq!(
            strip_smt_inline_comments("|sym;name| ; trailing\n").trim(),
            "|sym;name|"
        );

        assert_eq!(
            parse_reason_unknown("(:reason-unknown timeout) ; ok\n").as_deref(),
            Some("timeout")
        );
        assert_eq!(
            parse_reason_unknown("(:reason-unknown resourceout)\n").as_deref(),
            Some("resourceout")
        );
        assert_eq!(
            parse_reason_unknown("(:reason-unknown incomplete)\n").as_deref(),
            Some("incomplete")
        );
        assert_eq!(
            parse_reason_unknown("(:reason-unknown \"incomplete\")\n").as_deref(),
            Some("incomplete")
        );
        assert_eq!(parse_reason_unknown("unsupported\n"), None);
        assert_eq!(parse_reason_unknown("(error \"no reason\")\n"), None);

        let incomplete_out = crate::tier::CheckOutcome::Unknown {
            reason: format_unknown_reason(Some("incomplete")),
        };
        assert!(
            incomplete_out.is_conservative_unknown(),
            "theory-unknown must map to conservative Unknown: {incomplete_out:?}"
        );
        for non_cons in [Some("timeout"), Some("resourceout"), Some("memout"), None] {
            let out = crate::tier::CheckOutcome::Unknown {
                reason: format_unknown_reason(non_cons),
            };
            assert!(
                !out.is_conservative_unknown(),
                "timeout/resource unknown ({non_cons:?}) must stay non-conservative: {out:?}"
            );
        }
    }
}
