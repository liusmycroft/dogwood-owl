//! Algorithmic enhancements for Stratified Abstraction (SA):
//! - Dual-mode M2 minimality (`Domain` default `Excl_Omega` vs optional `TargetAllow` `Excl_T`)
//!   with separated deletion-preservation and final-irredundancy certificates.
//! - Unsat-core-guided multi-axis `Refine` with strict conservative fallback on unavailable cores.
//! - Zero-query `Sigma_cond -> Sigma_may` projection via `max pi(max D) = max pi(D)`.
//! - Model-driven deepest-containing lattice projection `p(x)` and single-axis ancestor lifting.

use std::collections::{BTreeMap, BTreeSet};

use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::term_factory;
use dogwood_symcc::session::UnsatCoreStatus;
use dogwood_symcc::{DecisionKind, ProofScope, WitnessStatus};
use serde::{Deserialize, Serialize};

use super::engine::{cube_refines, m1_keep_maximal_antichain};
use super::types::{
    AccessSummaryResult, AxisFamily, CubeStatus, SigmaKind, SummaryCube, TOP_LABEL,
    TemporalLattice, TemporalLatticeKind,
};

const INVALID_SIGMA_KIND_PROJECTION_NOTE: &str =
    "仅支持从 Sigma_cond 精确投影到 Sigma_may，非 Sigma_cond 输入已保守降级为 May 覆盖立方体";
const MISSING_PROOF_SCOPE_PROJECTION_NOTE: &str =
    "输入 Sigma_cond 缺少 proof_scope，投影结果已保守降级为 May 覆盖立方体";
const BOUNDED_PROOF_SCOPE_PROJECTION_NOTE: &str =
    "输入 Sigma_cond 的 proof_scope 非无界全域证明，投影结果已保守降级为 May 覆盖立方体";
const UNMAPPED_PROJECTION_NOTE: &str =
    "静态投影时部分坐标未在目标静态格中精确匹配，已保守放宽为过近似覆盖立方体";
const UNVERIFIED_WITNESS_PROJECTION_NOTE: &str =
    "条件立方体缺少原生重放验真见证，投影后保守保留为 May 覆盖立方体";

// ---------------------------------------------------------------------------
// 1. Dual-mode M2 minimality and certificate separation
// ---------------------------------------------------------------------------

/// M2 redundancy-pruning domain selector.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MinimalityMode {
    /// `Excl_Omega(c, Sigma) = chi_c /\ /\_{d != c} !chi_d` — preserves full domain union
    /// `U(Sigma) = U gamma(c)` (CAV 2020 and `math-model.md` Section 4.3 default).
    #[default]
    Domain,
    /// `Excl_T(c, Sigma) = Allow /\ chi_c /\ /\_{d != c} !chi_d` — preserves target allow
    /// coverage `T /\ U(Sigma)` for human access review reports.
    TargetAllow,
}

/// Property guaranteed to remain invariant across M2 deletion steps.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MinimalityDeletionGuarantee {
    #[default]
    None,
    /// `U(Sigma_after) = U(Sigma_before)` over the declared well-formed domain `Omega`.
    DomainUnionPreserved,
    /// `T /\ U(Sigma_after) = T /\ U(Sigma_before)` over the target allow set `T`.
    TargetCoveragePreserved,
}

/// Per-cube irredundancy certificate for the final surviving summary antichain.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MinimalityIrredundancyCert {
    #[default]
    Unverified,
    /// Every surviving cube `c` has a verified domain-exclusive witness `w in E_c`.
    DomainUnionIrredundant,
    /// Every surviving cube `c` has a verified target-exclusive witness `w in T /\ E_c`.
    TargetCoverIrredundant,
}

/// Separated M2 minimality certificate recording both what deletions preserved and why surviving
/// cubes cannot be deleted.
///
/// Under [`MinimalityMode::TargetAllow`], when every surviving cube has a target-exclusive witness
/// `w in T /\ E_c`, `irredundancy` is [`MinimalityIrredundancyCert::TargetCoverIrredundant`] and
/// `also_domain_irredundant` is `true` (because `T /\ E_c` is a subset of `E_c`), while
/// `deletion_guarantee` remains [`MinimalityDeletionGuarantee::TargetCoveragePreserved`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MinimalityCertificate {
    pub mode: MinimalityMode,
    pub deletion_guarantee: MinimalityDeletionGuarantee,
    pub irredundancy: MinimalityIrredundancyCert,
    pub also_domain_irredundant: bool,
}

impl MinimalityCertificate {
    /// Builds a [`MinimalityCertificate`] from the active `mode`, whether every performed deletion
    /// was backed by an unbounded UNSAT proof, and whether every surviving cube has a verified
    /// exclusive witness in `mode`.
    pub fn from_outcome(
        mode: MinimalityMode,
        deletions_certified: bool,
        all_survivors_witnessed: bool,
    ) -> Self {
        let deletion_guarantee = if !deletions_certified {
            MinimalityDeletionGuarantee::None
        } else {
            match mode {
                MinimalityMode::Domain => MinimalityDeletionGuarantee::DomainUnionPreserved,
                MinimalityMode::TargetAllow => MinimalityDeletionGuarantee::TargetCoveragePreserved,
            }
        };
        let (irredundancy, also_domain_irredundant) = if !all_survivors_witnessed {
            (MinimalityIrredundancyCert::Unverified, false)
        } else {
            match mode {
                MinimalityMode::Domain => {
                    (MinimalityIrredundancyCert::DomainUnionIrredundant, true)
                }
                MinimalityMode::TargetAllow => {
                    (MinimalityIrredundancyCert::TargetCoverIrredundant, true)
                }
            }
        };
        Self {
            mode,
            deletion_guarantee,
            irredundancy,
            also_domain_irredundant,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Core-guided Refine
// ---------------------------------------------------------------------------

/// Refinement decision derived from the unsat core of a `T /\ Reduce(c)` probe.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RefineDecision {
    /// Base formula `T /\ chi_c` alone was confirmed UNSAT (`ConfirmedEmpty`) — entire subtree can
    /// be pruned (callers may independently recheck the base formula without assumptions).
    PruneSubtree,
    /// Sorted, deduplicated subset of active dimension indices present in the verified unsat core.
    Dims(Vec<usize>),
    /// Core was unavailable, empty inside `Assumptions`, or contained an unrecognized literal;
    /// callers MUST fall back to refining ALL active dimensions.
    AllActiveDims,
}

/// For each active dimension `k` where `dims[k].idom(sigma[k])` is non-empty, builds
/// `(dim_index, assumption_name, exclusion_term)` with
/// `exclusion_term = /\_{u in idom(sigma[k])} !theta_u`.
pub fn build_dim_exclusion_assumptions(
    dims: &[TemporalLattice],
    sigma: &[usize],
    prefix: &str,
) -> Vec<(usize, String, Term)> {
    let mut out = Vec::new();
    for (k, (dim, &node_id)) in dims.iter().zip(sigma.iter()).enumerate() {
        let children = dim.idom(node_id);
        if children.is_empty() {
            continue;
        }
        let mut exclusion = Term::from(true);
        for &child_id in children {
            if let Some(child) = dim.compiled_terms.get(child_id).and_then(Option::as_ref) {
                let neg = negate_term(child.cedar_or_temporal_term.clone());
                exclusion = conjoin_terms(exclusion, neg);
                if exclusion == Term::from(false) {
                    break;
                }
            }
        }
        let assumption_name = if prefix.is_empty() {
            format!("dim_{k}")
        } else {
            format!("{prefix}_dim_{k}")
        };
        out.push((k, assumption_name, exclusion));
    }
    out
}

/// Maps a strict [`UnsatCoreStatus`] back to the active dimensions to refine.
///
/// - [`UnsatCoreStatus::ConfirmedEmpty`] yields [`RefineDecision::PruneSubtree`].
/// - [`UnsatCoreStatus::Unavailable`] yields [`RefineDecision::AllActiveDims`].
/// - [`UnsatCoreStatus::Assumptions`] maps every literal through `dim_assumptions`; any unknown
///   literal, ambiguous assumption name, or empty resulting dimension set conservatively falls
///   back to [`RefineDecision::AllActiveDims`].
pub fn select_refine_dims_from_core(
    core: &UnsatCoreStatus,
    dim_assumptions: &[(usize, String)],
) -> RefineDecision {
    match core {
        UnsatCoreStatus::ConfirmedEmpty => RefineDecision::PruneSubtree,
        UnsatCoreStatus::Unavailable { .. } => RefineDecision::AllActiveDims,
        UnsatCoreStatus::Assumptions(lits) => {
            if lits.is_empty() {
                return RefineDecision::AllActiveDims;
            }
            let mut by_name: BTreeMap<&str, usize> = BTreeMap::new();
            for (dim_idx, name) in dim_assumptions {
                if let Some(&prev) = by_name.get(name.as_str())
                    && prev != *dim_idx
                {
                    return RefineDecision::AllActiveDims;
                }
                by_name.insert(name.as_str(), *dim_idx);
            }
            let mut selected = BTreeSet::new();
            for lit in lits {
                let Some(&dim_idx) = by_name.get(lit.as_str()) else {
                    return RefineDecision::AllActiveDims;
                };
                selected.insert(dim_idx);
            }
            if selected.is_empty() {
                RefineDecision::AllActiveDims
            } else {
                RefineDecision::Dims(selected.into_iter().collect())
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Zero-query Sigma_cond -> Sigma_may projection
// ---------------------------------------------------------------------------

/// Output of projecting a `Sigma_cond` summary onto static coordinates `static_dims`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectionReport {
    pub result: AccessSummaryResult,
    /// `true` iff `cond.sigma_kind == SigmaKind::Cond`, `!cond.truncated`, `cond.proof_scope` is
    /// explicitly present and satisfies `ProofScope::is_unbounded_global_proof`, every conditional
    /// cube was `VerifiedIrreducible` with a `VerifiedReplay` non-empty `Allow` witness, and the
    /// static vocabulary mapped cleanly onto `static_dims` with 0 SMT queries.
    pub exact_zero_query: bool,
    /// Indices in `result.cubes` that remain uncertified (`May` or `BudgetCappedOverApprox`) and
    /// require follow-up static residual/M2 verification if exactness is desired.
    pub uncertified_indices: Vec<usize>,
}

/// Projects `Sigma_cond` to `Sigma_may` in zero SMT queries using `max pi(max D) = max pi(D)`.
///
/// For every surviving cube whose own conditional cube was [`CubeStatus::VerifiedIrreducible`] and
/// mapped cleanly to `static_dims`, its residual witness `w in R_c /\ T` also satisfies the static
/// residual `R_{pi(c)}` (since `R_c = R_{pi(c)} /\ R_{c_T}`), certifying both irreducibility and
/// antichain exclusivity without additional solver calls (callers passing custom `static_dims`
/// must maintain pairwise-disjoint siblings, matching all internal lattice builders).
///
/// The output [`MinimalityCertificate`] inherits `cond.minimality_cert` without ever upgrading
/// `MinimalityMode::TargetAllow`, weaker `deletion_guarantee` variants, `Unverified` irredundancy,
/// or `None` into `DomainUnionPreserved`.
pub fn project_cond_to_may(
    cond: &AccessSummaryResult,
    static_dims: &[TemporalLattice],
) -> ProjectionReport {
    let is_cond_sigma = cond.sigma_kind == SigmaKind::Cond;
    let has_unbounded_scope = cond
        .proof_scope
        .as_ref()
        .is_some_and(ProofScope::is_unbounded_global_proof);
    let has_temporal_in_static = static_dims
        .iter()
        .any(|dim| dim.family == AxisFamily::Temporal);
    let static_key_set: BTreeSet<&str> = static_dims.iter().map(|d| d.key.as_str()).collect();
    let has_duplicate_static_keys = static_key_set.len() != static_dims.len();
    let valid_dim_flags: Vec<bool> = static_dims.iter().map(is_valid_static_lattice).collect();
    let all_static_dims_valid = !has_temporal_in_static
        && !has_duplicate_static_keys
        && valid_dim_flags.iter().all(|&ok| ok);
    let cond_dim_set: BTreeSet<&str> = cond.dimensions.iter().map(String::as_str).collect();

    let mut missing_static_dim_indices = BTreeSet::new();
    for (idx, dim) in static_dims.iter().enumerate() {
        if dim.family != AxisFamily::Temporal
            && !dim.idom(0).is_empty()
            && !cond_dim_set.contains(dim.key.as_str())
        {
            missing_static_dim_indices.insert(idx);
        }
    }

    let mut all_cond_verified = is_cond_sigma && has_unbounded_scope;
    let mut all_cond_minimal = is_cond_sigma && has_unbounded_scope;
    let mut all_mapped_cleanly =
        is_cond_sigma && all_static_dims_valid && missing_static_dim_indices.is_empty();
    let mut projected_entries: Vec<(Vec<usize>, SummaryCube)> =
        Vec::with_capacity(cond.cubes.len());

    for cube in &cond.cubes {
        if cube.status != CubeStatus::VerifiedIrreducible {
            all_cond_verified = false;
        }
        if !cube.semantically_minimal {
            all_cond_minimal = false;
        }

        let mut resolved = resolve_cube_static_coords(
            cube,
            &cond.env.action,
            static_dims,
            &valid_dim_flags,
            &static_key_set,
            &cond_dim_set,
        );

        if !all_static_dims_valid {
            resolved.mapped_cleanly = false;
        }
        if missing_static_dim_indices
            .iter()
            .any(|&idx| resolved.coords.get(idx).copied() == Some(0))
        {
            resolved.mapped_cleanly = false;
        }
        if !resolved.mapped_cleanly {
            all_mapped_cleanly = false;
        }

        // Preserve canonical `action` entry matching `build_summary_cube`.
        resolved
            .static_predicates
            .entry("action".to_string())
            .or_insert_with(|| cond.env.action.clone());
        resolved.static_cedar_exprs.remove("action");

        let has_verified_allow_witness = cube.witnesses.iter().any(|w| {
            w.status == WitnessStatus::VerifiedReplay
                && !w.verdicts.is_empty()
                && w.verdicts.iter().all(|v| v.decision == DecisionKind::Allow)
        });
        let missing_verified_witness =
            cube.status == CubeStatus::VerifiedIrreducible && !has_verified_allow_witness;
        if missing_verified_witness {
            all_cond_verified = false;
        }

        let mut note = cube.note.clone();
        let status = match cube.status {
            CubeStatus::VerifiedIrreducible if !is_cond_sigma => {
                note.get_or_insert_with(|| INVALID_SIGMA_KIND_PROJECTION_NOTE.to_string());
                CubeStatus::May
            }
            CubeStatus::VerifiedIrreducible if !has_unbounded_scope => {
                let reason = if cond.proof_scope.is_none() {
                    MISSING_PROOF_SCOPE_PROJECTION_NOTE
                } else {
                    BOUNDED_PROOF_SCOPE_PROJECTION_NOTE
                };
                note.get_or_insert_with(|| reason.to_string());
                CubeStatus::May
            }
            CubeStatus::VerifiedIrreducible if !resolved.mapped_cleanly => {
                note.get_or_insert_with(|| UNMAPPED_PROJECTION_NOTE.to_string());
                CubeStatus::May
            }
            CubeStatus::VerifiedIrreducible if missing_verified_witness => {
                note.get_or_insert_with(|| UNVERIFIED_WITNESS_PROJECTION_NOTE.to_string());
                CubeStatus::May
            }
            other => other,
        };

        let projected_cube = SummaryCube {
            static_predicates: resolved.static_predicates,
            static_cedar_exprs: resolved.static_cedar_exprs,
            temporal_predicates: BTreeMap::new(),
            status,
            semantically_minimal: false,
            witnesses: cube.witnesses.clone(),
            note,
        };
        projected_entries.push((resolved.coords, projected_cube));
    }

    let antichain = if all_static_dims_valid {
        m1_keep_maximal_antichain(static_dims, projected_entries)
    } else {
        projected_entries
    };
    let mut cubes = Vec::with_capacity(antichain.len());
    let mut uncertified_indices = Vec::new();

    for (idx, (_, cube)) in antichain.into_iter().enumerate() {
        if cube.status != CubeStatus::VerifiedIrreducible {
            uncertified_indices.push(idx);
        }
        cubes.push(cube);
    }

    let exact_zero_query = is_cond_sigma
        && has_unbounded_scope
        && !cond.truncated
        && all_cond_verified
        && all_mapped_cleanly
        && uncertified_indices.is_empty();

    let all_sources_certified_minimal = cond.global_minimality_certified && all_cond_minimal;
    let minimality_cert = inherit_projected_minimality_cert(
        cond.minimality_cert.as_ref(),
        exact_zero_query,
        all_sources_certified_minimal,
    );
    let irredundancy_verified = minimality_cert
        .as_ref()
        .is_some_and(|cert| cert.irredundancy != MinimalityIrredundancyCert::Unverified);
    let global_minimality_certified =
        exact_zero_query && all_sources_certified_minimal && irredundancy_verified;

    for cube in &mut cubes {
        cube.semantically_minimal =
            cube.status == CubeStatus::VerifiedIrreducible && global_minimality_certified;
    }

    let result = AccessSummaryResult {
        env: cond.env.clone(),
        sigma_kind: if is_cond_sigma {
            SigmaKind::May
        } else {
            cond.sigma_kind
        },
        dimensions: static_dims.iter().map(|d| d.key.clone()).collect(),
        cubes,
        queries_used: 0,
        truncated: cond.truncated,
        global_minimality_certified,
        proof_scope: cond.proof_scope.clone(),
        single_parent_axioms: cond.single_parent_axioms.clone(),
        required_entity_attr_has_tests: cond.required_entity_attr_has_tests.clone(),
        minimality_cert,
    };

    ProjectionReport {
        result,
        exact_zero_query,
        uncertified_indices,
    }
}

fn inherit_projected_minimality_cert(
    source_cert: Option<&MinimalityCertificate>,
    exact_zero_query: bool,
    all_sources_certified_minimal: bool,
) -> Option<MinimalityCertificate> {
    if !exact_zero_query {
        return None;
    }
    let cert = source_cert?;
    match cert.mode {
        MinimalityMode::Domain => {
            let (irredundancy, also_domain_irredundant) = if !all_sources_certified_minimal {
                (MinimalityIrredundancyCert::Unverified, false)
            } else {
                match cert.irredundancy {
                    MinimalityIrredundancyCert::DomainUnionIrredundant => {
                        (MinimalityIrredundancyCert::DomainUnionIrredundant, true)
                    }
                    MinimalityIrredundancyCert::TargetCoverIrredundant => (
                        MinimalityIrredundancyCert::TargetCoverIrredundant,
                        cert.also_domain_irredundant,
                    ),
                    MinimalityIrredundancyCert::Unverified => {
                        (MinimalityIrredundancyCert::Unverified, false)
                    }
                }
            };
            Some(MinimalityCertificate {
                mode: MinimalityMode::Domain,
                deletion_guarantee: cert.deletion_guarantee,
                irredundancy,
                also_domain_irredundant,
            })
        }
        MinimalityMode::TargetAllow => {
            let deletion_guarantee = match cert.deletion_guarantee {
                MinimalityDeletionGuarantee::TargetCoveragePreserved
                | MinimalityDeletionGuarantee::DomainUnionPreserved => {
                    MinimalityDeletionGuarantee::TargetCoveragePreserved
                }
                MinimalityDeletionGuarantee::None => MinimalityDeletionGuarantee::None,
            };
            let (irredundancy, also_domain_irredundant) = if !all_sources_certified_minimal {
                (MinimalityIrredundancyCert::Unverified, false)
            } else {
                match cert.irredundancy {
                    MinimalityIrredundancyCert::TargetCoverIrredundant => (
                        MinimalityIrredundancyCert::TargetCoverIrredundant,
                        cert.also_domain_irredundant,
                    ),
                    MinimalityIrredundancyCert::DomainUnionIrredundant
                    | MinimalityIrredundancyCert::Unverified => {
                        (MinimalityIrredundancyCert::Unverified, false)
                    }
                }
            };
            Some(MinimalityCertificate {
                mode: MinimalityMode::TargetAllow,
                deletion_guarantee,
                irredundancy,
                also_domain_irredundant,
            })
        }
    }
}

fn is_valid_static_lattice(dim: &TemporalLattice) -> bool {
    if dim.family == AxisFamily::Temporal
        || matches!(
            dim.kind,
            TemporalLatticeKind::WindowChain | TemporalLatticeKind::ShannonBranch
        )
        || dim.nodes.is_empty()
    {
        return false;
    }
    if dim.nodes[0].id != 0
        || dim.nodes[0].parent.is_some()
        || dim
            .compiled_terms
            .first()
            .and_then(Option::as_ref)
            .is_some()
        || (dim.nodes.len() > 1 && dim.compiled_terms.len() != dim.nodes.len())
    {
        return false;
    }

    let mut seen_exprs = BTreeSet::new();
    for (idx, node) in dim.nodes.iter().enumerate() {
        if node.id != idx {
            return false;
        }
        if dim.kind == TemporalLatticeKind::BooleanAtom && node.children.len() > 1 {
            return false;
        }
        let mut seen_children = BTreeSet::new();
        for &child in &node.children {
            if child == 0
                || child >= dim.nodes.len()
                || !seen_children.insert(child)
                || dim.nodes[child].parent != Some(idx)
            {
                return false;
            }
        }
        if node.children.len() > 1 {
            let mut sibling_terms: BTreeSet<&Term> = BTreeSet::new();
            for &child in &node.children {
                let Some(compiled) = dim.compiled_terms.get(child).and_then(Option::as_ref) else {
                    return false;
                };
                if compiled.node_id != child {
                    return false;
                }
                let term = &compiled.cedar_or_temporal_term;
                if *term == Term::from(false) {
                    continue;
                }
                if *term == Term::from(true) || !sibling_terms.insert(term) {
                    return false;
                }
            }
        }
        if idx > 0 {
            let Some(compiled) = dim.compiled_terms.get(idx).and_then(Option::as_ref) else {
                return false;
            };
            if compiled.node_id != idx {
                return false;
            }
            let Some(parent) = node.parent else {
                return false;
            };
            if parent >= dim.nodes.len()
                || parent == idx
                || !dim.nodes[parent].children.contains(&idx)
            {
                return false;
            }
            if let Some(expr) = node.cedar_expr.as_deref()
                && !seen_exprs.insert(expr)
            {
                return false;
            }
            let mut cur = idx;
            let mut reached_root = false;
            for _ in 0..dim.nodes.len() {
                let Some(next_parent) = dim.nodes[cur].parent else {
                    break;
                };
                if next_parent == 0 {
                    reached_root = true;
                    break;
                }
                if next_parent >= dim.nodes.len() {
                    break;
                }
                cur = next_parent;
            }
            if !reached_root {
                return false;
            }
        }
    }
    true
}

struct ResolvedStaticCube {
    coords: Vec<usize>,
    static_predicates: BTreeMap<String, String>,
    static_cedar_exprs: BTreeMap<String, String>,
    mapped_cleanly: bool,
}

fn resolve_cube_static_coords(
    cube: &SummaryCube,
    env_action: &str,
    static_dims: &[TemporalLattice],
    valid_dim_flags: &[bool],
    static_key_set: &BTreeSet<&str>,
    cond_dim_set: &BTreeSet<&str>,
) -> ResolvedStaticCube {
    let mut coords = vec![0usize; static_dims.len()];
    let mut out_preds = BTreeMap::new();
    let mut out_exprs = BTreeMap::new();
    let mut mapped_cleanly = true;

    // Detect any non-TOP predicates or Cedar expressions absent from `static_dims` or `cond.dimensions`
    // (including when `cond.dimensions` is empty).
    for (key, val) in &cube.static_predicates {
        if key == "action" {
            if val != TOP_LABEL && val != env_action {
                mapped_cleanly = false;
            }
            continue;
        }
        if val == TOP_LABEL {
            continue;
        }
        if !static_key_set.contains(key.as_str()) || !cond_dim_set.contains(key.as_str()) {
            mapped_cleanly = false;
        }
    }
    for (key, val) in &cube.static_cedar_exprs {
        if key == "action" || val == TOP_LABEL {
            continue;
        }
        if !static_key_set.contains(key.as_str()) || !cond_dim_set.contains(key.as_str()) {
            mapped_cleanly = false;
        }
    }
    for (key, val) in &cube.temporal_predicates {
        if val == TOP_LABEL {
            continue;
        }
        if !cond_dim_set.contains(key.as_str()) {
            mapped_cleanly = false;
        }
    }

    for (dim_idx, dim) in static_dims.iter().enumerate() {
        if !valid_dim_flags.get(dim_idx).copied().unwrap_or(false) {
            coords[dim_idx] = 0;
            mapped_cleanly = false;
            continue;
        }

        let raw_label = cube.static_predicates.get(&dim.key).map(String::as_str);
        let raw_expr = cube.static_cedar_exprs.get(&dim.key).map(String::as_str);
        let pred_label = raw_label.filter(|v| *v != TOP_LABEL);
        let pred_expr = raw_expr.filter(|v| *v != TOP_LABEL);

        if (raw_label == Some(TOP_LABEL) && pred_expr.is_some())
            || (raw_expr == Some(TOP_LABEL) && pred_label.is_some())
        {
            coords[dim_idx] = 0;
            mapped_cleanly = false;
            continue;
        }

        if pred_label.is_none() && pred_expr.is_none() {
            coords[dim_idx] = 0;
            continue;
        }

        if let Some(node_idx) = match_static_node(dim, pred_label, pred_expr) {
            coords[dim_idx] = node_idx;
            if node_idx != 0 {
                let node = &dim.nodes[node_idx];
                out_preds.insert(dim.key.clone(), node.label.clone());
                if dim.key != "action"
                    && let Some(expr) = &node.cedar_expr
                {
                    out_exprs.insert(dim.key.clone(), expr.clone());
                }
            }
        } else if dim.key == "action"
            && pred_label == Some(env_action)
            && pred_expr.is_none()
            && dim.nodes.len() <= 1
        {
            coords[dim_idx] = 0;
        } else {
            // Safe over-approximation: widen unmapped coordinate to TOP (0) and drop its predicate.
            coords[dim_idx] = 0;
            mapped_cleanly = false;
        }
    }

    ResolvedStaticCube {
        coords,
        static_predicates: out_preds,
        static_cedar_exprs: out_exprs,
        mapped_cleanly,
    }
}

fn match_static_node(
    dim: &TemporalLattice,
    pred_label: Option<&str>,
    pred_expr: Option<&str>,
) -> Option<usize> {
    if dim.key == "action" {
        if let Some(expr) = pred_expr {
            let matches: Vec<(usize, &super::types::LatticeNode)> = dim
                .nodes
                .iter()
                .enumerate()
                .skip(1)
                .filter(|(_, node)| node.cedar_expr.as_deref() == Some(expr))
                .collect();
            let &[(idx, node)] = matches.as_slice() else {
                return None;
            };
            if let Some(lbl) = pred_label
                && node.label != lbl
            {
                return None;
            }
            return Some(idx);
        }
        let lbl = pred_label?;
        let matches: Vec<usize> = dim
            .nodes
            .iter()
            .enumerate()
            .skip(1)
            .filter(|(_, node)| {
                node.cedar_expr.as_deref() == Some(lbl)
                    || (node.cedar_expr.is_none() && node.label == lbl)
            })
            .map(|(idx, _)| idx)
            .collect();
        return match matches.as_slice() {
            &[idx] => Some(idx),
            _ => None,
        };
    }

    // For all non-action static dimensions, require a unique exact canonical `cedar_expr` match
    // (never fall back to ambiguous short `pred_label`).
    let expr = pred_expr?;
    let matches: Vec<(usize, &super::types::LatticeNode)> = dim
        .nodes
        .iter()
        .enumerate()
        .skip(1)
        .filter(|(_, node)| node.cedar_expr.as_deref() == Some(expr))
        .collect();
    let &[(idx, node)] = matches.as_slice() else {
        return None;
    };
    if let Some(lbl) = pred_label
        && node.label != lbl
    {
        return None;
    }
    Some(idx)
}

// ---------------------------------------------------------------------------
// 4. Deepest-containing projection p(x), ancestor lifting, and dual-mode Excl
// ---------------------------------------------------------------------------

/// Walks down `dim` from root `0` (`TOP`) along `idom(cur)`, selecting the unique matching child
/// until no direct child holds. On a well-formed [`TemporalLattice`] with pairwise-disjoint
/// siblings this identifies the unique deepest node `p_i(x)`. If two or more direct siblings
/// simultaneously hold (non-disjoint tree), descent stops conservatively at `cur`.
pub fn deepest_node_in_dim(dim: &TemporalLattice, holds: &dyn Fn(usize) -> bool) -> usize {
    let mut cur = 0usize;
    for _ in 0..dim.nodes.len() {
        let mut matched: Option<usize> = None;
        let mut ambiguous = false;
        for &child in dim.idom(cur) {
            if child < dim.nodes.len() && child != cur && holds(child) {
                if matched.is_some() {
                    ambiguous = true;
                    break;
                }
                matched = Some(child);
            }
        }
        if ambiguous {
            break;
        }
        match matched {
            Some(child) => cur = child,
            None => break,
        }
    }
    cur
}

/// Computes `p(x) = (p_0(x), ..., p_{D-1}(x))` across all lattice dimensions, satisfying
/// `x |= R_{p(x)}`.
pub fn compute_deepest_coords(
    dims: &[TemporalLattice],
    node_holds: &dyn Fn(usize, usize) -> bool,
) -> Vec<usize> {
    dims.iter()
        .enumerate()
        .map(|(dim_idx, dim)| deepest_node_in_dim(dim, &|node_id| node_holds(dim_idx, node_id)))
        .collect()
}

/// Enumerates all 1-step single-axis parent lifts of `current` that remain `<= ceiling` in the
/// product tree order (used for greedy witness lifting inside `[p(w), c]`).
pub fn ancestor_lift_candidates(
    dims: &[TemporalLattice],
    current: &[usize],
    ceiling: &[usize],
) -> Vec<Vec<usize>> {
    if current.len() != dims.len()
        || ceiling.len() != dims.len()
        || !cube_refines(dims, current, ceiling)
    {
        return Vec::new();
    }

    let mut candidates = Vec::new();
    for (k, dim) in dims.iter().enumerate() {
        let cur_node = current[k];
        let ceil_node = ceiling[k];
        if cur_node == 0 || cur_node == ceil_node {
            continue;
        }
        let Some(parent) = dim.nodes.get(cur_node).and_then(|n| n.parent) else {
            continue;
        };
        if parent != cur_node && parent < dim.nodes.len() && dim.refines(parent, ceil_node) {
            let mut lifted = current.to_vec();
            lifted[k] = parent;
            candidates.push(lifted);
        }
    }
    candidates
}

/// Constructs the exact M2 cube-exclusivity formula for `active[target_idx]`:
/// - [`MinimalityMode::Domain`]: `Excl_Omega(c, Sigma) = chi_c /\ /\_{d != c} !chi_d`
/// - [`MinimalityMode::TargetAllow`]: `Excl_T(c, Sigma) = Allow /\ chi_c /\ /\_{d != c} !chi_d`
///   (passing `allow_term = None` treats `Allow` as `true`).
pub fn compute_dual_mode_cube_exclusivity_term(
    dims: &[TemporalLattice],
    active: &[Vec<usize>],
    target_idx: usize,
    allow_term: Option<&Term>,
    mode: MinimalityMode,
) -> Term {
    let Some(target_coords) = active.get(target_idx) else {
        return Term::from(false);
    };

    let chi_c = cube_chi_term(dims, target_coords);
    let mut excl = match (mode, allow_term) {
        (MinimalityMode::TargetAllow, Some(allow)) => conjoin_terms(allow.clone(), chi_c),
        (MinimalityMode::Domain, _) | (MinimalityMode::TargetAllow, None) => chi_c,
    };
    if excl == Term::from(false) {
        return excl;
    }

    for (j, other) in active.iter().enumerate() {
        if j == target_idx {
            continue;
        }
        let chi_d = cube_chi_term(dims, other);
        let neg_d = negate_term(chi_d);
        excl = conjoin_terms(excl, neg_d);
        if excl == Term::from(false) {
            break;
        }
    }
    excl
}

fn cube_chi_term(dims: &[TemporalLattice], coords: &[usize]) -> Term {
    let mut acc = Term::from(true);
    for (dim, &node_id) in dims.iter().zip(coords.iter()) {
        if let Some(compiled) = dim.compiled_terms.get(node_id).and_then(Option::as_ref) {
            acc = conjoin_terms(acc, compiled.cedar_or_temporal_term.clone());
            if acc == Term::from(false) {
                break;
            }
        }
    }
    acc
}

fn conjoin_terms(a: Term, b: Term) -> Term {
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

fn negate_term(term: Term) -> Term {
    if term == Term::from(true) {
        Term::from(false)
    } else if term == Term::from(false) {
        Term::from(true)
    } else {
        term_factory::not(term)
    }
}

#[cfg(test)]
mod tests {
    use cedar_policy_symcc::term::TermVar;
    use cedar_policy_symcc::term_type::TermType;
    use dogwood_symcc::{DeploymentSchedule, RequestEnvSummary, SideReplayVerdict, TraceWitness};

    fn unbounded_test_scope() -> ProofScope {
        ProofScope::from_config(
            &dogwood_symcc::AnalysisConfig::default(),
            dogwood_symcc::ProviderModelTier::None,
            dogwood_symcc::TierLevel::Tier2ExactDecidable,
        )
    }

    fn verified_allow_witness() -> TraceWitness {
        TraceWitness {
            status: WitnessStatus::VerifiedReplay,
            schedule: DeploymentSchedule::ColdStart,
            events: Vec::new(),
            entities: Vec::new(),
            provider_observations: BTreeMap::new(),
            verdicts: vec![SideReplayVerdict {
                label: "single".to_string(),
                ingested_mask: Vec::new(),
                decision: DecisionKind::Allow,
                determining_rules: Vec::new(),
                errors: Vec::new(),
            }],
        }
    }

    use super::super::types::{CompiledPredicateTerm, DimPriority, LatticeNode};
    use super::*;

    fn bool_var(name: &str) -> Term {
        Term::Var(TermVar {
            id: name.into(),
            ty: TermType::Bool,
        })
    }

    fn make_chain_dim(key: &str, family: AxisFamily) -> TemporalLattice {
        // 0 (TOP) -> 1 (outer) -> 2 (mid) -> 3 (inner)
        let nodes = vec![
            LatticeNode {
                id: 0,
                label: TOP_LABEL.to_string(),
                cedar_expr: None,
                parent: None,
                children: vec![1],
            },
            LatticeNode {
                id: 1,
                label: "outer".to_string(),
                cedar_expr: Some(format!("{key} == \"outer\"")),
                parent: Some(0),
                children: vec![2],
            },
            LatticeNode {
                id: 2,
                label: "mid".to_string(),
                cedar_expr: Some(format!("{key} == \"mid\"")),
                parent: Some(1),
                children: vec![3],
            },
            LatticeNode {
                id: 3,
                label: "inner".to_string(),
                cedar_expr: Some(format!("{key} == \"inner\"")),
                parent: Some(2),
                children: vec![],
            },
        ];
        let compiled_terms = vec![
            None,
            Some(CompiledPredicateTerm::new(1, bool_var(&format!("{key}_1")))),
            Some(CompiledPredicateTerm::new(2, bool_var(&format!("{key}_2")))),
            Some(CompiledPredicateTerm::new(3, bool_var(&format!("{key}_3")))),
        ];
        TemporalLattice {
            key: key.to_string(),
            family,
            kind: TemporalLatticeKind::CidrTree,
            priority: DimPriority::High,
            nodes,
            compiled_terms,
        }
    }

    fn sample_env() -> RequestEnvSummary {
        RequestEnvSummary {
            principal: "Demo::Agent".to_string(),
            action: "Demo::Action::\"Read\"".to_string(),
            resource: "Demo::Doc".to_string(),
        }
    }

    #[test]
    fn minimality_certificate_distinguishes_deletion_and_irredundancy() {
        let target_cert =
            MinimalityCertificate::from_outcome(MinimalityMode::TargetAllow, true, true);
        assert_eq!(target_cert.mode, MinimalityMode::TargetAllow);
        assert_eq!(
            target_cert.deletion_guarantee,
            MinimalityDeletionGuarantee::TargetCoveragePreserved
        );
        assert_eq!(
            target_cert.irredundancy,
            MinimalityIrredundancyCert::TargetCoverIrredundant
        );
        assert!(target_cert.also_domain_irredundant);

        let domain_cert = MinimalityCertificate::from_outcome(MinimalityMode::Domain, true, false);
        assert_eq!(
            domain_cert.deletion_guarantee,
            MinimalityDeletionGuarantee::DomainUnionPreserved
        );
        assert_eq!(
            domain_cert.irredundancy,
            MinimalityIrredundancyCert::Unverified
        );
        assert!(!domain_cert.also_domain_irredundant);
    }

    #[test]
    fn core_guided_refine_handles_empty_subset_and_fallback() {
        let d0 = make_chain_dim("p", AxisFamily::Principal);
        let d1 = make_chain_dim("r", AxisFamily::Resource);
        let dims = [d0, d1];

        // d0 at root (active), d1 at leaf 3 (inactive).
        let assumptions = build_dim_exclusion_assumptions(&dims, &[0, 3], "ref");
        assert_eq!(assumptions.len(), 1);
        assert_eq!(assumptions[0].0, 0);
        assert_eq!(assumptions[0].1, "ref_dim_0");

        let pairs = [
            (0, "ref_dim_0".to_string()),
            (2, "ref_dim_2".to_string()),
            (4, "ref_dim_4".to_string()),
        ];
        assert_eq!(
            select_refine_dims_from_core(&UnsatCoreStatus::ConfirmedEmpty, &pairs),
            RefineDecision::PruneSubtree
        );
        assert_eq!(
            select_refine_dims_from_core(
                &UnsatCoreStatus::Assumptions(vec![
                    "ref_dim_4".to_string(),
                    "ref_dim_0".to_string(),
                    "ref_dim_4".to_string(),
                ]),
                &pairs,
            ),
            RefineDecision::Dims(vec![0, 4])
        );
        assert_eq!(
            select_refine_dims_from_core(
                &UnsatCoreStatus::Assumptions(vec!["ref_dim_0".to_string(), "bogus".to_string()]),
                &pairs,
            ),
            RefineDecision::AllActiveDims
        );
        assert_eq!(
            select_refine_dims_from_core(&UnsatCoreStatus::Assumptions(Vec::new()), &pairs),
            RefineDecision::AllActiveDims
        );
        assert_eq!(
            select_refine_dims_from_core(
                &UnsatCoreStatus::Unavailable {
                    reason: "parse error".to_string(),
                },
                &pairs,
            ),
            RefineDecision::AllActiveDims
        );
    }

    #[test]
    fn project_cond_to_may_exact_and_partial_modes() {
        let static_dims = [
            make_chain_dim("principal", AxisFamily::Principal),
            make_chain_dim("resource", AxisFamily::Resource),
        ];
        let env = sample_env();

        let make_cube = |p: Option<&str>, r: Option<&str>, t: &str, status: CubeStatus| {
            let mut static_predicates = BTreeMap::new();
            static_predicates.insert("action".to_string(), env.action.clone());
            let mut static_cedar_exprs = BTreeMap::new();
            if let Some(pv) = p {
                static_predicates.insert("principal".to_string(), pv.to_string());
                static_cedar_exprs
                    .insert("principal".to_string(), format!("principal == \"{pv}\""));
            }
            if let Some(rv) = r {
                static_predicates.insert("resource".to_string(), rv.to_string());
                static_cedar_exprs.insert("resource".to_string(), format!("resource == \"{rv}\""));
            }
            let mut temporal_predicates = BTreeMap::new();
            temporal_predicates.insert("t0".to_string(), t.to_string());
            let witnesses = if status == CubeStatus::VerifiedIrreducible {
                vec![verified_allow_witness()]
            } else {
                Vec::new()
            };
            SummaryCube {
                static_predicates,
                static_cedar_exprs,
                temporal_predicates,
                status,
                semantically_minimal: status == CubeStatus::VerifiedIrreducible,
                witnesses,
                note: None,
            }
        };

        // Exact case: (outer, TOP | w1) subsumes (inner, mid | w2) after stripping temporal predicates.
        let cond_exact = AccessSummaryResult {
            env: env.clone(),
            sigma_kind: SigmaKind::Cond,
            dimensions: vec![
                "principal".to_string(),
                "resource".to_string(),
                "t0".to_string(),
            ],
            cubes: vec![
                make_cube(
                    Some("outer"),
                    None,
                    "within 1h",
                    CubeStatus::VerifiedIrreducible,
                ),
                make_cube(
                    Some("inner"),
                    Some("mid"),
                    "within 5m",
                    CubeStatus::VerifiedIrreducible,
                ),
            ],
            queries_used: 9,
            truncated: false,
            global_minimality_certified: true,
            proof_scope: Some(unbounded_test_scope()),
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: Some(MinimalityCertificate::from_outcome(
                MinimalityMode::Domain,
                true,
                true,
            )),
        };
        let report = project_cond_to_may(&cond_exact, &static_dims);
        assert!(report.exact_zero_query);
        assert!(report.uncertified_indices.is_empty());
        assert_eq!(report.result.sigma_kind, SigmaKind::May);
        assert_eq!(report.result.queries_used, 0);
        assert!(report.result.global_minimality_certified);
        assert_eq!(report.result.cubes.len(), 1);
        assert!(report.result.cubes[0].temporal_predicates.is_empty());
        assert_eq!(
            report.result.cubes[0].status,
            CubeStatus::VerifiedIrreducible
        );
        assert!(report.result.cubes[0].semantically_minimal);

        // Mixed case: coarser May absorbs finer VerifiedIrreducible without upgrading status.
        let cond_mixed = AccessSummaryResult {
            cubes: vec![
                make_cube(Some("outer"), None, "within 1h", CubeStatus::May),
                make_cube(
                    Some("inner"),
                    Some("mid"),
                    "within 5m",
                    CubeStatus::VerifiedIrreducible,
                ),
            ],
            global_minimality_certified: false,
            ..cond_exact
        };
        let mixed_report = project_cond_to_may(&cond_mixed, &static_dims);
        assert!(!mixed_report.exact_zero_query);
        assert!(!mixed_report.result.global_minimality_certified);
        assert_eq!(mixed_report.uncertified_indices, vec![0]);
        assert_eq!(mixed_report.result.cubes.len(), 1);
        assert_eq!(mixed_report.result.cubes[0].status, CubeStatus::May);
        assert!(!mixed_report.result.cubes[0].semantically_minimal);

        // Unmapped static predicate widens safely to TOP and downgrades VerifiedIrreducible to May.
        let cond_unmapped = AccessSummaryResult {
            cubes: vec![make_cube(
                Some("unknown_node"),
                None,
                "within 1h",
                CubeStatus::VerifiedIrreducible,
            )],
            ..cond_mixed
        };
        let unmapped_report = project_cond_to_may(&cond_unmapped, &static_dims);
        assert!(!unmapped_report.exact_zero_query);
        assert!(!unmapped_report.result.global_minimality_certified);
        assert_eq!(unmapped_report.uncertified_indices, vec![0]);
        assert_eq!(unmapped_report.result.cubes[0].status, CubeStatus::May);
        assert!(
            !unmapped_report.result.cubes[0]
                .static_predicates
                .contains_key("principal")
        );

        // Non-Cond input (e.g. Sigma_zero) is rejected as non-exact even when cubes carry witnesses.
        let non_cond = AccessSummaryResult {
            sigma_kind: SigmaKind::Zero,
            cubes: vec![make_cube(
                Some("outer"),
                None,
                "within 1h",
                CubeStatus::VerifiedIrreducible,
            )],
            ..cond_unmapped.clone()
        };
        let non_cond_report = project_cond_to_may(&non_cond, &static_dims);
        assert!(!non_cond_report.exact_zero_query);
        assert_eq!(non_cond_report.uncertified_indices, vec![0]);
        assert_eq!(non_cond_report.result.cubes[0].status, CubeStatus::May);

        // Witnessless VerifiedIrreducible cube is downgraded to May and rejected as non-exact.
        let mut no_witness_cube = make_cube(
            Some("outer"),
            None,
            "within 1h",
            CubeStatus::VerifiedIrreducible,
        );
        no_witness_cube.witnesses.clear();
        let no_witness_cond = AccessSummaryResult {
            sigma_kind: SigmaKind::Cond,
            cubes: vec![no_witness_cube],
            ..cond_unmapped.clone()
        };
        let no_witness_report = project_cond_to_may(&no_witness_cond, &static_dims);
        assert!(!no_witness_report.exact_zero_query);
        assert_eq!(no_witness_report.uncertified_indices, vec![0]);
        assert_eq!(no_witness_report.result.cubes[0].status, CubeStatus::May);

        // Empty `cond.dimensions` rejects non-empty `static_dims` and cubes with predicates.
        let empty_dims_cond = AccessSummaryResult {
            sigma_kind: SigmaKind::Cond,
            dimensions: Vec::new(),
            cubes: vec![make_cube(
                Some("outer"),
                None,
                "within 1h",
                CubeStatus::VerifiedIrreducible,
            )],
            ..cond_unmapped.clone()
        };
        assert!(!project_cond_to_may(&empty_dims_cond, &static_dims).exact_zero_query);
        assert!(!project_cond_to_may(&empty_dims_cond, &[]).exact_zero_query);

        // Short `pred_label` without canonical `static_cedar_exprs` is not matched ambiguously.
        let mut short_label_only = make_cube(
            Some("outer"),
            None,
            "within 1h",
            CubeStatus::VerifiedIrreducible,
        );
        short_label_only.static_cedar_exprs.clear();
        let short_label_cond = AccessSummaryResult {
            sigma_kind: SigmaKind::Cond,
            cubes: vec![short_label_only],
            ..cond_unmapped
        };
        let short_report = project_cond_to_may(&short_label_cond, &static_dims);
        assert!(!short_report.exact_zero_query);
        assert_eq!(short_report.result.cubes[0].status, CubeStatus::May);
    }

    #[test]
    fn deepest_projection_lifting_and_dual_mode_exclusivity() {
        let dims = [
            make_chain_dim("p", AxisFamily::Principal),
            make_chain_dim("r", AxisFamily::Resource),
        ];

        let coords = compute_deepest_coords(&dims, &|dim_idx, node_id| match dim_idx {
            0 => node_id <= 2,
            1 => node_id == 1,
            _ => false,
        });
        assert_eq!(coords, vec![2, 1]);

        let lifts = ancestor_lift_candidates(&dims, &[3, 2], &[1, 2]);
        assert_eq!(lifts, vec![vec![2, 2]]);

        let both_lifts = ancestor_lift_candidates(&dims, &[3, 2], &[0, 0]);
        assert_eq!(both_lifts, vec![vec![2, 2], vec![3, 1]]);

        assert!(ancestor_lift_candidates(&dims, &[1, 1], &[2, 2]).is_empty());

        let allow = bool_var("allow");
        let active = [vec![1, 0], vec![0, 1]];
        let excl_domain = compute_dual_mode_cube_exclusivity_term(
            &dims,
            &active,
            0,
            Some(&allow),
            MinimalityMode::Domain,
        );
        let excl_target = compute_dual_mode_cube_exclusivity_term(
            &dims,
            &active,
            0,
            Some(&allow),
            MinimalityMode::TargetAllow,
        );
        assert_ne!(excl_domain, excl_target);
        assert_eq!(
            excl_domain,
            term_factory::and(bool_var("p_1"), term_factory::not(bool_var("r_1")))
        );
        assert_eq!(
            excl_target,
            term_factory::and(
                term_factory::and(allow, bool_var("p_1")),
                term_factory::not(bool_var("r_1")),
            )
        );

        // Non-disjoint sibling guard: stop conservatively at common ancestor when two siblings hold.
        let branching = TemporalLattice {
            key: "g".to_string(),
            family: AxisFamily::Principal,
            kind: TemporalLatticeKind::StaticTree,
            priority: DimPriority::High,
            nodes: vec![
                LatticeNode {
                    id: 0,
                    label: TOP_LABEL.to_string(),
                    cedar_expr: None,
                    parent: None,
                    children: vec![1, 2],
                },
                LatticeNode {
                    id: 1,
                    label: "a".to_string(),
                    cedar_expr: Some("g == \"a\"".to_string()),
                    parent: Some(0),
                    children: vec![],
                },
                LatticeNode {
                    id: 2,
                    label: "b".to_string(),
                    cedar_expr: Some("g == \"b\"".to_string()),
                    parent: Some(0),
                    children: vec![],
                },
            ],
            compiled_terms: vec![
                None,
                Some(CompiledPredicateTerm::new(1, bool_var("g_1"))),
                Some(CompiledPredicateTerm::new(2, bool_var("g_2"))),
            ],
        };
        assert_eq!(deepest_node_in_dim(&branching, &|id| id == 1 || id == 2), 0);
        assert_eq!(deepest_node_in_dim(&branching, &|id| id == 2), 2);
    }

    #[test]
    fn m6_project_cond_to_may_inherits_cert_without_upgrading_target_allow() {
        let static_dims = [make_chain_dim("principal", AxisFamily::Principal)];
        let env = sample_env();
        let mut static_predicates = BTreeMap::new();
        static_predicates.insert("action".to_string(), env.action.clone());
        static_predicates.insert("principal".to_string(), "outer".to_string());
        let mut static_cedar_exprs = BTreeMap::new();
        static_cedar_exprs.insert(
            "principal".to_string(),
            "principal == \"outer\"".to_string(),
        );
        let cube = SummaryCube {
            static_predicates,
            static_cedar_exprs,
            temporal_predicates: BTreeMap::from([("t0".to_string(), "within 1h".to_string())]),
            status: CubeStatus::VerifiedIrreducible,
            semantically_minimal: true,
            witnesses: vec![verified_allow_witness()],
            note: None,
        };
        let base_cond = AccessSummaryResult {
            env,
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal".to_string(), "t0".to_string()],
            cubes: vec![cube],
            queries_used: 3,
            truncated: false,
            global_minimality_certified: true,
            proof_scope: Some(unbounded_test_scope()),
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: None,
        };

        // 1. TargetAllow certificate must never be upgraded to Domain / DomainUnionPreserved.
        let target_cert =
            MinimalityCertificate::from_outcome(MinimalityMode::TargetAllow, true, true);
        let target_proj = project_cond_to_may(
            &AccessSummaryResult {
                minimality_cert: Some(target_cert.clone()),
                ..base_cond.clone()
            },
            &static_dims,
        );
        assert!(target_proj.exact_zero_query);
        assert!(target_proj.result.global_minimality_certified);
        assert_eq!(target_proj.result.minimality_cert, Some(target_cert));

        // 2. Valid Domain certificate is preserved intact.
        let domain_cert = MinimalityCertificate::from_outcome(MinimalityMode::Domain, true, true);
        let domain_proj = project_cond_to_may(
            &AccessSummaryResult {
                minimality_cert: Some(domain_cert.clone()),
                ..base_cond.clone()
            },
            &static_dims,
        );
        assert!(domain_proj.exact_zero_query);
        assert!(domain_proj.result.global_minimality_certified);
        assert_eq!(domain_proj.result.minimality_cert, Some(domain_cert));

        // 3. Domain cert without deletion guarantee stays `None` (never upgraded).
        let no_del_cert = MinimalityCertificate::from_outcome(MinimalityMode::Domain, false, true);
        let no_del_proj = project_cond_to_may(
            &AccessSummaryResult {
                minimality_cert: Some(no_del_cert.clone()),
                ..base_cond.clone()
            },
            &static_dims,
        );
        assert_eq!(no_del_proj.result.minimality_cert, Some(no_del_cert));

        // 4. Unverified irredundancy stays unverified and keeps global_minimality_certified false.
        let unverified_cert =
            MinimalityCertificate::from_outcome(MinimalityMode::TargetAllow, true, false);
        let unverified_proj = project_cond_to_may(
            &AccessSummaryResult {
                minimality_cert: Some(unverified_cert.clone()),
                ..base_cond.clone()
            },
            &static_dims,
        );
        assert!(!unverified_proj.result.global_minimality_certified);
        assert_eq!(
            unverified_proj.result.minimality_cert,
            Some(unverified_cert)
        );

        // 5. Absent certificate stays `None` (never fabricated as DomainUnionPreserved).
        let none_proj = project_cond_to_may(&base_cond, &static_dims);
        assert!(none_proj.exact_zero_query);
        assert_eq!(none_proj.result.minimality_cert, None);

        // 6. Custom static lattice with duplicate compiled terms across direct siblings is rejected.
        let dup_siblings = TemporalLattice {
            key: "principal".to_string(),
            family: AxisFamily::Principal,
            kind: TemporalLatticeKind::StaticTree,
            priority: DimPriority::High,
            nodes: vec![
                LatticeNode {
                    id: 0,
                    label: TOP_LABEL.to_string(),
                    cedar_expr: None,
                    parent: None,
                    children: vec![1, 2],
                },
                LatticeNode {
                    id: 1,
                    label: "outer".to_string(),
                    cedar_expr: Some("principal == \"outer\"".to_string()),
                    parent: Some(0),
                    children: Vec::new(),
                },
                LatticeNode {
                    id: 2,
                    label: "alias".to_string(),
                    cedar_expr: Some("(principal == \"outer\")".to_string()),
                    parent: Some(0),
                    children: Vec::new(),
                },
            ],
            compiled_terms: vec![
                None,
                Some(CompiledPredicateTerm::new(1, bool_var("same_atom"))),
                Some(CompiledPredicateTerm::new(2, bool_var("same_atom"))),
            ],
        };
        let dup_proj = project_cond_to_may(&base_cond, &[dup_siblings]);
        assert!(!dup_proj.exact_zero_query);
        assert_eq!(dup_proj.result.minimality_cert, None);
    }

    #[test]
    fn r2_m6_project_cond_to_may_does_not_overstamp_unverified_or_missing_cert() {
        let static_dims = [make_chain_dim("principal", AxisFamily::Principal)];
        let env = sample_env();
        let make_verified_cube = |minimal: bool, t_label: &str| SummaryCube {
            static_predicates: BTreeMap::from([
                ("action".to_string(), env.action.clone()),
                ("principal".to_string(), "outer".to_string()),
            ]),
            static_cedar_exprs: BTreeMap::from([(
                "principal".to_string(),
                "principal == \"outer\"".to_string(),
            )]),
            temporal_predicates: BTreeMap::from([("t0".to_string(), t_label.to_string())]),
            status: CubeStatus::VerifiedIrreducible,
            semantically_minimal: minimal,
            witnesses: vec![verified_allow_witness()],
            note: None,
        };

        // 1. Unverified irredundancy keeps both `global_minimality_certified` and `semantically_minimal` false.
        let unverified_cert =
            MinimalityCertificate::from_outcome(MinimalityMode::Domain, true, false);
        let unverified_cond = AccessSummaryResult {
            env: env.clone(),
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal".to_string(), "t0".to_string()],
            cubes: vec![make_verified_cube(false, "within 1h")],
            queries_used: 2,
            truncated: false,
            global_minimality_certified: false,
            proof_scope: Some(unbounded_test_scope()),
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: Some(unverified_cert.clone()),
        };
        let unverified_proj = project_cond_to_may(&unverified_cond, &static_dims);
        assert!(unverified_proj.exact_zero_query);
        assert!(!unverified_proj.result.global_minimality_certified);
        assert!(!unverified_proj.result.cubes[0].semantically_minimal);
        assert_eq!(
            unverified_proj.result.minimality_cert,
            Some(unverified_cert)
        );

        // 2. Absent certificate with `global_minimality_certified = false` is never upgraded to true.
        let none_false_cond = AccessSummaryResult {
            cubes: vec![make_verified_cube(true, "within 1h")],
            global_minimality_certified: false,
            minimality_cert: None,
            ..unverified_cond.clone()
        };
        let none_false_proj = project_cond_to_may(&none_false_cond, &static_dims);
        assert!(none_false_proj.exact_zero_query);
        assert_eq!(none_false_proj.result.minimality_cert, None);
        assert!(!none_false_proj.result.global_minimality_certified);
        assert!(!none_false_proj.result.cubes[0].semantically_minimal);

        // 3. Absent certificate even with `global_minimality_certified = true` stays uncertified.
        let none_true_cond = AccessSummaryResult {
            global_minimality_certified: true,
            ..none_false_cond
        };
        let none_true_proj = project_cond_to_may(&none_true_cond, &static_dims);
        assert!(none_true_proj.exact_zero_query);
        assert_eq!(none_true_proj.result.minimality_cert, None);
        assert!(!none_true_proj.result.global_minimality_certified);
        assert!(!none_true_proj.result.cubes[0].semantically_minimal);

        // 4. Merged same-coordinate source cubes where one is non-minimal must keep projected cube non-minimal.
        let verified_cert = MinimalityCertificate::from_outcome(MinimalityMode::Domain, true, true);
        let mixed_min_cond = AccessSummaryResult {
            cubes: vec![
                make_verified_cube(true, "within 1h"),
                make_verified_cube(false, "within 5m"),
            ],
            global_minimality_certified: true,
            minimality_cert: Some(verified_cert.clone()),
            ..unverified_cond.clone()
        };
        let mixed_min_proj = project_cond_to_may(&mixed_min_cond, &static_dims);
        assert!(!mixed_min_proj.result.global_minimality_certified);
        assert!(!mixed_min_proj.result.cubes[0].semantically_minimal);
        assert_eq!(
            mixed_min_proj
                .result
                .minimality_cert
                .as_ref()
                .map(|c| c.irredundancy),
            Some(MinimalityIrredundancyCert::Unverified)
        );

        // 5. Custom static lattice with missing `compiled_terms` on siblings is rejected.
        let missing_terms_siblings = TemporalLattice {
            key: "principal".to_string(),
            family: AxisFamily::Principal,
            kind: TemporalLatticeKind::StaticTree,
            priority: DimPriority::High,
            nodes: vec![
                LatticeNode {
                    id: 0,
                    label: TOP_LABEL.to_string(),
                    cedar_expr: None,
                    parent: None,
                    children: vec![1, 2],
                },
                LatticeNode {
                    id: 1,
                    label: "outer".to_string(),
                    cedar_expr: Some("principal == \"outer\"".to_string()),
                    parent: Some(0),
                    children: Vec::new(),
                },
                LatticeNode {
                    id: 2,
                    label: "overlap".to_string(),
                    cedar_expr: Some("principal in Demo::Group::\"all\"".to_string()),
                    parent: Some(0),
                    children: Vec::new(),
                },
            ],
            compiled_terms: Vec::new(),
        };
        let valid_cond = AccessSummaryResult {
            cubes: vec![make_verified_cube(true, "within 1h")],
            global_minimality_certified: true,
            minimality_cert: Some(verified_cert),
            ..unverified_cond
        };
        let missing_proj = project_cond_to_may(&valid_cond, &[missing_terms_siblings]);
        assert!(!missing_proj.exact_zero_query);
        assert!(!missing_proj.result.global_minimality_certified);
        assert!(!missing_proj.result.cubes[0].semantically_minimal);
        assert_eq!(missing_proj.result.minimality_cert, None);
    }

    #[test]
    fn p0_2_project_cond_to_may_rejects_bounded_narrowed_contract_and_preserves_zero_kind() {
        use dogwood_symcc::{
            AnalysisConfig, BoundCertificate, ProviderModelTier, QueryDomain, TierLevel,
        };

        let static_dims = [make_chain_dim("principal", AxisFamily::Principal)];
        let env = sample_env();
        let mut static_predicates = BTreeMap::new();
        static_predicates.insert("action".to_string(), env.action.clone());
        static_predicates.insert("principal".to_string(), "outer".to_string());
        let mut static_cedar_exprs = BTreeMap::new();
        static_cedar_exprs.insert(
            "principal".to_string(),
            "principal == \"outer\"".to_string(),
        );
        let mut temporal_predicates = BTreeMap::new();
        temporal_predicates.insert("t0".to_string(), "within 1h".to_string());
        let cube = SummaryCube {
            static_predicates,
            static_cedar_exprs,
            temporal_predicates,
            status: CubeStatus::VerifiedIrreducible,
            semantically_minimal: true,
            witnesses: vec![verified_allow_witness()],
            note: None,
        };
        let base = AccessSummaryResult {
            env,
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal".to_string(), "t0".to_string()],
            cubes: vec![cube],
            queries_used: 3,
            truncated: false,
            global_minimality_certified: true,
            proof_scope: Some(unbounded_test_scope()),
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: Some(MinimalityCertificate::from_outcome(
                MinimalityMode::Domain,
                true,
                true,
            )),
        };

        let cfg = AnalysisConfig::default();
        let narrowed_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let bad_scopes = [
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(8)),
            ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            )
            .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 4 })),
            ProofScope::from_config(
                &narrowed_cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            ),
            ProofScope::from_config(
                &cfg,
                ProviderModelTier::ContractOverApprox,
                TierLevel::Tier2ExactDecidable,
            ),
        ];

        for scope in bad_scopes {
            let mut input = base.clone();
            input.proof_scope = Some(scope.clone());
            let proj = project_cond_to_may(&input, &static_dims);
            assert!(!proj.exact_zero_query);
            assert!(!proj.result.global_minimality_certified);
            assert_eq!(proj.result.minimality_cert, None);
            assert_eq!(proj.uncertified_indices, vec![0]);
            assert_eq!(proj.result.cubes[0].status, CubeStatus::May);
            assert!(!proj.result.cubes[0].semantically_minimal);
            assert_eq!(proj.result.proof_scope, Some(scope.clone()));

            // Empty-cube summary with non-global proof scope must also fail exact_zero_query.
            let mut empty_input = input;
            empty_input.cubes.clear();
            let empty_proj = project_cond_to_may(&empty_input, &static_dims);
            assert!(!empty_proj.exact_zero_query);
            assert!(!empty_proj.result.global_minimality_certified);
            assert_eq!(empty_proj.result.minimality_cert, None);
        }

        // Unbounded global proof scope succeeds with exact_zero_query.
        let mut good = base.clone();
        good.proof_scope = Some(ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        ));
        let good_proj = project_cond_to_may(&good, &static_dims);
        assert!(good_proj.exact_zero_query);
        assert!(good_proj.result.global_minimality_certified);
        assert_eq!(good_proj.result.sigma_kind, SigmaKind::May);

        // Non-Cond SigmaKind::Zero must not be relabeled to SigmaKind::May.
        let mut zero = base;
        zero.sigma_kind = SigmaKind::Zero;
        let zero_proj = project_cond_to_may(&zero, &static_dims);
        assert!(!zero_proj.exact_zero_query);
        assert_eq!(zero_proj.result.sigma_kind, SigmaKind::Zero);
        assert_eq!(zero_proj.result.cubes[0].status, CubeStatus::May);
    }

    #[test]
    fn r2_06_missing_proof_scope_is_not_certified_exact() {
        let static_dims = [make_chain_dim("principal", AxisFamily::Principal)];
        let env = sample_env();
        let cube = SummaryCube {
            static_predicates: BTreeMap::from([
                ("action".to_string(), env.action.clone()),
                ("principal".to_string(), "outer".to_string()),
            ]),
            static_cedar_exprs: BTreeMap::from([(
                "principal".to_string(),
                "principal == \"outer\"".to_string(),
            )]),
            temporal_predicates: BTreeMap::from([("t0".to_string(), "within 1h".to_string())]),
            status: CubeStatus::VerifiedIrreducible,
            semantically_minimal: true,
            witnesses: vec![verified_allow_witness()],
            note: None,
        };
        let has_tests = vec!["principal has level".to_string()];
        let cond_with_scope = AccessSummaryResult {
            env,
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal".to_string(), "t0".to_string()],
            cubes: vec![cube],
            queries_used: 2,
            truncated: false,
            global_minimality_certified: true,
            proof_scope: Some(unbounded_test_scope()),
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: has_tests.clone(),
            minimality_cert: Some(MinimalityCertificate::from_outcome(
                MinimalityMode::Domain,
                true,
                true,
            )),
        };
        let exact_report = project_cond_to_may(&cond_with_scope, &static_dims);
        assert!(exact_report.exact_zero_query);
        assert!(exact_report.result.global_minimality_certified);
        assert_eq!(
            exact_report.result.cubes[0].status,
            CubeStatus::VerifiedIrreducible
        );
        assert_eq!(
            exact_report.result.required_entity_attr_has_tests,
            has_tests
        );

        let cond_missing_scope = AccessSummaryResult {
            proof_scope: None,
            ..cond_with_scope
        };
        let report = project_cond_to_may(&cond_missing_scope, &static_dims);
        assert!(!report.exact_zero_query);
        assert!(!report.result.global_minimality_certified);
        assert_eq!(report.result.minimality_cert, None);
        assert_eq!(report.uncertified_indices, vec![0]);
        assert_eq!(report.result.cubes[0].status, CubeStatus::May);
        assert!(!report.result.cubes[0].semantically_minimal);
        assert_eq!(
            report.result.cubes[0].note.as_deref(),
            Some(MISSING_PROOF_SCOPE_PROJECTION_NOTE)
        );
        assert_eq!(report.result.required_entity_attr_has_tests, has_tests);
    }

    #[test]
    fn r2_14_empty_verdicts_witness_is_not_certified_allow() {
        let env = sample_env();
        let empty_verdict_witness = TraceWitness {
            status: WitnessStatus::VerifiedReplay,
            schedule: DeploymentSchedule::ColdStart,
            events: Vec::new(),
            entities: Vec::new(),
            provider_observations: BTreeMap::new(),
            verdicts: Vec::new(),
        };
        let top_cube = SummaryCube {
            static_predicates: BTreeMap::from([("action".to_string(), env.action.clone())]),
            static_cedar_exprs: BTreeMap::new(),
            temporal_predicates: BTreeMap::new(),
            status: CubeStatus::VerifiedIrreducible,
            semantically_minimal: true,
            witnesses: vec![empty_verdict_witness],
            note: None,
        };
        let cond = AccessSummaryResult {
            env,
            sigma_kind: SigmaKind::Cond,
            dimensions: Vec::new(),
            cubes: vec![top_cube],
            queries_used: 1,
            truncated: false,
            global_minimality_certified: true,
            proof_scope: Some(unbounded_test_scope()),
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: Some(MinimalityCertificate::from_outcome(
                MinimalityMode::Domain,
                true,
                true,
            )),
        };
        let report = project_cond_to_may(&cond, &[]);
        assert!(!report.exact_zero_query);
        assert!(!report.result.global_minimality_certified);
        assert_eq!(report.result.minimality_cert, None);
        assert_eq!(report.uncertified_indices, vec![0]);
        assert_eq!(report.result.cubes[0].status, CubeStatus::May);
        assert!(!report.result.cubes[0].semantically_minimal);
        assert_eq!(
            report.result.cubes[0].note.as_deref(),
            Some(UNVERIFIED_WITNESS_PROJECTION_NOTE)
        );
    }
}
