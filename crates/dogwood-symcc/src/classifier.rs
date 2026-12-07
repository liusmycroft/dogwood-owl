//! Sound Tier-2 bound certificates, Convex Integer Box & Integer Cone analyzers,
//! $\mathcal{F}_{\rm mem0}$ (memoryless-left) tight small-trace classifier,
//! honest `QueryDomain` scope narrowing, and AWS Greenlight 6-verdict mapping.
//!
//! This module is intentionally pure and side-effect-free so `tier.rs`, `verifier.rs`,
//! `queries.rs`, and `config.rs` share a single source of truth for completeness bounds
//! and verdict qualification.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use cedar_policy::Effect;
use cedar_policy_core::ast::{
    BinaryOp, Expr, ExprKind, Literal, Policy as CorePolicy, UnaryOp, Var,
};
use dogwood_language::EventPinRoot;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, CmpOp, Condition, ConditionKind, Predicate,
    Term as TemporalTerm, Type as TemporalType,
};
use serde::{Deserialize, Serialize};

use crate::bundle::{CompiledDogwoodBundle, ExecutableTemporalLeaf};
use crate::config::{AnalysisConfig, ClockDiscipline, EngineMode, MirrorMode, QueryDomain};
use crate::encoder::tier01::{canonical_sum_feature_key, canonical_term_key_with_let_exprs};
use crate::encoder::{EventSigInfo, EventUniverse, TemporalSort};
use crate::tier::{
    CheckOutcome, ComparisonKind, MultiplicitySlotSchedule, TierLevel, binder_slot_name,
    concrete_window_u64, match_let_bind, strip_formerly_tp_cow,
};
use crate::witness::{DeploymentSchedule, ProviderModelTier};

type SigKey = (Vec<String>, String, String);
type FieldCutsMap = BTreeMap<Vec<String>, BTreeSet<String>>;

/// Exact magnitude of `i64::MIN`: `|-9_223_372_036_854_775_808| = 2^63`.
///
/// Replaces the previous unsound `i64::MAX as u64` (`2^63 - 1`) off-by-one fallback.
pub const I64_MIN_ABS_U64: u64 = 1u64 << 63;

/// Maximum `q_cell` exponent allowed when computing the Convex Integer Box slot bound `J_box`.
///
/// Above this threshold `2^{q_cell}` exceeds practical slot sizes (and avoids shift overflow),
/// so `j_box` returns `None` and `compute_sound_flat_bound` falls back to `j_cert`.
pub const MAX_CONVEX_BOX_Q_CELL: usize = 16;

/// Maximum boolean feature count allowed when tightening pure exists/count fragments
/// from `J_cert` to `bucket_count * 2^{feature_count}`.
pub const MAX_EXISTS_COUNT_TIGHTEN_FEATURES: usize = 10;

/// Default history-step expansion cap for $\mathcal{F}_{\rm mem0}$ small-trace completeness.
pub const DEFAULT_MEM0_COMPLETE_K_CAP: usize = 64;

// ---------------------------------------------------------------------------
// 1. BoundCertificate
// ---------------------------------------------------------------------------

/// Machine-readable completeness certificate justifying how a query's finite encoding
/// relates to the unbounded trace domain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum BoundCertificate {
    ZeroHistory,
    ExistsCountFinite {
        bucket_count: usize,
        feature_count: usize,
        full_slots_j: usize,
    },
    ConvexBox {
        realizable_classes: usize,
        max_sum_fields_per_class: usize,
        j_box: usize,
        j_cert: usize,
        full_slots_j: usize,
        delta_cert: u64,
    },
    IntegerCone {
        dimension_d: usize,
        delta_cert: u64,
        full_slots_j: usize,
    },
    SmallTraceMem0 {
        expanded_occurrences_m: usize,
        switch_offset_s: usize,
        complete_k: usize,
    },
    ClockMonitorDta {
        num_clocks: usize,
        state_bits: usize,
        max_window_secs: u64,
        has_recency_counters: bool,
        has_lru_registers: bool,
    },
    BapaDistinct {
        basic_classes: usize,
        profile_count: usize,
        named_keys: usize,
    },
    ParikhTerminal {
        bucket_count: usize,
        state_count: usize,
        edge_count: usize,
    },
    HorizonDensity {
        horizon_secs: u128,
        complete_k: usize,
    },
    BoundedFallback {
        max_history_k: usize,
    },
}

impl BoundCertificate {
    /// Returns `true` when this certificate establishes unbounded completeness
    /// (every variant except `BoundedFallback`).
    pub const fn is_unbounded_complete(&self) -> bool {
        !matches!(self, Self::BoundedFallback { .. })
    }
}

// ---------------------------------------------------------------------------
// 2. Sound Tier-2 Sum & Joint-Contribution Bound Analyzer
// ---------------------------------------------------------------------------

/// Full joint contribution specification for a flat multiplicity query,
/// including dual-side visibility and any extra perimeter/quota query metrics.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct QueryContributionSpec {
    pub bucket_count: usize,
    pub exists_count_features: usize,
    pub sum_features: usize,
    /// `1` for single-side queries, `2` for dual-side comparisons.
    pub side_count: usize,
    /// Additional query-level features introduced outside policy leaves (e.g. `queries.rs`).
    pub extra_features: usize,
    /// Number of distinct event signatures in `EventUniverse` (at least `1`).
    pub distinct_signature_count: usize,
    /// When `true`, value-based `count_distinct` (or value-dedup `sum`) shares the query,
    /// disabling `J_box` because Euclidean box compression does not preserve distinct counts.
    pub has_distinct_value_agg: bool,
    /// Per-sum-feature proven single-event `[L_j, U_j]` intervals (always unioned with `0`
    /// for unmatched events). If empty or shorter than `sum_features`, missing entries fall
    /// back to `(i64::MIN as i128, i64::MAX as i128)` (`delta_cert = I64_MIN_ABS_U64`).
    pub proven_sum_bounds: Vec<(i128, i128)>,
}

/// Output of `compute_sound_flat_bound`: certified dimension, contribution magnitude,
/// both Integer Cone (`j_cert`) and optional Convex Box (`j_box`) upper bounds, final
/// `full_slots_j`, certificate, and diagnostic notes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SoundFlatBound {
    pub dimension_d: usize,
    pub delta_cert: u64,
    pub j_cert: usize,
    pub j_box: Option<usize>,
    pub full_slots_j: usize,
    pub certificate: BoundCertificate,
    pub notes: Vec<String>,
}

/// Canonical identifier of an underlying summed event field: `(sig_key, field_path)`.
///
/// Alpha-renaming the binder variable or reusing the same event field across multiple
/// `sum_within` windows or affine shifts yields the same `SumFieldKey`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SumFieldKey {
    pub namespace: Vec<String>,
    pub action: String,
    pub kind: String,
    pub field_path: Vec<String>,
}

impl SumFieldKey {
    fn sig_key(&self) -> SigKey {
        (
            self.namespace.clone(),
            self.action.clone(),
            self.kind.clone(),
        )
    }

    fn canonical_id(&self) -> String {
        format!(
            "{:?}::{:?}::{:?}::{:?}",
            self.namespace, self.action, self.kind, self.field_path
        )
    }
}

/// Result of statically analyzing single-event bodies across temporal leaves for
/// proven per-event sum intervals and Convex Integer Box (`J_box`) eligibility.
///
/// Proof invariant for half-plane decomposition:
/// Pass 2 collects every elementary half-plane atom (`f(v) >= t`, `f(v) <= t`, with
/// `f(v) == t` and `f(v) != t` split into both half-planes) appearing anywhere across
/// all single-event bodies (including under `Not` and `Or`). Any truth assignment to
/// that full atom set therefore defines an intersection of integer half-lines, which is
/// always either empty or a single convex integer interval `[L(h), U(h)] ∩ Z`.
/// Because `clamp_64` is monotone non-decreasing, single-occurrence `Add`/`Sub` trees
/// preserve monotonicity and remain convex half-lines; `Mul`, multi-variable/diagonal
/// comparisons, and array/unsupported comparisons mark `box_eligible = false`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ConvexBoxAnalysis {
    /// Count of deduplicated `Sum` features discovered across the inspected leaves.
    pub sum_feature_count: usize,
    /// Per-sum-feature proven single-event bounds `[L_j, U_j]`, each containing `0`.
    /// Post-aggregation comparison thresholds never tighten these intervals.
    pub proven_sum_bounds: Vec<(i128, i128)>,
    /// `true` iff every single-event body satisfies the Convex Integer Box preconditions.
    pub box_eligible: bool,
    /// Diagnostic explanation when `box_eligible` is `false`.
    pub ineligible_reason: Option<String>,
    /// Distinct underlying summed event fields `(sig_key, field_path)`.
    pub distinct_sum_fields: BTreeSet<SumFieldKey>,
    /// Underlying summed field paths grouped per signature `(namespace, action, kind)`.
    pub sum_fields_per_sig: BTreeMap<SigKey, BTreeSet<Vec<String>>>,
    /// Distinct single-event atomic conditions on non-summed event fields.
    pub non_sum_atomic_preds: BTreeSet<String>,
    /// Distinct elementary half-plane atoms over summed event fields.
    pub sum_half_plane_atoms: BTreeSet<String>,
    /// Number of optional summed-field presence bits required to prevent `{0} ∪ [L, U]`
    /// non-convex holes (or observed `Wildcard` / shift / pin presence distinctions).
    pub optional_sum_field_presence_bits: usize,
    /// Base cell-atom count `non_sum + optional_presence + half_planes` (excluding per-side
    /// `EventOK` and partition visibility bits, added in `compute_sound_flat_bound`).
    pub q_cell_base: usize,
    /// `true` iff any value-based `count_distinct` or value-deduplicated `sum` was found.
    pub has_distinct_value_agg: bool,
    /// Human-readable derivation notes.
    pub notes: Vec<String>,
    /// Per-signature non-sum atomic predicates `(namespace, action, kind) -> atoms`.
    #[serde(default)]
    pub non_sum_preds_per_sig: BTreeMap<SigKey, BTreeSet<String>>,
    /// Per-signature, per-summed-field 1D monotone half-plane boundary cuts.
    ///
    /// On `Z`, `k_r` distinct cuts divide the present values of a single summed field into
    /// at most `k_r + 1` nonempty convex integer intervals (`<`/`<=`/`>`/`>=` add 1 cut;
    /// `==`/`!=` add 2 cuts).
    #[serde(default)]
    pub sum_field_cuts_per_sig: BTreeMap<SigKey, FieldCutsMap>,
    /// Per-signature summed field paths that require an explicit absent state (`+1` state
    /// alongside the `k_r + 1` present intervals).
    #[serde(default)]
    pub optional_sum_fields_per_sig: BTreeMap<SigKey, BTreeSet<Vec<String>>>,
    /// Per-signature count of nonempty dual-side visibility combinations when analyzed
    /// against a 2-side `EventUniverse` (`0`, `1` for single-side or identical visibility,
    /// or `3` dropping the mutually invisible `(false, false)` cell).
    #[serde(default)]
    pub dual_vis_states_per_sig: BTreeMap<SigKey, usize>,
    /// Number of sides represented in the `EventUniverse` supplied during analysis (`0` when `None`).
    #[serde(default)]
    pub universe_side_count: usize,
    /// `true` when produced by `derive_proven_sum_field_bounds*` so per-signature maps are complete.
    #[serde(default)]
    pub has_per_sig_partition: bool,
}

/// Exact `u128` calculation of the Eisenbrand–Shmonin integer-cone support bound
/// `J = 2 * d * ceil(log2(4 * d * delta_cert))`.
///
/// Uses the identity `ceil(log2(4 * d * delta)) = 2 + ceil(log2(d * delta))` so
/// `4 * d * delta` never overflows `u128` on 64-bit platforms (`(2^64 - 1)^2 < 2^128`).
pub fn compute_integer_cone_j(dimension_d: usize, delta_cert: u64) -> usize {
    let d = dimension_d.max(1);
    let delta = delta_cert.max(1);
    let d128 = d as u128;
    let delta128 = u128::from(delta);

    let ceil_log2: u128 = match d128.checked_mul(delta128) {
        Some(prod) if prod <= 1 => 2,
        Some(prod) => 2 + u128::from(128 - (prod - 1).leading_zeros()),
        None => {
            // Reachable only if `usize` exceeds 64 bits.
            let cl_d = u128::from(128 - d128.saturating_sub(1).leading_zeros());
            let cl_delta = u128::from(128 - delta128.saturating_sub(1).leading_zeros());
            2 + cl_d + cl_delta
        }
    };

    let raw = 2u128.saturating_mul(d128).saturating_mul(ceil_log2);
    usize::try_from(raw).unwrap_or(usize::MAX)
}

/// Inspects all temporal leaves to derive proven single-event `[L_j, U_j]` bounds for
/// every `Sum` aggregate and check Convex Integer Box (`J_box`) eligibility.
///
/// Post-aggregation comparison thresholds (such as `total < 1000` or
/// `total == context.target`) are strictly ignored. Without schema metadata, any summed
/// field whose presence can affect convexity (half-plane guard, wildcard presence check,
/// or non-zero affine shift) receives a conservative presence bit.
pub fn derive_proven_sum_field_bounds(leaves: &[ExecutableTemporalLeaf]) -> ConvexBoxAnalysis {
    derive_sum_bounds_impl(leaves, None, MirrorMode::Strict)
}

/// Same as [`derive_proven_sum_field_bounds`], additionally consulting `EventUniverse`
/// to avoid allocating presence bits for schema-required fields, verify `TemporalSort::Int`,
/// and split any signature `pin` or `partition_key` targeting a summed field into
/// half-plane atoms. Conservatively assumes [`MirrorMode::Strict`].
pub fn derive_proven_sum_field_bounds_with_universe(
    leaves: &[ExecutableTemporalLeaf],
    universe: &EventUniverse,
) -> ConvexBoxAnalysis {
    derive_sum_bounds_impl(leaves, Some(universe), MirrorMode::Strict)
}

/// Same as [`derive_proven_sum_field_bounds_with_universe`], parameterized by explicit
/// [`MirrorMode`] so `ConvexBox` rejects summed fields sharing a `MirrorMode::Strict`
/// `EffectiveMirrorSource` with any sibling field while remaining eligible when
/// `mirror != MirrorMode::Strict`.
pub fn derive_proven_sum_field_bounds_with_universe_and_mirror(
    leaves: &[ExecutableTemporalLeaf],
    universe: &EventUniverse,
    mirror: MirrorMode,
) -> ConvexBoxAnalysis {
    derive_sum_bounds_impl(leaves, Some(universe), mirror)
}

#[derive(Debug, Clone)]
enum SumVarBinding {
    Direct(SumFieldKey),
    AffineShift {
        field_key: SumFieldKey,
        source_var: String,
        shift: i128,
    },
    Ineligible(&'static str),
}

const MAX_LET_SUBST_NODES: usize = 4096;

#[derive(Clone, Default)]
struct ClassifierLetEnv {
    expr_keys: BTreeMap<String, String>,
    /// `Some(term)` when `bound_expr` expanded within `MAX_LET_SUBST_NODES`;
    /// `None` when expansion exceeded the budget (conservatively disables `ConvexBox`).
    terms: BTreeMap<String, Option<TemporalTerm>>,
}

struct SumBodyEntry<'a> {
    inner: Cow<'a, Condition>,
    val_var: String,
    binding: SumVarBinding,
    let_terms: BTreeMap<String, Option<TemporalTerm>>,
}

struct PlainBodyEntry<'a> {
    body: Cow<'a, Condition>,
    let_terms: BTreeMap<String, Option<TemporalTerm>>,
}

#[derive(Default)]
struct SumAnalyzerState<'a> {
    sum_bounds_by_key: BTreeMap<String, (i128, i128)>,
    sum_bodies: Vec<SumBodyEntry<'a>>,
    plain_bodies: Vec<PlainBodyEntry<'a>>,
    box_eligible: bool,
    ineligible_reason: Option<String>,
    distinct_sum_fields: BTreeSet<SumFieldKey>,
    sum_fields_per_sig: BTreeMap<SigKey, BTreeSet<Vec<String>>>,
    non_sum_atomic_preds: BTreeSet<String>,
    non_sum_preds_per_sig: BTreeMap<SigKey, BTreeSet<String>>,
    sum_half_plane_atoms: BTreeSet<String>,
    sum_field_cuts_per_sig: BTreeMap<SigKey, FieldCutsMap>,
    fields_needing_presence_bit: BTreeSet<SumFieldKey>,
    optional_sum_fields_per_sig: BTreeMap<SigKey, BTreeSet<Vec<String>>>,
    has_distinct_value_agg: bool,
    malformed_sum_seq: usize,
    notes: Vec<String>,
}

impl<'a> SumAnalyzerState<'a> {
    fn new() -> Self {
        Self {
            box_eligible: true,
            ..Self::default()
        }
    }

    fn reject_box(&mut self, reason: impl Into<String>) {
        if self.box_eligible {
            self.box_eligible = false;
            let msg = reason.into();
            self.notes.push(format!("ConvexBox disabled: {msg}"));
            self.ineligible_reason = Some(msg);
        }
    }

    fn record_sum_field(&mut self, key: &SumFieldKey) {
        self.distinct_sum_fields.insert(key.clone());
        self.sum_fields_per_sig
            .entry(key.sig_key())
            .or_default()
            .insert(key.field_path.clone());
    }

    fn record_non_sum_pred(&mut self, sig_key: SigKey, atom: String) {
        self.non_sum_atomic_preds.insert(atom.clone());
        self.non_sum_preds_per_sig
            .entry(sig_key)
            .or_default()
            .insert(atom);
    }

    fn record_sum_half_plane(&mut self, field_key: &SumFieldKey, atom: String) {
        self.sum_half_plane_atoms.insert(atom.clone());
        self.sum_field_cuts_per_sig
            .entry(field_key.sig_key())
            .or_default()
            .entry(field_key.field_path.clone())
            .or_default()
            .insert(atom);
    }

    fn record_optional_sum_field(&mut self, field_key: &SumFieldKey) {
        self.optional_sum_fields_per_sig
            .entry(field_key.sig_key())
            .or_default()
            .insert(field_key.field_path.clone());
    }
}

fn full_i64_bounds() -> (i128, i128) {
    (i128::from(i64::MIN), i128::from(i64::MAX))
}

/// Panic-free analogue of `tier::strip_formerly_tp_cow`: flattens nested `And` conjuncts
/// and avoids `BinderSlot::name()` panicking if an unexpanded macro sigil reaches the classifier.
fn strip_formerly_tp_checked<'a>(
    cond: &'a Condition,
    tp_name: &str,
) -> Option<(u64, Cow<'a, Condition>)> {
    strip_formerly_tp_cow(cond, tp_name)
}

fn derive_sum_bounds_impl(
    leaves: &[ExecutableTemporalLeaf],
    universe: Option<&EventUniverse>,
    mirror: MirrorMode,
) -> ConvexBoxAnalysis {
    let mut st = SumAnalyzerState::new();

    // Pass 1: discover all Sum / Count / Formerly single-event bodies, collect
    // underlying summed field paths, detect distinct-value aggregates, and derive
    // positive-conjunction single-event constant bounds (never post-agg thresholds).
    let empty_let_env = ClassifierLetEnv::default();
    for leaf in leaves {
        collect_leaf_bodies(&leaf.condition, &empty_let_env, &mut st);
    }

    // Pass 2: with the complete set of `distinct_sum_fields` known, decompose every
    // single-event body into non-sum atomic conditions and elementary half-plane atoms.
    let sum_bodies = std::mem::take(&mut st.sum_bodies);
    for entry in &sum_bodies {
        match &entry.binding {
            SumVarBinding::Direct(field_key) => {
                let mut var_map = BTreeMap::new();
                var_map.insert(entry.val_var.clone(), (field_key.clone(), 0i128));
                decompose_single_event_body(
                    entry.inner.as_ref(),
                    &var_map,
                    &entry.let_terms,
                    &mut st,
                );
            }
            SumVarBinding::AffineShift {
                field_key,
                source_var,
                shift,
            } => {
                if *shift != 0 {
                    st.fields_needing_presence_bit.insert(field_key.clone());
                }
                let mut var_map = BTreeMap::new();
                var_map.insert(source_var.clone(), (field_key.clone(), 0i128));
                var_map.insert(entry.val_var.clone(), (field_key.clone(), *shift));
                decompose_single_event_body(
                    entry.inner.as_ref(),
                    &var_map,
                    &entry.let_terms,
                    &mut st,
                );
            }
            SumVarBinding::Ineligible(reason) => {
                st.reject_box(*reason);
            }
        }
    }

    let plain_bodies = std::mem::take(&mut st.plain_bodies);
    let empty_var_map = BTreeMap::new();
    for entry in &plain_bodies {
        decompose_single_event_body(
            entry.body.as_ref(),
            &empty_var_map,
            &entry.let_terms,
            &mut st,
        );
    }

    // Incorporate schema sort / requiredness / pin / partition-key facts when available.
    let mut optional_presence_bits = 0usize;
    let mut dual_vis_states_per_sig = BTreeMap::new();
    let mut universe_side_count = 0usize;
    if let Some(univ) = universe {
        universe_side_count = univ.side_partition_keys.len().max(
            univ.signatures
                .iter()
                .map(|s| s.side_valid.len())
                .max()
                .unwrap_or(0),
        );
        if universe_side_count == 2 {
            for sig in &univ.signatures {
                let sk = (sig.namespace.clone(), sig.action.clone(), sig.kind.clone());
                let valid0 = sig.side_valid.first().copied().unwrap_or(false);
                let valid1 = sig.side_valid.get(1).copied().unwrap_or(false);
                let vis_states = match (valid0, valid1) {
                    (false, false) => 0,
                    (true, false) | (false, true) => 1,
                    (true, true) => {
                        if dual_sig_same_visibility(sig, univ) {
                            1
                        } else {
                            3
                        }
                    }
                };
                dual_vis_states_per_sig.insert(sk, vis_states);
            }
        }
        let sum_fields_snapshot: Vec<SumFieldKey> =
            st.distinct_sum_fields.iter().cloned().collect();
        for sf in &sum_fields_snapshot {
            if let Some(sig) = univ.find_sig(&sf.namespace, &sf.action, &sf.kind) {
                for (side_idx, pins) in sig.side_pins.iter().enumerate() {
                    for pin in pins {
                        if pin.field_path() == sf.field_path.as_slice() {
                            let root_tag = match pin.root() {
                                EventPinRoot::Scope => "scope",
                                EventPinRoot::Context => "ctx",
                            };
                            let target = format!("{root_tag}:{:?}", pin.target_path());
                            let fid = sf.canonical_id();
                            st.record_sum_half_plane(sf, format!("ge|{fid}|{target}"));
                            st.record_sum_half_plane(sf, format!("le|{fid}|{target}"));
                            st.fields_needing_presence_bit.insert(sf.clone());
                            st.notes.push(format!(
                                "summed field {} is pinned on side {side_idx}; split into half-planes",
                                sf.field_path.join(".")
                            ));
                        }
                    }
                }
                for (side_idx, pks) in univ.side_partition_keys.iter().enumerate() {
                    if pks.iter().any(|pk| pk == &sf.field_path) {
                        let fid = sf.canonical_id();
                        let target = format!("cur_pk:{:?}", sf.field_path);
                        st.record_sum_half_plane(sf, format!("ge|{fid}|{target}"));
                        st.record_sum_half_plane(sf, format!("le|{fid}|{target}"));
                        st.fields_needing_presence_bit.insert(sf.clone());
                        st.notes.push(format!(
                            "summed field {} is a partition key on side {side_idx}; split into half-planes",
                            sf.field_path.join(".")
                        ));
                    }
                }
                let valid_sides: Vec<usize> = sig
                    .side_valid
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &v)| v.then_some(i))
                    .collect();
                let cross_side_req_differs = valid_sides.len() > 1 && {
                    let first_req = sig
                        .side_required_fields
                        .get(&valid_sides[0])
                        .is_some_and(|set| set.contains(&sf.field_path));
                    valid_sides[1..].iter().any(|s_idx| {
                        let req = sig
                            .side_required_fields
                            .get(s_idx)
                            .is_some_and(|set| set.contains(&sf.field_path));
                        req != first_req
                    })
                };
                let cross_side_decl_differs = valid_sides.len() > 1 && {
                    let first_decl = sig
                        .side_field_sorts
                        .get(&valid_sides[0])
                        .is_some_and(|m| m.contains_key(&sf.field_path));
                    valid_sides[1..].iter().any(|s_idx| {
                        let decl = sig
                            .side_field_sorts
                            .get(s_idx)
                            .is_some_and(|m| m.contains_key(&sf.field_path));
                        decl != first_decl
                    })
                };
                if cross_side_req_differs || cross_side_decl_differs {
                    st.fields_needing_presence_bit.insert(sf.clone());
                    st.notes.push(format!(
                        "summed field {} differs in requiredness/declaration across valid sides; allocating presence bit",
                        sf.field_path.join(".")
                    ));
                }
                let any_side_non_int = valid_sides.iter().any(|s_idx| {
                    sig.side_field_sorts
                        .get(s_idx)
                        .and_then(|m| m.get(&sf.field_path))
                        .is_some_and(|sort| !matches!(sort, TemporalSort::Int))
                });
                if any_side_non_int {
                    st.reject_box(format!(
                        "summed field {} has non-Int sort on at least one valid side",
                        sf.field_path.join(".")
                    ));
                }
                match sig.fields.get(&sf.field_path) {
                    Some((TemporalSort::Int, true))
                        if !cross_side_req_differs && !cross_side_decl_differs =>
                    {
                        // Schema guarantees field is present and `Long` on every valid side; no presence bit needed.
                    }
                    Some((TemporalSort::Int, _)) => {
                        if st.fields_needing_presence_bit.contains(sf) {
                            optional_presence_bits += 1;
                            st.record_optional_sum_field(sf);
                        }
                    }
                    Some((other_sort, _)) => {
                        st.reject_box(format!(
                            "summed field {} has non-Int sort {other_sort:?}",
                            sf.field_path.join(".")
                        ));
                    }
                    None => {
                        // Absent from signature schema; conservatively track presence if queried.
                        if st.fields_needing_presence_bit.contains(sf) {
                            optional_presence_bits += 1;
                            st.record_optional_sum_field(sf);
                        }
                    }
                }
            } else if st.fields_needing_presence_bit.contains(sf) {
                optional_presence_bits += 1;
                st.record_optional_sum_field(sf);
            }
        }
        // R2-01: Under `MirrorMode::Strict`, historical events enforce pairwise equality across
        // sibling fields sharing an `EffectiveMirrorSource` (violating the Cartesian-product
        // box factorization both for two summed fields `a == b` and for a summed field coupled
        // to a sibling field with non-convex predicates `b != c`). Fall back to `IntegerCone`.
        if mirror == MirrorMode::Strict {
            let sum_sigs: Vec<(SigKey, Vec<Vec<String>>)> = st
                .sum_fields_per_sig
                .iter()
                .map(|(sk, fields)| (sk.clone(), fields.iter().cloned().collect()))
                .collect();
            for (sk, sum_paths) in &sum_sigs {
                let Some(sig) = univ.find_sig(&sk.0, &sk.1, &sk.2) else {
                    continue;
                };
                for (side_idx, &valid) in sig.side_valid.iter().enumerate() {
                    if !valid {
                        continue;
                    }
                    let groups = crate::encoder::bapa_distinct::canonical_same_mirror_source_groups(
                        sig, side_idx,
                    );
                    for group in groups {
                        if group.len() >= 2
                            && let Some(coupled) =
                                sum_paths.iter().find(|p| group.iter().any(|g| g == *p))
                        {
                            let members: Vec<String> = group.iter().map(|p| p.join(".")).collect();
                            st.reject_box(format!(
                                "summed field {} shares Strict mirror source with sibling field(s) [{}] on side {side_idx}",
                                coupled.join("."),
                                members.join(", ")
                            ));
                        }
                    }
                }
            }
        }
    } else {
        // Without schema metadata, any summed field with a half-plane constraint, wildcard
        // presence test, or non-zero affine shift may be optional (`{0} ∪ [L, U]` hole), so
        // allocate a presence bit. An unconstrained optional `i64` field whose presence is
        // never observed elsewhere has `{0 (absent)} ∪ [i64::MIN, i64::MAX] = [i64::MIN, i64::MAX]`
        // and every absent event is observationally indistinguishable from present `0`.
        let needed: Vec<SumFieldKey> = st.fields_needing_presence_bit.iter().cloned().collect();
        optional_presence_bits = needed.len();
        for sf in &needed {
            st.record_optional_sum_field(sf);
        }
    }

    if st.has_distinct_value_agg {
        st.reject_box("value-based distinct aggregate present in query");
    }

    let proven_sum_bounds: Vec<(i128, i128)> = st.sum_bounds_by_key.values().copied().collect();
    let sum_feature_count = proven_sum_bounds.len();
    let q_cell_base = st
        .non_sum_atomic_preds
        .len()
        .saturating_add(optional_presence_bits)
        .saturating_add(st.sum_half_plane_atoms.len());

    ConvexBoxAnalysis {
        sum_feature_count,
        proven_sum_bounds,
        box_eligible: st.box_eligible,
        ineligible_reason: st.ineligible_reason,
        distinct_sum_fields: st.distinct_sum_fields,
        sum_fields_per_sig: st.sum_fields_per_sig,
        non_sum_atomic_preds: st.non_sum_atomic_preds,
        sum_half_plane_atoms: st.sum_half_plane_atoms,
        optional_sum_field_presence_bits: optional_presence_bits,
        q_cell_base,
        has_distinct_value_agg: st.has_distinct_value_agg,
        notes: st.notes,
        non_sum_preds_per_sig: st.non_sum_preds_per_sig,
        sum_field_cuts_per_sig: st.sum_field_cuts_per_sig,
        optional_sum_fields_per_sig: st.optional_sum_fields_per_sig,
        dual_vis_states_per_sig,
        universe_side_count,
        has_per_sig_partition: true,
    }
}

fn dual_sig_same_visibility(sig: &EventSigInfo, univ: &EventUniverse) -> bool {
    if !sig.dynamic_any_fields.is_empty() {
        return false;
    }
    if univ
        .side_unlogged_isolation
        .first()
        .copied()
        .unwrap_or(false)
        || univ
            .side_unlogged_isolation
            .get(1)
            .copied()
            .unwrap_or(false)
    {
        return false;
    }
    let (Some(pks0), Some(pks1)) = (
        univ.side_partition_keys.first(),
        univ.side_partition_keys.get(1),
    ) else {
        return false;
    };
    let pk_set0: BTreeSet<&[String]> = pks0.iter().map(Vec::as_slice).collect();
    let pk_set1: BTreeSet<&[String]> = pks1.iter().map(Vec::as_slice).collect();
    if pk_set0 != pk_set1 {
        return false;
    }
    let pins_for = |side_idx: usize| -> BTreeSet<(Vec<String>, bool, Vec<String>)> {
        sig.side_pins
            .get(side_idx)
            .into_iter()
            .flatten()
            .map(|p| {
                (
                    p.field_path().to_vec(),
                    p.root() == EventPinRoot::Scope,
                    p.target_path().to_vec(),
                )
            })
            .collect()
    };
    if pins_for(0) != pins_for(1) {
        return false;
    }
    let empty_req = BTreeSet::new();
    if sig.side_required_fields.get(&0).unwrap_or(&empty_req)
        != sig.side_required_fields.get(&1).unwrap_or(&empty_req)
    {
        return false;
    }
    let empty_sorts = BTreeMap::new();
    let sorts0 = sig.side_field_sorts.get(&0).unwrap_or(&empty_sorts);
    let sorts1 = sig.side_field_sorts.get(&1).unwrap_or(&empty_sorts);
    if sorts0.len() != sorts1.len()
        || !sorts0.iter().all(|(k, va)| {
            sorts1
                .get(k)
                .is_some_and(|vb| sorts_equal_unordered(va, vb))
        })
    {
        return false;
    }
    let empty_enums = BTreeMap::new();
    let enums0 = univ.side_enum_entities.get(&0).unwrap_or(&empty_enums);
    let enums1 = univ.side_enum_entities.get(&1).unwrap_or(&empty_enums);
    enums0.len() == enums1.len()
        && enums0.iter().all(|(k, va)| {
            enums1.get(k).is_some_and(|vb| {
                let sa: BTreeSet<&str> = va.iter().map(String::as_str).collect();
                let sb: BTreeSet<&str> = vb.iter().map(String::as_str).collect();
                sa == sb
            })
        })
}

fn sorts_equal_unordered(a: &TemporalSort, b: &TemporalSort) -> bool {
    match (a, b) {
        (
            TemporalSort::Entity { allowed_types: at },
            TemporalSort::Entity { allowed_types: bt },
        ) => {
            let sa: BTreeSet<&str> = at.iter().map(String::as_str).collect();
            let sb: BTreeSet<&str> = bt.iter().map(String::as_str).collect();
            sa == sb
        }
        _ => a == b,
    }
}

fn count_term_nodes(term: &TemporalTerm, limit: usize) -> Option<usize> {
    if limit == 0 {
        return None;
    }
    match term {
        TemporalTerm::Arith { left, right, .. } => {
            let l = count_term_nodes(left, limit - 1)?;
            let r = count_term_nodes(right, limit - 1 - l)?;
            Some(1 + l + r)
        }
        TemporalTerm::Array(items) => {
            let mut used = 1usize;
            for item in items {
                let n = count_term_nodes(item, limit.checked_sub(used)?)?;
                used = used.checked_add(n)?;
            }
            Some(used)
        }
        _ => Some(1),
    }
}

fn substitute_let_term(
    term: &TemporalTerm,
    terms: &BTreeMap<String, Option<TemporalTerm>>,
    shadowed: &BTreeSet<String>,
    budget: &mut usize,
) -> Option<TemporalTerm> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    match term {
        TemporalTerm::Var(v) => {
            if !shadowed.contains(v)
                && let Some(entry) = terms.get(v)
            {
                let resolved = entry.as_ref()?;
                let extra =
                    count_term_nodes(resolved, (*budget).saturating_add(1))?.saturating_sub(1);
                *budget = budget.checked_sub(extra)?;
                Some(resolved.clone())
            } else {
                Some(term.clone())
            }
        }
        TemporalTerm::Arith { op, left, right } => Some(TemporalTerm::Arith {
            op: *op,
            left: Box::new(substitute_let_term(left, terms, shadowed, budget)?),
            right: Box::new(substitute_let_term(right, terms, shadowed, budget)?),
        }),
        TemporalTerm::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(substitute_let_term(item, terms, shadowed, budget)?);
            }
            Some(TemporalTerm::Array(out))
        }
        other => Some(other.clone()),
    }
}

fn resolve_const_int(
    term: &TemporalTerm,
    disallowed_var: &str,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
) -> Option<i64> {
    match term {
        TemporalTerm::Integer(c) => Some(*c),
        TemporalTerm::Var(v) if v != disallowed_var => match let_terms.get(v) {
            Some(Some(TemporalTerm::Integer(c))) => Some(*c),
            _ => None,
        },
        _ => None,
    }
}

fn collect_leaf_bodies<'a>(
    cond: &'a Condition,
    let_env: &ClassifierLetEnv,
    st: &mut SumAnalyzerState<'a>,
) {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            collect_leaf_bodies(left, let_env, st);
            collect_leaf_bodies(right, let_env, st);
        }
        ConditionKind::Not { inner } => {
            collect_leaf_bodies(inner, let_env, st);
        }
        ConditionKind::Formerly { within, body } => {
            if concrete_window_u64(within).is_none() {
                st.reject_box("non-concrete window on formerly");
                return;
            }
            st.plain_bodies.push(PlainBodyEntry {
                body: Cow::Borrowed(body),
                let_terms: let_env.terms.clone(),
            });
        }
        ConditionKind::Comparison { left, right, .. } => {
            // Post-aggregation thresholds on the outer comparison are deliberately ignored.
            collect_term_aggs(left, let_env, st);
            collect_term_aggs(right, let_env, st);
        }
        ConditionKind::Predicate(p) => {
            // Evaluated at the fixed current decision event only; check no embedded aggregates.
            for arg in &p.args {
                collect_term_aggs(&arg.value, let_env, st);
            }
        }
        ConditionKind::Exists { var, body } => {
            let Some(vname) = binder_slot_name(&var.slot) else {
                st.reject_box("unexpanded binder sigil in exists");
                return;
            };
            if let Some((bound_expr, rest)) = match_let_bind(vname, body) {
                collect_term_aggs(bound_expr, let_env, st);
                let empty_shadow = BTreeSet::new();
                let expr_key = canonical_term_key_with_let_exprs(
                    bound_expr,
                    &let_env.expr_keys,
                    &empty_shadow,
                );
                let mut budget = MAX_LET_SUBST_NODES;
                let subst_term =
                    substitute_let_term(bound_expr, &let_env.terms, &empty_shadow, &mut budget);
                let mut next_env = let_env.clone();
                next_env.expr_keys.insert(vname.to_string(), expr_key);
                next_env.terms.insert(vname.to_string(), subst_term);
                for c in rest {
                    collect_leaf_bodies(c, &next_env, st);
                }
            } else {
                st.reject_box("non-let exists binder at leaf level");
            }
        }
        ConditionKind::Previous { .. }
        | ConditionKind::Since { .. }
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. }
        | ConditionKind::Refine { .. } => {
            st.reject_box("non-flat temporal operator at leaf level");
        }
    }
}

fn collect_term_aggs<'a>(
    term: &'a TemporalTerm,
    let_env: &ClassifierLetEnv,
    st: &mut SumAnalyzerState<'a>,
) {
    match term {
        TemporalTerm::Agg(agg) => collect_agg_body(agg, let_env, st),
        TemporalTerm::Arith { left, right, .. } => {
            collect_term_aggs(left, let_env, st);
            collect_term_aggs(right, let_env, st);
        }
        TemporalTerm::Array(items) => {
            for item in items {
                collect_term_aggs(item, let_env, st);
            }
        }
        TemporalTerm::ParamRef(_) | TemporalTerm::BinderRef(_) => {
            st.reject_box("unexpanded macro placeholder in term");
        }
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Var(_)
        | TemporalTerm::Wildcard => {}
    }
}

fn collect_agg_body<'a>(
    agg: &'a AggExpr,
    let_env: &ClassifierLetEnv,
    st: &mut SumAnalyzerState<'a>,
) {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            if for_vars.len() != 1 || for_vars[0].ty != TemporalType::Timepoint {
                st.has_distinct_value_agg = true;
                st.reject_box("value-based count_distinct aggregate");
                return;
            }
            let Some(tp_name) = binder_slot_name(&for_vars[0].slot) else {
                st.reject_box("unexpanded binder sigil in count");
                return;
            };
            let Some((_, inner)) = strip_formerly_tp_checked(body, tp_name) else {
                st.reject_box("count aggregate is not a flat formerly-tp scan");
                return;
            };
            let mut inner_terms = let_env.terms.clone();
            inner_terms.remove(tp_name);
            st.plain_bodies.push(PlainBodyEntry {
                body: inner,
                let_terms: inner_terms,
            });
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            let has_tp = for_vars.iter().any(|v| v.ty == TemporalType::Timepoint);
            if !has_tp {
                st.has_distinct_value_agg = true;
            }
            let Some(bound_name) = binder_slot_name(bound_var) else {
                record_malformed_sum(st, "unexpanded sum bound_var sigil");
                return;
            };
            let Some(tp_var) = for_vars.iter().find(|v| v.ty == TemporalType::Timepoint) else {
                record_malformed_sum(st, "sum missing required timepoint binder");
                return;
            };
            let has_val_var = for_vars
                .iter()
                .any(|v| binder_slot_name(&v.slot) == Some(bound_name));
            if !has_val_var {
                record_malformed_sum(st, "sum missing required value binder");
                return;
            }
            let Some(tp_name) = binder_slot_name(&tp_var.slot) else {
                record_malformed_sum(st, "unexpanded sum timepoint sigil");
                return;
            };
            if for_vars.len() != 2 || tp_name == bound_name {
                if for_vars.len() != 2 {
                    st.has_distinct_value_agg = true;
                }
                record_malformed_sum(st, "sum does not have exactly two distinct binders");
                return;
            }
            let Some((w, inner)) = strip_formerly_tp_checked(body, tp_name) else {
                record_malformed_sum(st, "sum aggregate is not a flat formerly-tp scan");
                return;
            };

            let fkey = canonical_sum_feature_key(
                w,
                bound_name,
                tp_name,
                inner.as_ref(),
                &let_env.expr_keys,
            );
            let mut inner_terms = let_env.terms.clone();
            inner_terms.remove(tp_name);
            inner_terms.remove(bound_name);
            let binding = find_sum_var_binding(inner.as_ref(), bound_name, &inner_terms);
            let bounds = match &binding {
                SumVarBinding::Direct(fk) => {
                    st.record_sum_field(fk);
                    extract_positive_const_bounds(inner.as_ref(), bound_name, &inner_terms)
                }
                SumVarBinding::AffineShift {
                    field_key,
                    source_var,
                    shift,
                } => {
                    st.record_sum_field(field_key);
                    extract_affine_shift_const_bounds(
                        inner.as_ref(),
                        source_var,
                        bound_name,
                        *shift,
                        &inner_terms,
                    )
                }
                SumVarBinding::Ineligible(reason) => {
                    st.reject_box(*reason);
                    full_i64_bounds()
                }
            };

            // Keep conservative envelope if the same feature key is ever recorded twice.
            st.sum_bounds_by_key
                .entry(fkey)
                .and_modify(|(prev_lo, prev_hi)| {
                    *prev_lo = (*prev_lo).min(bounds.0);
                    *prev_hi = (*prev_hi).max(bounds.1);
                })
                .or_insert(bounds);

            st.sum_bodies.push(SumBodyEntry {
                inner,
                val_var: bound_name.to_string(),
                binding,
                let_terms: inner_terms,
            });
        }
        AggExprKind::Call(_) => {
            st.reject_box("unexpanded macro Call in aggregate");
        }
    }
}

fn record_malformed_sum(st: &mut SumAnalyzerState<'_>, reason: &'static str) {
    let seq = st.malformed_sum_seq;
    st.malformed_sum_seq += 1;
    st.sum_bounds_by_key
        .insert(format!("S_MALFORMED|{seq}"), full_i64_bounds());
    st.reject_box(reason);
}

fn find_sum_var_binding(
    cond: &Condition,
    var_name: &str,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
) -> SumVarBinding {
    if or_branch_mentions_pred_var(cond, var_name) {
        return SumVarBinding::Ineligible("disjunctive predicate binding for summed variable");
    }
    let mut direct_hits = Vec::new();
    collect_positive_pred_arg_binds(cond, var_name, &mut direct_hits);
    match direct_hits.len() {
        1 => {
            if let Some(only) = direct_hits.into_iter().next() {
                return SumVarBinding::Direct(only);
            }
            SumVarBinding::Ineligible("missing predicate binding for summed variable")
        }
        n if n > 1 => SumVarBinding::Ineligible(
            "summed variable bound by multiple predicate arguments (cross-field equality)",
        ),
        _ => {
            // Check for a top-level positive affine alias `var_name == src + c` (or `src - c`).
            if let Some((src_var, shift)) = find_positive_affine_alias(cond, var_name, let_terms) {
                if or_branch_mentions_pred_var(cond, &src_var) {
                    return SumVarBinding::Ineligible(
                        "disjunctive predicate binding for affine-shifted summed variable",
                    );
                }
                let mut src_hits = Vec::new();
                collect_positive_pred_arg_binds(cond, &src_var, &mut src_hits);
                if src_hits.len() == 1
                    && let Some(fk) = src_hits.into_iter().next()
                {
                    if shift == 0 {
                        return SumVarBinding::AffineShift {
                            field_key: fk,
                            source_var: src_var,
                            shift: 0,
                        };
                    }
                    // Verify `src + shift` cannot saturate under `clamp_64`.
                    let (src_lo, src_hi, has_lo, has_hi) =
                        raw_positive_const_bounds(cond, &src_var, let_terms);
                    if src_lo > src_hi {
                        return SumVarBinding::AffineShift {
                            field_key: fk,
                            source_var: src_var,
                            shift,
                        };
                    }
                    if has_lo
                        && has_hi
                        && let (Some(shifted_lo), Some(shifted_hi)) =
                            (src_lo.checked_add(shift), src_hi.checked_add(shift))
                        && shifted_lo >= i128::from(i64::MIN)
                        && shifted_hi <= i128::from(i64::MAX)
                    {
                        return SumVarBinding::AffineShift {
                            field_key: fk,
                            source_var: src_var,
                            shift,
                        };
                    }
                    return SumVarBinding::Ineligible(
                        "affine shift on summed variable may saturate under clamp_64",
                    );
                }
            }
            SumVarBinding::Ineligible("summed variable not bound by a unique positive predicate")
        }
    }
}

/// Counts EVERY predicate argument occurrence (not `.any(...)` per predicate),
/// catching same-predicate cross-field diagonal equalities such as `P{ amount: v, fee: v }`.
fn collect_positive_pred_arg_binds(cond: &Condition, var: &str, out: &mut Vec<SumFieldKey>) {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                if matches!(&arg.value, TemporalTerm::Var(v) if v == var) {
                    out.push(SumFieldKey {
                        namespace: p.namespace.clone(),
                        action: p.action.clone(),
                        kind: p.kind.clone(),
                        field_path: arg.field_path(),
                    });
                }
            }
        }
        ConditionKind::And { left, right } => {
            collect_positive_pred_arg_binds(left, var, out);
            collect_positive_pred_arg_binds(right, var, out);
        }
        _ => {}
    }
}

fn or_branch_mentions_pred_var(cond: &Condition, var: &str) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            or_branch_mentions_pred_var(left, var) || or_branch_mentions_pred_var(right, var)
        }
        ConditionKind::Or { left, right } => {
            subtree_mentions_pred_var(left, var) || subtree_mentions_pred_var(right, var)
        }
        ConditionKind::Not { inner } => or_branch_mentions_pred_var(inner, var),
        _ => false,
    }
}

fn subtree_mentions_pred_var(cond: &Condition, var: &str) -> bool {
    match &cond.kind {
        ConditionKind::Predicate(p) => p
            .args
            .iter()
            .any(|arg| matches!(&arg.value, TemporalTerm::Var(v) if v == var)),
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            subtree_mentions_pred_var(left, var) || subtree_mentions_pred_var(right, var)
        }
        ConditionKind::Not { inner } => subtree_mentions_pred_var(inner, var),
        _ => false,
    }
}

fn find_positive_affine_alias(
    cond: &Condition,
    target: &str,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
) -> Option<(String, i128)> {
    match &cond.kind {
        ConditionKind::And { left, right } => find_positive_affine_alias(left, target, let_terms)
            .or_else(|| find_positive_affine_alias(right, target, let_terms)),
        ConditionKind::Comparison {
            op: CmpOp::Eq,
            left,
            right,
        } => {
            let candidate = match (left, right) {
                (TemporalTerm::Var(v), rhs) if v == target => extract_var_plus_const(rhs, target),
                (lhs, TemporalTerm::Var(v)) if v == target => extract_var_plus_const(lhs, target),
                _ => None,
            };
            candidate.filter(|(src, _)| !let_terms.contains_key(src))
        }
        _ => None,
    }
}

fn extract_var_plus_const(term: &TemporalTerm, disallow_var: &str) -> Option<(String, i128)> {
    match term {
        TemporalTerm::Var(v) if v != disallow_var => Some((v.clone(), 0)),
        TemporalTerm::Arith {
            op: ArithOp::Add,
            left,
            right,
        } => match (left.as_ref(), right.as_ref()) {
            (TemporalTerm::Var(v), TemporalTerm::Integer(c)) if v != disallow_var => {
                Some((v.clone(), i128::from(*c)))
            }
            (TemporalTerm::Integer(c), TemporalTerm::Var(v)) if v != disallow_var => {
                Some((v.clone(), i128::from(*c)))
            }
            _ => None,
        },
        TemporalTerm::Arith {
            op: ArithOp::Sub,
            left,
            right,
        } => match (left.as_ref(), right.as_ref()) {
            (TemporalTerm::Var(v), TemporalTerm::Integer(c)) if v != disallow_var => {
                Some((v.clone(), -i128::from(*c)))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Derives raw constant lower/upper bounds on `var_name` from ONLY top-level positive
/// `And` comparisons against `TemporalTerm::Integer` literals (never crossing `Or`/`Not`,
/// never using dynamic `context.*` bounds, and never using post-aggregation thresholds).
fn raw_positive_const_bounds(
    cond: &Condition,
    var_name: &str,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
) -> (i128, i128, bool, bool) {
    let mut lo = i128::from(i64::MIN);
    let mut hi = i128::from(i64::MAX);
    let mut has_lo = false;
    let mut has_hi = false;
    collect_positive_const_bounds_rec(
        cond,
        var_name,
        let_terms,
        &mut lo,
        &mut hi,
        &mut has_lo,
        &mut has_hi,
    );
    (lo, hi, has_lo, has_hi)
}

fn collect_positive_const_bounds_rec(
    cond: &Condition,
    var_name: &str,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
    lo: &mut i128,
    hi: &mut i128,
    has_lo: &mut bool,
    has_hi: &mut bool,
) {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            collect_positive_const_bounds_rec(left, var_name, let_terms, lo, hi, has_lo, has_hi);
            collect_positive_const_bounds_rec(right, var_name, let_terms, lo, hi, has_lo, has_hi);
        }
        ConditionKind::Comparison { op, left, right } => {
            let normalized = match (left, right) {
                (TemporalTerm::Var(v), rhs) if v == var_name => {
                    resolve_const_int(rhs, var_name, let_terms).map(|c| (*op, i128::from(c)))
                }
                (lhs, TemporalTerm::Var(v)) if v == var_name => {
                    resolve_const_int(lhs, var_name, let_terms)
                        .map(|c| (flip_cmp_op(*op), i128::from(c)))
                }
                _ => None,
            };
            if let Some((norm_op, c)) = normalized {
                match norm_op {
                    CmpOp::Ge => {
                        *lo = (*lo).max(c);
                        *has_lo = true;
                    }
                    CmpOp::Gt => {
                        *lo = (*lo).max(c + 1);
                        *has_lo = true;
                    }
                    CmpOp::Le => {
                        *hi = (*hi).min(c);
                        *has_hi = true;
                    }
                    CmpOp::Lt => {
                        *hi = (*hi).min(c - 1);
                        *has_hi = true;
                    }
                    CmpOp::Eq => {
                        *lo = (*lo).max(c);
                        *hi = (*hi).min(c);
                        *has_lo = true;
                        *has_hi = true;
                    }
                    CmpOp::NotEq => {}
                }
            }
        }
        // Deliberately do NOT enter `Or` or `Not`.
        _ => {}
    }
}

fn extract_positive_const_bounds(
    cond: &Condition,
    var_name: &str,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
) -> (i128, i128) {
    let (lo, hi, has_lo, has_hi) = raw_positive_const_bounds(cond, var_name, let_terms);
    if lo > hi {
        // Contradictory positive single-event guard: no event matches, contribution is always 0.
        (0, 0)
    } else if has_lo && has_hi {
        // Always union with 0 for unmatched events.
        (lo.min(0), hi.max(0))
    } else {
        full_i64_bounds()
    }
}

fn extract_affine_shift_const_bounds(
    cond: &Condition,
    source_var: &str,
    bound_var: &str,
    shift: i128,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
) -> (i128, i128) {
    let (slo, shi, shas_lo, shas_hi) = raw_positive_const_bounds(cond, source_var, let_terms);
    let (blo, bhi, bhas_lo, bhas_hi) = raw_positive_const_bounds(cond, bound_var, let_terms);
    if slo > shi || blo > bhi {
        return (0, 0);
    }
    let mut lo = i128::from(i64::MIN);
    let mut hi = i128::from(i64::MAX);
    let mut has_lo = false;
    let mut has_hi = false;
    if shas_lo && let Some(v) = slo.checked_add(shift) {
        lo = lo.max(v.clamp(i128::from(i64::MIN), i128::from(i64::MAX)));
        has_lo = true;
    }
    if shas_hi && let Some(v) = shi.checked_add(shift) {
        hi = hi.min(v.clamp(i128::from(i64::MIN), i128::from(i64::MAX)));
        has_hi = true;
    }
    if bhas_lo {
        lo = lo.max(blo);
        has_lo = true;
    }
    if bhas_hi {
        hi = hi.min(bhi);
        has_hi = true;
    }
    if lo > hi {
        (0, 0)
    } else if has_lo && has_hi {
        (lo.min(0), hi.max(0))
    } else {
        full_i64_bounds()
    }
}

const fn flip_cmp_op(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Ge => CmpOp::Le,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::NotEq => CmpOp::NotEq,
    }
}

fn decompose_single_event_body(
    cond: &Condition,
    var_map: &BTreeMap<String, (SumFieldKey, i128)>,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
    st: &mut SumAnalyzerState<'_>,
) {
    if !st.box_eligible {
        return;
    }
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            decompose_single_event_body(left, var_map, let_terms, st);
            decompose_single_event_body(right, var_map, let_terms, st);
        }
        ConditionKind::Not { inner } => {
            // Walk under `Not` so every half-plane atom (including under negation) enters
            // `sum_half_plane_atoms`, guaranteeing every truth assignment is convex.
            decompose_single_event_body(inner, var_map, let_terms, st);
        }
        ConditionKind::Predicate(p) => decompose_predicate_atoms(p, var_map, let_terms, st),
        ConditionKind::Comparison { op, left, right } => {
            decompose_comparison_atoms(*op, left, right, var_map, let_terms, st);
        }
        ConditionKind::Formerly { .. }
        | ConditionKind::Previous { .. }
        | ConditionKind::Since { .. }
        | ConditionKind::Exists { .. }
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. }
        | ConditionKind::Refine { .. } => {
            st.reject_box("non-single-event construct inside aggregate or formerly body");
        }
    }
}

fn decompose_predicate_atoms(
    pred: &Predicate,
    var_map: &BTreeMap<String, (SumFieldKey, i128)>,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
    st: &mut SumAnalyzerState<'_>,
) {
    let sig_id = format!("{:?}::{:?}::{:?}", pred.namespace, pred.action, pred.kind);
    let shadowed: BTreeSet<String> = if let_terms.is_empty() {
        BTreeSet::new()
    } else {
        var_map.keys().cloned().collect()
    };
    for arg in &pred.args {
        let path = arg.field_path();
        let field_key = SumFieldKey {
            namespace: pred.namespace.clone(),
            action: pred.action.clone(),
            kind: pred.kind.clone(),
            field_path: path.clone(),
        };
        let is_sum_field = st.distinct_sum_fields.contains(&field_key);

        let resolved: Cow<'_, TemporalTerm> = match &arg.value {
            TemporalTerm::Var(v) if var_map.contains_key(v) => Cow::Borrowed(&arg.value),
            other if let_terms.is_empty() => Cow::Borrowed(other),
            other => {
                let mut budget = MAX_LET_SUBST_NODES;
                let Some(subst) = substitute_let_term(other, let_terms, &shadowed, &mut budget)
                else {
                    st.reject_box(format!(
                        "let-binding expansion exceeded budget on predicate field {}",
                        path.join(".")
                    ));
                    return;
                };
                Cow::Owned(subst)
            }
        };

        match resolved.as_ref() {
            TemporalTerm::Var(v) => {
                if let Some((bound_fk, shift)) = var_map.get(v) {
                    if *bound_fk != field_key || *shift != 0 {
                        st.reject_box(format!(
                            "cross-field equality binding variable `{v}` to {}",
                            path.join(".")
                        ));
                        return;
                    }
                    // Direct binding site of the summed variable; presence is tracked separately.
                } else {
                    st.reject_box(format!("unbound variable `{v}` in single-event predicate"));
                    return;
                }
            }
            TemporalTerm::Wildcard => {
                if is_sum_field {
                    // Explicit presence check on a summed field requires tracking its presence bit.
                    st.fields_needing_presence_bit.insert(field_key);
                } else {
                    st.record_non_sum_pred(field_key.sig_key(), format!("pres|{sig_id}|{path:?}"));
                }
            }
            other => {
                if is_sum_field {
                    let Some(rhs_key) = canonical_int_threshold_term(other) else {
                        st.reject_box(format!(
                            "unsupported literal/term on summed predicate field {}",
                            path.join(".")
                        ));
                        return;
                    };
                    st.fields_needing_presence_bit.insert(field_key.clone());
                    let fid = field_key.canonical_id();
                    if let TemporalTerm::Integer(c) = other {
                        record_bare_const_half_planes(&field_key, CmpOp::Eq, *c, st);
                    } else {
                        st.record_sum_half_plane(&field_key, format!("ge|{fid}|{rhs_key}"));
                        st.record_sum_half_plane(&field_key, format!("le|{fid}|{rhs_key}"));
                    }
                } else if is_event_independent_scalar_or_array(other) {
                    let val_key = canonical_scalar_key(other);
                    st.record_non_sum_pred(
                        field_key.sig_key(),
                        format!("eq|{sig_id}|{path:?}|{val_key}"),
                    );
                } else {
                    st.reject_box(format!(
                        "unsupported predicate argument on {}",
                        path.join(".")
                    ));
                    return;
                }
            }
        }
    }
}

fn decompose_comparison_atoms(
    op: CmpOp,
    left: &TemporalTerm,
    right: &TemporalTerm,
    var_map: &BTreeMap<String, (SumFieldKey, i128)>,
    let_terms: &BTreeMap<String, Option<TemporalTerm>>,
    st: &mut SumAnalyzerState<'_>,
) {
    let (left_cow, right_cow): (Cow<'_, TemporalTerm>, Cow<'_, TemporalTerm>) =
        if let_terms.is_empty() {
            (Cow::Borrowed(left), Cow::Borrowed(right))
        } else {
            let shadowed: BTreeSet<String> = var_map.keys().cloned().collect();
            let mut budget = MAX_LET_SUBST_NODES;
            let Some(l) = substitute_let_term(left, let_terms, &shadowed, &mut budget) else {
                st.reject_box("let-binding expansion exceeded budget in single-event comparison");
                return;
            };
            let Some(r) = substitute_let_term(right, let_terms, &shadowed, &mut budget) else {
                st.reject_box("let-binding expansion exceeded budget in single-event comparison");
                return;
            };
            (Cow::Owned(l), Cow::Owned(r))
        };
    let left = left_cow.as_ref();
    let right = right_cow.as_ref();
    let mut left_vars = Vec::new();
    let mut right_vars = Vec::new();
    if !collect_term_vars_checked(left, &mut left_vars)
        || !collect_term_vars_checked(right, &mut right_vars)
    {
        st.reject_box("aggregate or unexpanded macro placeholder inside single-event comparison");
        return;
    }

    if left_vars.is_empty() && right_vars.is_empty() {
        // Purely request-local comparison (constant for fixed terminal environment `h`).
        return;
    }

    // Check for the defining equality `b == a + c` of an AffineShift alias:
    // both sides refer to the exact same underlying field and define the alias itself.
    if op == CmpOp::Eq && is_affine_alias_def(left, right, var_map) {
        return;
    }

    let total_var_occs = left_vars.len().saturating_add(right_vars.len());
    if total_var_occs > 1 {
        st.reject_box("multi-variable, diagonal, or repeated-variable comparison on summed field");
        return;
    }

    let (var_side, thresh_side, norm_op) = if left_vars.len() == 1 {
        (left, right, op)
    } else {
        (right, left, flip_cmp_op(op))
    };

    let Some(var_name) = left_vars.first().or_else(|| right_vars.first()) else {
        return;
    };
    let Some((field_key, shift)) = var_map.get(var_name) else {
        st.reject_box(format!(
            "comparison references non-sum variable `{var_name}`"
        ));
        return;
    };

    let Some(rhs_key) = canonical_int_threshold_term(thresh_side) else {
        st.reject_box("summed variable compared against non-integer, array, or unsupported term");
        return;
    };

    let Some(lhs_expr_key) = extract_monotone_add_sub_key(var_side, var_name, field_key, *shift)
    else {
        st.reject_box("non-affine operator (e.g. multiplication) applied to summed variable");
        return;
    };

    st.fields_needing_presence_bit.insert(field_key.clone());

    let is_bare_unshifted =
        matches!(var_side, TemporalTerm::Var(v) if v == var_name) && *shift == 0;
    if is_bare_unshifted && let TemporalTerm::Integer(c) = thresh_side {
        record_bare_const_half_planes(field_key, norm_op, *c, st);
        return;
    }

    match norm_op {
        // `f(v) >= t` and `f(v) < t` are exact complements on present integers (1 cut).
        CmpOp::Ge | CmpOp::Lt => {
            st.record_sum_half_plane(field_key, format!("ge|{lhs_expr_key}|{rhs_key}"));
        }
        // `f(v) <= t` and `f(v) > t` are exact complements on present integers (1 cut).
        CmpOp::Le | CmpOp::Gt => {
            st.record_sum_half_plane(field_key, format!("le|{lhs_expr_key}|{rhs_key}"));
        }
        // Split `==` and `!=` into BOTH half-planes (2 cuts -> up to 3 intervals).
        CmpOp::Eq | CmpOp::NotEq => {
            st.record_sum_half_plane(field_key, format!("ge|{lhs_expr_key}|{rhs_key}"));
            st.record_sum_half_plane(field_key, format!("le|{lhs_expr_key}|{rhs_key}"));
        }
    }
}

/// Normalizes integer-constant half-planes on bare `v` so `v > 9`, `v >= 10`, `v < 10`,
/// and `v <= 9` all collapse to the single canonical atom `ge|fid|int:10`.
fn record_bare_const_half_planes(
    field_key: &SumFieldKey,
    op: CmpOp,
    c: i64,
    st: &mut SumAnalyzerState<'_>,
) {
    let fid = field_key.canonical_id();
    match op {
        CmpOp::Ge | CmpOp::Lt => {
            st.record_sum_half_plane(field_key, format!("ge|{fid}|int:{c}"));
        }
        CmpOp::Gt | CmpOp::Le => {
            if let Some(c_plus_1) = c.checked_add(1) {
                st.record_sum_half_plane(field_key, format!("ge|{fid}|int:{c_plus_1}"));
            } else {
                st.record_sum_half_plane(field_key, format!("le|{fid}|int:{c}"));
            }
        }
        CmpOp::Eq | CmpOp::NotEq => {
            st.record_sum_half_plane(field_key, format!("ge|{fid}|int:{c}"));
            if let Some(c_plus_1) = c.checked_add(1) {
                st.record_sum_half_plane(field_key, format!("ge|{fid}|int:{c_plus_1}"));
            } else {
                st.record_sum_half_plane(field_key, format!("le|{fid}|int:{c}"));
            }
        }
    }
}

fn is_affine_alias_def(
    left: &TemporalTerm,
    right: &TemporalTerm,
    var_map: &BTreeMap<String, (SumFieldKey, i128)>,
) -> bool {
    let check_dir = |lhs: &TemporalTerm, rhs: &TemporalTerm| -> bool {
        let TemporalTerm::Var(lv) = lhs else {
            return false;
        };
        let Some((lfk, lshift)) = var_map.get(lv) else {
            return false;
        };
        let Some((rv, c)) = extract_var_plus_const(rhs, lv) else {
            return false;
        };
        let Some((rfk, rshift)) = var_map.get(&rv) else {
            return false;
        };
        lfk == rfk && *rshift == 0 && *lshift == c
    };
    check_dir(left, right) || check_dir(right, left)
}

/// Validates that `term` wraps a single occurrence of `var_name` using ONLY `Add` and `Sub`
/// against event-independent integer/context/scope expressions (strictly rejecting `Mul`,
/// arrays, decimals, strings, etc.). Under `clamp_64`, every such expression is monotone.
fn extract_monotone_add_sub_key(
    term: &TemporalTerm,
    var_name: &str,
    field_key: &SumFieldKey,
    shift: i128,
) -> Option<String> {
    match term {
        TemporalTerm::Var(v) if v == var_name => {
            let base = field_key.canonical_id();
            if shift == 0 {
                Some(base)
            } else {
                Some(format!("(+ {base} {shift})"))
            }
        }
        TemporalTerm::Arith {
            op: op @ (ArithOp::Add | ArithOp::Sub),
            left,
            right,
        } => {
            let l_has = term_mentions_any_var(left);
            let r_has = term_mentions_any_var(right);
            let op_s = op.token();
            match (l_has, r_has) {
                (true, false) => {
                    let lk = extract_monotone_add_sub_key(left, var_name, field_key, shift)?;
                    let rk = canonical_int_threshold_term(right)?;
                    Some(format!("({op_s} {lk} {rk})"))
                }
                (false, true) => {
                    let lk = canonical_int_threshold_term(left)?;
                    let rk = extract_monotone_add_sub_key(right, var_name, field_key, shift)?;
                    Some(format!("({op_s} {lk} {rk})"))
                }
                _ => None,
            }
        }
        // Strictly reject `ArithOp::Mul` and all non-affine terms touching `var_name`.
        _ => None,
    }
}

fn collect_term_vars_checked(term: &TemporalTerm, out: &mut Vec<String>) -> bool {
    match term {
        TemporalTerm::Var(v) => {
            out.push(v.clone());
            true
        }
        TemporalTerm::Arith { left, right, .. } => {
            collect_term_vars_checked(left, out) && collect_term_vars_checked(right, out)
        }
        TemporalTerm::Array(items) => items.iter().all(|i| collect_term_vars_checked(i, out)),
        TemporalTerm::Agg(_) | TemporalTerm::ParamRef(_) | TemporalTerm::BinderRef(_) => false,
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Wildcard => true,
    }
}

fn term_mentions_any_var(term: &TemporalTerm) -> bool {
    match term {
        TemporalTerm::Var(_) => true,
        TemporalTerm::Arith { left, right, .. } => {
            term_mentions_any_var(left) || term_mentions_any_var(right)
        }
        TemporalTerm::Array(items) => items.iter().any(term_mentions_any_var),
        _ => false,
    }
}

/// Validates and serializes a `var`-free integer threshold term (`Integer`, `ContextField`,
/// `ScopeField`, or `Arith` composed solely of them — constant for fixed terminal request `h`).
fn canonical_int_threshold_term(term: &TemporalTerm) -> Option<String> {
    match term {
        TemporalTerm::Integer(n) => Some(format!("int:{n}")),
        TemporalTerm::ContextField(p) => Some(format!("ctx:{p:?}")),
        TemporalTerm::ScopeField(p) => Some(format!("scope:{p:?}")),
        TemporalTerm::Arith { op, left, right } => {
            let l = canonical_int_threshold_term(left)?;
            let r = canonical_int_threshold_term(right)?;
            Some(format!("({} {l} {r})", op.token()))
        }
        // Reject arrays, strings, decimals, bools, entities, vars, aggregates, wildcards.
        _ => None,
    }
}

fn is_event_independent_scalar_or_array(term: &TemporalTerm) -> bool {
    match term {
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_) => true,
        TemporalTerm::Arith { left, right, .. } => {
            is_event_independent_scalar_or_array(left)
                && is_event_independent_scalar_or_array(right)
        }
        TemporalTerm::Array(items) => items.iter().all(is_event_independent_scalar_or_array),
        TemporalTerm::Var(_)
        | TemporalTerm::Wildcard
        | TemporalTerm::Agg(_)
        | TemporalTerm::ParamRef(_)
        | TemporalTerm::BinderRef(_) => false,
    }
}

fn canonical_scalar_key(term: &TemporalTerm) -> String {
    match term {
        TemporalTerm::Entity { ty, id } => format!("ent:{ty:?}::{id:?}"),
        TemporalTerm::Integer(n) => format!("int:{n}"),
        TemporalTerm::Decimal(d) => format!("dec:{d:?}"),
        TemporalTerm::String(s) => format!("str:{s:?}"),
        TemporalTerm::Bool(b) => format!("bool:{b}"),
        TemporalTerm::ContextField(p) => format!("ctx:{p:?}"),
        TemporalTerm::ScopeField(p) => format!("scope:{p:?}"),
        TemporalTerm::Arith { op, left, right } => format!(
            "({} {} {})",
            op.token(),
            canonical_scalar_key(left),
            canonical_scalar_key(right)
        ),
        TemporalTerm::Array(items) => {
            let parts: Vec<String> = items.iter().map(canonical_scalar_key).collect();
            format!("arr:[{}]", parts.join(","))
        }
        TemporalTerm::Wildcard => "*".to_string(),
        other => format!("{other:?}"),
    }
}

fn bound_abs_magnitude_u64(lo: i128, hi: i128) -> u64 {
    if lo > hi {
        // Guard against malformed caller-supplied inverted interval.
        return I64_MIN_ABS_U64;
    }
    let eff_lo = lo.min(0);
    let eff_hi = hi.max(0);
    let mag = eff_lo.unsigned_abs().max(eff_hi.unsigned_abs());
    u64::try_from(mag).unwrap_or(u64::MAX)
}

/// Computes the sound Tier-2 flat multiplicity bound `SoundFlatBound` combining the
/// Eisenbrand–Shmonin integer-cone bound `J_cert` with either `ExistsCountFinite`
/// (when `sum_features == 0`) or `ConvexBox` (`J_box`, when `sum_features > 0` and all
/// Convex Integer Box preconditions hold).
pub fn compute_sound_flat_bound(
    spec: &QueryContributionSpec,
    box_analysis: &ConvexBoxAnalysis,
) -> SoundFlatBound {
    let mut notes = Vec::new();
    let effective_sides = spec.side_count.max(1);
    let side_vis_dims = usize::from(effective_sides > 1).saturating_mul(effective_sides);

    if spec.bucket_count == 0
        && spec.exists_count_features == 0
        && spec.sum_features == 0
        && spec.extra_features == 0
    {
        let j_cert = compute_integer_cone_j(1, 1);
        notes.push("zero buckets and zero temporal features; ZeroHistory exact".into());
        return SoundFlatBound {
            dimension_d: 1,
            delta_cert: 1,
            j_cert,
            j_box: None,
            full_slots_j: 0,
            certificate: BoundCertificate::ZeroHistory,
            notes,
        };
    }

    // When `side_count > 1`, each shared `exists_count` and `sum` feature yields an independent
    // per-side coordinate `vis_s(e) * f_k(e)`. When `side_count == 1`, `effective_sides == 1` and
    // `side_vis_dims == 0`, preserving exact single-side dimensions.
    let scaled_leaf_features = effective_sides
        .saturating_mul(spec.exists_count_features.saturating_add(spec.sum_features));
    let dimension_d = 1usize
        .saturating_add(spec.bucket_count)
        .saturating_add(scaled_leaf_features)
        .saturating_add(spec.extra_features)
        .saturating_add(side_vis_dims);

    let buckets = spec.bucket_count.max(1);

    if spec.sum_features == 0 {
        let delta_cert = 1u64;
        let j_cert = compute_integer_cone_j(dimension_d, delta_cert).max(1);
        // For pure 0/1 exists/count vectors, identical (bucket, feature-bits, side-vis-bits)
        // have identical contribution columns regardless of event signature; for `side_count > 1`,
        // `2^{side_vis_dims}` covers all `2^{side_count}` visibility subsets (the `2^{side_count}-1`
        // non-empty subsets plus invisible events).
        let total_features = spec
            .exists_count_features
            .saturating_add(spec.extra_features)
            .saturating_add(side_vis_dims);
        if total_features <= MAX_EXISTS_COUNT_TIGHTEN_FEATURES {
            let cap = buckets.saturating_mul(1usize << total_features).max(1);
            if cap < j_cert {
                notes.push(format!(
                    "pure exists/count tightened from J_cert={j_cert} to {buckets}*2^{total_features}={cap}"
                ));
                return SoundFlatBound {
                    dimension_d,
                    delta_cert,
                    j_cert,
                    j_box: None,
                    full_slots_j: cap,
                    certificate: BoundCertificate::ExistsCountFinite {
                        bucket_count: buckets,
                        feature_count: total_features,
                        full_slots_j: cap,
                    },
                    notes,
                };
            }
        }
        notes.push(format!(
            "pure exists/count using IntegerCone J_cert={j_cert} (d={dimension_d})"
        ));
        return SoundFlatBound {
            dimension_d,
            delta_cert,
            j_cert,
            j_box: None,
            full_slots_j: j_cert,
            certificate: BoundCertificate::IntegerCone {
                dimension_d,
                delta_cert,
                full_slots_j: j_cert,
            },
            notes,
        };
    }

    // Sum-bearing query: derive `delta_cert` strictly from proven single-event intervals.
    let mut delta_cert = 1u64;
    if spec.proven_sum_bounds.len() < spec.sum_features {
        delta_cert = I64_MIN_ABS_U64;
        notes.push(format!(
            "proven_sum_bounds has {} entries for {} sum features; fallback delta_cert=2^63",
            spec.proven_sum_bounds.len(),
            spec.sum_features
        ));
    }
    for &(lo, hi) in &spec.proven_sum_bounds {
        delta_cert = delta_cert.max(bound_abs_magnitude_u64(lo, hi));
    }
    let j_cert = compute_integer_cone_j(dimension_d, delta_cert).max(1);

    // Evaluate Convex Integer Box upper bound `J_box = sum_{C realizable} (s_C + 1)`
    // using per-signature predicate partitions, 1D `(k_r + 1)` interval counts (+1 absent
    // state when optional), and tightened nonempty dual-side visibility combinations.
    let box_result: Option<(usize, usize, usize, usize)> = if spec.has_distinct_value_agg
        || box_analysis.has_distinct_value_agg
    {
        notes.push("J_box disabled: value-based distinct aggregate shares query".into());
        None
    } else if spec.extra_features > 0 {
        notes.push(
            "J_box disabled: extra query-level features are outside leaf box analysis".into(),
        );
        None
    } else if !box_analysis.box_eligible {
        if let Some(reason) = &box_analysis.ineligible_reason {
            notes.push(format!("J_box disabled: {reason}"));
        } else {
            notes.push("J_box disabled: leaf box analysis marked ineligible".into());
        }
        None
    } else if box_analysis.sum_feature_count < spec.sum_features
        || box_analysis.distinct_sum_fields.is_empty()
    {
        notes.push("J_box disabled: box analysis does not cover all sum features in spec".into());
        None
    } else {
        compute_convex_box_slots(
            spec,
            box_analysis,
            buckets,
            effective_sides,
            j_cert,
            &mut notes,
        )
    };

    if let Some((realizable_classes, max_sum_fields_per_class, jb, max_sig_q)) = box_result {
        let full_slots_j = jb.min(j_cert).max(1);
        if jb < j_cert {
            notes.push(format!(
                "ConvexBox active: J_box={jb} < J_cert={j_cert} (classes={realizable_classes}, max_s={max_sum_fields_per_class}, max_sig_q={max_sig_q}, delta_cert={delta_cert})"
            ));
            SoundFlatBound {
                dimension_d,
                delta_cert,
                j_cert,
                j_box: Some(jb),
                full_slots_j,
                certificate: BoundCertificate::ConvexBox {
                    realizable_classes,
                    max_sum_fields_per_class,
                    j_box: jb,
                    j_cert,
                    full_slots_j,
                    delta_cert,
                },
                notes,
            }
        } else {
            notes.push(format!(
                "IntegerCone tighter than ConvexBox: J_cert={j_cert} <= J_box={jb} (delta_cert={delta_cert})"
            ));
            SoundFlatBound {
                dimension_d,
                delta_cert,
                j_cert,
                j_box: Some(jb),
                full_slots_j,
                certificate: BoundCertificate::IntegerCone {
                    dimension_d,
                    delta_cert,
                    full_slots_j,
                },
                notes,
            }
        }
    } else {
        notes.push(format!(
            "IntegerCone bound: J_cert={j_cert} (d={dimension_d}, delta_cert={delta_cert})"
        ));
        SoundFlatBound {
            dimension_d,
            delta_cert,
            j_cert,
            j_box: None,
            full_slots_j: j_cert,
            certificate: BoundCertificate::IntegerCone {
                dimension_d,
                delta_cert,
                full_slots_j: j_cert,
            },
            notes,
        }
    }
}

/// Computes `(realizable_classes, max_sum_fields_per_class, j_box, max_sig_q)` using
/// per-signature predicate partitions, 1D `k_r + 1` interval counts (`k_r + 2` when optional),
/// and nonempty side-visibility counts (dropping the mutually invisible `(false, ..., false)` cell).
fn compute_convex_box_slots(
    spec: &QueryContributionSpec,
    box_analysis: &ConvexBoxAnalysis,
    buckets: usize,
    effective_sides: usize,
    j_cert: usize,
    notes: &mut Vec<String>,
) -> Option<(usize, usize, usize, usize)> {
    let default_vis_states: u128 = if effective_sides <= 1 {
        1
    } else if effective_sides == 2 {
        // Nonempty `(vis_0, vis_1)` pairs: `(true, false)`, `(false, true)`, `(true, true)`.
        3
    } else if effective_sides <= MAX_CONVEX_BOX_Q_CELL {
        (1u128 << effective_sides) - 1
    } else {
        notes.push(format!(
            "J_box omitted: side_count={effective_sides} exceeds cap {MAX_CONVEX_BOX_Q_CELL}; falling back to J_cert={j_cert}"
        ));
        return None;
    };

    let (cells_per_bucket, slots_per_bucket, max_s, max_sig_q) = if box_analysis
        .has_per_sig_partition
    {
        let force_all_sum_optional =
            effective_sides > 1 && box_analysis.universe_side_count < effective_sides;
        let mut known_sigs: BTreeSet<&SigKey> = BTreeSet::new();
        known_sigs.extend(box_analysis.sum_fields_per_sig.keys());
        known_sigs.extend(box_analysis.non_sum_preds_per_sig.keys());
        known_sigs.extend(box_analysis.sum_field_cuts_per_sig.keys());
        known_sigs.extend(box_analysis.optional_sum_fields_per_sig.keys());
        if effective_sides == 2 {
            known_sigs.extend(box_analysis.dual_vis_states_per_sig.keys());
        }
        let sig_count = spec.distinct_signature_count.max(known_sigs.len()).max(1);
        let mut total_cells = 0u128;
        let mut total_slots = 0u128;
        let mut max_s = 0usize;
        let mut max_sig_q = 0usize;

        for sk in &known_sigs {
            let vis_states: u128 = if effective_sides == 2 {
                box_analysis
                    .dual_vis_states_per_sig
                    .get(*sk)
                    .map_or(default_vis_states, |&v| v as u128)
            } else {
                default_vis_states
            };
            if vis_states == 0 {
                continue;
            }
            let non_sum_cnt = box_analysis
                .non_sum_preds_per_sig
                .get(*sk)
                .map_or(0, BTreeSet::len);
            let sum_fields = box_analysis.sum_fields_per_sig.get(*sk);
            let cuts_map = box_analysis.sum_field_cuts_per_sig.get(*sk);
            let opt_set = box_analysis.optional_sum_fields_per_sig.get(*sk);

            let mut all_fields: BTreeSet<&Vec<String>> = BTreeSet::new();
            if let Some(sf) = sum_fields {
                all_fields.extend(sf.iter());
            }
            if let Some(cm) = cuts_map {
                all_fields.extend(cm.keys());
            }
            if let Some(os) = opt_set {
                all_fields.extend(os.iter());
            }
            let s_c = sum_fields.map_or(0, BTreeSet::len);
            let mut opt_cnt = 0usize;
            let mut cuts_cnt = 0usize;
            let mut field_prod = 1u128;
            for fp in &all_fields {
                let k_r = cuts_map.and_then(|m| m.get(*fp)).map_or(0, BTreeSet::len);
                let is_opt = force_all_sum_optional || opt_set.is_some_and(|s| s.contains(*fp));
                opt_cnt = opt_cnt.saturating_add(usize::from(is_opt));
                cuts_cnt = cuts_cnt.saturating_add(k_r);
                let Some(states) = (k_r as u128)
                    .checked_add(1)
                    .and_then(|n| n.checked_add(u128::from(is_opt)))
                else {
                    notes.push("J_box overflowed u128; falling back to J_cert".into());
                    return None;
                };
                let Some(next_prod) = field_prod.checked_mul(states) else {
                    notes.push("J_box overflowed u128; falling back to J_cert".into());
                    return None;
                };
                field_prod = next_prod;
            }
            let sig_q = non_sum_cnt.saturating_add(opt_cnt).saturating_add(cuts_cnt);
            if sig_q > MAX_CONVEX_BOX_Q_CELL {
                notes.push(format!(
                    "J_box omitted: per-signature q_cell={sig_q} exceeds cap {MAX_CONVEX_BOX_Q_CELL}; falling back to J_cert={j_cert}"
                ));
                return None;
            }
            max_sig_q = max_sig_q.max(sig_q);
            let Some(non_sum_states) = u32::try_from(non_sum_cnt)
                .ok()
                .and_then(|shift| 1u128.checked_shl(shift))
            else {
                notes.push("J_box overflowed u128; falling back to J_cert".into());
                return None;
            };
            let Some(sig_cells) = vis_states
                .checked_mul(non_sum_states)
                .and_then(|n| n.checked_mul(field_prod))
            else {
                notes.push("J_box overflowed u128; falling back to J_cert".into());
                return None;
            };
            let Some(sig_slots) = (s_c as u128)
                .checked_add(1)
                .and_then(|w| sig_cells.checked_mul(w))
            else {
                notes.push("J_box overflowed u128; falling back to J_cert".into());
                return None;
            };
            let (Some(next_cells), Some(next_slots)) = (
                total_cells.checked_add(sig_cells),
                total_slots.checked_add(sig_slots),
            ) else {
                notes.push("J_box overflowed u128; falling back to J_cert".into());
                return None;
            };
            total_cells = next_cells;
            total_slots = next_slots;
            max_s = max_s.max(s_c);
        }

        let unsummed = sig_count.saturating_sub(known_sigs.len()) as u128;
        let Some(extra_cells) = unsummed.checked_mul(default_vis_states) else {
            notes.push("J_box overflowed u128; falling back to J_cert".into());
            return None;
        };
        let (Some(total_cells), Some(total_slots)) = (
            total_cells.checked_add(extra_cells),
            total_slots.checked_add(extra_cells),
        ) else {
            notes.push("J_box overflowed u128; falling back to J_cert".into());
            return None;
        };
        (total_cells, total_slots, max_s, max_sig_q)
    } else {
        // Fallback for caller-constructed `ConvexBoxAnalysis` structs without per-signature maps.
        if box_analysis.q_cell_base > MAX_CONVEX_BOX_Q_CELL {
            notes.push(format!(
                "J_box omitted: q_cell={} exceeds cap {MAX_CONVEX_BOX_Q_CELL}; falling back to J_cert={j_cert}",
                box_analysis.q_cell_base
            ));
            return None;
        }
        let base_cells = (1u128 << box_analysis.q_cell_base).checked_mul(default_vis_states)?;
        let sig_count = spec
            .distinct_signature_count
            .max(box_analysis.sum_fields_per_sig.len())
            .max(1);
        let need_cross_side_opt =
            effective_sides > 1 && box_analysis.universe_side_count < effective_sides;
        if box_analysis.sum_fields_per_sig.is_empty() {
            let s = box_analysis.distinct_sum_fields.len();
            let opt_factor = if need_cross_side_opt {
                if box_analysis.q_cell_base.saturating_add(s) > MAX_CONVEX_BOX_Q_CELL {
                    notes.push(format!(
                        "J_box omitted: dual-side optionality exceeds cap {MAX_CONVEX_BOX_Q_CELL}; falling back to J_cert={j_cert}"
                    ));
                    return None;
                }
                1u128 << s
            } else {
                1u128
            };
            let per_sig = base_cells.checked_mul(opt_factor)?;
            let total_cells = (sig_count as u128).checked_mul(per_sig)?;
            let total_slots = total_cells.checked_mul((s as u128).checked_add(1)?)?;
            (total_cells, total_slots, s, box_analysis.q_cell_base)
        } else {
            let mut total_cells = 0u128;
            let mut total_slots = 0u128;
            let mut max_s = 0usize;
            for fields in box_analysis.sum_fields_per_sig.values() {
                let s_c = fields.len();
                let opt_factor = if need_cross_side_opt {
                    if box_analysis.q_cell_base.saturating_add(s_c) > MAX_CONVEX_BOX_Q_CELL {
                        notes.push(format!(
                            "J_box omitted: dual-side optionality exceeds cap {MAX_CONVEX_BOX_Q_CELL}; falling back to J_cert={j_cert}"
                        ));
                        return None;
                    }
                    1u128 << s_c
                } else {
                    1u128
                };
                let sig_cells = base_cells.checked_mul(opt_factor)?;
                let sig_slots = sig_cells.checked_mul((s_c as u128).checked_add(1)?)?;
                total_cells = total_cells.checked_add(sig_cells)?;
                total_slots = total_slots.checked_add(sig_slots)?;
                max_s = max_s.max(s_c);
            }
            let unsummed = sig_count.saturating_sub(box_analysis.sum_fields_per_sig.len()) as u128;
            let extra = unsummed.checked_mul(base_cells)?;
            total_cells = total_cells.checked_add(extra)?;
            total_slots = total_slots.checked_add(extra)?;
            (total_cells, total_slots, max_s, box_analysis.q_cell_base)
        }
    };

    let (Some(realizable_u128), Some(j_box_u128)) = (
        (buckets as u128).checked_mul(cells_per_bucket),
        (buckets as u128).checked_mul(slots_per_bucket),
    ) else {
        notes.push("J_box overflowed u128; falling back to J_cert".into());
        return None;
    };

    match (
        usize::try_from(realizable_u128),
        usize::try_from(j_box_u128),
    ) {
        (Ok(realizable), Ok(jb)) => Some((realizable, max_s, jb.max(1), max_sig_q)),
        _ => {
            notes.push("J_box overflowed usize; falling back to J_cert".into());
            None
        }
    }
}

/// Builds a lazy (`1 -> d -> full_slots_j`) or eager (`[full_slots_j]`) multiplicity slot
/// schedule strictly capped at `bound.full_slots_j` and carrying exact `bound.delta_cert`.
pub fn build_sound_slot_schedule(bound: &SoundFlatBound, lazy: bool) -> MultiplicitySlotSchedule {
    let d = bound.dimension_d.max(1);
    let delta = bound.delta_cert.max(1);
    let full_slots_j = bound.full_slots_j;
    let stages = if full_slots_j == 0 {
        Vec::new()
    } else if lazy {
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
    MultiplicitySlotSchedule {
        dimension_d: d,
        delta_bound: delta,
        full_slots_j,
        stages,
    }
}

// ---------------------------------------------------------------------------
// 3. F_mem0 (Memoryless-Left) Tight Small-Trace Classifier
// ---------------------------------------------------------------------------

/// Required truth-value polarity of a hoisted temporal leaf within the bad-state formula.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LeafPolarity {
    pub has_pos: bool,
    pub has_neg: bool,
}

impl LeafPolarity {
    pub const fn pos() -> Self {
        Self {
            has_pos: true,
            has_neg: false,
        }
    }

    pub const fn neg() -> Self {
        Self {
            has_pos: false,
            has_neg: true,
        }
    }

    pub const fn both() -> Self {
        Self {
            has_pos: true,
            has_neg: true,
        }
    }

    pub const fn flip(self) -> Self {
        Self {
            has_pos: self.has_neg,
            has_neg: self.has_pos,
        }
    }

    pub const fn merge(self, other: Self) -> Self {
        Self {
            has_pos: self.has_pos || other.has_pos,
            has_neg: self.has_neg || other.has_neg,
        }
    }

    pub const fn is_empty(self) -> bool {
        !self.has_pos && !self.has_neg
    }
}

fn collect_known_leaf_ids(bundle: &CompiledDogwoodBundle) -> BTreeSet<String> {
    let mut ids = BTreeSet::new();
    for leaf in bundle.executable_leaves() {
        ids.insert(leaf.id.clone());
    }
    for field in bundle.lowered().temporal_fields() {
        ids.insert(field.id.clone());
    }
    for field in bundle.lowered().nonrelativized_temporal_fields() {
        ids.insert(field.id.clone());
    }
    ids
}

/// Scans lowered Cedar policies to compute each hoisted temporal leaf's syntactic polarity
/// in `Allow` (when `invert_allow == false`, e.g. `check_always_denies` or `Disjoint`)
/// or `!Allow` (when `invert_allow == true`, e.g. `check_always_allows` or RHS of `Implies`).
///
/// `Permit` policies start positive and `Forbid` policies start negative before optional
/// inversion. Unknown non-monotone Cedar operators conservatively assign `LeafPolarity::both()`.
pub fn scan_bundle_leaf_polarities(
    bundle: &CompiledDogwoodBundle,
    invert_allow: bool,
) -> BTreeMap<String, LeafPolarity> {
    let known = collect_known_leaf_ids(bundle);
    let mut out = BTreeMap::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let base = match policy.effect() {
            Effect::Permit => LeafPolarity::pos(),
            Effect::Forbid => LeafPolarity::neg(),
        };
        let pol = if invert_allow { base.flip() } else { base };
        let core: &CorePolicy = policy.as_ref();
        if let Some(expr) = core.non_scope_constraints() {
            walk_cedar_expr_polarity(expr, pol, &known, &mut out);
        }
    }
    out
}

/// Computes leaf polarities for both sides of a dual-policy comparison bad-state formula:
/// - `Implies` (`A_lhs && !A_rhs`): `(lhs: false, rhs: true)`
/// - `Equivalent` (`A_lhs XOR A_rhs`): both sides bipolar (`Both`)
/// - `Disjoint` (`A_lhs && A_rhs`): `(lhs: false, rhs: false)`
pub fn scan_comparison_leaf_polarities(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    kind: ComparisonKind,
) -> (
    BTreeMap<String, LeafPolarity>,
    BTreeMap<String, LeafPolarity>,
) {
    match kind {
        ComparisonKind::Implies => (
            scan_bundle_leaf_polarities(lhs, false),
            scan_bundle_leaf_polarities(rhs, true),
        ),
        ComparisonKind::Equivalent => (
            all_leaves_bipolar(lhs.executable_leaves()),
            all_leaves_bipolar(rhs.executable_leaves()),
        ),
        ComparisonKind::Disjoint => (
            scan_bundle_leaf_polarities(lhs, false),
            scan_bundle_leaf_polarities(rhs, false),
        ),
    }
}

/// Marks every leaf as bipolar (`LeafPolarity::both()`), for unconstrained `CustomEnvQuery`
/// targets where leaf polarity is not restricted.
pub fn all_leaves_bipolar(leaves: &[ExecutableTemporalLeaf]) -> BTreeMap<String, LeafPolarity> {
    leaves
        .iter()
        .map(|leaf| (leaf.id.clone(), LeafPolarity::both()))
        .collect()
}

fn merge_leaf_pol(out: &mut BTreeMap<String, LeafPolarity>, id: &str, pol: LeafPolarity) {
    out.entry(id.to_string())
        .and_modify(|prev| *prev = prev.merge(pol))
        .or_insert(pol);
}

fn mark_all_subexpr_leaves_both(
    expr: &Expr,
    known: &BTreeSet<String>,
    out: &mut BTreeMap<String, LeafPolarity>,
) {
    let mut ids = BTreeSet::new();
    collect_all_leaf_ids_in_expr(expr, known, &mut ids);
    for id in ids {
        merge_leaf_pol(out, &id, LeafPolarity::both());
    }
}

fn as_bool_lit(expr: &Expr) -> Option<bool> {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::Bool(b)) => Some(*b),
        _ => None,
    }
}

fn walk_cedar_expr_polarity(
    expr: &Expr,
    pol: LeafPolarity,
    known: &BTreeSet<String>,
    out: &mut BTreeMap<String, LeafPolarity>,
) {
    match expr.expr_kind() {
        ExprKind::GetAttr { expr: base, attr }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && known.contains(attr.as_str()) =>
        {
            merge_leaf_pol(out, attr.as_str(), pol);
        }
        ExprKind::UnaryApp {
            op: UnaryOp::Not,
            arg,
        } => {
            walk_cedar_expr_polarity(arg, pol.flip(), known, out);
        }
        ExprKind::And { left, right } => {
            // Left operand is evaluated eagerly in Cedar; `false && _ ` short-circuits.
            if as_bool_lit(left) == Some(false) {
                return;
            }
            walk_cedar_expr_polarity(left, pol, known, out);
            walk_cedar_expr_polarity(right, pol, known, out);
        }
        ExprKind::Or { left, right } => {
            // `true || _` short-circuits in Cedar.
            if as_bool_lit(left) == Some(true) {
                return;
            }
            walk_cedar_expr_polarity(left, pol, known, out);
            walk_cedar_expr_polarity(right, pol, known, out);
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => match as_bool_lit(test_expr) {
            Some(true) => walk_cedar_expr_polarity(then_expr, pol, known, out),
            Some(false) => walk_cedar_expr_polarity(else_expr, pol, known, out),
            None => match (as_bool_lit(then_expr), as_bool_lit(else_expr)) {
                (Some(true), Some(false)) => {
                    walk_cedar_expr_polarity(test_expr, pol, known, out);
                }
                (Some(false), Some(true)) => {
                    walk_cedar_expr_polarity(test_expr, pol.flip(), known, out);
                }
                (Some(true), Some(true)) | (Some(false), Some(false)) => {
                    // Cedar evaluates `test_expr` eagerly even when both branches are identical
                    // boolean literals, so temporal leaves inside `test_expr` can affect errors.
                    mark_all_subexpr_leaves_both(test_expr, known, out);
                }
                (Some(true), None) => {
                    // `if c then true else e` == `c || e`
                    walk_cedar_expr_polarity(test_expr, pol, known, out);
                    walk_cedar_expr_polarity(else_expr, pol, known, out);
                }
                (None, Some(false)) => {
                    // `if c then t else false` == `c && t`
                    walk_cedar_expr_polarity(test_expr, pol, known, out);
                    walk_cedar_expr_polarity(then_expr, pol, known, out);
                }
                (Some(false), None) => {
                    // `if c then false else e` == `!c && e`
                    walk_cedar_expr_polarity(test_expr, pol.flip(), known, out);
                    walk_cedar_expr_polarity(else_expr, pol, known, out);
                }
                (None, Some(true)) => {
                    // `if c then t else true` == `!c || t`
                    walk_cedar_expr_polarity(test_expr, pol.flip(), known, out);
                    walk_cedar_expr_polarity(then_expr, pol, known, out);
                }
                (None, None) => {
                    walk_cedar_expr_polarity(test_expr, LeafPolarity::both(), known, out);
                    walk_cedar_expr_polarity(then_expr, pol, known, out);
                    walk_cedar_expr_polarity(else_expr, pol, known, out);
                }
            },
        },
        ExprKind::BinaryApp {
            op: BinaryOp::Eq,
            arg1,
            arg2,
        } => match (as_bool_lit(arg1), as_bool_lit(arg2)) {
            (Some(true), _) => walk_cedar_expr_polarity(arg2, pol, known, out),
            (_, Some(true)) => walk_cedar_expr_polarity(arg1, pol, known, out),
            (Some(false), _) => walk_cedar_expr_polarity(arg2, pol.flip(), known, out),
            (_, Some(false)) => walk_cedar_expr_polarity(arg1, pol.flip(), known, out),
            (None, None) => {
                mark_all_subexpr_leaves_both(arg1, known, out);
                mark_all_subexpr_leaves_both(arg2, known, out);
            }
        },
        _ => mark_all_subexpr_leaves_both(expr, known, out),
    }
}

/// Any rule (`Permit` or `Forbid`) that can raise a Cedar runtime error can flip the final
/// authorization outcome under both `DecisionMode::HostStrict` (where any rule error, including on
/// `Forbid`, fails closed to `Deny`) and `DecisionMode::CedarRaw` (where strict error propagation
/// evaluates `ERROR || true = ERROR`). Any temporal leaf appearing in a short-circuiting guard
/// position (`left` of `And`/`Or` or `test_expr` of `If`) of such a rule can control whether
/// `Err(r)` triggers, so we conservatively promote it to `LeafPolarity::both()`.
fn collect_error_guarded_leaves(
    bundle: &CompiledDogwoodBundle,
    known: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut errorable_rules = BTreeSet::new();
    for env in bundle.envs() {
        for rule in env.compiled_rules() {
            if rule.can_error_statically {
                errorable_rules.insert(rule.policy_id.as_str());
            }
        }
    }
    if errorable_rules.is_empty() {
        return BTreeSet::new();
    }
    let mut guarded = BTreeSet::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let pid: &str = policy.id().as_ref();
        if !errorable_rules.contains(pid) {
            continue;
        }
        let core: &CorePolicy = policy.as_ref();
        if let Some(expr) = core.non_scope_constraints() {
            collect_short_circuit_guard_leaves(expr, known, &mut guarded);
        }
    }
    guarded
}

fn collect_short_circuit_guard_leaves(
    expr: &Expr,
    known: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr.expr_kind() {
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            collect_all_leaf_ids_in_expr(left, known, out);
            collect_short_circuit_guard_leaves(right, known, out);
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            collect_all_leaf_ids_in_expr(test_expr, known, out);
            collect_short_circuit_guard_leaves(then_expr, known, out);
            collect_short_circuit_guard_leaves(else_expr, known, out);
        }
        ExprKind::UnaryApp { arg, .. } => {
            collect_short_circuit_guard_leaves(arg, known, out);
        }
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            collect_short_circuit_guard_leaves(arg1, known, out);
            collect_short_circuit_guard_leaves(arg2, known, out);
        }
        ExprKind::GetAttr { expr: inner, .. }
        | ExprKind::HasAttr { expr: inner, .. }
        | ExprKind::ExtHasAttr { expr: inner, .. } => {
            if !matches!(inner.expr_kind(), ExprKind::Var(Var::Context)) {
                collect_short_circuit_guard_leaves(inner, known, out);
            }
        }
        ExprKind::Like { expr: inner, .. } | ExprKind::Is { expr: inner, .. } => {
            collect_short_circuit_guard_leaves(inner, known, out);
        }
        ExprKind::Var(Var::Context) => {
            out.extend(known.iter().cloned());
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                collect_short_circuit_guard_leaves(elem, known, out);
            }
        }
        ExprKind::Record(fields) => {
            for val in fields.values() {
                collect_short_circuit_guard_leaves(val, known, out);
            }
        }
        ExprKind::ExtensionFunctionApp { args, .. } => {
            for arg in args.iter() {
                collect_short_circuit_guard_leaves(arg, known, out);
            }
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
    }
}

fn collect_all_leaf_ids_in_expr(expr: &Expr, known: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr.expr_kind() {
        ExprKind::GetAttr { expr: base, attr } | ExprKind::HasAttr { expr: base, attr } => {
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context)) {
                if known.contains(attr.as_str()) {
                    out.insert(attr.to_string());
                }
            } else {
                collect_all_leaf_ids_in_expr(base, known, out);
            }
        }
        ExprKind::ExtHasAttr { expr: base, attrs } => {
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context)) {
                if known.contains(attrs.head.as_str()) {
                    out.insert(attrs.head.to_string());
                }
            } else {
                collect_all_leaf_ids_in_expr(base, known, out);
            }
        }
        ExprKind::Var(Var::Context) => {
            // Any `Var(Context)` escaping outside direct `GetAttr`/`HasAttr`/`ExtHasAttr`
            // may alias hoisted temporal leaf fields dynamically.
            out.extend(known.iter().cloned());
        }
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            collect_all_leaf_ids_in_expr(left, known, out);
            collect_all_leaf_ids_in_expr(right, known, out);
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            collect_all_leaf_ids_in_expr(test_expr, known, out);
            collect_all_leaf_ids_in_expr(then_expr, known, out);
            collect_all_leaf_ids_in_expr(else_expr, known, out);
        }
        ExprKind::UnaryApp { arg, .. } => {
            collect_all_leaf_ids_in_expr(arg, known, out);
        }
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            collect_all_leaf_ids_in_expr(arg1, known, out);
            collect_all_leaf_ids_in_expr(arg2, known, out);
        }
        ExprKind::Like { expr: inner, .. } | ExprKind::Is { expr: inner, .. } => {
            collect_all_leaf_ids_in_expr(inner, known, out);
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                collect_all_leaf_ids_in_expr(elem, known, out);
            }
        }
        ExprKind::Record(fields) => {
            for val in fields.values() {
                collect_all_leaf_ids_in_expr(val, known, out);
            }
        }
        ExprKind::ExtensionFunctionApp { args, .. } => {
            for arg in args.iter() {
                collect_all_leaf_ids_in_expr(arg, known, out);
            }
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
    }
}

/// Tight small-trace completeness result for a query in $\mathcal{F}_{\rm mem0}$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Mem0Classification {
    /// Total expanded witness history-point obligation `m` (never deduplicated across DAG shares).
    pub expanded_occurrences_m: usize,
    /// Fixed prefix offset `s` for `DeploymentSchedule::LiveUpdate { switch_at: s }` (`0` otherwise).
    pub switch_offset_s: usize,
    /// Complete history-step bound `K = s + m` (total trace length including terminal is `K + 1`).
    pub complete_k: usize,
    /// `true` when `complete_k > k_cap` (callers should fall back rather than blindly unrolling).
    pub exceeds_expansion_cap: bool,
    pub notes: Vec<String>,
}

impl Mem0Classification {
    /// Converts this classification into a [`BoundCertificate::SmallTraceMem0`].
    pub const fn to_certificate(&self) -> BoundCertificate {
        BoundCertificate::SmallTraceMem0 {
            expanded_occurrences_m: self.expanded_occurrences_m,
            switch_offset_s: self.switch_offset_s,
            complete_k: self.complete_k,
        }
    }
}

/// Reason a policy/query cannot be classified into $\mathcal{F}_{\rm mem0}$.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Mem0RejectReason {
    UnsupportedOperator(&'static str),
    PlatformContractBreaksDeletionClosure,
    ExceedsCap,
    NegativeNestedTemporal,
    PositiveSinceNonLocalLeft,
    ArrivalGlobalRelativized,
    GlobalNonStrictMirror,
    CrossEventExistsBinder,
    ContainsAggOrTp,
    UnboundedWindow,
}

impl fmt::Display for Mem0RejectReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedOperator(op) => write!(f, "unsupported operator `{op}`"),
            Self::PlatformContractBreaksDeletionClosure => {
                f.write_str("platform-contract axioms break deletion closure required by F_mem0")
            }
            Self::ExceedsCap => {
                f.write_str("F_mem0 expanded obligation overflowed usize / exceeds cap")
            }
            Self::NegativeNestedTemporal => {
                f.write_str("nested temporal operator in negative polarity")
            }
            Self::PositiveSinceNonLocalLeft => {
                f.write_str("positive `since` left operand is not a local single-event condition")
            }
            Self::ArrivalGlobalRelativized => {
                f.write_str("Arrival clock with Global pin-relativized leaves breaks local mem0")
            }
            Self::GlobalNonStrictMirror => {
                f.write_str("Global pin-relativized leaves require MirrorMode::Strict")
            }
            Self::CrossEventExistsBinder => f.write_str("non-let `exists` binder"),
            Self::ContainsAggOrTp => f.write_str("contains aggregate expression or `tp` binder"),
            Self::UnboundedWindow => f.write_str("temporal window is non-concrete or unbounded"),
        }
    }
}

/// Computes the tight $\mathcal{F}_{\rm mem0}$ history-point obligation for `cond` under
/// `positive` polarity.
///
/// Always expands AST occurrences recursively without DAG deduplication (preventing the
/// 24-DAG-node -> 72-history-point soundness counterexample):
/// - Positive `And` sums branches; negative `And` (`!A || !B`) takes `max`.
/// - Positive `Or` takes `max`; negative `Or` (`!A && !B`) sums branches.
/// - Positive `Formerly`: `1 + cost(body, true)`; negative `Formerly` (local body): `0`.
/// - Positive `Previous`: `1 + cost(body, true)`; negative `Previous` (local body): `1`.
/// - Positive `Since` (local left): `1 + cost(right, true)`;
///   negative `Since` (local left & right): `1` (an out-of-window blocker blocks earlier anchors).
pub fn mem0_condition_cost(
    cond: &Condition,
    positive: bool,
) -> std::result::Result<usize, Mem0RejectReason> {
    let empty_lets = BTreeSet::new();
    mem0_walk_rec(cond, positive, &empty_lets, false)
}

/// Counts raw expanded temporal AST operator occurrences (`Formerly`, `Previous`, `Since`)
/// while checking exact $\mathcal{F}_{\rm mem0}$ membership. Never deduplicates shared
/// subformulas. Always satisfies `mem0_condition_cost(c, p) <= mem0_ast_occurrence_count(c, p)`.
pub fn mem0_ast_occurrence_count(
    cond: &Condition,
    positive: bool,
) -> std::result::Result<usize, Mem0RejectReason> {
    let empty_lets = BTreeSet::new();
    mem0_walk_rec(cond, positive, &empty_lets, true)
}

fn mem0_walk_rec(
    cond: &Condition,
    positive: bool,
    let_vars: &BTreeSet<String>,
    count_raw_occurrences: bool,
) -> std::result::Result<usize, Mem0RejectReason> {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            let lc = mem0_walk_rec(left, positive, let_vars, count_raw_occurrences)?;
            let rc = mem0_walk_rec(right, positive, let_vars, count_raw_occurrences)?;
            if count_raw_occurrences || positive {
                lc.checked_add(rc).ok_or(Mem0RejectReason::ExceedsCap)
            } else {
                Ok(lc.max(rc))
            }
        }
        ConditionKind::Or { left, right } => {
            let lc = mem0_walk_rec(left, positive, let_vars, count_raw_occurrences)?;
            let rc = mem0_walk_rec(right, positive, let_vars, count_raw_occurrences)?;
            if count_raw_occurrences || !positive {
                lc.checked_add(rc).ok_or(Mem0RejectReason::ExceedsCap)
            } else {
                Ok(lc.max(rc))
            }
        }
        ConditionKind::Not { inner } => {
            mem0_walk_rec(inner, !positive, let_vars, count_raw_occurrences)
        }
        ConditionKind::Formerly { within, body } => {
            if concrete_window_u64(within).is_none() {
                return Err(Mem0RejectReason::UnboundedWindow);
            }
            if positive {
                1usize
                    .checked_add(mem0_walk_rec(body, true, let_vars, count_raw_occurrences)?)
                    .ok_or(Mem0RejectReason::ExceedsCap)
            } else {
                check_local_single_event(body, let_vars, Mem0RejectReason::NegativeNestedTemporal)?;
                Ok(usize::from(count_raw_occurrences))
            }
        }
        ConditionKind::Previous { within, body } => {
            if concrete_window_u64(within).is_none() {
                return Err(Mem0RejectReason::UnboundedWindow);
            }
            if positive {
                1usize
                    .checked_add(mem0_walk_rec(body, true, let_vars, count_raw_occurrences)?)
                    .ok_or(Mem0RejectReason::ExceedsCap)
            } else {
                check_local_single_event(body, let_vars, Mem0RejectReason::NegativeNestedTemporal)?;
                Ok(1)
            }
        }
        ConditionKind::Since {
            left,
            within,
            right,
        } => {
            if concrete_window_u64(within).is_none() {
                return Err(Mem0RejectReason::UnboundedWindow);
            }
            if positive {
                check_local_single_event(
                    left,
                    let_vars,
                    Mem0RejectReason::PositiveSinceNonLocalLeft,
                )?;
                1usize
                    .checked_add(mem0_walk_rec(right, true, let_vars, count_raw_occurrences)?)
                    .ok_or(Mem0RejectReason::ExceedsCap)
            } else {
                check_local_single_event(left, let_vars, Mem0RejectReason::NegativeNestedTemporal)?;
                check_local_single_event(
                    right,
                    let_vars,
                    Mem0RejectReason::NegativeNestedTemporal,
                )?;
                Ok(1)
            }
        }
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                check_local_scalar_term(&arg.value, let_vars)?;
            }
            Ok(0)
        }
        ConditionKind::Comparison { left, right, .. } => {
            check_local_scalar_term(left, let_vars)?;
            check_local_scalar_term(right, let_vars)?;
            Ok(0)
        }
        ConditionKind::Exists { var, body } => {
            if var.ty == TemporalType::Timepoint {
                return Err(Mem0RejectReason::ContainsAggOrTp);
            }
            let Some(vname) = binder_slot_name(&var.slot) else {
                return Err(Mem0RejectReason::UnsupportedOperator("unexpanded-binder"));
            };
            let Some((bound_expr, rest)) = match_let_bind(vname, body) else {
                return Err(Mem0RejectReason::CrossEventExistsBinder);
            };
            check_local_scalar_term(bound_expr, let_vars)?;
            let mut next_lets = let_vars.clone();
            next_lets.insert(vname.to_string());
            let mut acc = 0usize;
            for c in rest {
                let cc = mem0_walk_rec(c, positive, &next_lets, count_raw_occurrences)?;
                acc = if count_raw_occurrences || positive {
                    acc.checked_add(cc).ok_or(Mem0RejectReason::ExceedsCap)?
                } else {
                    acc.max(cc)
                };
            }
            Ok(acc)
        }
        ConditionKind::Tp { .. } => Err(Mem0RejectReason::ContainsAggOrTp),
        ConditionKind::Call(_) => Err(Mem0RejectReason::UnsupportedOperator("call")),
        ConditionKind::SigilRef { .. } => Err(Mem0RejectReason::UnsupportedOperator("sigil-ref")),
        ConditionKind::Refine { .. } => Err(Mem0RejectReason::UnsupportedOperator("refine")),
    }
}

fn check_local_single_event(
    cond: &Condition,
    let_vars: &BTreeSet<String>,
    nested_temporal_reason: Mem0RejectReason,
) -> std::result::Result<(), Mem0RejectReason> {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            check_local_single_event(left, let_vars, nested_temporal_reason)?;
            check_local_single_event(right, let_vars, nested_temporal_reason)
        }
        ConditionKind::Not { inner } => {
            check_local_single_event(inner, let_vars, nested_temporal_reason)
        }
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                check_local_scalar_term(&arg.value, let_vars)?;
            }
            Ok(())
        }
        ConditionKind::Comparison { left, right, .. } => {
            check_local_scalar_term(left, let_vars)?;
            check_local_scalar_term(right, let_vars)
        }
        ConditionKind::Exists { var, body } => {
            if var.ty == TemporalType::Timepoint {
                return Err(Mem0RejectReason::ContainsAggOrTp);
            }
            let Some(vname) = binder_slot_name(&var.slot) else {
                return Err(Mem0RejectReason::UnsupportedOperator("unexpanded-binder"));
            };
            let Some((bound_expr, rest)) = match_let_bind(vname, body) else {
                return Err(Mem0RejectReason::CrossEventExistsBinder);
            };
            check_local_scalar_term(bound_expr, let_vars)?;
            let mut next_lets = let_vars.clone();
            next_lets.insert(vname.to_string());
            for c in rest {
                check_local_single_event(c, &next_lets, nested_temporal_reason)?;
            }
            Ok(())
        }
        ConditionKind::Formerly { .. }
        | ConditionKind::Previous { .. }
        | ConditionKind::Since { .. } => Err(nested_temporal_reason),
        ConditionKind::Tp { .. } => Err(Mem0RejectReason::ContainsAggOrTp),
        ConditionKind::Call(_) => Err(Mem0RejectReason::UnsupportedOperator("call")),
        ConditionKind::SigilRef { .. } => Err(Mem0RejectReason::UnsupportedOperator("sigil-ref")),
        ConditionKind::Refine { .. } => Err(Mem0RejectReason::UnsupportedOperator("refine")),
    }
}

fn check_local_scalar_term(
    term: &TemporalTerm,
    let_vars: &BTreeSet<String>,
) -> std::result::Result<(), Mem0RejectReason> {
    match term {
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Wildcard => Ok(()),
        TemporalTerm::Var(v) => {
            if let_vars.contains(v) {
                Ok(())
            } else {
                Err(Mem0RejectReason::CrossEventExistsBinder)
            }
        }
        TemporalTerm::Arith { left, right, .. } => {
            check_local_scalar_term(left, let_vars)?;
            check_local_scalar_term(right, let_vars)
        }
        TemporalTerm::Array(items) => {
            for item in items {
                check_local_scalar_term(item, let_vars)?;
            }
            Ok(())
        }
        TemporalTerm::Agg(_) => Err(Mem0RejectReason::ContainsAggOrTp),
        TemporalTerm::ParamRef(_) => Err(Mem0RejectReason::UnsupportedOperator("param-ref")),
        TemporalTerm::BinderRef(_) => Err(Mem0RejectReason::UnsupportedOperator("binder-ref")),
    }
}

/// Computes the expanded $\mathcal{F}_{\rm mem0}$ cost for one side of a query.
///
/// When `EngineMode::Global` runs with universal symmetric pins (`has_partition_keys`),
/// Dogwood's relativization pass (`event_schema::relativize`) rewrites `previous` into
/// `tp`-ordered `formerly` and general `since` into a `count == count` equality inside
/// `bundle.executable_leaves()`. Under monotonic clocks (`Nondecreasing` / `StrictTicks`)
/// and `MirrorMode::Strict`, Theorem 1 establishes verdict equivalence with the
/// pin-injected `nonrelativized_temporal_fields()` evaluated over the `μ`-visible
/// sub-trace, so we inspect `nonrelativized_temporal_fields()` in that proven case.
/// Under `Arrival` or non-`Strict` mirror, `Global` relativization is rejected.
fn classify_mem0_side(
    bundle: &CompiledDogwoodBundle,
    polarities: &BTreeMap<String, LeafPolarity>,
    has_partition_keys: bool,
    config: &AnalysisConfig,
    side_label: &str,
    notes: &mut Vec<String>,
) -> std::result::Result<usize, Mem0RejectReason> {
    let bundle_has_pks = !bundle.lowered().partition_keys().is_empty();
    let effective_has_pks = has_partition_keys || bundle_has_pks;
    let is_global_relativized = (config.engine_mode == EngineMode::Global && effective_has_pks)
        || (bundle.engine_mode() == EngineMode::Global && bundle_has_pks);

    if is_global_relativized {
        if config.clock == ClockDiscipline::Arrival {
            return Err(Mem0RejectReason::ArrivalGlobalRelativized);
        }
        if config.mirror != MirrorMode::Strict {
            return Err(Mem0RejectReason::GlobalNonStrictMirror);
        }
    }

    let known = collect_known_leaf_ids(bundle);
    // Error-guard promotion applies under both `HostStrict` and `CedarRaw`:
    // `HostStrict` fails closed on any rule error (`Permit` or `Forbid`), and
    // `CedarRaw` strictly propagates `ERROR || true = ERROR`.
    let error_guarded = collect_error_guarded_leaves(bundle, &known);

    let leaf_pairs: Vec<(&str, &Condition)> = if is_global_relativized {
        notes.push(format!(
            "{side_label}: Global localization equivalence holds (monotonic clock + Strict mirror); inspecting nonrelativized_temporal_fields"
        ));
        bundle
            .lowered()
            .nonrelativized_temporal_fields()
            .map(|f| (f.id.as_str(), &f.condition.condition))
            .collect()
    } else {
        bundle
            .executable_leaves()
            .iter()
            .map(|l| (l.id.as_str(), &l.condition))
            .collect()
    };

    let mut total_m = 0usize;
    for (leaf_id, cond) in leaf_pairs {
        let base_pol = polarities.get(leaf_id).copied().unwrap_or_default();
        let pol = if error_guarded.contains(leaf_id) {
            if base_pol != LeafPolarity::both() {
                notes.push(format!(
                    "{side_label}: leaf `{leaf_id}` guards a statically errorable rule under {:?}; promoted to bipolar",
                    config.decision_mode
                ));
            }
            LeafPolarity::both()
        } else if base_pol.is_empty() {
            continue;
        } else {
            base_pol
        };

        // In any single trace, a terminal hoisted leaf takes one truth value (`true` or `false`),
        // so when bipolar we validate both polarities and take `max(cost(true), cost(false))`.
        let leaf_cost = match (pol.has_pos, pol.has_neg) {
            (true, false) => mem0_condition_cost(cond, true)?,
            (false, true) => mem0_condition_cost(cond, false)?,
            (true, true) => {
                let cp = mem0_condition_cost(cond, true)?;
                let cn = mem0_condition_cost(cond, false)?;
                cp.max(cn)
            }
            (false, false) => 0,
        };
        total_m = total_m
            .checked_add(leaf_cost)
            .ok_or(Mem0RejectReason::ExceedsCap)?;
    }

    Ok(total_m)
}

/// Classifies a single-bundle query into $\mathcal{F}_{\rm mem0}$ using the exact leaf
/// polarities of the bad-state formula.
pub fn classify_mem0_single(
    bundle: &CompiledDogwoodBundle,
    polarities: &BTreeMap<String, LeafPolarity>,
    has_partition_keys: bool,
    config: &AnalysisConfig,
    k_cap: usize,
) -> std::result::Result<Mem0Classification, Mem0RejectReason> {
    if config.tier2.platform_contract.is_any_enabled() {
        return Err(Mem0RejectReason::PlatformContractBreaksDeletionClosure);
    }
    let mut notes = Vec::new();
    let m = classify_mem0_side(
        bundle,
        polarities,
        has_partition_keys,
        config,
        "single",
        &mut notes,
    )?;
    let exceeds_expansion_cap = m > k_cap;
    notes.push(format!(
        "F_mem0 single-side bound: m={m}, complete_k={m}, cap={k_cap}, exceeds_cap={exceeds_expansion_cap}"
    ));
    Ok(Mem0Classification {
        expanded_occurrences_m: m,
        switch_offset_s: 0,
        complete_k: m,
        exceeds_expansion_cap,
        notes,
    })
}

/// Classifies a dual-bundle comparison query into $\mathcal{F}_{\rm mem0}$.
///
/// Tracks left and right side obligations independently without merging leaf sets
/// (`m_total = m_lhs + m_rhs`), because distinct per-side visibility masks can require
/// distinct direct visible predecessors or `since` blockers on the shared raw trace.
/// Under `DeploymentSchedule::LiveUpdate { switch_at }`, adds `switch_at` to preserve
/// the pre-switch prefix so post-switch indices remain `>= switch_at`.
#[allow(clippy::too_many_arguments)]
pub fn classify_mem0_pair(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    lhs_pols: &BTreeMap<String, LeafPolarity>,
    rhs_pols: &BTreeMap<String, LeafPolarity>,
    lhs_has_pks: bool,
    rhs_has_pks: bool,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
    k_cap: usize,
) -> std::result::Result<Mem0Classification, Mem0RejectReason> {
    if config.tier2.platform_contract.is_any_enabled() {
        return Err(Mem0RejectReason::PlatformContractBreaksDeletionClosure);
    }
    let mut notes = Vec::new();
    let m_lhs = classify_mem0_side(lhs, lhs_pols, lhs_has_pks, config, "lhs", &mut notes)?;
    let m_rhs = classify_mem0_side(rhs, rhs_pols, rhs_has_pks, config, "rhs", &mut notes)?;
    let m_total = m_lhs
        .checked_add(m_rhs)
        .ok_or(Mem0RejectReason::ExceedsCap)?;
    let switch_offset_s = match schedule {
        DeploymentSchedule::ColdStart => 0,
        DeploymentSchedule::LiveUpdate { switch_at } => switch_at,
    };
    let complete_k = switch_offset_s
        .checked_add(m_total)
        .ok_or(Mem0RejectReason::ExceedsCap)?;
    let exceeds_expansion_cap = complete_k > k_cap;
    notes.push(format!(
        "F_mem0 dual-side bound: m_lhs={m_lhs}, m_rhs={m_rhs}, m_total={m_total}, switch_offset_s={switch_offset_s}, complete_k={complete_k}, cap={k_cap}, exceeds_cap={exceeds_expansion_cap}"
    ));
    Ok(Mem0Classification {
        expanded_occurrences_m: m_total,
        switch_offset_s,
        complete_k,
        exceeds_expansion_cap,
        notes,
    })
}

// ---------------------------------------------------------------------------
// 4. Honest QueryDomain Proof Scope & AWS Greenlight 6-Verdict Classifier
// ---------------------------------------------------------------------------

/// Returns the actual domain encoded by the current symbolic backends.
///
/// Until outer malformed-submission (`SubmitDomain`) and Cedar-conversion error
/// (`RequestDomain`) branches are encoded explicitly, symbolic proofs cover
/// `QueryDomain::TypedImageDomain` only.
pub const fn effective_symbolic_domain(_requested: QueryDomain) -> QueryDomain {
    QueryDomain::TypedImageDomain
}

/// Returns `true` when `requested` is wider than [`effective_symbolic_domain`].
pub fn domain_was_narrowed(requested: QueryDomain) -> bool {
    requested != QueryDomain::TypedImageDomain
}

/// Official AWS Greenlight 6-state verification verdict taxonomy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum GreenlightVerdict {
    Verified,
    VerifiedAssuming,
    VerifiedNotReplayed,
    HoldsOnlyForTheseSpellings,
    NotVerified,
    Inconclusive,
}

impl fmt::Display for GreenlightVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verified => f.write_str("Verified"),
            Self::VerifiedAssuming => f.write_str("Verified, assuming"),
            Self::VerifiedNotReplayed => f.write_str("Verified, not replayed"),
            Self::HoldsOnlyForTheseSpellings => f.write_str("Holds only for these spellings"),
            Self::NotVerified => f.write_str("Not verified"),
            Self::Inconclusive => f.write_str("Inconclusive"),
        }
    }
}

/// Returns `true` when `expr` is a string literal or a composite value (`Set`, `Record`,
/// conditional branch, or attribute projection of one) containing a string literal.
///
/// Ignores entity UID literals, entity tag keys (`hasTag`/`getTag`), attribute names, and
/// extension constructor strings such as `decimal("1.5")` or `ip("10.0.0.0/8")`.
fn expr_contains_string_literal(expr: &Expr) -> bool {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::String(_)) => true,
        ExprKind::Set(elems) => elems.iter().any(expr_contains_string_literal),
        ExprKind::Record(fields) => fields.values().any(expr_contains_string_literal),
        ExprKind::If {
            then_expr,
            else_expr,
            ..
        } => expr_contains_string_literal(then_expr) || expr_contains_string_literal(else_expr),
        ExprKind::GetAttr { expr: inner, .. } => expr_contains_string_literal(inner),
        ExprKind::Lit(_)
        | ExprKind::Var(_)
        | ExprKind::Slot(_)
        | ExprKind::Unknown(_)
        | ExprKind::And { .. }
        | ExprKind::Or { .. }
        | ExprKind::UnaryApp { .. }
        | ExprKind::BinaryApp { .. }
        | ExprKind::ExtensionFunctionApp { .. }
        | ExprKind::HasAttr { .. }
        | ExprKind::ExtHasAttr { .. }
        | ExprKind::Like { .. }
        | ExprKind::Is { .. } => false,
    }
}

fn temporal_cond_has_string_literal(cond: &Condition) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right }
        | ConditionKind::Or { left, right }
        | ConditionKind::Since { left, right, .. } => {
            temporal_cond_has_string_literal(left) || temporal_cond_has_string_literal(right)
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. }
        | ConditionKind::Exists { body: inner, .. } => temporal_cond_has_string_literal(inner),
        ConditionKind::Predicate(p) => p
            .args
            .iter()
            .any(|a| temporal_term_has_string_literal(&a.value)),
        ConditionKind::Comparison { left, right, .. } => {
            temporal_term_has_string_literal(left) || temporal_term_has_string_literal(right)
        }
        ConditionKind::Refine { base, fields, .. } => {
            temporal_cond_has_string_literal(base)
                || fields
                    .iter()
                    .any(|a| temporal_term_has_string_literal(&a.value))
        }
        ConditionKind::Tp { .. } | ConditionKind::Call(_) | ConditionKind::SigilRef { .. } => false,
    }
}

fn temporal_term_has_string_literal(term: &TemporalTerm) -> bool {
    match term {
        TemporalTerm::String(_) => true,
        TemporalTerm::Array(items) => items.iter().any(temporal_term_has_string_literal),
        TemporalTerm::Arith { left, right, .. } => {
            temporal_term_has_string_literal(left) || temporal_term_has_string_literal(right)
        }
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                temporal_cond_has_string_literal(body)
            }
            AggExprKind::Call(_) => false,
        },
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Var(_)
        | TemporalTerm::Wildcard
        | TemporalTerm::ParamRef(_)
        | TemporalTerm::BinderRef(_) => false,
    }
}

/// Scans lowered Cedar policies for exact string literal equality (`== "..."`, including
/// `!= "..."` lowered as `!(... == "...")`), `like` patterns, string-literal set/record
/// membership (`contains` / `containsAny` / `containsAll`, including nested `Set`/`Record`
/// expressions), and string literals inside `temporal { ... }` leaf conditions.
///
/// Ignores entity UID literals, entity tag keys (`hasTag`/`getTag`), and extension
/// constructor strings such as `decimal("1.5")` or `ip("10.0.0.0/8")`.
pub fn detect_policy_spelling_sensitivity(bundle: &CompiledDogwoodBundle) -> bool {
    for policy in bundle.lowered().as_cedar().policies() {
        let core: &CorePolicy = policy.as_ref();
        let Some(expr) = core.non_scope_constraints() else {
            continue;
        };
        for sub in expr.subexpressions() {
            match sub.expr_kind() {
                ExprKind::Like { .. } => return true,
                ExprKind::BinaryApp {
                    op:
                        BinaryOp::Eq
                        | BinaryOp::Contains
                        | BinaryOp::ContainsAny
                        | BinaryOp::ContainsAll,
                    arg1,
                    arg2,
                } if expr_contains_string_literal(arg1) || expr_contains_string_literal(arg2) => {
                    return true;
                }
                _ => {}
            }
        }
    }
    bundle
        .executable_leaves()
        .iter()
        .any(|leaf| temporal_cond_has_string_literal(&leaf.condition))
}

/// Maps an internal [`CheckOutcome`] to one of the 6 official AWS Greenlight verdicts.
///
/// - Bounded UNSAT (`TierLevel::Tier3BoundedK(_)` or any `bound_certificate` where
///   `!c.is_unbounded_complete()`) always yields `Inconclusive`.
/// - On universal queries (`is_existential_query == false`):
///   - Unbounded `Proved` -> `VerifiedAssuming` / `HoldsOnlyForTheseSpellings` / `Verified`.
///   - Replayed `Counterexample` -> `NotVerified`.
///   - Un-replayed `SymbolicSat` or `Unknown` -> `Inconclusive`.
/// - On existential / reachability queries (`is_existential_query == true`):
///   - Replayed `Counterexample` (witness found) -> `VerifiedAssuming` / `Verified`.
///   - Un-replayed `SymbolicSat` -> `VerifiedNotReplayed`.
///   - Unbounded `Proved` (proved unreachable) -> `NotVerified`.
///   - `Unknown` -> `Inconclusive`.
pub fn map_to_greenlight_verdict(
    outcome: &CheckOutcome,
    is_existential_query: bool,
    has_platform_or_domain_assumptions: bool,
    spelling_sensitive: bool,
) -> GreenlightVerdict {
    match outcome {
        CheckOutcome::Proved { scope } => {
            if matches!(scope.tier_used, TierLevel::Tier3BoundedK(_))
                || scope
                    .bound_certificate
                    .as_ref()
                    .is_some_and(|c| !c.is_unbounded_complete())
                || scope.is_phys_history_restricted()
            {
                return GreenlightVerdict::Inconclusive;
            }
            let effective_assumptions = has_platform_or_domain_assumptions
                || scope.is_domain_narrowed()
                || matches!(scope.provider_tier, ProviderModelTier::ContractOverApprox);
            if is_existential_query {
                if !scope.is_unbounded_global_proof() {
                    GreenlightVerdict::Inconclusive
                } else {
                    GreenlightVerdict::NotVerified
                }
            } else if effective_assumptions {
                GreenlightVerdict::VerifiedAssuming
            } else if spelling_sensitive {
                GreenlightVerdict::HoldsOnlyForTheseSpellings
            } else {
                GreenlightVerdict::Verified
            }
        }
        CheckOutcome::Counterexample { .. } => {
            if is_existential_query {
                if has_platform_or_domain_assumptions {
                    GreenlightVerdict::VerifiedAssuming
                } else {
                    GreenlightVerdict::Verified
                }
            } else {
                GreenlightVerdict::NotVerified
            }
        }
        CheckOutcome::SymbolicSat { .. } => {
            if is_existential_query {
                GreenlightVerdict::VerifiedNotReplayed
            } else {
                GreenlightVerdict::Inconclusive
            }
        }
        CheckOutcome::Unknown { .. } => GreenlightVerdict::Inconclusive,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bundle::LeafScopeConstraint;
    use crate::tier::ProofScope;
    use crate::witness::{TraceWitness, WitnessStatus};
    use dogwood_language::temporal_ast::{
        BinderSlot, Interval, NamedArg, TimeUnit, TypedBinder, WithinSpec,
    };

    fn parse_condition(src: &str) -> std::result::Result<Condition, String> {
        dogwood_language::temporal_ast::parse_condition(src).map_err(|e| e.to_string())
    }

    fn make_leaf(id: &str, condition: Condition) -> ExecutableTemporalLeaf {
        ExecutableTemporalLeaf {
            id: id.to_string(),
            content_hash: String::new(),
            relativized: false,
            body_span: 0..0,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            condition,
            horizon_secs: 3600,
        }
    }

    fn base_condition() -> std::result::Result<Condition, String> {
        parse_condition(r#"Owl::Action::"Transfer"::request{}"#)
    }

    fn dummy_witness() -> TraceWitness {
        TraceWitness {
            status: WitnessStatus::VerifiedReplay,
            schedule: DeploymentSchedule::ColdStart,
            events: Vec::new(),
            entities: Vec::new(),
            provider_observations: BTreeMap::new(),
            verdicts: Vec::new(),
        }
    }

    #[test]
    fn i64_min_magnitude_and_integer_cone_exact() {
        assert_eq!(I64_MIN_ABS_U64, 9_223_372_036_854_775_808);
        assert_eq!(
            u128::from(I64_MIN_ABS_U64),
            i128::from(i64::MIN).unsigned_abs()
        );
        assert_eq!(compute_integer_cone_j(1, 1), 4);
        assert_eq!(compute_integer_cone_j(5, 1), 50);
        assert_eq!(compute_integer_cone_j(5, I64_MIN_ABS_U64), 680);
        assert_eq!(compute_integer_cone_j(4, I64_MIN_ABS_U64), 536);
        assert_eq!(compute_integer_cone_j(usize::MAX, u64::MAX), usize::MAX);
    }

    #[test]
    fn bound_certificate_serde_kebab_case_tag() -> std::result::Result<(), serde_json::Error> {
        let cert = BoundCertificate::ConvexBox {
            realizable_classes: 4,
            max_sum_fields_per_class: 1,
            j_box: 8,
            j_cert: 536,
            full_slots_j: 8,
            delta_cert: I64_MIN_ABS_U64,
        };
        let json = serde_json::to_string(&cert)?;
        assert!(json.contains(r#""kind":"convex-box""#));
        let back: BoundCertificate = serde_json::from_str(&json)?;
        assert_eq!(back, cert);
        assert!(cert.is_unbounded_complete());
        assert!(!BoundCertificate::BoundedFallback { max_history_k: 8 }.is_unbounded_complete());
        Ok(())
    }

    #[test]
    fn sum_quota_09a_unpinned_yields_eight_slots_and_full_delta() -> std::result::Result<(), String>
    {
        let c1 = parse_condition(
            r#"exists (total: Long). ((sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"Transfer"::request{ input.user: context.input.user, input.amount: a } && tp(t)))) == total && total < 1000)"#,
        )?;
        let c2 = parse_condition(
            r#"exists (total: Long). ((sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"Transfer"::request{ input.user: context.input.user, input.amount: a } && tp(t)))) == total && total >= 1000)"#,
        )?;
        let leaves = vec![make_leaf("t0", c1), make_leaf("t1", c2)];
        let analysis = derive_proven_sum_field_bounds(&leaves);

        assert!(analysis.box_eligible);
        assert_eq!(analysis.sum_feature_count, 1);
        assert_eq!(analysis.distinct_sum_fields.len(), 1);
        assert_eq!(analysis.non_sum_atomic_preds.len(), 1);
        assert_eq!(analysis.sum_half_plane_atoms.len(), 0);
        assert_eq!(analysis.optional_sum_field_presence_bits, 0);
        assert_eq!(
            analysis.proven_sum_bounds,
            vec![(i128::from(i64::MIN), i128::from(i64::MAX))]
        );

        let spec = QueryContributionSpec {
            bucket_count: 2,
            exists_count_features: 0,
            sum_features: 1,
            side_count: 1,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: false,
            proven_sum_bounds: analysis.proven_sum_bounds.clone(),
        };
        let bound = compute_sound_flat_bound(&spec, &analysis);
        assert_eq!(bound.dimension_d, 4);
        assert_eq!(bound.delta_cert, I64_MIN_ABS_U64);
        assert_eq!(bound.j_cert, 536);
        assert_eq!(bound.j_box, Some(8));
        assert_eq!(bound.full_slots_j, 8);
        assert_eq!(
            bound.certificate,
            BoundCertificate::ConvexBox {
                realizable_classes: 4,
                max_sum_fields_per_class: 1,
                j_box: 8,
                j_cert: 536,
                full_slots_j: 8,
                delta_cert: I64_MIN_ABS_U64,
            }
        );

        let sched = build_sound_slot_schedule(&bound, true);
        assert_eq!(sched.full_slots_j, 8);
        assert_eq!(sched.delta_bound, I64_MIN_ABS_U64);
        assert_eq!(sched.stages, vec![1, 4, 8]);
        Ok(())
    }

    #[test]
    fn binary_carry_61_power_counterexample_never_shrinks_below_680()
    -> std::result::Result<(), String> {
        let base = base_condition()?;
        let sp = base.span;
        let pred = Condition {
            span: sp,
            kind: ConditionKind::Predicate(Predicate {
                span: sp,
                namespace: vec!["Owl".into(), "Action".into()],
                action: "E".into(),
                kind: "request".into(),
                args: vec![NamedArg {
                    name: "x".into(),
                    value: TemporalTerm::Var("x".into()),
                }],
            }),
        };
        let mut neq_chain = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::NotEq,
                left: TemporalTerm::Var("x".into()),
                right: TemporalTerm::ContextField(vec!["p0".into()]),
            },
        };
        for i in 1..61 {
            let rhs = Condition {
                span: sp,
                kind: ConditionKind::Comparison {
                    op: CmpOp::NotEq,
                    left: TemporalTerm::Var("x".into()),
                    right: TemporalTerm::ContextField(vec![format!("p{i}")]),
                },
            };
            neq_chain = Condition {
                span: sp,
                kind: ConditionKind::And {
                    left: Box::new(neq_chain),
                    right: Box::new(rhs),
                },
            };
        }
        let in_set = Condition {
            span: sp,
            kind: ConditionKind::Not {
                inner: Box::new(neq_chain),
            },
        };
        let gt_zero = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Gt,
                left: TemporalTerm::Var("x".into()),
                right: TemporalTerm::Integer(0),
            },
        };
        let inner = Condition {
            span: sp,
            kind: ConditionKind::And {
                left: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::And {
                        left: Box::new(pred),
                        right: Box::new(gt_zero),
                    },
                }),
                right: Box::new(in_set),
            },
        };
        let formerly_tp = Condition {
            span: sp,
            kind: ConditionKind::Formerly {
                within: WithinSpec::Concrete(Interval {
                    amount: 60,
                    unit: TimeUnit::Seconds,
                }),
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::And {
                        left: Box::new(inner),
                        right: Box::new(Condition {
                            span: sp,
                            kind: ConditionKind::Tp {
                                var: BinderSlot::Name("t".into()),
                            },
                        }),
                    },
                }),
            },
        };
        let sum_agg = AggExpr {
            span: sp,
            kind: AggExprKind::Sum {
                bound_var: BinderSlot::Name("x".into()),
                for_vars: vec![
                    TypedBinder {
                        slot: BinderSlot::Name("x".into()),
                        ty: TemporalType::Named(vec!["Long".into()]),
                    },
                    TypedBinder {
                        slot: BinderSlot::Name("t".into()),
                        ty: TemporalType::Timepoint,
                    },
                ],
                body: Box::new(formerly_tp),
            },
        };
        let top = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: TemporalTerm::Agg(Box::new(sum_agg)),
                right: TemporalTerm::ContextField(vec!["target".into()]),
            },
        };

        let analysis = derive_proven_sum_field_bounds(&[make_leaf("t0", top)]);
        assert!(analysis.sum_half_plane_atoms.len() >= 123);
        assert!(analysis.q_cell_base > MAX_CONVEX_BOX_Q_CELL);
        assert_eq!(
            analysis.proven_sum_bounds,
            vec![(i128::from(i64::MIN), i128::from(i64::MAX))]
        );

        let spec = QueryContributionSpec {
            bucket_count: 2,
            exists_count_features: 1,
            sum_features: 1,
            side_count: 1,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: false,
            proven_sum_bounds: analysis.proven_sum_bounds.clone(),
        };
        let bound = compute_sound_flat_bound(&spec, &analysis);
        assert_eq!(bound.dimension_d, 5);
        assert_eq!(bound.delta_cert, I64_MIN_ABS_U64);
        assert_eq!(bound.j_box, None);
        assert_eq!(bound.full_slots_j, 680);
        assert!(bound.full_slots_j >= 61);
        Ok(())
    }

    #[test]
    fn three_signature_counterexample_never_merges_below_three_slots() {
        let mut analysis = ConvexBoxAnalysis {
            sum_feature_count: 1,
            proven_sum_bounds: vec![(0, 4)],
            box_eligible: true,
            ..ConvexBoxAnalysis::default()
        };
        for act in ["S1", "S2", "S3"] {
            let fk = SumFieldKey {
                namespace: vec!["Owl".into(), "Action".into()],
                action: act.into(),
                kind: "request".into(),
                field_path: vec!["x".into()],
            };
            analysis.distinct_sum_fields.insert(fk.clone());
            analysis
                .sum_fields_per_sig
                .entry(fk.sig_key())
                .or_default()
                .insert(vec!["x".into()]);
        }
        let spec = QueryContributionSpec {
            bucket_count: 1,
            exists_count_features: 0,
            sum_features: 1,
            side_count: 1,
            extra_features: 0,
            distinct_signature_count: 3,
            has_distinct_value_agg: false,
            proven_sum_bounds: vec![(0, 4)],
        };
        let bound = compute_sound_flat_bound(&spec, &analysis);
        assert!(bound.full_slots_j >= 3);
        assert_eq!(bound.j_box, Some(6));
        assert!(matches!(
            bound.certificate,
            BoundCertificate::ConvexBox {
                realizable_classes: 3,
                max_sum_fields_per_class: 1,
                j_box: 6,
                ..
            }
        ));
    }

    #[test]
    fn positive_bounds_mul_diagonal_and_distinct_guards() -> std::result::Result<(), String> {
        let guarded = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"T"::request{ amount: a } && a >= 10 && a <= 500 && tp(t)))) >= 100"#,
        )?;
        let a_guarded = derive_proven_sum_field_bounds(&[make_leaf("t0", guarded)]);
        assert!(a_guarded.box_eligible);
        assert_eq!(a_guarded.proven_sum_bounds, vec![(0, 500)]);
        assert_eq!(a_guarded.optional_sum_field_presence_bits, 1);

        let one_sided = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"T"::request{ amount: a } && a >= 0 && tp(t)))) < 50"#,
        )?;
        let a_one = derive_proven_sum_field_bounds(&[make_leaf("t0", one_sided)]);
        assert_eq!(
            a_one.proven_sum_bounds,
            vec![(i128::from(i64::MIN), i128::from(i64::MAX))]
        );

        // Construct `a * 2 <= 10` directly as AST because the text parser currently rejects inline arithmetic in comparisons.
        let mut mul_cond = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"T"::request{ amount: a } && a <= 10 && tp(t)))) < 50"#,
        )?;
        if let ConditionKind::Comparison {
            left: TemporalTerm::Agg(ref mut agg),
            ..
        } = mul_cond.kind
            && let AggExprKind::Sum { ref mut body, .. } = agg.kind
            && let ConditionKind::Formerly {
                body: ref mut fbody,
                ..
            } = body.kind
            && let ConditionKind::And {
                left: ref mut pred_and_cmp,
                ..
            } = fbody.kind
            && let ConditionKind::And {
                right: ref mut cmp_node,
                ..
            } = pred_and_cmp.kind
            && let ConditionKind::Comparison { ref mut left, .. } = cmp_node.kind
        {
            *left = TemporalTerm::Arith {
                op: dogwood_language::temporal_ast::ArithOp::Mul,
                left: Box::new(TemporalTerm::Var("a".to_string())),
                right: Box::new(TemporalTerm::Integer(2)),
            };
        }
        let a_mul = derive_proven_sum_field_bounds(&[make_leaf("t0", mul_cond)]);
        assert!(!a_mul.box_eligible);

        let diag_cond = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"T"::request{ amount: a, fee: a } && tp(t)))) < 50"#,
        )?;
        let a_diag = derive_proven_sum_field_bounds(&[make_leaf("t0", diag_cond)]);
        assert!(!a_diag.box_eligible);

        let shared_1 = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"T"::request{ amount: a } && tp(t)))) < 50"#,
        )?;
        let shared_2 = parse_condition(
            r#"(sum x for (x: Long), (t: Timepoint). where (formerly within 24h (Owl::Action::"T"::request{ amount: x } && tp(t)))) < 500"#,
        )?;
        let a_shared =
            derive_proven_sum_field_bounds(&[make_leaf("t0", shared_1), make_leaf("t1", shared_2)]);
        assert!(a_shared.box_eligible);
        assert_eq!(a_shared.sum_feature_count, 2);
        assert_eq!(a_shared.distinct_sum_fields.len(), 1);

        let spec_distinct = QueryContributionSpec {
            bucket_count: 2,
            exists_count_features: 0,
            sum_features: 1,
            side_count: 1,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: true,
            proven_sum_bounds: vec![(0, 500)],
        };
        let bound_distinct = compute_sound_flat_bound(&spec_distinct, &a_guarded);
        assert_eq!(bound_distinct.j_box, None);
        assert_eq!(bound_distinct.delta_cert, 500);
        Ok(())
    }

    #[test]
    fn mem0_24_dag_nodes_expands_to_72_history_points_and_rejects_invalid()
    -> std::result::Result<(), String> {
        let base = base_condition()?;
        let sp = base.span;
        let top_true = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: TemporalTerm::Integer(1),
                right: TemporalTerm::Integer(1),
            },
        };
        let mut chain_d = top_true.clone();
        for _ in 0..8 {
            chain_d = Condition {
                span: sp,
                kind: ConditionKind::Previous {
                    within: WithinSpec::Concrete(Interval {
                        amount: 1,
                        unit: TimeUnit::Seconds,
                    }),
                    body: Box::new(chain_d),
                },
            };
        }

        let mut formula: Option<Condition> = None;
        for j in 1..=8i64 {
            let aj = Condition {
                span: sp,
                kind: ConditionKind::Predicate(Predicate {
                    span: sp,
                    namespace: vec!["Owl".into(), "Action".into()],
                    action: format!("A{j}"),
                    kind: "request".into(),
                    args: Vec::new(),
                }),
            };
            let pos_branch = Condition {
                span: sp,
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(Interval {
                        amount: 10 * j,
                        unit: TimeUnit::Seconds,
                    }),
                    body: Box::new(Condition {
                        span: sp,
                        kind: ConditionKind::And {
                            left: Box::new(aj.clone()),
                            right: Box::new(chain_d.clone()),
                        },
                    }),
                },
            };
            let neg_branch = Condition {
                span: sp,
                kind: ConditionKind::Not {
                    inner: Box::new(Condition {
                        span: sp,
                        kind: ConditionKind::Formerly {
                            within: WithinSpec::Concrete(Interval {
                                amount: 10 * j - 1,
                                unit: TimeUnit::Seconds,
                            }),
                            body: Box::new(aj),
                        },
                    }),
                },
            };
            let conj = Condition {
                span: sp,
                kind: ConditionKind::And {
                    left: Box::new(pos_branch),
                    right: Box::new(neg_branch),
                },
            };
            formula = Some(match formula {
                None => conj,
                Some(acc) => Condition {
                    span: sp,
                    kind: ConditionKind::And {
                        left: Box::new(acc),
                        right: Box::new(conj),
                    },
                },
            });
        }
        let Some(full) = formula else {
            return Err("expected non-empty conjunction".into());
        };
        assert_eq!(mem0_condition_cost(&full, true), Ok(72));
        assert_eq!(mem0_ast_occurrence_count(&full, true), Ok(80));

        // Professor's H+1 counterexample `(Y_1 true) S_H A` must be rejected.
        let phi_long = Condition {
            span: sp,
            kind: ConditionKind::Since {
                left: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Previous {
                        within: WithinSpec::Concrete(Interval {
                            amount: 1,
                            unit: TimeUnit::Seconds,
                        }),
                        body: Box::new(top_true),
                    },
                }),
                within: WithinSpec::Concrete(Interval {
                    amount: 3600,
                    unit: TimeUnit::Seconds,
                }),
                right: Box::new(base.clone()),
            },
        };
        assert_eq!(
            mem0_condition_cost(&phi_long, true),
            Err(Mem0RejectReason::PositiveSinceNonLocalLeft)
        );
        assert_eq!(
            mem0_condition_cost(&phi_long, false),
            Err(Mem0RejectReason::NegativeNestedTemporal)
        );

        // Negative `since` with local operands needs 1 blocker slot.
        let local_since = Condition {
            span: sp,
            kind: ConditionKind::Since {
                left: Box::new(base.clone()),
                within: WithinSpec::Concrete(Interval {
                    amount: 60,
                    unit: TimeUnit::Seconds,
                }),
                right: Box::new(base.clone()),
            },
        };
        assert_eq!(mem0_condition_cost(&local_since, true), Ok(1));
        assert_eq!(mem0_condition_cost(&local_since, false), Ok(1));

        // De Morgan on negative `And` picks max branch rather than summing.
        let nested_pos_f = Condition {
            span: sp,
            kind: ConditionKind::And {
                left: Box::new(local_since),
                right: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Formerly {
                        within: WithinSpec::Concrete(Interval {
                            amount: 60,
                            unit: TimeUnit::Seconds,
                        }),
                        body: Box::new(base),
                    },
                }),
            },
        };
        assert_eq!(mem0_condition_cost(&nested_pos_f, true), Ok(2));
        assert_eq!(mem0_condition_cost(&nested_pos_f, false), Ok(1));
        Ok(())
    }

    #[test]
    fn leaf_polarity_domain_and_greenlight_six_verdicts() {
        assert_eq!(LeafPolarity::pos().flip(), LeafPolarity::neg());
        assert_eq!(
            LeafPolarity::pos().merge(LeafPolarity::neg()),
            LeafPolarity::both()
        );
        assert_eq!(
            effective_symbolic_domain(QueryDomain::SubmitDomain),
            QueryDomain::TypedImageDomain
        );
        assert!(!domain_was_narrowed(QueryDomain::TypedImageDomain));
        assert!(domain_was_narrowed(QueryDomain::RequestDomain));
        assert!(domain_was_narrowed(QueryDomain::SubmitDomain));

        assert_eq!(GreenlightVerdict::Verified.to_string(), "Verified");
        assert_eq!(
            GreenlightVerdict::VerifiedAssuming.to_string(),
            "Verified, assuming"
        );
        assert_eq!(
            GreenlightVerdict::VerifiedNotReplayed.to_string(),
            "Verified, not replayed"
        );
        assert_eq!(
            GreenlightVerdict::HoldsOnlyForTheseSpellings.to_string(),
            "Holds only for these spellings"
        );
        assert_eq!(GreenlightVerdict::NotVerified.to_string(), "Not verified");
        assert_eq!(GreenlightVerdict::Inconclusive.to_string(), "Inconclusive");

        let cfg = AnalysisConfig::default();
        let exact_proved = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            ),
        };
        let bounded_proved = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier3BoundedK(8),
            ),
        };
        let sym_sat = CheckOutcome::SymbolicSat {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            ),
            required_len: 50_000,
            reason: "over replay budget".into(),
            witness: None,
        };
        let cex = CheckOutcome::Counterexample {
            witness: dummy_witness(),
        };
        let unk = CheckOutcome::Unknown {
            reason: "timeout".into(),
        };

        assert_eq!(
            map_to_greenlight_verdict(&exact_proved, false, false, false),
            GreenlightVerdict::Verified
        );
        assert_eq!(
            map_to_greenlight_verdict(&exact_proved, false, true, true),
            GreenlightVerdict::VerifiedAssuming
        );
        assert_eq!(
            map_to_greenlight_verdict(&exact_proved, false, false, true),
            GreenlightVerdict::HoldsOnlyForTheseSpellings
        );
        assert_eq!(
            map_to_greenlight_verdict(&bounded_proved, false, false, false),
            GreenlightVerdict::Inconclusive
        );
        assert_eq!(
            map_to_greenlight_verdict(&bounded_proved, true, false, false),
            GreenlightVerdict::Inconclusive
        );
        assert_eq!(
            map_to_greenlight_verdict(&cex, false, false, false),
            GreenlightVerdict::NotVerified
        );
        assert_eq!(
            map_to_greenlight_verdict(&cex, true, false, false),
            GreenlightVerdict::Verified
        );
        assert_eq!(
            map_to_greenlight_verdict(&exact_proved, true, false, false),
            GreenlightVerdict::NotVerified
        );
        assert_eq!(
            map_to_greenlight_verdict(&sym_sat, true, false, false),
            GreenlightVerdict::VerifiedNotReplayed
        );
        assert_eq!(
            map_to_greenlight_verdict(&sym_sat, false, false, false),
            GreenlightVerdict::Inconclusive
        );
        assert_eq!(
            map_to_greenlight_verdict(&unk, false, false, false),
            GreenlightVerdict::Inconclusive
        );

        let mut restricted_cfg = AnalysisConfig::default();
        restricted_cfg.tier2.max_phys_history = 0;
        let restricted_proved = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &restricted_cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            ),
        };
        assert_eq!(
            map_to_greenlight_verdict(&restricted_proved, false, false, false),
            GreenlightVerdict::Inconclusive
        );
        assert_eq!(
            map_to_greenlight_verdict(&restricted_proved, true, false, false),
            GreenlightVerdict::Inconclusive
        );

        let contract_proved = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::ContractOverApprox,
                TierLevel::Tier2ExactDecidable,
            ),
        };
        assert_eq!(
            map_to_greenlight_verdict(&contract_proved, true, false, false),
            GreenlightVerdict::Inconclusive
        );
        assert_eq!(
            map_to_greenlight_verdict(&contract_proved, false, false, false),
            GreenlightVerdict::VerifiedAssuming
        );
    }

    #[test]
    fn dual_side_integer_cone_scales_shared_features_by_side_count() {
        let analysis = ConvexBoxAnalysis {
            sum_feature_count: 3,
            proven_sum_bounds: vec![(0, 100), (0, 100), (0, 100)],
            box_eligible: false,
            ..ConvexBoxAnalysis::default()
        };
        let dual_spec = QueryContributionSpec {
            bucket_count: 2,
            exists_count_features: 1,
            sum_features: 3,
            side_count: 2,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: false,
            proven_sum_bounds: vec![(0, 100), (0, 100), (0, 100)],
        };
        let dual_bound = compute_sound_flat_bound(&dual_spec, &analysis);
        // 1 + bucket_count(2) + side_count(2) * (exists(1) + sum(3)) + extra(0) + side_vis_dims(2) = 13
        assert_eq!(dual_bound.dimension_d, 13);
        assert_eq!(dual_bound.full_slots_j, compute_integer_cone_j(13, 100));

        // Single-side dimension remains uninflated: 1 + 2 + 1 + 3 = 7.
        let single_spec = QueryContributionSpec {
            side_count: 1,
            ..dual_spec
        };
        let single_bound = compute_sound_flat_bound(&single_spec, &analysis);
        assert_eq!(single_bound.dimension_d, 7);
    }

    #[test]
    fn polarity_scanner_preserves_if_test_and_nested_guards() {
        use smol_str::SmolStr;
        use std::sync::Arc;

        let known = BTreeSet::from(["t0".to_string(), "t1".to_string(), "t2".to_string()]);
        let leaf = |name: &str| Expr::get_attr(Expr::var(Var::Context), SmolStr::new(name));

        // Identical bool branches must still mark `test_expr` leaves bipolar.
        let mut pols = BTreeMap::new();
        let if_const = Expr::ite(leaf("t0"), Expr::val(true), Expr::val(true));
        walk_cedar_expr_polarity(&if_const, LeafPolarity::pos(), &known, &mut pols);
        assert_eq!(pols.get("t0"), Some(&LeafPolarity::both()));

        // Short-circuit guards nested inside Set, Record, GetAttr, and HasAttr are collected.
        let guard_in_set = Expr::set([Expr::and(leaf("t0"), Expr::val(true))]);
        let mut rec_map = BTreeMap::new();
        rec_map.insert(SmolStr::new("k"), Expr::or(leaf("t1"), Expr::val(false)));
        let guard_in_rec = Expr::get_attr(Expr::record_arc(Arc::new(rec_map)), SmolStr::new("k"));
        let guard_in_has = Expr::has_attr(
            Expr::ite(leaf("t2"), Expr::var(Var::Context), Expr::var(Var::Context)),
            SmolStr::new("x"),
        );
        let mut guarded = BTreeSet::new();
        collect_short_circuit_guard_leaves(&guard_in_set, &known, &mut guarded);
        collect_short_circuit_guard_leaves(&guard_in_rec, &known, &mut guarded);
        collect_short_circuit_guard_leaves(&guard_in_has, &known, &mut guarded);
        assert!(guarded.contains("t0"));
        assert!(guarded.contains("t1"));
        assert!(guarded.contains("t2"));

        // Nested record/set string literal detection.
        let mut nested_rec = BTreeMap::new();
        nested_rec.insert(SmolStr::new("tag"), Expr::set([Expr::val("approved")]));
        assert!(expr_contains_string_literal(&Expr::record_arc(Arc::new(
            nested_rec
        ))));
        assert!(!expr_contains_string_literal(&Expr::set([Expr::val(
            42i64
        )])));
    }

    #[test]
    fn s25_indirect_context_var_promotes_all_known_leaves_to_both()
    -> std::result::Result<(), String> {
        use smol_str::SmolStr;

        let known = BTreeSet::from(["__temporal_0".to_string(), "__temporal_1".to_string()]);
        let ctx_flag = Expr::get_attr(Expr::var(Var::Context), SmolStr::new("flag"));
        let indirect_ctx = Expr::get_attr(
            Expr::ite(
                ctx_flag.clone(),
                Expr::var(Var::Context),
                Expr::var(Var::Context),
            ),
            SmolStr::new("__temporal_0"),
        );
        let mut pols = BTreeMap::new();
        walk_cedar_expr_polarity(&indirect_ctx, LeafPolarity::pos(), &known, &mut pols);
        assert_eq!(pols.get("__temporal_0"), Some(&LeafPolarity::both()));
        assert_eq!(pols.get("__temporal_1"), Some(&LeafPolarity::both()));

        // Direct non-leaf `context.flag` alongside direct leaf access preserves exact polarity.
        let direct = Expr::and(
            ctx_flag.clone(),
            Expr::get_attr(Expr::var(Var::Context), SmolStr::new("__temporal_0")),
        );
        let mut direct_pols = BTreeMap::new();
        walk_cedar_expr_polarity(&direct, LeafPolarity::pos(), &known, &mut direct_pols);
        assert_eq!(direct_pols.get("__temporal_0"), Some(&LeafPolarity::pos()));
        assert_eq!(direct_pols.get("__temporal_1"), None);

        // Bare `Var(Context)` inside a set promotes all known leaves.
        let mut set_pols = BTreeMap::new();
        walk_cedar_expr_polarity(
            &Expr::set([Expr::var(Var::Context)]),
            LeafPolarity::pos(),
            &known,
            &mut set_pols,
        );
        assert_eq!(set_pols.get("__temporal_0"), Some(&LeafPolarity::both()));
        assert_eq!(set_pols.get("__temporal_1"), Some(&LeafPolarity::both()));

        // Error-guard walker promotes all known leaves on indirect `context`, never on `context.flag`.
        let mut g_clean = BTreeSet::new();
        collect_short_circuit_guard_leaves(
            &Expr::and(ctx_flag, Expr::val(true)),
            &known,
            &mut g_clean,
        );
        assert!(g_clean.is_empty());

        let mut g_indirect = BTreeSet::new();
        collect_short_circuit_guard_leaves(
            &Expr::and(indirect_ctx, Expr::val(true)),
            &known,
            &mut g_indirect,
        );
        assert_eq!(g_indirect, known);

        // Direct `ExtHasAttr` (`context has input.amount`) does not promote unrelated leaves.
        let policy = cedar_policy::Policy::parse(
            None,
            r#"permit(principal, action, resource) when { context has input.amount };"#,
        )
        .map_err(|e| e.to_string())?;
        let core: &CorePolicy = policy.as_ref();
        if let Some(expr) = core.non_scope_constraints() {
            let mut ext_pols = BTreeMap::new();
            walk_cedar_expr_polarity(expr, LeafPolarity::pos(), &known, &mut ext_pols);
            assert!(ext_pols.is_empty());
        }
        Ok(())
    }

    #[test]
    fn s26_dual_side_cross_side_optional_summed_fields_allocate_presence_bits()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .map_err(|e| e.to_string())?;
        let cfg = AnalysisConfig::default();
        let schema_req = r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { a: Long, b: Long } },
                };
            }
        "#;
        let schema_opt = schema_req.replace("a: Long, b: Long", "a?: Long, b?: Long");
        let pol = r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
            when { temporal {
                sum_within(a, 1h, Owl::Action::"Transfer"::request{ input.a: a }) >= 1
                && sum_within(b, 1h, Owl::Action::"Transfer"::request{ input.b: b }) >= 1
            } };
        "#;
        let ps_req = PolicySchema::from_cedarschema_str(schema_req).map_err(|e| e.to_string())?;
        let ps_opt = PolicySchema::from_cedarschema_str(&schema_opt).map_err(|e| e.to_string())?;
        let lhs = CompiledDogwoodBundle::from_source(pol, &svc, &ps_req, &cfg)
            .map_err(|e| e.to_string())?;
        let rhs = CompiledDogwoodBundle::from_source(pol, &svc, &ps_opt, &cfg)
            .map_err(|e| e.to_string())?;
        let univ = EventUniverse::build(&[&lhs, &rhs], lhs.envs()[0].env());

        let mut leaves = lhs.executable_leaves().to_vec();
        leaves.extend_from_slice(rhs.executable_leaves());
        let analysis = derive_proven_sum_field_bounds_with_universe(&leaves, &univ);
        assert!(analysis.box_eligible);
        assert_eq!(analysis.optional_sum_field_presence_bits, 2);

        let sk = (
            vec!["Owl".to_string(), "Action".to_string()],
            "Transfer".to_string(),
            "request".to_string(),
        );
        assert_eq!(analysis.dual_vis_states_per_sig.get(&sk), Some(&3));
        let opt_fields = analysis
            .optional_sum_fields_per_sig
            .get(&sk)
            .ok_or("missing optional fields for Transfer")?;
        assert!(opt_fields.contains(&vec!["input".to_string(), "a".to_string()]));
        assert!(opt_fields.contains(&vec!["input".to_string(), "b".to_string()]));

        let spec = QueryContributionSpec {
            bucket_count: 1,
            exists_count_features: 0,
            sum_features: 2,
            side_count: 2,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: false,
            proven_sum_bounds: analysis.proven_sum_bounds.clone(),
        };
        let bound = compute_sound_flat_bound(&spec, &analysis);
        // 1 bucket * 3 vis states * (2 * 2 presence states) * (2 + 1) slots = 36.
        assert_eq!(bound.j_box, Some(36));
        Ok(())
    }

    #[test]
    fn s27_map_to_greenlight_verdict_downgrades_incomplete_bound_certificate() {
        let cfg = AnalysisConfig::default();
        let zero_incomplete = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 0 })),
        };
        assert_eq!(
            map_to_greenlight_verdict(&zero_incomplete, false, false, false),
            GreenlightVerdict::Inconclusive
        );
        assert_eq!(
            map_to_greenlight_verdict(&zero_incomplete, true, false, false),
            GreenlightVerdict::Inconclusive
        );

        let zero_complete = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        };
        assert_eq!(
            map_to_greenlight_verdict(&zero_complete, false, false, false),
            GreenlightVerdict::Verified
        );
        assert_eq!(
            map_to_greenlight_verdict(&zero_complete, true, false, false),
            GreenlightVerdict::NotVerified
        );
    }

    #[test]
    fn p4_per_signature_1d_interval_counts_and_dual_visibility_tightening()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        // 6 distinct half-plane cuts: `a >= 10` (1), `a <= 500` (1), `a != 100` (2), `a != 200` (2).
        let multi_thresh = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"Transfer"::request{ input.amount: a } && a >= 10 && a <= 500 && a != 100 && a != 200 && tp(t)))) >= 100"#,
        )?;
        let leaf = make_leaf("t0", multi_thresh);
        let a_opt = derive_proven_sum_field_bounds(std::slice::from_ref(&leaf));
        assert!(a_opt.box_eligible);
        assert_eq!(a_opt.sum_half_plane_atoms.len(), 6);
        assert_eq!(a_opt.optional_sum_field_presence_bits, 1);

        let spec = QueryContributionSpec {
            bucket_count: 2,
            exists_count_features: 0,
            sum_features: 1,
            side_count: 1,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: false,
            proven_sum_bounds: a_opt.proven_sum_bounds.clone(),
        };
        let b_opt = compute_sound_flat_bound(&spec, &a_opt);
        // Optional field with 6 cuts -> (6 + 1) + 1 = 8 states; 2 buckets * 8 * 2 = 32 (vs 512).
        assert_eq!(b_opt.j_box, Some(32));

        // Equality `a == 42` contributes 2 cuts -> 3 present intervals + 1 absent = 4 states.
        let eq_cond = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"Transfer"::request{ input.amount: a } && a == 42 && tp(t)))) >= 42"#,
        )?;
        let a_eq = derive_proven_sum_field_bounds(&[make_leaf("teq", eq_cond)]);
        assert_eq!(a_eq.sum_half_plane_atoms.len(), 2);
        let b_eq = compute_sound_flat_bound(
            &QueryContributionSpec {
                bucket_count: 1,
                ..spec.clone()
            },
            &a_eq,
        );
        assert_eq!(b_eq.j_box, Some(8));

        // Required field in schema drops the absent state: 6 + 1 = 7 intervals -> 2 * 7 * 2 = 28.
        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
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
            r#"permit(principal, action, resource);"#,
            &svc,
            &ps,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        let univ_single = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let a_req =
            derive_proven_sum_field_bounds_with_universe(std::slice::from_ref(&leaf), &univ_single);
        let b_req = compute_sound_flat_bound(&spec, &a_req);
        assert_eq!(b_req.j_box, Some(28));

        // Dual-side identical visibility -> 1 visible cell `(true, true)`, same 28 slots.
        let univ_dual_same = EventUniverse::build(&[&bundle, &bundle], bundle.envs()[0].env());
        let a_dual_same = derive_proven_sum_field_bounds_with_universe(
            std::slice::from_ref(&leaf),
            &univ_dual_same,
        );
        let b_dual_same = compute_sound_flat_bound(
            &QueryContributionSpec {
                side_count: 2,
                ..spec.clone()
            },
            &a_dual_same,
        );
        assert_eq!(b_dual_same.j_box, Some(28));

        // Dual-side differing partition keys -> 3 nonempty visible cells (drops `(false, false)`).
        let mut univ_dual_diff_pk = univ_dual_same;
        univ_dual_diff_pk.side_partition_keys[1].push(vec!["callerPrincipal".into()]);
        let a_dual_diff = derive_proven_sum_field_bounds_with_universe(&[leaf], &univ_dual_diff_pk);
        let b_dual_diff = compute_sound_flat_bound(
            &QueryContributionSpec {
                side_count: 2,
                ..spec
            },
            &a_dual_diff,
        );
        assert_eq!(b_dual_diff.j_box, Some(84));

        // Per-signature isolation: `Approve`'s non-sum pred does not multiply `Transfer`.
        let sum_tx = parse_condition(
            r#"(sum a for (a: Long), (t: Timepoint). where (formerly within 1h (Owl::Action::"Transfer"::request{ input.amount: a } && tp(t)))) >= 10"#,
        )?;
        let app_pred = parse_condition(
            r#"formerly within 1h Owl::Action::"Approve"::request{ input.role: "admin" }"#,
        )?;
        let a_iso =
            derive_proven_sum_field_bounds(&[make_leaf("s", sum_tx), make_leaf("a", app_pred)]);
        let b_iso = compute_sound_flat_bound(
            &QueryContributionSpec {
                bucket_count: 1,
                exists_count_features: 1,
                sum_features: 1,
                side_count: 1,
                extra_features: 0,
                distinct_signature_count: 2,
                has_distinct_value_agg: false,
                proven_sum_bounds: a_iso.proven_sum_bounds.clone(),
            },
            &a_iso,
        );
        // Transfer: 1 * (1 + 1) = 2; Approve: 2^1 * (0 + 1) = 2 -> total 4 (instead of 6).
        assert_eq!(b_iso.j_box, Some(4));
        Ok(())
    }

    #[test]
    fn p0_1_let_env_propagates_across_thirty_three_sum_leaves_and_convex_box()
    -> std::result::Result<(), String> {
        let mut leaves = Vec::with_capacity(33);
        let mut stats = crate::tier::FlatFragmentStats::default();
        for i in 1..=33 {
            let cond = parse_condition(&format!(
                r#"exists (k: Long). (k == {i} && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{{ input.tag: k, input.amt: v }} && v >= 0 && v <= 1 && tp(t)))) >= 1)"#
            ))?;
            assert!(crate::tier::analyze_flat_condition(&cond, &mut stats));
            leaves.push(make_leaf(&format!("s{i}"), cond));
        }
        assert_eq!(stats.sum_features(), 33);

        let analysis = derive_proven_sum_field_bounds(&leaves);
        assert_eq!(analysis.sum_feature_count, 33);
        assert_eq!(analysis.proven_sum_bounds.len(), 33);
        assert!(analysis.proven_sum_bounds.iter().all(|&b| b == (0, 1)));
        assert!(
            analysis.box_eligible,
            "unexpected ConvexBox rejection: {:?}",
            analysis.ineligible_reason
        );
        assert_eq!(analysis.non_sum_atomic_preds.len(), 33);

        let bound = compute_sound_flat_bound(
            &QueryContributionSpec {
                bucket_count: 2,
                exists_count_features: 0,
                sum_features: stats.sum_features(),
                side_count: 1,
                extra_features: 0,
                distinct_signature_count: 1,
                has_distinct_value_agg: false,
                proven_sum_bounds: analysis.proven_sum_bounds.clone(),
            },
            &analysis,
        );
        assert_eq!(bound.delta_cert, 1);
        assert!(bound.full_slots_j >= 33);

        // Two-leaf let-bound sum with unbounded `v` keeps active `ConvexBox` compression.
        let l1 = make_leaf(
            "l1",
            parse_condition(
                r#"exists (k: Long). (k == 1 && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{ input.tag: k, input.amt: v } && tp(t)))) >= 10)"#,
            )?,
        );
        let l2 = make_leaf(
            "l2",
            parse_condition(
                r#"exists (k: Long). (k == 2 && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{ input.tag: k, input.amt: v } && tp(t)))) >= 10)"#,
            )?,
        );
        let a2 = derive_proven_sum_field_bounds(&[l1, l2]);
        assert_eq!(a2.sum_feature_count, 2);
        assert!(a2.box_eligible);
        let b2 = compute_sound_flat_bound(
            &QueryContributionSpec {
                bucket_count: 2,
                exists_count_features: 0,
                sum_features: 2,
                side_count: 1,
                extra_features: 0,
                distinct_signature_count: 1,
                has_distinct_value_agg: false,
                proven_sum_bounds: a2.proven_sum_bounds.clone(),
            },
            &a2,
        );
        assert!(matches!(b2.certificate, BoundCertificate::ConvexBox { .. }));

        // Let-bound upper comparison threshold resolves constant interval `[0, 5]`.
        let let_bound_leaf = make_leaf(
            "hi",
            parse_condition(
                r#"exists (hi: Long). (hi == 5 && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{ input.amt: v } && v >= 0 && v <= hi && tp(t)))) >= 1)"#,
            )?,
        );
        let a_hi = derive_proven_sum_field_bounds(&[let_bound_leaf]);
        assert!(a_hi.box_eligible);
        assert_eq!(a_hi.proven_sum_bounds, vec![(0, 5)]);

        // Outer `let v` shadowed by inner `sum v` binder deduplicates to 1 feature.
        let sh1 = make_leaf(
            "sh1",
            parse_condition(
                r#"exists (v: Long). (v == 1 && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{ input.amt: v } && tp(t)))) >= 1)"#,
            )?,
        );
        let sh2 = make_leaf(
            "sh2",
            parse_condition(
                r#"exists (v: Long). (v == 2 && (sum v for (t: Timepoint), (v: Long). where (formerly within 1h (Owl::Action::"Notice"::request{ input.amt: v } && tp(t)))) >= 1)"#,
            )?,
        );
        let a_sh = derive_proven_sum_field_bounds(&[sh1, sh2]);
        assert_eq!(a_sh.sum_feature_count, 1);
        assert!(a_sh.box_eligible);
        Ok(())
    }

    #[test]
    fn p0_8_and_p0_12_greenlight_verdict_respects_domain_narrowing_and_contract_overapprox() {
        let narrowed_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let narrowed_proved = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &narrowed_cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            ),
        };
        assert_eq!(
            map_to_greenlight_verdict(&narrowed_proved, false, false, false),
            GreenlightVerdict::VerifiedAssuming
        );
        assert_eq!(
            map_to_greenlight_verdict(&narrowed_proved, true, false, false),
            GreenlightVerdict::Inconclusive
        );

        let cfg = AnalysisConfig::default();
        let contract_proved = CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &cfg,
                ProviderModelTier::ContractOverApprox,
                TierLevel::Tier2ExactDecidable,
            ),
        };
        assert_eq!(
            map_to_greenlight_verdict(&contract_proved, false, false, false),
            GreenlightVerdict::VerifiedAssuming
        );
    }

    #[test]
    fn r2_01_strict_same_mirror_source_falls_back_to_integer_cone()
    -> std::result::Result<(), String> {
        use dogwood_language::{PolicySchema, ServiceSchema};

        let schema_src = r#"
            namespace Owl {
                entity Agent;
                entity Gateway;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { x: Long, y: Long } },
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).map_err(|e| e.to_string())?;
        let cfg = AnalysisConfig::default();
        let two_sum_pol = r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
            when { temporal {
                sum_within(va, 1h, Owl::Action::"Transfer"::request{ a: va }) >= 1
                && sum_within(vb, 1h, Owl::Action::"Transfer"::request{ b: vb }) >= 1
            } };
        "#;
        let one_sum_pol = r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
            when { temporal {
                sum_within(va, 1h, Owl::Action::"Transfer"::request{ a: va }) >= 1
            } };
        "#;
        let make_spec = |sum_features: usize, analysis: &ConvexBoxAnalysis| QueryContributionSpec {
            bucket_count: 1,
            exists_count_features: 0,
            sum_features,
            side_count: 1,
            extra_features: 0,
            distinct_signature_count: 1,
            has_distinct_value_agg: false,
            proven_sum_bounds: analysis.proven_sum_bounds.clone(),
        };

        // 1. Two required Long fields pinned to the same `context.input.x` under `Strict` -> IntegerCone.
        let svc_shared = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    pin a: Long = context.input.x,
                    pin b: Long = context.input.x,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let b_shared = CompiledDogwoodBundle::from_source(two_sum_pol, &svc_shared, &ps, &cfg)
            .map_err(|e| e.to_string())?;
        let u_shared = EventUniverse::build(&[&b_shared], b_shared.envs()[0].env());

        let a_default =
            derive_proven_sum_field_bounds_with_universe(b_shared.executable_leaves(), &u_shared);
        assert!(!a_default.box_eligible);
        let bound_default = compute_sound_flat_bound(&make_spec(2, &a_default), &a_default);
        assert_eq!(bound_default.j_box, None);
        assert!(matches!(
            bound_default.certificate,
            BoundCertificate::IntegerCone { .. }
        ));

        let a_strict = derive_proven_sum_field_bounds_with_universe_and_mirror(
            b_shared.executable_leaves(),
            &u_shared,
            MirrorMode::Strict,
        );
        assert!(!a_strict.box_eligible);
        assert!(
            a_strict
                .ineligible_reason
                .as_deref()
                .is_some_and(|r| r.contains("Strict mirror source"))
        );

        let a_current = derive_proven_sum_field_bounds_with_universe_and_mirror(
            b_shared.executable_leaves(),
            &u_shared,
            MirrorMode::Current,
        );
        assert!(a_current.box_eligible);

        let a_unchecked = derive_proven_sum_field_bounds_with_universe_and_mirror(
            b_shared.executable_leaves(),
            &u_shared,
            MirrorMode::Unchecked,
        );
        assert!(a_unchecked.box_eligible);

        // 2. Single summed field sharing a Strict mirror source with a non-summed sibling -> IntegerCone.
        let b_sib = CompiledDogwoodBundle::from_source(one_sum_pol, &svc_shared, &ps, &cfg)
            .map_err(|e| e.to_string())?;
        let u_sib = EventUniverse::build(&[&b_sib], b_sib.envs()[0].env());
        let a_sib = derive_proven_sum_field_bounds_with_universe_and_mirror(
            b_sib.executable_leaves(),
            &u_sib,
            MirrorMode::Strict,
        );
        assert!(!a_sib.box_eligible);
        let bound_sib = compute_sound_flat_bound(&make_spec(1, &a_sib), &a_sib);
        assert!(matches!(
            bound_sib.certificate,
            BoundCertificate::IntegerCone { .. }
        ));

        // 3. Distinct mirror sources (`context.input.x` vs `context.input.y`) remain ConvexBox eligible.
        let svc_distinct = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    pin a: Long = context.input.x,
                    pin b: Long = context.input.y,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let b_distinct = CompiledDogwoodBundle::from_source(two_sum_pol, &svc_distinct, &ps, &cfg)
            .map_err(|e| e.to_string())?;
        let u_distinct = EventUniverse::build(&[&b_distinct], b_distinct.envs()[0].env());
        let a_distinct = derive_proven_sum_field_bounds_with_universe_and_mirror(
            b_distinct.executable_leaves(),
            &u_distinct,
            MirrorMode::Strict,
        );
        assert!(a_distinct.box_eligible);
        let bound_distinct = compute_sound_flat_bound(&make_spec(2, &a_distinct), &a_distinct);
        assert!(matches!(
            bound_distinct.certificate,
            BoundCertificate::ConvexBox { .. }
        ));

        // 4. Unpinned fields remain ConvexBox eligible under `Strict`.
        let svc_unpinned = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    a: Long,
                    b: Long,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let b_unpinned = CompiledDogwoodBundle::from_source(two_sum_pol, &svc_unpinned, &ps, &cfg)
            .map_err(|e| e.to_string())?;
        let u_unpinned = EventUniverse::build(&[&b_unpinned], b_unpinned.envs()[0].env());
        let a_unpinned = derive_proven_sum_field_bounds_with_universe_and_mirror(
            b_unpinned.executable_leaves(),
            &u_unpinned,
            MirrorMode::Strict,
        );
        assert!(a_unpinned.box_eligible);
        let bound_unpinned = compute_sound_flat_bound(&make_spec(2, &a_unpinned), &a_unpinned);
        assert!(matches!(
            bound_unpinned.certificate,
            BoundCertificate::ConvexBox { .. }
        ));
        Ok(())
    }
}
