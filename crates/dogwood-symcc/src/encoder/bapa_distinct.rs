//! Event-materializable BAPA anonymous value-pool encoder for flat large-threshold
//! `count_distinct_within` aggregates (and co-occurring flat `formerly` / `count_within`).
//!
//! Each observable event belongs to a finite basic class `e = (bucket_idx, sig_idx,
//! non_key_pred_bits, has_key_field)`. Named keys (constants and terminal request
//! expressions compared against the distinct variable or appearing in a signature's key
//! field) are deduplicated symbolically under aliasing via canonical-representative
//! guards. Anonymous values (disjoint from all present named keys) are grouped into
//! exact non-empty Venn profiles `P ⊆ KeyedClasses` (with `|basic_classes| <=
//! MAX_BAPA_BASIC_CLASSES = 6`, giving at most `2^6 - 1 = 63` profiles in pure `QF_LIA`).
//!
//! Event materializability is enforced directly on each `(P, e)` pair for `e ∈ P`:
//! `m_{P, e} >= n_P` and `(=> (= n_P 0) (= m_{P, e} 0))`. Consequently, if an anonymous
//! value appears in two mutually exclusive event signatures within the same bucket, it
//! consumes at least two distinct events against bucket capacity (`StrictTicks`) and
//! total history length (`max_phys_history`).

use std::collections::{BTreeMap, BTreeSet};

use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, BinderSlot, CmpOp, Condition, ConditionKind, Predicate,
    Term as TemporalTerm, Type as TemporalType,
};

use crate::bundle::{CompiledDogwoodBundle, ExecutableTemporalLeaf};
use crate::config::{AnalysisConfig, ClockDiscipline, MirrorMode};
use crate::encoder::tier01::{canonical_agg_key, encode_cmp_checked};
use crate::encoder::tier2::{Tier2Bucket, build_age_buckets};
use crate::encoder::{
    CedarBridge, EventSigInfo, EventUniverse, I64_MAX_STR, I64_MIN_STR, SmtEmitter, SymEventSlot,
    SymPayload, SymVal, TemporalSort, clamp_i64_smt, declare_event_slot, parse_decimal_scaled,
    same_partition_key, side_event_ok, smt_and_many, smt_int, smt_or_many, smt_str,
    sym_dom_eq_checked,
};
use crate::sexpr::{SExpr, has_unsupported_smt_unicode, parse_single_sexpr};
use crate::tier::{
    concrete_window_u64, is_single_event_condition, match_let_bind, strip_formerly_tp,
    sum_var_bound_by_single_positive_pred,
};
use crate::witness::decode_smt_int;

/// Hard cap on basic event classes so exact Venn profiles (`2^B - 1 <= 63`) remain
/// compact and exact in `QF_LIA` without an unproved sparse-support bound.
pub const MAX_BAPA_BASIC_CLASSES: usize = 6;

/// Prefix used when materializing fresh anonymous `String` / `Entity` EID values.
pub const ANON_KEY_PREFIX: &str = "__dw_bapa_";

/// Maximum non-key atomic predicates per signature before falling back conservatively.
const MAX_NON_KEY_ATOMS_PER_SIG: usize = 16;

/// Key domain sort shared by all `count_distinct` aggregates in a [`BapaDistinctPlan`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BapaKeySort {
    String,
    Int,
    Entity(String),
}

/// A named key value that may appear in equality constraints with the distinct variable
/// or directly inside a signature's key field.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BapaNamedKey {
    StringLit(String),
    IntLit(i64),
    EntityLit { ty: String, id: String },
    ContextPath(Vec<String>),
    ScopePath(Vec<String>),
}

/// Request-invariant scalar/set expression appearing in a non-key predicate argument.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BapaConstTerm {
    Bool(bool),
    Int(i64),
    Decimal(String),
    String(String),
    Entity {
        ty: String,
        id: String,
    },
    ContextPath(Vec<String>),
    ScopePath(Vec<String>),
    Array(Vec<BapaConstTerm>),
    Arith {
        op: BapaArithOp,
        left: Box<BapaConstTerm>,
        right: Box<BapaConstTerm>,
    },
}

/// Orderable mirror of [`ArithOp`] for canonical atom deduplication.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BapaArithOp {
    Add,
    Sub,
    Mul,
}

impl From<ArithOp> for BapaArithOp {
    fn from(op: ArithOp) -> Self {
        match op {
            ArithOp::Add => Self::Add,
            ArithOp::Sub => Self::Sub,
            ArithOp::Mul => Self::Mul,
        }
    }
}

/// Atomic non-key constraint on a single event signature.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BapaNonKeyAtom {
    FieldPresent(Vec<String>),
    FieldEq {
        path: Vec<String>,
        value: BapaConstTerm,
    },
}

/// One basic event class `e = (bucket_idx, sig_idx, non_key_pred_bits)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BapaBasicClass {
    pub id: usize,
    pub bucket_idx: usize,
    pub sig_idx: usize,
    pub non_key_pred_bits: u64,
    /// `true` iff events in this class carry a present key field participating in
    /// named-key buckets and anonymous Venn profiles.
    pub has_key_field: bool,
    /// `true` iff `sig_idx` declares a key field that is optional in the action schema.
    pub key_field_optional: bool,
}

/// Complete exact BAPA encoding plan returned by [`analyze_bapa_distinct_leaves`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BapaDistinctPlan {
    pub key_sort: BapaKeySort,
    pub buckets: Vec<Tier2Bucket>,
    pub clock: ClockDiscipline,
    pub named_keys: Vec<BapaNamedKey>,
    /// At most one counted key field path per signature (enforces one key per event).
    pub key_field_by_sig: BTreeMap<usize, Vec<String>>,
    /// Ordered atomic non-key constraints per signature; bit `i` of `non_key_pred_bits`
    /// corresponds to `non_key_atoms_by_sig[sig_idx][i]`.
    pub non_key_atoms_by_sig: BTreeMap<usize, Vec<BapaNonKeyAtom>>,
    pub basic_classes: Vec<BapaBasicClass>,
    pub distinct_agg_count: usize,
    pub event_count_agg_count: usize,
    pub formerly_count: usize,
}

/// SMT variable handles for one non-empty anonymous Venn profile `P ⊆ KeyedClasses`.
#[derive(Debug, Clone)]
pub struct BapaVennPoolVars {
    /// Non-zero bitmask over `plan.basic_classes` indices (only keyed classes set).
    pub mask: u64,
    /// `n_P >= 0`: number of distinct anonymous values appearing in exactly `P`.
    pub distinct_var: String,
    /// `m_{P, e}` for each `e ∈ P`, constrained by `m_{P, e} >= n_P` and `n_P = 0 => m_{P, e} = 0`.
    pub class_mult_vars: BTreeMap<usize, String>,
    /// Optional selector asserting the current decision step's anonymous key lies in `P`.
    pub cur_in_pool_var: Option<String>,
    /// Single consistent common entity type shared by every event emitted for an
    /// anonymous key in this pool under [`BapaKeySort::Entity`], or `None` when
    /// the key sort is non-entity or every member class leaves entity types unconstrained.
    pub entity_ty: Option<String>,
}

/// SMT variable handles for one named key `v`.
#[derive(Debug, Clone)]
pub struct BapaNamedKeyVars {
    pub key_idx: usize,
    pub key: BapaNamedKey,
    /// Canonical representative bit: present and distinct from all earlier named keys.
    pub canon_var: String,
    /// SMT variable queried via `get-value` to recover concrete symbolic key text/int/eid.
    pub val_query_var: Option<String>,
    /// `m_named[v, e] >= 0` per keyed basic class `e`.
    pub class_mult_vars: BTreeMap<usize, String>,
    /// `present_named[v, e] <=> (m_named[v, e] > 0)` per keyed basic class `e`.
    pub class_present_vars: BTreeMap<usize, String>,
}

/// Complete SMT encoding metadata produced by [`encode_bapa_distinct`].
#[derive(Debug, Clone)]
pub struct BapaEncodedMeta {
    pub plan: BapaDistinctPlan,
    pub current_ts_var: String,
    pub current_slot: SymEventSlot,
    /// Queried SMT variable storing the current decision step's key payload (if any
    /// decision signature carries a counted key field).
    pub cur_key_query_var: Option<String>,
    /// Queried SMT variable storing whether `cur_key_query_var` is active.
    pub cur_key_active_var: String,
    pub named_key_vars: Vec<BapaNamedKeyVars>,
    pub venn_pools: Vec<BapaVennPoolVars>,
    /// Multiplicity variables for non-keyed basic classes (either unkeyed signatures or
    /// optional-key signatures with key field absent).
    pub unkeyed_mult_vars: BTreeMap<usize, String>,
    /// Backwards-compatible witness event slot per `(sig_idx, non_key_pred_bits)` (prefers
    /// the key-present slot when both `has_key_field == true` and `false` exist; when only
    /// the key-absent class is active, its tracked fields are tied to the absent-key slot).
    pub template_slots: BTreeMap<(usize, u64), SymEventSlot>,
    /// Exact witness event slot per `(sig_idx, non_key_pred_bits, has_key_field)` ensuring
    /// key-present (`kpres`) and key-absent (`not kpres`) basic classes never share a slot.
    pub template_slots_by_key_pres: BTreeMap<(usize, u64, bool), SymEventSlot>,
    /// Total history event count variable `M_b` per observable bucket `b`.
    pub bucket_total_vars: BTreeMap<usize, String>,
    /// Total history event count variable across all observable buckets.
    pub total_history_var: String,
}

impl BapaEncodedMeta {
    /// Look up the exact witness template slot for `(sig_idx, non_key_pred_bits, has_key_field)`.
    pub fn template_slot(
        &self,
        sig_idx: usize,
        non_key_pred_bits: u64,
        has_key_field: bool,
    ) -> Option<&SymEventSlot> {
        self.template_slots_by_key_pres
            .get(&(sig_idx, non_key_pred_bits, has_key_field))
    }
}

/// One materialized concrete history event emitted by [`materialize_bapa_events`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BapaAbstractEvent {
    pub timestamp: i64,
    pub sig_idx: usize,
    pub key_value: String,
    /// Common entity type shared across all events emitted for an anonymous Venn-pool
    /// key under [`BapaKeySort::Entity`]. `None` for non-entity keys, named keys,
    /// unkeyed events, or unconstrained entity pools.
    pub entity_ty: Option<String>,
    pub bucket_idx: usize,
    pub class_idx: usize,
}

/// Outcome of concrete history materialization from a BAPA SMT model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BapaMaterializedResult {
    Events(Vec<BapaAbstractEvent>),
    OverBudget { required_events: u128 },
    InvalidModel(String),
}

/// Returns canonicalized `MirrorMode::Strict` same-mirror-source field-path groups of size `>= 2`
/// for `(sig, side_idx)`.
pub(crate) fn canonical_same_mirror_source_groups(
    sig: &EventSigInfo,
    side_idx: usize,
) -> Vec<Vec<Vec<String>>> {
    let mut groups: Vec<Vec<Vec<String>>> =
        super::clock_monitor::same_mirror_source_groups(sig, side_idx)
            .into_values()
            .filter(|g| g.len() >= 2)
            .map(|mut g| {
                g.sort();
                g.dedup();
                g
            })
            .filter(|g| g.len() >= 2)
            .collect();
    groups.sort();
    groups
}

fn effective_side_sort<'a>(
    sig: &'a EventSigInfo,
    side_idx: usize,
    path: &[String],
) -> Option<&'a TemporalSort> {
    match sig.side_field_sorts.get(&side_idx) {
        Some(m) => m.get(path),
        None => sig.fields.get(path).map(|(so, _)| so),
    }
}

fn opt_sorts_equal_canonical(a: Option<&TemporalSort>, b: Option<&TemporalSort>) -> bool {
    match (a, b) {
        (None, None) => true,
        (
            Some(TemporalSort::Entity { allowed_types: at }),
            Some(TemporalSort::Entity { allowed_types: bt }),
        ) => {
            let sa: BTreeSet<&str> = at.iter().map(String::as_str).collect();
            let sb: BTreeSet<&str> = bt.iter().map(String::as_str).collect();
            sa == sb
        }
        (Some(sa), Some(sb)) => sa == sb,
        _ => false,
    }
}

/// Internal description of an observed temporal body collected during classification.
#[derive(Debug, Clone)]
enum CollectedOp<'a> {
    Distinct {
        window: u64,
        key_var: String,
        body: &'a Condition,
    },
    EventCount {
        window: u64,
        body: &'a Condition,
    },
    Formerly {
        window: u64,
        body: &'a Condition,
    },
}

#[derive(Debug, Default)]
struct BapaCollector<'a> {
    key_sort: Option<BapaKeySort>,
    windows: BTreeSet<u64>,
    named_keys: BTreeSet<BapaNamedKey>,
    key_field_by_sig: BTreeMap<usize, Vec<String>>,
    ops: Vec<CollectedOp<'a>>,
    distinct_agg_count: usize,
    event_count_agg_count: usize,
    formerly_count: usize,
}

/// Classify `leaves` for exact event-materializable BAPA anonymous value-pool encoding,
/// conservatively assuming [`MirrorMode::Strict`].
///
/// Delegates to [`analyze_bapa_distinct_leaves_with_mirror`].
pub fn analyze_bapa_distinct_leaves(
    leaves: &[ExecutableTemporalLeaf],
    universe: &EventUniverse,
    clock: ClockDiscipline,
) -> Option<BapaDistinctPlan> {
    analyze_bapa_distinct_leaves_with_mirror(leaves, universe, clock, MirrorMode::Strict)
}

/// Classify `leaves` for exact event-materializable BAPA anonymous value-pool encoding
/// under the explicit [`MirrorMode`].
///
/// Returns `None` when:
/// - there are zero `count_distinct` aggregates (pure `formerly`/`count_within` remains on
///   regular Tier-2 `FlatMultiplicity`);
/// - any `Sum`, nested temporal operator (`Previous`, `Since`, nested `Formerly`),
///   cross-event binder, or non-equality constraint on a distinct key variable occurs;
/// - multiple `count_distinct` aggregates disagree on key sort or count two different
///   field paths on the same signature;
/// - the key domain is a closed enum entity type in `universe.enum_entities`;
/// - a partition key coincides with a counted key field, or dual sides use divergent
///   partition keys / unlogged isolation;
/// - under [`MirrorMode::Strict`], any counted key field shares an `EffectiveMirrorSource`
///   with a partition key or another pinned/mirrored sibling field on the same signature;
/// - the resulting number of observable basic classes exceeds [`MAX_BAPA_BASIC_CLASSES`].
pub fn analyze_bapa_distinct_leaves_with_mirror(
    leaves: &[ExecutableTemporalLeaf],
    universe: &EventUniverse,
    clock: ClockDiscipline,
    mirror: MirrorMode,
) -> Option<BapaDistinctPlan> {
    if leaves.is_empty() || universe.signatures.is_empty() {
        return None;
    }
    if universe.side_unlogged_isolation.iter().any(|&u| u) {
        return None;
    }
    if universe.side_partition_keys.len() > 1 {
        let first = &universe.side_partition_keys[0];
        if universe.side_partition_keys[1..]
            .iter()
            .any(|pk| pk != first)
        {
            return None;
        }
    }

    let mut col = BapaCollector::default();
    let empty_lets = BTreeSet::new();
    for leaf in leaves {
        if !collect_top_cond(&leaf.condition, universe, &empty_lets, &mut col) {
            return None;
        }
    }

    if col.distinct_agg_count == 0 {
        return None;
    }
    let key_sort = col.key_sort?;

    // Reject if any counted key field is also a partition key (partition slicing pins the
    // key to the current request rather than an unrestricted anonymous pool).
    for pks in &universe.side_partition_keys {
        for kpath in col.key_field_by_sig.values() {
            if pks.contains(kpath) {
                return None;
            }
        }
    }

    // BAPA-1: Under `MirrorMode::Strict`, reject if any counted key field shares an
    // `EffectiveMirrorSource` with any partition key or any sibling pinned/mirrored field
    // on the same signature (since strict mirror admission forces them to be equal and
    // equally present, preventing an unrestricted anonymous key pool).
    if mirror == MirrorMode::Strict {
        for (&sig_idx, kpath) in &col.key_field_by_sig {
            let Some(sig) = universe.signatures.get(sig_idx) else {
                continue;
            };
            for (side_idx, &valid) in sig.side_valid.iter().enumerate() {
                if !valid {
                    continue;
                }
                let groups = super::clock_monitor::same_mirror_source_groups(sig, side_idx);
                if groups
                    .values()
                    .any(|group| group.len() >= 2 && group.iter().any(|p| p == kpath))
                {
                    return None;
                }
            }
        }
    }

    // Also harvest named keys occurring inside non-distinct `formerly` / `count_within`
    // predicates on any signature's counted key field, and extract non-key atoms per sig.
    let mut non_key_atoms_sets: BTreeMap<usize, BTreeSet<BapaNonKeyAtom>> = BTreeMap::new();
    let mut active_sigs: BTreeSet<usize> = BTreeSet::new();

    for op in &col.ops {
        let (key_var, body) = match op {
            CollectedOp::Distinct { key_var, body, .. } => (Some(key_var.as_str()), *body),
            CollectedOp::EventCount { body, .. } | CollectedOp::Formerly { body, .. } => {
                (None, *body)
            }
        };
        if !harvest_body_atoms(
            body,
            key_var,
            &key_sort,
            &col.key_field_by_sig,
            universe,
            &mut col.named_keys,
            &mut non_key_atoms_sets,
        ) {
            return None;
        }
        for sig in &universe.signatures {
            if sig_could_satisfy(body, sig.id, key_var, universe) {
                active_sigs.insert(sig.id);
            }
        }
    }

    // R2-03: For multi-side signatures (`valid_sides.len() >= 2`), ensure per-side historical
    // admission (`side_event_ok`) is uniform within every basic class by splitting on differing
    // requiredness / pin presence across valid sides and rejecting differing field sorts, enum
    // member sets, or `MirrorMode::Strict` same-mirror-source groups.
    for &sig_idx in &active_sigs {
        let sig = &universe.signatures[sig_idx];
        let valid_sides: Vec<usize> = sig
            .side_valid
            .iter()
            .enumerate()
            .filter_map(|(s_idx, &valid)| valid.then_some(s_idx))
            .collect();
        if valid_sides.len() < 2 {
            continue;
        }
        let kpath = col.key_field_by_sig.get(&sig_idx);

        // (a) Differing `side_required_fields` across valid sides.
        let mut req_paths: BTreeSet<Vec<String>> = BTreeSet::new();
        for &s in &valid_sides {
            if let Some(rs) = sig.side_required_fields.get(&s) {
                req_paths.extend(rs.iter().cloned());
            }
        }
        for path in req_paths {
            if kpath.is_some_and(|kp| kp == &path) {
                continue;
            }
            let all_req = valid_sides.iter().all(|&s| {
                sig.side_required_fields
                    .get(&s)
                    .is_some_and(|rs| rs.contains(&path))
            });
            if !all_req {
                if !sig.fields.contains_key(&path) || !universe.tracked_fields.contains_key(&path) {
                    return None;
                }
                non_key_atoms_sets
                    .entry(sig_idx)
                    .or_default()
                    .insert(BapaNonKeyAtom::FieldPresent(path));
            }
        }

        // (b) Differing effective presence (`side_required_fields` or `side_pins`) across valid
        //     sides when `mirror != MirrorMode::Unchecked`.
        if mirror != MirrorMode::Unchecked {
            let mut pin_or_req_paths: BTreeSet<Vec<String>> = BTreeSet::new();
            for &s in &valid_sides {
                if let Some(rs) = sig.side_required_fields.get(&s) {
                    pin_or_req_paths.extend(rs.iter().cloned());
                }
                if let Some(ps) = sig.side_pins.get(s) {
                    pin_or_req_paths.extend(ps.iter().map(|q| q.field_path().to_vec()));
                }
            }
            for path in pin_or_req_paths {
                if kpath.is_some_and(|kp| kp == &path) {
                    continue;
                }
                let eff_present_req = |s: usize| -> bool {
                    sig.side_required_fields
                        .get(&s)
                        .is_some_and(|rs| rs.contains(&path))
                        || sig
                            .side_pins
                            .get(s)
                            .is_some_and(|ps| ps.iter().any(|q| q.field_path() == path.as_slice()))
                };
                let any_req = valid_sides.iter().any(|&s| eff_present_req(s));
                let all_req = valid_sides.iter().all(|&s| eff_present_req(s));
                if any_req && !all_req {
                    if !sig.fields.contains_key(&path)
                        || !universe.tracked_fields.contains_key(&path)
                    {
                        return None;
                    }
                    non_key_atoms_sets
                        .entry(sig_idx)
                        .or_default()
                        .insert(BapaNonKeyAtom::FieldPresent(path));
                }
            }
        }

        // (c) Differing `side_field_sorts` across valid sides.
        let mut all_paths: BTreeSet<Vec<String>> = sig.fields.keys().cloned().collect();
        for &s in &valid_sides {
            if let Some(sm) = sig.side_field_sorts.get(&s) {
                all_paths.extend(sm.keys().cloned());
            }
        }
        let mut any_unconstrained_entity = false;
        let mut referenced_entity_types: BTreeSet<String> = BTreeSet::new();
        for path in &all_paths {
            let first_sort = effective_side_sort(sig, valid_sides[0], path);
            if valid_sides[1..]
                .iter()
                .any(|&s| !opt_sorts_equal_canonical(first_sort, effective_side_sort(sig, s, path)))
            {
                return None;
            }
            if let Some(TemporalSort::Entity { allowed_types }) = first_sort {
                if allowed_types.is_empty() {
                    any_unconstrained_entity = true;
                } else {
                    referenced_entity_types.extend(allowed_types.iter().cloned());
                }
            }
        }

        // (d) Differing `universe.side_enum_entities` across valid sides for entity types
        //     referenced by `sig`'s fields (or all enum types when any field accepts any entity).
        if !universe.side_enum_entities.is_empty()
            && (any_unconstrained_entity || !referenced_entity_types.is_empty())
        {
            let check_types: BTreeSet<String> = if any_unconstrained_entity {
                valid_sides
                    .iter()
                    .filter_map(|&s| universe.side_enum_entities.get(&s))
                    .flat_map(|m| m.keys().cloned())
                    .collect()
            } else {
                referenced_entity_types
            };
            let first_s = valid_sides[0];
            for ety in &check_types {
                let first_members: Option<BTreeSet<&str>> = universe
                    .side_enum_entities
                    .get(&first_s)
                    .and_then(|m| m.get(ety))
                    .map(|v| v.iter().map(String::as_str).collect());
                let differs = valid_sides[1..].iter().any(|&s| {
                    let cur: Option<BTreeSet<&str>> = universe
                        .side_enum_entities
                        .get(&s)
                        .and_then(|m| m.get(ety))
                        .map(|v| v.iter().map(String::as_str).collect());
                    cur != first_members
                });
                if differs {
                    return None;
                }
            }
        }

        // (e) Differing `MirrorMode::Strict` same-mirror-source groups (size >= 2).
        if mirror == MirrorMode::Strict {
            let base_groups = canonical_same_mirror_source_groups(sig, valid_sides[0]);
            if valid_sides[1..]
                .iter()
                .any(|&s| canonical_same_mirror_source_groups(sig, s) != base_groups)
            {
                return None;
            }
        }
    }

    let mut non_key_atoms_by_sig: BTreeMap<usize, Vec<BapaNonKeyAtom>> = BTreeMap::new();
    for &sig_idx in &active_sigs {
        let atoms: Vec<BapaNonKeyAtom> = non_key_atoms_sets
            .remove(&sig_idx)
            .map(|s| s.into_iter().collect())
            .unwrap_or_default();
        if atoms.len() > MAX_NON_KEY_ATOMS_PER_SIG {
            return None;
        }
        non_key_atoms_by_sig.insert(sig_idx, atoms);
    }

    let buckets = build_age_buckets(&col.windows, clock);
    let named_keys: Vec<BapaNamedKey> = col.named_keys.into_iter().collect();
    let named_index: BTreeMap<BapaNamedKey, usize> = named_keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), i))
        .collect();

    // Enumerate observable basic classes: only buckets that fall inside at least one
    // policy window, and only `(sig_idx, mask, has_key)` cells that are both statically
    // non-contradictory and potentially matched by at least one temporal op in `bucket_idx`.
    let mut basic_classes: Vec<BapaBasicClass> = Vec::new();
    for (bucket_idx, bucket) in buckets.iter().enumerate() {
        let bucket_ops: Vec<&CollectedOp<'_>> = col
            .ops
            .iter()
            .filter(|op| {
                let w = match op {
                    CollectedOp::Distinct { window, .. }
                    | CollectedOp::EventCount { window, .. }
                    | CollectedOp::Formerly { window, .. } => *window,
                };
                bucket.in_window(w)
            })
            .collect();
        if bucket_ops.is_empty() {
            continue;
        }

        for &sig_idx in &active_sigs {
            let sig = &universe.signatures[sig_idx];
            if !sig.side_valid.iter().any(|&v| v) {
                continue;
            }
            let atoms = non_key_atoms_by_sig
                .get(&sig_idx)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let sig_kpath = col.key_field_by_sig.get(&sig_idx).map(Vec::as_slice);
            let key_field_optional = sig_kpath
                .and_then(|kp| sig.fields.get(kp))
                .is_some_and(|(_, req)| !*req);

            let within_cap = for_each_consistent_mask(sig, atoms, &mut |mask| {
                if let Some(kpath) = sig_kpath {
                    // Key-present class (participates in named keys & anonymous Venn pools).
                    let keyed_relevant = bucket_ops.iter().any(|op| match op {
                        CollectedOp::Distinct { key_var, body, .. } => {
                            let kf = partial_eval_body(
                                body,
                                sig_idx,
                                Some(kpath),
                                true,
                                Some(key_var.as_str()),
                                atoms,
                                mask,
                                &named_index,
                                universe,
                            );
                            !matches!(kf, BapaKeyFilter::False)
                        }
                        CollectedOp::EventCount { body, .. }
                        | CollectedOp::Formerly { body, .. } => {
                            let kf = partial_eval_body(
                                body,
                                sig_idx,
                                Some(kpath),
                                true,
                                None,
                                atoms,
                                mask,
                                &named_index,
                                universe,
                            );
                            !matches!(kf, BapaKeyFilter::False)
                        }
                    });
                    if keyed_relevant {
                        if basic_classes.len() >= MAX_BAPA_BASIC_CLASSES {
                            return false;
                        }
                        basic_classes.push(BapaBasicClass {
                            id: basic_classes.len(),
                            bucket_idx,
                            sig_idx,
                            non_key_pred_bits: mask,
                            has_key_field: true,
                            key_field_optional,
                        });
                    }

                    // Key-absent class (only when key field is optional and a non-distinct
                    // op can match with the key field absent).
                    if key_field_optional {
                        let absent_relevant = bucket_ops.iter().any(|op| match op {
                            CollectedOp::Distinct { .. } => false,
                            CollectedOp::EventCount { body, .. }
                            | CollectedOp::Formerly { body, .. } => {
                                let kf = partial_eval_body(
                                    body,
                                    sig_idx,
                                    Some(kpath),
                                    false,
                                    None,
                                    atoms,
                                    mask,
                                    &named_index,
                                    universe,
                                );
                                !matches!(kf, BapaKeyFilter::False)
                            }
                        });
                        if absent_relevant {
                            if basic_classes.len() >= MAX_BAPA_BASIC_CLASSES {
                                return false;
                            }
                            basic_classes.push(BapaBasicClass {
                                id: basic_classes.len(),
                                bucket_idx,
                                sig_idx,
                                non_key_pred_bits: mask,
                                has_key_field: false,
                                key_field_optional: true,
                            });
                        }
                    }
                } else {
                    // Unkeyed signature (e.g. auxiliary event in `formerly` / `count_within`).
                    let relevant = bucket_ops.iter().any(|op| match op {
                        CollectedOp::Distinct { .. } => false,
                        CollectedOp::EventCount { body, .. }
                        | CollectedOp::Formerly { body, .. } => {
                            let kf = partial_eval_body(
                                body,
                                sig_idx,
                                None,
                                false,
                                None,
                                atoms,
                                mask,
                                &named_index,
                                universe,
                            );
                            !matches!(kf, BapaKeyFilter::False)
                        }
                    });
                    if relevant {
                        if basic_classes.len() >= MAX_BAPA_BASIC_CLASSES {
                            return false;
                        }
                        basic_classes.push(BapaBasicClass {
                            id: basic_classes.len(),
                            bucket_idx,
                            sig_idx,
                            non_key_pred_bits: mask,
                            has_key_field: false,
                            key_field_optional: false,
                        });
                    }
                }
                true
            });
            if !within_cap {
                return None;
            }
        }
    }

    Some(BapaDistinctPlan {
        key_sort,
        buckets,
        clock,
        named_keys,
        key_field_by_sig: col.key_field_by_sig,
        non_key_atoms_by_sig,
        basic_classes,
        distinct_agg_count: col.distinct_agg_count,
        event_count_agg_count: col.event_count_agg_count,
        formerly_count: col.formerly_count,
    })
}

fn binder_name(slot: &BinderSlot) -> Option<&str> {
    match slot {
        BinderSlot::Name(s) => Some(s.as_str()),
        BinderSlot::ParamRef(_) | BinderSlot::BinderRef(_) => None,
    }
}

fn parse_key_sort(ty: &TemporalType) -> Option<BapaKeySort> {
    match ty {
        TemporalType::Timepoint => None,
        TemporalType::Named(path) => match path.as_slice() {
            [s] if s == "String" => Some(BapaKeySort::String),
            [s] if s == "Long" || s == "Int" || s == "Integer" => Some(BapaKeySort::Int),
            [s] if matches!(
                s.as_str(),
                "Bool" | "Boolean" | "decimal" | "Decimal" | "Timepoint" | "Set" | "Record"
            ) =>
            {
                None
            }
            [] => None,
            parts => Some(BapaKeySort::Entity(parts.join("::"))),
        },
    }
}

fn enum_map_contains_type(enum_map: &BTreeMap<String, Vec<String>>, ty_name: &str) -> bool {
    if enum_map.contains_key(ty_name) {
        return true;
    }
    let suffix = format!("::{ty_name}");
    enum_map.keys().any(|k| k.ends_with(&suffix))
}

fn is_enum_entity_type(ty_name: &str, universe: &EventUniverse) -> bool {
    enum_map_contains_type(&universe.enum_entities, ty_name)
        || universe
            .side_enum_entities
            .values()
            .any(|m| enum_map_contains_type(m, ty_name))
}

fn field_sort_matches_key_sort(
    field_sort: &TemporalSort,
    key_sort: &BapaKeySort,
    universe: &EventUniverse,
) -> bool {
    match (field_sort, key_sort) {
        (TemporalSort::String, BapaKeySort::String) => true,
        (TemporalSort::Int, BapaKeySort::Int) => true,
        (TemporalSort::Entity { allowed_types }, BapaKeySort::Entity(ty_name)) => {
            if is_enum_entity_type(ty_name, universe) {
                return false;
            }
            if allowed_types
                .iter()
                .any(|t| is_enum_entity_type(t, universe))
            {
                return false;
            }
            allowed_types.is_empty()
                || allowed_types
                    .iter()
                    .any(|t| t == ty_name || t.ends_with(&format!("::{ty_name}")))
        }
        _ => false,
    }
}

fn collect_top_cond<'a>(
    cond: &'a Condition,
    universe: &EventUniverse,
    let_vars: &BTreeSet<String>,
    col: &mut BapaCollector<'a>,
) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            collect_top_cond(left, universe, let_vars, col)
                && collect_top_cond(right, universe, let_vars, col)
        }
        ConditionKind::Not { inner } => collect_top_cond(inner, universe, let_vars, col),
        ConditionKind::Formerly { within, body } => {
            let Some(w) = concrete_window_u64(within) else {
                return false;
            };
            if !is_single_event_condition(body, &BTreeSet::new()) {
                return false;
            }
            col.windows.insert(w);
            col.formerly_count += 1;
            col.ops.push(CollectedOp::Formerly { window: w, body });
            true
        }
        ConditionKind::Comparison { left, right, .. } => {
            collect_top_term(left, universe, let_vars, col)
                && collect_top_term(right, universe, let_vars, col)
        }
        ConditionKind::Predicate(p) => {
            if let Some(sig) = universe.find_sig(&p.namespace, &p.action, &p.kind)
                && p.args
                    .iter()
                    .any(|a| sig.dynamic_any_fields.contains(&a.field_path()))
            {
                return false;
            }
            p.args
                .iter()
                .all(|a| is_allowed_scalar_term(&a.value, let_vars))
        }
        ConditionKind::Exists { var, body } => {
            let Some(vname) = binder_name(&var.slot) else {
                return false;
            };
            let Some((bound_expr, rest)) = match_let_bind(vname, body) else {
                return false;
            };
            if !collect_top_term(bound_expr, universe, let_vars, col) {
                return false;
            }
            let mut next = let_vars.clone();
            next.insert(vname.to_string());
            rest.iter()
                .all(|c| collect_top_cond(c, universe, &next, col))
        }
        ConditionKind::Previous { .. }
        | ConditionKind::Since { .. }
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. }
        | ConditionKind::Refine { .. } => false,
    }
}

fn collect_top_term<'a>(
    term: &'a TemporalTerm,
    universe: &EventUniverse,
    let_vars: &BTreeSet<String>,
    col: &mut BapaCollector<'a>,
) -> bool {
    match term {
        TemporalTerm::Agg(agg) => collect_top_agg(agg, universe, col),
        TemporalTerm::Arith { left, right, .. } => {
            collect_top_term(left, universe, let_vars, col)
                && collect_top_term(right, universe, let_vars, col)
        }
        TemporalTerm::Array(items) => items
            .iter()
            .all(|i| collect_top_term(i, universe, let_vars, col)),
        other => is_allowed_scalar_term(other, let_vars),
    }
}

fn is_allowed_scalar_term(term: &TemporalTerm, let_vars: &BTreeSet<String>) -> bool {
    match term {
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Wildcard => true,
        TemporalTerm::Var(v) => let_vars.contains(v),
        _ => false,
    }
}

fn collect_top_agg<'a>(
    agg: &'a AggExpr,
    universe: &EventUniverse,
    col: &mut BapaCollector<'a>,
) -> bool {
    match &agg.kind {
        // Explicitly reject `Sum` to forbid unsound sum + distinct mixing (e.g. {0,1,2}).
        AggExprKind::Sum { .. } | AggExprKind::Call(_) => false,
        AggExprKind::Count { for_vars, body } => {
            if for_vars.len() != 1 {
                return false;
            }
            let binder = &for_vars[0];
            let Some(vname) = binder_name(&binder.slot) else {
                return false;
            };
            if binder.ty == TemporalType::Timepoint {
                let Some((w, inner)) = strip_formerly_tp(body, vname) else {
                    return false;
                };
                if !is_single_event_condition(inner, &BTreeSet::new()) {
                    return false;
                }
                col.windows.insert(w);
                col.event_count_agg_count += 1;
                col.ops.push(CollectedOp::EventCount {
                    window: w,
                    body: inner,
                });
                return true;
            }

            // `count_distinct`: `count for (k: T). where (formerly within W inner)`.
            let Some(ksort) = parse_key_sort(&binder.ty) else {
                return false;
            };
            match &col.key_sort {
                None => col.key_sort = Some(ksort.clone()),
                Some(prev) if prev == &ksort => {}
                Some(_) => return false,
            }
            let ConditionKind::Formerly {
                within,
                body: inner,
            } = &body.kind
            else {
                return false;
            };
            let Some(w) = concrete_window_u64(within) else {
                return false;
            };
            let allowed = BTreeSet::from([vname.to_string()]);
            if !is_single_event_condition(inner, &allowed) {
                return false;
            }
            if !sum_var_bound_by_single_positive_pred(inner, vname) {
                return false;
            }
            // Ensure `k` appears in exactly one predicate arg across the entire inner
            // condition (no self-join `P{a: k, b: k}`, no negated predicate binding).
            let Some((pred, kpath)) = find_unique_key_binding(inner, vname) else {
                return false;
            };
            let Some(sig) = universe.find_sig(&pred.namespace, &pred.action, &pred.kind) else {
                return false;
            };
            if sig.dynamic_any_fields.contains(&kpath) {
                return false;
            }
            let Some((fsort, _)) = sig.fields.get(&kpath) else {
                return false;
            };
            if !field_sort_matches_key_sort(fsort, &ksort, universe) {
                return false;
            }
            // Check every comparison touching `k` is pure equality/disequality against a
            // named key expression.
            if !check_key_comparisons(inner, vname, &ksort, &mut col.named_keys) {
                return false;
            }
            // Enforce at most one counted key field path per signature.
            match col.key_field_by_sig.get(&sig.id) {
                None => {
                    col.key_field_by_sig.insert(sig.id, kpath);
                }
                Some(existing) if existing == &kpath => {}
                Some(_) => return false,
            }

            col.windows.insert(w);
            col.distinct_agg_count += 1;
            col.ops.push(CollectedOp::Distinct {
                window: w,
                key_var: vname.to_string(),
                body: inner,
            });
            true
        }
    }
}

fn find_unique_key_binding<'a>(
    cond: &'a Condition,
    key_var: &str,
) -> Option<(&'a Predicate, Vec<String>)> {
    let mut hits: Vec<(&'a Predicate, Vec<String>)> = Vec::new();
    let mut non_pos_hit = false;
    collect_key_pred_hits(cond, key_var, true, &mut hits, &mut non_pos_hit);
    if non_pos_hit || hits.len() != 1 {
        return None;
    }
    hits.into_iter().next()
}

fn collect_key_pred_hits<'a>(
    cond: &'a Condition,
    key_var: &str,
    positive_conj: bool,
    hits: &mut Vec<(&'a Predicate, Vec<String>)>,
    non_pos_hit: &mut bool,
) {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                if term_mentions_var(&arg.value, key_var) {
                    if positive_conj && matches!(&arg.value, TemporalTerm::Var(v) if v == key_var) {
                        hits.push((p, arg.field_path()));
                    } else {
                        *non_pos_hit = true;
                    }
                }
            }
        }
        ConditionKind::And { left, right } => {
            collect_key_pred_hits(left, key_var, positive_conj, hits, non_pos_hit);
            collect_key_pred_hits(right, key_var, positive_conj, hits, non_pos_hit);
        }
        ConditionKind::Or { left, right } => {
            collect_key_pred_hits(left, key_var, false, hits, non_pos_hit);
            collect_key_pred_hits(right, key_var, false, hits, non_pos_hit);
        }
        ConditionKind::Not { inner } => {
            collect_key_pred_hits(inner, key_var, false, hits, non_pos_hit);
        }
        _ => {}
    }
}

fn term_mentions_var(term: &TemporalTerm, var: &str) -> bool {
    match term {
        TemporalTerm::Var(v) => v == var,
        TemporalTerm::Arith { left, right, .. } => {
            term_mentions_var(left, var) || term_mentions_var(right, var)
        }
        TemporalTerm::Array(items) => items.iter().any(|i| term_mentions_var(i, var)),
        _ => false,
    }
}

fn term_to_named_key(term: &TemporalTerm, key_sort: &BapaKeySort) -> Option<BapaNamedKey> {
    match (term, key_sort) {
        (TemporalTerm::String(s), BapaKeySort::String) => Some(BapaNamedKey::StringLit(s.clone())),
        (TemporalTerm::Integer(n), BapaKeySort::Int) => Some(BapaNamedKey::IntLit(*n)),
        (TemporalTerm::Entity { ty, id }, BapaKeySort::Entity(_)) => {
            Some(BapaNamedKey::EntityLit {
                ty: ty.clone(),
                id: id.clone(),
            })
        }
        (TemporalTerm::ContextField(p), _) => Some(BapaNamedKey::ContextPath(p.clone())),
        (TemporalTerm::ScopeField(p), _) => Some(BapaNamedKey::ScopePath(p.clone())),
        _ => None,
    }
}

fn check_key_comparisons(
    cond: &Condition,
    key_var: &str,
    key_sort: &BapaKeySort,
    named_keys: &mut BTreeSet<BapaNamedKey>,
) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            check_key_comparisons(left, key_var, key_sort, named_keys)
                && check_key_comparisons(right, key_var, key_sort, named_keys)
        }
        ConditionKind::Not { inner } => check_key_comparisons(inner, key_var, key_sort, named_keys),
        ConditionKind::Predicate(_) => true,
        ConditionKind::Comparison { op, left, right } => {
            let lm = term_mentions_var(left, key_var);
            let rm = term_mentions_var(right, key_var);
            if !lm && !rm {
                return true;
            }
            if !matches!(op, CmpOp::Eq | CmpOp::NotEq) {
                return false;
            }
            match (left, right) {
                (TemporalTerm::Var(lv), TemporalTerm::Var(rv))
                    if lv == key_var && rv == key_var =>
                {
                    true
                }
                (TemporalTerm::Var(v), other) | (other, TemporalTerm::Var(v)) if v == key_var => {
                    let Some(nk) = term_to_named_key(other, key_sort) else {
                        return false;
                    };
                    named_keys.insert(nk);
                    true
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn format_canonical_decimal(scaled: i64) -> String {
    let neg = scaled < 0;
    let abs = scaled.unsigned_abs();
    let whole = abs / 10_000;
    let frac = abs % 10_000;
    if neg {
        format!("-{whole}.{frac:04}")
    } else {
        format!("{whole}.{frac:04}")
    }
}

fn term_to_const(term: &TemporalTerm) -> Option<BapaConstTerm> {
    match term {
        TemporalTerm::Bool(b) => Some(BapaConstTerm::Bool(*b)),
        TemporalTerm::Integer(n) => Some(BapaConstTerm::Int(*n)),
        TemporalTerm::Decimal(d) => Some(BapaConstTerm::Decimal(
            parse_decimal_scaled(d)
                .map(format_canonical_decimal)
                .unwrap_or_else(|| d.clone()),
        )),
        TemporalTerm::String(s) => Some(BapaConstTerm::String(s.clone())),
        TemporalTerm::Entity { ty, id } => Some(BapaConstTerm::Entity {
            ty: ty.clone(),
            id: id.clone(),
        }),
        TemporalTerm::ContextField(p) => Some(BapaConstTerm::ContextPath(p.clone())),
        TemporalTerm::ScopeField(p) => Some(BapaConstTerm::ScopePath(p.clone())),
        TemporalTerm::Array(items) => items
            .iter()
            .map(term_to_const)
            .collect::<Option<Vec<_>>>()
            .map(BapaConstTerm::Array),
        TemporalTerm::Arith { op, left, right } => Some(BapaConstTerm::Arith {
            op: (*op).into(),
            left: Box::new(term_to_const(left)?),
            right: Box::new(term_to_const(right)?),
        }),
        _ => None,
    }
}

fn harvest_body_atoms(
    cond: &Condition,
    key_var: Option<&str>,
    key_sort: &BapaKeySort,
    key_field_by_sig: &BTreeMap<usize, Vec<String>>,
    universe: &EventUniverse,
    named_keys: &mut BTreeSet<BapaNamedKey>,
    non_key_atoms: &mut BTreeMap<usize, BTreeSet<BapaNonKeyAtom>>,
) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            harvest_body_atoms(
                left,
                key_var,
                key_sort,
                key_field_by_sig,
                universe,
                named_keys,
                non_key_atoms,
            ) && harvest_body_atoms(
                right,
                key_var,
                key_sort,
                key_field_by_sig,
                universe,
                named_keys,
                non_key_atoms,
            )
        }
        ConditionKind::Not { inner } => harvest_body_atoms(
            inner,
            key_var,
            key_sort,
            key_field_by_sig,
            universe,
            named_keys,
            non_key_atoms,
        ),
        ConditionKind::Comparison { .. } => true,
        ConditionKind::Predicate(p) => {
            let Some(sig) = universe.find_sig(&p.namespace, &p.action, &p.kind) else {
                return true;
            };
            let sig_kpath = key_field_by_sig.get(&sig.id);
            for arg in &p.args {
                let path = arg.field_path();
                if sig.dynamic_any_fields.contains(&path) {
                    return false;
                }
                let Some((_, is_req)) = sig.fields.get(&path) else {
                    continue;
                };
                if sig_kpath.is_some_and(|kp| kp == &path) {
                    match &arg.value {
                        TemporalTerm::Wildcard => {}
                        TemporalTerm::Var(v) if key_var.is_some_and(|kv| kv == v) => {}
                        other => {
                            let Some(nk) = term_to_named_key(other, key_sort) else {
                                return false;
                            };
                            named_keys.insert(nk);
                        }
                    }
                } else {
                    match &arg.value {
                        TemporalTerm::Wildcard => {
                            if !*is_req {
                                non_key_atoms
                                    .entry(sig.id)
                                    .or_default()
                                    .insert(BapaNonKeyAtom::FieldPresent(path));
                            }
                        }
                        other => {
                            let Some(ct) = term_to_const(other) else {
                                return false;
                            };
                            non_key_atoms
                                .entry(sig.id)
                                .or_default()
                                .insert(BapaNonKeyAtom::FieldEq { path, value: ct });
                        }
                    }
                }
            }
            true
        }
        _ => false,
    }
}

/// Three-valued over-approximation of whether `sig_idx` can satisfy single-event `cond`.
fn sig_could_satisfy(
    cond: &Condition,
    sig_idx: usize,
    key_var: Option<&str>,
    universe: &EventUniverse,
) -> bool {
    sig_eval_tri(cond, sig_idx, key_var, universe) != TriBool::False
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TriBool {
    False,
    True,
    Unknown,
}

fn sig_eval_tri(
    cond: &Condition,
    sig_idx: usize,
    key_var: Option<&str>,
    universe: &EventUniverse,
) -> TriBool {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            let Some(sig) = universe.find_sig(&p.namespace, &p.action, &p.kind) else {
                return TriBool::False;
            };
            if sig.id != sig_idx {
                return TriBool::False;
            }
            for arg in &p.args {
                if !sig.fields.contains_key(&arg.field_path()) {
                    return TriBool::False;
                }
            }
            if p.args.is_empty() {
                TriBool::True
            } else {
                let all_req_wild = p.args.iter().all(|a| {
                    let is_req = sig
                        .fields
                        .get(&a.field_path())
                        .is_some_and(|(_, req)| *req);
                    is_req
                        && (matches!(a.value, TemporalTerm::Wildcard)
                            || matches!(&a.value, TemporalTerm::Var(v) if key_var == Some(v.as_str())))
                });
                if all_req_wild {
                    TriBool::True
                } else {
                    TriBool::Unknown
                }
            }
        }
        ConditionKind::And { left, right } => {
            let l = sig_eval_tri(left, sig_idx, key_var, universe);
            if l == TriBool::False {
                return TriBool::False;
            }
            let r = sig_eval_tri(right, sig_idx, key_var, universe);
            match (l, r) {
                (TriBool::False, _) | (_, TriBool::False) => TriBool::False,
                (TriBool::True, TriBool::True) => TriBool::True,
                _ => TriBool::Unknown,
            }
        }
        ConditionKind::Or { left, right } => {
            let l = sig_eval_tri(left, sig_idx, key_var, universe);
            if l == TriBool::True {
                return TriBool::True;
            }
            let r = sig_eval_tri(right, sig_idx, key_var, universe);
            match (l, r) {
                (TriBool::True, _) | (_, TriBool::True) => TriBool::True,
                (TriBool::False, TriBool::False) => TriBool::False,
                _ => TriBool::Unknown,
            }
        }
        ConditionKind::Not { inner } => match sig_eval_tri(inner, sig_idx, key_var, universe) {
            TriBool::True => TriBool::False,
            TriBool::False => TriBool::True,
            TriBool::Unknown => TriBool::Unknown,
        },
        ConditionKind::Comparison { .. } => TriBool::Unknown,
        _ => TriBool::False,
    }
}

/// Visit every statically consistent truth assignment over `atoms` in deterministic
/// order, aborting early and returning `false` if `on_mask` returns `false`.
fn for_each_consistent_mask(
    sig: &EventSigInfo,
    atoms: &[BapaNonKeyAtom],
    on_mask: &mut impl FnMut(u64) -> bool,
) -> bool {
    if atoms.len() > MAX_NON_KEY_ATOMS_PER_SIG {
        return false;
    }
    backtrack_masks(sig, atoms, 0, 0, on_mask)
}

fn backtrack_masks(
    sig: &EventSigInfo,
    atoms: &[BapaNonKeyAtom],
    idx: usize,
    cur_mask: u64,
    on_mask: &mut impl FnMut(u64) -> bool,
) -> bool {
    if idx == atoms.len() {
        if bool_exhaustiveness_ok(sig, atoms, cur_mask) {
            return on_mask(cur_mask);
        }
        return true;
    }
    // Branch `false`
    if assignment_consistent_with_prefix(atoms, idx, false, cur_mask)
        && !backtrack_masks(sig, atoms, idx + 1, cur_mask, on_mask)
    {
        return false;
    }
    // Branch `true`
    let next_mask = cur_mask | (1u64 << idx);
    if assignment_consistent_with_prefix(atoms, idx, true, cur_mask)
        && !backtrack_masks(sig, atoms, idx + 1, next_mask, on_mask)
    {
        return false;
    }
    true
}

fn is_concrete_literal(c: &BapaConstTerm) -> bool {
    matches!(
        c,
        BapaConstTerm::Bool(_)
            | BapaConstTerm::Int(_)
            | BapaConstTerm::Decimal(_)
            | BapaConstTerm::String(_)
            | BapaConstTerm::Entity { .. }
    )
}

fn concrete_literals_contradict(v1: &BapaConstTerm, v2: &BapaConstTerm) -> bool {
    if !is_concrete_literal(v1) || !is_concrete_literal(v2) {
        return false;
    }
    match (v1, v2) {
        (BapaConstTerm::Decimal(d1), BapaConstTerm::Decimal(d2)) => {
            match (parse_decimal_scaled(d1), parse_decimal_scaled(d2)) {
                (Some(s1), Some(s2)) => s1 != s2,
                _ => false,
            }
        }
        _ => v1 != v2,
    }
}

fn concrete_literals_equivalent(v1: &BapaConstTerm, v2: &BapaConstTerm) -> bool {
    if !is_concrete_literal(v1) || !is_concrete_literal(v2) {
        return false;
    }
    match (v1, v2) {
        (BapaConstTerm::Decimal(d1), BapaConstTerm::Decimal(d2)) => {
            matches!(
                (parse_decimal_scaled(d1), parse_decimal_scaled(d2)),
                (Some(s1), Some(s2)) if s1 == s2
            )
        }
        _ => v1 == v2,
    }
}

fn assignment_consistent_with_prefix(
    atoms: &[BapaNonKeyAtom],
    idx: usize,
    val: bool,
    prefix_mask: u64,
) -> bool {
    let cur = &atoms[idx];
    for (prev_idx, prev) in atoms.iter().enumerate().take(idx) {
        let prev_val = (prefix_mask & (1u64 << prev_idx)) != 0;
        match (prev, cur) {
            (BapaNonKeyAtom::FieldPresent(p1), BapaNonKeyAtom::FieldEq { path: p2, .. })
                if p1 == p2 && !prev_val && val =>
            {
                return false;
            }
            (BapaNonKeyAtom::FieldEq { path: p1, .. }, BapaNonKeyAtom::FieldPresent(p2))
                if p1 == p2 && prev_val && !val =>
            {
                return false;
            }
            (
                BapaNonKeyAtom::FieldEq {
                    path: p1,
                    value: v1,
                },
                BapaNonKeyAtom::FieldEq {
                    path: p2,
                    value: v2,
                },
            ) if p1 == p2 => {
                if prev_val && val && concrete_literals_contradict(v1, v2) {
                    return false;
                }
                if prev_val != val && concrete_literals_equivalent(v1, v2) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn bool_exhaustiveness_ok(sig: &EventSigInfo, atoms: &[BapaNonKeyAtom], mask: u64) -> bool {
    // If a required Bool field has both `== true` and `== false` set to `false`, prune.
    for (path, (sort, required)) in &sig.fields {
        if *sort != TemporalSort::Bool || !*required || sig.dynamic_any_fields.contains(path) {
            continue;
        }
        let mut false_true_lit = false;
        let mut false_false_lit = false;
        for (i, atom) in atoms.iter().enumerate() {
            let bit = (mask & (1u64 << i)) != 0;
            if let BapaNonKeyAtom::FieldEq { path: ap, value } = atom
                && ap == path
                && !bit
            {
                match value {
                    BapaConstTerm::Bool(true) => false_true_lit = true,
                    BapaConstTerm::Bool(false) => false_false_lit = true,
                    _ => {}
                }
            }
        }
        if false_true_lit && false_false_lit {
            return false;
        }
    }
    true
}

/// Residual key & request-level guard obtained after partially evaluating a single-event
/// condition at a fixed `(sig_idx, non_key_pred_bits, key_present)`.
#[derive(Debug, Clone)]
enum BapaKeyFilter<'a> {
    True,
    False,
    EqNamed(usize),
    /// Distinct from `Not(EqNamed(v))` because Dogwood `!=` returns `false` when `v` is absent.
    NeqNamed(usize),
    RequestCmp {
        op: CmpOp,
        left: &'a TemporalTerm,
        right: &'a TemporalTerm,
    },
    Not(Box<BapaKeyFilter<'a>>),
    And(Box<BapaKeyFilter<'a>>, Box<BapaKeyFilter<'a>>),
    Or(Box<BapaKeyFilter<'a>>, Box<BapaKeyFilter<'a>>),
}

impl<'a> BapaKeyFilter<'a> {
    fn mk_not(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Not(inner) => *inner,
            other => Self::Not(Box::new(other)),
        }
    }

    fn mk_and(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, r) => r,
            (l, Self::True) => l,
            (l, r) => Self::And(Box::new(l), Box::new(r)),
        }
    }

    fn mk_or(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, r) => r,
            (l, Self::False) => l,
            (l, r) => Self::Or(Box::new(l), Box::new(r)),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn partial_eval_body<'a>(
    cond: &'a Condition,
    sig_idx: usize,
    sig_kpath: Option<&[String]>,
    key_present: bool,
    key_var: Option<&str>,
    atoms: &[BapaNonKeyAtom],
    mask: u64,
    named_index: &BTreeMap<BapaNamedKey, usize>,
    universe: &EventUniverse,
) -> BapaKeyFilter<'a> {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            let l = partial_eval_body(
                left,
                sig_idx,
                sig_kpath,
                key_present,
                key_var,
                atoms,
                mask,
                named_index,
                universe,
            );
            let r = partial_eval_body(
                right,
                sig_idx,
                sig_kpath,
                key_present,
                key_var,
                atoms,
                mask,
                named_index,
                universe,
            );
            l.mk_and(r)
        }
        ConditionKind::Or { left, right } => {
            let l = partial_eval_body(
                left,
                sig_idx,
                sig_kpath,
                key_present,
                key_var,
                atoms,
                mask,
                named_index,
                universe,
            );
            let r = partial_eval_body(
                right,
                sig_idx,
                sig_kpath,
                key_present,
                key_var,
                atoms,
                mask,
                named_index,
                universe,
            );
            l.mk_or(r)
        }
        ConditionKind::Not { inner } => partial_eval_body(
            inner,
            sig_idx,
            sig_kpath,
            key_present,
            key_var,
            atoms,
            mask,
            named_index,
            universe,
        )
        .mk_not(),
        ConditionKind::Predicate(p) => {
            let Some(sig) = universe.find_sig(&p.namespace, &p.action, &p.kind) else {
                return BapaKeyFilter::False;
            };
            if sig.id != sig_idx {
                return BapaKeyFilter::False;
            }
            let mut acc = BapaKeyFilter::True;
            for arg in &p.args {
                let path = arg.field_path();
                let Some((_, is_req)) = sig.fields.get(&path) else {
                    return BapaKeyFilter::False;
                };
                if sig_kpath.is_some_and(|kp| kp == path.as_slice()) {
                    if !key_present {
                        return BapaKeyFilter::False;
                    }
                    match &arg.value {
                        TemporalTerm::Wildcard => {}
                        TemporalTerm::Var(v) if key_var == Some(v.as_str()) => {}
                        other => {
                            let Some(idx) = lookup_named_key_term(other, named_index) else {
                                return BapaKeyFilter::False;
                            };
                            acc = acc.mk_and(BapaKeyFilter::EqNamed(idx));
                        }
                    }
                } else {
                    let piece = match &arg.value {
                        TemporalTerm::Wildcard => {
                            if *is_req {
                                BapaKeyFilter::True
                            } else {
                                lookup_atom_bit(atoms, mask, &BapaNonKeyAtom::FieldPresent(path))
                            }
                        }
                        other => match term_to_const(other) {
                            Some(ct) => lookup_atom_bit(
                                atoms,
                                mask,
                                &BapaNonKeyAtom::FieldEq { path, value: ct },
                            ),
                            None => BapaKeyFilter::False,
                        },
                    };
                    acc = acc.mk_and(piece);
                }
            }
            acc
        }
        ConditionKind::Comparison { op, left, right } => {
            if let Some(kv) = key_var {
                let lm = term_mentions_var(left, kv);
                let rm = term_mentions_var(right, kv);
                if lm || rm {
                    if !key_present {
                        return BapaKeyFilter::False;
                    }
                    return match (left, right) {
                        (TemporalTerm::Var(lv), TemporalTerm::Var(rv)) if lv == kv && rv == kv => {
                            if matches!(op, CmpOp::Eq) {
                                BapaKeyFilter::True
                            } else {
                                BapaKeyFilter::False
                            }
                        }
                        (TemporalTerm::Var(v), other) | (other, TemporalTerm::Var(v))
                            if v == kv =>
                        {
                            let Some(idx) = lookup_named_key_term(other, named_index) else {
                                return BapaKeyFilter::False;
                            };
                            match op {
                                CmpOp::Eq => BapaKeyFilter::EqNamed(idx),
                                CmpOp::NotEq => BapaKeyFilter::NeqNamed(idx),
                                _ => BapaKeyFilter::False,
                            }
                        }
                        _ => BapaKeyFilter::False,
                    };
                }
            }
            BapaKeyFilter::RequestCmp {
                op: *op,
                left,
                right,
            }
        }
        _ => BapaKeyFilter::False,
    }
}

fn lookup_atom_bit(
    atoms: &[BapaNonKeyAtom],
    mask: u64,
    needle: &BapaNonKeyAtom,
) -> BapaKeyFilter<'static> {
    match atoms.iter().position(|a| a == needle) {
        Some(i) if (mask & (1u64 << i)) != 0 => BapaKeyFilter::True,
        _ => BapaKeyFilter::False,
    }
}

fn lookup_named_key_term(
    term: &TemporalTerm,
    named_index: &BTreeMap<BapaNamedKey, usize>,
) -> Option<usize> {
    let candidate = match term {
        TemporalTerm::String(s) => BapaNamedKey::StringLit(s.clone()),
        TemporalTerm::Integer(n) => BapaNamedKey::IntLit(*n),
        TemporalTerm::Entity { ty, id } => BapaNamedKey::EntityLit {
            ty: ty.clone(),
            id: id.clone(),
        },
        TemporalTerm::ContextField(p) => BapaNamedKey::ContextPath(p.clone()),
        TemporalTerm::ScopeField(p) => BapaNamedKey::ScopePath(p.clone()),
        _ => return None,
    };
    named_index.get(&candidate).copied()
}

fn empty_bapa_meta(
    plan: &BapaDistinctPlan,
    current_ts_var: String,
    em: &mut SmtEmitter,
) -> BapaEncodedMeta {
    let total_history_var = em.declare_const("bapa_total", "Int");
    em.assert(format!("(= {total_history_var} 0)"));
    em.query_value(total_history_var.clone());
    BapaEncodedMeta {
        plan: plan.clone(),
        current_ts_var,
        current_slot: SymEventSlot {
            sig_var: "0".to_string(),
            fixed_sig: Some(0),
            fields: BTreeMap::new(),
        },
        cur_key_query_var: None,
        cur_key_active_var: "false".to_string(),
        named_key_vars: Vec::new(),
        venn_pools: Vec::new(),
        unkeyed_mult_vars: BTreeMap::new(),
        template_slots: BTreeMap::new(),
        template_slots_by_key_pres: BTreeMap::new(),
        bucket_total_vars: BTreeMap::new(),
        total_history_var,
    }
}

/// Emit the exact event-materializable BAPA anonymous value-pool SMT encoding for all
/// `sides` (single-side or `ColdStart` dual-side sharing the same history).
pub fn encode_bapa_distinct(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    plan: &BapaDistinctPlan,
    universe: &EventUniverse,
    max_total_history_override: Option<u64>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> BapaEncodedMeta {
    // 1. Current timestamp s_n ∈ [i64::MIN, i64::MAX].
    let current_ts_var = em.declare_const("bapa_sn", "Int");
    em.assert(format!("(>= {current_ts_var} {I64_MIN_STR})"));
    em.assert(format!("(<= {current_ts_var} {I64_MAX_STR})"));
    em.query_value(current_ts_var.clone());

    if plan.basic_classes.len() > MAX_BAPA_BASIC_CLASSES
        || plan
            .basic_classes
            .iter()
            .enumerate()
            .any(|(idx, bc)| bc.id != idx || bc.id >= 64)
        || plan
            .non_key_atoms_by_sig
            .values()
            .any(|atoms| atoms.len() > MAX_NON_KEY_ATOMS_PER_SIG || atoms.len() >= 64)
    {
        em.note_unsupported(format!(
            "BAPA 计划基本类或原子数量超出安全边界（basic_classes={}, 上限={MAX_BAPA_BASIC_CLASSES}）",
            plan.basic_classes.len()
        ));
        return empty_bapa_meta(plan, current_ts_var, em);
    }

    let Some(&(_, primary_bridge)) = sides.first() else {
        return empty_bapa_meta(plan, current_ts_var, em);
    };

    // 2. Current decision step event slot u_n (Observe-Before-Decide).
    let current_slot = declare_event_slot(
        em,
        universe,
        "bapa_cur",
        Some(&universe.current_decision_sigs),
        true,
        primary_bridge,
        config.mirror,
        "true",
    );

    // Extract current step's counted key value (if any decision signature is keyed).
    let (cur_key_val, cur_key_active_var, cur_key_query_var) =
        build_current_step_key(&current_slot, plan, universe, em);

    // 3. Resolve named keys and construct canonical representatives to prevent aliasing
    //    double-counting (e.g., `context.a == "alice"`).
    let named_vals: Vec<SymVal> = plan
        .named_keys
        .iter()
        .map(|k| resolve_named_key_across_sides(k, sides, em))
        .collect();

    let keyed_class_ids: Vec<usize> = plan
        .basic_classes
        .iter()
        .filter(|c| c.has_key_field)
        .map(|c| c.id)
        .collect();

    let mut named_key_vars = Vec::with_capacity(plan.named_keys.len());
    for (v, key) in plan.named_keys.iter().enumerate() {
        let nv = &named_vals[v];
        let alias_earlier = if v == 0 {
            "false".to_string()
        } else {
            let mut eqs = Vec::with_capacity(v);
            for earlier in named_vals.iter().take(v) {
                match sym_dom_eq_checked(nv, earlier) {
                    Some(eq) => eqs.push(eq),
                    None => {
                        em.note_unsupported("BAPA 具名键别名比较含不支持类型");
                        eqs.push("false".to_string());
                    }
                }
            }
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            smt_or_many(&refs)
        };
        let canon_expr = smt_and_many(&[&nv.pres, &format!("(not {alias_earlier})")]);
        let canon_var = em.declare_const(&format!("bapa_nk{v}_canon"), "Bool");
        em.assert(format!("(= {canon_var} {canon_expr})"));
        em.query_value(canon_var.clone());

        let val_query_var = declare_key_query_var(nv, &format!("bapa_nk{v}_q"), &plan.key_sort, em);

        let mut class_mult_vars = BTreeMap::new();
        let mut class_present_vars = BTreeMap::new();
        for &cid in &keyed_class_ids {
            let compat = sym_val_compatible_with_class_key(nv, cid, plan, universe);
            if compat == "false" {
                continue;
            }
            let mv = em.declare_const(&format!("bapa_mn_{v}_c{cid}"), "Int");
            em.assert(format!("(>= {mv} 0)"));
            em.assert(format!("(=> (not {canon_var}) (= {mv} 0))"));
            if compat != "true" {
                em.assert(format!("(=> (not {compat}) (= {mv} 0))"));
            }
            em.query_value(mv.clone());

            let pv = em.define_fun(
                &format!("bapa_pn_{v}_c{cid}"),
                "Bool",
                &format!("(> {mv} 0)"),
            );
            class_mult_vars.insert(cid, mv);
            class_present_vars.insert(cid, pv);
        }

        named_key_vars.push(BapaNamedKeyVars {
            key_idx: v,
            key: key.clone(),
            canon_var,
            val_query_var,
            class_mult_vars,
            class_present_vars,
        });
    }

    // Current step key equals canonical named key `v`.
    let mut cur_eq_named: Vec<String> = Vec::with_capacity(named_key_vars.len());
    for (v, nkv) in named_key_vars.iter().enumerate() {
        if cur_key_val.is_statically_absent() {
            cur_eq_named.push("false".to_string());
        } else {
            let eq = match sym_dom_eq_checked(&cur_key_val, &named_vals[v]) {
                Some(e) => e,
                None => {
                    em.note_unsupported("BAPA 当前步键值与具名键比较含不支持类型");
                    "false".to_string()
                }
            };
            let expr = smt_and_many(&[&cur_key_active_var, &nkv.canon_var, &eq]);
            cur_eq_named.push(em.define_fun(&format!("bapa_cur_eq_n{v}"), "Bool", &expr));
        }
    }
    let cur_eq_refs: Vec<&str> = cur_eq_named.iter().map(String::as_str).collect();
    let cur_is_named = em.define_fun("bapa_cur_is_named", "Bool", &smt_or_many(&cur_eq_refs));

    // 4. Non-empty exact Venn profiles P ⊆ KeyedClasses (`1 .. (1 << K)`).
    let k_count = keyed_class_ids.len();
    let mut venn_pools: Vec<BapaVennPoolVars> = Vec::new();
    let mut cur_in_pool_all: Vec<String> = Vec::new();
    let cur_can_be_anon = cur_key_active_var != "false";

    if k_count > 0 && k_count <= MAX_BAPA_BASIC_CLASSES {
        for submask in 1usize..(1usize << k_count) {
            let mut class_mask = 0u64;
            let mut members = Vec::new();
            for (bit, &cid) in keyed_class_ids.iter().enumerate() {
                if cid < 64 && (submask & (1usize << bit)) != 0 {
                    class_mask |= 1u64 << cid;
                    members.push(cid);
                }
            }
            let Some(entity_ty) = venn_pool_common_entity_type(&members, plan, universe) else {
                continue;
            };
            let n_var = em.declare_const(&format!("bapa_np_{class_mask}"), "Int");
            em.assert(format!("(>= {n_var} 0)"));
            em.query_value(n_var.clone());

            let mut class_mult_vars = BTreeMap::new();
            for &cid in &members {
                let m_var = em.declare_const(&format!("bapa_mp_{class_mask}_c{cid}"), "Int");
                em.assert(format!("(>= {m_var} {n_var})"));
                em.assert(format!("(=> (= {n_var} 0) (= {m_var} 0))"));
                em.query_value(m_var.clone());
                class_mult_vars.insert(cid, m_var);
            }

            let cur_compat = if cur_can_be_anon {
                let parts: Vec<String> = members
                    .iter()
                    .map(|&cid| {
                        sym_val_compatible_with_class_key(&cur_key_val, cid, plan, universe)
                    })
                    .collect();
                let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
                smt_and_many(&refs)
            } else {
                "false".to_string()
            };

            let cur_in_pool_var = if cur_can_be_anon && cur_compat != "false" {
                let sel = em.declare_const(&format!("bapa_cur_p_{class_mask}"), "Bool");
                let guard = smt_and_many(&[
                    &cur_key_active_var,
                    &format!("(not {cur_is_named})"),
                    &format!("(>= {n_var} 1)"),
                    &cur_compat,
                ]);
                em.assert(format!("(=> {sel} {guard})"));
                em.query_value(sel.clone());
                cur_in_pool_all.push(sel.clone());
                Some(sel)
            } else {
                None
            };

            venn_pools.push(BapaVennPoolVars {
                mask: class_mask,
                distinct_var: n_var,
                class_mult_vars,
                cur_in_pool_var,
                entity_ty,
            });
        }
    }

    // Current step anonymous key belongs to at most one Venn pool.
    if cur_in_pool_all.len() > 1 {
        let sum_sel: Vec<String> = cur_in_pool_all
            .iter()
            .map(|s| format!("(ite {s} 1 0)"))
            .collect();
        em.assert(format!("(<= (+ {}) 1)", sum_sel.join(" ")));
    }

    // 5. Unkeyed / absent-key basic classes.
    let mut unkeyed_mult_vars: BTreeMap<usize, String> = BTreeMap::new();
    for bc in &plan.basic_classes {
        if !bc.has_key_field {
            let mv = em.declare_const(&format!("bapa_mu_c{}", bc.id), "Int");
            em.assert(format!("(>= {mv} 0)"));
            em.query_value(mv.clone());
            unkeyed_mult_vars.insert(bc.id, mv);
        }
    }

    // 6. Total events per basic class `total_events(e)` and realizability template slots.
    let mut class_total_vars: Vec<String> = Vec::with_capacity(plan.basic_classes.len());
    for bc in &plan.basic_classes {
        let mut terms: Vec<String> = Vec::new();
        if bc.has_key_field {
            for nkv in &named_key_vars {
                if let Some(mv) = nkv.class_mult_vars.get(&bc.id) {
                    terms.push(mv.clone());
                }
            }
            for pool in &venn_pools {
                if let Some(mv) = pool.class_mult_vars.get(&bc.id) {
                    terms.push(mv.clone());
                }
            }
        } else if let Some(mv) = unkeyed_mult_vars.get(&bc.id) {
            terms.push(mv.clone());
        }
        let sum_expr = smt_sum(&terms);
        let tv = em.define_fun(&format!("bapa_ctot_{}", bc.id), "Int", &sum_expr);
        class_total_vars.push(tv);
    }

    // BAPA-2: Group basic classes by `(sig_idx, non_key_pred_bits, has_key_field)` so
    // key-present (`kpres`) and key-absent (`not kpres`) classes each receive an independent
    // witness slot and `emit_slot_event_conformance` / `side_event_ok` automatically enforce
    // required fields, direct pins, and transitive `MirrorMode::Strict` presence.
    let mut template_active_terms: BTreeMap<(usize, u64, bool), Vec<String>> = BTreeMap::new();
    for bc in &plan.basic_classes {
        template_active_terms
            .entry((bc.sig_idx, bc.non_key_pred_bits, bc.has_key_field))
            .or_default()
            .push(format!("(> {} 0)", class_total_vars[bc.id]));
    }
    let mut template_slots_by_key_pres: BTreeMap<(usize, u64, bool), SymEventSlot> =
        BTreeMap::new();
    let mut template_active_vars: BTreeMap<(usize, u64, bool), String> = BTreeMap::new();
    let shared_pks = universe
        .side_partition_keys
        .first()
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    for ((sig_idx, mask, has_key_field), actives) in template_active_terms {
        let kflag = u8::from(has_key_field);
        let refs: Vec<&str> = actives.iter().map(String::as_str).collect();
        let active_expr = em.define_fun(
            &format!("bapa_tact_s{sig_idx}_m{mask}_k{kflag}"),
            "Bool",
            &smt_or_many(&refs),
        );
        let allowed = [sig_idx];
        let tpl = declare_event_slot(
            em,
            universe,
            &format!("bapa_tpl_s{sig_idx}_m{mask}_k{kflag}"),
            Some(allowed.as_slice()),
            false,
            primary_bridge,
            config.mirror,
            &active_expr,
        );
        if let Some(atoms) = plan.non_key_atoms_by_sig.get(&sig_idx) {
            for (bit, atom) in atoms.iter().enumerate() {
                if bit >= 64 {
                    continue;
                }
                let want_true = (mask & (1u64 << bit)) != 0;
                let a_expr = eval_non_key_atom_on_slot(&tpl, atom, sides, em);
                let req = if want_true {
                    a_expr
                } else {
                    format!("(not {a_expr})")
                };
                em.assert(format!("(=> {active_expr} {req})"));
            }
        }
        if let Some(kpath) = plan.key_field_by_sig.get(&sig_idx) {
            let kpres = tpl.field_val(kpath).pres;
            if has_key_field {
                if kpres != "true" {
                    em.assert(format!("(=> {active_expr} {kpres})"));
                }
            } else {
                em.assert(format!("(=> {active_expr} (not {kpres}))"));
            }
        }
        // Any retained history event sits in the current request's partition.
        if !shared_pks.is_empty() {
            let same_pk = same_partition_key(&tpl, &current_slot, shared_pks);
            em.assert(format!("(=> {active_expr} {same_pk})"));
        }
        template_active_vars.insert((sig_idx, mask, has_key_field), active_expr);
        template_slots_by_key_pres.insert((sig_idx, mask, has_key_field), tpl);
    }
    // Populate legacy 2-tuple `template_slots` (preserving cross-module witness reader layout).
    // When both `has_key_field == true` and `false` slots exist and only the absent-key class is
    // active, mirror the inactive keyed slot's tracked fields from the absent-key slot (a
    // conservative extension since the keyed slot is unconstrained while inactive).
    let mut template_slots: BTreeMap<(usize, u64), SymEventSlot> = BTreeMap::new();
    for (&(sig_idx, mask, has_key_field), tpl) in &template_slots_by_key_pres {
        if has_key_field || !template_slots.contains_key(&(sig_idx, mask)) {
            template_slots.insert((sig_idx, mask), tpl.clone());
        }
    }
    for (&(sig_idx, mask), tpl_true) in &template_slots {
        if let (Some(tpl_false), Some(act_true), Some(act_false)) = (
            template_slots_by_key_pres.get(&(sig_idx, mask, false)),
            template_active_vars.get(&(sig_idx, mask, true)),
            template_active_vars.get(&(sig_idx, mask, false)),
        ) {
            let mut copy_eqs = Vec::new();
            for (path, fv_t) in &tpl_true.fields {
                if let Some(fv_f) = tpl_false.fields.get(path) {
                    copy_eqs.push(format!("(= {} {})", fv_t.pres_var, fv_f.pres_var));
                    copy_eqs.push(format!("(= {} {})", fv_t.val_var, fv_f.val_var));
                    if let (Some(ty_t), Some(ty_f)) = (&fv_t.ty_var, &fv_f.ty_var) {
                        copy_eqs.push(format!("(= {ty_t} {ty_f})"));
                    }
                }
            }
            if !copy_eqs.is_empty() {
                let refs: Vec<&str> = copy_eqs.iter().map(String::as_str).collect();
                em.assert(format!(
                    "(=> (and (not {act_true}) {act_false}) {})",
                    smt_and_many(&refs)
                ));
            }
        }
    }

    // 7. Bucket totals `M_b`, `StrictTicks` capacity, and physical total history cap.
    let mut bucket_class_terms: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for bc in &plan.basic_classes {
        bucket_class_terms
            .entry(bc.bucket_idx)
            .or_default()
            .push(class_total_vars[bc.id].clone());
    }

    let max_valid_age = em.define_fun(
        "bapa_maxage",
        "Int",
        &format!("(- {current_ts_var} {I64_MIN_STR})"),
    );
    let min_valid: u64 = if config.clock == ClockDiscipline::StrictTicks {
        1
    } else {
        0
    };

    let mut bucket_total_vars: BTreeMap<usize, String> = BTreeMap::new();
    let mut all_bucket_totals: Vec<String> = Vec::new();
    for (bi, terms) in bucket_class_terms {
        let mb = em.declare_const(&format!("bapa_mb_{bi}"), "Int");
        em.assert(format!("(= {mb} {})", smt_sum(&terms)));
        em.query_value(mb.clone());

        let avail = match plan.buckets[bi] {
            Tier2Bucket::AgeRange(r) => {
                let eff_lo = r.min_age.max(min_valid);
                let hi_lit = r.max_age.to_string();
                let eff_hi = em.define_fun(
                    &format!("bapa_bhi_{bi}"),
                    "Int",
                    &format!("(ite (< {hi_lit} {max_valid_age}) {hi_lit} {max_valid_age})"),
                );
                em.define_fun(
                    &format!("bapa_bav_{bi}"),
                    "Int",
                    &format!("(ite (> {eff_lo} {eff_hi}) 0 (+ (- {eff_hi} {eff_lo}) 1))"),
                )
            }
            Tier2Bucket::FutureArrival => em.define_fun(
                &format!("bapa_bav_{bi}"),
                "Int",
                &format!("(- {I64_MAX_STR} {current_ts_var})"),
            ),
        };

        if config.clock == ClockDiscipline::StrictTicks {
            em.assert(format!("(<= {mb} {avail})"));
        } else {
            em.assert(format!("(=> (> {mb} 0) (> {avail} 0))"));
        }

        all_bucket_totals.push(mb.clone());
        bucket_total_vars.insert(bi, mb);
    }

    let cap = max_total_history_override.map_or(config.tier2.max_phys_history, |o| {
        o.min(config.tier2.max_phys_history)
    });
    let total_history_var = em.declare_const("bapa_total", "Int");
    em.assert(format!(
        "(= {total_history_var} {})",
        smt_sum(&all_bucket_totals)
    ));
    em.assert(format!("(<= {total_history_var} {cap})"));
    em.query_value(total_history_var.clone());

    // 8. Bridge every side leaf SMT variable `(= leaf_smt expr)`.
    let named_index: BTreeMap<BapaNamedKey, usize> = plan
        .named_keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), i))
        .collect();

    for (side_idx, &(bundle, bridge)) in sides.iter().enumerate() {
        let o_n = side_event_ok(
            &current_slot,
            side_idx,
            universe,
            config.mirror,
            Some(bridge),
            em,
        );
        let mut class_vis: Vec<String> = Vec::with_capacity(plan.basic_classes.len());
        for bc in &plan.basic_classes {
            let sig = &universe.signatures[bc.sig_idx];
            if !sig.side_valid.get(side_idx).copied().unwrap_or(false) {
                class_vis.push("false".to_string());
                continue;
            }
            let vis = if let Some(tpl) = template_slots_by_key_pres.get(&(
                bc.sig_idx,
                bc.non_key_pred_bits,
                bc.has_key_field,
            )) {
                let mut ok = side_event_ok(tpl, side_idx, universe, config.mirror, None, em);
                // Statically fold `class_vis` to `false` when an absent-key class omits a field
                // required, pinned, or transitively forced present under `MirrorMode::Strict` on
                // `side_idx` (covering synthetic universes where the field may not be in `tpl.fields`).
                if !bc.has_key_field
                    && let Some(kpath) = plan.key_field_by_sig.get(&bc.sig_idx)
                {
                    let is_req_on_side = |p: &Vec<String>| {
                        sig.side_required_fields
                            .get(&side_idx)
                            .is_some_and(|rs| rs.contains(p))
                            || (config.mirror != MirrorMode::Unchecked
                                && sig.side_pins.get(side_idx).is_some_and(|ps| {
                                    ps.iter().any(|q| q.field_path() == p.as_slice())
                                }))
                    };
                    let forced_present = is_req_on_side(kpath)
                        || (config.mirror == MirrorMode::Strict
                            && super::clock_monitor::same_mirror_source_groups(sig, side_idx)
                                .values()
                                .any(|g| {
                                    g.iter().any(|p| p == kpath) && g.iter().any(is_req_on_side)
                                }));
                    if forced_present {
                        ok = "false".to_string();
                    }
                }
                ok
            } else {
                "true".to_string()
            };
            class_vis.push(vis);
        }

        let mut cx = BapaSideCx {
            em,
            plan,
            universe,
            bridge,
            current_slot: &current_slot,
            current_vis: &o_n,
            named_index: &named_index,
            named_vals: &named_vals,
            named_key_vars: &named_key_vars,
            cur_eq_named: &cur_eq_named,
            cur_is_named: &cur_is_named,
            venn_pools: &venn_pools,
            unkeyed_mult_vars: &unkeyed_mult_vars,
            class_vis: &class_vis,
            agg_cache: BTreeMap::new(),
        };
        let empty_let = BTreeMap::new();
        for leaf in bundle.executable_leaves() {
            let Some(leaf_smt) = bridge.leaf_smt.get(&leaf.id) else {
                continue;
            };
            let expr = cx.compile_cond(&leaf.condition, &empty_let);
            cx.em.assert(format!("(= {leaf_smt} {expr})"));
        }
    }

    BapaEncodedMeta {
        plan: plan.clone(),
        current_ts_var,
        current_slot,
        cur_key_query_var,
        cur_key_active_var,
        named_key_vars,
        venn_pools,
        unkeyed_mult_vars,
        template_slots,
        template_slots_by_key_pres,
        bucket_total_vars,
        total_history_var,
    }
}

fn sym_val_compatible_with_sort(sv: &SymVal, sort: &TemporalSort) -> String {
    if sv.is_statically_absent() {
        return "false".to_string();
    }
    match (&sv.payload, sort) {
        (SymPayload::String(_), TemporalSort::String)
        | (SymPayload::Int { .. }, TemporalSort::Int)
        | (SymPayload::Bool(_), TemporalSort::Bool)
        | (SymPayload::Decimal(_), TemporalSort::Decimal) => "true".to_string(),
        (SymPayload::Entity { ty, .. }, TemporalSort::Entity { allowed_types }) => {
            if allowed_types.is_empty() || allowed_types.iter().any(|t| *ty == smt_str(t)) {
                "true".to_string()
            } else if ty.starts_with('"')
                && !ty.contains('\\')
                && matches!(
                    parse_single_sexpr(ty),
                    Ok(SExpr::StringLit(ref decoded))
                        if !allowed_types.iter().any(|t| t == decoded)
                )
            {
                "false".to_string()
            } else {
                let choices: Vec<String> = allowed_types
                    .iter()
                    .map(|t| format!("(= {ty} {})", smt_str(t)))
                    .collect();
                let refs: Vec<&str> = choices.iter().map(String::as_str).collect();
                smt_or_many(&refs)
            }
        }
        _ => "false".to_string(),
    }
}

fn sym_val_compatible_with_class_key(
    sv: &SymVal,
    cid: usize,
    plan: &BapaDistinctPlan,
    universe: &EventUniverse,
) -> String {
    let Some(bc) = plan.basic_classes.get(cid) else {
        return "false".to_string();
    };
    let Some(sig) = universe.signatures.get(bc.sig_idx) else {
        return "false".to_string();
    };
    let Some(kpath) = plan.key_field_by_sig.get(&bc.sig_idx) else {
        return "false".to_string();
    };
    if sig.dynamic_any_fields.contains(kpath) {
        return "false".to_string();
    }
    if !sig.side_field_sorts.is_empty() {
        let side_checks: Vec<String> = sig
            .side_field_sorts
            .iter()
            .filter(|&(&s_idx, _)| sig.side_valid.get(s_idx).copied().unwrap_or(false))
            .filter_map(|(_, smap)| smap.get(kpath))
            .map(|s| sym_val_compatible_with_sort(sv, s))
            .collect();
        if !side_checks.is_empty() {
            let refs: Vec<&str> = side_checks.iter().map(String::as_str).collect();
            return smt_or_many(&refs);
        }
    }
    let Some((field_sort, _)) = sig.fields.get(kpath) else {
        return "false".to_string();
    };
    sym_val_compatible_with_sort(sv, field_sort)
}

fn class_allowed_entity_types(
    cid: usize,
    plan: &BapaDistinctPlan,
    universe: &EventUniverse,
) -> Option<Option<BTreeSet<String>>> {
    let bc = plan.basic_classes.get(cid)?;
    let sig = universe.signatures.get(bc.sig_idx)?;
    let kpath = plan.key_field_by_sig.get(&bc.sig_idx)?;
    if sig.dynamic_any_fields.contains(kpath) {
        return None;
    }
    if !sig.side_field_sorts.is_empty() {
        let mut found_side_sort = false;
        let mut found_entity = false;
        let mut union = BTreeSet::new();
        for (&s_idx, smap) in &sig.side_field_sorts {
            if !sig.side_valid.get(s_idx).copied().unwrap_or(false) {
                continue;
            }
            if let Some(sort) = smap.get(kpath) {
                found_side_sort = true;
                if let TemporalSort::Entity { allowed_types } = sort {
                    found_entity = true;
                    if allowed_types.is_empty() {
                        return Some(None);
                    }
                    union.extend(allowed_types.iter().cloned());
                }
            }
        }
        if found_side_sort {
            return if found_entity {
                Some(Some(union))
            } else {
                None
            };
        }
    }
    match sig.fields.get(kpath).map(|(s, _)| s)? {
        TemporalSort::Entity { allowed_types } => {
            if allowed_types.is_empty() {
                Some(None)
            } else {
                Some(Some(allowed_types.iter().cloned().collect()))
            }
        }
        _ => None,
    }
}

fn select_common_entity_type(
    common: &BTreeSet<String>,
    binder_ty: &str,
    universe: &EventUniverse,
) -> Option<String> {
    if common.is_empty() {
        return None;
    }
    let open: Vec<&str> = common
        .iter()
        .map(String::as_str)
        .filter(|t| !universe.enum_entities.contains_key(*t))
        .collect();
    let candidates: Vec<&str> = if open.is_empty() {
        common.iter().map(String::as_str).collect()
    } else {
        open
    };
    if let Some(&exact) = candidates.iter().find(|&&t| t == binder_ty) {
        return Some(exact.to_string());
    }
    let suffix = format!("::{binder_ty}");
    if let Some(&suffixed) = candidates.iter().find(|&&t| t.ends_with(&suffix)) {
        return Some(suffixed.to_string());
    }
    candidates.first().map(|&t| t.to_string())
}

/// Returns `None` if `members` share no common key type (pool is uninhabitable).
/// Returns `Some(entity_ty)` when inhabitable, choosing a single deterministic
/// common entity type for constrained `BapaKeySort::Entity` pools.
fn venn_pool_common_entity_type(
    members: &[usize],
    plan: &BapaDistinctPlan,
    universe: &EventUniverse,
) -> Option<Option<String>> {
    let BapaKeySort::Entity(binder_ty) = &plan.key_sort else {
        return Some(None);
    };
    let mut common: Option<BTreeSet<String>> = None;
    for &cid in members {
        let allowed_opt = class_allowed_entity_types(cid, plan, universe)?;
        if let Some(allowed) = allowed_opt {
            common = match common {
                None => Some(allowed),
                Some(prev) => Some(prev.intersection(&allowed).cloned().collect()),
            };
        }
    }
    match common {
        None => Some(None),
        Some(set) => select_common_entity_type(&set, binder_ty, universe).map(Some),
    }
}

fn build_current_step_key(
    current_slot: &SymEventSlot,
    plan: &BapaDistinctPlan,
    universe: &EventUniverse,
    em: &mut SmtEmitter,
) -> (SymVal, String, Option<String>) {
    let mut keyed_sigs: Vec<(String, SymVal)> = Vec::new();
    for &sig_id in &universe.current_decision_sigs {
        let Some(kpath) = plan.key_field_by_sig.get(&sig_id) else {
            continue;
        };
        let is_sig = current_slot.matches_sig(sig_id);
        if is_sig == "false" {
            continue;
        }
        let fv = current_slot.field_val(kpath);
        if !fv.is_statically_absent() {
            keyed_sigs.push((is_sig, fv));
        }
    }
    if keyed_sigs.is_empty() {
        return (SymVal::absent(), "false".to_string(), None);
    }

    let mut active_parts = Vec::with_capacity(keyed_sigs.len());
    for (is_sig, fv) in &keyed_sigs {
        active_parts.push(smt_and_many(&[is_sig, &fv.pres]));
    }
    let active_refs: Vec<&str> = active_parts.iter().map(String::as_str).collect();
    let active_var = em.declare_const("bapa_cur_kact", "Bool");
    em.assert(format!("(= {active_var} {})", smt_or_many(&active_refs)));
    em.query_value(active_var.clone());

    let merged = if keyed_sigs.len() == 1 {
        let (_, fv) = &keyed_sigs[0];
        SymVal {
            pres: active_var.clone(),
            payload: fv.payload.clone(),
        }
    } else {
        match &plan.key_sort {
            BapaKeySort::String => {
                let mut acc = smt_str("");
                for (is_sig, fv) in keyed_sigs.iter().rev() {
                    if let SymPayload::String(s) = &fv.payload {
                        acc = format!("(ite {is_sig} {s} {acc})");
                    }
                }
                let v = em.define_fun("bapa_cur_kstr", "String", &acc);
                SymVal {
                    pres: active_var.clone(),
                    payload: SymPayload::String(v),
                }
            }
            BapaKeySort::Int => {
                let mut acc = "0".to_string();
                for (is_sig, fv) in keyed_sigs.iter().rev() {
                    if let SymPayload::Int { smt, .. } = &fv.payload {
                        acc = format!("(ite {is_sig} {smt} {acc})");
                    }
                }
                let v = em.define_fun("bapa_cur_kint", "Int", &acc);
                SymVal {
                    pres: active_var.clone(),
                    payload: SymPayload::Int {
                        smt: v,
                        known_slot: None,
                    },
                }
            }
            BapaKeySort::Entity(_) => {
                let mut acc_ty = smt_str("");
                let mut acc_eid = smt_str("");
                for (is_sig, fv) in keyed_sigs.iter().rev() {
                    if let SymPayload::Entity { ty, eid } = &fv.payload {
                        acc_ty = format!("(ite {is_sig} {ty} {acc_ty})");
                        acc_eid = format!("(ite {is_sig} {eid} {acc_eid})");
                    }
                }
                let ty = em.define_fun("bapa_cur_kty", "String", &acc_ty);
                let eid = em.define_fun("bapa_cur_keid", "String", &acc_eid);
                SymVal {
                    pres: active_var.clone(),
                    payload: SymPayload::Entity { ty, eid },
                }
            }
        }
    };

    let qvar = declare_key_query_var(&merged, "bapa_cur_kq", &plan.key_sort, em);
    (merged, active_var, qvar)
}

fn declare_key_query_var(
    sv: &SymVal,
    tag: &str,
    key_sort: &BapaKeySort,
    em: &mut SmtEmitter,
) -> Option<String> {
    if sv.is_statically_absent() {
        return None;
    }
    match (&sv.payload, key_sort) {
        (SymPayload::String(s), BapaKeySort::String) => {
            let v = em.declare_const(tag, "String");
            em.assert(format!("(=> {} (= {v} {s}))", sv.pres));
            em.query_value(v.clone());
            Some(v)
        }
        (SymPayload::Int { smt, .. }, BapaKeySort::Int) => {
            let v = em.declare_const(tag, "Int");
            em.assert(format!("(=> {} (= {v} {smt}))", sv.pres));
            em.query_value(v.clone());
            Some(v)
        }
        (SymPayload::Entity { eid, .. }, BapaKeySort::Entity(_)) => {
            let v = em.declare_const(tag, "String");
            em.assert(format!("(=> {} (= {v} {eid}))", sv.pres));
            em.query_value(v.clone());
            Some(v)
        }
        _ => None,
    }
}

fn resolve_ctx_across_sides(
    path: &[String],
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    em: &mut SmtEmitter,
) -> SymVal {
    for &(_, bridge) in sides {
        let v = bridge.resolve_context_path(path);
        if !v.is_statically_absent() {
            if let Some(reason) = v.unsupported_reason() {
                em.note_unsupported(reason.to_string());
            }
            if let SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) = &v.payload {
                em.prefer_int2bv_bridge(smt);
            }
            return v;
        }
    }
    SymVal::absent()
}

fn resolve_scope_across_sides(
    path: &[String],
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    em: &mut SmtEmitter,
) -> SymVal {
    for &(_, bridge) in sides {
        let v = bridge.resolve_scope_path(path);
        if !v.is_statically_absent() {
            if let Some(reason) = v.unsupported_reason() {
                em.note_unsupported(reason.to_string());
            }
            if let SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) = &v.payload {
                em.prefer_int2bv_bridge(smt);
            }
            return v;
        }
    }
    SymVal::absent()
}

fn resolve_named_key_across_sides(
    key: &BapaNamedKey,
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    em: &mut SmtEmitter,
) -> SymVal {
    match key {
        BapaNamedKey::StringLit(s) => {
            if has_unsupported_smt_unicode(s) {
                em.note_unsupported("BAPA 字符串具名键含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点");
                SymVal::unsupported("unsupported SMT-LIB Unicode code point")
            } else {
                SymVal::present_string(smt_str(s))
            }
        }
        BapaNamedKey::IntLit(n) => SymVal::present_int(smt_int(*n)),
        BapaNamedKey::EntityLit { ty, id } => {
            if has_unsupported_smt_unicode(ty) || has_unsupported_smt_unicode(id) {
                em.note_unsupported("BAPA 实体具名键含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点");
                SymVal::unsupported("unsupported SMT-LIB Unicode code point")
            } else {
                SymVal::present_entity(smt_str(ty), smt_str(id))
            }
        }
        BapaNamedKey::ContextPath(p) => resolve_ctx_across_sides(p, sides, em),
        BapaNamedKey::ScopePath(p) => resolve_scope_across_sides(p, sides, em),
    }
}

fn compile_const_term(
    ct: &BapaConstTerm,
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    em: &mut SmtEmitter,
) -> SymVal {
    match ct {
        BapaConstTerm::Bool(b) => SymVal::present_bool(b.to_string()),
        BapaConstTerm::Int(n) => SymVal::present_int(smt_int(*n)),
        BapaConstTerm::Decimal(d) => parse_decimal_scaled(d)
            .map(|v| SymVal::present_decimal(smt_int(v)))
            .unwrap_or_else(SymVal::absent),
        BapaConstTerm::String(s) => {
            if has_unsupported_smt_unicode(s) {
                em.note_unsupported("BAPA 字符串常量含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点");
                SymVal::unsupported("unsupported SMT-LIB Unicode code point")
            } else {
                SymVal::present_string(smt_str(s))
            }
        }
        BapaConstTerm::Entity { ty, id } => {
            if has_unsupported_smt_unicode(ty) || has_unsupported_smt_unicode(id) {
                em.note_unsupported("BAPA 实体常量含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点");
                SymVal::unsupported("unsupported SMT-LIB Unicode code point")
            } else {
                SymVal::present_entity(smt_str(ty), smt_str(id))
            }
        }
        BapaConstTerm::ContextPath(p) => resolve_ctx_across_sides(p, sides, em),
        BapaConstTerm::ScopePath(p) => resolve_scope_across_sides(p, sides, em),
        BapaConstTerm::Array(items) => {
            let vals: Vec<SymVal> = items
                .iter()
                .map(|i| compile_const_term(i, sides, em))
                .collect();
            let pres_refs: Vec<&str> = vals.iter().map(|v| v.pres.as_str()).collect();
            SymVal {
                pres: smt_and_many(&pres_refs),
                payload: SymPayload::FiniteSet(vals),
            }
        }
        BapaConstTerm::Arith { op, left, right } => {
            let l = compile_const_term(left, sides, em);
            let r = compile_const_term(right, sides, em);
            if let (SymPayload::Int { smt: ls, .. }, SymPayload::Int { smt: rs, .. }) =
                (&l.payload, &r.payload)
            {
                let op_s = match op {
                    BapaArithOp::Add => "+",
                    BapaArithOp::Sub => "-",
                    BapaArithOp::Mul => "*",
                };
                let raw = format!("({op_s} {ls} {rs})");
                let clamped = em.define_fun("bapa_car", "Int", &clamp_i64_smt(&raw));
                SymVal {
                    pres: smt_and_many(&[&l.pres, &r.pres]),
                    payload: SymPayload::Int {
                        smt: clamped,
                        known_slot: None,
                    },
                }
            } else {
                SymVal::absent()
            }
        }
    }
}

fn eval_non_key_atom_on_slot(
    slot: &SymEventSlot,
    atom: &BapaNonKeyAtom,
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    em: &mut SmtEmitter,
) -> String {
    match atom {
        BapaNonKeyAtom::FieldPresent(path) => slot.field_val(path).pres,
        BapaNonKeyAtom::FieldEq { path, value } => {
            let fval = slot.field_val(path);
            let expected = compile_const_term(value, sides, em);
            match sym_dom_eq_checked(&expected, &fval) {
                Some(eq) => eq,
                None => {
                    em.note_unsupported("BAPA 非键谓词字段比较含不支持类型");
                    "false".to_string()
                }
            }
        }
    }
}

fn smt_sum(terms: &[String]) -> String {
    let kept: Vec<&str> = terms
        .iter()
        .map(String::as_str)
        .filter(|&t| t != "0")
        .collect();
    match kept.len() {
        0 => "0".to_string(),
        1 => kept[0].to_string(),
        _ => format!("(+ {})", kept.join(" ")),
    }
}

struct BapaSideCx<'a> {
    em: &'a mut SmtEmitter,
    plan: &'a BapaDistinctPlan,
    universe: &'a EventUniverse,
    bridge: &'a CedarBridge,
    current_slot: &'a SymEventSlot,
    current_vis: &'a str,
    named_index: &'a BTreeMap<BapaNamedKey, usize>,
    named_vals: &'a [SymVal],
    named_key_vars: &'a [BapaNamedKeyVars],
    cur_eq_named: &'a [String],
    cur_is_named: &'a str,
    venn_pools: &'a [BapaVennPoolVars],
    unkeyed_mult_vars: &'a BTreeMap<usize, String>,
    class_vis: &'a [String],
    agg_cache: BTreeMap<String, SymVal>,
}

impl<'a> BapaSideCx<'a> {
    fn compile_cond(&mut self, cond: &Condition, let_env: &BTreeMap<String, SymVal>) -> String {
        match &cond.kind {
            ConditionKind::And { left, right } => {
                let l = self.compile_cond(left, let_env);
                let r = self.compile_cond(right, let_env);
                self.em
                    .define_fun("bapa_and", "Bool", &smt_and_many(&[&l, &r]))
            }
            ConditionKind::Or { left, right } => {
                let l = self.compile_cond(left, let_env);
                let r = self.compile_cond(right, let_env);
                self.em
                    .define_fun("bapa_or", "Bool", &smt_or_many(&[&l, &r]))
            }
            ConditionKind::Not { inner } => {
                let i = self.compile_cond(inner, let_env);
                self.em
                    .define_fun("bapa_not", "Bool", &format!("(not {i})"))
            }
            ConditionKind::Formerly { within, body } => {
                let Some(w) = concrete_window_u64(within) else {
                    return "false".to_string();
                };
                self.compile_formerly(w, body, let_env)
            }
            ConditionKind::Predicate(_) => {
                let m0 = self.eval_current_step_cond(cond, let_env);
                smt_and_many(&[self.current_vis, &m0])
            }
            ConditionKind::Comparison { op, left, right } => {
                let lv = self.compile_term(left, let_env);
                let rv = self.compile_term(right, let_env);
                let expr = match encode_cmp_checked(*op, &lv, &rv, None) {
                    Some(e) => e,
                    None => {
                        self.em.note_unsupported(format!(
                            "BAPA 比较算子 {op:?} 含不支持的复合或扩展类型"
                        ));
                        "false".to_string()
                    }
                };
                self.em.define_fun("bapa_cmp", "Bool", &expr)
            }
            ConditionKind::Exists { var, body } => {
                if let Some(vname) = binder_name(&var.slot)
                    && let Some((expr, rest)) = match_let_bind(vname, body)
                {
                    let val = self.compile_term(expr, let_env);
                    let pres = val.pres.clone();
                    let mut next = let_env.clone();
                    next.insert(vname.to_string(), val);
                    let mut parts: Vec<String> = Vec::with_capacity(rest.len() + 1);
                    if pres != "true" {
                        parts.push(pres);
                    }
                    for c in rest {
                        parts.push(self.compile_cond(c, &next));
                    }
                    let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
                    smt_and_many(&refs)
                } else {
                    "false".to_string()
                }
            }
            _ => "false".to_string(),
        }
    }

    fn compile_term(&mut self, term: &TemporalTerm, let_env: &BTreeMap<String, SymVal>) -> SymVal {
        match term {
            TemporalTerm::Integer(n) => SymVal::present_int(smt_int(*n)),
            TemporalTerm::Bool(b) => SymVal::present_bool(b.to_string()),
            TemporalTerm::String(s) => {
                if has_unsupported_smt_unicode(s) {
                    self.em.note_unsupported(
                        "BAPA 字符串字面量含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点",
                    );
                    SymVal::unsupported("unsupported SMT-LIB Unicode code point")
                } else {
                    SymVal::present_string(smt_str(s))
                }
            }
            TemporalTerm::Decimal(d) => parse_decimal_scaled(d)
                .map(|v| SymVal::present_decimal(smt_int(v)))
                .unwrap_or_else(SymVal::absent),
            TemporalTerm::Entity { ty, id } => {
                if has_unsupported_smt_unicode(ty) || has_unsupported_smt_unicode(id) {
                    self.em.note_unsupported(
                        "BAPA 实体字面量含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点",
                    );
                    SymVal::unsupported("unsupported SMT-LIB Unicode code point")
                } else {
                    SymVal::present_entity(smt_str(ty), smt_str(id))
                }
            }
            TemporalTerm::ContextField(p) => {
                let v = self.bridge.resolve_context_path(p);
                if let Some(reason) = v.unsupported_reason() {
                    self.em.note_unsupported(reason.to_string());
                }
                if let SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) = &v.payload {
                    self.em.prefer_int2bv_bridge(smt);
                }
                v
            }
            TemporalTerm::ScopeField(p) => {
                let v = self.bridge.resolve_scope_path(p);
                if let Some(reason) = v.unsupported_reason() {
                    self.em.note_unsupported(reason.to_string());
                }
                if let SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) = &v.payload {
                    self.em.prefer_int2bv_bridge(smt);
                }
                v
            }
            TemporalTerm::Var(v) => let_env.get(v).cloned().unwrap_or_else(SymVal::absent),
            TemporalTerm::Agg(agg) => self.compile_agg(agg, let_env),
            TemporalTerm::Array(items) => {
                let vals: Vec<SymVal> = items
                    .iter()
                    .map(|i| self.compile_term(i, let_env))
                    .collect();
                let pres_refs: Vec<&str> = vals.iter().map(|v| v.pres.as_str()).collect();
                SymVal {
                    pres: smt_and_many(&pres_refs),
                    payload: SymPayload::FiniteSet(vals),
                }
            }
            TemporalTerm::Arith { op, left, right } => {
                let l = self.compile_term(left, let_env);
                let r = self.compile_term(right, let_env);
                if let (SymPayload::Int { smt: ls, .. }, SymPayload::Int { smt: rs, .. }) =
                    (&l.payload, &r.payload)
                {
                    let op_s = match op {
                        ArithOp::Add => "+",
                        ArithOp::Sub => "-",
                        ArithOp::Mul => "*",
                    };
                    let raw = format!("({op_s} {ls} {rs})");
                    let clamped = self.em.define_fun("bapa_ar", "Int", &clamp_i64_smt(&raw));
                    SymVal {
                        pres: smt_and_many(&[&l.pres, &r.pres]),
                        payload: SymPayload::Int {
                            smt: clamped,
                            known_slot: None,
                        },
                    }
                } else {
                    SymVal::absent()
                }
            }
            other => {
                self.em
                    .note_unsupported(format!("BAPA 暂不支持的时序项 {other:?}"));
                SymVal::unsupported(format!("{other:?}"))
            }
        }
    }

    fn compile_agg(&mut self, agg: &AggExpr, let_env: &BTreeMap<String, SymVal>) -> SymVal {
        let mut inner_env = let_env.clone();
        match &agg.kind {
            AggExprKind::Count { for_vars, .. } | AggExprKind::Sum { for_vars, .. } => {
                for v in for_vars {
                    if let Some(name) = binder_name(&v.slot) {
                        inner_env.remove(name);
                    }
                }
            }
            AggExprKind::Call(_) => {}
        }
        let cache_key = canonical_agg_key(agg, &inner_env, &BTreeSet::new());
        if let Some(cached) = self.agg_cache.get(&cache_key) {
            return cached.clone();
        }
        let result = match &agg.kind {
            AggExprKind::Count { for_vars, body } if for_vars.len() == 1 => {
                let binder = &for_vars[0];
                let Some(vname) = binder_name(&binder.slot) else {
                    return SymVal::present_int("0".to_string());
                };
                if binder.ty == TemporalType::Timepoint {
                    match strip_formerly_tp(body, vname) {
                        Some((w, inner)) => self.compile_event_count(w, inner, &inner_env),
                        None => SymVal::present_int("0".to_string()),
                    }
                } else if let ConditionKind::Formerly {
                    within,
                    body: inner,
                } = &body.kind
                    && let Some(w) = concrete_window_u64(within)
                {
                    self.compile_distinct_count(w, vname, inner, &inner_env)
                } else {
                    SymVal::present_int("0".to_string())
                }
            }
            _ => SymVal::present_int("0".to_string()),
        };
        self.agg_cache.insert(cache_key, result.clone());
        result
    }

    fn compile_formerly(
        &mut self,
        window: u64,
        body: &Condition,
        let_env: &BTreeMap<String, SymVal>,
    ) -> String {
        let m0 = self.eval_current_step_cond(body, let_env);
        let mut disj = vec![smt_and_many(&[self.current_vis, &m0])];
        let plan = self.plan;
        let named_key_vars = self.named_key_vars;
        let venn_pools = self.venn_pools;
        let unkeyed_mult_vars = self.unkeyed_mult_vars;
        let class_vis = self.class_vis;
        let named_index = self.named_index;
        let universe = self.universe;
        for bc in &plan.basic_classes {
            if !plan.buckets[bc.bucket_idx].in_window(window) {
                continue;
            }
            let cvis = class_vis[bc.id].as_str();
            if cvis == "false" {
                continue;
            }
            let atoms = plan
                .non_key_atoms_by_sig
                .get(&bc.sig_idx)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let kpath = plan.key_field_by_sig.get(&bc.sig_idx).map(Vec::as_slice);
            let kf = partial_eval_body(
                body,
                bc.sig_idx,
                kpath,
                bc.has_key_field,
                None,
                atoms,
                bc.non_key_pred_bits,
                named_index,
                universe,
            );
            if matches!(kf, BapaKeyFilter::False) {
                continue;
            }
            if bc.has_key_field {
                for (v, nkv) in named_key_vars.iter().enumerate() {
                    if let Some(pv) = nkv.class_present_vars.get(&bc.id) {
                        let g = self.eval_key_filter_named(&kf, v);
                        disj.push(smt_and_many(&[cvis, pv, &g]));
                    }
                }
                let anon_g = self.eval_key_filter_anon(&kf);
                if anon_g != "false" {
                    for pool in venn_pools {
                        if let Some(mv) = pool.class_mult_vars.get(&bc.id) {
                            let pos = format!("(> {mv} 0)");
                            disj.push(smt_and_many(&[cvis, &pos, &anon_g]));
                        }
                    }
                }
            } else if let Some(mv) = unkeyed_mult_vars.get(&bc.id) {
                let g = self.eval_key_filter_anon(&kf);
                let pos = format!("(> {mv} 0)");
                disj.push(smt_and_many(&[cvis, &pos, &g]));
            }
        }
        let refs: Vec<&str> = disj.iter().map(String::as_str).collect();
        self.em.define_fun("bapa_f", "Bool", &smt_or_many(&refs))
    }

    fn compile_event_count(
        &mut self,
        window: u64,
        inner: &Condition,
        let_env: &BTreeMap<String, SymVal>,
    ) -> SymVal {
        let m0 = self.eval_current_step_cond(inner, let_env);
        let p0 = smt_and_many(&[self.current_vis, &m0]);
        let mut sum_terms = Vec::new();
        if p0 != "false" {
            sum_terms.push(if p0 == "true" {
                "1".to_string()
            } else {
                format!("(ite {p0} 1 0)")
            });
        }
        let plan = self.plan;
        let named_key_vars = self.named_key_vars;
        let venn_pools = self.venn_pools;
        let unkeyed_mult_vars = self.unkeyed_mult_vars;
        let class_vis = self.class_vis;
        let named_index = self.named_index;
        let universe = self.universe;
        for bc in &plan.basic_classes {
            if !plan.buckets[bc.bucket_idx].in_window(window) {
                continue;
            }
            let cvis = class_vis[bc.id].as_str();
            if cvis == "false" {
                continue;
            }
            let atoms = plan
                .non_key_atoms_by_sig
                .get(&bc.sig_idx)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let kpath = plan.key_field_by_sig.get(&bc.sig_idx).map(Vec::as_slice);
            let kf = partial_eval_body(
                inner,
                bc.sig_idx,
                kpath,
                bc.has_key_field,
                None,
                atoms,
                bc.non_key_pred_bits,
                named_index,
                universe,
            );
            if matches!(kf, BapaKeyFilter::False) {
                continue;
            }
            if bc.has_key_field {
                for (v, nkv) in named_key_vars.iter().enumerate() {
                    if let Some(mv) = nkv.class_mult_vars.get(&bc.id) {
                        let g = self.eval_key_filter_named(&kf, v);
                        let cond = smt_and_many(&[cvis, &g]);
                        push_guarded_term(&mut sum_terms, &cond, mv);
                    }
                }
                let anon_g = self.eval_key_filter_anon(&kf);
                let anon_cond = smt_and_many(&[cvis, &anon_g]);
                if anon_cond != "false" {
                    for pool in venn_pools {
                        if let Some(mv) = pool.class_mult_vars.get(&bc.id) {
                            push_guarded_term(&mut sum_terms, &anon_cond, mv);
                        }
                    }
                }
            } else if let Some(mv) = unkeyed_mult_vars.get(&bc.id) {
                let g = self.eval_key_filter_anon(&kf);
                let cond = smt_and_many(&[cvis, &g]);
                push_guarded_term(&mut sum_terms, &cond, mv);
            }
        }
        let raw = self
            .em
            .define_fun("bapa_cntraw", "Int", &smt_sum(&sum_terms));
        let clamped = self.em.define_fun("bapa_cnt", "Int", &clamp_i64_smt(&raw));
        SymVal::present_int(clamped)
    }

    fn compile_distinct_count(
        &mut self,
        window: u64,
        key_var: &str,
        inner: &Condition,
        let_env: &BTreeMap<String, SymVal>,
    ) -> SymVal {
        // Current step hit (binding `key_var` to `current_slot`'s key field).
        let mut cur_env = let_env.clone();
        cur_env.remove(key_var);
        let cur_m = self.eval_current_step_mut(inner, key_var, &mut cur_env);
        let cur_k_pres = cur_env
            .get(key_var)
            .map(|v| v.pres.clone())
            .unwrap_or_else(|| "false".to_string());
        let cur_hit = self.em.define_fun(
            "bapa_cur_hit",
            "Bool",
            &smt_and_many(&[self.current_vis, &cur_m, &cur_k_pres]),
        );

        let plan = self.plan;
        let named_key_vars = self.named_key_vars;
        let cur_eq_named = self.cur_eq_named;
        let venn_pools = self.venn_pools;
        let class_vis = self.class_vis;

        // Precompute residual filters for keyed basic classes inside `window`.
        let mut class_filters: Vec<(usize, BapaKeyFilter<'_>)> = Vec::new();
        for bc in &plan.basic_classes {
            if !bc.has_key_field || !plan.buckets[bc.bucket_idx].in_window(window) {
                continue;
            }
            if class_vis[bc.id] == "false" {
                continue;
            }
            let atoms = plan
                .non_key_atoms_by_sig
                .get(&bc.sig_idx)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let kpath = plan.key_field_by_sig.get(&bc.sig_idx).map(Vec::as_slice);
            let kf = partial_eval_body(
                inner,
                bc.sig_idx,
                kpath,
                true,
                Some(key_var),
                atoms,
                bc.non_key_pred_bits,
                self.named_index,
                self.universe,
            );
            if !matches!(kf, BapaKeyFilter::False) {
                class_filters.push((bc.id, kf));
            }
        }

        let mut total_terms: Vec<String> = Vec::new();

        // 1. Canonical named keys active in history OR matched at the current step.
        for (v, nkv) in named_key_vars.iter().enumerate() {
            let mut hits = vec![smt_and_many(&[&cur_hit, &cur_eq_named[v]])];
            for (cid, kf) in &class_filters {
                if let Some(pv) = nkv.class_present_vars.get(cid) {
                    let g = self.eval_key_filter_named(kf, v);
                    hits.push(smt_and_many(&[&class_vis[*cid], pv, &g]));
                }
            }
            let refs: Vec<&str> = hits.iter().map(String::as_str).collect();
            let active = smt_or_many(&refs);
            push_guarded_term(&mut total_terms, &active, "1");
        }

        // 2. Anonymous key pools `P` with `P ∩ H_agg != ∅`.
        let mut class_anon_hit: BTreeMap<usize, String> = BTreeMap::new();
        for (cid, kf) in &class_filters {
            let ag = self.eval_key_filter_anon(kf);
            let combined = smt_and_many(&[&class_vis[*cid], &ag]);
            if combined != "false" {
                class_anon_hit.insert(*cid, combined);
            }
        }

        let mut cur_covered_by_pool: Vec<String> = Vec::new();
        for pool in venn_pools {
            let mut hit_guards: Vec<&str> = Vec::new();
            for (&cid, guard) in &class_anon_hit {
                if cid < 64 && (pool.mask & (1u64 << cid)) != 0 {
                    hit_guards.push(guard.as_str());
                }
            }
            let pool_hit = smt_or_many(&hit_guards);
            if pool_hit == "false" {
                continue;
            }
            push_guarded_term(&mut total_terms, &pool_hit, &pool.distinct_var);
            if let Some(sel) = &pool.cur_in_pool_var {
                cur_covered_by_pool.push(smt_and_many(&[sel, &pool_hit]));
            }
        }

        // 3. Current step anonymous key adds +1 iff it is NOT already counted in any
        //    intersecting Venn pool `P`.
        if cur_hit != "false" {
            let cov_refs: Vec<&str> = cur_covered_by_pool.iter().map(String::as_str).collect();
            let covered = smt_or_many(&cov_refs);
            let cur_new_anon = smt_and_many(&[
                &cur_hit,
                &format!("(not {})", self.cur_is_named),
                &format!("(not {covered})"),
            ]);
            push_guarded_term(&mut total_terms, &cur_new_anon, "1");
        }

        let raw = self
            .em
            .define_fun("bapa_draw", "Int", &smt_sum(&total_terms));
        let clamped = self.em.define_fun("bapa_dist", "Int", &clamp_i64_smt(&raw));
        SymVal::present_int(clamped)
    }

    fn eval_key_filter_named(&mut self, kf: &BapaKeyFilter<'_>, v: usize) -> String {
        match kf {
            BapaKeyFilter::True => "true".to_string(),
            BapaKeyFilter::False => "false".to_string(),
            BapaKeyFilter::EqNamed(w) => {
                if v == *w {
                    self.named_vals[v].pres.clone()
                } else {
                    match sym_dom_eq_checked(&self.named_vals[v], &self.named_vals[*w]) {
                        Some(eq) => eq,
                        None => {
                            self.em.note_unsupported("BAPA 具名键等值比较含不支持类型");
                            "false".to_string()
                        }
                    }
                }
            }
            BapaKeyFilter::NeqNamed(w) => {
                if v == *w {
                    "false".to_string()
                } else {
                    match sym_dom_eq_checked(&self.named_vals[v], &self.named_vals[*w]) {
                        Some(eq) => smt_and_many(&[
                            &self.named_vals[v].pres,
                            &self.named_vals[*w].pres,
                            &format!("(not {eq})"),
                        ]),
                        None => {
                            self.em.note_unsupported("BAPA 具名键不等比较含不支持类型");
                            "false".to_string()
                        }
                    }
                }
            }
            BapaKeyFilter::RequestCmp { op, left, right } => {
                let empty = BTreeMap::new();
                let lv = self.compile_term(left, &empty);
                let rv = self.compile_term(right, &empty);
                match encode_cmp_checked(*op, &lv, &rv, None) {
                    Some(e) => e,
                    None => {
                        self.em
                            .note_unsupported(format!("BAPA 请求级比较 {op:?} 含不支持类型"));
                        "false".to_string()
                    }
                }
            }
            BapaKeyFilter::Not(inner) => {
                let s = self.eval_key_filter_named(inner, v);
                smt_not(&s)
            }
            BapaKeyFilter::And(l, r) => {
                let ls = self.eval_key_filter_named(l, v);
                if ls == "false" {
                    return "false".to_string();
                }
                let rs = self.eval_key_filter_named(r, v);
                smt_and_many(&[&ls, &rs])
            }
            BapaKeyFilter::Or(l, r) => {
                let ls = self.eval_key_filter_named(l, v);
                if ls == "true" {
                    return "true".to_string();
                }
                let rs = self.eval_key_filter_named(r, v);
                smt_or_many(&[&ls, &rs])
            }
        }
    }

    fn eval_key_filter_anon(&mut self, kf: &BapaKeyFilter<'_>) -> String {
        match kf {
            BapaKeyFilter::True => "true".to_string(),
            BapaKeyFilter::False => "false".to_string(),
            // Anonymous keys are strictly disjoint from every present named key (and
            // absent named keys fail `dom_eq`).
            BapaKeyFilter::EqNamed(_) => "false".to_string(),
            // Under Dogwood semantics, `k != w` holds iff `w` is present and `k != w`.
            BapaKeyFilter::NeqNamed(w) => self.named_vals[*w].pres.clone(),
            BapaKeyFilter::RequestCmp { op, left, right } => {
                let empty = BTreeMap::new();
                let lv = self.compile_term(left, &empty);
                let rv = self.compile_term(right, &empty);
                match encode_cmp_checked(*op, &lv, &rv, None) {
                    Some(e) => e,
                    None => {
                        self.em
                            .note_unsupported(format!("BAPA 请求级比较 {op:?} 含不支持类型"));
                        "false".to_string()
                    }
                }
            }
            BapaKeyFilter::Not(inner) => {
                let s = self.eval_key_filter_anon(inner);
                smt_not(&s)
            }
            BapaKeyFilter::And(l, r) => {
                let ls = self.eval_key_filter_anon(l);
                if ls == "false" {
                    return "false".to_string();
                }
                let rs = self.eval_key_filter_anon(r);
                smt_and_many(&[&ls, &rs])
            }
            BapaKeyFilter::Or(l, r) => {
                let ls = self.eval_key_filter_anon(l);
                if ls == "true" {
                    return "true".to_string();
                }
                let rs = self.eval_key_filter_anon(r);
                smt_or_many(&[&ls, &rs])
            }
        }
    }

    fn eval_current_step_cond(
        &mut self,
        cond: &Condition,
        env: &BTreeMap<String, SymVal>,
    ) -> String {
        let mut local = env.clone();
        self.eval_current_step_mut(cond, "", &mut local)
    }

    fn eval_current_step_mut(
        &mut self,
        cond: &Condition,
        target_var: &str,
        env: &mut BTreeMap<String, SymVal>,
    ) -> String {
        match &cond.kind {
            ConditionKind::Predicate(p) => self.match_pred_on_current(p, target_var, env),
            ConditionKind::And { left, right } => {
                let right_binds_first = !target_var.is_empty()
                    && !env.contains_key(target_var)
                    && !sum_var_bound_by_single_positive_pred(left, target_var)
                    && sum_var_bound_by_single_positive_pred(right, target_var);
                if right_binds_first {
                    let rg = self.eval_current_step_mut(right, target_var, env);
                    let lg = self.eval_current_step_mut(left, target_var, env);
                    smt_and_many(&[&lg, &rg])
                } else {
                    let lg = self.eval_current_step_mut(left, target_var, env);
                    let rg = self.eval_current_step_mut(right, target_var, env);
                    smt_and_many(&[&lg, &rg])
                }
            }
            ConditionKind::Or { left, right } => {
                let mut e1 = env.clone();
                let lg = self.eval_current_step_mut(left, target_var, &mut e1);
                let mut e2 = env.clone();
                let rg = self.eval_current_step_mut(right, target_var, &mut e2);
                smt_or_many(&[&lg, &rg])
            }
            ConditionKind::Not { inner } => {
                let mut sub = env.clone();
                let g = self.eval_current_step_mut(inner, target_var, &mut sub);
                smt_not(&g)
            }
            ConditionKind::Comparison { op, left, right } => {
                let lv = self.compile_term(left, env);
                let rv = self.compile_term(right, env);
                match encode_cmp_checked(*op, &lv, &rv, None) {
                    Some(e) => e,
                    None => {
                        self.em
                            .note_unsupported(format!("BAPA 当前步比较 {op:?} 含不支持类型"));
                        "false".to_string()
                    }
                }
            }
            _ => "false".to_string(),
        }
    }

    fn match_pred_on_current(
        &mut self,
        p: &Predicate,
        target_var: &str,
        env: &mut BTreeMap<String, SymVal>,
    ) -> String {
        let Some(sig) = self.universe.find_sig(&p.namespace, &p.action, &p.kind) else {
            return "false".to_string();
        };
        let head_eq = self.current_slot.matches_sig(sig.id);
        if head_eq == "false" {
            return "false".to_string();
        }
        let mut conds = vec![head_eq];
        let mut new_binds: BTreeMap<String, SymVal> = BTreeMap::new();
        for arg in &p.args {
            let path = arg.field_path();
            if sig.dynamic_any_fields.contains(&path) {
                self.em.note_unsupported(format!(
                    "BAPA 当前步谓词字段 `{}` 为动态 Any 类型",
                    path.join(".")
                ));
                return "false".to_string();
            }
            let fval = self.current_slot.field_val(&path);
            if fval.is_statically_absent() {
                return "false".to_string();
            }
            match &arg.value {
                TemporalTerm::Wildcard => conds.push(fval.pres.clone()),
                TemporalTerm::Var(name) => {
                    if let Some(existing) = env.get(name).or_else(|| new_binds.get(name)) {
                        match sym_dom_eq_checked(existing, &fval) {
                            Some(eq) => conds.push(eq),
                            None => {
                                self.em.note_unsupported(format!(
                                    "BAPA 当前步谓词变量 `{name}` 含不支持类型"
                                ));
                                return "false".to_string();
                            }
                        }
                    } else {
                        conds.push(fval.pres.clone());
                        new_binds.insert(name.clone(), fval);
                    }
                }
                other => {
                    let expected = self.compile_term(other, env);
                    match sym_dom_eq_checked(&expected, &fval) {
                        Some(eq) => conds.push(eq),
                        None => {
                            self.em.note_unsupported(format!(
                                "BAPA 当前步谓词字段 `{}` 含不支持类型",
                                arg.name
                            ));
                            return "false".to_string();
                        }
                    }
                }
            }
        }
        for (k, v) in new_binds {
            if k == target_var || !env.contains_key(&k) {
                env.insert(k, v);
            }
        }
        let refs: Vec<&str> = conds.iter().map(String::as_str).collect();
        smt_and_many(&refs)
    }
}

fn push_guarded_term(terms: &mut Vec<String>, cond: &str, value: &str) {
    if cond == "false" || value == "0" {
        return;
    }
    if cond == "true" {
        terms.push(value.to_string());
    } else {
        terms.push(format!("(ite {cond} {value} 0)"));
    }
}

fn smt_not(expr: &str) -> String {
    if expr == "true" {
        "false".to_string()
    } else if expr == "false" {
        "true".to_string()
    } else {
        format!("(not {expr})")
    }
}

/// Materialize concrete history events from extracted SMT `get-value` assignments.
///
/// - Returns [`BapaMaterializedResult::InvalidModel`] when any required count, selector, or
///   active key payload is missing or malformed in `extracted`.
/// - Returns [`BapaMaterializedResult::OverBudget`] before allocating if total required
///   events exceed `max_replay_events`.
/// - Generates deterministic fresh anonymous keys (`__dw_bapa_0`, `__dw_bapa_1`, ... for
///   `String` and `Entity` EIDs; decimal `i64` strings for `Int`) avoiding every active
///   named key and the current decision step's key.
/// - When `cur_in_pool[P]` holds for a Venn pool `P`, reuses the concrete current step key
///   as the first anonymous value in `P` so cross-window / Observe-Before-Decide distinct
///   counts agree verbatim.
/// - Assigns valid monotone (`<=`) or `StrictTicks` (`<`) timestamps inside each bucket's
///   `[min_age, max_age]` relative to `current_ts`.
pub fn materialize_bapa_events(
    meta: &BapaEncodedMeta,
    extracted: &BTreeMap<String, String>,
    current_ts: i64,
    max_replay_events: usize,
) -> BapaMaterializedResult {
    match materialize_bapa_events_inner(meta, extracted, current_ts, max_replay_events) {
        Ok(res) => res,
        Err(reason) => BapaMaterializedResult::InvalidModel(reason),
    }
}

fn materialize_bapa_events_inner(
    meta: &BapaEncodedMeta,
    extracted: &BTreeMap<String, String>,
    current_ts: i64,
    max_replay_events: usize,
) -> std::result::Result<BapaMaterializedResult, String> {
    let mut required_events: u128 = 0;

    let mut named_canons: Vec<bool> = Vec::with_capacity(meta.named_key_vars.len());
    let mut named_mults: Vec<Vec<(usize, u128)>> = Vec::with_capacity(meta.named_key_vars.len());
    for nkv in &meta.named_key_vars {
        let canon = try_read_bool(extracted, &nkv.canon_var)?;
        named_canons.push(canon);
        let mut counts = Vec::new();
        if canon {
            for (&cid, mv) in &nkv.class_mult_vars {
                let c = try_read_u128(extracted, mv)?;
                required_events = required_events.saturating_add(c);
                counts.push((cid, c));
            }
        }
        named_mults.push(counts);
    }

    let mut pool_counts: Vec<(u128, Vec<(usize, u128)>)> =
        Vec::with_capacity(meta.venn_pools.len());
    for pool in &meta.venn_pools {
        let n_p = try_read_u128(extracted, &pool.distinct_var)?;
        if n_p > 0 && pool.class_mult_vars.is_empty() {
            return Err(format!(
                "BAPA 模型中 Venn 池 mask={} 的 distinct_var `{}` 为 {n_p}，但无成员基本类",
                pool.mask, pool.distinct_var
            ));
        }
        let mut counts = Vec::with_capacity(pool.class_mult_vars.len());
        for (&cid, mv) in &pool.class_mult_vars {
            let m_pe = try_read_u128(extracted, mv)?;
            let eff = if n_p == 0 { 0 } else { m_pe.max(n_p) };
            required_events = required_events.saturating_add(eff);
            counts.push((cid, m_pe));
        }
        pool_counts.push((n_p, counts));
    }

    let mut unkeyed_counts: Vec<(usize, u128)> = Vec::with_capacity(meta.unkeyed_mult_vars.len());
    for (&cid, mv) in &meta.unkeyed_mult_vars {
        let c = try_read_u128(extracted, mv)?;
        required_events = required_events.saturating_add(c);
        unkeyed_counts.push((cid, c));
    }

    if required_events > max_replay_events as u128 {
        return Ok(BapaMaterializedResult::OverBudget { required_events });
    }

    // Collect all reserved key strings to avoid collisions with fresh anonymous values.
    let any_anon_pool_active = pool_counts.iter().any(|&(n_p, _)| n_p > 0);
    let mut avoid_keys: BTreeSet<String> = BTreeSet::new();
    let mut resolved_named: Vec<String> = Vec::with_capacity(meta.named_key_vars.len());
    for (v, nkv) in meta.named_key_vars.iter().enumerate() {
        let canon = named_canons[v];
        let has_positive_mult = named_mults[v].iter().any(|&(_, c)| c > 0);
        let val = if canon && (has_positive_mult || any_anon_pool_active) {
            let decoded =
                decode_named_key_value(nkv, &meta.plan.key_sort, extracted).ok_or_else(|| {
                    format!(
                        "BAPA 模型缺少或无法解码激活具名键 `{:?}`（query_var={:?}）",
                        nkv.key, nkv.val_query_var
                    )
                })?;
            Some(decoded)
        } else if canon {
            match &nkv.key {
                BapaNamedKey::ContextPath(_) | BapaNamedKey::ScopePath(_) => {
                    if let Some(qv) = nkv.val_query_var.as_deref()
                        && let Some(raw) = extracted.get(qv)
                    {
                        let decoded =
                            decode_key_payload(raw, &meta.plan.key_sort).ok_or_else(|| {
                                format!("BAPA 模型具名键 `{qv}` 值解码失败（raw=`{raw}`）")
                            })?;
                        Some(decoded)
                    } else {
                        None
                    }
                }
                _ => decode_named_key_value(nkv, &meta.plan.key_sort, extracted),
            }
        } else {
            decode_named_key_value(nkv, &meta.plan.key_sort, extracted)
        };
        if let Some(s) = &val {
            avoid_keys.insert(s.clone());
        }
        resolved_named.push(val.unwrap_or_default());
    }

    let cur_key_active = try_read_bool(extracted, &meta.cur_key_active_var)?;
    let cur_key_concrete = if cur_key_active {
        let qv = meta.cur_key_query_var.as_deref().ok_or_else(|| {
            "BAPA 模型中 cur_key_active 为 true，但缺少 cur_key_query_var".to_string()
        })?;
        let raw = extracted
            .get(qv)
            .ok_or_else(|| format!("BAPA 模型缺少当前步键值 `{qv}`"))?;
        let decoded = decode_key_payload(raw, &meta.plan.key_sort)
            .ok_or_else(|| format!("BAPA 模型当前步键值 `{qv}` 解码失败（raw=`{raw}`）"))?;
        Some(decoded)
    } else {
        None
    };
    if let Some(ck) = &cur_key_concrete {
        avoid_keys.insert(ck.clone());
    }

    let cur_key_entity_ty = decode_cur_key_entity_ty(meta, extracted, cur_key_active)?;
    let mut pending: Vec<(usize, usize, String, Option<String>)> =
        Vec::with_capacity(required_events as usize);

    // 1. Named-key events.
    for (v, counts) in named_mults.iter().enumerate() {
        if !named_canons[v] {
            continue;
        }
        let key_str = &resolved_named[v];
        for &(cid, raw_count) in counts {
            let count = usize::try_from(raw_count)
                .map_err(|_| format!("BAPA 具名键基本类 {cid} 重数 {raw_count} 超出 usize"))?;
            let bc = meta
                .plan
                .basic_classes
                .get(cid)
                .ok_or_else(|| format!("BAPA 模型引用无效基本类编号 {cid}"))?;
            for _ in 0..count {
                pending.push((bc.bucket_idx, cid, key_str.clone(), None));
            }
        }
    }

    // 2. Anonymous Venn-profile events (1 base event per `(anon_val, e ∈ P)` plus
    //    `m_{P, e} - n_P` duplicate events assigned to the first anonymous value of `P`).
    let mut anon_gen = AnonKeyGen::new(&meta.plan.key_sort, avoid_keys);
    for (pool, (n_p_raw, counts)) in meta.venn_pools.iter().zip(pool_counts.iter()) {
        if *n_p_raw == 0 {
            if let Some(sel) = pool.cur_in_pool_var.as_deref()
                && (sel == "true" || sel == "false" || extracted.contains_key(sel))
                && try_read_bool(extracted, sel)?
            {
                return Err(format!(
                    "BAPA 模型中空 Venn 池 mask={} 的选择器 `{sel}` 为 true",
                    pool.mask
                ));
            }
            continue;
        }
        let n_p = usize::try_from(*n_p_raw).map_err(|_| {
            format!(
                "BAPA 模型 Venn 池 mask={} 去重计数 {} 超出 usize",
                pool.mask, n_p_raw
            )
        })?;
        let reuse_cur = match pool.cur_in_pool_var.as_deref() {
            Some(sel) => try_read_bool(extracted, sel)?,
            None => false,
        };
        if reuse_cur && cur_key_concrete.is_none() {
            return Err(format!(
                "BAPA 模型中 Venn 池 mask={} 启用了 cur_in_pool，但当前步键值未激活",
                pool.mask
            ));
        }
        let mut pool_entries: Vec<(String, Option<String>)> = Vec::with_capacity(n_p);
        if reuse_cur && let Some(ck) = &cur_key_concrete {
            let ty = cur_key_entity_ty.clone().or_else(|| pool.entity_ty.clone());
            pool_entries.push((ck.clone(), ty));
        }
        while pool_entries.len() < n_p {
            pool_entries.push((anon_gen.next_fresh(), pool.entity_ty.clone()));
        }
        let (first_key, first_ty) = pool_entries
            .first()
            .cloned()
            .unwrap_or_else(|| (String::new(), pool.entity_ty.clone()));
        for &(cid, m_pe_raw) in counts {
            let m_pe = usize::try_from(m_pe_raw.max(*n_p_raw))
                .map_err(|_| format!("BAPA 模型 Venn 池基本类 {cid} 重数 {m_pe_raw} 超出 usize"))?;
            let bc = meta
                .plan
                .basic_classes
                .get(cid)
                .ok_or_else(|| format!("BAPA 模型引用无效基本类编号 {cid}"))?;
            for (k, ety) in &pool_entries {
                pending.push((bc.bucket_idx, cid, k.clone(), ety.clone()));
            }
            for _ in n_p..m_pe {
                pending.push((bc.bucket_idx, cid, first_key.clone(), first_ty.clone()));
            }
        }
    }

    // 3. Unkeyed / absent-key events.
    for (cid, raw_count) in unkeyed_counts {
        let count = usize::try_from(raw_count)
            .map_err(|_| format!("BAPA 无键基本类 {cid} 重数 {raw_count} 超出 usize"))?;
        let bc = meta
            .plan
            .basic_classes
            .get(cid)
            .ok_or_else(|| format!("BAPA 模型引用无效基本类编号 {cid}"))?;
        for _ in 0..count {
            pending.push((bc.bucket_idx, cid, String::new(), None));
        }
    }

    // Assign bucket-valid timestamps.
    let mut strict_cursor_by_bucket: BTreeMap<usize, i128> = BTreeMap::new();
    let mut events: Vec<BapaAbstractEvent> = Vec::with_capacity(pending.len());
    for (bucket_idx, class_idx, key_value, entity_ty) in pending {
        let bc = meta
            .plan
            .basic_classes
            .get(class_idx)
            .ok_or_else(|| format!("BAPA 模型引用无效基本类编号 {class_idx}"))?;
        let bucket = *meta
            .plan
            .buckets
            .get(bucket_idx)
            .ok_or_else(|| format!("BAPA 模型引用无效年龄桶编号 {bucket_idx}"))?;
        let ts = allocate_bucket_ts(
            current_ts,
            bucket_idx,
            bucket,
            meta.plan.clock,
            &mut strict_cursor_by_bucket,
        );
        events.push(BapaAbstractEvent {
            timestamp: ts,
            sig_idx: bc.sig_idx,
            key_value,
            entity_ty,
            bucket_idx,
            class_idx,
        });
    }

    if meta.plan.clock != ClockDiscipline::Arrival {
        events.sort_by(|a, b| {
            a.timestamp
                .cmp(&b.timestamp)
                .then_with(|| a.class_idx.cmp(&b.class_idx))
                .then_with(|| a.sig_idx.cmp(&b.sig_idx))
                .then_with(|| a.key_value.cmp(&b.key_value))
                .then_with(|| a.entity_ty.cmp(&b.entity_ty))
        });
    }

    Ok(BapaMaterializedResult::Events(events))
}

fn decode_cur_key_entity_ty(
    meta: &BapaEncodedMeta,
    extracted: &BTreeMap<String, String>,
    cur_key_active: bool,
) -> std::result::Result<Option<String>, String> {
    if !matches!(&meta.plan.key_sort, BapaKeySort::Entity(_)) || !cur_key_active {
        return Ok(None);
    }
    let cur_sig_id = match meta.current_slot.fixed_sig {
        Some(id) => id,
        None => {
            let raw_id = try_read_u128(extracted, &meta.current_slot.sig_var)?;
            usize::try_from(raw_id).map_err(|_| {
                format!(
                    "BAPA 模型当前步签名编号 `{}` 值 {raw_id} 超出 usize",
                    meta.current_slot.sig_var
                )
            })?
        }
    };
    let Some(kpath) = meta.plan.key_field_by_sig.get(&cur_sig_id) else {
        return Ok(None);
    };
    let Some(fv) = meta.current_slot.fields.get(kpath) else {
        return Ok(None);
    };
    if !try_read_bool(extracted, &fv.pres_var)? {
        return Ok(None);
    }
    if let Some(tv) = fv.ty_var.as_deref() {
        let raw = extracted
            .get(tv)
            .ok_or_else(|| format!("BAPA 模型缺少当前步实体键类型 `{tv}`"))?;
        match parse_single_sexpr(raw) {
            Ok(SExpr::StringLit(s) | SExpr::Symbol(s)) => return Ok(Some(s)),
            Ok(SExpr::List(_)) => {
                return Err(format!(
                    "BAPA 模型当前步实体键类型 `{tv}` 非字符串或符号（raw=`{raw}`）"
                ));
            }
            Err(e) => {
                return Err(format!(
                    "BAPA 模型当前步实体键类型 `{tv}` 解析失败（raw=`{raw}`）: {e}"
                ));
            }
        }
    }
    if let TemporalSort::Entity { allowed_types } = &fv.sort
        && allowed_types.len() == 1
    {
        return Ok(allowed_types.first().cloned());
    }
    Ok(None)
}

fn allocate_bucket_ts(
    current_ts: i64,
    bucket_idx: usize,
    bucket: Tier2Bucket,
    clock: ClockDiscipline,
    strict_cursor_by_bucket: &mut BTreeMap<usize, i128>,
) -> i64 {
    match (clock, bucket) {
        (ClockDiscipline::StrictTicks, Tier2Bucket::AgeRange(r)) => {
            let max_valid = i128::from(current_ts) - i128::from(i64::MIN);
            let lo = i128::from(r.min_age).max(1);
            let hi = i128::from(r.max_age).min(max_valid);
            let cursor = strict_cursor_by_bucket.entry(bucket_idx).or_insert(lo);
            let age = (*cursor).min(hi);
            *cursor += 1;
            (i128::from(current_ts) - age).clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
        }
        (_, Tier2Bucket::AgeRange(r)) => {
            let max_valid = i128::from(current_ts) - i128::from(i64::MIN);
            let age = i128::from(r.min_age).min(max_valid);
            (i128::from(current_ts) - age).clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
        }
        (_, Tier2Bucket::FutureArrival) => current_ts.saturating_add(1),
    }
}

struct AnonKeyGen {
    is_int: bool,
    avoid: BTreeSet<String>,
    next_id: u64,
}

impl AnonKeyGen {
    fn new(sort: &BapaKeySort, avoid: BTreeSet<String>) -> Self {
        Self {
            is_int: matches!(sort, BapaKeySort::Int),
            avoid,
            next_id: 0,
        }
    }

    fn next_fresh(&mut self) -> String {
        loop {
            let cand = if self.is_int {
                if self.next_id <= i64::MAX as u64 {
                    (self.next_id as i64).to_string()
                } else {
                    let offset = self.next_id - (i64::MAX as u64) - 1;
                    i64::MIN.saturating_add_unsigned(offset).to_string()
                }
            } else {
                format!("{ANON_KEY_PREFIX}{}", self.next_id)
            };
            self.next_id = self.next_id.wrapping_add(1);
            if self.avoid.insert(cand.clone()) {
                return cand;
            }
        }
    }
}

fn try_read_u128(
    extracted: &BTreeMap<String, String>,
    var: &str,
) -> std::result::Result<u128, String> {
    let raw = extracted
        .get(var)
        .ok_or_else(|| format!("BAPA 模型缺少整数字段 `{var}`"))?;
    let sx = parse_single_sexpr(raw)
        .map_err(|e| format!("BAPA 模型整数字段 `{var}` 解析失败（raw=`{raw}`）: {e}"))?;
    match sx {
        SExpr::Symbol(s) if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) => s
            .parse::<u128>()
            .map_err(|_| format!("BAPA 模型整数字段 `{var}` 超出 u128 范围（raw=`{raw}`）")),
        SExpr::List(items) if items.len() == 2 && items[0].as_symbol() == Some("-") => {
            if let SExpr::Symbol(s) = &items[1]
                && !s.is_empty()
                && s.bytes().all(|b| b == b'0')
            {
                return Ok(0);
            }
            Err(format!(
                "BAPA 模型整数字段 `{var}` 为负值或非法（raw=`{raw}`）"
            ))
        }
        _ => Err(format!(
            "BAPA 模型整数字段 `{var}` 非非负整数（raw=`{raw}`）"
        )),
    }
}

fn try_read_bool(
    extracted: &BTreeMap<String, String>,
    var: &str,
) -> std::result::Result<bool, String> {
    if var == "true" {
        return Ok(true);
    }
    if var == "false" {
        return Ok(false);
    }
    let raw = extracted
        .get(var)
        .ok_or_else(|| format!("BAPA 模型缺少布尔字段 `{var}`"))?;
    match raw.trim() {
        "true" => Ok(true),
        "false" => Ok(false),
        other => Err(format!(
            "BAPA 模型布尔字段 `{var}` 非合法布尔值（raw=`{other}`）"
        )),
    }
}

fn decode_named_key_value(
    nkv: &BapaNamedKeyVars,
    sort: &BapaKeySort,
    extracted: &BTreeMap<String, String>,
) -> Option<String> {
    match &nkv.key {
        BapaNamedKey::StringLit(s) => Some(s.clone()),
        BapaNamedKey::IntLit(n) => Some(n.to_string()),
        BapaNamedKey::EntityLit { id, .. } => Some(id.clone()),
        BapaNamedKey::ContextPath(_) | BapaNamedKey::ScopePath(_) => nkv
            .val_query_var
            .as_deref()
            .and_then(|qv| extracted.get(qv))
            .and_then(|raw| decode_key_payload(raw, sort)),
    }
}

fn decode_key_payload(raw: &str, sort: &BapaKeySort) -> Option<String> {
    match sort {
        BapaKeySort::Int => decode_smt_int(raw).map(|v| v.to_string()),
        BapaKeySort::String | BapaKeySort::Entity(_) => match parse_single_sexpr(raw).ok()? {
            SExpr::StringLit(s) => Some(s),
            SExpr::Symbol(s) => Some(s),
            SExpr::List(_) => None,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bundle::LeafScopeConstraint;
    use crate::encoder::{CedarAnchorPlan, SymFieldVar};
    use crate::sexpr::CedarScriptIndex;
    use crate::tier::BucketAgeRange;
    use dogwood_language::temporal_ast::{Interval, NamedArg, TimeUnit, TypedBinder, WithinSpec};
    use dogwood_language::{PolicySchema, ServiceSchema, dummy_span};

    fn dummy_bundle() -> CompiledDogwoodBundle {
        let schema = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Ping" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {},
                    },
                };
            }
        "#;
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(schema).expect("valid test schema");
        let cfg = AnalysisConfig::default();
        CompiledDogwoodBundle::from_source(
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Ping", resource is Demo::Account);"#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("valid dummy bundle")
    }

    fn make_entity_sig(id: usize, action: &str, allowed_types: Vec<String>) -> EventSigInfo {
        let mut fields = BTreeMap::new();
        fields.insert(
            vec!["key".to_string()],
            (
                TemporalSort::Entity {
                    allowed_types: allowed_types.clone(),
                },
                true,
            ),
        );
        let mut side_sorts = BTreeMap::new();
        let mut s0 = BTreeMap::new();
        s0.insert(
            vec!["key".to_string()],
            TemporalSort::Entity { allowed_types },
        );
        side_sorts.insert(0, s0);
        EventSigInfo {
            id,
            namespace: vec!["Demo".to_string(), "Action".to_string()],
            action: action.to_string(),
            kind: "request".to_string(),
            is_decision: false,
            fields,
            side_valid: vec![true],
            side_pins: vec![Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: BTreeMap::new(),
            side_field_sorts: side_sorts,
        }
    }

    fn empty_plan(key_sort: BapaKeySort) -> BapaDistinctPlan {
        BapaDistinctPlan {
            key_sort,
            buckets: vec![Tier2Bucket::AgeRange(BucketAgeRange {
                min_age: 0,
                max_age: 60,
            })],
            clock: ClockDiscipline::Nondecreasing,
            named_keys: Vec::new(),
            key_field_by_sig: BTreeMap::new(),
            non_key_atoms_by_sig: BTreeMap::new(),
            basic_classes: Vec::new(),
            distinct_agg_count: 1,
            event_count_agg_count: 0,
            formerly_count: 0,
        }
    }

    fn empty_universe() -> EventUniverse {
        EventUniverse {
            signatures: Vec::new(),
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: Vec::new(),
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        }
    }

    #[test]
    fn bapa_array_propagates_element_presence_and_preserves_unsupported() {
        let bundle = dummy_bundle();
        let mut em = SmtEmitter::new(1);
        let mut bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        let opt_path = vec!["input".to_string(), "opt".to_string()];
        let missing_path = vec!["input".to_string(), "missing".to_string()];
        bridge.ctx_vals.insert(
            opt_path.clone(),
            SymVal {
                pres: "p_opt".to_string(),
                payload: SymPayload::Int {
                    smt: "v_opt".to_string(),
                    known_slot: None,
                },
            },
        );
        let sides = [(&bundle, &bridge)];

        let c_empty = compile_const_term(&BapaConstTerm::Array(Vec::new()), &sides, &mut em);
        assert_eq!(c_empty.pres, "true");

        let c_abs = compile_const_term(
            &BapaConstTerm::Array(vec![BapaConstTerm::ContextPath(missing_path.clone())]),
            &sides,
            &mut em,
        );
        assert_eq!(c_abs.pres, "false");

        let c_opt = compile_const_term(
            &BapaConstTerm::Array(vec![BapaConstTerm::ContextPath(opt_path.clone())]),
            &sides,
            &mut em,
        );
        assert_eq!(c_opt.pres, "p_opt");

        let c_mixed = compile_const_term(
            &BapaConstTerm::Array(vec![
                BapaConstTerm::ContextPath(missing_path.clone()),
                BapaConstTerm::String("\u{30000}".to_string()),
            ]),
            &sides,
            &mut em,
        );
        assert_eq!(c_mixed.pres, "false");
        assert!(c_mixed.unsupported_reason().is_some());
        assert!(!em.unsupported_reasons.is_empty());

        let plan = empty_plan(BapaKeySort::String);
        let universe = empty_universe();
        let slot = SymEventSlot {
            sig_var: "0".to_string(),
            fixed_sig: Some(0),
            fields: BTreeMap::new(),
        };
        let named_index = BTreeMap::new();
        let unkeyed = BTreeMap::new();
        let mut em2 = SmtEmitter::new(2);
        let mut cx = BapaSideCx {
            em: &mut em2,
            plan: &plan,
            universe: &universe,
            bridge: &bridge,
            current_slot: &slot,
            current_vis: "true",
            named_index: &named_index,
            named_vals: &[],
            named_key_vars: &[],
            cur_eq_named: &[],
            cur_is_named: "false",
            venn_pools: &[],
            unkeyed_mult_vars: &unkeyed,
            class_vis: &[],
            agg_cache: BTreeMap::new(),
        };
        let let_env = BTreeMap::new();
        assert_eq!(
            cx.compile_term(&TemporalTerm::Array(Vec::new()), &let_env)
                .pres,
            "true"
        );
        assert_eq!(
            cx.compile_term(
                &TemporalTerm::Array(vec![TemporalTerm::ContextField(missing_path.clone())]),
                &let_env,
            )
            .pres,
            "false"
        );
        assert_eq!(
            cx.compile_term(
                &TemporalTerm::Array(vec![TemporalTerm::ContextField(opt_path)]),
                &let_env,
            )
            .pres,
            "p_opt"
        );
        let t_mixed = cx.compile_term(
            &TemporalTerm::Array(vec![
                TemporalTerm::ContextField(missing_path),
                TemporalTerm::String("\u{30001}".to_string()),
            ]),
            &let_env,
        );
        assert_eq!(t_mixed.pres, "false");
        assert!(t_mixed.unsupported_reason().is_some());
        assert!(!em2.unsupported_reasons.is_empty());
    }

    #[test]
    fn bapa_guards_unsupported_smt_unicode_above_2ffff() {
        let bundle = dummy_bundle();
        let mut em_init = SmtEmitter::new(10);
        let bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em_init,
        );
        let sides = [(&bundle, &bridge)];

        let mut em_ok = SmtEmitter::new(11);
        let ok = resolve_named_key_across_sides(
            &BapaNamedKey::StringLit("plane2_\u{2FFFF}".to_string()),
            &sides,
            &mut em_ok,
        );
        assert!(ok.unsupported_reason().is_none());
        assert!(em_ok.unsupported_reasons.is_empty());

        let mut em_nk_str = SmtEmitter::new(12);
        let bad_nk_str = resolve_named_key_across_sides(
            &BapaNamedKey::StringLit("\u{30000}".to_string()),
            &sides,
            &mut em_nk_str,
        );
        assert!(bad_nk_str.unsupported_reason().is_some());
        assert!(!em_nk_str.unsupported_reasons.is_empty());

        let mut em_nk_ent = SmtEmitter::new(13);
        let bad_nk_ent = resolve_named_key_across_sides(
            &BapaNamedKey::EntityLit {
                ty: "Demo::User".to_string(),
                id: "\u{30001}".to_string(),
            },
            &sides,
            &mut em_nk_ent,
        );
        assert!(bad_nk_ent.unsupported_reason().is_some());
        assert!(!em_nk_ent.unsupported_reasons.is_empty());

        let mut em_ct = SmtEmitter::new(14);
        assert!(
            compile_const_term(
                &BapaConstTerm::String("\u{30000}".to_string()),
                &sides,
                &mut em_ct
            )
            .unsupported_reason()
            .is_some()
        );
        assert!(
            compile_const_term(
                &BapaConstTerm::Entity {
                    ty: "\u{30000}".to_string(),
                    id: "u".to_string(),
                },
                &sides,
                &mut em_ct,
            )
            .unsupported_reason()
            .is_some()
        );
        assert_eq!(em_ct.unsupported_reasons.len(), 2);

        let plan = empty_plan(BapaKeySort::String);
        let universe = empty_universe();
        let slot = SymEventSlot {
            sig_var: "0".to_string(),
            fixed_sig: Some(0),
            fields: BTreeMap::new(),
        };
        let named_index = BTreeMap::new();
        let unkeyed = BTreeMap::new();
        let mut em_tt = SmtEmitter::new(15);
        let mut cx = BapaSideCx {
            em: &mut em_tt,
            plan: &plan,
            universe: &universe,
            bridge: &bridge,
            current_slot: &slot,
            current_vis: "true",
            named_index: &named_index,
            named_vals: &[],
            named_key_vars: &[],
            cur_eq_named: &[],
            cur_is_named: "false",
            venn_pools: &[],
            unkeyed_mult_vars: &unkeyed,
            class_vis: &[],
            agg_cache: BTreeMap::new(),
        };
        let let_env = BTreeMap::new();
        assert!(
            cx.compile_term(&TemporalTerm::String("\u{30000}".to_string()), &let_env)
                .unsupported_reason()
                .is_some()
        );
        assert!(
            cx.compile_term(
                &TemporalTerm::Entity {
                    ty: "Demo::User".to_string(),
                    id: "\u{30001}".to_string(),
                },
                &let_env,
            )
            .unsupported_reason()
            .is_some()
        );
        assert_eq!(em_tt.unsupported_reasons.len(), 2);
    }

    #[test]
    fn bapa_venn_pool_assigns_single_common_entity_type_per_pool() {
        let bundle = dummy_bundle();
        let cfg = AnalysisConfig::default();
        let universe = EventUniverse {
            signatures: vec![
                make_entity_sig(
                    0,
                    "A",
                    vec!["Ns1::User".to_string(), "Ns2::User".to_string()],
                ),
                make_entity_sig(1, "B", vec!["Ns2::User".to_string()]),
            ],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: Vec::new(),
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };
        let mut plan = empty_plan(BapaKeySort::Entity("User".to_string()));
        plan.key_field_by_sig.insert(0, vec!["key".to_string()]);
        plan.key_field_by_sig.insert(1, vec!["key".to_string()]);
        plan.basic_classes = vec![
            BapaBasicClass {
                id: 0,
                bucket_idx: 0,
                sig_idx: 0,
                non_key_pred_bits: 0,
                has_key_field: true,
                key_field_optional: false,
            },
            BapaBasicClass {
                id: 1,
                bucket_idx: 0,
                sig_idx: 1,
                non_key_pred_bits: 0,
                has_key_field: true,
                key_field_optional: false,
            },
        ];

        assert_eq!(
            venn_pool_common_entity_type(&[0, 1], &plan, &universe),
            Some(Some("Ns2::User".to_string()))
        );

        let mut em = SmtEmitter::new(20);
        let bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        let meta =
            encode_bapa_distinct(&[(&bundle, &bridge)], &plan, &universe, None, &cfg, &mut em);
        let joint = meta
            .venn_pools
            .iter()
            .find(|p| p.mask == 0b11)
            .expect("joint pool must be inhabitable");
        assert_eq!(joint.entity_ty.as_deref(), Some("Ns2::User"));

        let mut extracted = BTreeMap::new();
        for pool in &meta.venn_pools {
            extracted.insert(pool.distinct_var.clone(), "0".to_string());
            for mv in pool.class_mult_vars.values() {
                extracted.insert(mv.clone(), "0".to_string());
            }
            if let Some(sel) = &pool.cur_in_pool_var {
                extracted.insert(sel.clone(), "false".to_string());
            }
        }
        extracted.insert(joint.distinct_var.clone(), "1".to_string());
        for mv in joint.class_mult_vars.values() {
            extracted.insert(mv.clone(), "1".to_string());
        }
        let BapaMaterializedResult::Events(events) =
            materialize_bapa_events(&meta, &extracted, 100, 16)
        else {
            panic!("expected materialized events");
        };
        assert_eq!(events.len(), 2);
        assert_eq!(events[0].key_value, events[1].key_value);
        assert_eq!(events[0].entity_ty.as_deref(), Some("Ns2::User"));
        assert_eq!(events[1].entity_ty.as_deref(), Some("Ns2::User"));

        // Reusing the current decision step's key preserves its decoded entity type while
        // keeping fresh anonymous keys on `pool.entity_ty`.
        let mut cur_fields = BTreeMap::new();
        cur_fields.insert(
            vec!["key".to_string()],
            SymFieldVar {
                sort: TemporalSort::Entity {
                    allowed_types: vec!["Ns1::User".to_string(), "Ns2::User".to_string()],
                },
                pres_var: "true".to_string(),
                val_var: "cur_v".to_string(),
                ty_var: Some("cur_ty".to_string()),
            },
        );
        let mut reuse_meta = meta;
        reuse_meta.current_slot = SymEventSlot {
            sig_var: "0".to_string(),
            fixed_sig: Some(0),
            fields: cur_fields,
        };
        reuse_meta.cur_key_active_var = "true".to_string();
        reuse_meta.cur_key_query_var = Some("cur_kq".to_string());
        let mut pool_mult = BTreeMap::new();
        pool_mult.insert(0, "m0".to_string());
        pool_mult.insert(1, "m1".to_string());
        reuse_meta.venn_pools = vec![BapaVennPoolVars {
            mask: 0b11,
            distinct_var: "np".to_string(),
            class_mult_vars: pool_mult,
            cur_in_pool_var: Some("cur_sel".to_string()),
            entity_ty: Some("Ns1::User".to_string()),
        }];
        let mut ex2 = BTreeMap::new();
        ex2.insert("np".to_string(), "2".to_string());
        ex2.insert("m0".to_string(), "3".to_string());
        ex2.insert("m1".to_string(), "2".to_string());
        ex2.insert("cur_sel".to_string(), "true".to_string());
        ex2.insert("cur_kq".to_string(), "\"cur_u\"".to_string());
        ex2.insert("cur_ty".to_string(), "\"Ns2::User\"".to_string());
        let BapaMaterializedResult::Events(ev2) =
            materialize_bapa_events(&reuse_meta, &ex2, 100, 16)
        else {
            panic!("expected materialized events with reuse_cur");
        };
        assert_eq!(ev2.len(), 5);
        for ev in &ev2 {
            if ev.key_value == "cur_u" {
                assert_eq!(ev.entity_ty.as_deref(), Some("Ns2::User"));
            } else {
                assert_eq!(ev.entity_ty.as_deref(), Some("Ns1::User"));
            }
        }
    }

    #[test]
    fn bapa_applies_relevance_filter_before_basic_class_cap() {
        let mut fields = BTreeMap::new();
        fields.insert(vec!["user".to_string()], (TemporalSort::String, true));
        fields.insert(vec!["a".to_string()], (TemporalSort::Int, true));
        fields.insert(vec!["b".to_string()], (TemporalSort::Int, true));
        fields.insert(vec!["c".to_string()], (TemporalSort::Int, true));
        let universe = EventUniverse {
            signatures: vec![EventSigInfo {
                id: 0,
                namespace: vec!["Demo".to_string(), "Action".to_string()],
                action: "E".to_string(),
                kind: "request".to_string(),
                is_decision: false,
                fields,
                side_valid: vec![true],
                side_pins: vec![Vec::new()],
                dynamic_any_fields: BTreeSet::new(),
                side_required_fields: BTreeMap::new(),
                side_field_sorts: BTreeMap::new(),
            }],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: Vec::new(),
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };

        let sp = dummy_span();
        let within_1h = WithinSpec::Concrete(Interval {
            amount: 1,
            unit: TimeUnit::Hours,
        });
        let make_count_leaf = |args: Vec<NamedArg>| ExecutableTemporalLeaf {
            id: "leaf_cnt".to_string(),
            content_hash: "h".to_string(),
            relativized: false,
            body_span: 0..1,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            horizon_secs: 3600,
            condition: Condition {
                span: sp,
                kind: ConditionKind::Comparison {
                    op: CmpOp::Ge,
                    left: TemporalTerm::Agg(Box::new(AggExpr {
                        span: sp,
                        kind: AggExprKind::Count {
                            for_vars: vec![TypedBinder {
                                slot: BinderSlot::Name("u".to_string()),
                                ty: TemporalType::Named(vec!["String".to_string()]),
                            }],
                            body: Box::new(Condition {
                                span: sp,
                                kind: ConditionKind::Formerly {
                                    within: within_1h.clone(),
                                    body: Box::new(Condition {
                                        span: sp,
                                        kind: ConditionKind::Predicate(Predicate {
                                            span: sp,
                                            namespace: vec![
                                                "Demo".to_string(),
                                                "Action".to_string(),
                                            ],
                                            action: "E".to_string(),
                                            kind: "request".to_string(),
                                            args,
                                        }),
                                    }),
                                },
                            }),
                        },
                    })),
                    right: TemporalTerm::Integer(5),
                },
            },
        };

        // 3 non-key atoms => 2^3 = 8 consistent masks, but only 1 relevant mask (`0b111`).
        let conj_leaf = make_count_leaf(vec![
            NamedArg {
                name: "user".to_string(),
                value: TemporalTerm::Var("u".to_string()),
            },
            NamedArg {
                name: "a".to_string(),
                value: TemporalTerm::Integer(1),
            },
            NamedArg {
                name: "b".to_string(),
                value: TemporalTerm::Integer(2),
            },
            NamedArg {
                name: "c".to_string(),
                value: TemporalTerm::Integer(3),
            },
        ]);
        let plan =
            analyze_bapa_distinct_leaves(&[conj_leaf], &universe, ClockDiscipline::Nondecreasing)
                .expect("3-atom conjunction has 1 relevant class and must route to BapaDistinct");
        assert_eq!(plan.basic_classes.len(), 1);
        assert_eq!(plan.basic_classes[0].non_key_pred_bits, 0b111);

        // Adding an unconstrained count_distinct makes all 8 masks relevant (> MAX_BAPA_BASIC_CLASSES).
        let broad_leaf = make_count_leaf(vec![NamedArg {
            name: "user".to_string(),
            value: TemporalTerm::Var("u".to_string()),
        }]);
        let atom_leaf = ExecutableTemporalLeaf {
            id: "leaf_f".to_string(),
            content_hash: "h2".to_string(),
            relativized: false,
            body_span: 0..1,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            horizon_secs: 3600,
            condition: Condition {
                span: sp,
                kind: ConditionKind::Formerly {
                    within: within_1h,
                    body: Box::new(Condition {
                        span: sp,
                        kind: ConditionKind::Predicate(Predicate {
                            span: sp,
                            namespace: vec!["Demo".to_string(), "Action".to_string()],
                            action: "E".to_string(),
                            kind: "request".to_string(),
                            args: vec![
                                NamedArg {
                                    name: "a".to_string(),
                                    value: TemporalTerm::Integer(1),
                                },
                                NamedArg {
                                    name: "b".to_string(),
                                    value: TemporalTerm::Integer(2),
                                },
                                NamedArg {
                                    name: "c".to_string(),
                                    value: TemporalTerm::Integer(3),
                                },
                            ],
                        }),
                    }),
                },
            },
        };
        assert!(
            analyze_bapa_distinct_leaves(
                &[broad_leaf, atom_leaf],
                &universe,
                ClockDiscipline::Nondecreasing,
            )
            .is_none()
        );
    }

    #[test]
    fn bapa_skips_uninhabitable_pools_and_incompatible_named_key_vars() {
        let bundle = dummy_bundle();
        let cfg = AnalysisConfig::default();

        let mut plan = empty_plan(BapaKeySort::Entity("User".to_string()));
        plan.named_keys.push(BapaNamedKey::EntityLit {
            ty: "Ns1::User".to_string(),
            id: "alice".to_string(),
        });
        plan.key_field_by_sig.insert(0, vec!["key".to_string()]);
        plan.key_field_by_sig.insert(1, vec!["key".to_string()]);
        plan.basic_classes = vec![
            BapaBasicClass {
                id: 0,
                bucket_idx: 0,
                sig_idx: 0,
                non_key_pred_bits: 0,
                has_key_field: true,
                key_field_optional: false,
            },
            BapaBasicClass {
                id: 1,
                bucket_idx: 0,
                sig_idx: 1,
                non_key_pred_bits: 0,
                has_key_field: true,
                key_field_optional: false,
            },
        ];

        let disjoint_u = EventUniverse {
            signatures: vec![
                make_entity_sig(0, "A", vec!["Ns1::User".to_string()]),
                make_entity_sig(1, "B", vec!["Ns2::User".to_string()]),
            ],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: Vec::new(),
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };
        let shared_u = EventUniverse {
            signatures: vec![
                make_entity_sig(0, "A", vec!["Ns1::User".to_string()]),
                make_entity_sig(1, "B", vec!["Ns1::User".to_string()]),
            ],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: Vec::new(),
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };

        let mut em_dis = SmtEmitter::new(30);
        let bridge_dis = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em_dis,
        );
        let meta_dis = encode_bapa_distinct(
            &[(&bundle, &bridge_dis)],
            &plan,
            &disjoint_u,
            None,
            &cfg,
            &mut em_dis,
        );

        let mut em_sh = SmtEmitter::new(31);
        let bridge_sh = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em_sh,
        );
        let meta_sh = encode_bapa_distinct(
            &[(&bundle, &bridge_sh)],
            &plan,
            &shared_u,
            None,
            &cfg,
            &mut em_sh,
        );

        assert_eq!(meta_dis.venn_pools.len(), 2);
        assert_eq!(meta_sh.venn_pools.len(), 3);
        assert!(meta_dis.venn_pools.iter().all(|p| p.mask != 0b11));
        assert!(!em_dis.lines.iter().any(|l| l.contains("bapa_np_3")));
        assert!(!em_dis.value_queries.iter().any(|q| q.contains("bapa_np_3")));

        assert!(meta_dis.named_key_vars[0].class_mult_vars.contains_key(&0));
        assert!(!meta_dis.named_key_vars[0].class_mult_vars.contains_key(&1));
        assert!(
            !meta_dis.named_key_vars[0]
                .class_present_vars
                .contains_key(&1)
        );
        assert!(!em_dis.lines.iter().any(|l| l.contains("bapa_mn_0_c1")));
        assert!(!em_dis.lines.iter().any(|l| l.contains("bapa_pn_0_c1")));

        assert!(em_dis.lines.len() < em_sh.lines.len());
        assert!(em_dis.value_queries.len() < em_sh.value_queries.len());
    }

    #[test]
    fn ap_b_minor4_decimal_literals_normalize_and_prune_asymmetric_assignments() {
        assert_eq!(
            term_to_const(&TemporalTerm::Decimal("1.5".into())),
            term_to_const(&TemporalTerm::Decimal("1.50".into()))
        );
        assert_eq!(
            term_to_const(&TemporalTerm::Decimal("-0.5".into())),
            term_to_const(&TemporalTerm::Decimal("-0.5000".into()))
        );
        let p = vec!["input".to_string(), "price".to_string()];
        let atoms = vec![
            BapaNonKeyAtom::FieldEq {
                path: p.clone(),
                value: BapaConstTerm::Decimal("1.5".into()),
            },
            BapaNonKeyAtom::FieldEq {
                path: p,
                value: BapaConstTerm::Decimal("1.50".into()),
            },
        ];
        assert!(assignment_consistent_with_prefix(&atoms, 1, false, 0b0));
        assert!(assignment_consistent_with_prefix(&atoms, 1, true, 0b1));
        assert!(!assignment_consistent_with_prefix(&atoms, 1, true, 0b0));
        assert!(!assignment_consistent_with_prefix(&atoms, 1, false, 0b1));
    }

    #[test]
    fn p0_6_bapa1_bapa2_and_entry_guard() {
        // BAPA-1: `callerPrincipal` shares `EffectiveMirrorSource::Principal` with `pin actor = principal`.
        let schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace B1 {
                entity Agent;
                entity Res;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Res],
                };
            }
            "#,
        )
        .expect("b1 schema");
        let svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    callerPrincipal: principalType(A),
                    pin actor: principalType(A) = principal,
                }
                "#,
            )
            .build()
            .expect("b1 svc");
        let part_cfg = AnalysisConfig {
            engine_mode: crate::config::EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let pol = r#"
            permit(principal is B1::Agent, action == B1::Action::"Go", resource is B1::Res)
            when {
                temporal {
                    exists (d: Long). (
                        (count for (u: B1::Agent). where (formerly within 1h B1::Action::"Go"::request{ callerPrincipal: u })) == d
                        && d >= 2
                    )
                }
            };
        "#;
        let b1 = CompiledDogwoodBundle::from_source(pol, &svc, &schema, &part_cfg).expect("b1");
        let u1 = EventUniverse::build(&[&b1], b1.envs()[0].env());
        assert!(
            analyze_bapa_distinct_leaves(b1.executable_leaves(), &u1, part_cfg.clock).is_none(),
            "3-arg conservative Strict analyzer must reject same-mirror-source partition coupling"
        );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b1.executable_leaves(),
                &u1,
                part_cfg.clock,
                MirrorMode::Strict,
            )
            .is_none()
        );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b1.executable_leaves(),
                &u1,
                part_cfg.clock,
                MirrorMode::Unchecked,
            )
            .is_some(),
            "MirrorMode::Unchecked permits independent anonymous pool for callerPrincipal"
        );

        // BAPA-2: separate template slots for `has_key_field == true` vs `false`, asserting `(not kpres)` for `false`.
        let kpath = vec!["k".to_string()];
        let mut plan = empty_plan(BapaKeySort::String);
        plan.key_field_by_sig.insert(0, kpath.clone());
        plan.basic_classes = vec![
            BapaBasicClass {
                id: 0,
                bucket_idx: 0,
                sig_idx: 0,
                non_key_pred_bits: 0,
                has_key_field: true,
                key_field_optional: true,
            },
            BapaBasicClass {
                id: 1,
                bucket_idx: 0,
                sig_idx: 0,
                non_key_pred_bits: 0,
                has_key_field: false,
                key_field_optional: true,
            },
        ];
        let mut sig_fields = BTreeMap::new();
        sig_fields.insert(kpath.clone(), (TemporalSort::String, false));
        let univ = EventUniverse {
            signatures: vec![EventSigInfo {
                id: 0,
                namespace: vec!["Demo".into(), "Action".into()],
                action: "Ping".into(),
                kind: "request".into(),
                is_decision: true,
                fields: sig_fields,
                side_valid: vec![true],
                side_pins: vec![Vec::new()],
                dynamic_any_fields: BTreeSet::new(),
                side_required_fields: BTreeMap::new(),
                side_field_sorts: BTreeMap::new(),
            }],
            tracked_fields: BTreeMap::from([(kpath.clone(), TemporalSort::String)]),
            current_decision_sigs: vec![0],
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };
        let bundle = dummy_bundle();
        let cfg = AnalysisConfig::default();
        let mut em = SmtEmitter::new(75);
        let bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        let meta = encode_bapa_distinct(&[(&bundle, &bridge)], &plan, &univ, None, &cfg, &mut em);
        let tpl_true = meta
            .template_slot(0, 0, true)
            .expect("key-present template slot");
        let tpl_false = meta
            .template_slot(0, 0, false)
            .expect("key-absent template slot");
        let kp_true = &tpl_true.fields.get(&kpath).expect("k in tpl_true").pres_var;
        let kp_false = &tpl_false
            .fields
            .get(&kpath)
            .expect("k in tpl_false")
            .pres_var;
        assert_ne!(kp_true, kp_false);
        assert!(
            em.lines
                .iter()
                .any(|l| l.contains(&format!(" {kp_true})")) && l.contains("bapa_tact_s0_m0_k1")),
            "key-present template must assert `(=> active kpres)`"
        );
        assert!(
            em.lines.iter().any(|l| {
                l.contains(&format!("(not {kp_false})")) && l.contains("bapa_tact_s0_m0_k0")
            }),
            "key-absent template must assert `(=> active (not kpres))`"
        );

        // Entry guard: > MAX_BAPA_BASIC_CLASSES records unsupported without panicking.
        let mut oversized = empty_plan(BapaKeySort::String);
        for id in 0..=MAX_BAPA_BASIC_CLASSES {
            oversized.basic_classes.push(BapaBasicClass {
                id,
                bucket_idx: 0,
                sig_idx: 0,
                non_key_pred_bits: id as u64,
                has_key_field: true,
                key_field_optional: false,
            });
        }
        let mut em_over = SmtEmitter::new(76);
        let _ = encode_bapa_distinct(
            &[(&bundle, &bridge)],
            &oversized,
            &univ,
            None,
            &cfg,
            &mut em_over,
        );
        assert!(!em_over.unsupported_reasons.is_empty());
    }

    #[test]
    fn r2_02_materialize_bapa_events_rejects_missing_or_malformed_values() {
        let mut plan = empty_plan(BapaKeySort::String);
        plan.basic_classes = vec![BapaBasicClass {
            id: 0,
            bucket_idx: 0,
            sig_idx: 0,
            non_key_pred_bits: 0,
            has_key_field: false,
            key_field_optional: false,
        }];
        let mut em = SmtEmitter::new(80);
        let mut meta = empty_bapa_meta(&plan, "ts".to_string(), &mut em);
        meta.unkeyed_mult_vars.insert(0, "m".to_string());

        // Professor R2-02 minimal counterexample: empty extracted map must fail, not yield `Events(vec![])`.
        assert!(matches!(
            materialize_bapa_events(&meta, &BTreeMap::new(), 100, 1),
            BapaMaterializedResult::InvalidModel(_)
        ));
        assert_eq!(
            materialize_bapa_events(&meta, &BTreeMap::from([("m".into(), "0".into())]), 100, 1),
            BapaMaterializedResult::Events(Vec::new())
        );
        for bad in [
            "(- 1)",
            "-1",
            "abc",
            "true",
            "340282366920938463463374607431768211456",
            "0 1",
        ] {
            assert!(
                matches!(
                    materialize_bapa_events(
                        &meta,
                        &BTreeMap::from([("m".into(), bad.into())]),
                        100,
                        4,
                    ),
                    BapaMaterializedResult::InvalidModel(_)
                ),
                "expected InvalidModel for m={bad}"
            );
        }

        // Missing or malformed canonical selector / active named key value.
        let mut nk_meta = empty_bapa_meta(&plan, "ts".to_string(), &mut em);
        nk_meta.named_key_vars.push(BapaNamedKeyVars {
            key_idx: 0,
            key: BapaNamedKey::ContextPath(vec!["user".into()]),
            canon_var: "nk_canon".to_string(),
            val_query_var: Some("nk_q".to_string()),
            class_mult_vars: BTreeMap::from([(0, "nk_m".to_string())]),
            class_present_vars: BTreeMap::new(),
        });
        assert!(matches!(
            materialize_bapa_events(&nk_meta, &BTreeMap::new(), 100, 4),
            BapaMaterializedResult::InvalidModel(_)
        ));
        assert!(matches!(
            materialize_bapa_events(
                &nk_meta,
                &BTreeMap::from([("nk_canon".into(), "maybe".into())]),
                100,
                4,
            ),
            BapaMaterializedResult::InvalidModel(_)
        ));
        assert!(matches!(
            materialize_bapa_events(
                &nk_meta,
                &BTreeMap::from([
                    ("nk_canon".into(), "true".into()),
                    ("nk_m".into(), "1".into()),
                ]),
                100,
                4,
            ),
            BapaMaterializedResult::InvalidModel(_)
        ));
        assert!(matches!(
            materialize_bapa_events(
                &nk_meta,
                &BTreeMap::from([
                    ("nk_canon".into(), "true".into()),
                    ("nk_m".into(), "1".into()),
                    ("nk_q".into(), "\"alice\"".into()),
                ]),
                100,
                4,
            ),
            BapaMaterializedResult::Events(ref evs) if evs.len() == 1 && evs[0].key_value == "alice"
        ));

        // Missing cur_key_active_var or cur_key_query_var when active.
        let mut cur_meta = empty_bapa_meta(&plan, "ts".to_string(), &mut em);
        cur_meta.cur_key_active_var = "cur_act".to_string();
        cur_meta.cur_key_query_var = Some("cur_q".to_string());
        assert!(matches!(
            materialize_bapa_events(&cur_meta, &BTreeMap::new(), 100, 4),
            BapaMaterializedResult::InvalidModel(_)
        ));
        assert!(matches!(
            materialize_bapa_events(
                &cur_meta,
                &BTreeMap::from([("cur_act".into(), "true".into())]),
                100,
                4,
            ),
            BapaMaterializedResult::InvalidModel(_)
        ));

        // Active Venn pool missing `cur_in_pool_var`.
        let mut pool_meta = empty_bapa_meta(&plan, "ts".to_string(), &mut em);
        pool_meta.venn_pools.push(BapaVennPoolVars {
            mask: 0b1,
            distinct_var: "np".to_string(),
            class_mult_vars: BTreeMap::from([(0, "mp".to_string())]),
            cur_in_pool_var: Some("cur_sel".to_string()),
            entity_ty: None,
        });
        assert!(matches!(
            materialize_bapa_events(
                &pool_meta,
                &BTreeMap::from([("np".into(), "1".into()), ("mp".into(), "1".into())]),
                100,
                4,
            ),
            BapaMaterializedResult::InvalidModel(_)
        ));

        // Active canonical named key with zero multiplicity must still supply `val_query_var`
        // when an anonymous Venn pool is active (so `avoid_keys` cannot miss an alias).
        let mut alias_meta = empty_bapa_meta(&plan, "ts".to_string(), &mut em);
        alias_meta.named_key_vars.push(BapaNamedKeyVars {
            key_idx: 0,
            key: BapaNamedKey::ContextPath(vec!["excluded_id".to_string()]),
            canon_var: "nk_canon".to_string(),
            val_query_var: Some("nk_q".to_string()),
            class_mult_vars: BTreeMap::from([(0, "nk_m".to_string())]),
            class_present_vars: BTreeMap::new(),
        });
        alias_meta.venn_pools.push(BapaVennPoolVars {
            mask: 0b1,
            distinct_var: "np".to_string(),
            class_mult_vars: BTreeMap::from([(0, "mp".to_string())]),
            cur_in_pool_var: None,
            entity_ty: None,
        });
        assert!(matches!(
            materialize_bapa_events(
                &alias_meta,
                &BTreeMap::from([
                    ("nk_canon".into(), "true".into()),
                    ("nk_m".into(), "0".into()),
                    ("np".into(), "1".into()),
                    ("mp".into(), "1".into()),
                ]),
                100,
                4,
            ),
            BapaMaterializedResult::InvalidModel(_)
        ));
    }

    #[test]
    fn r2_03_dual_bapa_uniformity_guards_pins_sorts_enums_and_strict_mirrors() {
        let schema_src = r#"
            namespace BapaU {
                entity Agent;
                entity Gateway;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { approver: String, x: Long, y: Long } },
                };
                action "Release" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { x: Long, y: Long } },
                };
            }
        "#;
        let pol_src = r#"
            permit(principal is BapaU::Agent, action == BapaU::Action::"Release", resource is BapaU::Gateway)
            when temporal {
                exists (d: Long). (
                    (count_distinct_within(u, 1h, BapaU::Action::"Approve"::notice{ input.approver: u })) == d
                    && d >= 2
                )
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let cfg = AnalysisConfig::default();

        // (b) `side_pins` compared across `valid_sides` ONLY, and ignored under `Unchecked`.
        let svc_pinned = ServiceSchema::builder()
            .event_schema_str(
                r#"max_window = 24h
                decision event <A>::request { ...inputs(A), }
                event <A>::notice { ...inputs(A), pin tag: Long = context.input.x, }
                "#,
            )
            .build()
            .expect("svc_pinned");
        let svc_unpinned = ServiceSchema::builder()
            .event_schema_str(
                r#"max_window = 24h
                decision event <A>::request { ...inputs(A), }
                event <A>::notice { ...inputs(A), tag: Long, }
                "#,
            )
            .build()
            .expect("svc_unpinned");
        let b_pin = CompiledDogwoodBundle::from_source(pol_src, &svc_pinned, &ps, &cfg).expect("p");
        let b_unp =
            CompiledDogwoodBundle::from_source(pol_src, &svc_unpinned, &ps, &cfg).expect("u");
        let rel_env = b_pin
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Release"))
            .expect("Release")
            .env();
        let u_pin_diff = EventUniverse::build(&[&b_pin, &b_unp], rel_env);
        let plan_strict = analyze_bapa_distinct_leaves_with_mirror(
            b_unp.executable_leaves(),
            &u_pin_diff,
            cfg.clock,
            MirrorMode::Strict,
        )
        .expect("splits on asymmetric pin");
        let approve_id = u_pin_diff
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.kind == "notice")
            .expect("Approve::notice")
            .id;
        assert!(
            plan_strict.non_key_atoms_by_sig[&approve_id]
                .contains(&BapaNonKeyAtom::FieldPresent(vec!["tag".into()]))
        );
        let plan_unchecked = analyze_bapa_distinct_leaves_with_mirror(
            b_unp.executable_leaves(),
            &u_pin_diff,
            cfg.clock,
            MirrorMode::Unchecked,
        )
        .expect("unchecked ignores pins");
        assert!(plan_unchecked.non_key_atoms_by_sig[&approve_id].is_empty());

        // Invalid side (index 1 = false) must not cause spurious splitting when valid sides match.
        let mut u_invalid_mid = u_pin_diff.clone();
        u_invalid_mid.side_partition_keys.push(Vec::new());
        u_invalid_mid.side_unlogged_isolation.push(false);
        let sig_mid = &mut u_invalid_mid.signatures[approve_id];
        sig_mid.side_valid = vec![true, false, true];
        let pin_s0 = sig_mid.side_pins[0].clone();
        sig_mid.side_pins = vec![pin_s0.clone(), Vec::new(), pin_s0];
        let req_s0 = sig_mid
            .side_required_fields
            .get(&0)
            .cloned()
            .unwrap_or_default();
        sig_mid.side_required_fields.insert(2, req_s0);
        if let Some(sorts_s0) = sig_mid.side_field_sorts.get(&0).cloned() {
            sig_mid.side_field_sorts.insert(2, sorts_s0);
        }
        let plan_mid = analyze_bapa_distinct_leaves_with_mirror(
            b_unp.executable_leaves(),
            &u_invalid_mid,
            cfg.clock,
            MirrorMode::Strict,
        )
        .expect("invalid side ignored");
        assert!(plan_mid.non_key_atoms_by_sig[&approve_id].is_empty());

        // (a) Missing `sig.fields` or `universe.tracked_fields` entry for an asymmetric required
        //     field falls back to `None`.
        let mut u_missing_req = EventUniverse::build(&[&b_unp, &b_unp], rel_env);
        u_missing_req.signatures[approve_id]
            .side_required_fields
            .entry(1)
            .or_default()
            .insert(vec!["ghost".into()]);
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_unp.executable_leaves(),
                &u_missing_req,
                cfg.clock,
                MirrorMode::Strict,
            )
            .is_none()
        );
        let mut u_untracked_req = EventUniverse::build(&[&b_unp, &b_unp], rel_env);
        let badge_path = vec!["badge".to_string()];
        u_untracked_req.signatures[approve_id]
            .fields
            .insert(badge_path.clone(), (TemporalSort::String, false));
        u_untracked_req.signatures[approve_id]
            .side_required_fields
            .entry(1)
            .or_default()
            .insert(badge_path.clone());
        u_untracked_req.tracked_fields.remove(&badge_path);
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_unp.executable_leaves(),
                &u_untracked_req,
                cfg.clock,
                MirrorMode::Strict,
            )
            .is_none()
        );

        // (c) Differing `side_field_sorts` (allowed_types set difference) returns `None`,
        //     while reordered identical sets remain accepted.
        let mut u_sort_diff = EventUniverse::build(&[&b_unp, &b_unp], rel_env);
        let role_path = vec!["role".to_string()];
        u_sort_diff.signatures[approve_id].fields.insert(
            role_path.clone(),
            (
                TemporalSort::Entity {
                    allowed_types: vec!["BapaU::A".into(), "BapaU::B".into()],
                },
                false,
            ),
        );
        u_sort_diff.signatures[approve_id]
            .side_field_sorts
            .entry(0)
            .or_default()
            .insert(
                role_path.clone(),
                TemporalSort::Entity {
                    allowed_types: vec!["BapaU::A".into()],
                },
            );
        u_sort_diff.signatures[approve_id]
            .side_field_sorts
            .entry(1)
            .or_default()
            .insert(
                role_path.clone(),
                TemporalSort::Entity {
                    allowed_types: vec!["BapaU::A".into(), "BapaU::B".into()],
                },
            );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_unp.executable_leaves(),
                &u_sort_diff,
                cfg.clock,
                MirrorMode::Strict,
            )
            .is_none()
        );
        u_sort_diff.signatures[approve_id]
            .side_field_sorts
            .entry(0)
            .or_default()
            .insert(
                role_path.clone(),
                TemporalSort::Entity {
                    allowed_types: vec!["BapaU::B".into(), "BapaU::A".into()],
                },
            );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_unp.executable_leaves(),
                &u_sort_diff,
                cfg.clock,
                MirrorMode::Strict,
            )
            .is_some()
        );

        // (d) Differing `side_enum_entities` for a referenced entity type returns `None`.
        u_sort_diff
            .side_enum_entities
            .insert(0, BTreeMap::from([("BapaU::A".into(), vec!["e1".into()])]));
        u_sort_diff.side_enum_entities.insert(
            1,
            BTreeMap::from([("BapaU::A".into(), vec!["e1".into(), "e2".into()])]),
        );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_unp.executable_leaves(),
                &u_sort_diff,
                cfg.clock,
                MirrorMode::Strict,
            )
            .is_none()
        );

        // (e) Differing `Strict` same-mirror-source groups returns `None` under `Strict`,
        //     while remaining accepted under `Current` and `Unchecked`.
        let svc_same_grp = ServiceSchema::builder()
            .event_schema_str(
                r#"max_window = 24h
                decision event <A>::request { ...inputs(A), }
                event <A>::notice {
                    ...inputs(A),
                    pin a: Long = context.input.x,
                    pin b: Long = context.input.x,
                }
                "#,
            )
            .build()
            .expect("svc_same_grp");
        let svc_diff_grp = ServiceSchema::builder()
            .event_schema_str(
                r#"max_window = 24h
                decision event <A>::request { ...inputs(A), }
                event <A>::notice {
                    ...inputs(A),
                    pin a: Long = context.input.x,
                    pin b: Long = context.input.y,
                }
                "#,
            )
            .build()
            .expect("svc_diff_grp");
        let b_sg =
            CompiledDogwoodBundle::from_source(pol_src, &svc_same_grp, &ps, &cfg).expect("sg");
        let b_dg =
            CompiledDogwoodBundle::from_source(pol_src, &svc_diff_grp, &ps, &cfg).expect("dg");
        let u_grp = EventUniverse::build(&[&b_sg, &b_dg], rel_env);
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_sg.executable_leaves(),
                &u_grp,
                cfg.clock,
                MirrorMode::Strict,
            )
            .is_none()
        );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_sg.executable_leaves(),
                &u_grp,
                cfg.clock,
                MirrorMode::Current,
            )
            .is_some()
        );
        assert!(
            analyze_bapa_distinct_leaves_with_mirror(
                b_sg.executable_leaves(),
                &u_grp,
                cfg.clock,
                MirrorMode::Unchecked,
            )
            .is_some()
        );
    }

    #[tokio::test]
    async fn r2_03_dual_bapa_asymmetric_required_field_finds_verified_counterexample() {
        let lhs_schema = r#"
            namespace Bapa {
                entity Agent;
                entity Gateway;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { approver: String, badge?: String } },
                };
                action "Release" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
        "#;
        let rhs_schema = lhs_schema.replace("badge?: String", "badge: String");
        let events_src = r#"max_window = 24h
            decision event <A>::request {
                ...inputs(A),
            }
            event <A>::notice {
                ...inputs(A),
            }
        "#;
        let lhs_src = r#"
            permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
            when temporal {
                exists (d: Long). (
                    (count_distinct_within(u, 1h, Bapa::Action::"Approve"::notice{ input.approver: u })) == d
                    && d == 2
                )
            };
        "#;
        let rhs_src = lhs_src.replace("d == 2", "d == 1");
        let cfg = AnalysisConfig::default();
        let svc = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("svc");
        let ps_lhs = PolicySchema::from_cedarschema_str(lhs_schema).expect("lhs schema");
        let ps_rhs = PolicySchema::from_cedarschema_str(&rhs_schema).expect("rhs schema");
        let lhs = CompiledDogwoodBundle::from_source(lhs_src, &svc, &ps_lhs, &cfg).expect("lhs");
        let rhs = CompiledDogwoodBundle::from_source(&rhs_src, &svc, &ps_rhs, &cfg).expect("rhs");

        // Confirm BAPA splits `Approve::notice` on `input.badge` presence into two keyed classes.
        let rel_env = lhs
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Release"))
            .expect("Release env")
            .env();
        let univ = EventUniverse::build(&[&lhs, &rhs], rel_env);
        let mut combined_leaves = lhs.executable_leaves().to_vec();
        combined_leaves.extend_from_slice(rhs.executable_leaves());
        let plan = analyze_bapa_distinct_leaves_with_mirror(
            &combined_leaves,
            &univ,
            cfg.clock,
            cfg.mirror,
        )
        .expect("dual BAPA plan");
        let approve_id = univ
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.kind == "notice")
            .expect("Approve::notice")
            .id;
        assert_eq!(
            plan.non_key_atoms_by_sig[&approve_id],
            vec![BapaNonKeyAtom::FieldPresent(vec![
                "input".into(),
                "badge".into()
            ])]
        );
        assert_eq!(plan.basic_classes.len(), 2);

        let rep = crate::verifier::compare_bundles(
            &lhs,
            &rhs,
            crate::tier::ComparisonKind::Disjoint,
            crate::witness::DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("compare_bundles");
        assert!(
            !rep.passed,
            "R2-03 counterexample must not prove Disjoint: {rep:?}"
        );
        let release_out = rep
            .env_outcomes
            .iter()
            .find(|e| e.env.action.contains("Release"))
            .expect("Release outcome");
        match &release_out.outcome {
            crate::tier::CheckOutcome::Counterexample { witness } => {
                assert_eq!(
                    witness.status,
                    crate::witness::WitnessStatus::VerifiedReplay
                );
            }
            other => {
                panic!("expected VerifiedReplay Counterexample for R2-03 fixture, got {other:?}")
            }
        }
    }

    #[tokio::test]
    async fn r2_04_bapa_zero_max_phys_history_is_not_unbounded_global_proof() {
        let schema_src = r#"
            namespace Bapa {
                entity Agent;
                entity Gateway;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { approver: String, badge?: String } },
                };
                action "Release" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
        "#;
        let events_src = r#"max_window = 24h
            decision event <A>::request {
                ...inputs(A),
            }
            event <A>::notice {
                ...inputs(A),
            }
        "#;
        let pol_src = r#"
            permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
            when temporal {
                exists (d: Long). (
                    (count_distinct_within(u, 1h, Bapa::Action::"Approve"::notice{ input.approver: u })) == d
                    && d >= 2
                )
            };
        "#;
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.max_phys_history = 0;
        let svc = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("svc");
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &svc, &ps, &cfg).expect("bundle");

        let outcome = crate::check_always_denies(&bundle, &cfg)
            .await
            .expect("check_always_denies");
        match outcome {
            crate::tier::CheckOutcome::Proved { scope } => {
                assert_eq!(scope.max_phys_history, Some(0));
                assert!(scope.is_phys_history_restricted());
                assert!(!scope.is_unbounded_global_proof());
                assert!(scope.is_bounded_or_unbounded_proof_without_narrowing());
            }
            other => panic!("expected Proved under max_phys_history = 0, got {other:?}"),
        }
    }
}
