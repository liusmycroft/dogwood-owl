//! Exact connected Parikh image encoder (`Verma–Seidl–Schwentick` flow conservation +
//! spanning-tree connectivity + monotone age-bucket witness timestamps) for Route 4:
//! nested `since` / finite-state automaton order constraints combined with terminal
//! signed weighted sums and large-threshold counts.
//!
//! ### Bucket Ordering Convention
//! `ParikhAutomaton::buckets` is ordered by **ascending `min_age`** (matching
//! `tier2::build_age_buckets`):
//! - `buckets[0]` is the **newest** age bucket (smallest `min_age`, closest to `s_n`).
//! - `buckets[r - 1]` is the **oldest** age bucket (largest `min_age`, farthest from `s_n`).
//!
//! Under monotone clocks ([`ClockDiscipline::Nondecreasing`] and
//! [`ClockDiscipline::StrictTicks`]), event timestamps are non-decreasing along a
//! chronological trace (`t_1 <= t_2 <= ... <= t_k`), so ages (`s_n - t_i`) are
//! non-increasing and traces visit buckets in **non-increasing bucket index order**:
//! `b_1 >= b_2 >= ... >= b_k`. Use [`stratify_by_buckets`] to construct the exact
//! `(state, current_bucket)` product automaton enforcing this invariant.
//!
//! ### Unsupported Clock Disciplines
//! [`ClockDiscipline::Arrival`] is explicitly rejected (`Err` in
//! [`validate_parikh_automaton`] / [`try_encode_parikh_image`], `note_unsupported` in
//! [`encode_parikh_image`], and [`ParikhTrailResult::InvalidFlow`] in
//! [`reconstruct_eulerian_trail_with_options`]) because [`BucketAgeRange`] stores
//! unsigned `u64` ages and cannot encode future arrival timestamps (`t_i > s_n`).
//!
//! Note: this library remains intentionally unrouted from automatic AST classification.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use crate::config::ClockDiscipline;
use crate::encoder::{
    I64_MAX_STR, I64_MIN_STR, SmtEmitter, clamp_i64_smt, smt_and_many, smt_int, smt_or_many,
};
use crate::tier::BucketAgeRange;

/// One weighted, age-bucketed transition edge in a [`ParikhAutomaton`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParikhEdge {
    /// Caller-visible edge identifier returned in reconstructed Eulerian trails.
    pub id: usize,
    /// Source control state index (`0..num_states`).
    pub from: usize,
    /// Target control state index (`0..num_states`).
    pub to: usize,
    /// Age bucket index (`0..buckets.len()`, ascending `min_age`).
    pub bucket: usize,
    /// Abstract letter / event-class identifier.
    pub letter_id: usize,
    /// Signed contribution per weight dimension (`0..num_weight_dims`; missing entries are `0`).
    pub weights: Vec<i64>,
    /// Minimum timestamp gap (in ticks) from the immediately preceding history event.
    pub min_step_delay: u64,
    /// Optional maximum timestamp gap (in ticks) from the immediately preceding history event.
    pub max_step_delay: Option<u64>,
}

/// Finite-state weighted automaton over age-bucketed abstract events.
///
/// `buckets` are sorted by ascending `min_age` (`buckets[0]` newest, `buckets[r - 1]`
/// oldest), so monotone chronological traces traverse non-increasing bucket indices.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParikhAutomaton {
    pub num_states: usize,
    pub initial_state: usize,
    pub accepting_states: Vec<usize>,
    pub buckets: Vec<BucketAgeRange>,
    pub num_weight_dims: usize,
    pub edges: Vec<ParikhEdge>,
}

/// SMT variable names produced by [`encode_parikh_image`], all registered with
/// `em.query_value(...)` for direct model extraction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParikhEncodedMeta {
    pub current_ts_var: String,
    pub final_state_var: String,
    pub edge_flow_vars: Vec<String>,
    pub bucket_first_ts: Vec<String>,
    pub bucket_last_ts: Vec<String>,
    /// Per-bucket entry edge index variable (`0..auto.edges.len()` when non-empty,
    /// `-1` when empty) for monotone-clock buckets carrying custom step delays.
    /// Each `Some(var)` is registered with `em.query_value(...)`.
    pub bucket_entry_vars: Vec<Option<String>>,
    pub raw_sum_vars: Vec<String>,
    pub clamped_sum_vars: Vec<String>,
    pub total_events_var: String,
}

/// Exact unsigned 256-bit integer (`hi * 2^128 + lo`) for overflow-free Parikh
/// flow conservation and total-event accounting prior to budget checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct U256 {
    hi: u128,
    lo: u128,
}

impl U256 {
    const ZERO: Self = Self { hi: 0, lo: 0 };

    #[inline]
    const fn is_zero(self) -> bool {
        self.hi == 0 && self.lo == 0
    }

    #[inline]
    const fn checked_add_u128(self, rhs: u128) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs);
        if carry {
            match self.hi.checked_add(1) {
                Some(hi) => Some(Self { hi, lo }),
                None => None,
            }
        } else {
            Some(Self { hi: self.hi, lo })
        }
    }

    #[inline]
    const fn to_u128(self) -> Option<u128> {
        if self.hi == 0 { Some(self.lo) } else { None }
    }
}

impl std::fmt::Display for U256 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.hi == 0 {
            write!(f, "{}", self.lo)
        } else {
            write!(f, "0x{:x}{:032x}", self.hi, self.lo)
        }
    }
}

/// Result of reconstructing a concrete Eulerian edge sequence via Hierholzer's algorithm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParikhTrailResult {
    /// Exact sequence of [`ParikhEdge::id`] values from `initial_state` to an accepting state.
    Exact(Vec<usize>),
    /// Flow is valid, Eulerian-balanced, connected, and accepting, with exact total event count
    /// representable in `u128` that exceeds `max_events`.
    OverBudget { total_events: u128 },
    /// Flow is valid, Eulerian-balanced, connected, and accepting, with exact total event count
    /// exceeding `u128::MAX`.
    UnrepresentableFlow(String),
    /// Flow vector violates conservation, connectivity, acceptance, or bounds.
    InvalidFlow(String),
}

/// Validate a [`ParikhAutomaton`] and [`ClockDiscipline`] before SMT encoding or trail
/// reconstruction.
///
/// Rejects:
/// - [`ClockDiscipline::Arrival`] (`BucketAgeRange` uses unsigned `u64` ages and cannot
///   represent future timestamps `t_i > s_n`);
/// - inverted buckets (`min_age > max_age`);
/// - overlapping or misordered buckets (requires strictly monotonic disjoint newest-to-oldest
///   ordering `buckets[bi].max_age < buckets[bi + 1].min_age`);
/// - duplicate [`ParikhEdge::id`] values across `auto.edges`.
pub fn validate_parikh_automaton(
    auto: &ParikhAutomaton,
    clock: ClockDiscipline,
) -> std::result::Result<(), String> {
    if clock == ClockDiscipline::Arrival {
        return Err(
            "ClockDiscipline::Arrival is unsupported by ParikhAutomaton: unsigned u64 BucketAgeRange cannot represent future timestamps (t_i > s_n)".to_string(),
        );
    }
    for (bi, range) in auto.buckets.iter().enumerate() {
        if range.min_age > range.max_age {
            return Err(format!(
                "parikh bucket[{bi}] has inverted age range {}..={}",
                range.min_age, range.max_age
            ));
        }
        if let Some(next) = auto.buckets.get(bi + 1)
            && range.max_age >= next.min_age
        {
            return Err(format!(
                "parikh buckets must be strictly monotonic and disjoint newest-to-oldest: bucket[{bi}]={}..={} overlaps or follows bucket[{}]={}..={}",
                range.min_age,
                range.max_age,
                bi + 1,
                next.min_age,
                next.max_age
            ));
        }
    }
    let mut seen_edge_ids: HashSet<usize> = HashSet::with_capacity(auto.edges.len());
    for edge in &auto.edges {
        if !seen_edge_ids.insert(edge.id) {
            return Err(format!("duplicate parikh edge id {}", edge.id));
        }
    }
    Ok(())
}

/// Fallible version of [`encode_parikh_image`] that validates `clock` (rejecting
/// [`ClockDiscipline::Arrival`]) and strictly monotonic disjoint newest-to-oldest bucket
/// ordering (`buckets[bi].max_age < buckets[bi + 1].min_age`).
///
/// Under `Nondecreasing` / `StrictTicks`, enforces exact per-bucket hand-off flow
/// conservation and per-bucket spanning-tree connectivity (from oldest bucket `r - 1`
/// down to newest bucket `0`), so backwards-in-time trails are impossible even on
/// unstratified automata. When a bucket carries custom step delays, its entry edge
/// `entry_v` is constrained to leave the bucket's hand-off state with a connected
/// residual sub-flow from `entry_v.to`. An edge whose `eff_min(e) > max_step_delay(e)`
/// may still fire at most once as the very first historical event of the entire trace
/// (which has no predecessor step delay).
pub fn try_encode_parikh_image(
    auto: &ParikhAutomaton,
    clock: ClockDiscipline,
    max_total_events: u64,
    em: &mut SmtEmitter,
    tag: &str,
) -> std::result::Result<ParikhEncodedMeta, String> {
    validate_parikh_automaton(auto, clock)?;
    Ok(encode_parikh_image_validated(
        auto,
        clock,
        max_total_events,
        em,
        tag,
    ))
}

/// Emit the exact connected Parikh image in `QF_LIA` (`Verma–Seidl–Schwentick` flow
/// conservation + spanning-tree reachability distances + monotone age-bucket witness
/// timestamps + signed weighted sums with terminal `clamp_i64`).
///
/// If [`validate_parikh_automaton`] rejects `auto` or `clock` (for example
/// [`ClockDiscipline::Arrival`] or misordered/overlapping buckets), records the error via
/// `em.note_unsupported(...)`, asserts `false`, and returns empty metadata. Prefer
/// [`try_encode_parikh_image`] when calling directly as a library.
pub fn encode_parikh_image(
    auto: &ParikhAutomaton,
    clock: ClockDiscipline,
    max_total_events: u64,
    em: &mut SmtEmitter,
    tag: &str,
) -> ParikhEncodedMeta {
    match try_encode_parikh_image(auto, clock, max_total_events, em, tag) {
        Ok(meta) => meta,
        Err(reason) => {
            em.note_unsupported(reason);
            let current_ts_var = em.declare_const(&format!("{tag}_sn"), "Int");
            let final_state_var = em.declare_const(&format!("{tag}_qfin"), "Int");
            let total_events_var = em.declare_const(&format!("{tag}_tot"), "Int");
            em.assert("false");
            ParikhEncodedMeta {
                current_ts_var,
                final_state_var,
                edge_flow_vars: Vec::new(),
                bucket_first_ts: Vec::new(),
                bucket_last_ts: Vec::new(),
                bucket_entry_vars: vec![None; auto.buckets.len()],
                raw_sum_vars: Vec::new(),
                clamped_sum_vars: Vec::new(),
                total_events_var,
            }
        }
    }
}

fn encode_parikh_image_validated(
    auto: &ParikhAutomaton,
    clock: ClockDiscipline,
    max_total_events: u64,
    em: &mut SmtEmitter,
    tag: &str,
) -> ParikhEncodedMeta {
    // 1. Current decision timestamp s_n ∈ [i64::MIN, i64::MAX].
    let current_ts_var = em.declare_const(&format!("{tag}_sn"), "Int");
    em.assert(format!("(>= {current_ts_var} {I64_MIN_STR})"));
    em.assert(format!("(<= {current_ts_var} {I64_MAX_STR})"));
    em.query_value(current_ts_var.clone());

    // 2. Final accepting state choice.
    let final_state_var = em.declare_const(&format!("{tag}_qfin"), "Int");
    em.query_value(final_state_var.clone());

    let valid_accepting: Vec<usize> = auto
        .accepting_states
        .iter()
        .copied()
        .filter(|&s| s < auto.num_states)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let well_formed =
        auto.num_states > 0 && auto.initial_state < auto.num_states && !valid_accepting.is_empty();
    if well_formed {
        let choices: Vec<String> = valid_accepting
            .iter()
            .map(|&s| format!("(= {final_state_var} {s})"))
            .collect();
        let refs: Vec<&str> = choices.iter().map(String::as_str).collect();
        em.assert(smt_or_many(&refs));
    } else {
        em.assert("false");
    }

    // 3. Edge flow variables f_e >= 0.
    let mut edge_flow_vars = Vec::with_capacity(auto.edges.len());
    let mut bucket_edges: Vec<Vec<usize>> = vec![Vec::new(); auto.buckets.len()];

    for (ei, edge) in auto.edges.iter().enumerate() {
        let fv = em.declare_const(&format!("{tag}_f{ei}"), "Int");
        em.assert(format!("(>= {fv} 0)"));
        em.query_value(fv.clone());

        let valid_edge = well_formed
            && edge.from < auto.num_states
            && edge.to < auto.num_states
            && edge.bucket < auto.buckets.len();
        if valid_edge {
            bucket_edges[edge.bucket].push(ei);
        } else {
            em.assert(format!("(= {fv} 0)"));
        }
        edge_flow_vars.push(fv);
    }

    let num_buckets = auto.buckets.len();
    let eff_min = |ei: usize| -> u64 {
        let d = auto.edges[ei].min_step_delay;
        if clock == ClockDiscipline::StrictTicks {
            d.max(1)
        } else {
            d
        }
    };

    // Per-bucket flow sums `mb_b` (reused for connectivity and timestamp bounds).
    let mut bucket_totals = Vec::with_capacity(num_buckets);
    for (bi, eids) in bucket_edges.iter().enumerate() {
        let flow_terms: Vec<String> = eids.iter().map(|&ei| edge_flow_vars[ei].clone()).collect();
        let mb = em.define_fun(&format!("{tag}_mb{bi}"), "Int", &smt_sum(&flow_terms));
        bucket_totals.push(mb);
    }

    // 4. Flow conservation and spanning-tree connectivity (eliminates phantom cycles).
    //    Decompose strictly bucket-by-bucket from oldest (`r - 1`) to newest (`0`) through
    //    intermediate hand-off states so backwards-in-time trails are impossible even on
    //    unstratified graphs (including at `initial_state` and in the presence of zero-flow
    //    dead edges). `ClockDiscipline::Arrival` has already been rejected above.
    let mut bucket_entry_var: Vec<Option<String>> = vec![None; num_buckets];
    let mut bucket_entry_candidates: Vec<Vec<usize>> = vec![Vec::new(); num_buckets];
    let mut bucket_entry_min: Vec<Option<String>> = vec![None; num_buckets];

    if well_formed {
        if num_buckets == 0 {
            em.assert(format!("(= {final_state_var} {})", auto.initial_state));
        } else {
            // `handoff[num_buckets] = initial_state`, `handoff[0] = final_state_var`.
            // Bucket `bi` transitions from `handoff[bi + 1]` (older boundary) to `handoff[bi]`.
            let mut handoff: Vec<StateRef> = Vec::with_capacity(num_buckets + 1);
            handoff.push(StateRef::Var(final_state_var.clone()));
            for bi in 1..num_buckets {
                let qv = em.declare_const(&format!("{tag}_qb{bi}"), "Int");
                em.assert(format!("(>= {qv} 0)"));
                em.assert(format!("(< {qv} {})", auto.num_states));
                handoff.push(StateRef::Var(qv));
            }
            handoff.push(StateRef::Const(auto.initial_state));

            for bi in 0..num_buckets {
                let start_q = &handoff[bi + 1];
                let end_q = &handoff[bi];
                let eids = &bucket_edges[bi];
                if eids.is_empty() {
                    em.assert(format!("(= {} {})", start_q.smt(), end_q.smt()));
                    continue;
                }

                let mb = &bucket_totals[bi];
                let non_empty = format!("(> {mb} 0)");
                em.assert(format!(
                    "(=> (= {mb} 0) (= {} {}))",
                    start_q.smt(),
                    end_q.smt()
                ));

                let mut b_in: Vec<Vec<usize>> = vec![Vec::new(); auto.num_states];
                let mut b_out: Vec<Vec<usize>> = vec![Vec::new(); auto.num_states];
                let mut active_set: BTreeSet<usize> = BTreeSet::new();
                for &ei in eids {
                    let edge = &auto.edges[ei];
                    b_out[edge.from].push(ei);
                    b_in[edge.to].push(ei);
                    active_set.insert(edge.from);
                    active_set.insert(edge.to);
                }
                let active_verts: Vec<usize> = active_set.into_iter().collect();

                let end_acc = if bi == 0 {
                    Some(valid_accepting.as_slice())
                } else {
                    None
                };
                for s in 0..auto.num_states {
                    let in_terms: Vec<String> = b_in[s]
                        .iter()
                        .map(|&ei| edge_flow_vars[ei].clone())
                        .collect();
                    let out_terms: Vec<String> = b_out[s]
                        .iter()
                        .map(|&ei| edge_flow_vars[ei].clone())
                        .collect();
                    let in_sum = smt_sum(&in_terms);
                    let out_sum = smt_sum(&out_terms);
                    let is_start = start_q.indicator(s, None);
                    let is_end = end_q.indicator(s, end_acc);
                    let lhs = if out_sum == "0" && in_sum == "0" {
                        "0".to_string()
                    } else {
                        format!("(- {out_sum} {in_sum})")
                    };
                    let rhs = if is_start == "0" && is_end == "0" {
                        "0".to_string()
                    } else {
                        format!("(- {is_start} {is_end})")
                    };
                    if lhs != rhs {
                        em.assert(format!("(= {lhs} {rhs})"));
                    }
                }

                let has_custom_delay = eids.iter().any(|&ei| {
                    auto.edges[ei].min_step_delay > 0 || auto.edges[ei].max_step_delay.is_some()
                });

                if !has_custom_delay {
                    emit_bucket_spanning_tree(
                        em,
                        tag,
                        bi,
                        auto.num_states,
                        &non_empty,
                        start_q,
                        &active_verts,
                        &b_in,
                        &b_out,
                        &auto.edges,
                        |ei| format!("(> {} 0)", edge_flow_vars[ei]),
                    );
                } else {
                    // `entry_v` must be a feasible active edge leaving this bucket's hand-off
                    // state `start_q` (from a strictly older non-empty bucket or `initial_state`)
                    // such that the residual flow `f|_{E_b} - 1_{entry_v}` remains directed-
                    // connected from `entry_v.to`.
                    let entry_v = em.declare_const(&format!("{tag}_bent{bi}"), "Int");
                    em.assert(format!("(=> (= {mb} 0) (= {entry_v} (- 1)))"));
                    em.query_value(entry_v.clone());
                    let entry_to = em.declare_const(&format!("{tag}_bento{bi}"), "Int");
                    let mut entry_candidates = Vec::new();
                    let mut entry_opts = Vec::new();
                    for &ei in eids {
                        let edge = &auto.edges[ei];
                        let from_ok = start_q.eq_state(edge.from);
                        if from_ok == "false" {
                            continue;
                        }
                        entry_candidates.push(ei);
                        let opt = smt_and_many(&[
                            &format!("(= {entry_v} {ei})"),
                            &format!("(> {} 0)", edge_flow_vars[ei]),
                            &from_ok,
                            &format!("(= {entry_to} {})", edge.to),
                        ]);
                        entry_opts.push(opt);
                    }
                    let opt_refs: Vec<&str> = entry_opts.iter().map(String::as_str).collect();
                    em.assert(format!("(=> {non_empty} {})", smt_or_many(&opt_refs)));

                    let cand_set: BTreeSet<usize> = entry_candidates.iter().copied().collect();
                    // PARIKH-1: An edge with `eff_min(e) > max_step_delay(e)` (e.g. `StrictTicks`
                    // with `max_step_delay == Some(0)`) cannot follow a predecessor event, yet CAN
                    // fire once as the very first historical event of the entire trace (when all
                    // strictly older buckets are empty and `entry_v == ei`).
                    let older_empty_terms: Vec<String> = ((bi + 1)..num_buckets)
                        .filter(|&b_old| !bucket_edges[b_old].is_empty())
                        .map(|b_old| format!("(= {} 0)", bucket_totals[b_old]))
                        .collect();
                    let older_refs: Vec<&str> =
                        older_empty_terms.iter().map(String::as_str).collect();
                    let all_older_empty = smt_and_many(&older_refs);
                    for &ei in eids {
                        if let Some(u) = auto.edges[ei].max_step_delay
                            && eff_min(ei) > u
                        {
                            if cand_set.contains(&ei) {
                                let eq_entry = format!("(= {entry_v} {ei})");
                                let is_global_first = smt_and_many(&[&all_older_empty, &eq_entry]);
                                em.assert(format!(
                                    "(<= {} (ite {is_global_first} 1 0))",
                                    edge_flow_vars[ei]
                                ));
                            } else {
                                em.assert(format!("(= {} 0)", edge_flow_vars[ei]));
                            }
                        }
                    }
                    let entry_root = StateRef::Var(entry_to);
                    emit_bucket_spanning_tree(
                        em,
                        tag,
                        bi,
                        auto.num_states,
                        &non_empty,
                        &entry_root,
                        &active_verts,
                        &b_in,
                        &b_out,
                        &auto.edges,
                        |ei| {
                            if cand_set.contains(&ei) {
                                format!("(> {} (ite (= {entry_v} {ei}) 1 0))", edge_flow_vars[ei])
                            } else {
                                format!("(> {} 0)", edge_flow_vars[ei])
                            }
                        },
                    );

                    bucket_entry_var[bi] = Some(entry_v);
                    bucket_entry_candidates[bi] = entry_candidates;
                }
            }
        }
    }

    // 5. Monotone age-bucket witness timestamps and intra-/inter-bucket step delays.
    let mut bucket_first_ts = Vec::with_capacity(num_buckets);
    let mut bucket_last_ts = Vec::with_capacity(num_buckets);

    for (bi, range) in auto.buckets.iter().enumerate() {
        let tf = em.declare_const(&format!("{tag}_bf{bi}"), "Int");
        let tl = em.declare_const(&format!("{tag}_bl{bi}"), "Int");
        em.assert(format!("(>= {tf} {I64_MIN_STR})"));
        em.assert(format!("(<= {tf} {I64_MAX_STR})"));
        em.assert(format!("(>= {tl} {I64_MIN_STR})"));
        em.assert(format!("(<= {tl} {I64_MAX_STR})"));
        em.query_value(tf.clone());
        em.query_value(tl.clone());
        bucket_first_ts.push(tf.clone());
        bucket_last_ts.push(tl.clone());

        let eids = &bucket_edges[bi];
        let mb = &bucket_totals[bi];

        if eids.is_empty() {
            continue;
        }
        let non_empty = format!("(> {mb} 0)");
        em.assert(format!("(=> {non_empty} (<= {tf} {tl}))"));
        em.assert(format!("(=> (= {mb} 1) (= {tf} {tl}))"));

        // Ages s_n - t_first[b] and s_n - t_last[b] lie in [min_age, max_age].
        let min_a = range.min_age.to_string();
        let max_a = range.max_age.to_string();
        em.assert(format!(
            "(=> {non_empty} (>= (- {current_ts_var} {tf}) {min_a}))"
        ));
        em.assert(format!(
            "(=> {non_empty} (<= (- {current_ts_var} {tf}) {max_a}))"
        ));
        em.assert(format!(
            "(=> {non_empty} (>= (- {current_ts_var} {tl}) {min_a}))"
        ));
        em.assert(format!(
            "(=> {non_empty} (<= (- {current_ts_var} {tl}) {max_a}))"
        ));
        if clock == ClockDiscipline::StrictTicks {
            em.assert(format!("(=> {non_empty} (< {tl} {current_ts_var}))"));
        }

        if let Some(entry_v) = bucket_entry_var[bi].as_ref() {
            let entry_cands = &bucket_entry_candidates[bi];
            if entry_cands.is_empty() {
                continue;
            }

            let mut min_terms = Vec::new();
            for &ei in eids {
                let d = eff_min(ei);
                if d == 1 {
                    min_terms.push(edge_flow_vars[ei].clone());
                } else if d > 1 {
                    min_terms.push(format!("(* {d} {})", edge_flow_vars[ei]));
                }
            }
            let sum_min = smt_sum(&min_terms);
            let entry_min_expr = build_edge_ite(entry_v, entry_cands, eff_min);
            let entry_min_sym = em.define_fun(&format!("{tag}_bemin{bi}"), "Int", &entry_min_expr);
            if sum_min != "0" {
                em.assert(format!(
                    "(=> {non_empty} (>= (- {tl} {tf}) (- {sum_min} {entry_min_sym})))"
                ));
            }

            // Upper delay bound applies whenever every intra-bucket (non-entry) edge has
            // a finite `max_step_delay`.
            let has_any_max = eids
                .iter()
                .any(|&ei| auto.edges[ei].max_step_delay.is_some());
            if has_any_max {
                let mut unbounded_guards = Vec::new();
                let mut max_terms = Vec::new();
                for &ei in eids {
                    match auto.edges[ei].max_step_delay {
                        None => {
                            unbounded_guards.push(format!(
                                "(<= {} (ite (= {entry_v} {ei}) 1 0))",
                                edge_flow_vars[ei]
                            ));
                        }
                        Some(0) => {}
                        Some(1) => max_terms.push(edge_flow_vars[ei].clone()),
                        Some(u) => max_terms.push(format!("(* {u} {})", edge_flow_vars[ei])),
                    }
                }
                let u_refs: Vec<&str> = unbounded_guards.iter().map(String::as_str).collect();
                let all_intra_bounded = smt_and_many(&u_refs);
                let sum_max = smt_sum(&max_terms);
                let entry_max_expr = build_edge_ite(entry_v, entry_cands, |ei| {
                    auto.edges[ei].max_step_delay.unwrap_or(0)
                });
                let prem = smt_and_many(&[&non_empty, &all_intra_bounded]);
                em.assert(format!(
                    "(=> {prem} (<= (- {tl} {tf}) (- {sum_max} {entry_max_expr})))"
                ));
            }

            bucket_entry_min[bi] = Some(entry_min_sym);
        } else if clock == ClockDiscipline::StrictTicks {
            em.assert(format!("(=> {non_empty} (>= (- {tl} {tf}) (- {mb} 1)))"));
        }
    }

    // Cross-bucket chronological ordering under monotone clocks: older bucket `b_old > b_new`
    // must end no later than `b_new` starts (`<` under `StrictTicks`).
    {
        let cmp_op = if clock == ClockDiscipline::StrictTicks {
            "<"
        } else {
            "<="
        };
        for b_new in 0..num_buckets {
            if bucket_edges[b_new].is_empty() {
                continue;
            }
            for b_old in (b_new + 1)..num_buckets {
                if bucket_edges[b_old].is_empty() {
                    continue;
                }
                let both = format!(
                    "(and (> {} 0) (> {} 0))",
                    bucket_totals[b_old], bucket_totals[b_new]
                );
                em.assert(format!(
                    "(=> {both} ({cmp_op} {} {}))",
                    bucket_last_ts[b_old], bucket_first_ts[b_new]
                ));

                // If `b_new` carries custom step delays and `b_old` is the immediately
                // preceding non-empty bucket, enforce the entry edge's delay across the gap.
                if let (Some(entry_v), Some(entry_min)) =
                    (&bucket_entry_var[b_new], &bucket_entry_min[b_new])
                {
                    let mut mid_empty = vec![both.clone()];
                    for mid in (b_new + 1)..b_old {
                        if !bucket_edges[mid].is_empty() {
                            mid_empty.push(format!("(= {} 0)", bucket_totals[mid]));
                        }
                    }
                    let m_refs: Vec<&str> = mid_empty.iter().map(String::as_str).collect();
                    let consec = smt_and_many(&m_refs);
                    let gap = format!("(- {} {})", bucket_first_ts[b_new], bucket_last_ts[b_old]);
                    em.assert(format!("(=> {consec} (>= {gap} {entry_min}))"));
                    for &ei in &bucket_entry_candidates[b_new] {
                        if let Some(u) = auto.edges[ei].max_step_delay {
                            em.assert(format!(
                                "(=> (and {consec} (= {entry_v} {ei})) (<= {gap} {u}))"
                            ));
                        }
                    }
                }
            }
        }
    }

    // 6. Total history event count bound.
    let total_events_var = em.declare_const(&format!("{tag}_tot"), "Int");
    em.assert(format!(
        "(= {total_events_var} {})",
        smt_sum(&edge_flow_vars)
    ));
    em.assert(format!("(<= {total_events_var} {max_total_events})"));
    em.query_value(total_events_var.clone());

    // 7. Signed weighted sums and terminal `clamp_i64` saturation.
    let mut raw_sum_vars = Vec::with_capacity(auto.num_weight_dims);
    let mut clamped_sum_vars = Vec::with_capacity(auto.num_weight_dims);
    for dim in 0..auto.num_weight_dims {
        let mut terms = Vec::new();
        for (ei, edge) in auto.edges.iter().enumerate() {
            let w = edge.weights.get(dim).copied().unwrap_or(0);
            match w {
                0 => {}
                1 => terms.push(edge_flow_vars[ei].clone()),
                -1 => terms.push(format!("(- {})", edge_flow_vars[ei])),
                n => terms.push(format!("(* {} {})", smt_int(n), edge_flow_vars[ei])),
            }
        }
        let raw_v = em.declare_const(&format!("{tag}_raw{dim}"), "Int");
        em.assert(format!("(= {raw_v} {})", smt_sum(&terms)));
        em.query_value(raw_v.clone());

        let clamp_v = em.declare_const(&format!("{tag}_sum{dim}"), "Int");
        em.assert(format!("(= {clamp_v} {})", clamp_i64_smt(&raw_v)));
        em.query_value(clamp_v.clone());

        raw_sum_vars.push(raw_v);
        clamped_sum_vars.push(clamp_v);
    }

    ParikhEncodedMeta {
        current_ts_var,
        final_state_var,
        edge_flow_vars,
        bucket_first_ts,
        bucket_last_ts,
        bucket_entry_vars: bucket_entry_var,
        raw_sum_vars,
        clamped_sum_vars,
        total_events_var,
    }
}

/// Build the monotone-bucket product automaton `(base_state, current_bucket)` enforcing
/// non-increasing bucket indices (`b_next <= b`) along every transition.
///
/// State `(q, b)` is mapped to `q * buckets.len() + b`. The initial state is
/// `(initial, buckets.len() - 1)` (oldest bucket), so the first transition may enter any
/// bucket `0..buckets.len()`, while subsequent transitions can only remain in the same
/// bucket or advance to a strictly newer bucket (`b_next < b`).
///
/// Each element of `base_edges` is `(from, to, letter_id, weights)`.
///
/// Returns `Err` if the product state count `num_base_states * buckets.len()` overflows `usize`.
pub fn stratify_by_buckets(
    num_base_states: usize,
    initial: usize,
    accepting: &[usize],
    buckets: &[BucketAgeRange],
    num_weight_dims: usize,
    base_edges: &[(usize, usize, usize, Vec<i64>)],
) -> std::result::Result<ParikhAutomaton, String> {
    let r = buckets.len();
    if num_base_states == 0 || r == 0 {
        return Ok(ParikhAutomaton {
            num_states: num_base_states,
            initial_state: initial,
            accepting_states: accepting
                .iter()
                .copied()
                .filter(|&q| q < num_base_states)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            buckets: buckets.to_vec(),
            num_weight_dims,
            edges: Vec::new(),
        });
    }

    let Some(total_states) = num_base_states.checked_mul(r) else {
        return Err(format!(
            "parikh bucket product overflows usize: {num_base_states} * {r}"
        ));
    };

    // Callers enforce `q < num_base_states` and `b < r`, so `q * r + b < total_states <= usize::MAX`.
    let state_id = |q: usize, b: usize| -> usize { q * r + b };
    let initial_state = if initial < num_base_states {
        state_id(initial, r - 1)
    } else {
        total_states
    };

    let mut accepting_set = BTreeSet::new();
    for &q in accepting {
        if q < num_base_states {
            for b in 0..r {
                accepting_set.insert(state_id(q, b));
            }
        }
    }

    let mut edges = Vec::new();
    for b in (0..r).rev() {
        for (from, to, letter_id, weights) in base_edges {
            if *from >= num_base_states || *to >= num_base_states {
                continue;
            }
            for b_next in (0..=b).rev() {
                let id = edges.len();
                edges.push(ParikhEdge {
                    id,
                    from: state_id(*from, b),
                    to: state_id(*to, b_next),
                    bucket: b_next,
                    letter_id: *letter_id,
                    weights: weights.clone(),
                    min_step_delay: 0,
                    max_step_delay: None,
                });
            }
        }
    }

    Ok(ParikhAutomaton {
        num_states: total_states,
        initial_state,
        accepting_states: accepting_set.into_iter().collect(),
        buckets: buckets.to_vec(),
        num_weight_dims,
        edges,
    })
}

/// Reconstruct a concrete Eulerian trail of [`ParikhEdge::id`]s from `edge_flows`
/// (indexed in parallel with `auto.edges`) under monotone bucket order using
/// iterative Hierholzer's algorithm.
///
/// Convenience wrapper over [`reconstruct_eulerian_trail_with_options`] with no
/// forced per-bucket entry edges (`&[]`) and [`ClockDiscipline::Nondecreasing`].
pub fn reconstruct_eulerian_trail(
    auto: &ParikhAutomaton,
    edge_flows: &[u128],
    max_events: usize,
) -> ParikhTrailResult {
    reconstruct_eulerian_trail_with_options(
        auto,
        edge_flows,
        &[],
        ClockDiscipline::Nondecreasing,
        max_events,
    )
}

/// Reconstruct a concrete Eulerian trail of [`ParikhEdge::id`]s from `edge_flows`
/// (indexed in parallel with `auto.edges`), honoring `clock` and optional SMT-chosen
/// per-bucket entry edge indices `bucket_entries`.
///
/// - Under monotone clocks (`Nondecreasing` / `StrictTicks`):
///   - Traverses non-empty buckets in descending index order (`b_1 >= ... >= b_k`,
///     oldest first to newest last).
///   - When `bucket_entries.get(bi)` is `Some(Some(entry_ei))` for a non-empty bucket
///     `bi`, validates `entry_ei` (0-based index into `auto.edges`, matching
///     [`ParikhEncodedMeta::bucket_entry_vars`]), verifies it belongs to bucket `bi`,
///     leaves the bucket's hand-off state `start_q`, has `edge_flows[entry_ei] >= 1`,
///     and leaves a directed-connected residual flow from `auto.edges[entry_ei].to`,
///     then decrements its flow by `1`, runs Hierholzer on the residual flow from
///     `auto.edges[entry_ei].to` to `end_s`, and prepends `entry_ei`.
/// - Under [`ClockDiscipline::Arrival`]:
///   - Rejected with [`ParikhTrailResult::InvalidFlow`], since unsigned `u64`
///     [`BucketAgeRange`] cannot represent future arrival timestamps (`t_i > s_n`).
///
/// Clock/bucket validation, flow conservation, hand-off chaining, entry-edge validity,
/// acceptance, and reachability are verified before checking `max_events`, so invalid or
/// disconnected flows always report [`ParikhTrailResult::InvalidFlow`].
pub fn reconstruct_eulerian_trail_with_options(
    auto: &ParikhAutomaton,
    edge_flows: &[u128],
    bucket_entries: &[Option<usize>],
    clock: ClockDiscipline,
    max_events: usize,
) -> ParikhTrailResult {
    if let Err(msg) = validate_parikh_automaton(auto, clock) {
        return ParikhTrailResult::InvalidFlow(msg);
    }
    if edge_flows.len() != auto.edges.len() {
        return ParikhTrailResult::InvalidFlow(format!(
            "edge_flows length {} does not match automaton edge count {}",
            edge_flows.len(),
            auto.edges.len()
        ));
    }
    if bucket_entries.len() > auto.buckets.len() {
        return ParikhTrailResult::InvalidFlow(format!(
            "bucket_entries length {} exceeds automaton bucket count {}",
            bucket_entries.len(),
            auto.buckets.len()
        ));
    }
    if auto.num_states == 0 || auto.initial_state >= auto.num_states {
        return ParikhTrailResult::InvalidFlow(format!(
            "initial state {} out of range for {} states",
            auto.initial_state, auto.num_states
        ));
    }

    let mut total_events = U256::ZERO;
    let mut bucket_pos_edges: Vec<Vec<(usize, u128)>> = vec![Vec::new(); auto.buckets.len()];

    for (ei, (&flow, edge)) in edge_flows.iter().zip(auto.edges.iter()).enumerate() {
        if flow == 0 {
            continue;
        }
        if edge.from >= auto.num_states || edge.to >= auto.num_states {
            return ParikhTrailResult::InvalidFlow(format!(
                "edge index {ei} (id {}) has out-of-range endpoint ({} -> {})",
                edge.id, edge.from, edge.to
            ));
        }
        if edge.bucket >= auto.buckets.len() {
            return ParikhTrailResult::InvalidFlow(format!(
                "edge index {ei} (id {}) has out-of-range bucket {}",
                edge.id, edge.bucket
            ));
        }
        let Some(new_tot) = total_events.checked_add_u128(flow) else {
            return ParikhTrailResult::UnrepresentableFlow(
                "total flow count exceeds 256-bit accumulator".to_string(),
            );
        };
        total_events = new_tot;
        bucket_pos_edges[edge.bucket].push((ei, flow));
    }

    if total_events.is_zero() {
        return if auto.accepting_states.contains(&auto.initial_state) {
            ParikhTrailResult::Exact(Vec::new())
        } else {
            ParikhTrailResult::InvalidFlow(format!(
                "empty flow rejected: initial state {} is not accepting",
                auto.initial_state
            ))
        };
    }

    // Verify per-bucket Eulerian balance, monotone hand-off chaining (oldest bucket
    // `r - 1` down to newest bucket `0`), optional entry-edge constraints, and
    // per-bucket (or residual) directed reachability before checking `u128::MAX` or `max_events`.
    let mut b_in = vec![U256::ZERO; auto.num_states];
    let mut b_out = vec![U256::ZERO; auto.num_states];
    let mut b_seen = vec![false; auto.num_states];
    let mut b_visited = vec![false; auto.num_states];
    let mut b_adj: Vec<Vec<usize>> = vec![Vec::new(); auto.num_states];
    let mut queue = VecDeque::new();
    let mut bucket_plans: Vec<(usize, usize, usize, U256, Option<usize>)> = Vec::new();
    let mut handoff_state = auto.initial_state;

    for bi in (0..auto.buckets.len()).rev() {
        let pos = &bucket_pos_edges[bi];
        if pos.is_empty() {
            continue;
        }
        let mut touched: Vec<usize> = Vec::new();
        let mut b_total = U256::ZERO;
        for &(ei, flow) in pos {
            let edge = &auto.edges[ei];
            if !b_seen[edge.from] {
                b_seen[edge.from] = true;
                touched.push(edge.from);
            }
            if !b_seen[edge.to] {
                b_seen[edge.to] = true;
                touched.push(edge.to);
            }
            let Some(next_out) = b_out[edge.from].checked_add_u128(flow) else {
                return ParikhTrailResult::UnrepresentableFlow(format!(
                    "bucket {bi} outgoing flow at state {} exceeds 256-bit accumulator",
                    edge.from
                ));
            };
            let Some(next_in) = b_in[edge.to].checked_add_u128(flow) else {
                return ParikhTrailResult::UnrepresentableFlow(format!(
                    "bucket {bi} incoming flow at state {} exceeds 256-bit accumulator",
                    edge.to
                ));
            };
            let Some(next_btot) = b_total.checked_add_u128(flow) else {
                return ParikhTrailResult::UnrepresentableFlow(format!(
                    "bucket {bi} total flow exceeds 256-bit accumulator"
                ));
            };
            b_out[edge.from] = next_out;
            b_in[edge.to] = next_in;
            b_total = next_btot;
        }

        let next_state =
            match check_eulerian_balance(&touched, &b_in, &b_out, handoff_state, Some(bi)) {
                Ok(s) => s,
                Err(msg) => return ParikhTrailResult::InvalidFlow(msg),
            };

        let entry_opt = bucket_entries.get(bi).copied().flatten();
        if let Some(entry_ei) = entry_opt {
            let Some(entry_edge) = auto.edges.get(entry_ei) else {
                return ParikhTrailResult::InvalidFlow(format!(
                    "bucket {bi} entry edge index {entry_ei} out of range (edge count {})",
                    auto.edges.len()
                ));
            };
            if entry_edge.bucket != bi {
                return ParikhTrailResult::InvalidFlow(format!(
                    "bucket {bi} entry edge index {entry_ei} belongs to bucket {}",
                    entry_edge.bucket
                ));
            }
            if edge_flows[entry_ei] == 0 {
                return ParikhTrailResult::InvalidFlow(format!(
                    "bucket {bi} entry edge index {entry_ei} (id {}) has zero flow",
                    entry_edge.id
                ));
            }
            if entry_edge.from != handoff_state {
                return ParikhTrailResult::InvalidFlow(format!(
                    "bucket {bi} entry edge index {entry_ei} (id {}) starts at state {}, expected hand-off state {handoff_state}",
                    entry_edge.id, entry_edge.from
                ));
            }

            let mut res_touched: Vec<usize> = Vec::new();
            for &(ei, flow) in pos {
                let rem = if ei == entry_ei { flow - 1 } else { flow };
                if rem == 0 {
                    continue;
                }
                let edge = &auto.edges[ei];
                b_adj[edge.from].push(edge.to);
                res_touched.push(edge.from);
                res_touched.push(edge.to);
            }
            let entry_root = entry_edge.to;
            b_visited[entry_root] = true;
            queue.push_back(entry_root);
            while let Some(u) = queue.pop_front() {
                for &v in &b_adj[u] {
                    if !b_visited[v] {
                        b_visited[v] = true;
                        queue.push_back(v);
                    }
                }
            }
            for &s in &res_touched {
                if !b_visited[s] {
                    return ParikhTrailResult::InvalidFlow(format!(
                        "disconnected residual flow in bucket {bi} from entry edge {entry_ei} target state {entry_root}: state {s} unreachable"
                    ));
                }
            }
        } else {
            for &(ei, _) in pos {
                let edge = &auto.edges[ei];
                b_adj[edge.from].push(edge.to);
            }
            b_visited[handoff_state] = true;
            queue.push_back(handoff_state);
            while let Some(u) = queue.pop_front() {
                for &v in &b_adj[u] {
                    if !b_visited[v] {
                        b_visited[v] = true;
                        queue.push_back(v);
                    }
                }
            }
            for &s in &touched {
                if !b_visited[s] {
                    return ParikhTrailResult::InvalidFlow(format!(
                        "disconnected positive-flow component in bucket {bi} containing state {s}"
                    ));
                }
            }
        }

        for &s in &touched {
            b_in[s] = U256::ZERO;
            b_out[s] = U256::ZERO;
            b_seen[s] = false;
            b_visited[s] = false;
            b_adj[s].clear();
        }

        bucket_plans.push((bi, handoff_state, next_state, b_total, entry_opt));
        handoff_state = next_state;
    }

    if !auto.accepting_states.contains(&handoff_state) {
        return ParikhTrailResult::InvalidFlow(format!(
            "terminal state {handoff_state} is not in accepting_states"
        ));
    }

    let total_events_u128 = match total_events.to_u128() {
        None => {
            return ParikhTrailResult::UnrepresentableFlow(format!(
                "validated flow total event count {total_events} exceeds u128::MAX"
            ));
        }
        Some(tot) if tot > max_events as u128 => {
            return ParikhTrailResult::OverBudget { total_events: tot };
        }
        Some(tot) => tot,
    };

    // Reconstruct each non-empty bucket's Eulerian sub-trail in descending bucket index
    // order (oldest first) using iterative Hierholzer's algorithm.
    let target_len = total_events_u128 as usize;
    let mut full_edge_indices: Vec<usize> = Vec::with_capacity(target_len);
    let mut adj: Vec<Vec<(usize, usize, usize, u128)>> = vec![Vec::new(); auto.num_states];
    let mut cursor = vec![0usize; auto.num_states];

    for (bi, start_s, end_s, b_total, entry_opt) in bucket_plans {
        let Some(b_total_u128) = b_total.to_u128() else {
            return ParikhTrailResult::UnrepresentableFlow(format!(
                "bucket {bi} total event count {b_total} exceeds u128::MAX"
            ));
        };
        let Ok(b_total_usize) = usize::try_from(b_total_u128) else {
            return ParikhTrailResult::OverBudget {
                total_events: total_events_u128,
            };
        };
        let (hier_start, res_len) = match entry_opt {
            Some(entry_ei) => {
                full_edge_indices.push(entry_ei);
                (auto.edges[entry_ei].to, b_total_usize.saturating_sub(1))
            }
            None => (start_s, b_total_usize),
        };

        if res_len == 0 {
            if hier_start != end_s {
                return ParikhTrailResult::InvalidFlow(format!(
                    "bucket {bi} entry edge ended at state {hier_start}, expected {end_s}"
                ));
            }
            continue;
        }

        let sub = run_hierholzer(
            &auto.edges,
            &bucket_pos_edges[bi],
            entry_opt,
            hier_start,
            res_len,
            &mut adj,
            &mut cursor,
        );
        if sub.len() != res_len {
            return ParikhTrailResult::InvalidFlow(format!(
                "Hierholzer traversal in bucket {bi} consumed {} of {} residual edges",
                sub.len(),
                res_len
            ));
        }
        if let Some(&last_ei) = sub.last()
            && auto.edges[last_ei].to != end_s
        {
            return ParikhTrailResult::InvalidFlow(format!(
                "bucket {bi} sub-trail ended at state {}, expected {end_s}",
                auto.edges[last_ei].to
            ));
        }
        full_edge_indices.extend(sub);
    }

    verify_and_map_trail(auto, full_edge_indices, target_len, true)
}

fn check_eulerian_balance(
    touched: &[usize],
    in_deg: &[U256],
    out_deg: &[U256],
    expected_start: usize,
    bucket_idx: Option<usize>,
) -> Result<usize, String> {
    let scope = match bucket_idx {
        Some(bi) => format!(" in bucket {bi}"),
        None => String::new(),
    };
    let mut start_excess: Option<usize> = None;
    let mut end_excess: Option<usize> = None;
    for &s in touched {
        if out_deg[s] == in_deg[s] {
            continue;
        }
        if in_deg[s].checked_add_u128(1) == Some(out_deg[s]) {
            if start_excess.is_some() {
                return Err(format!(
                    "multiple source states{scope} with out - in = 1 (including state {s})"
                ));
            }
            start_excess = Some(s);
        } else if out_deg[s].checked_add_u128(1) == Some(in_deg[s]) {
            if end_excess.is_some() {
                return Err(format!(
                    "multiple sink states{scope} with in - out = 1 (including state {s})"
                ));
            }
            end_excess = Some(s);
        } else {
            return Err(format!(
                "flow conservation violated{scope} at state {s}: out={}, in={}",
                out_deg[s], in_deg[s]
            ));
        }
    }

    match (start_excess, end_excess) {
        (None, None) => {
            if out_deg[expected_start].is_zero() {
                return Err(format!(
                    "disconnected or non-monotone cycle{scope}: state {expected_start} has zero outgoing flow"
                ));
            }
            Ok(expected_start)
        }
        (Some(s), Some(t)) if s == expected_start => Ok(t),
        (Some(s), _) => Err(format!(
            "invalid flow start{scope}: flow starts at state {s}, expected state {expected_start}"
        )),
        (None, Some(t)) => Err(format!(
            "unbalanced sink state {t} without matching source{scope}"
        )),
    }
}

fn run_hierholzer(
    edges: &[ParikhEdge],
    pos_edges: &[(usize, u128)],
    decrement_edge_idx: Option<usize>,
    start_s: usize,
    expected_len: usize,
    adj: &mut [Vec<(usize, usize, usize, u128)>],
    cursor: &mut [usize],
) -> Vec<usize> {
    let mut touched_from: Vec<usize> = Vec::new();
    for &(ei, flow) in pos_edges {
        let rem = if decrement_edge_idx == Some(ei) {
            flow.saturating_sub(1)
        } else {
            flow
        };
        if rem == 0 {
            continue;
        }
        let edge = &edges[ei];
        if adj[edge.from].is_empty() {
            touched_from.push(edge.from);
        }
        adj[edge.from].push((edge.id, edge.to, ei, rem));
    }
    for &u in &touched_from {
        adj[u].sort_by_key(|&(id, to, ei, _)| (id, to, ei));
    }

    let mut node_stack = vec![start_s];
    let mut edge_stack: Vec<usize> = Vec::new();
    let mut rev_sub: Vec<usize> = Vec::with_capacity(expected_len);

    while let Some(&u) = node_stack.last() {
        while cursor[u] < adj[u].len() && adj[u][cursor[u]].3 == 0 {
            cursor[u] += 1;
        }
        if cursor[u] < adj[u].len() {
            let entry = &mut adj[u][cursor[u]];
            let next = entry.1;
            let ei = entry.2;
            entry.3 -= 1;
            edge_stack.push(ei);
            node_stack.push(next);
        } else {
            node_stack.pop();
            if let Some(ei) = edge_stack.pop() {
                rev_sub.push(ei);
            }
        }
    }

    for &u in &touched_from {
        adj[u].clear();
        cursor[u] = 0;
    }

    rev_sub.reverse();
    rev_sub
}

fn verify_and_map_trail(
    auto: &ParikhAutomaton,
    full_edge_indices: Vec<usize>,
    target_len: usize,
    enforce_monotone_buckets: bool,
) -> ParikhTrailResult {
    if full_edge_indices.len() != target_len {
        return ParikhTrailResult::InvalidFlow(format!(
            "Hierholzer traversal consumed {} of {} edges",
            full_edge_indices.len(),
            target_len
        ));
    }

    let mut check_state = auto.initial_state;
    let mut prev_bucket: Option<usize> = None;
    let mut trail_ids = Vec::with_capacity(target_len);
    for ei in full_edge_indices {
        let edge = &auto.edges[ei];
        if edge.from != check_state {
            return ParikhTrailResult::InvalidFlow(format!(
                "reconstructed trail discontinuity at edge index {ei} (id {}): expected from={check_state}, got {}",
                edge.id, edge.from
            ));
        }
        if enforce_monotone_buckets
            && let Some(pb) = prev_bucket
            && edge.bucket > pb
        {
            return ParikhTrailResult::InvalidFlow(format!(
                "reconstructed trail violates monotone bucket order: bucket {pb} -> {}",
                edge.bucket
            ));
        }
        check_state = edge.to;
        prev_bucket = Some(edge.bucket);
        trail_ids.push(edge.id);
    }
    if !auto.accepting_states.contains(&check_state) {
        return ParikhTrailResult::InvalidFlow(format!(
            "reconstructed trail ended at non-accepting state {check_state}"
        ));
    }

    ParikhTrailResult::Exact(trail_ids)
}

/// Compute `(raw_sums_i128, clamped_sums_i64)` along a reconstructed sequence of
/// [`ParikhEdge::id`] values. Returns `None` if `auto.edges` contains duplicate
/// edge IDs or if any ID in `trail_edge_ids` is unknown in `auto`.
pub fn compute_trail_weights(
    auto: &ParikhAutomaton,
    trail_edge_ids: &[usize],
) -> Option<(Vec<i128>, Vec<i64>)> {
    let mut by_id: HashMap<usize, &ParikhEdge> = HashMap::with_capacity(auto.edges.len());
    for edge in &auto.edges {
        if by_id.insert(edge.id, edge).is_some() {
            return None;
        }
    }
    let mut raw = vec![0i128; auto.num_weight_dims];
    for &eid in trail_edge_ids {
        let edge = by_id.get(&eid)?;
        for (dim, slot) in raw.iter_mut().enumerate() {
            let w = edge.weights.get(dim).copied().unwrap_or(0);
            *slot = slot.saturating_add(i128::from(w));
        }
    }
    let clamped: Vec<i64> = raw
        .iter()
        .map(|&s| s.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64)
        .collect();
    Some((raw, clamped))
}

#[derive(Clone)]
enum StateRef {
    Const(usize),
    Var(String),
}

impl StateRef {
    fn smt(&self) -> String {
        match self {
            Self::Const(s) => s.to_string(),
            Self::Var(v) => v.clone(),
        }
    }

    fn eq_state(&self, s: usize) -> String {
        match self {
            Self::Const(c) => if *c == s { "true" } else { "false" }.to_string(),
            Self::Var(v) => format!("(= {v} {s})"),
        }
    }

    fn indicator(&self, s: usize, valid_accepting: Option<&[usize]>) -> String {
        match self {
            Self::Const(c) => if *c == s { "1" } else { "0" }.to_string(),
            Self::Var(v) => {
                if valid_accepting.is_some_and(|acc| acc.binary_search(&s).is_err()) {
                    "0".to_string()
                } else {
                    format!("(ite (= {v} {s}) 1 0)")
                }
            }
        }
    }
}

fn smt_not_expr(expr: &str) -> String {
    if expr == "true" {
        "false".to_string()
    } else if expr == "false" {
        "true".to_string()
    } else {
        format!("(not {expr})")
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_bucket_spanning_tree(
    em: &mut SmtEmitter,
    tag: &str,
    bi: usize,
    num_states: usize,
    non_empty: &str,
    root: &StateRef,
    active_verts: &[usize],
    b_in: &[Vec<usize>],
    b_out: &[Vec<usize>],
    edges: &[ParikhEdge],
    edge_active_expr: impl Fn(usize) -> String,
) {
    let mut b_dist: Vec<Option<String>> = vec![None; num_states];
    for &s in active_verts {
        let dv = em.declare_const(&format!("{tag}_bd{bi}_{s}"), "Int");
        em.assert(format!("(>= {dv} (- 1))"));
        em.assert(format!("(< {dv} {num_states})"));
        b_dist[s] = Some(dv);
    }

    for &s in active_verts {
        let Some(dv) = b_dist[s].as_ref() else {
            continue;
        };
        let is_root = root.eq_state(s);
        let not_root = smt_not_expr(&is_root);

        let mut incident: BTreeSet<usize> = BTreeSet::new();
        incident.extend(b_in[s].iter().copied());
        incident.extend(b_out[s].iter().copied());
        let act_terms: Vec<String> = incident.into_iter().map(&edge_active_expr).collect();
        let act_refs: Vec<&str> = act_terms.iter().map(String::as_str).collect();
        let active = smt_or_many(&act_refs);

        let root_prem = smt_and_many(&[non_empty, &is_root]);
        if root_prem != "false" {
            em.assert(format!("(=> {root_prem} (= {dv} 0))"));
        }

        let active_or_root = smt_or_many(&[&active, &is_root]);
        let keep_nonneg = smt_and_many(&[non_empty, &active_or_root]);
        em.assert(format!(
            "(=> {} (= {dv} (- 1)))",
            smt_not_expr(&keep_nonneg)
        ));

        let non_root_act = smt_and_many(&[non_empty, &active, &not_root]);
        if non_root_act != "false" {
            em.assert(format!("(=> {non_root_act} (>= {dv} 1))"));
            let mut parent_opts = Vec::new();
            for &ei in &b_in[s] {
                let u = edges[ei].from;
                if u == s {
                    continue;
                }
                let Some(du) = b_dist[u].as_ref() else {
                    continue;
                };
                let e_act = edge_active_expr(ei);
                if e_act == "false" {
                    continue;
                }
                parent_opts.push(format!("(and {e_act} (>= {du} 0) (= {dv} (+ {du} 1)))"));
            }
            let p_refs: Vec<&str> = parent_opts.iter().map(String::as_str).collect();
            em.assert(format!("(=> {non_root_act} {})", smt_or_many(&p_refs)));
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

fn build_edge_ite(entry_var: &str, eids: &[usize], value_of: impl Fn(usize) -> u64) -> String {
    let Some((&last, init)) = eids.split_last() else {
        return "0".to_string();
    };
    let mut acc = value_of(last).to_string();
    for &ei in init.iter().rev() {
        let val = value_of(ei).to_string();
        if val != acc {
            acc = format!("(ite (= {entry_var} {ei}) {val} {acc})");
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconstruct_honors_smt_bucket_entry_var_and_rejects_invalid_entries() {
        // S24 counterexample: 1 state, b0=[0,10], b1=[100,100], e0(b1,min=0),
        // e1(b0,min=0), e2(b0,min=100). With entry_v[0] = 2, trail must be [0, 2, 1].
        let auto = ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: vec![
                BucketAgeRange {
                    min_age: 0,
                    max_age: 10,
                },
                BucketAgeRange {
                    min_age: 100,
                    max_age: 100,
                },
            ],
            num_weight_dims: 0,
            edges: vec![
                ParikhEdge {
                    id: 0,
                    from: 0,
                    to: 0,
                    bucket: 1,
                    letter_id: 0,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
                ParikhEdge {
                    id: 1,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 1,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
                ParikhEdge {
                    id: 2,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 2,
                    weights: Vec::new(),
                    min_step_delay: 100,
                    max_step_delay: None,
                },
            ],
        };

        let mut em = SmtEmitter::new(1);
        let meta = encode_parikh_image(&auto, ClockDiscipline::Nondecreasing, 16, &mut em, "s24");
        assert_eq!(meta.bucket_entry_vars.len(), 2);
        let b0_entry = meta.bucket_entry_vars[0]
            .as_ref()
            .expect("custom-delay bucket 0 must expose entry var");
        assert!(em.value_queries.contains(b0_entry));
        assert!(meta.bucket_entry_vars[1].is_none());

        assert_eq!(
            reconstruct_eulerian_trail(&auto, &[1, 1, 1], 16),
            ParikhTrailResult::Exact(vec![0, 1, 2])
        );
        assert_eq!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1, 1],
                &[Some(2), None],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::Exact(vec![0, 2, 1])
        );
        assert_eq!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1, 2],
                &[Some(2), None],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::Exact(vec![0, 2, 1, 2])
        );

        // Wrong bucket, zero flow, and out-of-range entry indices are rejected.
        assert!(matches!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1, 1],
                &[Some(0), None],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::InvalidFlow(_)
        ));
        assert!(matches!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1, 0],
                &[Some(2), None],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::InvalidFlow(_)
        ));
        assert!(matches!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1, 1],
                &[Some(99), None],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::InvalidFlow(_)
        ));

        // Disconnected residual flow after removing `entry_v` (`0 -> 1` before loop `0 -> 0`).
        let split_auto = ParikhAutomaton {
            num_states: 2,
            initial_state: 0,
            accepting_states: vec![1],
            buckets: vec![BucketAgeRange {
                min_age: 0,
                max_age: 10,
            }],
            num_weight_dims: 0,
            edges: vec![
                ParikhEdge {
                    id: 0,
                    from: 0,
                    to: 1,
                    bucket: 0,
                    letter_id: 0,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
                ParikhEdge {
                    id: 1,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 1,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
            ],
        };
        assert!(matches!(
            reconstruct_eulerian_trail_with_options(
                &split_auto,
                &[1, 1],
                &[Some(0)],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::InvalidFlow(_)
        ));
        assert_eq!(
            reconstruct_eulerian_trail_with_options(
                &split_auto,
                &[1, 1],
                &[Some(1)],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::Exact(vec![1, 0])
        );
    }

    #[test]
    fn parikh_rejects_arrival_clock_cleanly() {
        let auto = ParikhAutomaton {
            num_states: 4,
            initial_state: 0,
            accepting_states: vec![2],
            buckets: vec![
                BucketAgeRange {
                    min_age: 0,
                    max_age: 10,
                },
                BucketAgeRange {
                    min_age: 11,
                    max_age: 60,
                },
            ],
            num_weight_dims: 0,
            edges: vec![
                ParikhEdge {
                    id: 0,
                    from: 0,
                    to: 1,
                    bucket: 0,
                    letter_id: 0,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
                ParikhEdge {
                    id: 1,
                    from: 1,
                    to: 2,
                    bucket: 1,
                    letter_id: 1,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
            ],
        };

        assert!(validate_parikh_automaton(&auto, ClockDiscipline::Arrival).is_err());

        let mut em_try = SmtEmitter::new(1);
        assert!(
            try_encode_parikh_image(&auto, ClockDiscipline::Arrival, 16, &mut em_try, "arr")
                .is_err()
        );

        let mut em = SmtEmitter::new(2);
        let meta = encode_parikh_image(&auto, ClockDiscipline::Arrival, 16, &mut em, "arr");
        assert_eq!(meta.bucket_entry_vars, vec![None, None]);
        assert!(
            !em.unsupported_reasons.is_empty(),
            "encode_parikh_image must record unsupported reason for Arrival"
        );
        assert!(em.lines.iter().any(|l| l == "(assert false)"));

        assert!(matches!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1],
                &[],
                ClockDiscipline::Nondecreasing,
                16,
            ),
            ParikhTrailResult::InvalidFlow(_)
        ));
        assert!(matches!(
            reconstruct_eulerian_trail_with_options(
                &auto,
                &[1, 1],
                &[],
                ClockDiscipline::Arrival,
                16,
            ),
            ParikhTrailResult::InvalidFlow(_)
        ));
    }

    #[test]
    fn encode_emits_single_event_bucket_ts_equality_without_max_step_delay() {
        let auto = ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: vec![BucketAgeRange {
                min_age: 0,
                max_age: 60,
            }],
            num_weight_dims: 0,
            edges: vec![ParikhEdge {
                id: 0,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 0,
                weights: Vec::new(),
                min_step_delay: 0,
                max_step_delay: None,
            }],
        };

        let mut em = SmtEmitter::new(3);
        let meta = encode_parikh_image(&auto, ClockDiscipline::Nondecreasing, 8, &mut em, "s35");
        let expected = format!(
            "(assert (=> (= {} 1) (= {} {})))",
            meta.edge_flow_vars[0], meta.bucket_first_ts[0], meta.bucket_last_ts[0]
        );
        assert!(
            em.lines.contains(&expected),
            "missing unconditional 1-event bucket equality `{expected}`"
        );
    }

    #[test]
    fn compute_trail_weights_rejects_duplicate_and_unknown_edge_ids() {
        let ok_auto = ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: vec![BucketAgeRange {
                min_age: 0,
                max_age: 10,
            }],
            num_weight_dims: 2,
            edges: vec![
                ParikhEdge {
                    id: 10,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 0,
                    weights: vec![5, -3],
                    min_step_delay: 0,
                    max_step_delay: None,
                },
                ParikhEdge {
                    id: 20,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 1,
                    weights: vec![-2, 4],
                    min_step_delay: 0,
                    max_step_delay: None,
                },
            ],
        };
        assert_eq!(
            compute_trail_weights(&ok_auto, &[10, 20, 10]),
            Some((vec![8i128, -2i128], vec![8i64, -2i64]))
        );
        assert_eq!(compute_trail_weights(&ok_auto, &[10, 99]), None);

        let mut dup_auto = ok_auto;
        dup_auto.edges[1].id = 10;
        assert_eq!(compute_trail_weights(&dup_auto, &[10]), None);
    }

    #[test]
    fn parikh_1_first_event_allowed_with_strict_ticks_zero_max_delay() {
        let single_bucket = ParikhAutomaton {
            num_states: 2,
            initial_state: 0,
            accepting_states: vec![1],
            buckets: vec![BucketAgeRange {
                min_age: 0,
                max_age: 60,
            }],
            num_weight_dims: 0,
            edges: vec![ParikhEdge {
                id: 0,
                from: 0,
                to: 1,
                bucket: 0,
                letter_id: 0,
                weights: Vec::new(),
                min_step_delay: 0,
                max_step_delay: Some(0),
            }],
        };
        let mut em = SmtEmitter::new(77);
        let meta = try_encode_parikh_image(
            &single_bucket,
            ClockDiscipline::StrictTicks,
            8,
            &mut em,
            "p1",
        )
        .expect("StrictTicks single-bucket encoding must succeed");
        assert!(em.unsupported_reasons.is_empty());
        let f0 = &meta.edge_flow_vars[0];
        let bent0 = meta.bucket_entry_vars[0]
            .as_ref()
            .expect("custom-delay bucket must expose entry var");
        assert!(
            !em.lines
                .iter()
                .any(|l| l == &format!("(assert (= {f0} 0))")),
            "first historical event must not be unconditionally forced to zero"
        );
        assert!(
            em.lines
                .iter()
                .any(|l| l == &format!("(assert (<= {f0} (ite (= {bent0} 0) 1 0)))")),
            "expected global-first-event bound for f0; lines={:?}",
            em.lines
        );

        // With an older bucket present, `e0` in bucket 0 is only allowed when older bucket 1 is empty.
        let two_bucket = ParikhAutomaton {
            num_states: 2,
            initial_state: 0,
            accepting_states: vec![1],
            buckets: vec![
                BucketAgeRange {
                    min_age: 0,
                    max_age: 10,
                },
                BucketAgeRange {
                    min_age: 11,
                    max_age: 60,
                },
            ],
            num_weight_dims: 0,
            edges: vec![
                ParikhEdge {
                    id: 0,
                    from: 0,
                    to: 1,
                    bucket: 0,
                    letter_id: 0,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: Some(0),
                },
                ParikhEdge {
                    id: 1,
                    from: 0,
                    to: 0,
                    bucket: 1,
                    letter_id: 1,
                    weights: Vec::new(),
                    min_step_delay: 0,
                    max_step_delay: None,
                },
            ],
        };
        let mut em2 = SmtEmitter::new(78);
        let meta2 = try_encode_parikh_image(
            &two_bucket,
            ClockDiscipline::StrictTicks,
            8,
            &mut em2,
            "p1b",
        )
        .expect("two-bucket encoding must succeed");
        let f0_b = &meta2.edge_flow_vars[0];
        let f1_b = &meta2.edge_flow_vars[1];
        let bent0_b = meta2.bucket_entry_vars[0]
            .as_ref()
            .expect("bucket 0 entry var");
        assert!(
            em2.lines.iter().any(|l| {
                l == &format!("(assert (<= {f0_b} (ite (and (= {f1_b} 0) (= {bent0_b} 0)) 1 0)))")
            }),
            "expected two-bucket global-first-event bound for f0_b; lines={:?}",
            em2.lines
        );
    }

    #[test]
    fn parikh_2_rejects_misordered_overlapping_and_inverted_buckets() {
        let mk_auto = |buckets: Vec<BucketAgeRange>| ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets,
            num_weight_dims: 0,
            edges: Vec::new(),
        };

        let reversed = mk_auto(vec![
            BucketAgeRange {
                min_age: 11,
                max_age: 60,
            },
            BucketAgeRange {
                min_age: 0,
                max_age: 10,
            },
        ]);
        let overlapping = mk_auto(vec![
            BucketAgeRange {
                min_age: 0,
                max_age: 10,
            },
            BucketAgeRange {
                min_age: 10,
                max_age: 60,
            },
        ]);
        let inverted = mk_auto(vec![BucketAgeRange {
            min_age: 20,
            max_age: 10,
        }]);

        for bad in [&reversed, &overlapping, &inverted] {
            assert!(validate_parikh_automaton(bad, ClockDiscipline::Nondecreasing).is_err());
            let mut em = SmtEmitter::new(79);
            assert!(
                try_encode_parikh_image(bad, ClockDiscipline::Nondecreasing, 8, &mut em, "bad")
                    .is_err()
            );
            assert!(matches!(
                reconstruct_eulerian_trail(bad, &[], 8),
                ParikhTrailResult::InvalidFlow(_)
            ));
        }

        let mut em_wrap = SmtEmitter::new(80);
        let _ = encode_parikh_image(
            &reversed,
            ClockDiscipline::Nondecreasing,
            8,
            &mut em_wrap,
            "rev",
        );
        assert!(!em_wrap.unsupported_reasons.is_empty());
        assert!(em_wrap.lines.iter().any(|l| l == "(assert false)"));
    }

    #[test]
    fn r2_09_stratify_by_buckets_rejects_usize_overflow() {
        let buckets = [
            BucketAgeRange {
                min_age: 0,
                max_age: 0,
            },
            BucketAgeRange {
                min_age: 1,
                max_age: 1,
            },
        ];
        let err = stratify_by_buckets(usize::MAX / 2 + 1, 0, &[], &buckets, 0, &[])
            .expect_err("bucket product overflow must return Err");
        assert!(err.contains("overflows usize"), "unexpected err: {err}");

        let ok = stratify_by_buckets(3, 0, &[1], &buckets, 0, &[])
            .expect("small bucket product must succeed");
        assert_eq!(ok.num_states, 6);
        assert_eq!(ok.initial_state, 1);
        assert_eq!(ok.accepting_states, vec![2, 3]);
    }

    #[test]
    fn r2_12_rejects_duplicate_parikh_edge_ids_consistently() {
        let auto = ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: vec![BucketAgeRange {
                min_age: 0,
                max_age: 10,
            }],
            num_weight_dims: 1,
            edges: vec![
                ParikhEdge {
                    id: 7,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 0,
                    weights: vec![1],
                    min_step_delay: 0,
                    max_step_delay: None,
                },
                ParikhEdge {
                    id: 7,
                    from: 0,
                    to: 0,
                    bucket: 0,
                    letter_id: 1,
                    weights: vec![-1],
                    min_step_delay: 0,
                    max_step_delay: None,
                },
            ],
        };

        let err = validate_parikh_automaton(&auto, ClockDiscipline::Nondecreasing)
            .expect_err("duplicate edge id must be rejected");
        assert!(err.contains("duplicate parikh edge id 7"), "got: {err}");

        let mut em_try = SmtEmitter::new(81);
        assert!(
            try_encode_parikh_image(
                &auto,
                ClockDiscipline::Nondecreasing,
                1,
                &mut em_try,
                "r212"
            )
            .is_err()
        );

        let mut em = SmtEmitter::new(82);
        let _ = encode_parikh_image(&auto, ClockDiscipline::Nondecreasing, 1, &mut em, "r212w");
        assert!(
            em.unsupported_reasons
                .iter()
                .any(|r| r.contains("duplicate parikh edge id 7")),
            "reasons={:?}",
            em.unsupported_reasons
        );
        assert!(em.lines.iter().any(|l| l == "(assert false)"));

        for flows in [&[1u128, 0][..], &[0, 1][..], &[0, 0][..]] {
            match reconstruct_eulerian_trail(&auto, flows, 1) {
                ParikhTrailResult::InvalidFlow(msg) => {
                    assert!(msg.contains("duplicate parikh edge id 7"), "got: {msg}");
                }
                other => panic!("expected InvalidFlow for duplicate edge id, got {other:?}"),
            }
        }
        assert_eq!(compute_trail_weights(&auto, &[7]), None);
    }

    #[test]
    fn r2_13_validates_flow_before_overflow_and_distinguishes_unrepresentable() {
        let bucket = vec![BucketAgeRange {
            min_age: 0,
            max_age: 10,
        }];
        let mk_edge = |id: usize, from: usize, to: usize| ParikhEdge {
            id,
            from,
            to,
            bucket: 0,
            letter_id: id,
            weights: Vec::new(),
            min_step_delay: 0,
            max_step_delay: None,
        };

        // Professor R2-13 fixture: unreachable state 1 carries flows summing to u128::MAX + 1.
        let unreachable_auto = ParikhAutomaton {
            num_states: 2,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: bucket.clone(),
            num_weight_dims: 0,
            edges: vec![mk_edge(0, 1, 1), mk_edge(1, 1, 1)],
        };
        assert!(matches!(
            reconstruct_eulerian_trail(&unreachable_auto, &[u128::MAX, 1], 16),
            ParikhTrailResult::InvalidFlow(_)
        ));

        // Disconnected component when initial state also has positive flow (caught by BFS).
        let disconnected_auto = ParikhAutomaton {
            num_states: 2,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: bucket.clone(),
            num_weight_dims: 0,
            edges: vec![mk_edge(0, 1, 1), mk_edge(1, 1, 1), mk_edge(2, 0, 0)],
        };
        assert!(matches!(
            reconstruct_eulerian_trail(&disconnected_auto, &[u128::MAX, 1, 1], 16),
            ParikhTrailResult::InvalidFlow(_)
        ));

        // Connected Eulerian-balanced flow exceeding u128::MAX ending at a non-accepting state.
        let non_accepting_auto = ParikhAutomaton {
            num_states: 2,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: bucket.clone(),
            num_weight_dims: 0,
            edges: vec![mk_edge(0, 0, 0), mk_edge(1, 0, 1)],
        };
        assert!(matches!(
            reconstruct_eulerian_trail(&non_accepting_auto, &[u128::MAX, 1], 16),
            ParikhTrailResult::InvalidFlow(_)
        ));

        // Valid connected accepting flow whose exact total is u128::MAX + 1.
        let valid_auto = ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: bucket,
            num_weight_dims: 0,
            edges: vec![mk_edge(0, 0, 0), mk_edge(1, 0, 0)],
        };
        assert!(matches!(
            reconstruct_eulerian_trail(&valid_auto, &[u128::MAX, 1], 16),
            ParikhTrailResult::UnrepresentableFlow(_)
        ));
        assert_eq!(
            reconstruct_eulerian_trail(&valid_auto, &[u128::MAX - 1, 1], 16),
            ParikhTrailResult::OverBudget {
                total_events: u128::MAX
            }
        );
    }
}
