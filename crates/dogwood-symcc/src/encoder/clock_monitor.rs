//! Deterministic single-anchor clock monitor IR, exact integer Difference Bound
//! Matrix (`IntDbm`) zone reachability with expired-clock finite-quotient
//! promotion, exact guarded macro-step loop acceleration (`T_accel`), and
//! small-constant `b`-recency / `b`-LRU monitors for unbounded past `MTL[0, W]`.
//!
//! State width grows strictly as `O(m log H)` bits (one clock per `formerly` /
//! `since` anchor, one shared predecessor clock per visible stream, and at most
//! `b + 1` slot clocks per nested small-threshold counter / non-negative sum /
//! LRU distinct register), never allocating `0..H` per-second age bits.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, BinderSlot, CmpOp, Condition, ConditionKind, Predicate,
    Term as TemporalTerm, Type as TemporalType,
};
use dogwood_language::{EventPin, EventPinRoot};
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::bundle::ExecutableTemporalLeaf;
use crate::config::{AnalysisConfig, ClockDiscipline, EngineMode, MirrorMode};
use crate::encoder::{EventSigInfo, EventUniverse, TemporalSort, parse_decimal_scaled};
use crate::tier::{concrete_window_u64, match_let_bind, strip_formerly_tp};

/// Maximum supported small-constant threshold `b` for nested `b`-recency
/// counters, truncated non-negative sums, and `b`-LRU distinct registers.
pub const MAX_NESTED_THRESHOLD_B: usize = 8;

/// Conservative cap on the compiled observational event alphabet size.
pub const MAX_COMPILED_ALPHABET: usize = 1024;

/// Maximum AST node count when eagerly substituting `let`-bound terms.
const MAX_LET_TERM_NODES: usize = 256;

/// Maximum span between any two valid `i64` timestamps (`i64::MAX - i64::MIN`).
const MAX_TIMESTAMP_SPAN: u128 = u64::MAX as u128;

// ---------------------------------------------------------------------------
// Rejection & Error Types
// ---------------------------------------------------------------------------

/// Reasons a policy condition set or builder invocation cannot be lowered into
/// a deterministic monotone clock monitor.
#[derive(Debug, Clone, PartialEq, Eq, Error, Serialize, Deserialize)]
pub enum ClockMonitorReject {
    #[error("out-of-order Arrival clock discipline is unsupported by single-anchor monitors")]
    OutOfOrderClock,

    #[error("unsupported visible stream count {0}; expected 1 or 2")]
    UnsupportedStreamCount(usize),

    #[error("stream index {stream} out of bounds for {num_streams} stream(s)")]
    InvalidStreamIndex { stream: usize, num_streams: usize },

    #[error("node index {node} out of bounds (current node count: {num_nodes})")]
    InvalidNodeRef { node: usize, num_nodes: usize },

    #[error("Global engine mode with partition keys requires MirrorMode::Strict for localization")]
    GlobalRelativizationRequiresStrictMirror,

    #[error("Global engine mode with partition keys must supply nonrelativized temporal leaves")]
    RelativizedLeafInGlobalPartitionedMode,

    #[error("temporal operator window is not a concrete positive interval")]
    NonConcreteOrInvalidWindow,

    #[error("nested aggregate threshold {threshold} exceeds maximum supported b = {max}")]
    ThresholdExceedsLimit { threshold: i64, max: usize },

    #[error("sum_within variable `{var}` is not statically proven non-negative")]
    SignedOrUnboundedSum { var: String },

    #[error("dynamic (non-constant) aggregate comparison threshold is unsupported")]
    DynamicThreshold,

    #[error("field `{field}` couples multiple parameters or mixes parameter and literal equality")]
    SharedParameterCoupling { field: String },

    #[error("unsupported existential quantifier outside let-bind macro form")]
    UnsupportedQuantifier,

    #[error("unsupported aggregate form for clock monitor lowering")]
    UnsupportedAggregate,

    #[error("conflicting or overlapping LRU distinct key constraints on `{field}`")]
    UnsupportedSharedLruKeys { field: String },

    #[error("unsupported comparison expression in temporal condition")]
    UnsupportedComparison,

    #[error("unsupported timepoint (tp) expression outside standard macros")]
    UnsupportedTimepointComparison,

    #[error("unexpanded macro call, sigil reference, or refinement in temporal AST")]
    UnexpandedMacroAst,

    #[error("unsupported dynamic or cross-event constraint: {detail}")]
    DynamicOrUnsupportedConstraint { detail: String },

    #[error("compiled event alphabet size {estimated} exceeds limit {max}")]
    AlphabetTooLarge { estimated: usize, max: usize },
}

// ---------------------------------------------------------------------------
// Deterministic Single-Anchor Clock Monitor IR
// ---------------------------------------------------------------------------

/// Comparison operator for small-constant threshold tests on recency / LRU
/// monitors.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThresholdOp {
    Ge,
    Gt,
    Le,
    Lt,
    Eq,
    Ne,
}

impl ThresholdOp {
    /// Convert a Dogwood `CmpOp` into a `ThresholdOp`.
    pub fn from_cmp_op(op: CmpOp) -> Self {
        match op {
            CmpOp::Ge => Self::Ge,
            CmpOp::Gt => Self::Gt,
            CmpOp::Le => Self::Le,
            CmpOp::Lt => Self::Lt,
            CmpOp::Eq => Self::Eq,
            CmpOp::NotEq => Self::Ne,
        }
    }

    /// Flip operand order (`lhs op rhs` <=> `rhs op.flip() lhs`).
    pub fn flip(self) -> Self {
        match self {
            Self::Ge => Self::Le,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
            Self::Lt => Self::Gt,
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
        }
    }

    /// Exact number of recency / LRU slot clocks required to evaluate
    /// `count <op> threshold` over non-negative integer counts.
    ///
    /// - `>=` / `<` require `threshold` slots (`0` when `threshold == 0`).
    /// - `>` / `<=` / `==` / `!=` require `threshold + 1` slots.
    pub fn required_slots(self, threshold: usize) -> usize {
        match self {
            Self::Ge | Self::Lt => threshold,
            Self::Gt | Self::Le | Self::Eq | Self::Ne => threshold.saturating_add(1),
        }
    }

    /// Evaluate `value <op> threshold`.
    pub fn eval_u128(self, value: u128, threshold: u128) -> bool {
        match self {
            Self::Ge => value >= threshold,
            Self::Gt => value > threshold,
            Self::Le => value <= threshold,
            Self::Lt => value < threshold,
            Self::Eq => value == threshold,
            Self::Ne => value != threshold,
        }
    }

    /// Evaluate `value <op> threshold` for `usize` truncated counts.
    pub fn eval(self, value: usize, threshold: usize) -> bool {
        self.eval_u128(value as u128, threshold as u128)
    }

    /// Evaluate `value <op> threshold` over signed `i128` integers.
    fn eval_i128(self, value: i128, threshold: i128) -> bool {
        match self {
            Self::Ge => value >= threshold,
            Self::Gt => value > threshold,
            Self::Le => value <= threshold,
            Self::Lt => value < threshold,
            Self::Eq => value == threshold,
            Self::Ne => value != threshold,
        }
    }
}

/// Logical role of an allocated monitor clock.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ClockRole {
    Formerly,
    Since,
    StreamPrevious,
    RecencySlot,
    LruSlot,
}

/// Metadata for a single logical clock in [`ClockMonitorProgram`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ClockMeta {
    pub stream: usize,
    pub role: ClockRole,
    /// `Some(w)` for finite closed window `[0, w]`; `None` for unbounded
    /// `window == u64::MAX` (never expires, requires no DBM coordinate).
    pub max_finite_window: Option<u64>,
    /// 0-based coordinate inside [`IntDbm`] if `max_finite_window.is_some()`.
    pub dbm_index: Option<usize>,
}

/// Metadata for one `b`-LRU distinct-key register table.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LruRegisterMeta {
    pub stream: usize,
    pub window: u64,
    pub k_slots: usize,
    /// Number of fixed named keys `0..key_id_count` tracked by equality tag.
    pub key_id_count: usize,
    /// When `true`, an unbounded pool of anonymous fresh IDs exists beyond
    /// `0..key_id_count`. When `false`, the key domain has exact size
    /// `key_id_count` (e.g., `Bool` or finite Cedar enum entities).
    pub infinite_domain: bool,
    pub slot_clocks: Vec<usize>,
    /// Optional `(sig_id, field_path)` of the counted key field for witness materialization.
    #[serde(default)]
    pub key_field: Option<(usize, Vec<String>)>,
}

/// Topologically ordered deterministic past-MTL monitor node.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MonitorNode {
    Const(bool),
    Atom {
        atom_id: usize,
    },
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Formerly {
        stream: usize,
        window: u64,
        body: usize,
        clock_idx: usize,
    },
    Since {
        stream: usize,
        window: u64,
        left: usize,
        right: usize,
        clock_idx: usize,
    },
    Previous {
        stream: usize,
        window: u64,
        body: usize,
        prev_bit_idx: usize,
    },
    RecencyCount {
        stream: usize,
        window: u64,
        body: usize,
        op: ThresholdOp,
        threshold: usize,
        slot_clocks: Vec<usize>,
    },
    RecencyNonNegSum {
        stream: usize,
        window: u64,
        body: usize,
        op: ThresholdOp,
        threshold: usize,
        weight_atom_id: usize,
        slot_clocks: Vec<usize>,
    },
    LruDistinct {
        stream: usize,
        window: u64,
        body: usize,
        key_id_count: usize,
        op: ThresholdOp,
        threshold: usize,
        slot_clocks: Vec<usize>,
        reg_idx: usize,
    },
}

/// Observational single-event letter in the monitor's finite input alphabet.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MonitorLetter {
    pub id: usize,
    pub label: String,
    pub sig_id: Option<usize>,
    /// Truth values of single-event atomic predicates indexed by `atom_id`.
    pub atoms: Vec<bool>,
    /// Non-negative truncated weights indexed by `weight_atom_id`.
    pub weights: Vec<u64>,
    /// Realizable visibility bitmasks (`bit s == 1` iff stream `s` ingests and
    /// matches partition key for this event; `0` denotes a background
    /// foreign-key event that advances time without updating any stream).
    pub allowed_vis_masks: Vec<u8>,
    pub can_be_history: bool,
    pub can_be_terminal: bool,
}

impl MonitorLetter {
    /// Construct a letter usable as both a history event and a terminal event.
    pub fn new(
        id: usize,
        label: impl Into<String>,
        atoms: Vec<bool>,
        allowed_vis_masks: Vec<u8>,
    ) -> Self {
        Self {
            id,
            label: label.into(),
            sig_id: None,
            atoms,
            weights: Vec::new(),
            allowed_vis_masks,
            can_be_history: true,
            can_be_terminal: true,
        }
    }

    /// Attach non-negative truncated weights for `RecencyNonNegSum` nodes.
    pub fn with_weights(mut self, weights: Vec<u64>) -> Self {
        self.weights = weights;
        self
    }

    /// Configure whether the letter may appear in history and/or terminal position.
    pub fn with_role(mut self, can_be_history: bool, can_be_terminal: bool) -> Self {
        self.can_be_history = can_be_history;
        self.can_be_terminal = can_be_terminal;
        self
    }

    /// Read atomic predicate `atom_id` (`false` if out of range).
    pub fn atom_val(&self, atom_id: usize) -> bool {
        self.atoms.get(atom_id).copied().unwrap_or(false)
    }

    /// Read non-negative weight atom `weight_atom_id` (`0` if out of range).
    pub fn weight_val(&self, weight_atom_id: usize) -> u64 {
        self.weights.get(weight_atom_id).copied().unwrap_or(0)
    }
}

/// Structural size and `O(m log H)` bit-width statistics for a monitor program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MonitorStats {
    pub num_nodes: usize,
    pub num_clocks: usize,
    pub num_bool_bits: usize,
    pub max_window_secs: u64,
    pub estimated_state_bits: usize,
    pub has_recency_counters: bool,
    pub has_lru_registers: bool,
}

/// Complete deterministic single-anchor clock monitor program for 1 or 2
/// visible streams under a monotone clock discipline.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClockMonitorProgram {
    pub num_streams: usize,
    pub clock_discipline: ClockDiscipline,
    pub nodes: Vec<MonitorNode>,
    pub clocks: Vec<ClockMeta>,
    /// Shared predecessor clock index per stream (allocated iff the stream has
    /// at least one `Previous` node).
    pub stream_prev_clock: Vec<Option<usize>>,
    pub num_prev_bits: usize,
    pub lru_registers: Vec<LruRegisterMeta>,
    pub num_atoms: usize,
    pub num_weight_atoms: usize,
    /// Optional registered leaf mapping: per stream, `leaf_id -> node_idx`.
    pub leaf_nodes: Vec<BTreeMap<String, usize>>,
    /// Associated input alphabet used by [`eval_monitor_on_concrete_trace`].
    pub alphabet: Vec<MonitorLetter>,
    /// Number of finite-window DBM clock coordinates.
    num_dbm_clocks: usize,
    /// Parallel to `nodes`: ordinal into `MonitorControlState::recency_lens`
    /// for `RecencyCount` and `RecencyNonNegSum` nodes.
    recency_node_map: Vec<Option<usize>>,
    num_recency_nodes: usize,
    /// Parallel to `nodes`: `true` if some node belonging to a different
    /// stream reads this node.
    node_cross_stream_used: Vec<bool>,
}

impl ClockMonitorProgram {
    /// Minimum discrete integer delay between consecutive raw events.
    pub fn min_step_delay(&self) -> i128 {
        match self.clock_discipline {
            ClockDiscipline::Nondecreasing => 0,
            ClockDiscipline::StrictTicks => 1,
            ClockDiscipline::Arrival => 0,
        }
    }

    /// Number of finite-window coordinates in each [`IntDbm`].
    pub fn num_dbm_clocks(&self) -> usize {
        self.num_dbm_clocks
    }

    /// Per-DBM-clock expiration cap `Some(W_c + 1)` (ordered by `dbm_index`).
    pub fn dbm_caps(&self) -> Vec<Option<i128>> {
        let mut caps = vec![None; self.num_dbm_clocks];
        for meta in &self.clocks {
            if let (Some(idx), Some(w)) = (meta.dbm_index, meta.max_finite_window) {
                caps[idx] = Some(i128::from(w) + 1);
            }
        }
        caps
    }

    /// Look up a letter by `letter_id` in the supplied slice.
    fn lookup_letter(alphabet: &[MonitorLetter], letter_id: usize) -> Option<&MonitorLetter> {
        if let Some(letter) = alphabet.get(letter_id)
            && letter.id == letter_id
        {
            return Some(letter);
        }
        alphabet.iter().find(|letter| letter.id == letter_id)
    }

    /// Compute structural statistics with `estimated_state_bits =
    /// num_bool_bits + sum_c ceil_log2(max_bound[c] + 2)`.
    pub fn stats(&self) -> MonitorStats {
        let mut max_window_secs = 0u64;
        let mut num_bool_bits = 0usize;
        let mut has_recency_counters = false;
        let mut has_lru_registers = false;

        for node in &self.nodes {
            match node {
                MonitorNode::Formerly { window, .. } | MonitorNode::Since { window, .. } => {
                    max_window_secs = max_window_secs.max(*window);
                    num_bool_bits = num_bool_bits.saturating_add(1);
                }
                MonitorNode::Previous { window, .. } => {
                    max_window_secs = max_window_secs.max(*window);
                    num_bool_bits = num_bool_bits.saturating_add(1);
                }
                MonitorNode::RecencyCount {
                    window,
                    slot_clocks,
                    ..
                }
                | MonitorNode::RecencyNonNegSum {
                    window,
                    slot_clocks,
                    ..
                } => {
                    has_recency_counters = true;
                    max_window_secs = max_window_secs.max(*window);
                    num_bool_bits =
                        num_bool_bits.saturating_add(ceil_log2_u128(slot_clocks.len() as u128 + 1));
                }
                MonitorNode::LruDistinct {
                    window,
                    key_id_count,
                    slot_clocks,
                    ..
                } => {
                    has_lru_registers = true;
                    max_window_secs = max_window_secs.max(*window);
                    let len_bits = ceil_log2_u128(slot_clocks.len() as u128 + 1);
                    let tag_bits = slot_clocks
                        .len()
                        .saturating_mul(ceil_log2_u128(*key_id_count as u128 + 1));
                    num_bool_bits = num_bool_bits
                        .saturating_add(len_bits)
                        .saturating_add(tag_bits);
                }
                MonitorNode::Const(_)
                | MonitorNode::Atom { .. }
                | MonitorNode::Not(_)
                | MonitorNode::And(_, _)
                | MonitorNode::Or(_, _) => {}
            }
        }

        for &clk_idx in self.stream_prev_clock.iter().flatten() {
            // `has_prev[stream]` bit.
            num_bool_bits = num_bool_bits.saturating_add(1);
            if self
                .clocks
                .get(clk_idx)
                .is_some_and(|m| m.max_finite_window.is_some())
            {
                // `prev_clock_active[stream]` bit.
                num_bool_bits = num_bool_bits.saturating_add(1);
            }
        }

        let mut clock_bits = 0usize;
        for meta in &self.clocks {
            if let Some(bound) = meta.max_finite_window {
                clock_bits = clock_bits.saturating_add(ceil_log2_u128(u128::from(bound) + 2));
            }
        }

        MonitorStats {
            num_nodes: self.nodes.len(),
            num_clocks: self.clocks.len(),
            num_bool_bits,
            max_window_secs,
            estimated_state_bits: num_bool_bits.saturating_add(clock_bits),
            has_recency_counters,
            has_lru_registers,
        }
    }

    /// Assign dense DBM indices and precompute helper lookup tables.
    fn finalize(&mut self) {
        let mut next_dbm = 0usize;
        for meta in &mut self.clocks {
            if meta.max_finite_window.is_some() {
                meta.dbm_index = Some(next_dbm);
                next_dbm += 1;
            } else {
                meta.dbm_index = None;
            }
        }
        self.num_dbm_clocks = next_dbm;

        let mut recency_map = vec![None; self.nodes.len()];
        let mut next_rec = 0usize;
        for (idx, node) in self.nodes.iter().enumerate() {
            if matches!(
                node,
                MonitorNode::RecencyCount { .. } | MonitorNode::RecencyNonNegSum { .. }
            ) {
                recency_map[idx] = Some(next_rec);
                next_rec += 1;
            }
        }
        self.recency_node_map = recency_map;
        self.num_recency_nodes = next_rec;

        // Track which streams consume each node (bit `s` in mask).
        let mut consumer_mask = vec![0u8; self.nodes.len()];
        for idx in (0..self.nodes.len()).rev() {
            let inherited = consumer_mask[idx];
            match &self.nodes[idx] {
                MonitorNode::Const(_) | MonitorNode::Atom { .. } => {}
                MonitorNode::Not(a) => {
                    if let Some(m) = consumer_mask.get_mut(*a) {
                        *m |= inherited;
                    }
                }
                MonitorNode::And(a, b) | MonitorNode::Or(a, b) => {
                    if let Some(m) = consumer_mask.get_mut(*a) {
                        *m |= inherited;
                    }
                    if let Some(m) = consumer_mask.get_mut(*b) {
                        *m |= inherited;
                    }
                }
                MonitorNode::Formerly { stream, body, .. }
                | MonitorNode::Previous { stream, body, .. }
                | MonitorNode::RecencyCount { stream, body, .. }
                | MonitorNode::RecencyNonNegSum { stream, body, .. }
                | MonitorNode::LruDistinct { stream, body, .. } => {
                    if let Some(m) = consumer_mask.get_mut(*body) {
                        *m |= 1u8 << (*stream as u8);
                    }
                }
                MonitorNode::Since {
                    stream,
                    left,
                    right,
                    ..
                } => {
                    let bit = 1u8 << (*stream as u8);
                    if let Some(m) = consumer_mask.get_mut(*left) {
                        *m |= bit;
                    }
                    if let Some(m) = consumer_mask.get_mut(*right) {
                        *m |= bit;
                    }
                }
            }
        }

        let mut cross = vec![false; self.nodes.len()];
        for (idx, node) in self.nodes.iter().enumerate() {
            if let MonitorNode::Previous { stream, .. } = node {
                let own_bit = 1u8 << (*stream as u8);
                cross[idx] = (consumer_mask[idx] & !own_bit) != 0;
            }
        }
        self.node_cross_stream_used = cross;
    }

    /// Initial empty-history discrete control state.
    pub fn initial_control_state(&self) -> MonitorControlState {
        let lru_states = self
            .lru_registers
            .iter()
            .map(|reg| LruControlState {
                active_len: 0,
                slot_named_tags: vec![0u32; reg.k_slots],
            })
            .collect();
        MonitorControlState {
            clock_valid: vec![false; self.clocks.len()],
            clock_active: vec![false; self.clocks.len()],
            has_prev: vec![false; self.num_streams],
            prev_bits: vec![false; self.num_prev_bits],
            recency_lens: vec![0u8; self.num_recency_nodes],
            lru_states,
        }
    }
}

fn ceil_log2_u128(v: u128) -> usize {
    if v <= 1 {
        0
    } else {
        (128 - (v - 1).leading_zeros()) as usize
    }
}

// ---------------------------------------------------------------------------
// Programmatic Builder
// ---------------------------------------------------------------------------

/// Ergonomic builder for constructing [`ClockMonitorProgram`] instances
/// directly (for unit tests, differential checking, or custom encodings).
#[derive(Debug, Clone)]
pub struct ClockMonitorBuilder {
    num_streams: usize,
    clock_discipline: ClockDiscipline,
    nodes: Vec<MonitorNode>,
    clocks: Vec<ClockMeta>,
    stream_prev_clock: Vec<Option<usize>>,
    num_prev_bits: usize,
    lru_registers: Vec<LruRegisterMeta>,
    num_atoms: usize,
    num_weight_atoms: usize,
    leaf_nodes: Vec<BTreeMap<String, usize>>,
    alphabet: Vec<MonitorLetter>,
}

impl ClockMonitorBuilder {
    /// Start a new builder for `num_streams` (`1` or `2`) under a monotone
    /// clock discipline (`Nondecreasing` or `StrictTicks`).
    pub fn new(
        num_streams: usize,
        clock_discipline: ClockDiscipline,
    ) -> std::result::Result<Self, ClockMonitorReject> {
        if clock_discipline == ClockDiscipline::Arrival {
            return Err(ClockMonitorReject::OutOfOrderClock);
        }
        if num_streams == 0 || num_streams > 2 {
            return Err(ClockMonitorReject::UnsupportedStreamCount(num_streams));
        }
        Ok(Self {
            num_streams,
            clock_discipline,
            nodes: Vec::new(),
            clocks: Vec::new(),
            stream_prev_clock: vec![None; num_streams],
            num_prev_bits: 0,
            lru_registers: Vec::new(),
            num_atoms: 0,
            num_weight_atoms: 0,
            leaf_nodes: vec![BTreeMap::new(); num_streams],
            alphabet: Vec::new(),
        })
    }

    fn check_stream(&self, stream: usize) -> std::result::Result<(), ClockMonitorReject> {
        if stream >= self.num_streams {
            Err(ClockMonitorReject::InvalidStreamIndex {
                stream,
                num_streams: self.num_streams,
            })
        } else {
            Ok(())
        }
    }

    fn check_node(&self, node: usize) -> std::result::Result<(), ClockMonitorReject> {
        if node >= self.nodes.len() {
            Err(ClockMonitorReject::InvalidNodeRef {
                node,
                num_nodes: self.nodes.len(),
            })
        } else {
            Ok(())
        }
    }

    fn alloc_clock(&mut self, stream: usize, role: ClockRole, window: u64) -> usize {
        let idx = self.clocks.len();
        self.clocks.push(ClockMeta {
            stream,
            role,
            max_finite_window: (window < u64::MAX).then_some(window),
            dbm_index: None,
        });
        idx
    }

    fn ensure_stream_prev_clock(&mut self, stream: usize, window: u64) -> usize {
        if let Some(clk_idx) = self.stream_prev_clock[stream] {
            if window < u64::MAX {
                let cur = self.clocks[clk_idx].max_finite_window;
                self.clocks[clk_idx].max_finite_window =
                    Some(cur.map_or(window, |c| c.max(window)));
            }
            clk_idx
        } else {
            let clk_idx = self.alloc_clock(stream, ClockRole::StreamPrevious, window);
            self.stream_prev_clock[stream] = Some(clk_idx);
            clk_idx
        }
    }

    /// Reserve a fresh single-event boolean atom identifier.
    pub fn declare_atom(&mut self) -> usize {
        let id = self.num_atoms;
        self.num_atoms += 1;
        id
    }

    /// Reserve a fresh non-negative integer weight atom identifier.
    pub fn declare_weight_atom(&mut self) -> usize {
        let id = self.num_weight_atoms;
        self.num_weight_atoms += 1;
        id
    }

    /// Append a letter usable in both history and terminal positions.
    pub fn add_letter(
        &mut self,
        label: impl Into<String>,
        atoms: Vec<bool>,
        allowed_vis_masks: Vec<u8>,
    ) -> usize {
        let id = self.alphabet.len();
        self.alphabet
            .push(MonitorLetter::new(id, label, atoms, allowed_vis_masks));
        id
    }

    /// Append a fully configured [`MonitorLetter`], preserving its `id` if it
    /// is caller-chosen or returning the stored `id`.
    pub fn add_letter_full(&mut self, letter: MonitorLetter) -> usize {
        let id = letter.id;
        self.alphabet.push(letter);
        id
    }

    /// Add a constant boolean node.
    pub fn const_node(&mut self, value: bool) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Const(value));
        idx
    }

    /// Add an atomic predicate reference node.
    pub fn atom(&mut self, atom_id: usize) -> usize {
        if atom_id >= self.num_atoms {
            self.num_atoms = atom_id + 1;
        }
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Atom { atom_id });
        idx
    }

    /// Add a boolean negation node.
    pub fn not(&mut self, inner: usize) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_node(inner)?;
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Not(inner));
        Ok(idx)
    }

    /// Add a boolean conjunction node.
    pub fn and(
        &mut self,
        left: usize,
        right: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_node(left)?;
        self.check_node(right)?;
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::And(left, right));
        Ok(idx)
    }

    /// Add a boolean disjunction node.
    pub fn or(
        &mut self,
        left: usize,
        right: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_node(left)?;
        self.check_node(right)?;
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Or(left, right));
        Ok(idx)
    }

    /// Add a `formerly within [0, window] body` node (1 clock + 1 valid bit).
    /// Pass `u64::MAX` for an unbounded window (Dogwood `i64::MAX` sentinel).
    pub fn formerly(
        &mut self,
        stream: usize,
        window: u64,
        body: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(body)?;
        let clock_idx = self.alloc_clock(stream, ClockRole::Formerly, window);
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Formerly {
            stream,
            window,
            body,
            clock_idx,
        });
        Ok(idx)
    }

    /// Add a `left since within [0, window] right` node (1 clock + 1 valid bit).
    pub fn since(
        &mut self,
        stream: usize,
        window: u64,
        left: usize,
        right: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(left)?;
        self.check_node(right)?;
        let clock_idx = self.alloc_clock(stream, ClockRole::Since, window);
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Since {
            stream,
            window,
            left,
            right,
            clock_idx,
        });
        Ok(idx)
    }

    /// Add a `previous within [0, window] body` node, sharing the single
    /// predecessor clock `prev_clock[stream]`.
    pub fn previous(
        &mut self,
        stream: usize,
        window: u64,
        body: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(body)?;
        let _ = self.ensure_stream_prev_clock(stream, window);
        let prev_bit_idx = self.num_prev_bits;
        self.num_prev_bits += 1;
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::Previous {
            stream,
            window,
            body,
            prev_bit_idx,
        });
        Ok(idx)
    }

    /// Add a `b`-recency event counter node (`count_within(window, body) op threshold`).
    pub fn recency_count(
        &mut self,
        stream: usize,
        window: u64,
        body: usize,
        op: ThresholdOp,
        threshold: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(body)?;
        if threshold > MAX_NESTED_THRESHOLD_B {
            return Err(ClockMonitorReject::ThresholdExceedsLimit {
                threshold: threshold as i64,
                max: MAX_NESTED_THRESHOLD_B,
            });
        }
        let k_slots = op.required_slots(threshold);
        let mut slot_clocks = Vec::with_capacity(k_slots);
        for _ in 0..k_slots {
            slot_clocks.push(self.alloc_clock(stream, ClockRole::RecencySlot, window));
        }
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::RecencyCount {
            stream,
            window,
            body,
            op,
            threshold,
            slot_clocks,
        });
        Ok(idx)
    }

    /// Add a truncated non-negative integer `b`-recency sum node.
    pub fn recency_nonneg_sum(
        &mut self,
        stream: usize,
        window: u64,
        body: usize,
        op: ThresholdOp,
        threshold: usize,
        weight_atom_id: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(body)?;
        if threshold > MAX_NESTED_THRESHOLD_B {
            return Err(ClockMonitorReject::ThresholdExceedsLimit {
                threshold: threshold as i64,
                max: MAX_NESTED_THRESHOLD_B,
            });
        }
        if weight_atom_id >= self.num_weight_atoms {
            self.num_weight_atoms = weight_atom_id + 1;
        }
        let k_slots = op.required_slots(threshold);
        let mut slot_clocks = Vec::with_capacity(k_slots);
        for _ in 0..k_slots {
            slot_clocks.push(self.alloc_clock(stream, ClockRole::RecencySlot, window));
        }
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::RecencyNonNegSum {
            stream,
            window,
            body,
            op,
            threshold,
            weight_atom_id,
            slot_clocks,
        });
        Ok(idx)
    }

    /// Add an exact `b`-LRU distinct-key monitor node.
    #[allow(clippy::too_many_arguments)]
    pub fn lru_distinct(
        &mut self,
        stream: usize,
        window: u64,
        body: usize,
        key_id_count: usize,
        infinite_domain: bool,
        op: ThresholdOp,
        threshold: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.lru_distinct_with_key_field(
            stream,
            window,
            body,
            key_id_count,
            infinite_domain,
            op,
            threshold,
            None,
        )
    }

    /// Add an exact `b`-LRU distinct-key monitor node tagged with its source `(sig_id, field_path)`.
    #[allow(clippy::too_many_arguments)]
    pub fn lru_distinct_with_key_field(
        &mut self,
        stream: usize,
        window: u64,
        body: usize,
        key_id_count: usize,
        infinite_domain: bool,
        op: ThresholdOp,
        threshold: usize,
        key_field: Option<(usize, Vec<String>)>,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(body)?;
        if threshold > MAX_NESTED_THRESHOLD_B {
            return Err(ClockMonitorReject::ThresholdExceedsLimit {
                threshold: threshold as i64,
                max: MAX_NESTED_THRESHOLD_B,
            });
        }
        if key_id_count >= u32::MAX as usize {
            return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                detail: format!("LRU named key count {key_id_count} exceeds u32 tag range"),
            });
        }
        for existing in &self.lru_registers {
            match (&existing.key_field, &key_field) {
                (Some((existing_sig, _)), Some((new_sig, new_path))) if existing_sig == new_sig => {
                    return Err(ClockMonitorReject::UnsupportedSharedLruKeys {
                        field: format!("sig#{new_sig}.{}", new_path.join(".")),
                    });
                }
                (None, Some((new_sig, new_path))) => {
                    return Err(ClockMonitorReject::UnsupportedSharedLruKeys {
                        field: format!("sig#{new_sig}.{}", new_path.join(".")),
                    });
                }
                (Some((existing_sig, existing_path)), None) => {
                    return Err(ClockMonitorReject::UnsupportedSharedLruKeys {
                        field: format!("sig#{existing_sig}.{}", existing_path.join(".")),
                    });
                }
                (None, None)
                    if (
                        existing.stream,
                        existing.window,
                        existing.key_id_count,
                        existing.infinite_domain,
                    ) != (stream, window, key_id_count, infinite_domain) =>
                {
                    return Err(ClockMonitorReject::UnsupportedSharedLruKeys {
                        field: format!("stream#{stream}:untagged_lru"),
                    });
                }
                _ => {}
            }
        }
        let k_slots = op.required_slots(threshold);
        let mut slot_clocks = Vec::with_capacity(k_slots);
        for _ in 0..k_slots {
            slot_clocks.push(self.alloc_clock(stream, ClockRole::LruSlot, window));
        }
        let reg_idx = self.lru_registers.len();
        self.lru_registers.push(LruRegisterMeta {
            stream,
            window,
            k_slots,
            key_id_count,
            infinite_domain,
            slot_clocks: slot_clocks.clone(),
            key_field,
        });
        let idx = self.nodes.len();
        self.nodes.push(MonitorNode::LruDistinct {
            stream,
            window,
            body,
            key_id_count,
            op,
            threshold,
            slot_clocks,
            reg_idx,
        });
        Ok(idx)
    }

    /// Associate a temporal leaf identifier with a compiled monitor node.
    pub fn register_leaf(
        &mut self,
        stream: usize,
        leaf_id: impl Into<String>,
        node: usize,
    ) -> std::result::Result<(), ClockMonitorReject> {
        self.check_stream(stream)?;
        self.check_node(node)?;
        self.leaf_nodes[stream].insert(leaf_id.into(), node);
        Ok(())
    }

    /// Finalize the monitor program and assign dense DBM clock coordinates.
    pub fn build(self) -> ClockMonitorProgram {
        let mut prog = ClockMonitorProgram {
            num_streams: self.num_streams,
            clock_discipline: self.clock_discipline,
            nodes: self.nodes,
            clocks: self.clocks,
            stream_prev_clock: self.stream_prev_clock,
            num_prev_bits: self.num_prev_bits,
            lru_registers: self.lru_registers,
            num_atoms: self.num_atoms,
            num_weight_atoms: self.num_weight_atoms,
            leaf_nodes: self.leaf_nodes,
            alphabet: self.alphabet,
            num_dbm_clocks: 0,
            recency_node_map: Vec::new(),
            num_recency_nodes: 0,
            node_cross_stream_used: Vec::new(),
        };
        prog.finalize();
        prog
    }
}

// ---------------------------------------------------------------------------
// Dogwood AST Compilation to ClockMonitorProgram
// ---------------------------------------------------------------------------

/// Constant scalar literal extracted from a Dogwood predicate or comparison.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ScalarLiteral {
    Bool(bool),
    Int(i64),
    DecimalScaled(i64),
    String(String),
    Entity { ty: String, id: String },
}

/// Fixed terminal-request parameter referenced by a single event field.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FixedParamRef {
    Context(Vec<String>),
    Scope(Vec<String>),
}

/// Single-field constraint compiled for a predicate atom.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CompiledFieldMatcher {
    Present,
    EqLiteral(ScalarLiteral),
    EqParam(FixedParamRef),
}

/// Human-readable description of a compiled single-event boolean atom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CompiledAtomDesc {
    Predicate {
        sig_id: usize,
        field_matchers: BTreeMap<Vec<String>, CompiledFieldMatcher>,
    },
    WeightFilter {
        weight_atom_id: usize,
        sig_id: usize,
        field_path: Vec<String>,
    },
}

/// Description of a compiled non-negative truncated weight atom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledWeightDesc {
    pub sig_id: usize,
    pub field_path: Vec<String>,
    pub allowed_weights: Vec<u64>,
    pub can_fail_filter: bool,
}

/// Output of [`compile_conditions_to_monitor`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledClockMonitor {
    pub program: ClockMonitorProgram,
    pub alphabet: Vec<MonitorLetter>,
    /// Per side (`0` or `0..2`), maps `leaf.id -> node_idx` in `program.nodes`.
    pub leaf_node_map: Vec<BTreeMap<String, usize>>,
    pub stats: MonitorStats,
    pub has_background_step: bool,
    pub atoms: Vec<CompiledAtomDesc>,
    pub weight_atoms: Vec<CompiledWeightDesc>,
    /// Exact `(sig_id -> field_path)` map for every emitted `LruDistinct` register.
    #[serde(default)]
    pub lru_key_fields: BTreeMap<usize, Vec<String>>,
}

/// Returns `true` when the event universe permits invisible foreign-key or
/// side-filtered background steps (`vis_mask == 0`).
pub fn has_foreign_key_background(universe: &EventUniverse) -> bool {
    let any_pk = universe
        .side_partition_keys
        .iter()
        .any(|pks| !pks.is_empty());
    let any_unlogged = universe.side_unlogged_isolation.iter().any(|&u| u);
    let any_common_pin = (0..universe.side_partition_keys.len())
        .any(|side| !side_universal_symmetric_pins(universe, side).is_empty());
    let any_all_invalid = universe
        .signatures
        .iter()
        .any(|sig| !sig.side_valid.is_empty() && sig.side_valid.iter().all(|&v| !v));
    any_pk || any_unlogged || any_common_pin || any_all_invalid
}

/// Compile 1 or 2 sides of Dogwood [`ExecutableTemporalLeaf`] conditions into a
/// deterministic single-anchor [`CompiledClockMonitor`].
///
/// Rejects `ClockDiscipline::Arrival`, enforces `Global` localization guards
/// (requiring `MirrorMode::Strict` and nonrelativized leaves when partition
/// keys are non-empty), and conservatively rejects unsupported data joins,
/// signed/unbounded sums, dynamic thresholds, or thresholds above
/// [`MAX_NESTED_THRESHOLD_B`].
pub fn compile_conditions_to_monitor(
    side_leaves: &[&[ExecutableTemporalLeaf]],
    universe: &EventUniverse,
    config: &AnalysisConfig,
) -> std::result::Result<CompiledClockMonitor, ClockMonitorReject> {
    let side_has_pks: Vec<bool> = (0..side_leaves.len())
        .map(|s| {
            universe
                .side_partition_keys
                .get(s)
                .is_some_and(|pks| !pks.is_empty())
                || !side_universal_symmetric_pins(universe, s).is_empty()
        })
        .collect();
    compile_conditions_to_monitor_with_partition_keys(side_leaves, universe, &side_has_pks, config)
}

/// Same as [`compile_conditions_to_monitor`], allowing the caller to supply
/// explicit per-side partition-key presence flags (useful under
/// `EngineMode::Global`, where `EventUniverse::build` leaves
/// `side_partition_keys` empty).
pub fn compile_conditions_to_monitor_with_partition_keys(
    side_leaves: &[&[ExecutableTemporalLeaf]],
    universe: &EventUniverse,
    side_has_partition_keys: &[bool],
    config: &AnalysisConfig,
) -> std::result::Result<CompiledClockMonitor, ClockMonitorReject> {
    if config.clock == ClockDiscipline::Arrival {
        return Err(ClockMonitorReject::OutOfOrderClock);
    }
    let num_streams = side_leaves.len();
    if num_streams == 0 || num_streams > 2 {
        return Err(ClockMonitorReject::UnsupportedStreamCount(num_streams));
    }

    let effective_has_pks: Vec<bool> = (0..num_streams)
        .map(|s| {
            side_has_partition_keys.get(s).copied().unwrap_or(false)
                || universe
                    .side_partition_keys
                    .get(s)
                    .is_some_and(|pks| !pks.is_empty())
        })
        .collect();
    let has_any_pk = effective_has_pks.contains(&true);

    if config.engine_mode == EngineMode::Global && has_any_pk {
        if config.mirror != MirrorMode::Strict {
            return Err(ClockMonitorReject::GlobalRelativizationRequiresStrictMirror);
        }
        if side_leaves
            .iter()
            .any(|leaves| leaves.iter().any(|leaf| leaf.relativized))
        {
            return Err(ClockMonitorReject::RelativizedLeafInGlobalPartitionedMode);
        }
    }

    let builder = ClockMonitorBuilder::new(num_streams, config.clock)?;
    let mut cx = AstCompilerCx {
        universe,
        engine_mode: config.engine_mode,
        mirror: config.mirror,
        builder,
        atoms: Vec::new(),
        pred_atom_intern: BTreeMap::new(),
        weight_atoms: Vec::new(),
        field_domain_specs: BTreeMap::new(),
        lru_sig_fields: BTreeMap::new(),
        cse: HashMap::new(),
    };

    let empty_lets = BTreeMap::new();
    for (stream, leaves) in side_leaves.iter().enumerate() {
        for leaf in *leaves {
            let node = cx.compile_cond(stream, &leaf.condition, &empty_lets, None)?;
            cx.builder.register_leaf(stream, leaf.id.clone(), node)?;
        }
    }

    // Ensure no LRU key field or summed weight field collides with conflicting
    // constraints on the same `(sig_id, field_path)` regardless of traversal order.
    for ((sig_id, path), spec) in &cx.field_domain_specs {
        if spec.is_lru_key
            && (!spec.literals.is_empty() || spec.param.is_some() || spec.weight_atom_id.is_some())
        {
            return Err(ClockMonitorReject::UnsupportedSharedLruKeys {
                field: format!("sig#{sig_id}.{}", path.join(".")),
            });
        }
        if spec.weight_atom_id.is_some()
            && (!spec.literals.is_empty() || spec.param.is_some() || spec.is_lru_key)
        {
            return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                detail: format!(
                    "multiple constraints on summed field sig#{sig_id}.{}",
                    path.join(".")
                ),
            });
        }
    }

    let (alphabet, has_background_step) = cx.build_alphabet(num_streams, &effective_has_pks)?;
    for letter in &alphabet {
        cx.builder.add_letter_full(letter.clone());
    }

    let atoms = cx.atoms;
    let weight_atoms = cx.weight_atoms;
    let program = cx.builder.build();
    let lru_key_fields: BTreeMap<usize, Vec<String>> = program
        .lru_registers
        .iter()
        .filter_map(|reg| reg.key_field.clone())
        .collect();
    let leaf_node_map = program.leaf_nodes.clone();
    let stats = program.stats();

    Ok(CompiledClockMonitor {
        program,
        alphabet,
        leaf_node_map,
        stats,
        has_background_step,
        atoms,
        weight_atoms,
        lru_key_fields,
    })
}

#[derive(Debug, Default, Clone)]
struct FieldDomainSpec {
    needs_presence: bool,
    literals: BTreeSet<ScalarLiteral>,
    param: Option<FixedParamRef>,
    weight_atom_id: Option<usize>,
    is_lru_key: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CseKey {
    Const(bool),
    Atom(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Formerly(usize, u64, usize),
    Since(usize, u64, usize, usize),
    Previous(usize, u64, usize),
    RecencyCount(usize, u64, usize, ThresholdOp, usize),
    RecencyNonNegSum(usize, u64, usize, ThresholdOp, usize, usize),
}

/// Active substitution for a single aggregate binder variable (`key_var` or `val_var`).
struct BinderOverride<'a> {
    var_name: &'a str,
    consumed_filter_atom: Option<usize>,
    is_sum_val: bool,
}

type PredAtomKey = (usize, BTreeMap<Vec<String>, CompiledFieldMatcher>);
type LetterDedupKey = (Vec<bool>, Vec<u64>, Vec<u8>, bool, bool);
type SigFieldChoices = Vec<(Vec<String>, Vec<FieldChoice>)>;

struct AstCompilerCx<'u> {
    universe: &'u EventUniverse,
    engine_mode: EngineMode,
    mirror: MirrorMode,
    builder: ClockMonitorBuilder,
    atoms: Vec<CompiledAtomDesc>,
    pred_atom_intern: BTreeMap<PredAtomKey, usize>,
    weight_atoms: Vec<CompiledWeightDesc>,
    field_domain_specs: BTreeMap<(usize, Vec<String>), FieldDomainSpec>,
    /// Tracks `(stream, field_path)` used by an `LruDistinct` node on each `sig_id`.
    lru_sig_fields: BTreeMap<usize, (usize, Vec<String>)>,
    cse: HashMap<CseKey, usize>,
}

impl<'u> AstCompilerCx<'u> {
    fn intern_const(&mut self, value: bool) -> usize {
        let key = CseKey::Const(value);
        if let Some(&id) = self.cse.get(&key) {
            return id;
        }
        let id = self.builder.const_node(value);
        self.cse.insert(key, id);
        id
    }

    fn intern_atom(&mut self, atom_id: usize) -> usize {
        let key = CseKey::Atom(atom_id);
        if let Some(&id) = self.cse.get(&key) {
            return id;
        }
        let id = self.builder.atom(atom_id);
        self.cse.insert(key, id);
        id
    }

    fn intern_not(&mut self, inner: usize) -> std::result::Result<usize, ClockMonitorReject> {
        if let Some(b) = self.const_of(inner) {
            return Ok(self.intern_const(!b));
        }
        if let Some(MonitorNode::Not(orig)) = self.builder.nodes.get(inner) {
            return Ok(*orig);
        }
        let key = CseKey::Not(inner);
        if let Some(&id) = self.cse.get(&key) {
            return Ok(id);
        }
        let id = self.builder.not(inner)?;
        self.cse.insert(key, id);
        Ok(id)
    }

    fn intern_and(
        &mut self,
        left: usize,
        right: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        if left == right {
            return Ok(left);
        }
        if let Some(b) = self.const_of(left) {
            return Ok(if b { right } else { left });
        }
        if let Some(b) = self.const_of(right) {
            return Ok(if b { left } else { right });
        }
        let (a, b) = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        let key = CseKey::And(a, b);
        if let Some(&id) = self.cse.get(&key) {
            return Ok(id);
        }
        let id = self.builder.and(a, b)?;
        self.cse.insert(key, id);
        Ok(id)
    }

    fn intern_or(
        &mut self,
        left: usize,
        right: usize,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        if left == right {
            return Ok(left);
        }
        if let Some(b) = self.const_of(left) {
            return Ok(if b { left } else { right });
        }
        if let Some(b) = self.const_of(right) {
            return Ok(if b { right } else { left });
        }
        let (a, b) = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        let key = CseKey::Or(a, b);
        if let Some(&id) = self.cse.get(&key) {
            return Ok(id);
        }
        let id = self.builder.or(a, b)?;
        self.cse.insert(key, id);
        Ok(id)
    }

    fn const_of(&self, node: usize) -> Option<bool> {
        match self.builder.nodes.get(node) {
            Some(MonitorNode::Const(b)) => Some(*b),
            _ => None,
        }
    }

    fn compile_cond(
        &mut self,
        stream: usize,
        cond: &Condition,
        lets: &BTreeMap<String, TemporalTerm>,
        binder: Option<&BinderOverride<'_>>,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        match &cond.kind {
            ConditionKind::And { left, right } => {
                let l = self.compile_cond(stream, left, lets, binder)?;
                let r = self.compile_cond(stream, right, lets, binder)?;
                self.intern_and(l, r)
            }
            ConditionKind::Or { left, right } => {
                let l = self.compile_cond(stream, left, lets, binder)?;
                let r = self.compile_cond(stream, right, lets, binder)?;
                self.intern_or(l, r)
            }
            ConditionKind::Not { inner } => {
                let i = self.compile_cond(stream, inner, lets, binder)?;
                self.intern_not(i)
            }
            ConditionKind::Formerly { within, body } => {
                let w = concrete_window_u64(within)
                    .ok_or(ClockMonitorReject::NonConcreteOrInvalidWindow)?;
                // Clear `lets` across temporal boundaries so outer `bind(n, agg, ...)`
                // is never silently re-evaluated at an inner historical timepoint.
                let empty_lets = BTreeMap::new();
                let b = self.compile_cond(stream, body, &empty_lets, None)?;
                if self.const_of(b) == Some(false) {
                    return Ok(b);
                }
                let key = CseKey::Formerly(stream, w, b);
                if let Some(&id) = self.cse.get(&key) {
                    return Ok(id);
                }
                let id = self.builder.formerly(stream, w, b)?;
                self.cse.insert(key, id);
                Ok(id)
            }
            ConditionKind::Previous { within, body } => {
                let w = concrete_window_u64(within)
                    .ok_or(ClockMonitorReject::NonConcreteOrInvalidWindow)?;
                let empty_lets = BTreeMap::new();
                let b = self.compile_cond(stream, body, &empty_lets, None)?;
                if self.const_of(b) == Some(false) {
                    return Ok(b);
                }
                let key = CseKey::Previous(stream, w, b);
                if let Some(&id) = self.cse.get(&key) {
                    return Ok(id);
                }
                let id = self.builder.previous(stream, w, b)?;
                self.cse.insert(key, id);
                Ok(id)
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } => {
                let w = concrete_window_u64(within)
                    .ok_or(ClockMonitorReject::NonConcreteOrInvalidWindow)?;
                let empty_lets = BTreeMap::new();
                let l = self.compile_cond(stream, left, &empty_lets, None)?;
                let r = self.compile_cond(stream, right, &empty_lets, None)?;
                if self.const_of(r) == Some(false) {
                    return Ok(r);
                }
                let key = CseKey::Since(stream, w, l, r);
                if let Some(&id) = self.cse.get(&key) {
                    return Ok(id);
                }
                let id = self.builder.since(stream, w, l, r)?;
                self.cse.insert(key, id);
                Ok(id)
            }
            ConditionKind::Predicate(pred) => self.compile_predicate(stream, pred, binder),
            ConditionKind::Exists { var, body } => {
                let Some(var_name) = binder_slot_name(&var.slot) else {
                    return Err(ClockMonitorReject::UnexpandedMacroAst);
                };
                let Some((bound_expr, rest)) = match_let_bind(var_name, body) else {
                    return Err(ClockMonitorReject::UnsupportedQuantifier);
                };
                let mut budget = MAX_LET_TERM_NODES;
                let resolved = substitute_let_term(bound_expr, lets, &mut budget)?;
                if !is_term_guaranteed_present(&resolved) {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "let-binding `{var_name}` expression is not statically guaranteed present"
                        ),
                    });
                }
                let mut next_lets = lets.clone();
                next_lets.insert(var_name.to_string(), resolved);
                let inner_binder = binder.filter(|ov| ov.var_name != var_name);
                let Some((first, tail)) = rest.split_first() else {
                    return Ok(self.intern_const(true));
                };
                let mut acc = self.compile_cond(stream, first, &next_lets, inner_binder)?;
                for c in tail {
                    let rhs = self.compile_cond(stream, c, &next_lets, inner_binder)?;
                    acc = self.intern_and(acc, rhs)?;
                }
                Ok(acc)
            }
            ConditionKind::Comparison { op, left, right } => {
                // Consume constant integer bounds on the active `sum_within` variable.
                if let Some(ov) = binder
                    && ov.is_sum_val
                    && is_var_const_int_cmp(left, right, ov.var_name)
                {
                    return Ok(match ov.consumed_filter_atom {
                        Some(atom_id) => self.intern_atom(atom_id),
                        None => self.intern_const(true),
                    });
                }
                self.compile_comparison(stream, *op, left, right, lets)
            }
            ConditionKind::Tp { .. } => Err(ClockMonitorReject::UnsupportedTimepointComparison),
            ConditionKind::Call(_)
            | ConditionKind::SigilRef { .. }
            | ConditionKind::Refine { .. } => Err(ClockMonitorReject::UnexpandedMacroAst),
        }
    }

    fn compile_predicate(
        &mut self,
        stream: usize,
        pred: &Predicate,
        binder: Option<&BinderOverride<'_>>,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        let Some(sig) = self
            .universe
            .find_sig(&pred.namespace, &pred.action, &pred.kind)
        else {
            return Ok(self.intern_const(false));
        };
        let sig_id = sig.id;
        let mut field_matchers: BTreeMap<Vec<String>, CompiledFieldMatcher> = BTreeMap::new();

        for arg in &pred.args {
            let path = arg.field_path();
            if sig.dynamic_any_fields.contains(&path) {
                return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                    detail: format!(
                        "dynamic Any field `sig#{sig_id}.{}` is unsupported by clock monitor",
                        path.join(".")
                    ),
                });
            }
            let Some((sort, _required)) = sig.fields.get(&path) else {
                // Undeclared field is absent and never matches.
                return Ok(self.intern_const(false));
            };
            let stream_sort = if !sig.side_field_sorts.is_empty() {
                match sig.side_field_sorts.get(&stream).and_then(|m| m.get(&path)) {
                    Some(s) => s,
                    None => return Ok(self.intern_const(false)),
                }
            } else {
                sort
            };
            if std::mem::discriminant(stream_sort) != std::mem::discriminant(sort) {
                return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                    detail: format!(
                        "divergent per-side sorts on field `sig#{sig_id}.{}`",
                        path.join(".")
                    ),
                });
            }
            let required_on_stream = field_required_on_side(sig, stream, &path, self.mirror);
            let matcher = match &arg.value {
                TemporalTerm::Wildcard => {
                    if required_on_stream {
                        continue;
                    }
                    CompiledFieldMatcher::Present
                }
                TemporalTerm::Var(v) => {
                    if let Some(ov) = binder
                        && v == ov.var_name
                    {
                        if required_on_stream && ov.is_sum_val {
                            continue;
                        }
                        CompiledFieldMatcher::Present
                    } else {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!("free/cross-event variable `{v}` in predicate"),
                        });
                    }
                }
                TemporalTerm::ContextField(cpath) => {
                    let param = FixedParamRef::Context(cpath.clone());
                    if !param_is_guaranteed_present_on_stream(self.universe, stream, &param) {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!(
                                "potentially optional request parameter `context.{}` on `sig#{sig_id}.{}`",
                                cpath.join("."),
                                path.join(".")
                            ),
                        });
                    }
                    if !temporal_sorts_equal(stream_sort, sort) {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!(
                                "divergent per-side sorts on parameterized field `sig#{sig_id}.{}`",
                                path.join(".")
                            ),
                        });
                    }
                    if !sort_has_at_least_two_values(stream_sort, stream, self.universe) {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!("singleton domain for field `{}`", path.join(".")),
                        });
                    }
                    CompiledFieldMatcher::EqParam(param)
                }
                TemporalTerm::ScopeField(spath) => {
                    let param = FixedParamRef::Scope(spath.clone());
                    if !param_is_guaranteed_present_on_stream(self.universe, stream, &param) {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!(
                                "potentially optional scope parameter `{}` on `sig#{sig_id}.{}`",
                                spath.join("."),
                                path.join(".")
                            ),
                        });
                    }
                    if !temporal_sorts_equal(stream_sort, sort) {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!(
                                "divergent per-side sorts on parameterized field `sig#{sig_id}.{}`",
                                path.join(".")
                            ),
                        });
                    }
                    if !sort_has_at_least_two_values(stream_sort, stream, self.universe) {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!("singleton domain for field `{}`", path.join(".")),
                        });
                    }
                    CompiledFieldMatcher::EqParam(param)
                }
                other => {
                    let Some(lit) = extract_scalar_literal(other)? else {
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!("unsupported predicate arg on `{}`", path.join(".")),
                        });
                    };
                    if !literal_compatible_with_sort(&lit, stream_sort, stream, self.universe) {
                        return Ok(self.intern_const(false));
                    }
                    CompiledFieldMatcher::EqLiteral(lit)
                }
            };

            if let Some(existing) = field_matchers.get(&path).cloned() {
                if existing != matcher {
                    match (&existing, &matcher) {
                        (CompiledFieldMatcher::Present, _) => {
                            field_matchers.insert(path.clone(), matcher.clone());
                        }
                        (_, CompiledFieldMatcher::Present) => {}
                        (
                            CompiledFieldMatcher::EqLiteral(a),
                            CompiledFieldMatcher::EqLiteral(b),
                        ) if a != b => {
                            return Ok(self.intern_const(false));
                        }
                        _ => {
                            return Err(ClockMonitorReject::SharedParameterCoupling {
                                field: format!("sig#{sig_id}.{}", path.join(".")),
                            });
                        }
                    }
                }
            } else {
                field_matchers.insert(path.clone(), matcher.clone());
            }

            let spec = self
                .field_domain_specs
                .entry((sig_id, path.clone()))
                .or_default();
            match matcher {
                CompiledFieldMatcher::Present => {
                    spec.needs_presence = true;
                }
                CompiledFieldMatcher::EqLiteral(lit) => {
                    if spec.param.is_some() {
                        return Err(ClockMonitorReject::SharedParameterCoupling {
                            field: format!("sig#{sig_id}.{}", path.join(".")),
                        });
                    }
                    spec.literals.insert(lit);
                }
                CompiledFieldMatcher::EqParam(param) => {
                    if !spec.literals.is_empty()
                        || spec.param.as_ref().is_some_and(|prev| prev != &param)
                    {
                        return Err(ClockMonitorReject::SharedParameterCoupling {
                            field: format!("sig#{sig_id}.{}", path.join(".")),
                        });
                    }
                    spec.param = Some(param);
                }
            }
        }

        let key = (sig_id, field_matchers.clone());
        let atom_id = if let Some(&existing) = self.pred_atom_intern.get(&key) {
            existing
        } else {
            let id = self.builder.declare_atom();
            self.atoms.push(CompiledAtomDesc::Predicate {
                sig_id,
                field_matchers,
            });
            self.pred_atom_intern.insert(key, id);
            id
        };
        Ok(self.intern_atom(atom_id))
    }

    fn compile_comparison(
        &mut self,
        stream: usize,
        op: CmpOp,
        left: &TemporalTerm,
        right: &TemporalTerm,
        lets: &BTreeMap<String, TemporalTerm>,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        let l = resolve_let_term(left, lets);
        let r = resolve_let_term(right, lets);
        let top = ThresholdOp::from_cmp_op(op);

        match (l, r) {
            (TemporalTerm::Agg(agg), other) => {
                let Some(val) = eval_const_i64(other) else {
                    return Err(ClockMonitorReject::DynamicThreshold);
                };
                self.compile_agg_comparison(stream, agg, top, val)
            }
            (other, TemporalTerm::Agg(agg)) => {
                let Some(val) = eval_const_i64(other) else {
                    return Err(ClockMonitorReject::DynamicThreshold);
                };
                self.compile_agg_comparison(stream, agg, top.flip(), val)
            }
            _ => {
                if let Some(res) = eval_const_comparison(op, l, r)? {
                    Ok(self.intern_const(res))
                } else {
                    Err(ClockMonitorReject::UnsupportedComparison)
                }
            }
        }
    }

    fn compile_agg_comparison(
        &mut self,
        stream: usize,
        agg: &AggExpr,
        op: ThresholdOp,
        threshold_i64: i64,
    ) -> std::result::Result<usize, ClockMonitorReject> {
        let empty_lets = BTreeMap::new();
        match &agg.kind {
            AggExprKind::Call(_) => Err(ClockMonitorReject::UnexpandedMacroAst),
            AggExprKind::Count { for_vars, body } => {
                if for_vars.len() != 1 {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                }
                let Some(var_name) = binder_slot_name(&for_vars[0].slot) else {
                    return Err(ClockMonitorReject::UnexpandedMacroAst);
                };
                if for_vars[0].ty == TemporalType::Timepoint {
                    let Some((w, inner)) = strip_formerly_tp(body, var_name) else {
                        return Err(ClockMonitorReject::UnsupportedAggregate);
                    };
                    if term_cond_mentions_var(inner, var_name) {
                        return Err(ClockMonitorReject::UnsupportedTimepointComparison);
                    }
                    if threshold_i64 < 0 {
                        return Ok(self.intern_const(matches!(
                            op,
                            ThresholdOp::Ge | ThresholdOp::Gt | ThresholdOp::Ne
                        )));
                    }
                    if threshold_i64 > MAX_NESTED_THRESHOLD_B as i64 {
                        return Err(ClockMonitorReject::ThresholdExceedsLimit {
                            threshold: threshold_i64,
                            max: MAX_NESTED_THRESHOLD_B,
                        });
                    }
                    let threshold = threshold_i64 as usize;
                    if op.required_slots(threshold) == 0 {
                        return Ok(self.intern_const(op.eval(0, threshold)));
                    }
                    let inner_node = self.compile_cond(stream, inner, &empty_lets, None)?;
                    if self.const_of(inner_node) == Some(false) {
                        return Ok(self.intern_const(op.eval(0, threshold)));
                    }
                    let key = CseKey::RecencyCount(stream, w, inner_node, op, threshold);
                    if let Some(&id) = self.cse.get(&key) {
                        return Ok(id);
                    }
                    let id = self
                        .builder
                        .recency_count(stream, w, inner_node, op, threshold)?;
                    self.cse.insert(key, id);
                    Ok(id)
                } else {
                    // `count_distinct_within(key, w, inner)`
                    let ConditionKind::Formerly {
                        within,
                        body: inner,
                    } = &body.kind
                    else {
                        return Err(ClockMonitorReject::UnsupportedAggregate);
                    };
                    let w = concrete_window_u64(within)
                        .ok_or(ClockMonitorReject::NonConcreteOrInvalidWindow)?;
                    let Some((sig_id, field_path)) =
                        extract_single_positive_pred_binding(inner, var_name, self.universe)?
                    else {
                        return Err(ClockMonitorReject::UnsupportedAggregate);
                    };
                    if non_binding_cond_mentions_var(inner, var_name) {
                        return Err(ClockMonitorReject::UnsupportedAggregate);
                    }
                    if threshold_i64 < 0 {
                        return Ok(self.intern_const(matches!(
                            op,
                            ThresholdOp::Ge | ThresholdOp::Gt | ThresholdOp::Ne
                        )));
                    }
                    if threshold_i64 > MAX_NESTED_THRESHOLD_B as i64 {
                        return Err(ClockMonitorReject::ThresholdExceedsLimit {
                            threshold: threshold_i64,
                            max: MAX_NESTED_THRESHOLD_B,
                        });
                    }
                    let threshold = threshold_i64 as usize;
                    if op.required_slots(threshold) == 0 {
                        return Ok(self.intern_const(op.eval(0, threshold)));
                    }
                    if self.lru_sig_fields.contains_key(&sig_id) {
                        return Err(ClockMonitorReject::UnsupportedSharedLruKeys {
                            field: format!("sig#{sig_id}.{}", field_path.join(".")),
                        });
                    }
                    self.lru_sig_fields
                        .insert(sig_id, (stream, field_path.clone()));

                    let Some(sig) = self.universe.signatures.get(sig_id) else {
                        self.lru_sig_fields.remove(&sig_id);
                        return Ok(self.intern_const(op.eval(0, threshold)));
                    };
                    if sig.dynamic_any_fields.contains(&field_path) {
                        self.lru_sig_fields.remove(&sig_id);
                        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                            detail: format!(
                                "dynamic Any LRU key field `sig#{sig_id}.{}`",
                                field_path.join(".")
                            ),
                        });
                    }
                    let Some((sort, _req)) = sig.fields.get(&field_path) else {
                        self.lru_sig_fields.remove(&sig_id);
                        return Ok(self.intern_const(op.eval(0, threshold)));
                    };
                    let key_sort = if !sig.side_field_sorts.is_empty() {
                        match sig
                            .side_field_sorts
                            .get(&stream)
                            .and_then(|m| m.get(&field_path))
                        {
                            Some(s) => s,
                            None => {
                                self.lru_sig_fields.remove(&sig_id);
                                return Ok(self.intern_const(op.eval(0, threshold)));
                            }
                        }
                    } else {
                        sort
                    };
                    let (key_id_count, infinite_domain) =
                        key_domain_cardinality(key_sort, stream, self.universe);
                    self.field_domain_specs
                        .entry((sig_id, field_path.clone()))
                        .or_default()
                        .is_lru_key = true;

                    let ov = BinderOverride {
                        var_name,
                        consumed_filter_atom: None,
                        is_sum_val: false,
                    };
                    let inner_node = self.compile_cond(stream, inner, &empty_lets, Some(&ov))?;
                    if self.const_of(inner_node) == Some(false) {
                        self.lru_sig_fields.remove(&sig_id);
                        return Ok(self.intern_const(op.eval(0, threshold)));
                    }
                    self.builder.lru_distinct_with_key_field(
                        stream,
                        w,
                        inner_node,
                        key_id_count,
                        infinite_domain,
                        op,
                        threshold,
                        Some((sig_id, field_path)),
                    )
                }
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                if for_vars.len() != 2 {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                }
                let Some(bound_name) = binder_slot_name(bound_var) else {
                    return Err(ClockMonitorReject::UnexpandedMacroAst);
                };
                let Some(tp_binder) = for_vars.iter().find(|b| b.ty == TemporalType::Timepoint)
                else {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                };
                let Some(tp_name) = binder_slot_name(&tp_binder.slot) else {
                    return Err(ClockMonitorReject::UnexpandedMacroAst);
                };
                let Some(val_binder) = for_vars
                    .iter()
                    .find(|b| binder_slot_name(&b.slot) == Some(bound_name))
                else {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                };
                if val_binder.ty == TemporalType::Timepoint || tp_name == bound_name {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                }
                let Some((w, inner)) = strip_formerly_tp(body, tp_name) else {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                };
                if term_cond_mentions_var(inner, tp_name) {
                    return Err(ClockMonitorReject::UnsupportedTimepointComparison);
                }

                let Some((sig_id, field_path)) =
                    extract_single_positive_pred_binding(inner, bound_name, self.universe)?
                else {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                };
                let Some(sig) = self.universe.signatures.get(sig_id) else {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                };
                if sig.dynamic_any_fields.contains(&field_path) {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "summed field `sig#{sig_id}.{}` has dynamic Any sort",
                            field_path.join(".")
                        ),
                    });
                }
                let Some((field_sort, _)) = sig.fields.get(&field_path) else {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                };
                if *field_sort != TemporalSort::Int {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "summed field `sig#{sig_id}.{}` has non-Int sort {field_sort:?}",
                            field_path.join(".")
                        ),
                    });
                }
                if sig
                    .side_field_sorts
                    .get(&stream)
                    .and_then(|m| m.get(&field_path))
                    .is_some_and(|s| *s != TemporalSort::Int)
                {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "summed field `sig#{sig_id}.{}` has non-Int sort on stream {stream}",
                            field_path.join(".")
                        ),
                    });
                }
                let constraints = extract_var_int_constraints(inner, bound_name)?;
                if !is_proven_nonnegative(&constraints) {
                    return Err(ClockMonitorReject::SignedOrUnboundedSum {
                        var: bound_name.to_string(),
                    });
                }

                if threshold_i64 < 0 {
                    return Ok(self.intern_const(matches!(
                        op,
                        ThresholdOp::Ge | ThresholdOp::Gt | ThresholdOp::Ne
                    )));
                }
                if threshold_i64 > MAX_NESTED_THRESHOLD_B as i64 {
                    return Err(ClockMonitorReject::ThresholdExceedsLimit {
                        threshold: threshold_i64,
                        max: MAX_NESTED_THRESHOLD_B,
                    });
                }
                let threshold = threshold_i64 as usize;
                let k_slots = op.required_slots(threshold);
                if k_slots == 0 {
                    return Ok(self.intern_const(op.eval(0, threshold)));
                }

                let allowed_weights = compute_truncated_weights(&constraints, k_slots);
                if allowed_weights.is_empty() {
                    return Ok(self.intern_const(op.eval(0, threshold)));
                }

                // Require exclusive ownership of `(sig_id, field_path)` for the weight domain.
                let existing_spec = self
                    .field_domain_specs
                    .entry((sig_id, field_path.clone()))
                    .or_default();
                if existing_spec.weight_atom_id.is_some()
                    || !existing_spec.literals.is_empty()
                    || existing_spec.param.is_some()
                    || existing_spec.is_lru_key
                {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "multiple constraints on summed field sig#{sig_id}.{}",
                            field_path.join(".")
                        ),
                    });
                }

                let weight_atom_id = self.builder.declare_weight_atom();
                let can_fail_filter = can_i64_fail_constraints(&constraints);
                existing_spec.weight_atom_id = Some(weight_atom_id);
                self.weight_atoms.push(CompiledWeightDesc {
                    sig_id,
                    field_path: field_path.clone(),
                    allowed_weights,
                    can_fail_filter,
                });

                let filter_atom_id = self.builder.declare_atom();
                self.atoms.push(CompiledAtomDesc::WeightFilter {
                    weight_atom_id,
                    sig_id,
                    field_path,
                });

                let ov = BinderOverride {
                    var_name: bound_name,
                    consumed_filter_atom: Some(filter_atom_id),
                    is_sum_val: true,
                };
                let inner_node = self.compile_cond(stream, inner, &empty_lets, Some(&ov))?;
                if self.const_of(inner_node) == Some(false) {
                    return Ok(self.intern_const(op.eval(0, threshold)));
                }
                let key =
                    CseKey::RecencyNonNegSum(stream, w, inner_node, op, threshold, weight_atom_id);
                if let Some(&id) = self.cse.get(&key) {
                    return Ok(id);
                }
                let id = self.builder.recency_nonneg_sum(
                    stream,
                    w,
                    inner_node,
                    op,
                    threshold,
                    weight_atom_id,
                )?;
                self.cse.insert(key, id);
                Ok(id)
            }
        }
    }

    fn build_alphabet(
        &self,
        num_streams: usize,
        side_has_partition_keys: &[bool],
    ) -> std::result::Result<(Vec<MonitorLetter>, bool), ClockMonitorReject> {
        let mut letters: Vec<MonitorLetter> = Vec::new();
        let mut seen: HashMap<LetterDedupKey, usize> = HashMap::new();
        let mut need_background = false;

        let both_no_unlogged = !self
            .universe
            .side_unlogged_isolation
            .first()
            .copied()
            .unwrap_or(false)
            && !self
                .universe
                .side_unlogged_isolation
                .get(1)
                .copied()
                .unwrap_or(false);
        let pk0_set: BTreeSet<&[String]> = self
            .universe
            .side_partition_keys
            .first()
            .into_iter()
            .flatten()
            .map(Vec::as_slice)
            .collect();
        let pk1_set: BTreeSet<&[String]> = self
            .universe
            .side_partition_keys
            .get(1)
            .into_iter()
            .flatten()
            .map(Vec::as_slice)
            .collect();
        let explicit_same_pks = !pk0_set.is_empty() && pk0_set == pk1_set;
        let global_same_pks = pk0_set.is_empty()
            && pk1_set.is_empty()
            && side_has_partition_keys.first().copied().unwrap_or(false)
            && side_has_partition_keys.get(1).copied().unwrap_or(false)
            && (self.universe.signatures.iter().all(|s| {
                s.side_valid.first().copied().unwrap_or(false)
                    == s.side_valid.get(1).copied().unwrap_or(false)
                    && side_pins_canonical(s, 0) == side_pins_canonical(s, 1)
            }) || {
                let up0 = side_universal_symmetric_pins(self.universe, 0);
                let up1 = side_universal_symmetric_pins(self.universe, 1);
                !up0.is_empty() && up0 == up1
            });
        let shared_same_pks =
            num_streams == 2 && both_no_unlogged && (explicit_same_pks || global_same_pks);

        for sig in &self.universe.signatures {
            let is_cur_sig = self.universe.current_decision_sigs.contains(&sig.id);
            if num_streams == 2 {
                let valid0 = sig.side_valid.first().copied().unwrap_or(false);
                let valid1 = sig.side_valid.get(1).copied().unwrap_or(false);
                if is_cur_sig
                    && (valid0 != valid1
                        || (valid0 && valid1 && dual_conformance_differs(sig, self.universe)))
                {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "terminal decision signature `sig#{}` has divergent cross-side conformance",
                            sig.id
                        ),
                    });
                }
                if valid0 && valid1 && !sig.dynamic_any_fields.is_empty() {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: format!(
                            "dual-stream signature `sig#{}` contains dynamic Any/extension fields",
                            sig.id
                        ),
                    });
                }
            }
            let empty_facts = ComboFieldFacts::default();
            let hist_masks = history_vis_masks_for_sig_with_mirror(
                sig,
                self.universe,
                num_streams,
                side_has_partition_keys,
                &self.universe.side_unlogged_isolation,
                shared_same_pks,
                self.mirror,
                &empty_facts,
            );
            if hist_masks.contains(&0) {
                need_background = true;
            }
            let term_mask = terminal_vis_mask_for_sig(sig, num_streams);

            self.check_same_mirror_source_compatibility(sig, num_streams, side_has_partition_keys)?;

            let field_choices =
                self.build_field_choices_for_sig(sig, num_streams, side_has_partition_keys);
            let mut total_combos = 1usize;
            for (_, choices) in &field_choices {
                total_combos = total_combos.saturating_mul(choices.len());
                if letters.len().saturating_add(total_combos) > MAX_COMPILED_ALPHABET {
                    return Err(ClockMonitorReject::AlphabetTooLarge {
                        estimated: letters.len().saturating_add(total_combos),
                        max: MAX_COMPILED_ALPHABET,
                    });
                }
            }

            let mut assignment: Vec<FieldChoice> = Vec::with_capacity(field_choices.len());
            let mut combos: Vec<Vec<FieldChoice>> = Vec::with_capacity(total_combos);
            enumerate_field_choices(&field_choices, 0, &mut assignment, &mut combos);

            for combo in combos {
                let (atoms, weights) = self.eval_atoms_for_combo(sig.id, &field_choices, &combo);
                let mut facts = ComboFieldFacts::default();
                for ((path, _), ch) in field_choices.iter().zip(combo.iter()) {
                    match ch {
                        FieldChoice::Absent => {
                            facts.absent.insert(path.as_slice());
                        }
                        FieldChoice::EqLiteral(lit) => {
                            facts.present.insert(path.as_slice());
                            facts.literals.insert(path.as_slice(), lit);
                        }
                        FieldChoice::EqParam(p) => {
                            facts.present.insert(path.as_slice());
                            facts.eq_params.insert(path.as_slice(), p);
                        }
                        FieldChoice::OtherPresent
                        | FieldChoice::WeightMatch(_)
                        | FieldChoice::WeightFail => {
                            facts.present.insert(path.as_slice());
                        }
                    }
                }
                let terminal_mirror_ok = is_cur_sig
                    && self.combo_respects_terminal_mirror(
                        sig,
                        num_streams,
                        &field_choices,
                        &combo,
                    )
                    && (0..num_streams).all(|s| {
                        (term_mask & (1u8 << (s as u8))) == 0
                            || (self.combo_respects_same_mirror_source(
                                sig,
                                s,
                                &field_choices,
                                &combo,
                                side_has_partition_keys,
                            ) && combo_respects_side_required_fields(
                                sig,
                                s,
                                self.mirror,
                                &field_choices,
                                &combo,
                            ) && combo_respects_side_literals(
                                sig,
                                s,
                                self.universe,
                                &field_choices,
                                &combo,
                            ))
                    });
                let combo_hist_masks: Vec<u8> = history_vis_masks_for_sig_with_mirror(
                    sig,
                    self.universe,
                    num_streams,
                    side_has_partition_keys,
                    &self.universe.side_unlogged_isolation,
                    shared_same_pks,
                    self.mirror,
                    &facts,
                )
                .into_iter()
                .filter(|&m| {
                    m != 0
                        && (0..num_streams).all(|s| {
                            (m & (1u8 << (s as u8))) == 0
                                || (self.combo_respects_visible_partition_mirror(
                                    sig,
                                    s,
                                    &field_choices,
                                    &combo,
                                    side_has_partition_keys,
                                ) && self.combo_respects_same_mirror_source(
                                    sig,
                                    s,
                                    &field_choices,
                                    &combo,
                                    side_has_partition_keys,
                                ) && combo_respects_side_required_fields(
                                    sig,
                                    s,
                                    self.mirror,
                                    &field_choices,
                                    &combo,
                                ) && combo_respects_side_literals(
                                    sig,
                                    s,
                                    self.universe,
                                    &field_choices,
                                    &combo,
                                ))
                        })
                })
                .collect();

                let sig_label =
                    format!("{}::{}::{}", sig.namespace.join("::"), sig.action, sig.kind);

                if terminal_mirror_ok {
                    // Emit history-only non-terminal masks separately from `term_mask`.
                    let hist_only_masks: Vec<u8> = combo_hist_masks
                        .iter()
                        .copied()
                        .filter(|&m| m != term_mask)
                        .collect();
                    if !hist_only_masks.is_empty() {
                        push_dedup_letter(
                            &mut letters,
                            &mut seen,
                            sig.id,
                            &sig_label,
                            &atoms,
                            &weights,
                            hist_only_masks,
                            true,
                            false,
                        )?;
                    }
                    let also_hist = combo_hist_masks.contains(&term_mask)
                        || (term_mask == 0 && need_background);
                    push_dedup_letter(
                        &mut letters,
                        &mut seen,
                        sig.id,
                        &sig_label,
                        &atoms,
                        &weights,
                        vec![term_mask],
                        also_hist,
                        true,
                    )?;
                } else if !combo_hist_masks.is_empty() {
                    push_dedup_letter(
                        &mut letters,
                        &mut seen,
                        sig.id,
                        &sig_label,
                        &atoms,
                        &weights,
                        combo_hist_masks,
                        true,
                        false,
                    )?;
                }
            }
        }

        if need_background {
            let id = letters.len();
            letters.push(MonitorLetter {
                id,
                label: "<background-foreign-key>".to_string(),
                sig_id: None,
                atoms: vec![false; self.atoms.len()],
                weights: vec![0; self.weight_atoms.len()],
                allowed_vis_masks: vec![0],
                can_be_history: true,
                can_be_terminal: false,
            });
        }

        Ok((letters, need_background))
    }

    fn build_field_choices_for_sig(
        &self,
        sig: &EventSigInfo,
        num_streams: usize,
        side_has_partition_keys: &[bool],
    ) -> SigFieldChoices {
        let mut out = Vec::new();
        for ((sig_id, path), spec) in &self.field_domain_specs {
            if *sig_id != sig.id {
                continue;
            }
            let Some((sort, _required)) = sig.fields.get(path) else {
                continue;
            };
            let any_valid =
                (0..num_streams).any(|s| sig.side_valid.get(s).copied().unwrap_or(false));
            let required_all_valid = any_valid
                && (0..num_streams).all(|s| {
                    !sig.side_valid.get(s).copied().unwrap_or(false)
                        || field_required_on_side(sig, s, path, self.mirror)
                });
            let mut choices = Vec::new();
            if !required_all_valid {
                choices.push(FieldChoice::Absent);
            }
            if let Some(w_id) = spec.weight_atom_id {
                if let Some(desc) = self.weight_atoms.get(w_id) {
                    for &w in &desc.allowed_weights {
                        choices.push(FieldChoice::WeightMatch(w));
                    }
                    if desc.can_fail_filter {
                        choices.push(FieldChoice::WeightFail);
                    }
                }
            } else if let Some(param) = &spec.param {
                choices.push(FieldChoice::EqParam(param.clone()));
                if !self.is_mirrored_partition_key_all_valid_sides(
                    sig,
                    path,
                    param,
                    num_streams,
                    side_has_partition_keys,
                ) {
                    choices.push(FieldChoice::OtherPresent);
                }
            } else if !spec.literals.is_empty() {
                for lit in &spec.literals {
                    choices.push(FieldChoice::EqLiteral(lit.clone()));
                }
                if !literals_exhaust_sort(&spec.literals, sort, sig, num_streams, self.universe) {
                    choices.push(FieldChoice::OtherPresent);
                }
            } else if spec.needs_presence || spec.is_lru_key {
                choices.push(FieldChoice::OtherPresent);
            }
            if !choices.is_empty() {
                out.push((path.clone(), choices));
            }
        }
        out
    }

    fn eval_atoms_for_combo(
        &self,
        sig_id: usize,
        fields: &[(Vec<String>, Vec<FieldChoice>)],
        combo: &[FieldChoice],
    ) -> (Vec<bool>, Vec<u64>) {
        let mut choice_map: BTreeMap<&[String], &FieldChoice> = BTreeMap::new();
        for ((path, _), ch) in fields.iter().zip(combo.iter()) {
            choice_map.insert(path.as_slice(), ch);
        }

        let mut weights = vec![0u64; self.weight_atoms.len()];
        for (w_id, desc) in self.weight_atoms.iter().enumerate() {
            if desc.sig_id == sig_id
                && let Some(FieldChoice::WeightMatch(w)) =
                    choice_map.get(desc.field_path.as_slice())
            {
                weights[w_id] = *w;
            }
        }

        let mut atoms = vec![false; self.atoms.len()];
        for (atom_id, desc) in self.atoms.iter().enumerate() {
            atoms[atom_id] = match desc {
                CompiledAtomDesc::Predicate {
                    sig_id: p_sig,
                    field_matchers,
                } => {
                    if *p_sig != sig_id {
                        false
                    } else {
                        field_matchers.iter().all(|(path, matcher)| {
                            let Some(ch) = choice_map.get(path.as_slice()) else {
                                return matches!(matcher, CompiledFieldMatcher::Present);
                            };
                            match (matcher, ch) {
                                (CompiledFieldMatcher::Present, FieldChoice::Absent) => false,
                                (CompiledFieldMatcher::Present, _) => true,
                                (
                                    CompiledFieldMatcher::EqLiteral(lit),
                                    FieldChoice::EqLiteral(chosen),
                                ) => lit == chosen,
                                (
                                    CompiledFieldMatcher::EqParam(param),
                                    FieldChoice::EqParam(chosen),
                                ) => param == chosen,
                                _ => false,
                            }
                        })
                    }
                }
                CompiledAtomDesc::WeightFilter {
                    sig_id: w_sig,
                    field_path,
                    ..
                } => {
                    *w_sig == sig_id
                        && matches!(
                            choice_map.get(field_path.as_slice()),
                            Some(FieldChoice::WeightMatch(_))
                        )
                }
            };
        }

        (atoms, weights)
    }

    fn is_mirrored_partition_key_on_side(
        &self,
        sig: &EventSigInfo,
        side: usize,
        path: &[String],
        param: &FixedParamRef,
        side_has_partition_keys: &[bool],
    ) -> bool {
        if self.mirror != MirrorMode::Strict {
            return false;
        }
        if !sig.side_valid.get(side).copied().unwrap_or(false) {
            return false;
        }
        if self
            .universe
            .side_unlogged_isolation
            .get(side)
            .copied()
            .unwrap_or(false)
        {
            return false;
        }
        if !field_mirrors_param_on_side(sig, side, path, param) {
            return false;
        }
        let explicit_pks = self
            .universe
            .side_partition_keys
            .get(side)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let is_pk = if !explicit_pks.is_empty() {
            explicit_pks.iter().any(|pk| pk.as_slice() == path)
        } else {
            side_has_partition_keys.get(side).copied().unwrap_or(false)
                && side_universal_symmetric_pins(self.universe, side)
                    .iter()
                    .any(|(fp, is_scope, tp)| {
                        fp.as_slice() == path && pin_tuple_mirrors_param(*is_scope, tp, param)
                    })
        };
        if !is_pk || self.universe.current_decision_sigs.is_empty() {
            return false;
        }
        let mut any_valid_cur = false;
        for &cur_id in &self.universe.current_decision_sigs {
            let Some(cur_sig) = self.universe.signatures.get(cur_id) else {
                continue;
            };
            if cur_sig.side_valid.get(side).copied().unwrap_or(false) {
                any_valid_cur = true;
                if !field_mirrors_param_on_side(cur_sig, side, path, param) {
                    return false;
                }
            }
        }
        any_valid_cur
    }

    fn is_mirrored_partition_key_all_valid_sides(
        &self,
        sig: &EventSigInfo,
        path: &[String],
        param: &FixedParamRef,
        num_streams: usize,
        side_has_partition_keys: &[bool],
    ) -> bool {
        let mut any_valid = false;
        for s in 0..num_streams {
            if sig.side_valid.get(s).copied().unwrap_or(false) {
                any_valid = true;
                if !self.is_mirrored_partition_key_on_side(
                    sig,
                    s,
                    path,
                    param,
                    side_has_partition_keys,
                ) {
                    return false;
                }
            }
        }
        any_valid
    }

    fn combo_respects_visible_partition_mirror(
        &self,
        sig: &EventSigInfo,
        side: usize,
        fields: &[(Vec<String>, Vec<FieldChoice>)],
        combo: &[FieldChoice],
        side_has_partition_keys: &[bool],
    ) -> bool {
        if self.mirror != MirrorMode::Strict {
            return true;
        }
        for ((path, _), ch) in fields.iter().zip(combo.iter()) {
            if let FieldChoice::OtherPresent = ch
                && let Some(spec) = self.field_domain_specs.get(&(sig.id, path.clone()))
                && let Some(param) = &spec.param
                && self.is_mirrored_partition_key_on_side(
                    sig,
                    side,
                    path,
                    param,
                    side_has_partition_keys,
                )
            {
                return false;
            }
        }
        true
    }

    fn combo_respects_terminal_mirror(
        &self,
        sig: &EventSigInfo,
        num_streams: usize,
        fields: &[(Vec<String>, Vec<FieldChoice>)],
        combo: &[FieldChoice],
    ) -> bool {
        if self.mirror != MirrorMode::Strict {
            return true;
        }
        for ((path, _), ch) in fields.iter().zip(combo.iter()) {
            if matches!(ch, FieldChoice::OtherPresent | FieldChoice::Absent)
                && let Some(spec) = self.field_domain_specs.get(&(sig.id, path.clone()))
                && let Some(param) = &spec.param
                && field_mirrors_param_all_valid_sides(sig, num_streams, path, param)
            {
                return false;
            }
        }
        true
    }

    fn implicit_partition_anchor(
        &self,
        sig: &EventSigInfo,
        side: usize,
        path: &[String],
        src: &EffectiveMirrorSource,
        side_has_partition_keys: &[bool],
    ) -> Option<ImplicitPartitionAnchor> {
        if self.engine_mode != EngineMode::Partitioned || self.mirror != MirrorMode::Strict {
            return None;
        }
        if !sig.side_valid.get(side).copied().unwrap_or(false)
            || self
                .universe
                .side_unlogged_isolation
                .get(side)
                .copied()
                .unwrap_or(false)
        {
            return None;
        }
        let param = mirror_source_to_fixed_param(src);
        if self.is_mirrored_partition_key_on_side(sig, side, path, &param, side_has_partition_keys)
        {
            return Some(ImplicitPartitionAnchor::Param(param));
        }
        let is_explicit_pk = self
            .universe
            .side_partition_keys
            .get(side)
            .is_some_and(|pks| pks.iter().any(|pk| pk.as_slice() == path));
        if is_explicit_pk {
            Some(ImplicitPartitionAnchor::Opaque)
        } else {
            None
        }
    }

    fn check_same_mirror_source_compatibility(
        &self,
        sig: &EventSigInfo,
        num_streams: usize,
        side_has_partition_keys: &[bool],
    ) -> std::result::Result<(), ClockMonitorReject> {
        if self.mirror != MirrorMode::Strict {
            return Ok(());
        }
        enum MirrorEntry<'a> {
            Tracked(&'a FieldDomainSpec),
            Implicit(ImplicitPartitionAnchor),
        }
        for s in 0..num_streams {
            if !sig.side_valid.get(s).copied().unwrap_or(false) {
                continue;
            }
            for (src, group) in same_mirror_source_groups(sig, s) {
                if group.len() < 2 {
                    continue;
                }
                let mut entries: Vec<(Vec<String>, MirrorEntry<'_>)> = Vec::new();
                for p in group {
                    let implicit =
                        self.implicit_partition_anchor(sig, s, &p, &src, side_has_partition_keys);
                    if let Some(spec) = self.field_domain_specs.get(&(sig.id, p.clone())) {
                        if let Some(imp) = implicit {
                            if spec.is_lru_key {
                                return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                                    detail: format!(
                                        "partition key field `{}` on sig#{} cannot act as an unrestricted LRU distinct key under EngineMode::Partitioned and MirrorMode::Strict",
                                        p.join("."),
                                        sig.id,
                                    ),
                                });
                            }
                            if spec_is_presence_only(spec) {
                                entries.push((p, MirrorEntry::Implicit(imp)));
                                continue;
                            }
                        }
                        entries.push((p, MirrorEntry::Tracked(spec)));
                    } else if let Some(imp) = implicit {
                        entries.push((p, MirrorEntry::Implicit(imp)));
                    }
                }
                for (i, (p1, e1)) in entries.iter().enumerate() {
                    for (p2, e2) in entries.iter().skip(i + 1) {
                        let compatible = match (e1, e2) {
                            (MirrorEntry::Tracked(sp1), MirrorEntry::Tracked(sp2)) => {
                                if spec_is_presence_only(sp1) || spec_is_presence_only(sp2) {
                                    true
                                } else {
                                    let both_same_param = sp1.param.is_some()
                                        && sp1.param == sp2.param
                                        && sp1.literals.is_empty()
                                        && sp2.literals.is_empty()
                                        && sp1.weight_atom_id.is_none()
                                        && sp2.weight_atom_id.is_none()
                                        && !sp1.is_lru_key
                                        && !sp2.is_lru_key;
                                    let both_literals_only = !sp1.literals.is_empty()
                                        && !sp2.literals.is_empty()
                                        && sp1.param.is_none()
                                        && sp2.param.is_none()
                                        && sp1.weight_atom_id.is_none()
                                        && sp2.weight_atom_id.is_none()
                                        && !sp1.is_lru_key
                                        && !sp2.is_lru_key;
                                    both_same_param || both_literals_only
                                }
                            }
                            (
                                MirrorEntry::Implicit(ImplicitPartitionAnchor::Param(pa)),
                                MirrorEntry::Tracked(sp),
                            )
                            | (
                                MirrorEntry::Tracked(sp),
                                MirrorEntry::Implicit(ImplicitPartitionAnchor::Param(pa)),
                            ) => {
                                spec_is_presence_only(sp)
                                    || (sp.param.as_ref() == Some(pa)
                                        && sp.literals.is_empty()
                                        && sp.weight_atom_id.is_none()
                                        && !sp.is_lru_key)
                            }
                            (
                                MirrorEntry::Implicit(ImplicitPartitionAnchor::Opaque),
                                MirrorEntry::Tracked(sp),
                            )
                            | (
                                MirrorEntry::Tracked(sp),
                                MirrorEntry::Implicit(ImplicitPartitionAnchor::Opaque),
                            ) => spec_is_presence_only(sp),
                            (
                                MirrorEntry::Implicit(ImplicitPartitionAnchor::Param(pa)),
                                MirrorEntry::Implicit(ImplicitPartitionAnchor::Param(pb)),
                            ) => pa == pb,
                            (MirrorEntry::Implicit(_), MirrorEntry::Implicit(_)) => true,
                        };
                        if !compatible {
                            return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                                detail: format!(
                                    "fields `{}` and `{}` on sig#{} share an effective MirrorSource with incompatible matchers under MirrorMode::Strict",
                                    p1.join("."),
                                    p2.join("."),
                                    sig.id,
                                ),
                            });
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn combo_respects_same_mirror_source(
        &self,
        sig: &EventSigInfo,
        side: usize,
        fields: &[(Vec<String>, Vec<FieldChoice>)],
        combo: &[FieldChoice],
        side_has_partition_keys: &[bool],
    ) -> bool {
        if self.mirror != MirrorMode::Strict {
            return true;
        }
        let groups = same_mirror_source_groups(sig, side);
        if groups.values().all(|g| g.len() < 2) {
            return true;
        }
        let choice_map: BTreeMap<&[String], &FieldChoice> = fields
            .iter()
            .zip(combo.iter())
            .map(|((path, _), ch)| (path.as_slice(), ch))
            .collect();
        let empty_enums = BTreeMap::new();
        let enums_side = self
            .universe
            .side_enum_entities
            .get(&side)
            .unwrap_or(&empty_enums);
        for (src, group) in &groups {
            if group.len() < 2 {
                continue;
            }
            let any_present = group.iter().any(|p| {
                choice_map
                    .get(p.as_slice())
                    .is_some_and(|ch| !matches!(ch, FieldChoice::Absent))
                    || field_directly_required_on_side(sig, side, p, self.mirror)
            });
            let any_absent = group.iter().any(|p| {
                choice_map
                    .get(p.as_slice())
                    .is_some_and(|ch| matches!(ch, FieldChoice::Absent))
            });
            if any_present && any_absent {
                return false;
            }
            if any_present {
                // R4 Minor 3: when any tracked field in a same-mirror-source group picks
                // `OtherPresent`, the shared value must lie outside all excluded literals of
                // `OtherPresent` members while also inhabiting every (possibly untracked)
                // narrower closed-enum sibling sort in the group.
                let mut group_excluded: BTreeSet<ScalarLiteral> = BTreeSet::new();
                for p in group {
                    if matches!(
                        choice_map.get(p.as_slice()).copied(),
                        Some(FieldChoice::OtherPresent)
                    ) && let Some(spec) = self.field_domain_specs.get(&(sig.id, p.clone()))
                    {
                        group_excluded.extend(spec.literals.iter().cloned());
                    }
                }
                for (i, p1) in group.iter().enumerate() {
                    let s1 = side_field_sort(sig, side, p1);
                    let ch1 = choice_map.get(p1.as_slice()).copied();
                    for p2 in group.iter().skip(i + 1) {
                        let s2 = side_field_sort(sig, side, p2);
                        if let (Some(a), Some(b)) = (s1, s2) {
                            if sorts_disjoint(a, b, enums_side, enums_side) {
                                return false;
                            }
                            if !group_excluded.is_empty()
                                && !sorts_have_common_value_outside(
                                    a,
                                    b,
                                    &group_excluded,
                                    side,
                                    self.universe,
                                )
                            {
                                return false;
                            }
                        }
                        if let (Some(FieldChoice::EqLiteral(l1)), Some(b)) = (ch1, s2)
                            && !literal_compatible_with_sort(l1, b, side, self.universe)
                        {
                            return false;
                        }
                        if let (Some(FieldChoice::EqLiteral(l2)), Some(a)) =
                            (choice_map.get(p2.as_slice()).copied(), s1)
                            && !literal_compatible_with_sort(l2, a, side, self.universe)
                        {
                            return false;
                        }
                    }
                }
            }
            let mut tracked: Vec<(
                &[String],
                std::borrow::Cow<'_, FieldChoice>,
                Option<FieldDomainSpec>,
            )> = Vec::new();
            let mut has_opaque_pk = false;
            for p in group {
                if let Some(&ch) = choice_map.get(p.as_slice()) {
                    tracked.push((
                        p.as_slice(),
                        std::borrow::Cow::Borrowed(ch),
                        self.field_domain_specs.get(&(sig.id, p.clone())).cloned(),
                    ));
                } else if let Some(imp) =
                    self.implicit_partition_anchor(sig, side, p, src, side_has_partition_keys)
                {
                    match imp {
                        ImplicitPartitionAnchor::Param(pk_param) => {
                            tracked.push((
                                p.as_slice(),
                                std::borrow::Cow::Owned(FieldChoice::EqParam(pk_param.clone())),
                                Some(FieldDomainSpec {
                                    needs_presence: true,
                                    param: Some(pk_param),
                                    ..FieldDomainSpec::default()
                                }),
                            ));
                        }
                        ImplicitPartitionAnchor::Opaque => {
                            has_opaque_pk = true;
                        }
                    }
                }
            }
            if has_opaque_pk
                && tracked.iter().any(|(_, ch, sp)| match ch.as_ref() {
                    FieldChoice::Absent
                    | FieldChoice::EqLiteral(_)
                    | FieldChoice::EqParam(_)
                    | FieldChoice::WeightMatch(_)
                    | FieldChoice::WeightFail => true,
                    FieldChoice::OtherPresent => sp.as_ref().is_some_and(|s| {
                        s.param.is_some()
                            || s.is_lru_key
                            || !s.literals.is_empty()
                            || s.weight_atom_id.is_some()
                    }),
                })
            {
                return false;
            }
            for (i, (p1, ch1, sp1)) in tracked.iter().enumerate() {
                let sort1 = side_field_sort(sig, side, p1);
                for (p2, ch2, sp2) in tracked.iter().skip(i + 1) {
                    let sort2 = side_field_sort(sig, side, p2);
                    match (ch1.as_ref(), ch2.as_ref()) {
                        (FieldChoice::Absent, FieldChoice::Absent) => {}
                        (FieldChoice::Absent, _) | (_, FieldChoice::Absent) => return false,
                        (FieldChoice::EqLiteral(l1), FieldChoice::EqLiteral(l2)) => {
                            if l1 != l2 {
                                return false;
                            }
                        }
                        (FieldChoice::EqLiteral(l1), FieldChoice::OtherPresent) => {
                            if sp2.as_ref().is_some_and(|s| s.literals.contains(l1)) {
                                return false;
                            }
                            if let Some(s2) = sort2
                                && !literal_compatible_with_sort(l1, s2, side, self.universe)
                            {
                                return false;
                            }
                        }
                        (FieldChoice::OtherPresent, FieldChoice::EqLiteral(l2)) => {
                            if sp1.as_ref().is_some_and(|s| s.literals.contains(l2)) {
                                return false;
                            }
                            if let Some(s1) = sort1
                                && !literal_compatible_with_sort(l2, s1, side, self.universe)
                            {
                                return false;
                            }
                        }
                        (FieldChoice::EqParam(pa), FieldChoice::EqParam(pb)) => {
                            if pa != pb {
                                return false;
                            }
                            if let (Some(s1), Some(s2)) = (sort1, sort2)
                                && sorts_disjoint(s1, s2, enums_side, enums_side)
                            {
                                return false;
                            }
                        }
                        (FieldChoice::EqParam(_), FieldChoice::EqLiteral(_))
                        | (FieldChoice::EqLiteral(_), FieldChoice::EqParam(_)) => {
                            return false;
                        }
                        (FieldChoice::EqParam(_), FieldChoice::OtherPresent) => {
                            if sp2
                                .as_ref()
                                .is_some_and(|s| s.param.is_some() || s.is_lru_key)
                            {
                                return false;
                            }
                            if let (Some(s1), Some(s2)) = (sort1, sort2)
                                && sorts_disjoint(s1, s2, enums_side, enums_side)
                            {
                                return false;
                            }
                        }
                        (FieldChoice::OtherPresent, FieldChoice::EqParam(_)) => {
                            if sp1
                                .as_ref()
                                .is_some_and(|s| s.param.is_some() || s.is_lru_key)
                            {
                                return false;
                            }
                            if let (Some(s1), Some(s2)) = (sort1, sort2)
                                && sorts_disjoint(s1, s2, enums_side, enums_side)
                            {
                                return false;
                            }
                        }
                        (FieldChoice::OtherPresent, FieldChoice::OtherPresent) => {
                            if let (Some(s1), Some(s2)) = (sort1, sort2) {
                                let mut excluded = BTreeSet::new();
                                if let Some(spec1) = sp1 {
                                    excluded.extend(spec1.literals.iter().cloned());
                                }
                                if let Some(spec2) = sp2 {
                                    excluded.extend(spec2.literals.iter().cloned());
                                }
                                if !sorts_have_common_value_outside(
                                    s1,
                                    s2,
                                    &excluded,
                                    side,
                                    self.universe,
                                ) {
                                    return false;
                                }
                            }
                        }
                        _ => {
                            if let (Some(s1), Some(s2)) = (sort1, sort2)
                                && sorts_disjoint(s1, s2, enums_side, enums_side)
                            {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        true
    }
}

#[derive(Debug, Clone)]
enum FieldChoice {
    Absent,
    EqLiteral(ScalarLiteral),
    EqParam(FixedParamRef),
    OtherPresent,
    WeightMatch(u64),
    WeightFail,
}

#[allow(clippy::too_many_arguments)]
fn push_dedup_letter(
    letters: &mut Vec<MonitorLetter>,
    seen: &mut HashMap<LetterDedupKey, usize>,
    sig_id: usize,
    label: &str,
    atoms: &[bool],
    weights: &[u64],
    mut vis_masks: Vec<u8>,
    can_be_history: bool,
    can_be_terminal: bool,
) -> std::result::Result<(), ClockMonitorReject> {
    vis_masks.sort_unstable();
    vis_masks.dedup();
    let key = (
        atoms.to_vec(),
        weights.to_vec(),
        vis_masks.clone(),
        can_be_history,
        can_be_terminal,
    );
    if seen.contains_key(&key) {
        return Ok(());
    }
    if letters.len() >= MAX_COMPILED_ALPHABET {
        return Err(ClockMonitorReject::AlphabetTooLarge {
            estimated: letters.len() + 1,
            max: MAX_COMPILED_ALPHABET,
        });
    }
    let id = letters.len();
    seen.insert(key, id);
    letters.push(MonitorLetter {
        id,
        label: format!("{label}#{id}"),
        sig_id: Some(sig_id),
        atoms: atoms.to_vec(),
        weights: weights.to_vec(),
        allowed_vis_masks: vis_masks,
        can_be_history,
        can_be_terminal,
    });
    Ok(())
}

fn enumerate_field_choices(
    fields: &[(Vec<String>, Vec<FieldChoice>)],
    depth: usize,
    cur: &mut Vec<FieldChoice>,
    out: &mut Vec<Vec<FieldChoice>>,
) {
    if depth == fields.len() {
        out.push(cur.clone());
        return;
    }
    for ch in &fields[depth].1 {
        cur.push(ch.clone());
        enumerate_field_choices(fields, depth + 1, cur, out);
        cur.pop();
    }
}

fn pin_is_symmetric(pin: &EventPin) -> bool {
    match pin.root() {
        EventPinRoot::Context => true,
        EventPinRoot::Scope => matches!(
            pin.target_path(),
            [root] if root == "principal" || root == "resource"
        ),
    }
}

fn pin_tuple_mirrors_param(is_scope: bool, target_path: &[String], param: &FixedParamRef) -> bool {
    match (is_scope, param) {
        (false, FixedParamRef::Context(cpath)) => target_path == cpath.as_slice(),
        (true, FixedParamRef::Scope(spath)) => {
            matches!(target_path, [root] if root == "principal" || root == "resource")
                && target_path == spath.as_slice()
        }
        _ => false,
    }
}

fn pin_mirrors_param(pin: &EventPin, param: &FixedParamRef) -> bool {
    pin_tuple_mirrors_param(pin.root() == EventPinRoot::Scope, pin.target_path(), param)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ImplicitPartitionAnchor {
    Param(FixedParamRef),
    Opaque,
}

fn mirror_source_to_fixed_param(src: &EffectiveMirrorSource) -> FixedParamRef {
    match src {
        EffectiveMirrorSource::Principal => FixedParamRef::Scope(vec!["principal".to_string()]),
        EffectiveMirrorSource::Resource => FixedParamRef::Scope(vec!["resource".to_string()]),
        EffectiveMirrorSource::Context(p) => FixedParamRef::Context(p.clone()),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum EffectiveMirrorSource {
    Principal,
    Resource,
    Context(Vec<String>),
}

fn side_declares_field(sig: &EventSigInfo, side: usize, path: &[String]) -> bool {
    if !sig.side_field_sorts.is_empty() {
        sig.side_field_sorts
            .get(&side)
            .is_some_and(|m| m.contains_key(path))
    } else {
        sig.fields.contains_key(path)
    }
}

fn side_field_sort<'a>(
    sig: &'a EventSigInfo,
    side: usize,
    path: &[String],
) -> Option<&'a TemporalSort> {
    if !sig.side_field_sorts.is_empty() {
        sig.side_field_sorts.get(&side).and_then(|m| m.get(path))
    } else {
        sig.fields.get(path).map(|(s, _)| s)
    }
}

fn pin_effective_mirror_source(pin: &EventPin) -> Option<EffectiveMirrorSource> {
    match pin.root() {
        EventPinRoot::Context => Some(EffectiveMirrorSource::Context(pin.target_path().to_vec())),
        EventPinRoot::Scope => match pin.target_path() {
            [root] if root == "principal" => Some(EffectiveMirrorSource::Principal),
            [root] if root == "resource" => Some(EffectiveMirrorSource::Resource),
            _ => None,
        },
    }
}

fn effective_side_mirrors(
    sig: &EventSigInfo,
    side: usize,
) -> BTreeSet<(Vec<String>, EffectiveMirrorSource)> {
    let pins = sig.side_pins.get(side).map(Vec::as_slice).unwrap_or(&[]);
    let mut mirrors: BTreeSet<(Vec<String>, EffectiveMirrorSource)> = pins
        .iter()
        .filter_map(|p| pin_effective_mirror_source(p).map(|src| (p.field_path().to_vec(), src)))
        .collect();
    for (field_name, src) in [
        ("callerPrincipal", EffectiveMirrorSource::Principal),
        ("callerResource", EffectiveMirrorSource::Resource),
    ] {
        let path = vec![field_name.to_string()];
        if side_declares_field(sig, side, &path)
            && !pins.iter().any(|p| p.field_path() == path.as_slice())
        {
            mirrors.insert((path, src));
        }
    }
    mirrors
}

pub(super) fn same_mirror_source_groups(
    sig: &EventSigInfo,
    side: usize,
) -> BTreeMap<EffectiveMirrorSource, Vec<Vec<String>>> {
    let mut groups: BTreeMap<EffectiveMirrorSource, Vec<Vec<String>>> = BTreeMap::new();
    for (path, src) in effective_side_mirrors(sig, side) {
        let entry = groups.entry(src).or_default();
        if !entry.contains(&path) {
            entry.push(path);
        }
    }
    groups
}

fn spec_is_presence_only(spec: &FieldDomainSpec) -> bool {
    spec.literals.is_empty()
        && spec.param.is_none()
        && spec.weight_atom_id.is_none()
        && !spec.is_lru_key
}

fn sorts_have_common_value_outside(
    sort_a: &TemporalSort,
    sort_b: &TemporalSort,
    excluded: &BTreeSet<ScalarLiteral>,
    side: usize,
    universe: &EventUniverse,
) -> bool {
    let empty_enums = BTreeMap::new();
    let enums_side = universe
        .side_enum_entities
        .get(&side)
        .unwrap_or(&empty_enums);
    if sorts_disjoint(sort_a, sort_b, enums_side, enums_side) {
        return false;
    }
    match (sort_a, sort_b) {
        (TemporalSort::Bool, TemporalSort::Bool) => {
            !(excluded.contains(&ScalarLiteral::Bool(false))
                && excluded.contains(&ScalarLiteral::Bool(true)))
        }
        (
            TemporalSort::Entity { allowed_types: at },
            TemporalSort::Entity { allowed_types: bt },
        ) if !at.is_empty() && !bt.is_empty() => {
            let set_b: BTreeSet<&str> = bt.iter().map(String::as_str).collect();
            at.iter().any(|ty| {
                if !set_b.contains(ty.as_str()) {
                    return false;
                }
                match stream_enum_choices_for_type(ty, side, universe) {
                    None => true,
                    Some(choices) => choices.iter().any(|id| {
                        !excluded.contains(&ScalarLiteral::Entity {
                            ty: ty.clone(),
                            id: id.clone(),
                        })
                    }),
                }
            })
        }
        (
            TemporalSort::Entity { allowed_types: at },
            TemporalSort::Entity { allowed_types: bt },
        ) if !at.is_empty() || !bt.is_empty() => {
            let finite_types = if !at.is_empty() { at } else { bt };
            finite_types.iter().any(
                |ty| match stream_enum_choices_for_type(ty, side, universe) {
                    None => true,
                    Some(choices) => choices.iter().any(|id| {
                        !excluded.contains(&ScalarLiteral::Entity {
                            ty: ty.clone(),
                            id: id.clone(),
                        })
                    }),
                },
            )
        }
        _ => true,
    }
}

fn field_mirrors_param_on_side(
    sig: &EventSigInfo,
    side: usize,
    path: &[String],
    param: &FixedParamRef,
) -> bool {
    if !side_declares_field(sig, side, path) {
        return false;
    }
    let pins = sig.side_pins.get(side).map(Vec::as_slice).unwrap_or(&[]);
    if pins.iter().any(|p| p.field_path() == path) {
        return pins
            .iter()
            .any(|p| p.field_path() == path && pin_mirrors_param(p, param));
    }
    match param {
        FixedParamRef::Scope(spath) => {
            (spath.as_slice() == ["principal"] && path == ["callerPrincipal"])
                || (spath.as_slice() == ["resource"] && path == ["callerResource"])
        }
        FixedParamRef::Context(_) => false,
    }
}

fn field_mirrors_param_all_valid_sides(
    sig: &EventSigInfo,
    num_streams: usize,
    path: &[String],
    param: &FixedParamRef,
) -> bool {
    let mut any_valid = false;
    for s in 0..num_streams {
        if sig.side_valid.get(s).copied().unwrap_or(false) {
            any_valid = true;
            if !field_mirrors_param_on_side(sig, s, path, param) {
                return false;
            }
        }
    }
    any_valid
}

fn side_pins_canonical(sig: &EventSigInfo, side: usize) -> BTreeSet<(&[String], bool, &[String])> {
    sig.side_pins
        .get(side)
        .into_iter()
        .flatten()
        .map(|p| {
            (
                p.field_path(),
                p.root() == EventPinRoot::Scope,
                p.target_path(),
            )
        })
        .collect()
}

type SymmetricPinKey = (Vec<String>, bool, Vec<String>);

fn side_universal_symmetric_pins(
    universe: &EventUniverse,
    side: usize,
) -> BTreeSet<SymmetricPinKey> {
    let mut common: Option<BTreeSet<SymmetricPinKey>> = None;
    for sig in &universe.signatures {
        if !sig.side_valid.get(side).copied().unwrap_or(false) {
            continue;
        }
        let pins: BTreeSet<SymmetricPinKey> = sig
            .side_pins
            .get(side)
            .into_iter()
            .flatten()
            .filter(|p| pin_is_symmetric(p))
            .map(|p| {
                (
                    p.field_path().to_vec(),
                    p.root() == EventPinRoot::Scope,
                    p.target_path().to_vec(),
                )
            })
            .collect();
        common = match common {
            None => Some(pins),
            Some(prev) => Some(prev.intersection(&pins).cloned().collect()),
        };
    }
    common.unwrap_or_default()
}

fn temporal_sorts_equal(a: &TemporalSort, b: &TemporalSort) -> bool {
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

fn side_field_sorts_equal(
    a: &BTreeMap<Vec<String>, TemporalSort>,
    b: &BTreeMap<Vec<String>, TemporalSort>,
) -> bool {
    a.len() == b.len()
        && a.iter()
            .all(|(k, va)| b.get(k).is_some_and(|vb| temporal_sorts_equal(va, vb)))
}

fn enum_maps_equal(a: &BTreeMap<String, Vec<String>>, b: &BTreeMap<String, Vec<String>>) -> bool {
    a.len() == b.len()
        && a.iter().all(|(k, va)| {
            b.get(k).is_some_and(|vb| {
                let sa: BTreeSet<&str> = va.iter().map(String::as_str).collect();
                let sb: BTreeSet<&str> = vb.iter().map(String::as_str).collect();
                sa == sb
            })
        })
}

fn param_is_guaranteed_present_on_stream(
    universe: &EventUniverse,
    stream: usize,
    param: &FixedParamRef,
) -> bool {
    match param {
        FixedParamRef::Scope(spath) => {
            matches!(spath.as_slice(), [root] if root == "principal" || root == "resource")
        }
        FixedParamRef::Context(cpath) => {
            if !matches!(cpath.first().map(String::as_str), Some("input" | "output")) {
                return false;
            }
            if universe.current_decision_sigs.is_empty() {
                return false;
            }
            let mut any_valid_cur = false;
            for &cur_id in &universe.current_decision_sigs {
                let Some(cur_sig) = universe.signatures.get(cur_id) else {
                    return false;
                };
                if !cur_sig.side_valid.get(stream).copied().unwrap_or(false) {
                    continue;
                }
                any_valid_cur = true;
                let required = if !cur_sig.side_required_fields.is_empty() {
                    cur_sig
                        .side_required_fields
                        .get(&stream)
                        .is_some_and(|req_set| req_set.contains(cpath))
                } else {
                    cur_sig.fields.get(cpath).is_some_and(|(_, req)| *req)
                };
                if !required {
                    return false;
                }
            }
            any_valid_cur
        }
    }
}

fn field_directly_required_on_side(
    sig: &EventSigInfo,
    side: usize,
    path: &[String],
    mirror: MirrorMode,
) -> bool {
    let schema_req = if !sig.side_required_fields.is_empty() {
        sig.side_required_fields
            .get(&side)
            .is_some_and(|req_set| req_set.contains(path))
    } else {
        sig.fields.get(path).is_some_and(|(_, req)| *req)
    };
    if schema_req {
        return true;
    }
    if mirror != MirrorMode::Unchecked {
        return sig
            .side_pins
            .get(side)
            .is_some_and(|pins| pins.iter().any(|p| p.field_path() == path));
    }
    false
}

fn field_required_on_side(
    sig: &EventSigInfo,
    side: usize,
    path: &[String],
    mirror: MirrorMode,
) -> bool {
    if field_directly_required_on_side(sig, side, path, mirror) {
        return true;
    }
    if mirror == MirrorMode::Strict {
        return effective_required_fields(sig, side, mirror).contains(path);
    }
    false
}

fn effective_required_fields(
    sig: &EventSigInfo,
    side: usize,
    mirror: MirrorMode,
) -> BTreeSet<Vec<String>> {
    let mut out: BTreeSet<Vec<String>> = if !sig.side_required_fields.is_empty() {
        sig.side_required_fields
            .get(&side)
            .cloned()
            .unwrap_or_default()
    } else {
        sig.fields
            .iter()
            .filter(|(_, (_, req))| *req)
            .map(|(path, _)| path.clone())
            .collect()
    };
    if mirror != MirrorMode::Unchecked
        && let Some(pins) = sig.side_pins.get(side)
    {
        for p in pins {
            out.insert(p.field_path().to_vec());
        }
    }
    if mirror == MirrorMode::Strict {
        let groups = same_mirror_source_groups(sig, side);
        let mut changed = true;
        while changed {
            changed = false;
            for group in groups.values() {
                if group.len() >= 2 && group.iter().any(|p| out.contains(p)) {
                    for p in group {
                        if out.insert(p.clone()) {
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    out
}

fn combo_respects_side_required_fields(
    sig: &EventSigInfo,
    side: usize,
    mirror: MirrorMode,
    fields: &[(Vec<String>, Vec<FieldChoice>)],
    combo: &[FieldChoice],
) -> bool {
    for ((path, _), ch) in fields.iter().zip(combo.iter()) {
        if matches!(ch, FieldChoice::Absent) && field_required_on_side(sig, side, path, mirror) {
            return false;
        }
    }
    true
}

fn combo_respects_side_literals(
    sig: &EventSigInfo,
    side: usize,
    universe: &EventUniverse,
    fields: &[(Vec<String>, Vec<FieldChoice>)],
    combo: &[FieldChoice],
) -> bool {
    for ((path, _), ch) in fields.iter().zip(combo.iter()) {
        if let FieldChoice::EqLiteral(lit) = ch
            && let Some(sort) = side_field_sort(sig, side, path)
            && !literal_compatible_with_sort(lit, sort, side, universe)
        {
            return false;
        }
    }
    true
}

fn entity_type_values_subset(
    ty: &str,
    sub_enums: &BTreeMap<String, Vec<String>>,
    sup_enums: &BTreeMap<String, Vec<String>>,
) -> bool {
    match (sub_enums.get(ty), sup_enums.get(ty)) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(ms), Some(mp)) => {
            let sup_set: BTreeSet<&str> = mp.iter().map(String::as_str).collect();
            ms.iter().all(|m| sup_set.contains(m.as_str()))
        }
    }
}

fn entity_type_values_overlap(
    ty: &str,
    enums_a: &BTreeMap<String, Vec<String>>,
    enums_b: &BTreeMap<String, Vec<String>>,
) -> bool {
    match (enums_a.get(ty), enums_b.get(ty)) {
        (Some(ma), Some(mb)) => {
            let set_b: BTreeSet<&str> = mb.iter().map(String::as_str).collect();
            ma.iter().any(|m| set_b.contains(m.as_str()))
        }
        (Some(ma), None) => !ma.is_empty(),
        (None, Some(mb)) => !mb.is_empty(),
        (None, None) => true,
    }
}

fn enum_maps_subset(
    sub_enums: &BTreeMap<String, Vec<String>>,
    sup_enums: &BTreeMap<String, Vec<String>>,
) -> bool {
    sup_enums
        .keys()
        .all(|ty| entity_type_values_subset(ty, sub_enums, sup_enums))
}

fn sort_subset_of(
    sub: &TemporalSort,
    sup: &TemporalSort,
    sub_enums: &BTreeMap<String, Vec<String>>,
    sup_enums: &BTreeMap<String, Vec<String>>,
) -> bool {
    match (sub, sup) {
        (TemporalSort::Bool, TemporalSort::Bool)
        | (TemporalSort::Int, TemporalSort::Int)
        | (TemporalSort::Decimal, TemporalSort::Decimal)
        | (TemporalSort::String, TemporalSort::String) => true,
        (
            TemporalSort::Entity { allowed_types: at },
            TemporalSort::Entity { allowed_types: bt },
        ) => {
            if bt.is_empty() {
                if at.is_empty() {
                    enum_maps_subset(sub_enums, sup_enums)
                } else {
                    at.iter()
                        .all(|ty| entity_type_values_subset(ty, sub_enums, sup_enums))
                }
            } else if at.is_empty() {
                false
            } else {
                let sup_set: BTreeSet<&str> = bt.iter().map(String::as_str).collect();
                at.iter().all(|ty| {
                    sup_set.contains(ty.as_str())
                        && entity_type_values_subset(ty, sub_enums, sup_enums)
                })
            }
        }
        _ => false,
    }
}

fn sorts_disjoint(
    a: &TemporalSort,
    b: &TemporalSort,
    enums_a: &BTreeMap<String, Vec<String>>,
    enums_b: &BTreeMap<String, Vec<String>>,
) -> bool {
    match (a, b) {
        (TemporalSort::Bool, TemporalSort::Bool)
        | (TemporalSort::Int, TemporalSort::Int)
        | (TemporalSort::Decimal, TemporalSort::Decimal)
        | (TemporalSort::String, TemporalSort::String) => false,
        (
            TemporalSort::Entity { allowed_types: at },
            TemporalSort::Entity { allowed_types: bt },
        ) => {
            if at.is_empty() && bt.is_empty() {
                false
            } else if at.is_empty() {
                !bt.iter()
                    .any(|ty| entity_type_values_overlap(ty, enums_a, enums_b))
            } else if bt.is_empty() {
                !at.iter()
                    .any(|ty| entity_type_values_overlap(ty, enums_a, enums_b))
            } else {
                let set_b: BTreeSet<&str> = bt.iter().map(String::as_str).collect();
                !at.iter().any(|ty| {
                    set_b.contains(ty.as_str()) && entity_type_values_overlap(ty, enums_a, enums_b)
                })
            }
        }
        _ => true,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DualConformanceRel {
    can_be_0_only: bool,
    can_be_1_only: bool,
    can_be_both: bool,
}

#[derive(Default)]
struct ComboFieldFacts<'a> {
    present: BTreeSet<&'a [String]>,
    absent: BTreeSet<&'a [String]>,
    literals: BTreeMap<&'a [String], &'a ScalarLiteral>,
    eq_params: BTreeMap<&'a [String], &'a FixedParamRef>,
}

fn collect_referenced_entity_types<'a>(
    sort: &'a TemporalSort,
    refs: &mut BTreeSet<&'a str>,
) -> bool {
    if let TemporalSort::Entity { allowed_types } = sort {
        if allowed_types.is_empty() {
            return false;
        }
        for ty in allowed_types {
            refs.insert(ty.as_str());
        }
    }
    true
}

fn enum_maps_equal_for_sig(
    sig: &EventSigInfo,
    enums0: &BTreeMap<String, Vec<String>>,
    enums1: &BTreeMap<String, Vec<String>>,
) -> bool {
    let mut referenced: BTreeSet<&str> = BTreeSet::new();
    if !sig.side_field_sorts.is_empty() {
        for side in [0usize, 1usize] {
            if let Some(map) = sig.side_field_sorts.get(&side) {
                for sort in map.values() {
                    if !collect_referenced_entity_types(sort, &mut referenced) {
                        return enum_maps_equal(enums0, enums1);
                    }
                }
            }
        }
    } else {
        for (sort, _) in sig.fields.values() {
            if !collect_referenced_entity_types(sort, &mut referenced) {
                return enum_maps_equal(enums0, enums1);
            }
        }
    }
    referenced.into_iter().all(|ty| {
        entity_type_values_subset(ty, enums0, enums1)
            && entity_type_values_subset(ty, enums1, enums0)
    })
}

#[allow(clippy::too_many_arguments)]
fn field_sort_implied_for_combo(
    path: &[String],
    sd: &TemporalSort,
    ss: Option<&TemporalSort>,
    dst: usize,
    universe: &EventUniverse,
    enums_src: &BTreeMap<String, Vec<String>>,
    enums_dst: &BTreeMap<String, Vec<String>>,
    facts: &ComboFieldFacts<'_>,
) -> bool {
    if facts.absent.contains(path) {
        return true;
    }
    if let Some(&lit) = facts.literals.get(path)
        && !matches!(sd, TemporalSort::Entity { allowed_types } if allowed_types.is_empty())
    {
        return literal_compatible_with_sort(lit, sd, dst, universe);
    }
    ss.is_some_and(|src_sort| sort_subset_of(src_sort, sd, enums_src, enums_dst))
}

fn side_conforms_implies_with_present(
    src: usize,
    dst: usize,
    sig: &EventSigInfo,
    universe: &EventUniverse,
    mirror: MirrorMode,
    facts: &ComboFieldFacts<'_>,
) -> bool {
    if !sig.dynamic_any_fields.is_empty() {
        return false;
    }
    if mirror != MirrorMode::Unchecked
        && !effective_side_mirrors(sig, dst).is_subset(&effective_side_mirrors(sig, src))
    {
        return false;
    }
    let req_src = effective_required_fields(sig, src, mirror);
    let req_dst = effective_required_fields(sig, dst, mirror);
    if !req_dst
        .iter()
        .all(|p| req_src.contains(p) || facts.present.contains(p.as_slice()))
    {
        return false;
    }
    let empty_enums = BTreeMap::new();
    let enums_src = universe
        .side_enum_entities
        .get(&src)
        .unwrap_or(&empty_enums);
    let enums_dst = universe
        .side_enum_entities
        .get(&dst)
        .unwrap_or(&empty_enums);
    if sig.side_field_sorts.is_empty() {
        return sig.fields.iter().all(|(path, (sd, _))| {
            field_sort_implied_for_combo(
                path.as_slice(),
                sd,
                Some(sd),
                dst,
                universe,
                enums_src,
                enums_dst,
                facts,
            )
        });
    }
    let empty_sorts = BTreeMap::new();
    let sorts_src = sig.side_field_sorts.get(&src).unwrap_or(&empty_sorts);
    let sorts_dst = sig.side_field_sorts.get(&dst).unwrap_or(&empty_sorts);
    // Official `conformance.rs:769-798` checks only `dst`'s declared fields (open on
    // unknown top-level logged fields): extra fields only on `src` never fail `dst`,
    // while extra optional fields only on `dst` can fail `dst` on ill-typed values
    // unless the combo fixes them `Absent` or to a `dst`-valid literal.
    sorts_dst.iter().all(|(path, sd)| {
        field_sort_implied_for_combo(
            path.as_slice(),
            sd,
            sorts_src.get(path),
            dst,
            universe,
            enums_src,
            enums_dst,
            facts,
        )
    })
}

fn dual_conformance_rel_with_present(
    sig: &EventSigInfo,
    universe: &EventUniverse,
    mirror: MirrorMode,
    facts: &ComboFieldFacts<'_>,
) -> DualConformanceRel {
    if !sig.dynamic_any_fields.is_empty() {
        return DualConformanceRel {
            can_be_0_only: true,
            can_be_1_only: true,
            can_be_both: true,
        };
    }
    let empty_sorts = BTreeMap::new();
    let sorts0 = sig.side_field_sorts.get(&0).unwrap_or(&empty_sorts);
    let sorts1 = sig.side_field_sorts.get(&1).unwrap_or(&empty_sorts);
    let empty_enums = BTreeMap::new();
    let enums0 = universe.side_enum_entities.get(&0).unwrap_or(&empty_enums);
    let enums1 = universe.side_enum_entities.get(&1).unwrap_or(&empty_enums);
    let req0 = effective_required_fields(sig, 0, mirror);
    let req1 = effective_required_fields(sig, 1, mirror);
    let has_disjoint_field = if !sig.side_field_sorts.is_empty() {
        sorts0.iter().any(|(path, s0)| {
            sorts1.get(path).is_some_and(|s1| {
                !facts.absent.contains(path.as_slice())
                    && (req0.contains(path)
                        || req1.contains(path)
                        || facts.present.contains(path.as_slice()))
                    && sorts_disjoint(s0, s1, enums0, enums1)
            })
        })
    } else {
        sig.fields.iter().any(|(path, (s, _))| {
            !facts.absent.contains(path.as_slice())
                && (req0.contains(path)
                    || req1.contains(path)
                    || facts.present.contains(path.as_slice()))
                && sorts_disjoint(s, s, enums0, enums1)
        })
    };
    let can_be_0_only = !side_conforms_implies_with_present(0, 1, sig, universe, mirror, facts);
    let can_be_1_only = !side_conforms_implies_with_present(1, 0, sig, universe, mirror, facts);
    DualConformanceRel {
        can_be_0_only,
        can_be_1_only,
        can_be_both: !has_disjoint_field,
    }
}

fn dual_conformance_differs(sig: &EventSigInfo, universe: &EventUniverse) -> bool {
    if !sig.dynamic_any_fields.is_empty() {
        return true;
    }
    if side_pins_canonical(sig, 0) != side_pins_canonical(sig, 1)
        || effective_side_mirrors(sig, 0) != effective_side_mirrors(sig, 1)
    {
        return true;
    }
    let empty_req = BTreeSet::new();
    let req0 = sig.side_required_fields.get(&0).unwrap_or(&empty_req);
    let req1 = sig.side_required_fields.get(&1).unwrap_or(&empty_req);
    if req0 != req1 {
        return true;
    }
    let empty_sorts = BTreeMap::new();
    let sorts0 = sig.side_field_sorts.get(&0).unwrap_or(&empty_sorts);
    let sorts1 = sig.side_field_sorts.get(&1).unwrap_or(&empty_sorts);
    if !side_field_sorts_equal(sorts0, sorts1) {
        return true;
    }
    let empty_enums = BTreeMap::new();
    let enums0 = universe.side_enum_entities.get(&0).unwrap_or(&empty_enums);
    let enums1 = universe.side_enum_entities.get(&1).unwrap_or(&empty_enums);
    !enum_maps_equal_for_sig(sig, enums0, enums1)
}

fn combo_fixes_partition_key_on_side(
    sig: &EventSigInfo,
    side: usize,
    pk: &[String],
    universe: &EventUniverse,
    facts: &ComboFieldFacts<'_>,
    mirror: MirrorMode,
) -> bool {
    if mirror != MirrorMode::Strict {
        return false;
    }
    let Some(&param) = facts.eq_params.get(pk) else {
        return false;
    };
    let expected_src = match param {
        FixedParamRef::Scope(pp) if matches!(pp.as_slice(), [r] if r == "principal") => {
            EffectiveMirrorSource::Principal
        }
        FixedParamRef::Scope(pp) if matches!(pp.as_slice(), [r] if r == "resource") => {
            EffectiveMirrorSource::Resource
        }
        FixedParamRef::Context(pp) => EffectiveMirrorSource::Context(pp.clone()),
        FixedParamRef::Scope(_) => return false,
    };
    let needle = (pk.to_vec(), expected_src);
    if !effective_side_mirrors(sig, side).contains(&needle) {
        return false;
    }
    let mut any_cur = false;
    for &cur_id in &universe.current_decision_sigs {
        let Some(cur_sig) = universe.signatures.get(cur_id) else {
            return false;
        };
        if !cur_sig.side_valid.get(side).copied().unwrap_or(false) {
            continue;
        }
        any_cur = true;
        if !effective_side_mirrors(cur_sig, side).contains(&needle) {
            return false;
        }
    }
    any_cur
}

#[allow(clippy::too_many_arguments)]
fn partition_key_match_implies(
    sig: &EventSigInfo,
    src: usize,
    dst: usize,
    universe: &EventUniverse,
    side_has_partition_keys: &[bool],
    side_unlogged: &[bool],
    shared_same_pks: bool,
    mirror: MirrorMode,
    facts: &ComboFieldFacts<'_>,
) -> bool {
    if side_unlogged.get(dst).copied().unwrap_or(false) {
        return false;
    }
    if shared_same_pks {
        return true;
    }
    let exp_src = universe
        .side_partition_keys
        .get(src)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let exp_dst = universe
        .side_partition_keys
        .get(dst)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let has_dst = side_has_partition_keys.get(dst).copied().unwrap_or(false) || !exp_dst.is_empty();
    if !has_dst {
        return true;
    }
    let has_src = side_has_partition_keys.get(src).copied().unwrap_or(false) || !exp_src.is_empty();
    let dst_pk_covered = |pk: &[String], src_fields: &BTreeSet<Vec<String>>| {
        src_fields.contains(pk)
            || combo_fixes_partition_key_on_side(sig, dst, pk, universe, facts, mirror)
    };
    if !exp_src.is_empty() && !exp_dst.is_empty() {
        let set_src: BTreeSet<Vec<String>> = exp_src.iter().cloned().collect();
        return exp_dst.iter().all(|pk| dst_pk_covered(pk, &set_src));
    }
    if !has_src && !exp_dst.is_empty() {
        let empty = BTreeSet::new();
        return exp_dst.iter().all(|pk| dst_pk_covered(pk, &empty));
    }
    if mirror != MirrorMode::Strict {
        return false;
    }
    let up_src = side_universal_symmetric_pins(universe, src);
    let up_dst = side_universal_symmetric_pins(universe, dst);
    if exp_src.is_empty() && exp_dst.is_empty() {
        return !up_dst.is_empty()
            && up_dst.iter().all(|entry| {
                (has_src && up_src.contains(entry))
                    || combo_fixes_partition_key_on_side(
                        sig, dst, &entry.0, universe, facts, mirror,
                    )
            });
    }
    let src_fields: BTreeSet<Vec<String>> = if !exp_src.is_empty() {
        exp_src.iter().cloned().collect()
    } else if has_src && !up_src.is_empty() {
        up_src.into_iter().map(|(fp, _, _)| fp).collect()
    } else {
        BTreeSet::new()
    };
    let dst_fields: BTreeSet<Vec<String>> = if !exp_dst.is_empty() {
        exp_dst.iter().cloned().collect()
    } else if !up_dst.is_empty() {
        up_dst.into_iter().map(|(fp, _, _)| fp).collect()
    } else {
        return false;
    };
    dst_fields.iter().all(|pk| dst_pk_covered(pk, &src_fields))
}

#[allow(clippy::too_many_arguments)]
fn history_vis_masks_for_sig_with_mirror(
    sig: &EventSigInfo,
    universe: &EventUniverse,
    num_streams: usize,
    side_has_partition_keys: &[bool],
    side_unlogged: &[bool],
    shared_same_pks: bool,
    mirror: MirrorMode,
    facts: &ComboFieldFacts<'_>,
) -> Vec<u8> {
    let valid0 = sig.side_valid.first().copied().unwrap_or(false);
    let valid1 = num_streams == 2 && sig.side_valid.get(1).copied().unwrap_or(false);
    let rel = (num_streams == 2 && valid0 && valid1)
        .then(|| dual_conformance_rel_with_present(sig, universe, mirror, facts));
    if num_streams == 2
        && shared_same_pks
        && valid0
        && valid1
        && let Some(r) = rel
    {
        let mut masks = vec![0b00];
        if r.can_be_0_only {
            masks.push(0b01);
        }
        if r.can_be_1_only {
            masks.push(0b10);
        }
        if r.can_be_both {
            masks.push(0b11);
        }
        return masks;
    }
    let mut masks = vec![0u8];
    for s in 0..num_streams {
        let valid = sig.side_valid.get(s).copied().unwrap_or(false);
        let filterable = side_has_partition_keys.get(s).copied().unwrap_or(false)
            || side_unlogged.get(s).copied().unwrap_or(false);
        let bit = 1u8 << (s as u8);
        let mut next = Vec::new();
        for m in masks {
            if !valid {
                next.push(m);
            } else if filterable {
                next.push(m);
                next.push(m | bit);
            } else {
                next.push(m | bit);
            }
        }
        masks = next;
    }
    if let Some(r) = rel {
        if !r.can_be_both {
            masks.retain(|&m| m != 0b11);
        }
        if r.can_be_0_only {
            masks.push(0b01);
        } else if partition_key_match_implies(
            sig,
            0,
            1,
            universe,
            side_has_partition_keys,
            side_unlogged,
            shared_same_pks,
            mirror,
            facts,
        ) {
            masks.retain(|&m| m != 0b01);
        }
        if r.can_be_1_only {
            masks.push(0b10);
        } else if partition_key_match_implies(
            sig,
            1,
            0,
            universe,
            side_has_partition_keys,
            side_unlogged,
            shared_same_pks,
            mirror,
            facts,
        ) {
            masks.retain(|&m| m != 0b10);
        }
    }
    masks.sort_unstable();
    masks.dedup();
    masks
}

#[cfg(test)]
fn history_vis_masks_for_sig(
    sig: &EventSigInfo,
    universe: &EventUniverse,
    num_streams: usize,
    side_has_partition_keys: &[bool],
    side_unlogged: &[bool],
    shared_same_pks: bool,
) -> Vec<u8> {
    let empty_facts = ComboFieldFacts::default();
    history_vis_masks_for_sig_with_mirror(
        sig,
        universe,
        num_streams,
        side_has_partition_keys,
        side_unlogged,
        shared_same_pks,
        MirrorMode::Strict,
        &empty_facts,
    )
}

fn terminal_vis_mask_for_sig(sig: &EventSigInfo, num_streams: usize) -> u8 {
    let mut mask = 0u8;
    for s in 0..num_streams {
        if sig.side_valid.get(s).copied().unwrap_or(false) {
            mask |= 1u8 << (s as u8);
        }
    }
    mask
}

fn binder_slot_name(slot: &BinderSlot) -> Option<&str> {
    match slot {
        BinderSlot::Name(name) => Some(name.as_str()),
        BinderSlot::ParamRef(_) | BinderSlot::BinderRef(_) => None,
    }
}

fn consume_term_budget(term: &TemporalTerm, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match term {
        TemporalTerm::Arith { left, right, .. } => {
            consume_term_budget(left, budget) && consume_term_budget(right, budget)
        }
        TemporalTerm::Array(items) => items.iter().all(|i| consume_term_budget(i, budget)),
        _ => true,
    }
}

fn substitute_let_term(
    term: &TemporalTerm,
    lets: &BTreeMap<String, TemporalTerm>,
    budget: &mut usize,
) -> std::result::Result<TemporalTerm, ClockMonitorReject> {
    if *budget == 0 {
        return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
            detail: "let-binding expression exceeds substitution size limit".to_string(),
        });
    }
    *budget -= 1;
    match term {
        TemporalTerm::Var(name) => {
            if let Some(bound) = lets.get(name) {
                if !consume_term_budget(bound, budget) {
                    return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                        detail: "let-binding expression exceeds substitution size limit"
                            .to_string(),
                    });
                }
                Ok(bound.clone())
            } else {
                Ok(term.clone())
            }
        }
        TemporalTerm::Arith { op, left, right } => {
            let l = substitute_let_term(left, lets, budget)?;
            let r = substitute_let_term(right, lets, budget)?;
            let combined = TemporalTerm::Arith {
                op: *op,
                left: Box::new(l),
                right: Box::new(r),
            };
            if let Some(n) = eval_const_i64(&combined) {
                Ok(TemporalTerm::Integer(n))
            } else {
                Ok(combined)
            }
        }
        TemporalTerm::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(substitute_let_term(item, lets, budget)?);
            }
            Ok(TemporalTerm::Array(out))
        }
        _ => Ok(term.clone()),
    }
}

fn is_term_guaranteed_present_int(term: &TemporalTerm) -> bool {
    match term {
        TemporalTerm::Integer(_) | TemporalTerm::Agg(_) => true,
        TemporalTerm::Arith { left, right, .. } => {
            is_term_guaranteed_present_int(left) && is_term_guaranteed_present_int(right)
        }
        _ => false,
    }
}

fn is_term_guaranteed_present(term: &TemporalTerm) -> bool {
    match term {
        TemporalTerm::Integer(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::Entity { .. }
        | TemporalTerm::Agg(_) => true,
        TemporalTerm::Decimal(s) => parse_decimal_scaled(s).is_some(),
        TemporalTerm::Arith { left, right, .. } => {
            is_term_guaranteed_present_int(left) && is_term_guaranteed_present_int(right)
        }
        TemporalTerm::ScopeField(path) => {
            matches!(path.as_slice(), [root] if root == "principal" || root == "resource")
        }
        _ => false,
    }
}

fn resolve_let_term<'a>(
    term: &'a TemporalTerm,
    lets: &'a BTreeMap<String, TemporalTerm>,
) -> &'a TemporalTerm {
    if let TemporalTerm::Var(name) = term
        && let Some(bound) = lets.get(name)
    {
        bound
    } else {
        term
    }
}

fn extract_scalar_literal(
    term: &TemporalTerm,
) -> std::result::Result<Option<ScalarLiteral>, ClockMonitorReject> {
    match term {
        TemporalTerm::Bool(b) => Ok(Some(ScalarLiteral::Bool(*b))),
        TemporalTerm::Integer(n) => Ok(Some(ScalarLiteral::Int(*n))),
        TemporalTerm::Decimal(s) => {
            let Some(scaled) = parse_decimal_scaled(s) else {
                return Err(ClockMonitorReject::DynamicOrUnsupportedConstraint {
                    detail: format!("invalid decimal literal `{s}`"),
                });
            };
            Ok(Some(ScalarLiteral::DecimalScaled(scaled)))
        }
        TemporalTerm::String(s) => Ok(Some(ScalarLiteral::String(s.clone()))),
        TemporalTerm::Entity { ty, id } => Ok(Some(ScalarLiteral::Entity {
            ty: ty.clone(),
            id: id.clone(),
        })),
        TemporalTerm::ParamRef(_) | TemporalTerm::BinderRef(_) => {
            Err(ClockMonitorReject::UnexpandedMacroAst)
        }
        _ => Ok(None),
    }
}

fn eval_const_i64(term: &TemporalTerm) -> Option<i64> {
    match term {
        TemporalTerm::Integer(n) => Some(*n),
        TemporalTerm::Arith { op, left, right } => {
            let l = eval_const_i64(left)?;
            let r = eval_const_i64(right)?;
            match op {
                ArithOp::Add => l.checked_add(r),
                ArithOp::Sub => l.checked_sub(r),
                ArithOp::Mul => l.checked_mul(r),
            }
        }
        _ => None,
    }
}

fn eval_const_comparison(
    op: CmpOp,
    left: &TemporalTerm,
    right: &TemporalTerm,
) -> std::result::Result<Option<bool>, ClockMonitorReject> {
    if let (Some(l), Some(r)) = (eval_const_i64(left), eval_const_i64(right)) {
        return Ok(Some(
            ThresholdOp::from_cmp_op(op).eval_i128(i128::from(l), i128::from(r)),
        ));
    }
    let Some(l) = extract_scalar_literal(left)? else {
        return Ok(None);
    };
    let Some(r) = extract_scalar_literal(right)? else {
        return Ok(None);
    };
    let res = match (op, &l, &r) {
        (CmpOp::Eq, a, b) => a == b,
        (CmpOp::NotEq, a, b) => a != b,
        (
            CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge,
            ScalarLiteral::DecimalScaled(_),
            ScalarLiteral::DecimalScaled(_),
        ) => false,
        _ => return Ok(None),
    };
    Ok(Some(res))
}

fn stream_enum_choices_for_type<'a>(
    ty: &str,
    stream: usize,
    universe: &'a EventUniverse,
) -> Option<&'a [String]> {
    if !universe.side_enum_entities.is_empty() {
        universe
            .side_enum_entities
            .get(&stream)
            .and_then(|m| m.get(ty))
            .map(Vec::as_slice)
    } else {
        universe.enum_entities.get(ty).map(Vec::as_slice)
    }
}

fn all_enum_choices_for_type(
    ty: &str,
    sig: &EventSigInfo,
    num_streams: usize,
    universe: &EventUniverse,
) -> Option<BTreeSet<String>> {
    if !universe.side_enum_entities.is_empty() {
        let mut union = BTreeSet::new();
        let mut any_valid = false;
        for s in 0..num_streams {
            if !sig.side_valid.get(s).copied().unwrap_or(false) {
                continue;
            }
            any_valid = true;
            let choices = universe.side_enum_entities.get(&s)?.get(ty)?;
            union.extend(choices.iter().cloned());
        }
        return any_valid.then_some(union);
    }
    universe
        .enum_entities
        .get(ty)
        .map(|choices| choices.iter().cloned().collect())
}

fn literal_compatible_with_sort(
    lit: &ScalarLiteral,
    sort: &TemporalSort,
    stream: usize,
    universe: &EventUniverse,
) -> bool {
    match (lit, sort) {
        (ScalarLiteral::Bool(_), TemporalSort::Bool)
        | (ScalarLiteral::Int(_), TemporalSort::Int)
        | (ScalarLiteral::DecimalScaled(_), TemporalSort::Decimal)
        | (ScalarLiteral::String(_), TemporalSort::String) => true,
        (ScalarLiteral::Entity { ty, id }, TemporalSort::Entity { allowed_types }) => {
            let ty_ok = allowed_types.is_empty() || allowed_types.contains(ty);
            let enum_ok = stream_enum_choices_for_type(ty, stream, universe)
                .is_none_or(|choices| choices.contains(id));
            ty_ok && enum_ok
        }
        _ => false,
    }
}

fn literals_exhaust_sort(
    literals: &BTreeSet<ScalarLiteral>,
    sort: &TemporalSort,
    sig: &EventSigInfo,
    num_streams: usize,
    universe: &EventUniverse,
) -> bool {
    match sort {
        TemporalSort::Bool => {
            literals.contains(&ScalarLiteral::Bool(false))
                && literals.contains(&ScalarLiteral::Bool(true))
        }
        TemporalSort::Entity { allowed_types } if !allowed_types.is_empty() => {
            allowed_types.iter().all(|ty| {
                all_enum_choices_for_type(ty, sig, num_streams, universe).is_some_and(|choices| {
                    choices.iter().all(|id| {
                        literals.contains(&ScalarLiteral::Entity {
                            ty: ty.clone(),
                            id: id.clone(),
                        })
                    })
                })
            })
        }
        _ => false,
    }
}

fn sort_has_at_least_two_values(
    sort: &TemporalSort,
    stream: usize,
    universe: &EventUniverse,
) -> bool {
    match sort {
        TemporalSort::Bool | TemporalSort::Int | TemporalSort::Decimal | TemporalSort::String => {
            true
        }
        TemporalSort::Entity { allowed_types } => {
            if allowed_types.is_empty() {
                return true;
            }
            let mut total = 0usize;
            for ty in allowed_types {
                match stream_enum_choices_for_type(ty, stream, universe) {
                    None => return true,
                    Some(choices) => {
                        total = total.saturating_add(choices.len());
                        if total >= 2 {
                            return true;
                        }
                    }
                }
            }
            false
        }
    }
}

fn key_domain_cardinality(
    sort: &TemporalSort,
    stream: usize,
    universe: &EventUniverse,
) -> (usize, bool) {
    match sort {
        TemporalSort::Bool => (2, false),
        TemporalSort::Entity { allowed_types } if !allowed_types.is_empty() => {
            let mut total = 0usize;
            for ty in allowed_types {
                match stream_enum_choices_for_type(ty, stream, universe) {
                    Some(choices) => total = total.saturating_add(choices.len()),
                    None => return (0, true),
                }
            }
            (total, false)
        }
        _ => (0, true),
    }
}

fn extract_single_positive_pred_binding(
    cond: &Condition,
    var: &str,
    universe: &EventUniverse,
) -> std::result::Result<Option<(usize, Vec<String>)>, ClockMonitorReject> {
    let mut found: Option<(usize, Vec<String>)> = None;
    let mut count = 0usize;
    collect_positive_pred_bindings(cond, var, universe, &mut found, &mut count)?;
    if count == 1 { Ok(found) } else { Ok(None) }
}

fn collect_positive_pred_bindings(
    cond: &Condition,
    var: &str,
    universe: &EventUniverse,
    found: &mut Option<(usize, Vec<String>)>,
    count: &mut usize,
) -> std::result::Result<(), ClockMonitorReject> {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            collect_positive_pred_bindings(left, var, universe, found, count)?;
            collect_positive_pred_bindings(right, var, universe, found, count)?;
        }
        ConditionKind::Predicate(pred) => {
            for arg in &pred.args {
                if matches!(&arg.value, TemporalTerm::Var(v) if v == var) {
                    *count += 1;
                    if let Some(sig) = universe.find_sig(&pred.namespace, &pred.action, &pred.kind)
                    {
                        *found = Some((sig.id, arg.field_path()));
                    }
                } else if term_mentions_var(&arg.value, var) {
                    return Err(ClockMonitorReject::UnsupportedAggregate);
                }
            }
        }
        ConditionKind::Or { left, right } => {
            if term_cond_mentions_var(left, var) || term_cond_mentions_var(right, var) {
                return Err(ClockMonitorReject::UnsupportedAggregate);
            }
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. } => {
            if term_cond_mentions_var(inner, var) {
                return Err(ClockMonitorReject::UnsupportedAggregate);
            }
        }
        ConditionKind::Since { left, right, .. } => {
            if term_cond_mentions_var(left, var) || term_cond_mentions_var(right, var) {
                return Err(ClockMonitorReject::UnsupportedAggregate);
            }
        }
        ConditionKind::Exists { var: bvar, body } => {
            if binder_slot_name(&bvar.slot) != Some(var) && term_cond_mentions_var(body, var) {
                return Err(ClockMonitorReject::UnsupportedAggregate);
            }
        }
        ConditionKind::Tp { var: tvar } => {
            if binder_slot_name(tvar) == Some(var) {
                return Err(ClockMonitorReject::UnsupportedTimepointComparison);
            }
        }
        ConditionKind::Comparison { .. } => {}
        ConditionKind::Call(_) | ConditionKind::SigilRef { .. } | ConditionKind::Refine { .. } => {
            return Err(ClockMonitorReject::UnexpandedMacroAst);
        }
    }
    Ok(())
}

fn non_binding_cond_mentions_var(cond: &Condition, var: &str) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            non_binding_cond_mentions_var(left, var) || non_binding_cond_mentions_var(right, var)
        }
        ConditionKind::Predicate(pred) => pred.args.iter().any(|arg| {
            !matches!(&arg.value, TemporalTerm::Var(v) if v == var)
                && term_mentions_var(&arg.value, var)
        }),
        _ => term_cond_mentions_var(cond, var),
    }
}

fn is_var_const_int_cmp(left: &TemporalTerm, right: &TemporalTerm, var: &str) -> bool {
    match (left, right) {
        (TemporalTerm::Var(v), other) | (other, TemporalTerm::Var(v)) if v == var => {
            eval_const_i64(other).is_some()
        }
        _ => false,
    }
}

fn extract_var_int_constraints(
    cond: &Condition,
    var: &str,
) -> std::result::Result<Vec<(ThresholdOp, i64)>, ClockMonitorReject> {
    let mut out = Vec::new();
    collect_var_int_constraints(cond, var, &mut out)?;
    Ok(out)
}

fn collect_var_int_constraints(
    cond: &Condition,
    var: &str,
    out: &mut Vec<(ThresholdOp, i64)>,
) -> std::result::Result<(), ClockMonitorReject> {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            collect_var_int_constraints(left, var, out)?;
            collect_var_int_constraints(right, var, out)?;
        }
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TemporalTerm::Var(v), other) if v == var => {
                let Some(c) = eval_const_i64(other) else {
                    return Err(ClockMonitorReject::DynamicThreshold);
                };
                out.push((ThresholdOp::from_cmp_op(*op), c));
            }
            (other, TemporalTerm::Var(v)) if v == var => {
                let Some(c) = eval_const_i64(other) else {
                    return Err(ClockMonitorReject::DynamicThreshold);
                };
                out.push((ThresholdOp::from_cmp_op(*op).flip(), c));
            }
            _ => {
                if term_mentions_var(left, var) || term_mentions_var(right, var) {
                    return Err(ClockMonitorReject::SignedOrUnboundedSum {
                        var: var.to_string(),
                    });
                }
            }
        },
        ConditionKind::Predicate(_) => {}
        other => {
            let mentions = match other {
                ConditionKind::Or { left, right } | ConditionKind::Since { left, right, .. } => {
                    term_cond_mentions_var(left, var) || term_cond_mentions_var(right, var)
                }
                ConditionKind::Not { inner }
                | ConditionKind::Formerly { body: inner, .. }
                | ConditionKind::Previous { body: inner, .. } => term_cond_mentions_var(inner, var),
                ConditionKind::Exists { var: bvar, body } => {
                    binder_slot_name(&bvar.slot) != Some(var) && term_cond_mentions_var(body, var)
                }
                ConditionKind::Tp { var: tvar } => binder_slot_name(tvar) == Some(var),
                _ => true,
            };
            if mentions {
                return Err(ClockMonitorReject::SignedOrUnboundedSum {
                    var: var.to_string(),
                });
            }
        }
    }
    Ok(())
}

fn is_proven_nonnegative(constraints: &[(ThresholdOp, i64)]) -> bool {
    let mut lower: Option<i128> = None;
    for &(op, c) in constraints {
        let c128 = i128::from(c);
        let cand = match op {
            ThresholdOp::Ge | ThresholdOp::Eq => Some(c128),
            ThresholdOp::Gt => Some(c128 + 1),
            ThresholdOp::Le | ThresholdOp::Lt | ThresholdOp::Ne => None,
        };
        if let Some(lb) = cand {
            lower = Some(lower.map_or(lb, |prev| prev.max(lb)));
        }
    }
    lower.is_some_and(|lb| lb >= 0)
}

fn satisfies_all_int_constraints(x: i128, constraints: &[(ThresholdOp, i64)]) -> bool {
    constraints
        .iter()
        .all(|&(op, c)| op.eval_i128(x, i128::from(c)))
}

fn interval_has_solution(lo: i128, hi: i128, constraints: &[(ThresholdOp, i64)]) -> bool {
    let mut cur_lo = lo;
    let mut cur_hi = hi;
    let mut excluded = BTreeSet::new();
    for &(op, c) in constraints {
        let c128 = i128::from(c);
        match op {
            ThresholdOp::Ge => cur_lo = cur_lo.max(c128),
            ThresholdOp::Gt => cur_lo = cur_lo.max(c128 + 1),
            ThresholdOp::Le => cur_hi = cur_hi.min(c128),
            ThresholdOp::Lt => cur_hi = cur_hi.min(c128 - 1),
            ThresholdOp::Eq => {
                cur_lo = cur_lo.max(c128);
                cur_hi = cur_hi.min(c128);
            }
            ThresholdOp::Ne => {
                excluded.insert(c128);
            }
        }
    }
    if cur_lo > cur_hi {
        return false;
    }
    let excluded_in_range = excluded
        .iter()
        .filter(|&&v| v >= cur_lo && v <= cur_hi)
        .count() as i128;
    (cur_hi - cur_lo + 1) > excluded_in_range
}

fn compute_truncated_weights(constraints: &[(ThresholdOp, i64)], k_slots: usize) -> Vec<u64> {
    let mut set = BTreeSet::new();
    for w in 0..=k_slots {
        if satisfies_all_int_constraints(w as i128, constraints) {
            set.insert(w as u64);
        }
    }
    if interval_has_solution(k_slots as i128 + 1, i128::from(i64::MAX), constraints) {
        set.insert(k_slots as u64);
    }
    set.into_iter().collect()
}

fn can_i64_fail_constraints(constraints: &[(ThresholdOp, i64)]) -> bool {
    // Non-negative sum always fails on `i64::MIN`, and in general fails if any
    // constraint excludes at least one integer in `[i64::MIN, i64::MAX]`.
    constraints.iter().any(|&(op, c)| {
        let c128 = i128::from(c);
        let lo = i128::from(i64::MIN);
        let hi = i128::from(i64::MAX);
        !op.eval_i128(lo, c128) || !op.eval_i128(hi, c128) || matches!(op, ThresholdOp::Ne)
    })
}

fn term_cond_mentions_var(cond: &Condition, var: &str) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right }
        | ConditionKind::Or { left, right }
        | ConditionKind::Since { left, right, .. } => {
            term_cond_mentions_var(left, var) || term_cond_mentions_var(right, var)
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. } => term_cond_mentions_var(inner, var),
        ConditionKind::Predicate(pred) => {
            pred.args.iter().any(|a| term_mentions_var(&a.value, var))
        }
        ConditionKind::Comparison { left, right, .. } => {
            term_mentions_var(left, var) || term_mentions_var(right, var)
        }
        ConditionKind::Exists { var: bvar, body } => {
            binder_slot_name(&bvar.slot) != Some(var) && term_cond_mentions_var(body, var)
        }
        ConditionKind::Tp { var: tvar } => binder_slot_name(tvar) == Some(var),
        ConditionKind::Call(_) | ConditionKind::SigilRef { .. } | ConditionKind::Refine { .. } => {
            true
        }
    }
}

fn term_mentions_var(term: &TemporalTerm, var: &str) -> bool {
    match term {
        TemporalTerm::Var(v) => v == var,
        TemporalTerm::Arith { left, right, .. } => {
            term_mentions_var(left, var) || term_mentions_var(right, var)
        }
        TemporalTerm::Array(items) => items.iter().any(|item| term_mentions_var(item, var)),
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                let shadowed = for_vars
                    .iter()
                    .any(|b| binder_slot_name(&b.slot) == Some(var));
                !shadowed && term_cond_mentions_var(body, var)
            }
            AggExprKind::Sum { for_vars, body, .. } => {
                let shadowed = for_vars
                    .iter()
                    .any(|b| binder_slot_name(&b.slot) == Some(var));
                !shadowed && term_cond_mentions_var(body, var)
            }
            AggExprKind::Call(_) => true,
        },
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Exact Integer Difference Bound Matrix (IntDbm)
// ---------------------------------------------------------------------------

/// Upper bound on an integer clock difference `x_i - x_j <= b` over `i128`,
/// compactly stored in 16 bytes with [`i128::MAX`] encoding `+∞`.
///
/// Derived integer ordering matches `Z ∪ {+∞}` directly because every finite
/// value satisfies `v < i128::MAX`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Bound(i128);

impl Bound {
    /// Sentinel value representing `+∞` (`i128::MAX`).
    pub const INF: Self = Self(i128::MAX);

    /// Zero upper bound (`0`).
    pub const ZERO: Self = Self(0);

    /// Largest representable finite upper bound (`i128::MAX - 1`).
    pub const MAX_FINITE: i128 = i128::MAX - 1;

    /// Smallest representable symmetric finite upper bound (`-(i128::MAX - 1)`),
    /// ensuring exact negation never overflows `i128::MIN` or collides with [`Self::INF`].
    pub const MIN_FINITE: i128 = -(i128::MAX - 1);

    /// Construct an upper bound from `val`, saturating `i128::MAX` to [`Self::INF`]
    /// so no finite value ever wraps or collides silently with the sentinel.
    #[inline]
    pub const fn finite(val: i128) -> Self {
        if val == i128::MAX {
            Self::INF
        } else {
            Self(val)
        }
    }

    /// Construct a finite bound iff `val ∈ [Self::MIN_FINITE, Self::MAX_FINITE]`.
    #[inline]
    pub const fn try_finite(val: i128) -> Option<Self> {
        if val >= Self::MIN_FINITE && val <= Self::MAX_FINITE {
            Some(Self(val))
        } else {
            None
        }
    }

    /// Returns `true` iff this bound is `+∞` or lies in `[Self::MIN_FINITE, Self::MAX_FINITE]`.
    #[inline]
    pub const fn is_valid_dbm_entry(self) -> bool {
        self.is_inf() || (self.0 >= Self::MIN_FINITE && self.0 <= Self::MAX_FINITE)
    }

    /// Returns `true` iff this bound is the `+∞` sentinel.
    #[inline]
    pub const fn is_inf(self) -> bool {
        self.0 == i128::MAX
    }

    /// Checked exact addition in `Z ∪ {+∞}`: returns `None` if adding two finite
    /// bounds falls outside `[Self::MIN_FINITE, Self::MAX_FINITE]`, preventing silent
    /// saturation from masking negative cycles during DBM closure.
    #[inline]
    pub const fn checked_add(self, other: Self) -> Option<Self> {
        if self.is_inf() || other.is_inf() {
            return Some(Self::INF);
        }
        match self.0.checked_add(other.0) {
            Some(sum) if sum >= Self::MIN_FINITE && sum <= Self::MAX_FINITE => Some(Self(sum)),
            _ => None,
        }
    }

    /// Checked addition in `Z ∪ {+∞}` (saturating to [`Self::INF`] on positive
    /// `i128` overflow or collision with `i128::MAX`, and to `i128::MIN` on
    /// negative overflow).
    #[allow(clippy::should_implement_trait)]
    #[inline]
    pub const fn add(self, other: Self) -> Self {
        if self.is_inf() || other.is_inf() {
            return Self::INF;
        }
        match self.0.checked_add(other.0) {
            Some(sum) if sum < i128::MAX => Self(sum),
            Some(_) => Self::INF,
            None if self.0 > 0 && other.0 > 0 => Self::INF,
            None => Self(i128::MIN),
        }
    }

    /// Extract finite value if bounded.
    #[inline]
    pub const fn as_finite(self) -> Option<i128> {
        if self.is_inf() { None } else { Some(self.0) }
    }
}

/// Exact two's-complement signed 256-bit integer (`hi * 2^128 + lo`) used as a
/// zero-dependency fallback accumulator in [`IntDbm::try_close`] so intermediate
/// sums overflowing `i128` neither mask negative cycles nor trigger false overflow
/// on redundant paths.
///
/// Field declaration order (`hi` signed, then `lo` unsigned) yields exact signed
/// 256-bit ordering via derived `PartialOrd` and `Ord`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct WideInt {
    hi: i128,
    lo: u128,
}

impl WideInt {
    const ZERO: Self = Self { hi: 0, lo: 0 };

    #[inline]
    const fn from_i128(val: i128) -> Self {
        Self {
            hi: if val < 0 { -1 } else { 0 },
            lo: val as u128,
        }
    }

    #[inline]
    const fn is_neg(self) -> bool {
        self.hi < 0
    }

    #[inline]
    const fn checked_add(self, rhs: Self) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = if carry {
            if self.hi < 0 {
                (self.hi + 1).checked_add(rhs.hi)
            } else if rhs.hi < 0 {
                self.hi.checked_add(rhs.hi + 1)
            } else {
                match self.hi.checked_add(rhs.hi) {
                    Some(sum) => sum.checked_add(1),
                    None => None,
                }
            }
        } else {
            self.hi.checked_add(rhs.hi)
        };
        match hi {
            Some(hi) => Some(Self { hi, lo }),
            None => None,
        }
    }

    #[inline]
    const fn to_i128(self) -> Option<i128> {
        if (self.hi == 0 && self.lo <= i128::MAX as u128)
            || (self.hi == -1 && self.lo >= i128::MIN as u128)
        {
            Some(self.lo as i128)
        } else {
            None
        }
    }
}

/// Outcome of canonical Floyd–Warshall closure on an [`IntDbm`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DbmCloseOutcome {
    /// Matrix is non-empty and canonically closed within `[Bound::MIN_FINITE, Bound::MAX_FINITE]`.
    Closed,
    /// Matrix is malformed or contains a strictly negative cycle (marked empty).
    Empty,
    /// Matrix has no negative cycle, while a surviving canonical bound exceeds
    /// `[Bound::MIN_FINITE, Bound::MAX_FINITE]`; `self` is left unchanged.
    ArithmeticOverflow,
}

/// Canonical integer Difference Bound Matrix representing the conjunction of
/// `x_i - x_j <= entries[i * dim + j]` over reference zero clock `x_0 = 0` and
/// clocks `x_1, ..., x_n` (`dim = n + 1`).
///
/// Total unimodularity of difference constraints guarantees that every closed
/// DBM with non-negative diagonal is uniquely canonical and contains at least
/// one integer point.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct IntDbm {
    dim: usize,
    entries: Vec<Bound>,
}

impl IntDbm {
    /// Construct a closed DBM pinning all clocks `x_1..=x_n` to `0`.
    pub fn zero(num_clocks: usize) -> Self {
        let dim = num_clocks + 1;
        Self {
            dim,
            entries: vec![Bound::ZERO; dim * dim],
        }
    }

    /// Construct a closed DBM with all inactive clocks normalized to `0` so
    /// unused clocks never split equivalent zones.
    pub fn inactive(num_clocks: usize) -> Self {
        Self::zero(num_clocks)
    }

    /// Construct a closed DBM leaving all clocks `x_1..=x_n` unconstrained.
    pub fn unconstrained(num_clocks: usize) -> Self {
        let dim = num_clocks + 1;
        let mut entries = vec![Bound::INF; dim * dim];
        for i in 0..dim {
            entries[i * dim + i] = Bound::ZERO;
        }
        Self { dim, entries }
    }

    /// Matrix dimension `num_clocks + 1` (index `0` is reference clock `x_0 = 0`).
    pub fn dim(&self) -> usize {
        self.dim
    }

    /// Number of logical DBM clocks (`dim - 1`).
    pub fn num_clocks(&self) -> usize {
        self.dim.saturating_sub(1)
    }

    /// Read upper bound on `x_i - x_j` (matrix indices `0..dim`).
    pub fn get(&self, i: usize, j: usize) -> Bound {
        if i >= self.dim || j >= self.dim {
            return Bound::INF;
        }
        self.entries
            .get(i.saturating_mul(self.dim).saturating_add(j))
            .copied()
            .unwrap_or(Bound::INF)
    }

    /// Write raw matrix entry without restoring closure (call [`close`](Self::close) after).
    pub fn set(&mut self, i: usize, j: usize, bound: Bound) {
        if i < self.dim
            && j < self.dim
            && let Some(cell) = self
                .entries
                .get_mut(i.saturating_mul(self.dim).saturating_add(j))
        {
            *cell = bound;
        }
    }

    fn all_finite_in_range(&self) -> bool {
        self.dim > 0
            && self
                .dim
                .checked_mul(self.dim)
                .is_some_and(|expected| self.entries.len() == expected)
            && self.entries.iter().all(|b| b.is_valid_dbm_entry())
    }

    fn mark_empty(&mut self) {
        if let Some(first) = self.entries.first_mut() {
            *first = Bound::finite(-1);
        }
    }

    /// Floyd–Warshall canonical shortest-path closure with exact 256-bit fallback
    /// distinguishing unsatisfiability ([`DbmCloseOutcome::Empty`]) from surviving
    /// canonical bounds outside `[Bound::MIN_FINITE, Bound::MAX_FINITE]`
    /// ([`DbmCloseOutcome::ArithmeticOverflow`]).
    ///
    /// On [`DbmCloseOutcome::ArithmeticOverflow`], `self.entries` is left unchanged
    /// and the matrix is not marked empty.
    pub fn try_close(&mut self) -> DbmCloseOutcome {
        if !self.all_finite_in_range() {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        let d = self.dim;
        for i in 0..d {
            if self.entries[i * d + i] < Bound::ZERO {
                self.mark_empty();
                return DbmCloseOutcome::Empty;
            }
        }

        let mut work = self.entries.clone();
        for i in 0..d {
            work[i * d + i] = Bound::ZERO;
        }
        let mut overflowed = false;
        'fast: for k in 0..d {
            for i in 0..d {
                let ik = work[i * d + k];
                if ik.is_inf() {
                    continue;
                }
                for j in 0..d {
                    let kj = work[k * d + j];
                    if kj.is_inf() {
                        continue;
                    }
                    let Some(cand) = ik.checked_add(kj) else {
                        overflowed = true;
                        break 'fast;
                    };
                    let cell = i * d + j;
                    if cand < work[cell] {
                        work[cell] = cand;
                        if i == j && cand < Bound::ZERO {
                            self.mark_empty();
                            return DbmCloseOutcome::Empty;
                        }
                    }
                }
            }
        }
        if !overflowed {
            self.entries = work;
            return DbmCloseOutcome::Closed;
        }

        let mut wide: Vec<Option<WideInt>> = self
            .entries
            .iter()
            .map(|b| b.as_finite().map(WideInt::from_i128))
            .collect();
        for i in 0..d {
            wide[i * d + i] = Some(WideInt::ZERO);
        }
        for k in 0..d {
            for i in 0..d {
                let Some(ik) = wide[i * d + k] else {
                    continue;
                };
                for j in 0..d {
                    let Some(kj) = wide[k * d + j] else {
                        continue;
                    };
                    let Some(cand) = ik.checked_add(kj) else {
                        return DbmCloseOutcome::ArithmeticOverflow;
                    };
                    let cell = i * d + j;
                    let tighter = match wide[cell] {
                        None => true,
                        Some(cur) => cand < cur,
                    };
                    if tighter {
                        if i == j && cand.is_neg() {
                            self.mark_empty();
                            return DbmCloseOutcome::Empty;
                        }
                        wide[cell] = Some(cand);
                    }
                }
            }
        }

        let mut closed = Vec::with_capacity(wide.len());
        for entry in wide {
            match entry {
                None => closed.push(Bound::INF),
                Some(w) => {
                    let Some(b) = w.to_i128().and_then(Bound::try_finite) else {
                        return DbmCloseOutcome::ArithmeticOverflow;
                    };
                    closed.push(b);
                }
            }
        }
        self.entries = closed;
        DbmCloseOutcome::Closed
    }

    /// Floyd–Warshall canonical shortest-path closure. Returns `true` iff
    /// [`try_close`](Self::try_close) returns [`DbmCloseOutcome::Closed`].
    /// On [`DbmCloseOutcome::ArithmeticOverflow`], returns `false` while leaving
    /// `self` unchanged and `self.is_empty() == false`.
    pub fn close(&mut self) -> bool {
        self.try_close() == DbmCloseOutcome::Closed
    }

    /// Returns `true` if the matrix is malformed or any diagonal entry is strictly negative.
    pub fn is_empty(&self) -> bool {
        self.dim == 0
            || self
                .dim
                .checked_mul(self.dim)
                .is_none_or(|expected| self.entries.len() != expected)
            || (0..self.dim).any(|i| self.entries[i * self.dim + i] < Bound::ZERO)
    }

    /// Returns `true` iff `other ⊆ self` (both assumed canonically closed).
    pub fn subsumes(&self, other: &IntDbm) -> bool {
        if self.dim != other.dim {
            return false;
        }
        if other.is_empty() {
            return true;
        }
        if self.is_empty() {
            return false;
        }
        self.entries
            .iter()
            .zip(other.entries.iter())
            .all(|(s, o)| o <= s)
    }

    /// Lower bound on 0-based clock `clock` (`x_{clock+1} >= lb`).
    pub fn lower_bound(&self, clock: usize) -> Option<i128> {
        let idx = clock.checked_add(1)?;
        if idx >= self.dim || self.is_empty() {
            return None;
        }
        self.entries[idx]
            .as_finite()
            .filter(|v| (Bound::MIN_FINITE..=Bound::MAX_FINITE).contains(v))
            .and_then(i128::checked_neg)
    }

    /// Upper bound on 0-based clock `clock` (`x_{clock+1} <= ub`).
    pub fn upper_bound(&self, clock: usize) -> Option<i128> {
        let idx = clock.checked_add(1)?;
        if idx >= self.dim || self.is_empty() {
            return None;
        }
        self.entries[idx * self.dim]
            .as_finite()
            .filter(|v| (Bound::MIN_FINITE..=Bound::MAX_FINITE).contains(v))
    }

    /// Returns `true` iff 0-based clock `clock` is pinned strictly to `0`.
    pub fn is_pinned_zero(&self, clock: usize) -> bool {
        self.lower_bound(clock) == Some(0) && self.upper_bound(clock) == Some(0)
    }

    fn try_constrain_diff(&mut self, a: usize, b: usize, val: i128) -> DbmCloseOutcome {
        if a >= self.dim || b >= self.dim || self.is_empty() || !self.all_finite_in_range() {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        let d = self.dim;
        if a == b {
            if val < 0 {
                self.mark_empty();
                return DbmCloseOutcome::Empty;
            }
            return DbmCloseOutcome::Closed;
        }
        let Some(v) = Bound::try_finite(val) else {
            return DbmCloseOutcome::ArithmeticOverflow;
        };
        if v >= self.entries[a * d + b] {
            return DbmCloseOutcome::Closed;
        }
        if let Some(ba) = self.entries[b * d + a].as_finite() {
            let Some(sum) = WideInt::from_i128(ba).checked_add(WideInt::from_i128(val)) else {
                return DbmCloseOutcome::ArithmeticOverflow;
            };
            if sum.is_neg() {
                self.mark_empty();
                return DbmCloseOutcome::Empty;
            }
        }
        let mut work = self.entries.clone();
        work[a * d + b] = v;
        let mut overflowed = false;
        for i in 0..d {
            let ia = work[i * d + a];
            if !ia.is_inf() {
                let Some(cand) = ia.checked_add(v) else {
                    overflowed = true;
                    break;
                };
                let cell = i * d + b;
                if cand < work[cell] {
                    work[cell] = cand;
                }
            }
        }
        if !overflowed {
            'inc: for i in 0..d {
                let ib = work[i * d + b];
                if ib.is_inf() {
                    continue;
                }
                for j in 0..d {
                    let bj = work[b * d + j];
                    if bj.is_inf() {
                        continue;
                    }
                    let Some(cand) = ib.checked_add(bj) else {
                        overflowed = true;
                        break 'inc;
                    };
                    let cell = i * d + j;
                    if cand < work[cell] {
                        work[cell] = cand;
                    }
                }
            }
        }
        if overflowed {
            let mut fallback = self.clone();
            fallback.entries[a * d + b] = v;
            return match fallback.try_close() {
                DbmCloseOutcome::Closed => {
                    self.entries = fallback.entries;
                    DbmCloseOutcome::Closed
                }
                DbmCloseOutcome::Empty => {
                    self.mark_empty();
                    DbmCloseOutcome::Empty
                }
                DbmCloseOutcome::ArithmeticOverflow => DbmCloseOutcome::ArithmeticOverflow,
            };
        }
        if (0..d).any(|i| work[i * d + i] < Bound::ZERO) {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        self.entries = work;
        DbmCloseOutcome::Closed
    }

    fn try_constrain_le(&mut self, clock: usize, val: i128) -> DbmCloseOutcome {
        let Some(idx) = clock.checked_add(1) else {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        };
        self.try_constrain_diff(idx, 0, val)
    }

    fn try_constrain_ge(&mut self, clock: usize, val: i128) -> DbmCloseOutcome {
        let Some(idx) = clock.checked_add(1) else {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        };
        if self.is_empty() || idx >= self.dim {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        if Bound::try_finite(val).is_none() {
            return DbmCloseOutcome::ArithmeticOverflow;
        }
        let Some(neg) = val
            .checked_neg()
            .filter(|&n| Bound::try_finite(n).is_some())
        else {
            return DbmCloseOutcome::ArithmeticOverflow;
        };
        self.try_constrain_diff(0, idx, neg)
    }

    /// Incrementally enforce `x_a - x_b <= val` (matrix indices `0..dim`) on a
    /// closed DBM in `O(n^2)` time while preserving canonical closure. Rejects
    /// out-of-range values or surviving canonical bounds outside
    /// `[Bound::MIN_FINITE, Bound::MAX_FINITE]`.
    pub fn constrain_diff(&mut self, a: usize, b: usize, val: i128) -> bool {
        if Bound::try_finite(val).is_none() {
            self.mark_empty();
            return false;
        }
        self.try_constrain_diff(a, b, val) == DbmCloseOutcome::Closed
    }

    /// Enforce `x_{clock} <= val` (0-based clock index).
    pub fn constrain_le(&mut self, clock: usize, val: i128) -> bool {
        let Some(idx) = clock.checked_add(1) else {
            self.mark_empty();
            return false;
        };
        self.constrain_diff(idx, 0, val)
    }

    /// Enforce `x_{clock} >= val` (0-based clock index).
    pub fn constrain_ge(&mut self, clock: usize, val: i128) -> bool {
        if Bound::try_finite(val).is_none()
            || val.checked_neg().and_then(Bound::try_finite).is_none()
        {
            self.mark_empty();
            return false;
        }
        self.try_constrain_ge(clock, val) == DbmCloseOutcome::Closed
    }

    /// Reset 0-based clock `clock` to `0` (`x := x_0`), preserving closure in `O(n)`.
    pub fn reset(&mut self, clock: usize) {
        let c = clock + 1;
        if c >= self.dim || self.is_empty() {
            return;
        }
        let d = self.dim;
        for i in 0..d {
            self.entries[c * d + i] = self.entries[i];
            self.entries[i * d + c] = self.entries[i * d];
        }
        self.entries[c * d + c] = Bound::ZERO;
    }

    /// Simultaneous exact clock substitution (`x'_c = x_{sources[c]}` when `Some`,
    /// `x'_c = 0` when `None`). Handles resets, recency shifts, multi-copy sum
    /// pushes, LRU promotions, and expiry clearing in one `O(n^2)` closure-
    /// preserving pass.
    pub fn apply_clock_map(&self, sources: &[Option<usize>]) -> Self {
        let d = self.dim;
        if self.is_empty() || sources.len() != self.num_clocks() {
            let mut empty = Self::zero(self.num_clocks());
            empty.mark_empty();
            return empty;
        }
        let mut map = Vec::with_capacity(d);
        map.push(0usize);
        for src in sources {
            match src {
                Some(old_c) if *old_c + 1 < d => map.push(*old_c + 1),
                Some(_) => {
                    let mut empty = Self::zero(self.num_clocks());
                    empty.mark_empty();
                    return empty;
                }
                None => map.push(0),
            }
        }
        let mut entries = vec![Bound::ZERO; d * d];
        for i in 0..d {
            let mi = map[i];
            for j in 0..d {
                let mj = map[j];
                entries[i * d + j] = self.entries[mi * d + mj];
            }
        }
        Self { dim: d, entries }
    }

    fn try_delay_interval(&mut self, lo: i128, hi: Option<i128>) -> DbmCloseOutcome {
        if self.is_empty() || !self.all_finite_in_range() {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        if let Some(h) = hi
            && lo > h
        {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        let Some(hi_b) = (match hi {
            Some(h) => Bound::try_finite(h),
            None => Some(Bound::INF),
        }) else {
            return DbmCloseOutcome::ArithmeticOverflow;
        };
        let Some(neg_lo) = lo.checked_neg().and_then(Bound::try_finite) else {
            return DbmCloseOutcome::ArithmeticOverflow;
        };
        if Bound::try_finite(lo).is_none() {
            return DbmCloseOutcome::ArithmeticOverflow;
        }
        let d = self.dim;
        let mut work = self.clone();
        for i in 1..d {
            let Some(new_ub) = work.entries[i * d].checked_add(hi_b) else {
                return DbmCloseOutcome::ArithmeticOverflow;
            };
            let Some(new_lb) = work.entries[i].checked_add(neg_lo) else {
                return DbmCloseOutcome::ArithmeticOverflow;
            };
            work.entries[i * d] = new_ub;
            work.entries[i] = new_lb;
        }
        match work.try_close() {
            DbmCloseOutcome::Closed => {
                self.entries = work.entries;
                DbmCloseOutcome::Closed
            }
            DbmCloseOutcome::Empty => {
                self.mark_empty();
                DbmCloseOutcome::Empty
            }
            DbmCloseOutcome::ArithmeticOverflow => DbmCloseOutcome::ArithmeticOverflow,
        }
    }

    fn try_delay_active_interval(
        &mut self,
        active: &[bool],
        lo: i128,
        hi: Option<i128>,
    ) -> DbmCloseOutcome {
        if active.len() != self.num_clocks() {
            self.mark_empty();
            return DbmCloseOutcome::Empty;
        }
        match self.try_delay_interval(lo, hi) {
            DbmCloseOutcome::Closed => {}
            other => return other,
        }
        for (c, &is_act) in active.iter().enumerate() {
            if !is_act {
                self.reset(c);
            }
        }
        DbmCloseOutcome::Closed
    }

    /// Exact discrete integer simultaneous delay `x'_i = x_i + d` for
    /// `d ∈ [lo, hi]` (with `hi == None` meaning `+∞`) on all clocks `1..=n`.
    ///
    /// By Fourier–Motzkin elimination over difference constraints, pairwise
    /// differences `x_i - x_j` stay invariant while `M'[i][0] = M[i][0] + hi`
    /// and `M'[0][i] = M[0][i] - lo`, preserving canonical closure directly.
    pub fn delay_interval(&mut self, lo: i128, hi: Option<i128>) -> bool {
        if Bound::try_finite(lo).is_none()
            || lo.checked_neg().and_then(Bound::try_finite).is_none()
            || hi.is_some_and(|h| Bound::try_finite(h).is_none())
        {
            self.mark_empty();
            return false;
        }
        self.try_delay_interval(lo, hi) == DbmCloseOutcome::Closed
    }

    /// Exact discrete integer simultaneous delay on active clocks only; inactive
    /// clocks remain pinned to `0`.
    pub fn delay_active_interval(&mut self, active: &[bool], lo: i128, hi: Option<i128>) -> bool {
        if active.len() != self.num_clocks() {
            self.mark_empty();
            return false;
        }
        if !self.delay_interval(lo, hi) {
            return false;
        }
        for (c, &is_act) in active.iter().enumerate() {
            if !is_act {
                self.reset(c);
            }
        }
        true
    }

    /// Exact finite-quotient normalization for expired clocks.
    ///
    /// Any clock `c` with `caps[c] = Some(cap)` whose zone is already proven
    /// `x_c >= cap` (i.e. permanently expired under monotone time) is reset to
    /// `0` and flagged `true` in the returned expiration vector. Straddling
    /// zones are left untouched (regime splitting separates `<= W_c` from
    /// `>= W_c + 1` before calling normalization).
    pub fn cap_normalize(&mut self, caps: &[Option<i128>]) -> Vec<bool> {
        let n = self.num_clocks();
        let mut expired = vec![false; n];
        if self.is_empty() {
            return expired;
        }
        for (c, cap_opt) in caps.iter().take(n).enumerate() {
            if let Some(cap) = *cap_opt
                && let Some(lb) = self.lower_bound(c)
                && lb >= cap
            {
                self.reset(c);
                expired[c] = true;
            }
        }
        expired
    }

    fn contains_point(&self, pt: &[i128]) -> bool {
        let d = self.dim;
        if pt.len() + 1 != d || !self.all_finite_in_range() {
            return false;
        }
        let coord = |idx: usize| -> i128 { if idx == 0 { 0 } else { pt[idx - 1] } };
        for i in 0..d {
            let xi = coord(i);
            for j in 0..d {
                if let Some(ub) = self.entries[i * d + j].as_finite() {
                    let Some(diff) = xi.checked_sub(coord(j)) else {
                        return false;
                    };
                    if diff > ub {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Sample a concrete integer point `x = (x_1, ..., x_n)` in this closed DBM.
    /// Returns the componentwise minimum `x_i = -M[0][i]` whenever all clocks
    /// have finite lower bounds, with exact iterative fixing fallback if any
    /// clock is unbounded below.
    pub fn sample_point(&self) -> Option<Vec<i128>> {
        if self.is_empty() || !self.all_finite_in_range() {
            return None;
        }
        let n = self.num_clocks();
        if n == 0 {
            return Some(Vec::new());
        }
        let mut min_pt = Vec::with_capacity(n);
        let mut all_lb_finite = true;
        for c in 0..n {
            if let Some(lb) = self.lower_bound(c) {
                min_pt.push(lb);
            } else {
                all_lb_finite = false;
                break;
            }
        }
        if all_lb_finite {
            return self.contains_point(&min_pt).then_some(min_pt);
        }

        let mut work = self.clone();
        if work.try_close() != DbmCloseOutcome::Closed {
            return None;
        }
        let mut pt = Vec::with_capacity(n);
        for c in 0..n {
            let val = work
                .lower_bound(c)
                .or_else(|| work.upper_bound(c))
                .unwrap_or(0);
            if !work.constrain_le(c, val) || !work.constrain_ge(c, val) {
                return None;
            }
            pt.push(val);
        }
        self.contains_point(&pt).then_some(pt)
    }

    /// Sample the componentwise maximum integer point when all clocks have
    /// finite upper bounds.
    pub fn sample_max_point(&self) -> Option<Vec<i128>> {
        if self.is_empty() || !self.all_finite_in_range() {
            return None;
        }
        let n = self.num_clocks();
        let mut pt = Vec::with_capacity(n);
        for c in 0..n {
            pt.push(self.upper_bound(c)?);
        }
        self.contains_point(&pt).then_some(pt)
    }
}

// ---------------------------------------------------------------------------
// Delay Convexity & Frobenius Contiguity Helpers
// ---------------------------------------------------------------------------

/// Return `Some((min, max))` iff `delays` (ignoring duplicates and input order)
/// forms a non-empty gap-free contiguous integer interval `[min, max]`.
///
/// Rejects discontinuous delay sets such as `{1, 3}` (returns `None`).
pub fn is_valid_delay_set_convex(delays: &[u64]) -> Option<(u64, u64)> {
    if delays.is_empty() {
        return None;
    }
    let mut sorted = delays.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    let min = *sorted.first()?;
    let max = *sorted.last()?;
    let span = u128::from(max) - u128::from(min) + 1;
    if span == sorted.len() as u128 {
        Some((min, max))
    } else {
        None
    }
}

/// Exact Frobenius threshold `D_0 = k_0 * l_step` where the union of achievable
/// `N`-step sum intervals `⋃_{N >= k_0} [N * l_step, N * u_step]` becomes the
/// gap-free contiguous ray `[D_0, +∞)`.
///
/// Two consecutive intervals `[N * l, N * u]` and `[(N + 1) * l, (N + 1) * u]`
/// meet or overlap in the integers iff `N * u + 1 >= (N + 1) * l`, i.e.,
/// `N * (u - l) >= l - 1`, giving `k_0 = ceil((l - 1) / (u - l))` when `u > l`.
/// Returns `None` when `l_step > u_step`, when `l_step == u_step >= 2` (only
/// exact multiples of `l_step` are reachable), or when `k_0 * l_step` overflows `u64`.
pub fn frobenius_contiguous_threshold(l_step: u64, u_step: u64) -> Option<u64> {
    if l_step > u_step {
        return None;
    }
    if l_step == 0 {
        return if u_step == 0 { None } else { Some(0) };
    }
    if l_step == 1 {
        return Some(1);
    }
    if u_step == l_step {
        return None;
    }
    let diff = u128::from(u_step) - u128::from(l_step);
    let k0 = (u128::from(l_step) - 1).div_ceil(diff);
    let d0 = k0.checked_mul(u128::from(l_step))?;
    u64::try_from(d0).ok()
}

fn frobenius_threshold_i128(l_step: i128, u_step: i128) -> Option<i128> {
    if l_step < 0 || l_step > u_step {
        return None;
    }
    if l_step == 0 {
        return (u_step >= 1).then_some(0);
    }
    if l_step == 1 {
        return Some(1);
    }
    if u_step == l_step {
        return None;
    }
    let diff = (u_step - l_step) as u128;
    let k0 = ((l_step - 1) as u128).div_ceil(diff);
    let d0 = k0.checked_mul(l_step as u128)?;
    i128::try_from(d0).ok()
}

// ---------------------------------------------------------------------------
// Discrete Control State, Provenance Edges & Concrete Witness Types
// ---------------------------------------------------------------------------

/// Canonical next-key equality choice relative to an active `b`-LRU register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LruKeyChoice {
    /// Revisit the key currently residing in active register slot `p` (`0..len`).
    HitSlot(usize),
    /// Insert a fixed named key `id` (`0..key_id_count`) not currently in the table.
    NamedAbsent(usize),
    /// Insert a fresh unseen anonymous key from the infinite domain.
    FreshAnon,
}

/// Complete replay record for updating one concrete `b`-LRU table on a step.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LruStepAction {
    pub surviving_len: usize,
    pub k_slots: usize,
    pub key_id_base: usize,
    pub choice: LruKeyChoice,
}

/// Discrete quotient state of one `b`-LRU distinct-key register.
///
/// Tag encoding in `slot_named_tags[0..active_len]`:
/// - `0`: distinct anonymous key
/// - `1 + id`: fixed named key `id` (`0..key_id_count`)
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LruControlState {
    pub active_len: u8,
    pub slot_named_tags: Vec<u32>,
}

/// Finite discrete control state paired with [`IntDbm`] in symbolic zone search.
///
/// Invariant: for every logical clock `c` with `max_finite_window = Some(W_c)`:
/// - `clock_active[c] == true` implies `0 <= x_c <= W_c` in the paired DBM.
/// - `clock_active[c] == false` implies `x_c == 0` (expired/inactive, pinned).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MonitorControlState {
    pub clock_valid: Vec<bool>,
    pub clock_active: Vec<bool>,
    pub has_prev: Vec<bool>,
    pub prev_bits: Vec<bool>,
    pub recency_lens: Vec<u8>,
    pub lru_states: Vec<LruControlState>,
}

impl MonitorControlState {
    fn dbm_active_flags(&self, program: &ClockMonitorProgram) -> Vec<bool> {
        let mut active = vec![false; program.num_dbm_clocks];
        for (clk_idx, meta) in program.clocks.iter().enumerate() {
            if let Some(dbm_idx) = meta.dbm_index {
                active[dbm_idx] = self.clock_active.get(clk_idx).copied().unwrap_or(false);
            }
        }
        active
    }
}

/// Symbolic transition provenance recorded along a witness path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TraceEdge {
    Initial {
        letter_id: usize,
        vis_mask: u8,
        lru_choices: Vec<Option<LruKeyChoice>>,
    },
    SingleStep {
        letter_id: usize,
        vis_mask: u8,
        l_step: i128,
        u_step: Option<i128>,
        lru_choices: Vec<Option<LruKeyChoice>>,
    },
    MacroLoop {
        letter_id: usize,
        vis_mask: u8,
        l_step: i128,
        u_step: Option<i128>,
        min_total_delay: i128,
        max_total_delay: Option<i128>,
        lru_choices: Vec<Option<LruKeyChoice>>,
    },
}

/// Backward-solved concrete segment along a witness trace (`iterations == 1`
/// for initial/single steps, `N >= 1` for accelerated macro loops).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedPathSegment {
    pub edge: TraceEdge,
    pub letter_id: usize,
    pub vis_mask: u8,
    pub iterations: u128,
    pub total_delay: u128,
    pub lru_actions: Vec<Option<LruStepAction>>,
}

/// Single materialized timed event for replay and reference evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ConcreteTimedStep {
    pub timestamp: i64,
    pub letter_id: usize,
    pub vis_mask: u8,
    pub key_choice: Option<usize>,
}

/// Result of expanding symbolic [`ResolvedPathSegment`]s into concrete events.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExpandedPath {
    Exact(Vec<ConcreteTimedStep>),
    OverBudget { total_events: u128, summary: String },
}

/// Search budget and feature toggles for [`check_monitor_reachability`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct MonitorSearchConfig {
    pub max_zones: usize,
    pub enable_loop_acceleration: bool,
    pub verify_unsat_invariant: bool,
}

impl Default for MonitorSearchConfig {
    fn default() -> Self {
        Self {
            max_zones: 20_000,
            enable_loop_acceleration: true,
            verify_unsat_invariant: true,
        }
    }
}

/// Standard target acceptance modes for querying terminal monitor outputs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TargetEvalMode {
    /// Require each `(node_idx, expected_bool)` pair to match simultaneously.
    LeafAssignment(Vec<(usize, bool)>),
    /// Require a single terminal boolean node to evaluate to `true`.
    CustomNode(usize),
}

impl TargetEvalMode {
    /// Evaluate the target predicate against a terminal node output vector.
    pub fn matches(&self, outputs: &[bool]) -> bool {
        match self {
            Self::LeafAssignment(assign) => assign
                .iter()
                .all(|&(node_idx, expected)| outputs.get(node_idx).copied() == Some(expected)),
            Self::CustomNode(node_idx) => outputs.get(*node_idx).copied().unwrap_or(false),
        }
    }
}

/// Result of unbounded symbolic zone reachability on a [`ClockMonitorProgram`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MonitorSearchResult {
    Reachable {
        segments: Vec<ResolvedPathSegment>,
        total_events: u128,
        macro_used: bool,
        explored_zones: usize,
    },
    Unreachable {
        explored_states: usize,
        explored_zones: usize,
        inductive_verified: bool,
    },
    ResourceCapped {
        reason: String,
        explored_zones: usize,
    },
}

// ---------------------------------------------------------------------------
// One-Step Symbolic Post-Image & Guarded Loop Acceleration (T_accel)
// ---------------------------------------------------------------------------

struct StepBranch {
    post_ctrl: MonitorControlState,
    post_dbm: IntDbm,
    mid_dbm: IntDbm,
    sources: Vec<Option<usize>>,
    guard_le: Vec<Option<i128>>,
    guard_ge: Vec<Option<i128>>,
    outputs: Vec<bool>,
    lru_actions: Vec<Option<LruStepAction>>,
}

#[derive(Clone)]
struct BranchWork {
    mid_dbm: IntDbm,
    guard_le: Vec<Option<i128>>,
    guard_ge: Vec<Option<i128>>,
    post_ctrl: MonitorControlState,
    sources: Vec<Option<usize>>,
    /// Tracks which DBM clocks have already been decided (reset, expired, or bounded `<= W_c`).
    clock_decided: Vec<bool>,
    outputs: Vec<bool>,
    next_prev_bits: Vec<bool>,
    lru_actions: Vec<Option<LruStepAction>>,
}

struct BranchCollector {
    branches: Vec<StepBranch>,
    overflow: bool,
}

impl BranchCollector {
    fn new() -> Self {
        Self {
            branches: Vec::new(),
            overflow: false,
        }
    }

    fn push(&mut self, branch: StepBranch) {
        self.branches.push(branch);
    }

    fn record_outcome(&mut self, outcome: DbmCloseOutcome) -> bool {
        match outcome {
            DbmCloseOutcome::Closed => true,
            DbmCloseOutcome::Empty => false,
            DbmCloseOutcome::ArithmeticOverflow => {
                self.overflow = true;
                false
            }
        }
    }
}

impl BranchWork {
    fn tighten_le(&mut self, dbm_idx: usize, val: i128) -> DbmCloseOutcome {
        let outcome = self.mid_dbm.try_constrain_le(dbm_idx, val);
        if outcome == DbmCloseOutcome::Closed {
            self.guard_le[dbm_idx] = Some(self.guard_le[dbm_idx].map_or(val, |cur| cur.min(val)));
        }
        outcome
    }

    fn tighten_ge(&mut self, dbm_idx: usize, val: i128) -> DbmCloseOutcome {
        let outcome = self.mid_dbm.try_constrain_ge(dbm_idx, val);
        if outcome == DbmCloseOutcome::Closed {
            self.guard_ge[dbm_idx] = Some(self.guard_ge[dbm_idx].map_or(val, |cur| cur.max(val)));
        }
        outcome
    }
}

struct StepCx<'a> {
    program: &'a ClockMonitorProgram,
    pre_ctrl: &'a MonitorControlState,
    letter: &'a MonitorLetter,
    vis_mask: u8,
}

impl<'a> StepCx<'a> {
    fn stream_visible(&self, stream: usize) -> bool {
        ((self.vis_mask >> (stream as u8)) & 1) != 0
    }
}

fn compute_single_step_branches(
    program: &ClockMonitorProgram,
    pre_ctrl: &MonitorControlState,
    pre_dbm: &IntDbm,
    letter: &MonitorLetter,
    vis_mask: u8,
    is_initial: bool,
) -> Option<Vec<StepBranch>> {
    if pre_dbm.is_empty() {
        return Some(Vec::new());
    }
    let n_dbm = program.num_dbm_clocks;
    let pre_active = pre_ctrl.dbm_active_flags(program);
    let mut mid_dbm = pre_dbm.clone();
    if !is_initial {
        match mid_dbm.try_delay_active_interval(&pre_active, program.min_step_delay(), None) {
            DbmCloseOutcome::Closed => {}
            DbmCloseOutcome::Empty => return Some(Vec::new()),
            DbmCloseOutcome::ArithmeticOverflow => return None,
        }
    }

    let mut sources = vec![None; n_dbm];
    let mut clock_decided = vec![true; n_dbm];
    for (dbm_idx, &is_act) in pre_active.iter().enumerate() {
        if is_act {
            sources[dbm_idx] = Some(dbm_idx);
            clock_decided[dbm_idx] = false;
        }
    }

    let init_work = BranchWork {
        mid_dbm,
        guard_le: vec![None; n_dbm],
        guard_ge: vec![None; n_dbm],
        post_ctrl: pre_ctrl.clone(),
        sources,
        clock_decided,
        outputs: vec![false; program.nodes.len()],
        next_prev_bits: pre_ctrl.prev_bits.clone(),
        lru_actions: vec![None; program.lru_registers.len()],
    };

    let cx = StepCx {
        program,
        pre_ctrl,
        letter,
        vis_mask,
    };
    let mut out = BranchCollector::new();
    eval_nodes_dfs(&cx, 0, init_work, &mut out);
    if out.overflow {
        None
    } else {
        Some(out.branches)
    }
}

fn eval_nodes_dfs(
    cx: &StepCx<'_>,
    node_idx: usize,
    mut work: BranchWork,
    out: &mut BranchCollector,
) {
    if out.overflow {
        return;
    }
    if node_idx == cx.program.nodes.len() {
        // Apply deferred `Previous` updates for all visible streams.
        work.post_ctrl.prev_bits = work.next_prev_bits.clone();
        for stream in 0..cx.program.num_streams {
            if cx.stream_visible(stream) {
                work.post_ctrl.has_prev[stream] = true;
                if let Some(prev_clk) = cx.program.stream_prev_clock[stream] {
                    work.post_ctrl.clock_valid[prev_clk] = true;
                    if let Some(dbm_idx) = cx.program.clocks[prev_clk].dbm_index {
                        work.post_ctrl.clock_active[prev_clk] = true;
                        work.sources[dbm_idx] = None;
                        work.clock_decided[dbm_idx] = true;
                    }
                }
            }
        }
        finalize_undecided_clocks_dfs(cx, 0, work, out);
        return;
    }

    match &cx.program.nodes[node_idx] {
        MonitorNode::Const(b) => {
            work.outputs[node_idx] = *b;
            eval_nodes_dfs(cx, node_idx + 1, work, out);
        }
        MonitorNode::Atom { atom_id } => {
            work.outputs[node_idx] = cx.letter.atom_val(*atom_id);
            eval_nodes_dfs(cx, node_idx + 1, work, out);
        }
        MonitorNode::Not(inner) => {
            work.outputs[node_idx] = !work.outputs[*inner];
            eval_nodes_dfs(cx, node_idx + 1, work, out);
        }
        MonitorNode::And(left, right) => {
            work.outputs[node_idx] = work.outputs[*left] && work.outputs[*right];
            eval_nodes_dfs(cx, node_idx + 1, work, out);
        }
        MonitorNode::Or(left, right) => {
            work.outputs[node_idx] = work.outputs[*left] || work.outputs[*right];
            eval_nodes_dfs(cx, node_idx + 1, work, out);
        }
        MonitorNode::Formerly {
            stream,
            window,
            body,
            clock_idx,
        } => {
            let visible = cx.stream_visible(*stream);
            if visible && work.outputs[*body] {
                // Reset without reading or constraining the old clock value.
                work.post_ctrl.clock_valid[*clock_idx] = true;
                if let Some(dbm_idx) = cx.program.clocks[*clock_idx].dbm_index {
                    work.post_ctrl.clock_active[*clock_idx] = true;
                    work.sources[dbm_idx] = None;
                    work.clock_decided[dbm_idx] = true;
                }
                work.outputs[node_idx] = true;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
            } else {
                branch_single_anchor_clock(cx, node_idx, *clock_idx, *window, work, out);
            }
        }
        MonitorNode::Since {
            stream,
            window,
            left,
            right,
            clock_idx,
        } => {
            let visible = cx.stream_visible(*stream);
            if visible && work.outputs[*right] {
                // Right anchor resets clock to 0 even when `left` is false: `(i, i]` is empty.
                work.post_ctrl.clock_valid[*clock_idx] = true;
                if let Some(dbm_idx) = cx.program.clocks[*clock_idx].dbm_index {
                    work.post_ctrl.clock_active[*clock_idx] = true;
                    work.sources[dbm_idx] = None;
                    work.clock_decided[dbm_idx] = true;
                }
                work.outputs[node_idx] = true;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
            } else if visible && !work.outputs[*left] {
                // Broken continuity clears anchor without constraining old clock.
                work.post_ctrl.clock_valid[*clock_idx] = false;
                if let Some(dbm_idx) = cx.program.clocks[*clock_idx].dbm_index {
                    work.post_ctrl.clock_active[*clock_idx] = false;
                    work.sources[dbm_idx] = None;
                    work.clock_decided[dbm_idx] = true;
                }
                work.outputs[node_idx] = false;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
            } else {
                branch_single_anchor_clock(cx, node_idx, *clock_idx, *window, work, out);
            }
        }
        MonitorNode::Previous {
            stream,
            window,
            body,
            prev_bit_idx,
        } => {
            let visible = cx.stream_visible(*stream);
            if visible {
                work.next_prev_bits[*prev_bit_idx] = work.outputs[*body];
            }
            let has_prev = cx.pre_ctrl.has_prev[*stream];
            let prev_bit = cx.pre_ctrl.prev_bits[*prev_bit_idx];
            if !has_prev || !prev_bit {
                work.outputs[node_idx] = false;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
                return;
            }
            if *window == u64::MAX {
                work.outputs[node_idx] = true;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
                return;
            }
            let Some(prev_clk) = cx.program.stream_prev_clock[*stream] else {
                work.outputs[node_idx] = false;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
                return;
            };
            if !cx.pre_ctrl.clock_active[prev_clk] {
                // Predecessor clock already expired past the stream's largest finite window.
                work.outputs[node_idx] = false;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
                return;
            }
            let need_output =
                visible || cx.letter.can_be_terminal || cx.program.node_cross_stream_used[node_idx];
            if !need_output {
                // Invisible history step: defer expiry split to `finalize_undecided_clocks_dfs`.
                work.outputs[node_idx] = false;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
                return;
            }
            let Some(dbm_idx) = cx.program.clocks[prev_clk].dbm_index else {
                work.outputs[node_idx] = true;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
                return;
            };
            let w128 = i128::from(*window);
            let mut in_win = work.clone();
            if out.record_outcome(in_win.tighten_le(dbm_idx, w128)) {
                in_win.outputs[node_idx] = true;
                eval_nodes_dfs(cx, node_idx + 1, in_win, out);
            }
            if out.record_outcome(work.tighten_ge(dbm_idx, w128 + 1)) {
                work.outputs[node_idx] = false;
                eval_nodes_dfs(cx, node_idx + 1, work, out);
            }
        }
        MonitorNode::RecencyCount {
            stream,
            window,
            body,
            op,
            threshold,
            slot_clocks,
        } => {
            let push_n = usize::from(cx.stream_visible(*stream) && work.outputs[*body]);
            branch_recency_buffer(
                cx,
                node_idx,
                *window,
                *op,
                *threshold,
                slot_clocks,
                push_n,
                work,
                out,
            );
        }
        MonitorNode::RecencyNonNegSum {
            stream,
            window,
            body,
            op,
            threshold,
            weight_atom_id,
            slot_clocks,
        } => {
            let push_n = if cx.stream_visible(*stream) && work.outputs[*body] {
                let raw_w = cx.letter.weight_val(*weight_atom_id);
                let cap = slot_clocks.len() as u64;
                raw_w.min(cap) as usize
            } else {
                0
            };
            branch_recency_buffer(
                cx,
                node_idx,
                *window,
                *op,
                *threshold,
                slot_clocks,
                push_n,
                work,
                out,
            );
        }
        MonitorNode::LruDistinct {
            stream,
            window,
            body,
            op,
            threshold,
            slot_clocks,
            reg_idx,
            ..
        } => {
            branch_lru_register(
                cx,
                node_idx,
                *stream,
                *window,
                *body,
                *op,
                *threshold,
                slot_clocks,
                *reg_idx,
                work,
                out,
            );
        }
    }
}

fn branch_single_anchor_clock(
    cx: &StepCx<'_>,
    node_idx: usize,
    clock_idx: usize,
    window: u64,
    mut work: BranchWork,
    out: &mut BranchCollector,
) {
    if !cx.pre_ctrl.clock_valid[clock_idx] {
        work.outputs[node_idx] = false;
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    }
    if window == u64::MAX {
        work.outputs[node_idx] = true;
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    }
    let Some(dbm_idx) = cx.program.clocks[clock_idx].dbm_index else {
        work.outputs[node_idx] = true;
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    };
    let w128 = i128::from(window);

    // Branch 1: anchor stays within `[0, window]`.
    let mut keep = work.clone();
    if out.record_outcome(keep.tighten_le(dbm_idx, w128)) {
        keep.post_ctrl.clock_valid[clock_idx] = true;
        keep.post_ctrl.clock_active[clock_idx] = true;
        keep.sources[dbm_idx] = Some(dbm_idx);
        keep.clock_decided[dbm_idx] = true;
        keep.outputs[node_idx] = true;
        eval_nodes_dfs(cx, node_idx + 1, keep, out);
    }

    // Branch 2: anchor expires (`>= window + 1`), permanently dead until next reset.
    if out.record_outcome(work.tighten_ge(dbm_idx, w128 + 1)) {
        work.post_ctrl.clock_valid[clock_idx] = false;
        work.post_ctrl.clock_active[clock_idx] = false;
        work.sources[dbm_idx] = None;
        work.clock_decided[dbm_idx] = true;
        work.outputs[node_idx] = false;
        eval_nodes_dfs(cx, node_idx + 1, work, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn branch_recency_buffer(
    cx: &StepCx<'_>,
    node_idx: usize,
    window: u64,
    op: ThresholdOp,
    threshold: usize,
    slot_clocks: &[usize],
    push_n: usize,
    mut work: BranchWork,
    out: &mut BranchCollector,
) {
    let k_slots = slot_clocks.len();
    let Some(rec_idx) = cx.program.recency_node_map[node_idx] else {
        work.outputs[node_idx] = op.eval(0, threshold);
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    };
    if k_slots == 0 {
        work.outputs[node_idx] = op.eval(0, threshold);
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    }

    let push_clamped = push_n.min(k_slots);
    let old_len = cx.pre_ctrl.recency_lens[rec_idx] as usize;
    let max_keep = old_len.min(k_slots - push_clamped);

    if window == u64::MAX {
        let new_len = push_clamped + max_keep;
        work.post_ctrl.recency_lens[rec_idx] = new_len as u8;
        for (slot, &clk) in slot_clocks.iter().enumerate() {
            work.post_ctrl.clock_valid[clk] = slot < new_len;
        }
        work.outputs[node_idx] = op.eval(new_len, threshold);
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    }

    let w128 = i128::from(window);
    // Slot ages are sorted `0 <= x_0 <= x_1 <= ... <= x_{old_len - 1}`, so only
    // `max_keep + 1` prefix cuts `m_prime ∈ 0..=max_keep` are possible.
    for m_prime in 0..=max_keep {
        let mut br = work.clone();
        let mut feasible = true;
        if m_prime > 0 {
            let last_kept_clk = slot_clocks[m_prime - 1];
            if let Some(dbm_idx) = cx.program.clocks[last_kept_clk].dbm_index
                && !out.record_outcome(br.tighten_le(dbm_idx, w128))
            {
                feasible = false;
            }
            // Record `guard_le` explicitly on every surviving slot for `T_accel`.
            if feasible {
                for &clk in &slot_clocks[..m_prime - 1] {
                    if let Some(dbm_idx) = cx.program.clocks[clk].dbm_index {
                        br.guard_le[dbm_idx] =
                            Some(br.guard_le[dbm_idx].map_or(w128, |cur| cur.min(w128)));
                    }
                }
            }
        }
        if feasible && m_prime < max_keep {
            let first_exp_clk = slot_clocks[m_prime];
            if let Some(dbm_idx) = cx.program.clocks[first_exp_clk].dbm_index
                && !out.record_outcome(br.tighten_ge(dbm_idx, w128 + 1))
            {
                feasible = false;
            }
        }
        if !feasible {
            continue;
        }

        let new_len = push_clamped + m_prime;
        br.post_ctrl.recency_lens[rec_idx] = new_len as u8;
        for (dst_slot, &dst_clk) in slot_clocks.iter().enumerate() {
            let active = dst_slot < new_len;
            br.post_ctrl.clock_valid[dst_clk] = active;
            br.post_ctrl.clock_active[dst_clk] = active;
            if let Some(dst_dbm) = cx.program.clocks[dst_clk].dbm_index {
                br.clock_decided[dst_dbm] = true;
                if dst_slot < push_clamped || !active {
                    br.sources[dst_dbm] = None;
                } else {
                    let src_clk = slot_clocks[dst_slot - push_clamped];
                    br.sources[dst_dbm] = cx.program.clocks[src_clk].dbm_index;
                }
            }
        }
        br.outputs[node_idx] = op.eval(new_len, threshold);
        eval_nodes_dfs(cx, node_idx + 1, br, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn branch_lru_register(
    cx: &StepCx<'_>,
    node_idx: usize,
    stream: usize,
    window: u64,
    body: usize,
    op: ThresholdOp,
    threshold: usize,
    slot_clocks: &[usize],
    reg_idx: usize,
    mut work: BranchWork,
    out: &mut BranchCollector,
) {
    let k_slots = slot_clocks.len();
    if k_slots == 0 {
        work.outputs[node_idx] = op.eval(0, threshold);
        eval_nodes_dfs(cx, node_idx + 1, work, out);
        return;
    }
    let reg_meta = &cx.program.lru_registers[reg_idx];
    let old_state = &cx.pre_ctrl.lru_states[reg_idx];
    let old_len = old_state.active_len as usize;
    let is_match = cx.stream_visible(stream) && work.outputs[body];

    let cut_range = if window == u64::MAX {
        old_len..=old_len
    } else {
        0..=old_len
    };
    let w128 = i128::from(window);

    for m_prime in cut_range {
        let mut base = work.clone();
        if window < u64::MAX {
            let mut feasible = true;
            if m_prime > 0 {
                let last_clk = slot_clocks[m_prime - 1];
                if let Some(dbm_idx) = cx.program.clocks[last_clk].dbm_index
                    && !out.record_outcome(base.tighten_le(dbm_idx, w128))
                {
                    feasible = false;
                }
                if feasible {
                    for &clk in &slot_clocks[..m_prime - 1] {
                        if let Some(dbm_idx) = cx.program.clocks[clk].dbm_index {
                            base.guard_le[dbm_idx] =
                                Some(base.guard_le[dbm_idx].map_or(w128, |cur| cur.min(w128)));
                        }
                    }
                }
            }
            if feasible && m_prime < old_len {
                let first_exp_clk = slot_clocks[m_prime];
                if let Some(dbm_idx) = cx.program.clocks[first_exp_clk].dbm_index
                    && !out.record_outcome(base.tighten_ge(dbm_idx, w128 + 1))
                {
                    feasible = false;
                }
            }
            if !feasible {
                continue;
            }
        }

        if !is_match {
            let mut tags = vec![0u32; k_slots];
            tags[..m_prime].copy_from_slice(&old_state.slot_named_tags[..m_prime]);
            base.post_ctrl.lru_states[reg_idx] = LruControlState {
                active_len: m_prime as u8,
                slot_named_tags: tags,
            };
            for (slot, &clk) in slot_clocks.iter().enumerate() {
                let active = slot < m_prime;
                base.post_ctrl.clock_valid[clk] = active;
                if let Some(dbm_idx) = cx.program.clocks[clk].dbm_index {
                    base.post_ctrl.clock_active[clk] = active;
                    base.clock_decided[dbm_idx] = true;
                    base.sources[dbm_idx] = active.then_some(dbm_idx);
                }
            }
            base.outputs[node_idx] = op.eval(m_prime, threshold);
            eval_nodes_dfs(cx, node_idx + 1, base, out);
            continue;
        }

        // 1. Hit an existing active slot `p ∈ 0..m_prime` (promote to slot 0 with clock 0).
        for p in 0..m_prime {
            let mut br = base.clone();
            let mut tags = vec![0u32; k_slots];
            tags[0] = old_state.slot_named_tags[p];
            let mut dst = 1usize;
            for (src, &tag) in old_state.slot_named_tags[..m_prime].iter().enumerate() {
                if src != p {
                    tags[dst] = tag;
                    dst += 1;
                }
            }
            br.post_ctrl.lru_states[reg_idx] = LruControlState {
                active_len: m_prime as u8,
                slot_named_tags: tags,
            };
            let mut src_slots = Vec::with_capacity(k_slots);
            src_slots.push(None);
            src_slots.extend((0..m_prime).filter(|&src| src != p).map(Some));
            src_slots.resize(k_slots, None);
            apply_lru_slot_clocks(cx.program, slot_clocks, m_prime, &src_slots, &mut br);
            br.lru_actions[reg_idx] = Some(LruStepAction {
                surviving_len: m_prime,
                k_slots,
                key_id_base: reg_meta.key_id_count,
                choice: LruKeyChoice::HitSlot(p),
            });
            br.outputs[node_idx] = op.eval(m_prime, threshold);
            eval_nodes_dfs(cx, node_idx + 1, br, out);
        }

        // 2. Insert a fixed named key `id ∈ 0..key_id_count` not currently in `0..m_prime`.
        let new_len = (m_prime + 1).min(k_slots);
        let mut insert_srcs = Vec::with_capacity(k_slots);
        insert_srcs.push(None);
        insert_srcs.extend((0..(new_len - 1)).map(Some));
        insert_srcs.resize(k_slots, None);

        for id in 0..reg_meta.key_id_count {
            let Ok(tag) = u32::try_from(id + 1) else {
                break;
            };
            if old_state.slot_named_tags[..m_prime].contains(&tag) {
                continue;
            }
            let mut br = base.clone();
            let mut tags = vec![0u32; k_slots];
            tags[0] = tag;
            tags[1..new_len].copy_from_slice(&old_state.slot_named_tags[..(new_len - 1)]);
            br.post_ctrl.lru_states[reg_idx] = LruControlState {
                active_len: new_len as u8,
                slot_named_tags: tags,
            };
            apply_lru_slot_clocks(cx.program, slot_clocks, new_len, &insert_srcs, &mut br);
            br.lru_actions[reg_idx] = Some(LruStepAction {
                surviving_len: m_prime,
                k_slots,
                key_id_base: reg_meta.key_id_count,
                choice: LruKeyChoice::NamedAbsent(id),
            });
            br.outputs[node_idx] = op.eval(new_len, threshold);
            eval_nodes_dfs(cx, node_idx + 1, br, out);
        }

        // 3. Insert a fresh unseen anonymous key when the domain is infinite.
        if reg_meta.infinite_domain {
            let mut br = base;
            let mut tags = vec![0u32; k_slots];
            tags[0] = 0;
            tags[1..new_len].copy_from_slice(&old_state.slot_named_tags[..(new_len - 1)]);
            br.post_ctrl.lru_states[reg_idx] = LruControlState {
                active_len: new_len as u8,
                slot_named_tags: tags,
            };
            apply_lru_slot_clocks(cx.program, slot_clocks, new_len, &insert_srcs, &mut br);
            br.lru_actions[reg_idx] = Some(LruStepAction {
                surviving_len: m_prime,
                k_slots,
                key_id_base: reg_meta.key_id_count,
                choice: LruKeyChoice::FreshAnon,
            });
            br.outputs[node_idx] = op.eval(new_len, threshold);
            eval_nodes_dfs(cx, node_idx + 1, br, out);
        }
    }
}

fn apply_lru_slot_clocks(
    program: &ClockMonitorProgram,
    slot_clocks: &[usize],
    new_len: usize,
    src_slots: &[Option<usize>],
    br: &mut BranchWork,
) {
    for (dst_slot, &dst_clk) in slot_clocks.iter().enumerate() {
        let active = dst_slot < new_len;
        br.post_ctrl.clock_valid[dst_clk] = active;
        if let Some(dst_dbm) = program.clocks[dst_clk].dbm_index {
            br.post_ctrl.clock_active[dst_clk] = active;
            br.clock_decided[dst_dbm] = true;
            br.sources[dst_dbm] = match src_slots[dst_slot] {
                Some(src_slot) => program.clocks[slot_clocks[src_slot]].dbm_index,
                None => None,
            };
        }
    }
}

/// Split any still-active DBM clock that was not reset or capped during node
/// evaluation (e.g., `prev_clock[stream]` on an invisible step) against its
/// `max_finite_window` so the post-state DBM strictly satisfies `0 <= x_c <= W_c`.
fn finalize_undecided_clocks_dfs(
    cx: &StepCx<'_>,
    clk_idx: usize,
    mut work: BranchWork,
    out: &mut BranchCollector,
) {
    if out.overflow {
        return;
    }
    if clk_idx == cx.program.clocks.len() {
        let post_dbm = work.mid_dbm.apply_clock_map(&work.sources);
        if !post_dbm.is_empty() {
            out.push(StepBranch {
                post_ctrl: work.post_ctrl,
                post_dbm,
                mid_dbm: work.mid_dbm,
                sources: work.sources,
                guard_le: work.guard_le,
                guard_ge: work.guard_ge,
                outputs: work.outputs,
                lru_actions: work.lru_actions,
            });
        }
        return;
    }

    let meta = cx.program.clocks[clk_idx];
    let Some(dbm_idx) = meta.dbm_index else {
        finalize_undecided_clocks_dfs(cx, clk_idx + 1, work, out);
        return;
    };
    if work.clock_decided[dbm_idx] {
        finalize_undecided_clocks_dfs(cx, clk_idx + 1, work, out);
        return;
    }
    let Some(w) = meta.max_finite_window else {
        work.clock_decided[dbm_idx] = true;
        finalize_undecided_clocks_dfs(cx, clk_idx + 1, work, out);
        return;
    };
    let w128 = i128::from(w);

    let mut stay = work.clone();
    if out.record_outcome(stay.tighten_le(dbm_idx, w128)) {
        stay.post_ctrl.clock_active[clk_idx] = true;
        stay.sources[dbm_idx] = Some(dbm_idx);
        stay.clock_decided[dbm_idx] = true;
        finalize_undecided_clocks_dfs(cx, clk_idx + 1, stay, out);
    }

    if out.record_outcome(work.tighten_ge(dbm_idx, w128 + 1)) {
        work.post_ctrl.clock_active[clk_idx] = false;
        if meta.role != ClockRole::StreamPrevious {
            work.post_ctrl.clock_valid[clk_idx] = false;
        }
        work.sources[dbm_idx] = None;
        work.clock_decided[dbm_idx] = true;
        finalize_undecided_clocks_dfs(cx, clk_idx + 1, work, out);
    }
}

/// Exact guarded macro-step candidate emitted by `T_accel`.
struct MacroStepCandidate {
    post_dbm: IntDbm,
    mid_dbm: IntDbm,
    sources: Vec<Option<usize>>,
    edge: TraceEdge,
    lru_actions: Vec<Option<LruStepAction>>,
    fixed_iterations: Option<u128>,
}

/// Attempt to construct an exact guarded macro-step `T_accel` accelerating
/// repeated execution of a concrete self-loop transition `branch`.
///
/// Soundness conditions:
/// 1. History-capable non-initial step with `branch.post_ctrl == *pre_ctrl`.
/// 2. No clock shifts/permutations: every preserved active clock satisfies
///    `sources[c] == Some(c)`.
/// 3. Every reset active clock `r ∈ R_loop` is already pinned to `0` in `pre_dbm`.
/// 4. At least one un-reset active clock exists.
/// 5. Per-step delay bounds `[l_step, u_step]` come strictly from actual edge
///    guards on `r ∈ R_loop` (plus `min_step_delay`), never from the reset
///    clock's own `formerly`/`since` window!
/// 6. Every un-reset active clock's lower guard already holds throughout `pre_dbm`,
///    and its upper guard is enforced at loop exit `x_r^(0) + D <= le`.
/// 7. Any LRU register update on the edge is idempotent (`HitSlot(0)`) or
///    single-slot fresh (`FreshAnon` with `k_slots == 1`).
/// 8. For `l_step >= 2` and `u_step > l_step`, only the exact gap-free Frobenius
///    ray `[k_0 * l_step, +∞)` is merged into a convex zone; for `l_step == u_step >= 2`,
///    only an exact single-multiplicity jump `k * l_step` is emitted (zero
///    fabricated non-multiples!).
fn try_build_macro_step(
    program: &ClockMonitorProgram,
    pre_ctrl: &MonitorControlState,
    pre_dbm: &IntDbm,
    letter: &MonitorLetter,
    vis_mask: u8,
    branch: &StepBranch,
) -> Option<MacroStepCandidate> {
    if !letter.can_be_history || branch.post_ctrl != *pre_ctrl {
        return None;
    }

    let pre_active = pre_ctrl.dbm_active_flags(program);
    let mut unreset_active = Vec::new();
    let mut reset_active = Vec::new();
    for (c, &is_act) in pre_active.iter().enumerate() {
        match branch.sources[c] {
            Some(old_c) => {
                if old_c != c || !is_act {
                    // Clock shift / permutation: not a pure reset+age self-loop.
                    return None;
                }
                unreset_active.push(c);
            }
            None if is_act => {
                if !pre_dbm.is_pinned_zero(c) {
                    // Wait for the 1-step entry transition to reset `c` to 0 first.
                    return None;
                }
                reset_active.push(c);
            }
            None => {}
        }
    }

    if unreset_active.is_empty() {
        return None;
    }

    // Verify LRU register actions are safely repeatable.
    for action in branch.lru_actions.iter().flatten() {
        match action.choice {
            LruKeyChoice::HitSlot(0) => {}
            LruKeyChoice::FreshAnon if action.k_slots == 1 => {}
            LruKeyChoice::HitSlot(_) | LruKeyChoice::NamedAbsent(_) | LruKeyChoice::FreshAnon => {
                return None;
            }
        }
    }

    // Extract single-step delay interval `[l_step, u_step]` purely from actual
    // edge guards on active reset clocks (all pinned to 0 in `pre_dbm`).
    let mut l_step = program.min_step_delay();
    let mut u_step: Option<i128> = None;
    for &r in &reset_active {
        if let Some(ge) = branch.guard_ge[r] {
            l_step = l_step.max(ge);
        }
        if let Some(le) = branch.guard_le[r] {
            u_step = Some(u_step.map_or(le, |cur| cur.min(le)));
        }
    }

    // If `u_step` is unbounded (`None`) or `0`, the 1-step transition already
    // reaches the exact same zone.
    let u = u_step?;
    if u == 0 || l_step > u {
        return None;
    }

    // Every un-reset active clock's lower guard must already hold on entry so
    // no intermediate iteration crosses a lower threshold.
    for &c in &unreset_active {
        if let Some(ge) = branch.guard_ge[c]
            && pre_dbm.lower_bound(c).is_none_or(|lb| lb < ge)
        {
            return None;
        }
    }

    let (macro_lo, macro_hi, fixed_iterations) =
        if let Some(frob) = frobenius_threshold_i128(l_step, u) {
            (frob, None, None)
        } else if l_step >= 2 && l_step == u {
            // Constant step `L >= 2`: emit only an exact integer multiple `k * L`
            // (`k >= 2`) so non-multiples are never fabricated.
            let mut min_slack: Option<i128> = None;
            for &c in &unreset_active {
                let le = branch.guard_le[c]?;
                let ub = pre_dbm.upper_bound(c)?;
                let slack = le - ub;
                min_slack = Some(min_slack.map_or(slack, |cur| cur.min(slack)));
            }
            let slack = min_slack?;
            let k = slack / l_step;
            if k < 2 {
                return None;
            }
            let exact_d = k.checked_mul(l_step)?;
            (exact_d, Some(exact_d), Some(k as u128))
        } else {
            return None;
        };

    let mut accel_mid = pre_dbm.clone();
    if !accel_mid.delay_active_interval(&pre_active, macro_lo, macro_hi) {
        return None;
    }
    for &c in &unreset_active {
        if let Some(le) = branch.guard_le[c]
            && !accel_mid.constrain_le(c, le)
        {
            return None;
        }
        if let Some(ge) = branch.guard_ge[c]
            && !accel_mid.constrain_ge(c, ge)
        {
            return None;
        }
    }

    let accel_post = accel_mid.apply_clock_map(&branch.sources);
    if accel_post.is_empty()
        || branch.post_dbm.subsumes(&accel_post)
        || pre_dbm.subsumes(&accel_post)
    {
        return None;
    }

    let lru_choices = branch
        .lru_actions
        .iter()
        .map(|opt| opt.map(|a| a.choice))
        .collect();
    let max_total_delay = compute_max_delay_bound(pre_dbm, &accel_mid, &pre_active, macro_hi);

    Some(MacroStepCandidate {
        post_dbm: accel_post,
        mid_dbm: accel_mid,
        sources: branch.sources.clone(),
        edge: TraceEdge::MacroLoop {
            letter_id: letter.id,
            vis_mask,
            l_step,
            u_step: Some(u),
            min_total_delay: macro_lo,
            max_total_delay,
            lru_choices,
        },
        lru_actions: branch.lru_actions.clone(),
        fixed_iterations,
    })
}

fn compute_single_step_delay_bounds(
    program: &ClockMonitorProgram,
    pre_dbm: &IntDbm,
    mid_dbm: &IntDbm,
    pre_active: &[bool],
) -> (i128, Option<i128>) {
    let mut lo = program.min_step_delay();
    let mut hi: Option<i128> = None;
    for (c, &is_act) in pre_active.iter().enumerate() {
        if !is_act {
            continue;
        }
        if let (Some(mid_lo), Some(pre_hi)) = (mid_dbm.lower_bound(c), pre_dbm.upper_bound(c)) {
            lo = lo.max(mid_lo - pre_hi);
        }
        if let (Some(mid_hi), Some(pre_lo)) = (mid_dbm.upper_bound(c), pre_dbm.lower_bound(c)) {
            let cand = mid_hi - pre_lo;
            hi = Some(hi.map_or(cand, |cur| cur.min(cand)));
        }
    }
    (lo, hi)
}

fn compute_max_delay_bound(
    pre_dbm: &IntDbm,
    mid_dbm: &IntDbm,
    pre_active: &[bool],
    initial_hi: Option<i128>,
) -> Option<i128> {
    let mut hi = initial_hi;
    for (c, &is_act) in pre_active.iter().enumerate() {
        if !is_act {
            continue;
        }
        if let (Some(mid_hi), Some(pre_lo)) = (mid_dbm.upper_bound(c), pre_dbm.lower_bound(c)) {
            let cand = mid_hi - pre_lo;
            hi = Some(hi.map_or(cand, |cur| cur.min(cand)));
        }
    }
    hi
}

// ---------------------------------------------------------------------------
// Symbolic BFS Zone Reachability & Independent Invariant Verification
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ExploredZone {
    ctrl: MonitorControlState,
    dbm: IntDbm,
    parent: Option<usize>,
    edge: TraceEdge,
    mid_dbm: IntDbm,
    sources: Vec<Option<usize>>,
    lru_actions: Vec<Option<LruStepAction>>,
    fixed_iterations: Option<u128>,
    superseded: bool,
}

/// Reusable explored history-zone fixpoint for repeated terminal reachability
/// queries on a fixed `(program, alphabet)` pair (for example, across CEGAR
/// iterations that vary only `is_terminal_bad`).
#[derive(Debug, Clone)]
pub struct MonitorZoneGraph {
    arena: Vec<ExploredZone>,
    visited_active: HashMap<MonitorControlState, Vec<usize>>,
    active_indices: Vec<usize>,
    explored_states: usize,
    explored_zones: usize,
    inductive_history_verified: bool,
    terminal_outputs: Vec<(usize, u8, Vec<bool>)>,
    expected_program: ClockMonitorProgram,
    expected_alphabet: Vec<MonitorLetter>,
}

impl MonitorZoneGraph {
    /// Explore the complete history-zone fixpoint for `(program, alphabet)`.
    ///
    /// When `config.verify_unsat_invariant` is enabled, also independently
    /// verifies 1-step history closure once and caches the deduplicated set of
    /// reachable `(letter_id, vis_mask, outputs)` triples so subsequent UNSAT
    /// terminal checks finish in a single linear scan over cached outputs.
    ///
    /// Returns `Err(reason)` when `ClockDiscipline::Arrival` is used or when
    /// `config.max_zones` is exceeded; callers can fall back to one-shot
    /// [`check_monitor_reachability`].
    pub fn build(
        program: &ClockMonitorProgram,
        alphabet: &[MonitorLetter],
        config: &MonitorSearchConfig,
    ) -> std::result::Result<Self, String> {
        if program.clock_discipline == ClockDiscipline::Arrival {
            return Err(ClockMonitorReject::OutOfOrderClock.to_string());
        }
        if !program_is_well_formed(program) {
            return Err("ClockMonitorProgram is not well-formed".to_string());
        }
        if let Some(reason) = has_uncoupled_lru_registers(program, alphabet) {
            return Err(reason);
        }

        let init_ctrl = program.initial_control_state();
        let init_dbm = IntDbm::zero(program.num_dbm_clocks);
        let mut arena: Vec<ExploredZone> = Vec::new();
        let mut visited_active: HashMap<MonitorControlState, Vec<usize>> = HashMap::new();
        let mut queue: VecDeque<usize> = VecDeque::new();

        for letter in alphabet {
            if !letter.can_be_history {
                continue;
            }
            for &vis_mask in &letter.allowed_vis_masks {
                let Some(branches) = compute_single_step_branches(
                    program, &init_ctrl, &init_dbm, letter, vis_mask, true,
                ) else {
                    return Err("DBM arithmetic overflow during initial zone expansion".to_string());
                };
                for br in branches {
                    if arena.len() >= config.max_zones {
                        return Err(format!(
                            "zone budget exceeded ({} >= max_zones {})",
                            arena.len(),
                            config.max_zones
                        ));
                    }
                    let lru_choices = br
                        .lru_actions
                        .iter()
                        .map(|opt| opt.map(|a| a.choice))
                        .collect();
                    let edge = TraceEdge::Initial {
                        letter_id: letter.id,
                        vis_mask,
                        lru_choices,
                    };
                    insert_zone_if_maximal(
                        &mut arena,
                        &mut visited_active,
                        &mut queue,
                        ExploredZone {
                            ctrl: br.post_ctrl,
                            dbm: br.post_dbm,
                            parent: None,
                            edge,
                            mid_dbm: br.mid_dbm,
                            sources: br.sources,
                            lru_actions: br.lru_actions,
                            fixed_iterations: None,
                            superseded: false,
                        },
                    );
                }
            }
        }

        while let Some(cur_idx) = queue.pop_front() {
            if arena[cur_idx].superseded {
                continue;
            }
            let pre_ctrl = arena[cur_idx].ctrl.clone();
            let pre_dbm = arena[cur_idx].dbm.clone();
            let pre_active = pre_ctrl.dbm_active_flags(program);

            for letter in alphabet {
                if !letter.can_be_history {
                    continue;
                }
                for &vis_mask in &letter.allowed_vis_masks {
                    let Some(branches) = compute_single_step_branches(
                        program, &pre_ctrl, &pre_dbm, letter, vis_mask, false,
                    ) else {
                        return Err("DBM arithmetic overflow during zone search".to_string());
                    };
                    for br in branches {
                        let (l_step, u_step) = compute_single_step_delay_bounds(
                            program,
                            &pre_dbm,
                            &br.mid_dbm,
                            &pre_active,
                        );
                        let lru_choices = br
                            .lru_actions
                            .iter()
                            .map(|opt| opt.map(|a| a.choice))
                            .collect();
                        let edge = TraceEdge::SingleStep {
                            letter_id: letter.id,
                            vis_mask,
                            l_step,
                            u_step,
                            lru_choices,
                        };
                        let macro_cand = if config.enable_loop_acceleration {
                            try_build_macro_step(
                                program, &pre_ctrl, &pre_dbm, letter, vis_mask, &br,
                            )
                        } else {
                            None
                        };

                        if arena.len() >= config.max_zones {
                            return Err(format!(
                                "zone budget exceeded ({} >= max_zones {})",
                                arena.len(),
                                config.max_zones
                            ));
                        }
                        insert_zone_if_maximal(
                            &mut arena,
                            &mut visited_active,
                            &mut queue,
                            ExploredZone {
                                ctrl: br.post_ctrl.clone(),
                                dbm: br.post_dbm,
                                parent: Some(cur_idx),
                                edge,
                                mid_dbm: br.mid_dbm,
                                sources: br.sources,
                                lru_actions: br.lru_actions,
                                fixed_iterations: None,
                                superseded: false,
                            },
                        );

                        if let Some(mc) = macro_cand {
                            if arena.len() >= config.max_zones {
                                return Err(format!(
                                    "zone budget exceeded ({} >= max_zones {})",
                                    arena.len(),
                                    config.max_zones
                                ));
                            }
                            insert_zone_if_maximal(
                                &mut arena,
                                &mut visited_active,
                                &mut queue,
                                ExploredZone {
                                    ctrl: br.post_ctrl,
                                    dbm: mc.post_dbm,
                                    parent: Some(cur_idx),
                                    edge: mc.edge,
                                    mid_dbm: mc.mid_dbm,
                                    sources: mc.sources,
                                    lru_actions: mc.lru_actions,
                                    fixed_iterations: mc.fixed_iterations,
                                    superseded: false,
                                },
                            );
                        }
                    }
                }
            }
        }

        let explored_states = visited_active.len();
        let mut active_indices: Vec<usize> = visited_active.values().flatten().copied().collect();
        active_indices.sort_unstable();
        let explored_zones = active_indices.len();

        let (inductive_history_verified, terminal_outputs) = if config.verify_unsat_invariant {
            let invariant: HashMap<MonitorControlState, Vec<IntDbm>> = visited_active
                .iter()
                .map(|(ctrl, idxs)| {
                    let zones = idxs.iter().map(|&i| arena[i].dbm.clone()).collect();
                    (ctrl.clone(), zones)
                })
                .collect();
            match verify_zone_history_closure(program, alphabet, &invariant) {
                Some(outputs) => (true, outputs),
                None => (false, Vec::new()),
            }
        } else {
            (false, Vec::new())
        };

        Ok(Self {
            arena,
            visited_active,
            active_indices,
            explored_states,
            explored_zones,
            inductive_history_verified,
            terminal_outputs,
            expected_program: program.clone(),
            expected_alphabet: alphabet.to_vec(),
        })
    }

    /// Number of distinct active discrete control states in the cached fixpoint.
    pub fn explored_states(&self) -> usize {
        self.explored_states
    }

    /// Number of non-subsumed active DBM zones in the cached fixpoint.
    pub fn explored_zones(&self) -> usize {
        self.explored_zones
    }

    /// Whether 1-step inductive history closure succeeded during [`Self::build`].
    pub fn inductive_history_verified(&self) -> bool {
        self.inductive_history_verified
    }

    /// Check whether `is_terminal_bad` is reachable via the empty history or a
    /// single terminal step out of this cached fixpoint. The caller must pass
    /// the same `(program, alphabet)` used in [`Self::build`].
    pub fn check_terminal(
        &self,
        program: &ClockMonitorProgram,
        alphabet: &[MonitorLetter],
        is_terminal_bad: &dyn Fn(usize, u8, &[bool]) -> bool,
        verify_unsat_invariant: bool,
    ) -> MonitorSearchResult {
        if program.clock_discipline == ClockDiscipline::Arrival {
            return MonitorSearchResult::ResourceCapped {
                reason: ClockMonitorReject::OutOfOrderClock.to_string(),
                explored_zones: 0,
            };
        }
        if !program_is_well_formed(program)
            || has_uncoupled_lru_registers(program, alphabet).is_some()
            || program != &self.expected_program
            || alphabet != self.expected_alphabet.as_slice()
        {
            return MonitorSearchResult::ResourceCapped {
                reason: "MonitorZoneGraph does not match supplied program or alphabet".to_string(),
                explored_zones: self.explored_zones,
            };
        }

        if self.inductive_history_verified
            && !self
                .terminal_outputs
                .iter()
                .any(|(lid, vm, outs)| is_terminal_bad(*lid, *vm, outs))
        {
            return MonitorSearchResult::Unreachable {
                explored_states: self.explored_states,
                explored_zones: self.explored_zones,
                inductive_verified: verify_unsat_invariant,
            };
        }

        let init_ctrl = program.initial_control_state();
        let init_dbm = IntDbm::zero(program.num_dbm_clocks);
        for letter in alphabet {
            if !letter.can_be_terminal {
                continue;
            }
            for &vis_mask in &letter.allowed_vis_masks {
                let Some(branches) = compute_single_step_branches(
                    program, &init_ctrl, &init_dbm, letter, vis_mask, true,
                ) else {
                    return MonitorSearchResult::ResourceCapped {
                        reason: "DBM arithmetic overflow during initial terminal check".to_string(),
                        explored_zones: self.explored_zones,
                    };
                };
                for br in branches {
                    if is_terminal_bad(letter.id, vis_mask, &br.outputs) {
                        let lru_choices = br
                            .lru_actions
                            .iter()
                            .map(|opt| opt.map(|a| a.choice))
                            .collect();
                        let seg = ResolvedPathSegment {
                            edge: TraceEdge::Initial {
                                letter_id: letter.id,
                                vis_mask,
                                lru_choices,
                            },
                            letter_id: letter.id,
                            vis_mask,
                            iterations: 1,
                            total_delay: 0,
                            lru_actions: br.lru_actions,
                        };
                        return MonitorSearchResult::Reachable {
                            segments: vec![seg],
                            total_events: 1,
                            macro_used: false,
                            explored_zones: self.arena.len() + 1,
                        };
                    }
                }
            }
        }

        for &cur_idx in &self.active_indices {
            let pre = &self.arena[cur_idx];
            let pre_active = pre.ctrl.dbm_active_flags(program);
            for letter in alphabet {
                if !letter.can_be_terminal {
                    continue;
                }
                for &vis_mask in &letter.allowed_vis_masks {
                    let Some(branches) = compute_single_step_branches(
                        program, &pre.ctrl, &pre.dbm, letter, vis_mask, false,
                    ) else {
                        return MonitorSearchResult::ResourceCapped {
                            reason: "DBM arithmetic overflow during terminal check".to_string(),
                            explored_zones: self.explored_zones,
                        };
                    };
                    for br in branches {
                        if is_terminal_bad(letter.id, vis_mask, &br.outputs) {
                            let (l_step, u_step) = compute_single_step_delay_bounds(
                                program,
                                &pre.dbm,
                                &br.mid_dbm,
                                &pre_active,
                            );
                            let lru_choices = br
                                .lru_actions
                                .iter()
                                .map(|opt| opt.map(|a| a.choice))
                                .collect();
                            let edge = TraceEdge::SingleStep {
                                letter_id: letter.id,
                                vis_mask,
                                l_step,
                                u_step,
                                lru_choices,
                            };
                            let terminal = ExploredZone {
                                ctrl: br.post_ctrl,
                                dbm: br.post_dbm,
                                parent: Some(cur_idx),
                                edge,
                                mid_dbm: br.mid_dbm,
                                sources: br.sources,
                                lru_actions: br.lru_actions,
                                fixed_iterations: None,
                                superseded: false,
                            };
                            return finish_reachable(program, &self.arena, terminal);
                        }
                    }
                }
            }
        }

        let inductive_verified = if verify_unsat_invariant {
            let invariant: HashMap<MonitorControlState, Vec<IntDbm>> = self
                .visited_active
                .iter()
                .map(|(ctrl, idxs)| {
                    let zones = idxs.iter().map(|&i| self.arena[i].dbm.clone()).collect();
                    (ctrl.clone(), zones)
                })
                .collect();
            verify_zone_invariant(program, alphabet, is_terminal_bad, &invariant)
        } else {
            false
        };

        MonitorSearchResult::Unreachable {
            explored_states: self.explored_states,
            explored_zones: self.explored_zones,
            inductive_verified,
        }
    }
}

/// Convenience wrapper around [`check_monitor_reachability`] using a
/// [`TargetEvalMode`] terminal specification.
pub fn check_monitor_target(
    program: &ClockMonitorProgram,
    alphabet: &[MonitorLetter],
    target: &TargetEvalMode,
    config: &MonitorSearchConfig,
) -> MonitorSearchResult {
    check_monitor_reachability(
        program,
        alphabet,
        &|_letter_id, _vis_mask, outputs| target.matches(outputs),
        config,
    )
}

/// Unbounded forward BFS reachability over exact integer DBM zones
/// `(MonitorControlState, IntDbm)` with expired-clock promotion, anti-chain
/// subsumption pruning, optional guarded loop acceleration (`T_accel`), and
/// optional independent UNSAT inductive-invariant verification.
pub fn check_monitor_reachability(
    program: &ClockMonitorProgram,
    alphabet: &[MonitorLetter],
    is_terminal_bad: &dyn Fn(usize, u8, &[bool]) -> bool,
    config: &MonitorSearchConfig,
) -> MonitorSearchResult {
    if program.clock_discipline == ClockDiscipline::Arrival {
        return MonitorSearchResult::ResourceCapped {
            reason: ClockMonitorReject::OutOfOrderClock.to_string(),
            explored_zones: 0,
        };
    }
    if !program_is_well_formed(program) {
        return MonitorSearchResult::ResourceCapped {
            reason: "ClockMonitorProgram is not well-formed".to_string(),
            explored_zones: 0,
        };
    }
    if let Some(reason) = has_uncoupled_lru_registers(program, alphabet) {
        return MonitorSearchResult::ResourceCapped {
            reason,
            explored_zones: 0,
        };
    }

    let init_ctrl = program.initial_control_state();
    let init_dbm = IntDbm::zero(program.num_dbm_clocks);
    let mut arena: Vec<ExploredZone> = Vec::new();
    let mut visited_active: HashMap<MonitorControlState, Vec<usize>> = HashMap::new();
    let mut queue: VecDeque<usize> = VecDeque::new();

    // Seed step 0 (empty history -> first event, zero preceding delay).
    for letter in alphabet {
        for &vis_mask in &letter.allowed_vis_masks {
            let Some(branches) = compute_single_step_branches(
                program, &init_ctrl, &init_dbm, letter, vis_mask, true,
            ) else {
                return MonitorSearchResult::ResourceCapped {
                    reason: "DBM arithmetic overflow during initial zone expansion".to_string(),
                    explored_zones: arena.len(),
                };
            };
            for br in branches {
                let lru_choices = br
                    .lru_actions
                    .iter()
                    .map(|opt| opt.map(|a| a.choice))
                    .collect();
                let edge = TraceEdge::Initial {
                    letter_id: letter.id,
                    vis_mask,
                    lru_choices,
                };
                if letter.can_be_terminal && is_terminal_bad(letter.id, vis_mask, &br.outputs) {
                    let seg = ResolvedPathSegment {
                        edge,
                        letter_id: letter.id,
                        vis_mask,
                        iterations: 1,
                        total_delay: 0,
                        lru_actions: br.lru_actions,
                    };
                    return MonitorSearchResult::Reachable {
                        segments: vec![seg],
                        total_events: 1,
                        macro_used: false,
                        explored_zones: arena.len() + 1,
                    };
                }
                if letter.can_be_history {
                    if arena.len() >= config.max_zones {
                        return MonitorSearchResult::ResourceCapped {
                            reason: format!(
                                "zone budget exceeded ({} >= max_zones {})",
                                arena.len(),
                                config.max_zones
                            ),
                            explored_zones: arena.len(),
                        };
                    }
                    insert_zone_if_maximal(
                        &mut arena,
                        &mut visited_active,
                        &mut queue,
                        ExploredZone {
                            ctrl: br.post_ctrl,
                            dbm: br.post_dbm,
                            parent: None,
                            edge,
                            mid_dbm: br.mid_dbm,
                            sources: br.sources,
                            lru_actions: br.lru_actions,
                            fixed_iterations: None,
                            superseded: false,
                        },
                    );
                }
            }
        }
    }

    // BFS over non-superseded active zones.
    while let Some(cur_idx) = queue.pop_front() {
        if arena[cur_idx].superseded {
            continue;
        }
        let pre_ctrl = arena[cur_idx].ctrl.clone();
        let pre_dbm = arena[cur_idx].dbm.clone();
        let pre_active = pre_ctrl.dbm_active_flags(program);

        for letter in alphabet {
            for &vis_mask in &letter.allowed_vis_masks {
                let Some(branches) = compute_single_step_branches(
                    program, &pre_ctrl, &pre_dbm, letter, vis_mask, false,
                ) else {
                    return MonitorSearchResult::ResourceCapped {
                        reason: "DBM arithmetic overflow during zone search".to_string(),
                        explored_zones: arena.len(),
                    };
                };
                for br in branches {
                    let (l_step, u_step) = compute_single_step_delay_bounds(
                        program,
                        &pre_dbm,
                        &br.mid_dbm,
                        &pre_active,
                    );
                    let lru_choices = br
                        .lru_actions
                        .iter()
                        .map(|opt| opt.map(|a| a.choice))
                        .collect();
                    let edge = TraceEdge::SingleStep {
                        letter_id: letter.id,
                        vis_mask,
                        l_step,
                        u_step,
                        lru_choices,
                    };

                    if letter.can_be_terminal && is_terminal_bad(letter.id, vis_mask, &br.outputs) {
                        let terminal = ExploredZone {
                            ctrl: br.post_ctrl,
                            dbm: br.post_dbm,
                            parent: Some(cur_idx),
                            edge,
                            mid_dbm: br.mid_dbm,
                            sources: br.sources,
                            lru_actions: br.lru_actions,
                            fixed_iterations: None,
                            superseded: false,
                        };
                        return finish_reachable(program, &arena, terminal);
                    }

                    let macro_cand = if config.enable_loop_acceleration {
                        try_build_macro_step(program, &pre_ctrl, &pre_dbm, letter, vis_mask, &br)
                    } else {
                        None
                    };

                    if letter.can_be_history {
                        if arena.len() >= config.max_zones {
                            return MonitorSearchResult::ResourceCapped {
                                reason: format!(
                                    "zone budget exceeded ({} >= max_zones {})",
                                    arena.len(),
                                    config.max_zones
                                ),
                                explored_zones: arena.len(),
                            };
                        }
                        insert_zone_if_maximal(
                            &mut arena,
                            &mut visited_active,
                            &mut queue,
                            ExploredZone {
                                ctrl: br.post_ctrl.clone(),
                                dbm: br.post_dbm,
                                parent: Some(cur_idx),
                                edge,
                                mid_dbm: br.mid_dbm,
                                sources: br.sources,
                                lru_actions: br.lru_actions,
                                fixed_iterations: None,
                                superseded: false,
                            },
                        );
                    }

                    if let Some(mc) = macro_cand {
                        if arena.len() >= config.max_zones {
                            return MonitorSearchResult::ResourceCapped {
                                reason: format!(
                                    "zone budget exceeded ({} >= max_zones {})",
                                    arena.len(),
                                    config.max_zones
                                ),
                                explored_zones: arena.len(),
                            };
                        }
                        insert_zone_if_maximal(
                            &mut arena,
                            &mut visited_active,
                            &mut queue,
                            ExploredZone {
                                ctrl: br.post_ctrl,
                                dbm: mc.post_dbm,
                                parent: Some(cur_idx),
                                edge: mc.edge,
                                mid_dbm: mc.mid_dbm,
                                sources: mc.sources,
                                lru_actions: mc.lru_actions,
                                fixed_iterations: mc.fixed_iterations,
                                superseded: false,
                            },
                        );
                    }
                }
            }
        }
    }

    let explored_states = visited_active.len();
    let explored_zones: usize = visited_active.values().map(Vec::len).sum();
    let inductive_verified = if config.verify_unsat_invariant {
        let invariant: HashMap<MonitorControlState, Vec<IntDbm>> = visited_active
            .into_iter()
            .map(|(ctrl, idxs)| {
                let zones = idxs.into_iter().map(|i| arena[i].dbm.clone()).collect();
                (ctrl, zones)
            })
            .collect();
        verify_zone_invariant(program, alphabet, is_terminal_bad, &invariant)
    } else {
        false
    };

    MonitorSearchResult::Unreachable {
        explored_states,
        explored_zones,
        inductive_verified,
    }
}

fn insert_zone_if_maximal(
    arena: &mut Vec<ExploredZone>,
    visited_active: &mut HashMap<MonitorControlState, Vec<usize>>,
    queue: &mut VecDeque<usize>,
    candidate: ExploredZone,
) {
    if let Some(bucket) = visited_active.get_mut(&candidate.ctrl) {
        if bucket
            .iter()
            .any(|&idx| arena[idx].dbm.subsumes(&candidate.dbm))
        {
            return;
        }
        bucket.retain(|&idx| {
            if candidate.dbm.subsumes(&arena[idx].dbm) {
                arena[idx].superseded = true;
                false
            } else {
                true
            }
        });
        let new_idx = arena.len();
        arena.push(candidate);
        bucket.push(new_idx);
        queue.push_back(new_idx);
        return;
    }
    let key = candidate.ctrl.clone();
    let new_idx = arena.len();
    arena.push(candidate);
    visited_active.insert(key, vec![new_idx]);
    queue.push_back(new_idx);
}

fn finish_reachable(
    program: &ClockMonitorProgram,
    arena: &[ExploredZone],
    terminal: ExploredZone,
) -> MonitorSearchResult {
    let explored_zones = arena.len() + 1;
    let Some((segments, total_events, total_span, macro_used)) =
        reconstruct_witness_segments(program, arena, &terminal)
    else {
        return MonitorSearchResult::ResourceCapped {
            reason: "failed to extract integer witness from feasible DBM path".to_string(),
            explored_zones,
        };
    };
    if total_span > MAX_TIMESTAMP_SPAN {
        return MonitorSearchResult::ResourceCapped {
            reason: format!(
                "witness timestamp span {total_span} exceeds i64 domain span {MAX_TIMESTAMP_SPAN}"
            ),
            explored_zones,
        };
    }
    MonitorSearchResult::Reachable {
        segments,
        total_events,
        macro_used,
        explored_zones,
    }
}

fn reconstruct_witness_segments(
    program: &ClockMonitorProgram,
    arena: &[ExploredZone],
    terminal: &ExploredZone,
) -> Option<(Vec<ResolvedPathSegment>, u128, u128, bool)> {
    let mut x_cur = terminal.dbm.sample_point()?;
    let mut rev_segments = Vec::new();
    let mut total_events = 0u128;
    let mut total_span = 0u128;
    let mut macro_used = false;
    let mut cur: &ExploredZone = terminal;

    loop {
        match &cur.edge {
            TraceEdge::Initial {
                letter_id,
                vis_mask,
                ..
            } => {
                rev_segments.push(ResolvedPathSegment {
                    edge: cur.edge.clone(),
                    letter_id: *letter_id,
                    vis_mask: *vis_mask,
                    iterations: 1,
                    total_delay: 0,
                    lru_actions: cur.lru_actions.clone(),
                });
                total_events = total_events.checked_add(1)?;
                break;
            }
            TraceEdge::SingleStep {
                letter_id,
                vis_mask,
                ..
            } => {
                let p_idx = cur.parent?;
                let pre = arena.get(p_idx)?;
                let (chosen_d, x_prev) = solve_backward_delay(
                    program,
                    pre,
                    cur,
                    &x_cur,
                    program.min_step_delay(),
                    None,
                )?;
                let d_u128 = u128::try_from(chosen_d).ok()?;
                rev_segments.push(ResolvedPathSegment {
                    edge: cur.edge.clone(),
                    letter_id: *letter_id,
                    vis_mask: *vis_mask,
                    iterations: 1,
                    total_delay: d_u128,
                    lru_actions: cur.lru_actions.clone(),
                });
                total_events = total_events.checked_add(1)?;
                total_span = total_span.checked_add(d_u128)?;
                x_cur = x_prev;
                cur = pre;
            }
            TraceEdge::MacroLoop {
                letter_id,
                vis_mask,
                l_step,
                u_step,
                min_total_delay,
                max_total_delay,
                ..
            } => {
                let p_idx = cur.parent?;
                let pre = arena.get(p_idx)?;
                let (chosen_d, x_prev) = solve_backward_delay(
                    program,
                    pre,
                    cur,
                    &x_cur,
                    *min_total_delay,
                    *max_total_delay,
                )?;
                let d_u128 = u128::try_from(chosen_d).ok()?;
                let iterations = match cur.fixed_iterations {
                    Some(k) => k,
                    None => solve_macro_iterations(d_u128, *l_step, *u_step)?,
                };
                macro_used = true;
                rev_segments.push(ResolvedPathSegment {
                    edge: cur.edge.clone(),
                    letter_id: *letter_id,
                    vis_mask: *vis_mask,
                    iterations,
                    total_delay: d_u128,
                    lru_actions: cur.lru_actions.clone(),
                });
                total_events = total_events.checked_add(iterations)?;
                total_span = total_span.checked_add(d_u128)?;
                x_cur = x_prev;
                cur = pre;
            }
        }
    }

    rev_segments.reverse();
    Some((rev_segments, total_events, total_span, macro_used))
}

fn solve_backward_delay(
    program: &ClockMonitorProgram,
    pre: &ExploredZone,
    cur: &ExploredZone,
    x_next: &[i128],
    min_d: i128,
    max_d: Option<i128>,
) -> Option<(i128, Vec<i128>)> {
    let n_dbm = program.num_dbm_clocks;
    let mut pinned = cur.mid_dbm.clone();
    for (new_c, src_opt) in cur.sources.iter().enumerate() {
        if let Some(old_c) = *src_opt {
            let val = *x_next.get(new_c)?;
            if !pinned.constrain_le(old_c, val) || !pinned.constrain_ge(old_c, val) {
                return None;
            }
        }
    }
    let x_mid = pinned.sample_point()?;
    let pre_active = pre.ctrl.dbm_active_flags(program);

    let mut d_lo = min_d.max(0);
    let mut d_hi = max_d;
    for (c, &is_act) in pre_active.iter().enumerate().take(n_dbm) {
        if !is_act {
            continue;
        }
        if let Some(ub) = pre.dbm.upper_bound(c) {
            d_lo = d_lo.max(x_mid[c] - ub);
        }
        if let Some(lb) = pre.dbm.lower_bound(c) {
            let cand = x_mid[c] - lb;
            d_hi = Some(d_hi.map_or(cand, |h| h.min(cand)));
        }
    }
    if d_hi.is_some_and(|h| d_lo > h) {
        return None;
    }
    let chosen_d = d_lo;
    let mut x_prev = vec![0i128; n_dbm];
    for (c, &is_act) in pre_active.iter().enumerate().take(n_dbm) {
        if is_act {
            x_prev[c] = x_mid[c] - chosen_d;
        }
    }
    Some((chosen_d, x_prev))
}

fn solve_macro_iterations(total_delay: u128, l_step: i128, u_step: Option<i128>) -> Option<u128> {
    let l = u128::try_from(l_step).ok()?;
    let n = match u_step {
        None => {
            if total_delay < l {
                return None;
            }
            1
        }
        Some(u_raw) => {
            let u = u128::try_from(u_raw).ok()?;
            if u == 0 {
                if total_delay == 0 && l == 0 {
                    1
                } else {
                    return None;
                }
            } else if total_delay == 0 {
                if l == 0 { 1 } else { return None }
            } else {
                let k = total_delay.div_ceil(u);
                if k.checked_mul(l)? > total_delay || total_delay > k.checked_mul(u)? {
                    return None;
                }
                k
            }
        }
    };
    Some(n)
}

fn has_uncoupled_lru_registers(
    program: &ClockMonitorProgram,
    alphabet: &[MonitorLetter],
) -> Option<String> {
    if program.lru_registers.len() <= 1 {
        return None;
    }
    let mut seen_sigs = BTreeSet::new();
    for reg in &program.lru_registers {
        let Some((sig_id, path)) = &reg.key_field else {
            return Some(
                "multiple untagged LRU distinct registers have uncoupled single-step key choices"
                    .to_string(),
            );
        };
        if !seen_sigs.insert(*sig_id) {
            return Some(
                ClockMonitorReject::UnsupportedSharedLruKeys {
                    field: format!("sig#{sig_id}.{}", path.join(".")),
                }
                .to_string(),
            );
        }
    }
    if alphabet
        .iter()
        .any(|l| l.sig_id.is_none() && l.allowed_vis_masks.iter().any(|&m| m != 0))
    {
        return Some(
            "multiple LRU distinct registers cannot share a visible letter without a signature id"
                .to_string(),
        );
    }
    None
}

fn program_is_well_formed(program: &ClockMonitorProgram) -> bool {
    if program.num_streams == 0
        || program.num_streams > 8
        || program.stream_prev_clock.len() != program.num_streams
        || program.leaf_nodes.len() != program.num_streams
        || program.recency_node_map.len() != program.nodes.len()
        || program.node_cross_stream_used.len() != program.nodes.len()
    {
        return false;
    }
    if program
        .leaf_nodes
        .iter()
        .any(|m| m.values().any(|&idx| idx >= program.nodes.len()))
    {
        return false;
    }
    if program.clocks.iter().any(|c| {
        c.stream >= program.num_streams
            || c.max_finite_window.is_some_and(|w| w == u64::MAX)
            || c.dbm_index.is_some_and(|idx| idx >= program.num_dbm_clocks)
    }) {
        return false;
    }

    let mut used_clocks = vec![false; program.clocks.len()];
    for (stream, clk_opt) in program.stream_prev_clock.iter().enumerate() {
        if let Some(clk) = *clk_opt {
            let Some(meta) = program.clocks.get(clk) else {
                return false;
            };
            if meta.stream != stream || meta.role != ClockRole::StreamPrevious || used_clocks[clk] {
                return false;
            }
            used_clocks[clk] = true;
        }
    }
    if program
        .recency_node_map
        .iter()
        .flatten()
        .any(|&rec_idx| rec_idx >= program.num_recency_nodes)
    {
        return false;
    }

    let mut claim_clock = |clk: usize, stream: usize, role: ClockRole, window: u64| -> bool {
        let Some(meta) = program.clocks.get(clk) else {
            return false;
        };
        let expected_win = (window < u64::MAX).then_some(window);
        if used_clocks[clk]
            || meta.stream != stream
            || meta.role != role
            || meta.max_finite_window != expected_win
        {
            return false;
        }
        used_clocks[clk] = true;
        true
    };

    let mut used_prev_bits = vec![false; program.num_prev_bits];
    let mut used_lru_regs = vec![false; program.lru_registers.len()];
    for (idx, node) in program.nodes.iter().enumerate() {
        let ok = match node {
            MonitorNode::Const(_) => true,
            MonitorNode::Atom { atom_id } => *atom_id < program.num_atoms,
            MonitorNode::Not(inner) => *inner < idx,
            MonitorNode::And(left, right) | MonitorNode::Or(left, right) => {
                *left < idx && *right < idx
            }
            MonitorNode::Formerly {
                stream,
                window,
                body,
                clock_idx,
            } => {
                *stream < program.num_streams
                    && *body < idx
                    && claim_clock(*clock_idx, *stream, ClockRole::Formerly, *window)
            }
            MonitorNode::Since {
                stream,
                window,
                left,
                right,
                clock_idx,
            } => {
                *stream < program.num_streams
                    && *left < idx
                    && *right < idx
                    && claim_clock(*clock_idx, *stream, ClockRole::Since, *window)
            }
            MonitorNode::Previous {
                stream,
                window,
                body,
                prev_bit_idx,
            } => {
                let prev_clk_ok = *stream < program.num_streams
                    && program.stream_prev_clock[*stream].is_some_and(|clk| {
                        *window == u64::MAX
                            || program.clocks[clk]
                                .max_finite_window
                                .is_some_and(|w| w >= *window)
                    });
                let bit_ok =
                    *prev_bit_idx < program.num_prev_bits && !used_prev_bits[*prev_bit_idx];
                if bit_ok {
                    used_prev_bits[*prev_bit_idx] = true;
                }
                prev_clk_ok && *body < idx && bit_ok
            }
            MonitorNode::RecencyCount {
                stream,
                window,
                body,
                op,
                threshold,
                slot_clocks,
            } => {
                *stream < program.num_streams
                    && *body < idx
                    && slot_clocks.len() == op.required_slots(*threshold)
                    && slot_clocks.len() <= u8::MAX as usize
                    && slot_clocks
                        .iter()
                        .all(|&c| claim_clock(c, *stream, ClockRole::RecencySlot, *window))
            }
            MonitorNode::RecencyNonNegSum {
                stream,
                window,
                body,
                op,
                threshold,
                weight_atom_id,
                slot_clocks,
            } => {
                *stream < program.num_streams
                    && *body < idx
                    && *weight_atom_id < program.num_weight_atoms
                    && slot_clocks.len() == op.required_slots(*threshold)
                    && slot_clocks.len() <= u8::MAX as usize
                    && slot_clocks
                        .iter()
                        .all(|&c| claim_clock(c, *stream, ClockRole::RecencySlot, *window))
            }
            MonitorNode::LruDistinct {
                stream,
                window,
                body,
                key_id_count,
                op,
                threshold,
                slot_clocks,
                reg_idx,
            } => {
                let reg_ok = program.lru_registers.get(*reg_idx).is_some_and(|reg| {
                    !used_lru_regs[*reg_idx]
                        && reg.stream == *stream
                        && reg.window == *window
                        && reg.k_slots == slot_clocks.len()
                        && reg.key_id_count == *key_id_count
                        && reg.key_id_count < u32::MAX as usize
                        && reg.slot_clocks == *slot_clocks
                });
                if reg_ok {
                    used_lru_regs[*reg_idx] = true;
                }
                *stream < program.num_streams
                    && *body < idx
                    && reg_ok
                    && slot_clocks.len() == op.required_slots(*threshold)
                    && slot_clocks.len() <= u8::MAX as usize
                    && slot_clocks
                        .iter()
                        .all(|&c| claim_clock(c, *stream, ClockRole::LruSlot, *window))
            }
        };
        if !ok {
            return false;
        }
    }
    if used_clocks.iter().any(|&u| !u)
        || used_prev_bits.iter().any(|&u| !u)
        || used_lru_regs.iter().any(|&u| !u)
    {
        return false;
    }

    // Recompute private cached tables (`dbm_index`, `num_dbm_clocks`,
    // `recency_node_map`, `num_recency_nodes`, `node_cross_stream_used`)
    // to reject tampered deserialized programs.
    let mut canonical = program.clone();
    canonical.finalize();
    canonical.clocks == program.clocks
        && canonical.num_dbm_clocks == program.num_dbm_clocks
        && canonical.recency_node_map == program.recency_node_map
        && canonical.num_recency_nodes == program.num_recency_nodes
        && canonical.node_cross_stream_used == program.node_cross_stream_used
}

fn ctrl_is_well_formed(program: &ClockMonitorProgram, ctrl: &MonitorControlState) -> bool {
    if ctrl.clock_valid.len() != program.clocks.len()
        || ctrl.clock_active.len() != program.clocks.len()
        || ctrl.has_prev.len() != program.num_streams
        || ctrl.prev_bits.len() != program.num_prev_bits
        || ctrl.recency_lens.len() != program.num_recency_nodes
        || ctrl.lru_states.len() != program.lru_registers.len()
    {
        return false;
    }
    for (node_idx, node) in program.nodes.iter().enumerate() {
        match node {
            MonitorNode::RecencyCount { slot_clocks, .. }
            | MonitorNode::RecencyNonNegSum { slot_clocks, .. } => {
                if let Some(&Some(rec_idx)) = program.recency_node_map.get(node_idx)
                    && ctrl
                        .recency_lens
                        .get(rec_idx)
                        .is_none_or(|&len| usize::from(len) > slot_clocks.len())
                {
                    return false;
                }
            }
            MonitorNode::LruDistinct {
                slot_clocks,
                reg_idx,
                ..
            } => {
                let Some(lru_state) = ctrl.lru_states.get(*reg_idx) else {
                    return false;
                };
                if usize::from(lru_state.active_len) > slot_clocks.len()
                    || lru_state.slot_named_tags.len() < slot_clocks.len()
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    for (reg, lru_state) in program.lru_registers.iter().zip(&ctrl.lru_states) {
        if lru_state.slot_named_tags.len() != reg.k_slots
            || usize::from(lru_state.active_len) > reg.k_slots
        {
            return false;
        }
        let active_len = usize::from(lru_state.active_len);
        for &tag in &lru_state.slot_named_tags[..active_len] {
            if tag > 0
                && usize::try_from(tag - 1)
                    .ok()
                    .is_none_or(|id| id >= reg.key_id_count)
            {
                return false;
            }
        }
    }
    true
}

fn close_and_validate_zones(
    program: &ClockMonitorProgram,
    visited_zones: &HashMap<MonitorControlState, Vec<IntDbm>>,
) -> Option<HashMap<MonitorControlState, Vec<IntDbm>>> {
    if program.clock_discipline == ClockDiscipline::Arrival || !program_is_well_formed(program) {
        return None;
    }
    let expected_dim = program.num_dbm_clocks.checked_add(1)?;
    let expected_len = expected_dim.checked_mul(expected_dim)?;
    let mut closed_zones: HashMap<MonitorControlState, Vec<IntDbm>> =
        HashMap::with_capacity(visited_zones.len());
    for (ctrl, zones) in visited_zones {
        if !ctrl_is_well_formed(program, ctrl) {
            return None;
        }
        let mut closed_vec = Vec::with_capacity(zones.len());
        for raw_dbm in zones {
            if raw_dbm.dim != expected_dim || raw_dbm.entries.len() != expected_len {
                return None;
            }
            let mut dbm = raw_dbm.clone();
            if dbm.try_close() != DbmCloseOutcome::Closed {
                return None;
            }
            closed_vec.push(dbm);
        }
        closed_zones.insert(ctrl.clone(), closed_vec);
    }
    Some(closed_zones)
}

fn verify_zone_history_closure(
    program: &ClockMonitorProgram,
    alphabet: &[MonitorLetter],
    visited_zones: &HashMap<MonitorControlState, Vec<IntDbm>>,
) -> Option<Vec<(usize, u8, Vec<bool>)>> {
    if has_uncoupled_lru_registers(program, alphabet).is_some() {
        return None;
    }
    let closed_zones = close_and_validate_zones(program, visited_zones)?;
    let init_ctrl = program.initial_control_state();
    let init_dbm = IntDbm::zero(program.num_dbm_clocks);
    let mut seen: HashSet<(usize, u8, Vec<bool>)> = HashSet::new();

    for letter in alphabet {
        for &vis_mask in &letter.allowed_vis_masks {
            let branches = compute_single_step_branches(
                program, &init_ctrl, &init_dbm, letter, vis_mask, true,
            )?;
            for br in branches {
                if letter.can_be_terminal {
                    seen.insert((letter.id, vis_mask, br.outputs));
                }
                if letter.can_be_history {
                    let mut post = br.post_dbm;
                    match post.try_close() {
                        DbmCloseOutcome::Closed => {}
                        DbmCloseOutcome::Empty => continue,
                        DbmCloseOutcome::ArithmeticOverflow => return None,
                    }
                    if !zone_is_subsumed(&closed_zones, &br.post_ctrl, &post) {
                        return None;
                    }
                }
            }
        }
    }

    for (ctrl, zones) in &closed_zones {
        for dbm in zones {
            for letter in alphabet {
                for &vis_mask in &letter.allowed_vis_masks {
                    let branches =
                        compute_single_step_branches(program, ctrl, dbm, letter, vis_mask, false)?;
                    for br in branches {
                        if letter.can_be_terminal {
                            seen.insert((letter.id, vis_mask, br.outputs));
                        }
                        if letter.can_be_history {
                            let mut post = br.post_dbm;
                            match post.try_close() {
                                DbmCloseOutcome::Closed => {}
                                DbmCloseOutcome::Empty => continue,
                                DbmCloseOutcome::ArithmeticOverflow => return None,
                            }
                            if !zone_is_subsumed(&closed_zones, &br.post_ctrl, &post) {
                                return None;
                            }
                        }
                    }
                }
            }
        }
    }

    Some(seen.into_iter().collect())
}

/// Independent inductive-invariant checker for an UNSAT zone fixpoint:
/// 1. Every initial step is safe (not `is_terminal_bad`) and (if history-capable)
///    subsumed by `visited_zones`.
/// 2. Every 1-step post-image of every zone in `visited_zones` is safe and (if
///    history-capable) subsumed by `visited_zones`.
pub fn verify_zone_invariant(
    program: &ClockMonitorProgram,
    alphabet: &[MonitorLetter],
    is_terminal_bad: &dyn Fn(usize, u8, &[bool]) -> bool,
    visited_zones: &HashMap<MonitorControlState, Vec<IntDbm>>,
) -> bool {
    if has_uncoupled_lru_registers(program, alphabet).is_some() {
        return false;
    }
    let Some(closed_zones) = close_and_validate_zones(program, visited_zones) else {
        return false;
    };

    let init_ctrl = program.initial_control_state();
    let init_dbm = IntDbm::zero(program.num_dbm_clocks);

    for letter in alphabet {
        for &vis_mask in &letter.allowed_vis_masks {
            let Some(branches) = compute_single_step_branches(
                program, &init_ctrl, &init_dbm, letter, vis_mask, true,
            ) else {
                return false;
            };
            for br in branches {
                if letter.can_be_terminal && is_terminal_bad(letter.id, vis_mask, &br.outputs) {
                    return false;
                }
                if letter.can_be_history {
                    let mut post = br.post_dbm.clone();
                    match post.try_close() {
                        DbmCloseOutcome::Closed => {}
                        DbmCloseOutcome::Empty => continue,
                        DbmCloseOutcome::ArithmeticOverflow => return false,
                    }
                    if !zone_is_subsumed(&closed_zones, &br.post_ctrl, &post) {
                        return false;
                    }
                }
            }
        }
    }

    for (ctrl, zones) in &closed_zones {
        for dbm in zones {
            for letter in alphabet {
                for &vis_mask in &letter.allowed_vis_masks {
                    let Some(branches) =
                        compute_single_step_branches(program, ctrl, dbm, letter, vis_mask, false)
                    else {
                        return false;
                    };
                    for br in branches {
                        if letter.can_be_terminal
                            && is_terminal_bad(letter.id, vis_mask, &br.outputs)
                        {
                            return false;
                        }
                        if letter.can_be_history {
                            let mut post = br.post_dbm.clone();
                            match post.try_close() {
                                DbmCloseOutcome::Closed => {}
                                DbmCloseOutcome::Empty => continue,
                                DbmCloseOutcome::ArithmeticOverflow => return false,
                            }
                            if !zone_is_subsumed(&closed_zones, &br.post_ctrl, &post) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
    }

    true
}

fn zone_is_subsumed(
    visited_zones: &HashMap<MonitorControlState, Vec<IntDbm>>,
    ctrl: &MonitorControlState,
    dbm: &IntDbm,
) -> bool {
    visited_zones
        .get(ctrl)
        .is_some_and(|zones| zones.iter().any(|z| z.subsumes(dbm)))
}

// ---------------------------------------------------------------------------
// Concrete Witness Expansion & Independent Reference Replay Evaluator
// ---------------------------------------------------------------------------

/// Expand solved symbolic witness segments into explicit [`ConcreteTimedStep`]s
/// using exact Euclidean division `D = N * q + rem` (`rem` steps of `q + 1`,
/// `N - rem` steps of `q`) for `MacroLoop` segments.
///
/// Returns [`ExpandedPath::OverBudget`] without allocating when `total_events`
/// exceeds `max_events` or the total elapsed span exceeds `i64::MAX - i64::MIN`.
pub fn expand_witness_path(edges: &[ResolvedPathSegment], max_events: usize) -> ExpandedPath {
    let mut total_events = 0u128;
    let mut total_span = 0u128;
    for seg in edges {
        total_events = total_events.saturating_add(seg.iterations);
        total_span = total_span.saturating_add(seg.total_delay);
    }

    if total_span > MAX_TIMESTAMP_SPAN {
        return ExpandedPath::OverBudget {
            total_events,
            summary: format!(
                "witness timestamp span {total_span} exceeds i64 domain ({} segment(s), {total_events} event(s))",
                edges.len()
            ),
        };
    }

    if total_events > max_events as u128 {
        let macro_count = edges
            .iter()
            .filter(|seg| matches!(seg.edge, TraceEdge::MacroLoop { .. }))
            .count();
        return ExpandedPath::OverBudget {
            total_events,
            summary: format!(
                "exact witness requires {total_events} event(s) over span {total_span}s across {} segment(s) ({macro_count} macro loop(s)), exceeding max_events={max_events}",
                edges.len()
            ),
        };
    }

    let mut cur_ts: i128 = if total_span <= i64::MAX as u128 {
        0
    } else {
        i128::from(i64::MIN)
    };

    let num_regs = edges.iter().map(|s| s.lru_actions.len()).max().unwrap_or(0);
    let mut lru_tables: Vec<Vec<usize>> = vec![Vec::new(); num_regs];
    let mut next_fresh: Vec<usize> = vec![0; num_regs];
    let mut fresh_inited: Vec<bool> = vec![false; num_regs];

    let mut steps = Vec::with_capacity(total_events as usize);
    for seg in edges {
        let n = seg.iterations;
        if n == 0 {
            continue;
        }
        let q = seg.total_delay / n;
        let rem = seg.total_delay % n;
        for iter_idx in 0..n {
            let delta = if iter_idx < rem { q + 1 } else { q };
            cur_ts += delta as i128;
            let Ok(timestamp) = i64::try_from(cur_ts) else {
                return ExpandedPath::OverBudget {
                    total_events,
                    summary: "timestamp overflow during concrete witness expansion".to_string(),
                };
            };
            let mut step_key: Option<usize> = None;
            for (reg_idx, act_opt) in seg.lru_actions.iter().enumerate() {
                let Some(act) = act_opt else {
                    continue;
                };
                if !fresh_inited[reg_idx] {
                    next_fresh[reg_idx] = act.key_id_base;
                    fresh_inited[reg_idx] = true;
                }
                let table = &mut lru_tables[reg_idx];
                if table.len() > act.surviving_len {
                    table.truncate(act.surviving_len);
                }
                let chosen_id = match act.choice {
                    LruKeyChoice::HitSlot(p) => {
                        let id = if p < table.len() {
                            table.remove(p)
                        } else {
                            let id = next_fresh[reg_idx];
                            next_fresh[reg_idx] = next_fresh[reg_idx].saturating_add(1);
                            id
                        };
                        table.insert(0, id);
                        id
                    }
                    LruKeyChoice::NamedAbsent(id) => {
                        table.retain(|&existing| existing != id);
                        table.insert(0, id);
                        if table.len() > act.k_slots {
                            table.truncate(act.k_slots);
                        }
                        id
                    }
                    LruKeyChoice::FreshAnon => {
                        let id = next_fresh[reg_idx];
                        next_fresh[reg_idx] = next_fresh[reg_idx].saturating_add(1);
                        table.insert(0, id);
                        if table.len() > act.k_slots {
                            table.truncate(act.k_slots);
                        }
                        id
                    }
                };
                match step_key {
                    None => step_key = Some(chosen_id),
                    Some(prev) if prev == chosen_id => {}
                    Some(prev) => {
                        return ExpandedPath::OverBudget {
                            total_events,
                            summary: format!(
                                "uncoupled multi-LRU step produced conflicting key choices ({prev} vs {chosen_id})"
                            ),
                        };
                    }
                }
            }
            steps.push(ConcreteTimedStep {
                timestamp,
                letter_id: seg.letter_id,
                vis_mask: seg.vis_mask,
                key_choice: step_key,
            });
        }
    }

    ExpandedPath::Exact(steps)
}

/// Closed-window test matching Dogwood's `eval.rs` (`saturating_sub`) and
/// `tier3.rs` (`w == u64::MAX` sentinel for `i64::MAX` unbounded past).
fn ts_in_window(cur_ts: i64, anchor_ts: i64, window: u64) -> bool {
    let diff = i128::from(cur_ts) - i128::from(anchor_ts);
    if diff < 0 {
        return false;
    }
    if window == u64::MAX {
        return true;
    }
    diff <= i128::from(window)
}

/// Direct executable pointwise-definition reference evaluator returning all
/// node truth values at the terminal step of `steps` (uses `program.alphabet`).
///
/// Independently implements unbounded history scans (`Formerly`, `Since`,
/// `Previous`, exact `count`, exact `u128` `sum`, and exact `BTreeMap`
/// distinct-key count) to cross-check single-anchor monitors, `b`-recency
/// truncation, `b`-LRU eviction, DBM zones, and `T_accel`.
pub fn eval_monitor_on_concrete_trace(
    program: &ClockMonitorProgram,
    steps: &[ConcreteTimedStep],
) -> Vec<bool> {
    eval_monitor_on_concrete_trace_with_alphabet(program, &program.alphabet, steps)
}

/// Same as [`eval_monitor_on_concrete_trace`], reading letters from `alphabet`.
pub fn eval_monitor_on_concrete_trace_with_alphabet(
    program: &ClockMonitorProgram,
    alphabet: &[MonitorLetter],
    steps: &[ConcreteTimedStep],
) -> Vec<bool> {
    let n_nodes = program.nodes.len();
    if steps.is_empty() {
        let mut out = vec![false; n_nodes];
        for (idx, node) in program.nodes.iter().enumerate() {
            out[idx] = match node {
                MonitorNode::Const(b) => *b,
                MonitorNode::Not(a) => !out[*a],
                MonitorNode::And(a, b) => out[*a] && out[*b],
                MonitorNode::Or(a, b) => out[*a] || out[*b],
                _ => false,
            };
        }
        return out;
    }

    // Direct unbounded pointwise history: `history[i]` holds `(step, node_vals)`.
    let mut history: Vec<Vec<bool>> = Vec::with_capacity(steps.len());
    let mut count_logs: Vec<Vec<i64>> = vec![Vec::new(); n_nodes];
    let mut sum_logs: Vec<Vec<(i64, u64)>> = vec![Vec::new(); n_nodes];
    let mut distinct_logs: Vec<BTreeMap<usize, i64>> = vec![BTreeMap::new(); n_nodes];

    for (i, step) in steps.iter().enumerate() {
        let letter = ClockMonitorProgram::lookup_letter(alphabet, step.letter_id);
        let mut vals = vec![false; n_nodes];

        for (idx, node) in program.nodes.iter().enumerate() {
            vals[idx] = match node {
                MonitorNode::Const(b) => *b,
                MonitorNode::Atom { atom_id } => letter.is_some_and(|l| l.atom_val(*atom_id)),
                MonitorNode::Not(a) => !vals[*a],
                MonitorNode::And(a, b) => vals[*a] && vals[*b],
                MonitorNode::Or(a, b) => vals[*a] || vals[*b],
                MonitorNode::Formerly {
                    stream,
                    window,
                    body,
                    ..
                } => {
                    let s_bit = 1u8 << (*stream as u8);
                    let cur_hit = (step.vis_mask & s_bit) != 0 && vals[*body];
                    cur_hit
                        || (0..i).rev().any(|j| {
                            (steps[j].vis_mask & s_bit) != 0
                                && ts_in_window(step.timestamp, steps[j].timestamp, *window)
                                && history[j][*body]
                        })
                }
                MonitorNode::Since {
                    stream,
                    window,
                    left,
                    right,
                    ..
                } => {
                    let s_bit = 1u8 << (*stream as u8);
                    let mut holds = false;
                    for j in (0..=i).rev() {
                        if (steps[j].vis_mask & s_bit) == 0 {
                            continue;
                        }
                        if !ts_in_window(step.timestamp, steps[j].timestamp, *window) {
                            continue;
                        }
                        let r_j = if j == i {
                            vals[*right]
                        } else {
                            history[j][*right]
                        };
                        if !r_j {
                            continue;
                        }
                        let mut left_ok = true;
                        for k in (j + 1)..=i {
                            if (steps[k].vis_mask & s_bit) == 0 {
                                continue;
                            }
                            let l_k = if k == i {
                                vals[*left]
                            } else {
                                history[k][*left]
                            };
                            if !l_k {
                                left_ok = false;
                                break;
                            }
                        }
                        if left_ok {
                            holds = true;
                            break;
                        }
                    }
                    holds
                }
                MonitorNode::Previous {
                    stream,
                    window,
                    body,
                    ..
                } => {
                    let s_bit = 1u8 << (*stream as u8);
                    let prev_j = (0..i).rev().find(|&j| (steps[j].vis_mask & s_bit) != 0);
                    match prev_j {
                        Some(j) => {
                            ts_in_window(step.timestamp, steps[j].timestamp, *window)
                                && history[j][*body]
                        }
                        None => false,
                    }
                }
                MonitorNode::RecencyCount {
                    stream,
                    window,
                    body,
                    op,
                    threshold,
                    ..
                } => {
                    let s_bit = 1u8 << (*stream as u8);
                    if (step.vis_mask & s_bit) != 0 && vals[*body] {
                        count_logs[idx].push(step.timestamp);
                    }
                    let cnt = count_logs[idx]
                        .iter()
                        .filter(|&&t| ts_in_window(step.timestamp, t, *window))
                        .count() as u128;
                    op.eval_u128(cnt, *threshold as u128)
                }
                MonitorNode::RecencyNonNegSum {
                    stream,
                    window,
                    body,
                    op,
                    threshold,
                    weight_atom_id,
                    ..
                } => {
                    let s_bit = 1u8 << (*stream as u8);
                    if (step.vis_mask & s_bit) != 0 && vals[*body] {
                        let w = letter.map_or(0, |l| l.weight_val(*weight_atom_id));
                        sum_logs[idx].push((step.timestamp, w));
                    }
                    let total: u128 = sum_logs[idx]
                        .iter()
                        .filter(|&&(t, _)| ts_in_window(step.timestamp, t, *window))
                        .map(|&(_, w)| u128::from(w))
                        .sum();
                    op.eval_u128(total, *threshold as u128)
                }
                MonitorNode::LruDistinct {
                    stream,
                    window,
                    body,
                    op,
                    threshold,
                    ..
                } => {
                    let s_bit = 1u8 << (*stream as u8);
                    if (step.vis_mask & s_bit) != 0 && vals[*body] {
                        let key = step.key_choice.unwrap_or(0);
                        distinct_logs[idx]
                            .entry(key)
                            .and_modify(|ts| *ts = (*ts).max(step.timestamp))
                            .or_insert(step.timestamp);
                    }
                    let distinct = distinct_logs[idx]
                        .values()
                        .filter(|&&t| ts_in_window(step.timestamp, t, *window))
                        .count() as u128;
                    op.eval_u128(distinct, *threshold as u128)
                }
            };
        }
        history.push(vals);
    }

    history.pop().unwrap_or_else(|| vec![false; n_nodes])
}

// ---------------------------------------------------------------------------
// Unit & Acceptance Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bundle::LeafScopeConstraint;
    use dogwood_language::dummy_span;
    use dogwood_language::temporal_ast::{Interval, NamedArg, TimeUnit, TypedBinder, WithinSpec};

    type TestResult = std::result::Result<(), ClockMonitorReject>;

    fn build_forced_long_chain(
        horizon: u64,
        clock: ClockDiscipline,
    ) -> std::result::Result<(ClockMonitorProgram, usize), ClockMonitorReject> {
        // `((Y_1 ⊤) S_H A) ∧ ¬F_{H-1} A`
        let mut b = ClockMonitorBuilder::new(1, clock)?;
        let atom_a = b.declare_atom();
        b.add_letter("A", vec![true], vec![1]);
        b.add_letter("not_A", vec![false], vec![1]);
        let n_a = b.atom(atom_a);
        let n_true = b.const_node(true);
        let n_y1 = b.previous(0, 1, n_true)?;
        let n_since = b.since(0, horizon, n_y1, n_a)?;
        let n_f = b.formerly(0, horizon - 1, n_a)?;
        let n_not_f = b.not(n_f)?;
        let target = b.and(n_since, n_not_f)?;
        Ok((b.build(), target))
    }

    #[test]
    fn clock_and_node_count_invariant_from_1h_to_24h() -> TestResult {
        let (p_1h, _) = build_forced_long_chain(3_600, ClockDiscipline::Nondecreasing)?;
        let (p_24h, _) = build_forced_long_chain(86_400, ClockDiscipline::Nondecreasing)?;
        let s_1h = p_1h.stats();
        let s_24h = p_24h.stats();

        assert_eq!(s_1h.num_nodes, s_24h.num_nodes);
        assert_eq!(s_1h.num_clocks, s_24h.num_clocks);
        assert_eq!(s_1h.num_bool_bits, s_24h.num_bool_bits);
        assert_eq!(s_1h.num_clocks, 3); // 1 Since + 1 Formerly + 1 shared Previous
        assert_eq!(s_1h.max_window_secs, 3_600);
        assert_eq!(s_24h.max_window_secs, 86_400);
        // O(m log H): 24h adds only 5 bits per long clock compared to 1h.
        assert!(s_24h.estimated_state_bits < 64);
        assert!(s_24h.estimated_state_bits > s_1h.estimated_state_bits);
        Ok(())
    }

    #[test]
    fn forced_86401_event_chain_nondecreasing_and_strict() -> TestResult {
        let cfg = MonitorSearchConfig::default();
        for clock in [ClockDiscipline::Nondecreasing, ClockDiscipline::StrictTicks] {
            let (prog, target) = build_forced_long_chain(86_400, clock)?;
            let res = check_monitor_target(
                &prog,
                &prog.alphabet,
                &TargetEvalMode::CustomNode(target),
                &cfg,
            );
            match res {
                MonitorSearchResult::Reachable {
                    segments,
                    total_events,
                    macro_used,
                    explored_zones,
                } => {
                    assert_eq!(total_events, 86_401);
                    assert!(macro_used);
                    assert!(explored_zones < 100);
                    match expand_witness_path(&segments, 10_000) {
                        ExpandedPath::OverBudget {
                            total_events: ev, ..
                        } => assert_eq!(ev, 86_401),
                        ExpandedPath::Exact(_) => panic!("expected OverBudget at max_events=10000"),
                    }
                }
                other => panic!("expected Reachable for {clock:?}, got {other:?}"),
            }
        }
        Ok(())
    }

    #[test]
    fn forced_long_chain_small_full_expansion_and_replay() -> TestResult {
        let (prog, target) = build_forced_long_chain(50, ClockDiscipline::Nondecreasing)?;
        let res = check_monitor_target(
            &prog,
            &prog.alphabet,
            &TargetEvalMode::CustomNode(target),
            &MonitorSearchConfig::default(),
        );
        let MonitorSearchResult::Reachable {
            segments,
            total_events,
            ..
        } = res
        else {
            panic!("expected Reachable for H=50");
        };
        assert_eq!(total_events, 51);
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 100) else {
            panic!("expected exact expansion for H=50");
        };
        assert_eq!(steps.len(), 51);
        let vals = eval_monitor_on_concrete_trace(&prog, &steps);
        assert!(vals[target]);
        Ok(())
    }

    #[test]
    fn unsat_24h_since_implies_formerly_inductive_verified() -> TestResult {
        // `((Y_1 ⊤) S_{86400} A) ∧ ¬F_{86400} A` is unsatisfiable.
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let atom_a = b.declare_atom();
        b.add_letter("A", vec![true], vec![1]);
        b.add_letter("not_A", vec![false], vec![1]);
        let n_a = b.atom(atom_a);
        let n_true = b.const_node(true);
        let n_y1 = b.previous(0, 1, n_true)?;
        let n_since = b.since(0, 86_400, n_y1, n_a)?;
        let n_f = b.formerly(0, 86_400, n_a)?;
        let n_not_f = b.not(n_f)?;
        let target = b.and(n_since, n_not_f)?;
        let prog = b.build();

        let res = check_monitor_target(
            &prog,
            &prog.alphabet,
            &TargetEvalMode::CustomNode(target),
            &MonitorSearchConfig::default(),
        );
        match res {
            MonitorSearchResult::Unreachable {
                inductive_verified,
                explored_zones,
                ..
            } => {
                assert!(inductive_verified);
                assert!(explored_zones < 100);
            }
            other => panic!("expected Unreachable, got {other:?}"),
        }
        Ok(())
    }

    #[test]
    fn since_right_holds_when_left_is_false() -> TestResult {
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let a_left = b.declare_atom();
        let a_right = b.declare_atom();
        b.add_letter("R_only", vec![false, true], vec![1]);
        let nl = b.atom(a_left);
        let nr = b.atom(a_right);
        let ns = b.since(0, 10, nl, nr)?;
        let not_l = b.not(nl)?;
        let target = b.and(ns, not_l)?;
        let prog = b.build();

        let res = check_monitor_target(
            &prog,
            &prog.alphabet,
            &TargetEvalMode::CustomNode(target),
            &MonitorSearchConfig::default(),
        );
        let MonitorSearchResult::Reachable {
            segments,
            total_events,
            ..
        } = res
        else {
            panic!("expected Reachable when left=false, right=true");
        };
        assert_eq!(total_events, 1);
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 10) else {
            panic!("expected exact expansion");
        };
        assert!(eval_monitor_on_concrete_trace(&prog, &steps)[target]);
        Ok(())
    }

    #[test]
    fn reset_formerly_window_does_not_constrain_step_delay() -> TestResult {
        // Two `A` events separated by 100s are valid even with `formerly 5s A` resetting on `A`.
        // Formula: `A ∧ F_5 A ∧ ¬Y_{99} A ∧ F_{100} (A ∧ ¬Y_0 ⊤)` — simpler: `A ∧ ¬Y_{50} A ∧ Y_{100} A ∧ F_5 A`.
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks)?;
        let atom_a = b.declare_atom();
        b.add_letter("A", vec![true], vec![1]);
        let na = b.atom(atom_a);
        let f5 = b.formerly(0, 5, na)?;
        let y50 = b.previous(0, 50, na)?;
        let ny50 = b.not(y50)?;
        let y100 = b.previous(0, 100, na)?;
        let c1 = b.and(na, f5)?;
        let c2 = b.and(ny50, y100)?;
        let target = b.and(c1, c2)?;
        let prog = b.build();

        let res = check_monitor_target(
            &prog,
            &prog.alphabet,
            &TargetEvalMode::CustomNode(target),
            &MonitorSearchConfig::default(),
        );
        let MonitorSearchResult::Reachable { segments, .. } = res else {
            panic!("expected Reachable with delay in [51, 100]");
        };
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 10) else {
            panic!("expected exact expansion");
        };
        assert_eq!(steps.len(), 2);
        let gap = steps[1].timestamp - steps[0].timestamp;
        assert!((51..=100).contains(&gap));
        assert!(eval_monitor_on_concrete_trace(&prog, &steps)[target]);
        Ok(())
    }

    #[test]
    fn non_convex_delay_set_and_frobenius_thresholds() -> TestResult {
        assert_eq!(is_valid_delay_set_convex(&[]), None);
        assert_eq!(is_valid_delay_set_convex(&[1, 3]), None);
        assert_eq!(is_valid_delay_set_convex(&[0, u64::MAX]), None);
        assert_eq!(is_valid_delay_set_convex(&[3, 1, 2, 2]), Some((1, 3)));
        assert_eq!(is_valid_delay_set_convex(&[5]), Some((5, 5)));

        assert_eq!(frobenius_contiguous_threshold(0, 0), None);
        assert_eq!(frobenius_contiguous_threshold(0, 1), Some(0));
        assert_eq!(frobenius_contiguous_threshold(1, 1), Some(1));
        assert_eq!(frobenius_contiguous_threshold(2, 2), None);
        assert_eq!(frobenius_contiguous_threshold(2, 3), Some(2));
        assert_eq!(frobenius_contiguous_threshold(3, 4), Some(6));
        assert_eq!(frobenius_contiguous_threshold(3, 5), Some(3));
        assert_eq!(frobenius_contiguous_threshold(4, 5), Some(12));

        // Exact step L = U = 2 (`Y_2 ⊤ ∧ ¬Y_1 ⊤`): age 5 is UNSAT, age 86400 is SAT.
        let build_step2 = |target_age: u64| -> std::result::Result<
            (ClockMonitorProgram, usize),
            ClockMonitorReject,
        > {
            let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks)?;
            let a = b.declare_atom();
            b.add_letter("A", vec![true], vec![1]);
            b.add_letter("B", vec![false], vec![1]);
            let na = b.atom(a);
            let t = b.const_node(true);
            let y2 = b.previous(0, 2, t)?;
            let y1 = b.previous(0, 1, t)?;
            let ny1 = b.not(y1)?;
            let step2 = b.and(y2, ny1)?;
            let s = b.since(0, target_age, step2, na)?;
            let f = b.formerly(0, target_age - 1, na)?;
            let nf = b.not(f)?;
            let goal = b.and(s, nf)?;
            Ok((b.build(), goal))
        };

        let (p_odd, g_odd) = build_step2(5)?;
        assert!(matches!(
            check_monitor_target(
                &p_odd,
                &p_odd.alphabet,
                &TargetEvalMode::CustomNode(g_odd),
                &MonitorSearchConfig::default(),
            ),
            MonitorSearchResult::Unreachable {
                inductive_verified: true,
                ..
            }
        ));

        let (p_even, g_even) = build_step2(86_400)?;
        match check_monitor_target(
            &p_even,
            &p_even.alphabet,
            &TargetEvalMode::CustomNode(g_even),
            &MonitorSearchConfig::default(),
        ) {
            MonitorSearchResult::Reachable {
                total_events,
                macro_used,
                ..
            } => {
                assert_eq!(total_events, 43_201);
                assert!(macro_used);
            }
            other => panic!("expected Reachable for even 24h step-2 chain, got {other:?}"),
        }

        // L = 4, U = 5 (`Y_5 ⊤ ∧ ¬Y_3 ⊤`): age 11 is in the pre-Frobenius gap -> UNSAT.
        let build_step45 = |target_age: u64| -> std::result::Result<
            (ClockMonitorProgram, usize),
            ClockMonitorReject,
        > {
            let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks)?;
            let a = b.declare_atom();
            b.add_letter("A", vec![true], vec![1]);
            b.add_letter("B", vec![false], vec![1]);
            let na = b.atom(a);
            let t = b.const_node(true);
            let y5 = b.previous(0, 5, t)?;
            let y3 = b.previous(0, 3, t)?;
            let ny3 = b.not(y3)?;
            let step45 = b.and(y5, ny3)?;
            let s = b.since(0, target_age, step45, na)?;
            let f = b.formerly(0, target_age - 1, na)?;
            let nf = b.not(f)?;
            let goal = b.and(s, nf)?;
            Ok((b.build(), goal))
        };

        let (p11, g11) = build_step45(11)?;
        assert!(matches!(
            check_monitor_target(
                &p11,
                &p11.alphabet,
                &TargetEvalMode::CustomNode(g11),
                &MonitorSearchConfig::default(),
            ),
            MonitorSearchResult::Unreachable {
                inductive_verified: true,
                ..
            }
        ));

        let (p50, g50) = build_step45(50)?;
        let MonitorSearchResult::Reachable { segments, .. } = check_monitor_target(
            &p50,
            &p50.alphabet,
            &TargetEvalMode::CustomNode(g50),
            &MonitorSearchConfig::default(),
        ) else {
            panic!("expected Reachable for L=4, U=5, age=50");
        };
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 100) else {
            panic!("expected exact expansion");
        };
        assert!(eval_monitor_on_concrete_trace(&p50, &steps)[g50]);
        Ok(())
    }

    #[test]
    fn background_invisible_step_preserves_previous_bit_and_ages_clock() -> TestResult {
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks)?;
        let a = b.declare_atom();
        b.add_letter("A_vis", vec![true], vec![1]);
        b.add_letter("FK_invis", vec![false], vec![0]);
        b.add_letter("Q_vis", vec![false], vec![1]);
        let na = b.atom(a);
        let y5 = b.previous(0, 5, na)?;
        let prog = b.build();

        // A@0 (vis=1), FK@3 (vis=0), Q@5 (vis=1): predecessor of Q is still A@0, delta=5 <= 5.
        let steps_ok = vec![
            ConcreteTimedStep {
                timestamp: 0,
                letter_id: 0,
                vis_mask: 1,
                key_choice: None,
            },
            ConcreteTimedStep {
                timestamp: 3,
                letter_id: 1,
                vis_mask: 0,
                key_choice: None,
            },
            ConcreteTimedStep {
                timestamp: 5,
                letter_id: 2,
                vis_mask: 1,
                key_choice: None,
            },
        ];
        assert!(eval_monitor_on_concrete_trace(&prog, &steps_ok)[y5]);

        // A@0 (vis=1), FK@3 (vis=0), Q@6 (vis=1): predecessor A@0 aged to 6 > 5 -> false.
        let mut steps_exp = steps_ok;
        steps_exp[2].timestamp = 6;
        assert!(!eval_monitor_on_concrete_trace(&prog, &steps_exp)[y5]);
        Ok(())
    }

    #[test]
    fn dual_stream_asymmetric_visibility() -> TestResult {
        let mut b = ClockMonitorBuilder::new(2, ClockDiscipline::Nondecreasing)?;
        let atom_a = b.declare_atom();
        let _atom_b = b.declare_atom();
        b.add_letter("A_both", vec![true, false], vec![0b11]);
        b.add_letter("B_s0_only", vec![false, true], vec![0b01]);
        b.add_letter("Q_both", vec![false, false], vec![0b11]);
        let na = b.atom(atom_a);
        let y0 = b.previous(0, 10, na)?;
        let y1 = b.previous(1, 10, na)?;
        let ny0 = b.not(y0)?;
        let target = b.and(ny0, y1)?;
        let prog = b.build();

        let res = check_monitor_reachability(
            &prog,
            &prog.alphabet,
            &|lid, mask, outs| lid == 2 && mask == 0b11 && outs[target],
            &MonitorSearchConfig::default(),
        );
        let MonitorSearchResult::Reachable { segments, .. } = res else {
            panic!("expected dual-stream divergence via B_s0_only");
        };
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 20) else {
            panic!("expected exact expansion");
        };
        assert_eq!(steps.len(), 3);
        assert!(eval_monitor_on_concrete_trace(&prog, &steps)[target]);
        Ok(())
    }

    #[test]
    fn recency_count_nonneg_sum_and_lru_distinct_replay_exact() -> TestResult {
        // 1. Nested `RecencyCount`: `count(10s, A) == 3`
        let mut bc = ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks)?;
        let aa = bc.declare_atom();
        bc.add_letter("A", vec![true], vec![1]);
        bc.add_letter("N", vec![false], vec![1]);
        let na = bc.atom(aa);
        let eq3 = bc.recency_count(0, 10, na, ThresholdOp::Eq, 3)?;
        let pc = bc.build();
        let MonitorSearchResult::Reachable { segments, .. } = check_monitor_target(
            &pc,
            &pc.alphabet,
            &TargetEvalMode::CustomNode(eq3),
            &MonitorSearchConfig::default(),
        ) else {
            panic!("expected RecencyCount == 3 reachable");
        };
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 20) else {
            panic!("expected exact expansion");
        };
        assert!(eval_monitor_on_concrete_trace(&pc, &steps)[eq3]);

        // 2. `RecencyNonNegSum`: weights {0, 2}, target sum == 4 within 5s.
        let mut bs = ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks)?;
        let sa = bs.declare_atom();
        let sw = bs.declare_weight_atom();
        bs.add_letter_full(MonitorLetter::new(0, "w0", vec![true], vec![1]).with_weights(vec![0]));
        bs.add_letter_full(MonitorLetter::new(1, "w2", vec![true], vec![1]).with_weights(vec![2]));
        let nsa = bs.atom(sa);
        let sum_eq4 = bs.recency_nonneg_sum(0, 5, nsa, ThresholdOp::Eq, 4, sw)?;
        let ps = bs.build();
        let MonitorSearchResult::Reachable { segments, .. } = check_monitor_target(
            &ps,
            &ps.alphabet,
            &TargetEvalMode::CustomNode(sum_eq4),
            &MonitorSearchConfig::default(),
        ) else {
            panic!("expected RecencyNonNegSum == 4 reachable");
        };
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 20) else {
            panic!("expected exact expansion");
        };
        assert!(eval_monitor_on_concrete_trace(&ps, &steps)[sum_eq4]);

        // 3. `LruDistinct`: infinite domain reaches >= 3; finite domain of size 2 cannot.
        let mut bl_inf = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let la = bl_inf.declare_atom();
        bl_inf.add_letter("E", vec![true], vec![1]);
        let nla = bl_inf.atom(la);
        let d_ge3 = bl_inf.lru_distinct(0, 60, nla, 1, true, ThresholdOp::Ge, 3)?;
        let pl_inf = bl_inf.build();
        let MonitorSearchResult::Reachable { segments, .. } = check_monitor_target(
            &pl_inf,
            &pl_inf.alphabet,
            &TargetEvalMode::CustomNode(d_ge3),
            &MonitorSearchConfig::default(),
        ) else {
            panic!("expected infinite-domain LruDistinct >= 3 reachable");
        };
        let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 20) else {
            panic!("expected exact expansion");
        };
        assert!(eval_monitor_on_concrete_trace(&pl_inf, &steps)[d_ge3]);

        let mut bl_fin = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let lfa = bl_fin.declare_atom();
        bl_fin.add_letter("E", vec![true], vec![1]);
        let nlfa = bl_fin.atom(lfa);
        let df_ge3 = bl_fin.lru_distinct(0, 60, nlfa, 2, false, ThresholdOp::Ge, 3)?;
        let pl_fin = bl_fin.build();
        assert!(matches!(
            check_monitor_target(
                &pl_fin,
                &pl_fin.alphabet,
                &TargetEvalMode::CustomNode(df_ge3),
                &MonitorSearchConfig::default(),
            ),
            MonitorSearchResult::Unreachable {
                inductive_verified: true,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    fn rejects_arrival_signed_sum_and_global_non_strict_mirror() {
        assert_eq!(
            ClockMonitorBuilder::new(1, ClockDiscipline::Arrival).err(),
            Some(ClockMonitorReject::OutOfOrderClock)
        );

        let mut fields = BTreeMap::new();
        fields.insert(vec!["amount".to_string()], (TemporalSort::Int, true));
        let universe = EventUniverse {
            signatures: vec![EventSigInfo {
                id: 0,
                namespace: vec!["Demo".to_string(), "Action".to_string()],
                action: "Pay".to_string(),
                kind: "request".to_string(),
                is_decision: true,
                fields,
                side_valid: vec![true],
                side_pins: vec![Vec::new()],
                dynamic_any_fields: BTreeSet::new(),
                side_required_fields: BTreeMap::new(),
                side_field_sorts: BTreeMap::new(),
            }],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: vec![0],
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };

        let sp = dummy_span();
        let pred_pay = Condition {
            span: sp,
            kind: ConditionKind::Predicate(Predicate {
                span: sp,
                namespace: vec!["Demo".to_string(), "Action".to_string()],
                action: "Pay".to_string(),
                kind: "request".to_string(),
                args: vec![NamedArg {
                    name: "amount".to_string(),
                    value: TemporalTerm::Var("a".to_string()),
                }],
            }),
        };
        let tp_t = Condition {
            span: sp,
            kind: ConditionKind::Tp {
                var: BinderSlot::Name("t".to_string()),
            },
        };
        let within_1h = WithinSpec::Concrete(Interval {
            amount: 1,
            unit: TimeUnit::Hours,
        });
        let make_sum_leaf = |inner: Condition, relativized: bool| ExecutableTemporalLeaf {
            id: "leaf0".to_string(),
            content_hash: "h".to_string(),
            relativized,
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
                        kind: AggExprKind::Sum {
                            bound_var: BinderSlot::Name("a".to_string()),
                            for_vars: vec![
                                TypedBinder {
                                    slot: BinderSlot::Name("a".to_string()),
                                    ty: TemporalType::Named(vec!["Long".to_string()]),
                                },
                                TypedBinder {
                                    slot: BinderSlot::Name("t".to_string()),
                                    ty: TemporalType::Timepoint,
                                },
                            ],
                            body: Box::new(Condition {
                                span: sp,
                                kind: ConditionKind::Formerly {
                                    within: within_1h.clone(),
                                    body: Box::new(Condition {
                                        span: sp,
                                        kind: ConditionKind::And {
                                            left: Box::new(inner),
                                            right: Box::new(tp_t.clone()),
                                        },
                                    }),
                                },
                            }),
                        },
                    })),
                    right: TemporalTerm::Integer(3),
                },
            },
        };

        // Signed sum (no `a >= 0` bound) MUST be rejected.
        let cfg = AnalysisConfig::default();
        let signed_leaf = make_sum_leaf(pred_pay.clone(), false);
        assert_eq!(
            compile_conditions_to_monitor(&[&[signed_leaf]], &universe, &cfg).err(),
            Some(ClockMonitorReject::SignedOrUnboundedSum {
                var: "a".to_string()
            })
        );

        // Non-negative sum (`a >= 0`) MUST succeed.
        let nonneg_inner = Condition {
            span: sp,
            kind: ConditionKind::And {
                left: Box::new(pred_pay),
                right: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Comparison {
                        op: CmpOp::Ge,
                        left: TemporalTerm::Var("a".to_string()),
                        right: TemporalTerm::Integer(0),
                    },
                }),
            },
        };
        let nonneg_leaf = make_sum_leaf(nonneg_inner, false);
        assert!(
            compile_conditions_to_monitor(&[std::slice::from_ref(&nonneg_leaf)], &universe, &cfg)
                .is_ok()
        );

        // Global + partition keys + non-strict mirror MUST be rejected.
        let bad_cfg = AnalysisConfig {
            engine_mode: EngineMode::Global,
            mirror: MirrorMode::Current,
            ..AnalysisConfig::default()
        };
        assert_eq!(
            compile_conditions_to_monitor_with_partition_keys(
                &[std::slice::from_ref(&nonneg_leaf)],
                &universe,
                &[true],
                &bad_cfg,
            )
            .err(),
            Some(ClockMonitorReject::GlobalRelativizationRequiresStrictMirror)
        );

        // Global + partition keys + relativized leaf MUST be rejected even under Strict mirror.
        let mut rel_leaf = nonneg_leaf;
        rel_leaf.relativized = true;
        let strict_global = AnalysisConfig {
            engine_mode: EngineMode::Global,
            mirror: MirrorMode::Strict,
            ..AnalysisConfig::default()
        };
        assert_eq!(
            compile_conditions_to_monitor_with_partition_keys(
                &[&[rel_leaf]],
                &universe,
                &[true],
                &strict_global,
            )
            .err(),
            Some(ClockMonitorReject::RelativizedLeafInGlobalPartitionedMode)
        );
    }

    #[test]
    fn exhaustive_small_differential_against_pointwise_evaluator() -> TestResult {
        // Nested formula: `((!B) S_2 A) && Y_1 (F_2 A)` with background invisible steps.
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let aa = b.declare_atom();
        let ab = b.declare_atom();
        b.add_letter("A", vec![true, false], vec![1]);
        b.add_letter("B", vec![false, true], vec![1]);
        b.add_letter("N", vec![false, false], vec![0, 1]);
        let na = b.atom(aa);
        let nb = b.atom(ab);
        let nnb = b.not(nb)?;
        let f2 = b.formerly(0, 2, na)?;
        let y1_f2 = b.previous(0, 1, f2)?;
        let s2 = b.since(0, 2, nnb, na)?;
        let goal = b.and(s2, y1_f2)?;
        let prog = b.build();

        let cfg = MonitorSearchConfig::default();
        // Check all 16 truth assignments over `(na, f2, y1_f2, s2)` match replay when Reachable.
        let nodes = [na, f2, y1_f2, s2];
        for mask in 0u8..16 {
            let assign: Vec<(usize, bool)> = nodes
                .iter()
                .enumerate()
                .map(|(bit, &n)| (n, ((mask >> bit) & 1) != 0))
                .collect();
            let target = TargetEvalMode::LeafAssignment(assign.clone());
            match check_monitor_target(&prog, &prog.alphabet, &target, &cfg) {
                MonitorSearchResult::Reachable { segments, .. } => {
                    let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 64) else {
                        panic!("expected short witness for small W=2 formula");
                    };
                    let vals = eval_monitor_on_concrete_trace(&prog, &steps);
                    assert!(
                        target.matches(&vals),
                        "replay mismatch on assignment {assign:?}: got {vals:?}"
                    );
                }
                MonitorSearchResult::Unreachable {
                    inductive_verified, ..
                } => {
                    assert!(inductive_verified);
                }
                MonitorSearchResult::ResourceCapped { reason, .. } => {
                    panic!("unexpected ResourceCapped on tiny formula: {reason}");
                }
            }
        }
        assert!(matches!(
            check_monitor_target(
                &prog,
                &prog.alphabet,
                &TargetEvalMode::CustomNode(goal),
                &cfg
            ),
            MonitorSearchResult::Reachable { .. }
        ));
        Ok(())
    }

    #[test]
    fn int_dbm_closure_delay_subsumption_and_cap_normalize() {
        let mut z1 = IntDbm::zero(2);
        assert!(z1.constrain_diff(2, 1, 5));
        assert!(z1.delay_interval(1, Some(3)));
        assert_eq!(z1.lower_bound(0), Some(1));
        assert_eq!(z1.upper_bound(0), Some(3));
        assert_eq!(z1.get(1, 2), Bound::ZERO);
        assert_eq!(z1.get(2, 1), Bound::ZERO);

        let mut z2 = IntDbm::zero(2);
        assert!(z2.delay_interval(0, Some(5)));
        assert!(z2.subsumes(&z1));
        assert!(!z1.subsumes(&z2));

        let Some(pt) = z1.sample_point() else {
            panic!("non-empty DBM must yield integer sample point");
        };
        assert_eq!(pt, vec![1, 1]);

        let mut exp = IntDbm::zero(2);
        assert!(exp.delay_interval(10, Some(12)));
        let flags = exp.cap_normalize(&[Some(10), Some(20)]);
        assert_eq!(flags, vec![true, false]);
        assert!(exp.is_pinned_zero(0));
        assert_eq!(exp.lower_bound(1), Some(10));

        let mut bad = IntDbm::zero(1);
        assert!(!bad.constrain_ge(0, 5));
        assert!(bad.is_empty());
    }

    #[test]
    fn bound_is_16_bytes_and_saturates_without_wrapping() {
        assert_eq!(std::mem::size_of::<Bound>(), 16);
        assert!(Bound::INF.is_inf());
        assert_eq!(Bound::INF.as_finite(), None);
        assert_eq!(Bound::finite(i128::MAX), Bound::INF);
        assert_eq!(
            Bound::finite(Bound::MAX_FINITE).as_finite(),
            Some(i128::MAX - 1)
        );
        assert!(Bound::finite(Bound::MAX_FINITE) < Bound::INF);
        assert_eq!(
            Bound::finite(Bound::MAX_FINITE).add(Bound::finite(1)),
            Bound::INF
        );
        assert_eq!(
            Bound::finite(i128::MIN).add(Bound::finite(-1)),
            Bound::finite(i128::MIN)
        );
        assert_eq!(Bound::INF.add(Bound::finite(-100)), Bound::INF);
        assert_eq!(Bound::finite(7).add(Bound::finite(-3)), Bound::finite(4));
    }

    #[test]
    fn dual_conformance_differs_retains_single_side_masks_on_dynamic_any_fields() {
        let extra = vec!["extra".to_string()];
        let mut fields = BTreeMap::new();
        fields.insert(extra.clone(), (TemporalSort::String, true));
        let mut side_sorts = BTreeMap::new();
        let mut per_side = BTreeMap::new();
        per_side.insert(extra.clone(), TemporalSort::String);
        side_sorts.insert(0, per_side.clone());
        side_sorts.insert(1, per_side);

        let mut sig = EventSigInfo {
            id: 0,
            namespace: vec!["Demo".to_string(), "Action".to_string()],
            action: "Login".to_string(),
            kind: "request".to_string(),
            is_decision: true,
            fields,
            side_valid: vec![true, true],
            side_pins: vec![Vec::new(), Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: BTreeMap::new(),
            side_field_sorts: side_sorts,
        };
        let universe = EventUniverse {
            signatures: vec![sig.clone()],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: vec![0],
            side_partition_keys: vec![
                vec![vec!["callerPrincipal".to_string()]],
                vec![vec!["callerPrincipal".to_string()]],
            ],
            side_unlogged_isolation: vec![false, false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };

        assert!(!dual_conformance_differs(&sig, &universe));
        assert_eq!(
            history_vis_masks_for_sig(&sig, &universe, 2, &[true, true], &[false, false], true),
            vec![0b00, 0b11]
        );

        sig.dynamic_any_fields.insert(extra);
        assert!(dual_conformance_differs(&sig, &universe));
        assert_eq!(
            history_vis_masks_for_sig(&sig, &universe, 2, &[true, true], &[false, false], true),
            vec![0b00, 0b01, 0b10, 0b11]
        );
    }

    #[test]
    fn verify_zone_invariant_rejects_malformed_control_states_without_panic() -> TestResult {
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let a = b.declare_atom();
        b.add_letter("E", vec![true], vec![1]);
        let na = b.atom(a);
        let _ = b.formerly(0, 10, na)?;
        let _ = b.previous(0, 10, na)?;
        let _ = b.recency_count(0, 10, na, ThresholdOp::Ge, 2)?;
        let _ = b.lru_distinct(0, 10, na, 1, true, ThresholdOp::Ge, 2)?;
        let prog = b.build();

        let base = prog.initial_control_state();
        let dbm = IntDbm::zero(prog.num_dbm_clocks());
        let mut malformed_cases: Vec<MonitorControlState> = Vec::new();

        let mut c = base.clone();
        c.clock_valid.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.clock_active.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.has_prev.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.prev_bits.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.recency_lens.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.recency_lens[0] = 99;
        malformed_cases.push(c);

        let mut c = base.clone();
        c.lru_states.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.lru_states[0].slot_named_tags.pop();
        malformed_cases.push(c);

        let mut c = base.clone();
        c.lru_states[0].active_len = 99;
        malformed_cases.push(c);

        let mut c = base;
        c.lru_states[0].active_len = 1;
        c.lru_states[0].slot_named_tags[0] = 2;
        malformed_cases.push(c);

        for bad_ctrl in malformed_cases {
            let mut inv = HashMap::new();
            inv.insert(bad_ctrl, vec![dbm.clone()]);
            assert!(!verify_zone_invariant(
                &prog,
                &prog.alphabet,
                &|_, _, _| false,
                &inv,
            ));
        }
        Ok(())
    }

    #[test]
    fn compile_with_partition_keys_forwards_universe_side_partition_keys() -> TestResult {
        let mut fields = BTreeMap::new();
        fields.insert(vec!["pk0".to_string()], (TemporalSort::String, true));
        fields.insert(vec!["pk1".to_string()], (TemporalSort::String, true));
        let universe = EventUniverse {
            signatures: vec![EventSigInfo {
                id: 0,
                namespace: vec!["Demo".to_string(), "Action".to_string()],
                action: "Pay".to_string(),
                kind: "request".to_string(),
                is_decision: true,
                fields,
                side_valid: vec![true, true],
                side_pins: vec![Vec::new(), Vec::new()],
                dynamic_any_fields: BTreeSet::new(),
                side_required_fields: BTreeMap::new(),
                side_field_sorts: BTreeMap::new(),
            }],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: vec![0],
            side_partition_keys: vec![vec![vec!["pk0".to_string()]], vec![vec!["pk1".to_string()]]],
            side_unlogged_isolation: vec![false, false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };

        let sp = dummy_span();
        let leaf = ExecutableTemporalLeaf {
            id: "leaf0".to_string(),
            content_hash: "h".to_string(),
            relativized: false,
            body_span: 0..1,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            horizon_secs: 3600,
            condition: Condition {
                span: sp,
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(Interval {
                        amount: 1,
                        unit: TimeUnit::Hours,
                    }),
                    body: Box::new(Condition {
                        span: sp,
                        kind: ConditionKind::Predicate(Predicate {
                            span: sp,
                            namespace: vec!["Demo".to_string(), "Action".to_string()],
                            action: "Pay".to_string(),
                            kind: "request".to_string(),
                            args: Vec::new(),
                        }),
                    }),
                },
            },
        };
        let cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let compiled = compile_conditions_to_monitor_with_partition_keys(
            &[std::slice::from_ref(&leaf), std::slice::from_ref(&leaf)],
            &universe,
            &[false, false],
            &cfg,
        )?;
        assert!(compiled.has_background_step);
        let hist_masks: BTreeSet<u8> = compiled
            .alphabet
            .iter()
            .filter(|l| l.can_be_history)
            .flat_map(|l| l.allowed_vis_masks.iter().copied())
            .collect();
        assert_eq!(hist_masks, BTreeSet::from([0b00, 0b01, 0b10, 0b11]));
        Ok(())
    }

    #[test]
    fn monitor_zone_graph_matches_one_shot_reachability() -> TestResult {
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let aa = b.declare_atom();
        let ab = b.declare_atom();
        b.add_letter("A", vec![true, false], vec![1]);
        b.add_letter("B", vec![false, true], vec![1]);
        b.add_letter("N", vec![false, false], vec![0, 1]);
        let na = b.atom(aa);
        let nb = b.atom(ab);
        let nnb = b.not(nb)?;
        let f2 = b.formerly(0, 2, na)?;
        let y1_f2 = b.previous(0, 1, f2)?;
        let s2 = b.since(0, 2, nnb, na)?;
        let prog = b.build();

        let cfg = MonitorSearchConfig::default();
        let graph =
            MonitorZoneGraph::build(&prog, &prog.alphabet, &cfg).expect("zone graph fixpoint");
        assert!(graph.inductive_history_verified());
        assert!(graph.explored_states() > 0);
        assert!(graph.explored_zones() >= graph.explored_states());

        let nodes = [na, f2, y1_f2, s2];
        for mask in 0u8..16 {
            let assign: Vec<(usize, bool)> = nodes
                .iter()
                .enumerate()
                .map(|(bit, &n)| (n, ((mask >> bit) & 1) != 0))
                .collect();
            let target = TargetEvalMode::LeafAssignment(assign);
            let direct = check_monitor_target(&prog, &prog.alphabet, &target, &cfg);
            let cached = graph.check_terminal(
                &prog,
                &prog.alphabet,
                &|_, _, vals| target.matches(vals),
                true,
            );
            match (direct, cached) {
                (
                    MonitorSearchResult::Reachable { .. },
                    MonitorSearchResult::Reachable { segments, .. },
                ) => {
                    let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 64) else {
                        panic!("expected short witness");
                    };
                    let vals = eval_monitor_on_concrete_trace(&prog, &steps);
                    assert!(target.matches(&vals));
                }
                (
                    MonitorSearchResult::Unreachable {
                        inductive_verified: true,
                        ..
                    },
                    MonitorSearchResult::Unreachable {
                        inductive_verified: true,
                        ..
                    },
                ) => {}
                (d, c) => panic!("cached zone graph disagreed with direct search: {d:?} vs {c:?}"),
            }
        }
        Ok(())
    }

    #[test]
    fn ap_b_m10_int_dbm_rejects_4d_negative_cycle_overflow_and_sentinel_collisions() {
        // Positive-sum overflow masking a 4D negative cycle:
        // 2^126 + 2^126 - 2^126 - (2^126 + 1) = -1.
        let m = 1i128 << 126;
        let mut pos_cycle = IntDbm::unconstrained(3);
        pos_cycle.set(1, 0, Bound::finite(m));
        pos_cycle.set(2, 1, Bound::finite(m));
        pos_cycle.set(3, 2, Bound::finite(-m));
        pos_cycle.set(0, 3, Bound::finite(-(m + 1)));
        assert!(!pos_cycle.close());
        assert!(pos_cycle.is_empty());
        assert_eq!(pos_cycle.sample_point(), None);

        // Negative-sum overflow masking a 4D negative cycle:
        // -2^126 - 2^126 + 2^126 + (2^126 - 1) = -1.
        let mut neg_cycle = IntDbm::unconstrained(3);
        neg_cycle.set(1, 0, Bound::finite(-m));
        neg_cycle.set(2, 1, Bound::finite(-m));
        neg_cycle.set(3, 2, Bound::finite(m));
        neg_cycle.set(0, 3, Bound::finite(m - 1));
        assert!(!neg_cycle.close());
        assert!(neg_cycle.is_empty());
        assert_eq!(neg_cycle.sample_point(), None);

        // Sentinel collisions: `i128::MIN` and `-i128::MAX` must not silently drop bounds.
        let mut d1 = IntDbm::unconstrained(1);
        assert!(!d1.constrain_ge(0, i128::MIN));
        assert!(d1.is_empty());

        let mut d2 = IntDbm::unconstrained(1);
        assert!(!d2.constrain_ge(0, -i128::MAX));
        assert!(d2.is_empty());

        let mut d3 = IntDbm::zero(1);
        assert!(!d3.delay_interval(-i128::MAX, Some(0)));
        assert!(d3.is_empty());

        let mut raw_min = IntDbm::unconstrained(1);
        raw_min.set(0, 1, Bound::finite(i128::MIN));
        assert_eq!(raw_min.lower_bound(0), None);
        assert_eq!(raw_min.sample_point(), None);
        assert!(!raw_min.close());
    }

    #[test]
    fn ap_b_m10_asymmetric_pin_not_treated_as_partition_key() -> std::result::Result<(), String> {
        use crate::bundle::CompiledDogwoodBundle;
        use dogwood_language::{PolicySchema, ServiceSchema};

        let schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent { dept: String };
                entity Account;
                action "Approve" appliesTo { principal: [Agent], resource: [Account], context: { input: {} } };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account], context: { input: {} } };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin dept: String = principal.dept,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let pol = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#;
        let cfg = AnalysisConfig::default();
        let b = CompiledDogwoodBundle::from_source(pol, &svc, &schema, &cfg)
            .map_err(|e| e.to_string())?;
        let transfer_env = b
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .ok_or("missing Transfer env")?
            .env();
        let univ = EventUniverse::build(&[&b, &b], transfer_env);
        assert!(!has_foreign_key_background(&univ));
        // Relativized leaf injects `dept: principal.dept`, which M2 conservatively rejects
        // because entity-attribute optionality is absent from `EventUniverse`.
        assert!(matches!(
            compile_conditions_to_monitor(
                &[b.executable_leaves(), b.executable_leaves()],
                &univ,
                &cfg,
            ),
            Err(ClockMonitorReject::DynamicOrUnsupportedConstraint { .. })
        ));
        let mut raw_leaf = b.executable_leaves()[0].clone();
        raw_leaf.condition = dogwood_language::temporal_ast::parse_condition(
            r#"formerly within 10m Demo::Action::"Approve"::request{}"#,
        )
        .map_err(|e| e.to_string())?;
        let raw_slice = std::slice::from_ref(&raw_leaf);
        let compiled = compile_conditions_to_monitor(&[raw_slice, raw_slice], &univ, &cfg)
            .map_err(|e| e.to_string())?;
        assert!(!compiled.has_background_step);
        let hist_masks: BTreeSet<u8> = compiled
            .alphabet
            .iter()
            .filter(|l| l.can_be_history)
            .flat_map(|l| l.allowed_vis_masks.iter().copied())
            .collect();
        assert_eq!(hist_masks, BTreeSet::from([0b11]));
        Ok(())
    }

    #[test]
    fn ap_b_c1_m2_directional_dual_visibility_masks_and_optional_eq_param()
    -> std::result::Result<(), String> {
        let req_path = vec!["input".to_string(), "req".to_string()];
        let opt_path = vec!["input".to_string(), "opt".to_string()];

        // 1. `Conformance(lhs) ⊂ Conformance(rhs)`: lhs requires `input.req: Long`, rhs optional.
        let mut fields = BTreeMap::new();
        fields.insert(req_path.clone(), (TemporalSort::Int, false));
        let mut sorts = BTreeMap::new();
        sorts.insert(0, BTreeMap::from([(req_path.clone(), TemporalSort::Int)]));
        sorts.insert(1, BTreeMap::from([(req_path.clone(), TemporalSort::Int)]));
        let mut req_lhs_strict = BTreeMap::new();
        req_lhs_strict.insert(0, BTreeSet::from([req_path.clone()]));
        req_lhs_strict.insert(1, BTreeSet::new());

        let start_sig = EventSigInfo {
            id: 0,
            namespace: vec!["Demo".to_string(), "Action".to_string()],
            action: "Start".to_string(),
            kind: "request".to_string(),
            is_decision: true,
            fields: fields.clone(),
            side_valid: vec![true, true],
            side_pins: vec![Vec::new(), Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: req_lhs_strict,
            side_field_sorts: sorts.clone(),
        };
        let mut go_fields = BTreeMap::new();
        go_fields.insert(req_path.clone(), (TemporalSort::Int, true));
        go_fields.insert(opt_path.clone(), (TemporalSort::Int, false));
        let mut go_sorts = BTreeMap::new();
        let go_per_side = BTreeMap::from([
            (req_path.clone(), TemporalSort::Int),
            (opt_path.clone(), TemporalSort::Int),
        ]);
        go_sorts.insert(0, go_per_side.clone());
        go_sorts.insert(1, go_per_side);
        let mut go_req = BTreeMap::new();
        go_req.insert(0, BTreeSet::from([req_path.clone()]));
        go_req.insert(1, BTreeSet::from([req_path.clone()]));
        let go_sig = EventSigInfo {
            id: 1,
            namespace: vec!["Demo".to_string(), "Action".to_string()],
            action: "Go".to_string(),
            kind: "request".to_string(),
            is_decision: true,
            fields: go_fields,
            side_valid: vec![true, true],
            side_pins: vec![Vec::new(), Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: go_req,
            side_field_sorts: go_sorts,
        };
        let univ = EventUniverse {
            signatures: vec![start_sig.clone(), go_sig.clone()],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: vec![1],
            side_partition_keys: vec![Vec::new(), Vec::new()],
            side_unlogged_isolation: vec![false, false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };
        // No impossible `0b01` when `Conformance(lhs) ⊂ Conformance(rhs)`.
        assert_eq!(
            history_vis_masks_for_sig(
                &start_sig,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
            ),
            vec![0b10, 0b11]
        );

        // Reverse inclusion `Conformance(rhs) ⊂ Conformance(lhs)` suppresses `0b10`.
        let mut start_rhs_strict = start_sig.clone();
        start_rhs_strict
            .side_required_fields
            .insert(0, BTreeSet::new());
        start_rhs_strict
            .side_required_fields
            .insert(1, BTreeSet::from([req_path.clone()]));
        assert_eq!(
            history_vis_masks_for_sig(
                &start_rhs_strict,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
            ),
            vec![0b01, 0b11]
        );

        // 2. Cross-side required disjoint sorts (`Int` vs `String`) eliminate `0b11`.
        let mut conflict_sig = start_sig.clone();
        conflict_sig
            .side_required_fields
            .insert(1, BTreeSet::from([req_path.clone()]));
        conflict_sig.side_field_sorts.insert(
            1,
            BTreeMap::from([(req_path.clone(), TemporalSort::String)]),
        );
        assert_eq!(
            history_vis_masks_for_sig(
                &conflict_sig,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
            ),
            vec![0b01, 0b10]
        );

        // 3. `FieldChoice::Absent` is never paired with bit 0 (where `input.req` is required).
        let sp = dummy_span();
        let mk_leaf = |cond: Condition| ExecutableTemporalLeaf {
            id: "l0".to_string(),
            content_hash: "h".to_string(),
            relativized: false,
            body_span: 0..1,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            horizon_secs: 60,
            condition: cond,
        };
        let pred_wild = dogwood_language::temporal_ast::parse_condition(
            r#"formerly within 1m Demo::Action::"Start"::request{ input.req: 7 }"#,
        )
        .map_err(|e| e.to_string())?;
        let leaf_wild = mk_leaf(pred_wild);
        let cfg = AnalysisConfig::default();
        let compiled = compile_conditions_to_monitor(
            &[
                std::slice::from_ref(&leaf_wild),
                std::slice::from_ref(&leaf_wild),
            ],
            &univ,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert!(
            compiled
                .alphabet
                .iter()
                .filter(|l| l.sig_id == Some(0))
                .all(|l| !l.allowed_vis_masks.contains(&0b01))
        );

        // 4. Divergent terminal decision conformance rejects dual clock monitor conservatively.
        let mut bad_term_univ = univ.clone();
        bad_term_univ.current_decision_sigs = vec![0];
        assert!(matches!(
            compile_conditions_to_monitor(
                &[
                    std::slice::from_ref(&leaf_wild),
                    std::slice::from_ref(&leaf_wild),
                ],
                &bad_term_univ,
                &cfg,
            ),
            Err(ClockMonitorReject::DynamicOrUnsupportedConstraint { .. })
        ));

        // 5. Optional `EqParam` (`context.input.opt`) is rejected; required `context.input.req` compiles.
        let opt_cond = Condition {
            span: sp,
            kind: ConditionKind::Formerly {
                within: WithinSpec::Concrete(Interval {
                    amount: 1,
                    unit: TimeUnit::Minutes,
                }),
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Predicate(Predicate {
                        span: sp,
                        namespace: vec!["Demo".to_string(), "Action".to_string()],
                        action: "Start".to_string(),
                        kind: "request".to_string(),
                        args: vec![NamedArg {
                            name: "input.req".to_string(),
                            value: TemporalTerm::ContextField(opt_path),
                        }],
                    }),
                }),
            },
        };
        let req_cond = Condition {
            span: sp,
            kind: ConditionKind::Formerly {
                within: WithinSpec::Concrete(Interval {
                    amount: 1,
                    unit: TimeUnit::Minutes,
                }),
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Predicate(Predicate {
                        span: sp,
                        namespace: vec!["Demo".to_string(), "Action".to_string()],
                        action: "Start".to_string(),
                        kind: "request".to_string(),
                        args: vec![NamedArg {
                            name: "input.req".to_string(),
                            value: TemporalTerm::ContextField(req_path),
                        }],
                    }),
                }),
            },
        };
        assert!(matches!(
            compile_conditions_to_monitor(&[&[mk_leaf(opt_cond)]], &univ, &cfg),
            Err(ClockMonitorReject::DynamicOrUnsupportedConstraint { .. })
        ));
        assert!(compile_conditions_to_monitor(&[&[mk_leaf(req_cond)]], &univ, &cfg).is_ok());
        Ok(())
    }

    #[test]
    fn ap_b_m10_zone_graph_fingerprint_program_tables_and_uncoupled_lru() -> TestResult {
        let mut b = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let a = b.declare_atom();
        b.add_letter("A", vec![true], vec![1]);
        let na = b.atom(a);
        let _ = b.formerly(0, 10, na)?;
        let prog = b.build();

        let cfg = MonitorSearchConfig::default();
        let graph = MonitorZoneGraph::build(&prog, &prog.alphabet, &cfg).expect("valid zone graph");

        // Same array lengths, different window bound -> rejected by `check_terminal`.
        let mut b2 = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let a2 = b2.declare_atom();
        b2.add_letter("A", vec![true], vec![1]);
        let na2 = b2.atom(a2);
        let _ = b2.formerly(0, 20, na2)?;
        let prog2 = b2.build();
        assert!(matches!(
            graph.check_terminal(&prog2, &prog2.alphabet, &|_, _, _| false, true),
            MonitorSearchResult::ResourceCapped { .. }
        ));

        // Tampered cached table rejected by `program_is_well_formed`.
        let mut tampered = prog.clone();
        tampered.node_cross_stream_used[0] = true;
        assert!(!program_is_well_formed(&tampered));

        // Mismatched untagged LRU rejected by builder; identical untagged pair rejected by zone search.
        let mut bl = ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)?;
        let la = bl.declare_atom();
        bl.add_letter("L", vec![true], vec![1]);
        let nla = bl.atom(la);
        let _ = bl.lru_distinct(0, 10, nla, 2, true, ThresholdOp::Ge, 2)?;
        assert!(matches!(
            bl.lru_distinct(0, 20, nla, 2, true, ThresholdOp::Ge, 2),
            Err(ClockMonitorReject::UnsupportedSharedLruKeys { .. })
        ));
        let _ = bl.lru_distinct(0, 10, nla, 2, true, ThresholdOp::Eq, 1)?;
        let uncoupled = bl.build();
        assert!(MonitorZoneGraph::build(&uncoupled, &uncoupled.alphabet, &cfg).is_err());
        assert!(matches!(
            check_monitor_reachability(&uncoupled, &uncoupled.alphabet, &|_, _, _| false, &cfg),
            MonitorSearchResult::ResourceCapped { .. }
        ));
        Ok(())
    }

    #[test]
    fn r2_b_implicit_caller_mirror_and_same_mirror_source_consistency()
    -> std::result::Result<(), String> {
        use crate::bundle::CompiledDogwoodBundle;
        use dogwood_language::{PolicySchema, ServiceSchema};

        let schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity User { delegate: User };
                entity Account;
                action "Ping" appliesTo { principal: [User], resource: [Account], context: { input: {} } };
                action "Transfer" appliesTo { principal: [User], resource: [Account], context: { input: {} } };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let svc_lhs = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    callerPrincipal: principalType(A),
                }
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal.delegate,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let svc_rhs = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    callerPrincipal: principalType(A),
                }
                event <A>::response {
                    callerPrincipal: principalType(A),
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let pol = r#"
            permit(principal is Demo::User, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { previous within 10m Demo::Action::"Ping"::request{} } };
        "#;
        let cfg = AnalysisConfig::default();
        let lhs = CompiledDogwoodBundle::from_source(pol, &svc_lhs, &schema, &cfg)
            .map_err(|e| e.to_string())?;
        let rhs = CompiledDogwoodBundle::from_source(pol, &svc_rhs, &schema, &cfg)
            .map_err(|e| e.to_string())?;
        let transfer_env = lhs
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .ok_or("missing Transfer env")?
            .env();
        let univ = EventUniverse::build(&[&lhs, &rhs], transfer_env);
        let ping_resp = univ
            .signatures
            .iter()
            .find(|s| s.action == "Ping" && s.kind == "response")
            .ok_or("missing Ping::response sig")?;

        // 1. Explicit `pin callerPrincipal = principal.delegate` on side 0 suppresses the implicit
        // `MirrorSource::Principal` retained on side 1, preserving `0b01` under Strict and Current.
        let empty = ComboFieldFacts::default();
        for mode in [MirrorMode::Strict, MirrorMode::Current] {
            assert!(!side_conforms_implies_with_present(
                0, 1, ping_resp, &univ, mode, &empty
            ));
            assert_eq!(
                history_vis_masks_for_sig_with_mirror(
                    ping_resp,
                    &univ,
                    2,
                    &[false, false],
                    &[false, false],
                    false,
                    mode,
                    &empty,
                ),
                vec![0b01, 0b10, 0b11]
            );
            let cp = vec!["callerPrincipal".to_string()];
            let mut present_cp = ComboFieldFacts::default();
            present_cp.present.insert(cp.as_slice());
            assert_eq!(
                history_vis_masks_for_sig_with_mirror(
                    ping_resp,
                    &univ,
                    2,
                    &[false, false],
                    &[false, false],
                    false,
                    mode,
                    &present_cp,
                ),
                vec![0b01, 0b11]
            );
        }
        assert_eq!(
            history_vis_masks_for_sig_with_mirror(
                ping_resp,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
                MirrorMode::Unchecked,
                &empty,
            ),
            vec![0b11]
        );
        let compiled_dual = compile_conditions_to_monitor(
            &[lhs.executable_leaves(), rhs.executable_leaves()],
            &univ,
            &cfg,
        )
        .map_err(|e| e.to_string())?;
        assert!(compiled_dual.alphabet.iter().any(|l| {
            l.sig_id == Some(ping_resp.id)
                && l.can_be_history
                && l.allowed_vis_masks.contains(&0b01)
        }));

        // 2. Historical same-MirrorSource consistency (`pin actor = principal` + unpinned `callerPrincipal`).
        let svc_alias = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    callerPrincipal: principalType(A),
                }
                event <A>::response {
                    pin actor: principalType(A) = principal,
                    callerPrincipal: principalType(A),
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let b_alias = CompiledDogwoodBundle::from_source(pol, &svc_alias, &schema, &cfg)
            .map_err(|e| e.to_string())?;
        let alias_env = b_alias
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .ok_or("missing Transfer env in alias bundle")?
            .env();
        let univ_alias = EventUniverse::build(&[&b_alias], alias_env);
        let resp_alias = univ_alias
            .signatures
            .iter()
            .find(|s| s.action == "Ping" && s.kind == "response")
            .ok_or("missing Ping::response sig in alias bundle")?;
        let cp_path = vec!["callerPrincipal".to_string()];
        assert!(field_required_on_side(
            resp_alias,
            0,
            &cp_path,
            MirrorMode::Strict
        ));
        assert!(!field_required_on_side(
            resp_alias,
            0,
            &cp_path,
            MirrorMode::Current
        ));

        let sp = dummy_span();
        let mk_leaf = |args: Vec<NamedArg>| ExecutableTemporalLeaf {
            id: "l0".to_string(),
            content_hash: "h".to_string(),
            relativized: false,
            body_span: 0..1,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            horizon_secs: 60,
            condition: Condition {
                span: sp,
                kind: ConditionKind::Formerly {
                    within: WithinSpec::Concrete(Interval {
                        amount: 1,
                        unit: TimeUnit::Minutes,
                    }),
                    body: Box::new(Condition {
                        span: sp,
                        kind: ConditionKind::Predicate(Predicate {
                            span: sp,
                            namespace: resp_alias.namespace.clone(),
                            action: "Ping".to_string(),
                            kind: "response".to_string(),
                            args,
                        }),
                    }),
                },
            },
        };
        let alice = TemporalTerm::Entity {
            ty: "Demo::User".to_string(),
            id: "alice".to_string(),
        };
        let bob = TemporalTerm::Entity {
            ty: "Demo::User".to_string(),
            id: "bob".to_string(),
        };

        // Single-field `callerPrincipal` monitor stays valid.
        let single_cp_leaf = mk_leaf(vec![NamedArg {
            name: "callerPrincipal".to_string(),
            value: alice.clone(),
        }]);
        assert!(compile_conditions_to_monitor(&[&[single_cp_leaf]], &univ_alias, &cfg).is_ok());

        // Contradictory literals on same MirrorSource are forbidden under Strict, allowed under Current.
        let contra_leaf = mk_leaf(vec![
            NamedArg {
                name: "actor".to_string(),
                value: alice.clone(),
            },
            NamedArg {
                name: "callerPrincipal".to_string(),
                value: bob,
            },
        ]);
        let strict_compiled =
            compile_conditions_to_monitor(&[std::slice::from_ref(&contra_leaf)], &univ_alias, &cfg)
                .map_err(|e| e.to_string())?;
        assert!(
            strict_compiled
                .alphabet
                .iter()
                .filter(|l| l.sig_id == Some(resp_alias.id))
                .all(|l| l.atoms.iter().all(|&a| !a))
        );
        let cur_cfg = AnalysisConfig {
            mirror: MirrorMode::Current,
            ..AnalysisConfig::default()
        };
        let cur_compiled = compile_conditions_to_monitor(&[&[contra_leaf]], &univ_alias, &cur_cfg)
            .map_err(|e| e.to_string())?;
        assert!(
            cur_compiled
                .alphabet
                .iter()
                .any(|l| l.sig_id == Some(resp_alias.id) && l.atoms.iter().any(|&a| a))
        );

        // Mixed param + literal on same MirrorSource rejects conservatively under Strict.
        let mixed_leaf = mk_leaf(vec![
            NamedArg {
                name: "actor".to_string(),
                value: TemporalTerm::ScopeField(vec!["principal".to_string()]),
            },
            NamedArg {
                name: "callerPrincipal".to_string(),
                value: alice,
            },
        ]);
        assert!(matches!(
            compile_conditions_to_monitor(&[std::slice::from_ref(&mixed_leaf)], &univ_alias, &cfg),
            Err(ClockMonitorReject::DynamicOrUnsupportedConstraint { .. })
        ));
        assert!(compile_conditions_to_monitor(&[&[mixed_leaf]], &univ_alias, &cur_cfg).is_ok());
        Ok(())
    }

    #[test]
    fn r2_b_scoped_enum_subset_extra_fields_and_partition_key_subset_masks() {
        let a_path = vec!["a".to_string()];
        let extra_path = vec!["extra".to_string()];
        let role_path = vec!["role".to_string()];
        let tenant_path = vec!["tenant".to_string()];
        let user_path = vec!["user".to_string()];

        // 1. Unrelated global enum narrowing must not inject spurious 0b01/0b10 masks.
        let mut sig_int = EventSigInfo {
            id: 0,
            namespace: vec!["Demo".to_string(), "Action".to_string()],
            action: "Ping".to_string(),
            kind: "response".to_string(),
            is_decision: false,
            fields: BTreeMap::from([(a_path.clone(), (TemporalSort::Int, false))]),
            side_valid: vec![true, true],
            side_pins: vec![Vec::new(), Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: BTreeMap::new(),
            side_field_sorts: BTreeMap::from([
                (0, BTreeMap::from([(a_path.clone(), TemporalSort::Int)])),
                (1, BTreeMap::from([(a_path.clone(), TemporalSort::Int)])),
            ]),
        };
        let mut side_enums = BTreeMap::new();
        side_enums.insert(
            0,
            BTreeMap::from([
                (
                    "UnusedRole".to_string(),
                    vec!["a".to_string(), "b".to_string()],
                ),
                ("Role".to_string(), vec!["a".to_string(), "b".to_string()]),
            ]),
        );
        side_enums.insert(
            1,
            BTreeMap::from([
                ("UnusedRole".to_string(), vec!["a".to_string()]),
                ("Role".to_string(), vec!["a".to_string()]),
            ]),
        );
        let mut univ = EventUniverse {
            signatures: vec![sig_int.clone()],
            tracked_fields: BTreeMap::new(),
            current_decision_sigs: Vec::new(),
            side_partition_keys: vec![Vec::new(), Vec::new()],
            side_unlogged_isolation: vec![false, false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: side_enums,
        };
        assert!(!dual_conformance_differs(&sig_int, &univ));
        assert_eq!(
            history_vis_masks_for_sig(&sig_int, &univ, 2, &[false, false], &[false, false], false),
            vec![0b11]
        );

        // Referenced enum `Role` keeps `0b01` when unconstrained, drops it on shared literal `Role::"a"` or `Absent`.
        let role_sort = TemporalSort::Entity {
            allowed_types: vec!["Role".to_string()],
        };
        let mut sig_role = sig_int.clone();
        sig_role
            .fields
            .insert(role_path.clone(), (role_sort.clone(), false));
        sig_role.side_field_sorts = BTreeMap::from([
            (
                0,
                BTreeMap::from([
                    (a_path.clone(), TemporalSort::Int),
                    (role_path.clone(), role_sort.clone()),
                ]),
            ),
            (
                1,
                BTreeMap::from([
                    (a_path.clone(), TemporalSort::Int),
                    (role_path.clone(), role_sort),
                ]),
            ),
        ]);
        assert!(dual_conformance_differs(&sig_role, &univ));
        assert_eq!(
            history_vis_masks_for_sig(&sig_role, &univ, 2, &[false, false], &[false, false], false),
            vec![0b01, 0b11]
        );
        let lit_a = ScalarLiteral::Entity {
            ty: "Role".to_string(),
            id: "a".to_string(),
        };
        let mut lit_facts = ComboFieldFacts::default();
        lit_facts.present.insert(role_path.as_slice());
        lit_facts.literals.insert(role_path.as_slice(), &lit_a);
        assert_eq!(
            history_vis_masks_for_sig_with_mirror(
                &sig_role,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
                MirrorMode::Strict,
                &lit_facts,
            ),
            vec![0b11]
        );
        let mut abs_facts = ComboFieldFacts::default();
        abs_facts.absent.insert(role_path.as_slice());
        assert_eq!(
            history_vis_masks_for_sig_with_mirror(
                &sig_role,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
                MirrorMode::Strict,
                &abs_facts,
            ),
            vec![0b11]
        );

        // 2. Open top-level event conformance: extra optional field on side 0 suppresses `0b01`,
        // keeps `0b10` when unconstrained (ill-typed extra field fails side 0), drops `0b10` when `Absent`.
        sig_int.side_field_sorts.insert(
            0,
            BTreeMap::from([
                (a_path.clone(), TemporalSort::Int),
                (extra_path.clone(), TemporalSort::String),
            ]),
        );
        assert_eq!(
            history_vis_masks_for_sig(&sig_int, &univ, 2, &[false, false], &[false, false], false),
            vec![0b10, 0b11]
        );
        let mut extra_absent = ComboFieldFacts::default();
        extra_absent.absent.insert(extra_path.as_slice());
        assert_eq!(
            history_vis_masks_for_sig_with_mirror(
                &sig_int,
                &univ,
                2,
                &[false, false],
                &[false, false],
                false,
                MirrorMode::Strict,
                &extra_absent,
            ),
            vec![0b11]
        );

        // 3. Strict-subset partition keys: `pk0 ⊂ pk1` eliminates `0b10`; `pk1 ⊂ pk0` eliminates `0b01`.
        sig_int
            .side_field_sorts
            .insert(0, BTreeMap::from([(a_path, TemporalSort::Int)]));
        univ.side_partition_keys = vec![
            vec![tenant_path.clone()],
            vec![tenant_path.clone(), user_path.clone()],
        ];
        assert_eq!(
            history_vis_masks_for_sig(&sig_int, &univ, 2, &[true, true], &[false, false], false),
            vec![0b00, 0b01, 0b11]
        );
        assert_eq!(
            history_vis_masks_for_sig(&sig_int, &univ, 2, &[true, true], &[true, false], false),
            vec![0b00, 0b01, 0b10, 0b11]
        );
        univ.side_partition_keys = vec![vec![tenant_path.clone(), user_path], vec![tenant_path]];
        assert_eq!(
            history_vis_masks_for_sig(&sig_int, &univ, 2, &[true, true], &[false, false], false),
            vec![0b00, 0b10, 0b11]
        );
    }

    #[test]
    fn r3_finding3_untracked_disjoint_mirror_and_eq_param_pk_subset()
    -> std::result::Result<(), String> {
        use crate::bundle::CompiledDogwoodBundle;
        use dogwood_language::{PolicySchema, ServiceSchema};

        // 3a: untracked implicit `callerPrincipal: Customer` vs tracked `pin actor: Admin = principal`.
        let schema_3a = PolicySchema::from_cedarschema_str(
            r#"
            namespace M3a {
                entity Admin;
                entity Customer;
                action "Ping" appliesTo { principal: [Customer], resource: [Customer] };
                action "Transfer" appliesTo { principal: [Admin], resource: [Customer] };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let svc_3a = ServiceSchema::builder()
            .event_schema_str(
                r#"
                event <A>::response {
                    pin actor: Admin = principal,
                    callerPrincipal: principalType(A),
                }
                decision event <A>::request {
                    pin actor: Admin = principal,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let pol_3a = r#"
            permit(principal is M3a::Admin, action == M3a::Action::"Transfer", resource is M3a::Customer)
            when { temporal { formerly within 10m M3a::Action::"Ping"::response{} } };
        "#;
        let cfg = AnalysisConfig {
            engine_mode: crate::EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let b_3a = CompiledDogwoodBundle::from_source(pol_3a, &svc_3a, &schema_3a, &cfg)
            .map_err(|e| e.to_string())?;
        let t_env = b_3a
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .ok_or("missing Transfer env")?
            .env();
        let u_3a = EventUniverse::build(&[&b_3a], t_env);
        let ping_id = u_3a
            .signatures
            .iter()
            .find(|s| s.action == "Ping" && s.kind == "response")
            .ok_or("missing Ping::response")?
            .id;
        let compiled_3a = compile_conditions_to_monitor(&[b_3a.executable_leaves()], &u_3a, &cfg)
            .map_err(|e| e.to_string())?;
        assert!(
            compiled_3a
                .alphabet
                .iter()
                .all(|l| l.sig_id != Some(ping_id) || !l.can_be_history),
            "disjoint untracked callerPrincipal vs pinned actor must exclude Ping::response history letters"
        );

        // 3b: `pk0 = {callerPrincipal} ⊂ pk1 = {callerPrincipal, callerResource}` with `callerResource = EqParam(resource)`.
        let schema_3b = PolicySchema::from_cedarschema_str(
            r#"
            namespace M3b {
                entity User;
                entity Doc;
                action "Ping" appliesTo { principal: [User], resource: [Doc] };
                action "Transfer" appliesTo { principal: [User], resource: [Doc] };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let svc_lhs = ServiceSchema::builder()
            .event_schema_str(
                r#"
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                decision event <A>::request {
                    pin callerPrincipal: principalType(A) = principal,
                    pin callerResource: resourceType(A) = resource,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let svc_rhs = ServiceSchema::builder()
            .event_schema_str(
                r#"
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal,
                    pin callerResource: resourceType(A) = resource,
                }
                decision event <A>::request {
                    pin callerPrincipal: principalType(A) = principal,
                    pin callerResource: resourceType(A) = resource,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let pol_3b = r#"
            permit(principal is M3b::User, action == M3b::Action::"Transfer", resource is M3b::Doc)
            when { temporal { formerly within 10m M3b::Action::"Ping"::response{ callerResource: resource } } };
        "#;
        let b_l = CompiledDogwoodBundle::from_source(pol_3b, &svc_lhs, &schema_3b, &cfg)
            .map_err(|e| e.to_string())?;
        let b_r = CompiledDogwoodBundle::from_source(pol_3b, &svc_rhs, &schema_3b, &cfg)
            .map_err(|e| e.to_string())?;
        let u_3b = EventUniverse::build(&[&b_l, &b_r], b_l.envs()[0].env());
        let ping_3b = u_3b
            .signatures
            .iter()
            .find(|s| s.action == "Ping" && s.kind == "response")
            .ok_or("missing Ping::response")?;
        let cr_path = vec!["callerResource".to_string()];
        let res_param = FixedParamRef::Scope(vec!["resource".to_string()]);
        let mut facts = ComboFieldFacts::default();
        facts.present.insert(cr_path.as_slice());
        facts.eq_params.insert(cr_path.as_slice(), &res_param);
        let masks = history_vis_masks_for_sig_with_mirror(
            ping_3b,
            &u_3b,
            2,
            &[true, true],
            &[false, false],
            false,
            MirrorMode::Strict,
            &facts,
        );
        assert!(
            !masks.contains(&0b01),
            "EqParam(resource) covering extra pk1 field must suppress 0b01 mask, got {masks:?}"
        );
        Ok(())
    }

    #[test]
    fn p0_7_cm1_blocks_lru_distinct_and_r4_minor3_exhausted_enum() -> std::result::Result<(), String>
    {
        use crate::bundle::CompiledDogwoodBundle;
        use dogwood_language::{PolicySchema, ServiceSchema};

        // CM-1: untracked `pin actor = principal` in `side_partition_keys` shares
        // `EffectiveMirrorSource::Principal` with `callerPrincipal` used as an LRU distinct key.
        let cm1_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Cm1 {
                entity Agent;
                entity Res;
                action "Go" appliesTo { principal: [Agent], resource: [Res] };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let cm1_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    callerPrincipal: principalType(A),
                    pin actor: principalType(A) = principal,
                }
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let cm1_pol = r#"
            permit(principal is Cm1::Agent, action == Cm1::Action::"Go", resource is Cm1::Res)
            when {
                temporal {
                    exists (d: Long). (
                        (count for (u: Cm1::Agent). where (formerly within 86400s Cm1::Action::"Go"::request{ callerPrincipal: u })) == d
                        && d >= 2
                    )
                }
            };
        "#;
        let strict_part = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            mirror: MirrorMode::Strict,
            ..AnalysisConfig::default()
        };
        let b_cm1 =
            CompiledDogwoodBundle::from_source(cm1_pol, &cm1_svc, &cm1_schema, &strict_part)
                .map_err(|e| e.to_string())?;
        let u_cm1 = EventUniverse::build(&[&b_cm1], b_cm1.envs()[0].env());
        assert!(
            matches!(
                compile_conditions_to_monitor(&[b_cm1.executable_leaves()], &u_cm1, &strict_part),
                Err(ClockMonitorReject::DynamicOrUnsupportedConstraint { .. })
            ),
            "CM-1 must reject LRU distinct on callerPrincipal sharing EffectiveMirrorSource with untracked partition key under Partitioned + Strict"
        );
        let unchecked_part = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            mirror: MirrorMode::Unchecked,
            ..AnalysisConfig::default()
        };
        assert!(
            compile_conditions_to_monitor(&[b_cm1.executable_leaves()], &u_cm1, &unchecked_part)
                .is_ok(),
            "MirrorMode::Unchecked must still permit independent callerPrincipal LRU"
        );

        // R4 Minor 3: tracked `OtherPresent` whose literals exhaust an untracked narrower
        // closed-enum sibling sharing the same `EffectiveMirrorSource` must be rejected.
        let rm3_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Rm3 {
                entity Tier enum ["low", "high"];
                entity OpenRole;
                entity Res;
                action "Go" appliesTo { principal: [Tier, OpenRole], resource: [Res] };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let rm3_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                event <A>::response {
                    callerPrincipal: principalType(A),
                    pin narrow: Tier = principal,
                }
                decision event <A>::request {}
                "#,
            )
            .build()
            .map_err(|e| e.to_string())?;
        let rm3_pol = r#"
            permit(principal is Rm3::Tier, action == Rm3::Action::"Go", resource is Rm3::Res)
            when { temporal { formerly within 10m Rm3::Action::"Go"::response{} } };
        "#;
        let global_cfg = AnalysisConfig {
            engine_mode: EngineMode::Global,
            mirror: MirrorMode::Strict,
            ..AnalysisConfig::default()
        };
        let b_rm3 = CompiledDogwoodBundle::from_source(rm3_pol, &rm3_svc, &rm3_schema, &global_cfg)
            .map_err(|e| e.to_string())?;
        let u_rm3 = EventUniverse::build(&[&b_rm3], b_rm3.envs()[0].env());
        let resp_sig = u_rm3
            .signatures
            .iter()
            .find(|s| s.action == "Go" && s.kind == "response")
            .ok_or("missing Go::response")?;
        let cp_path = vec!["callerPrincipal".to_string()];
        let lit_low = ScalarLiteral::Entity {
            ty: "Rm3::Tier".to_string(),
            id: "low".to_string(),
        };
        let lit_high = ScalarLiteral::Entity {
            ty: "Rm3::Tier".to_string(),
            id: "high".to_string(),
        };

        let mut cx = AstCompilerCx {
            universe: &u_rm3,
            engine_mode: EngineMode::Global,
            mirror: MirrorMode::Strict,
            builder: ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing)
                .map_err(|e| e.to_string())?,
            atoms: Vec::new(),
            pred_atom_intern: BTreeMap::new(),
            weight_atoms: Vec::new(),
            field_domain_specs: BTreeMap::from([(
                (resp_sig.id, cp_path.clone()),
                FieldDomainSpec {
                    needs_presence: true,
                    literals: BTreeSet::from([lit_low.clone(), lit_high]),
                    ..FieldDomainSpec::default()
                },
            )]),
            lru_sig_fields: BTreeMap::new(),
            cse: HashMap::new(),
        };
        let fields = vec![(cp_path.clone(), vec![FieldChoice::OtherPresent])];
        let combo = vec![FieldChoice::OtherPresent];
        assert!(
            !cx.combo_respects_same_mirror_source(resp_sig, 0, &fields, &combo, &[false]),
            "OtherPresent must be rejected when tracked literals exhaust untracked narrow closed enum"
        );

        cx.field_domain_specs.insert(
            (resp_sig.id, cp_path),
            FieldDomainSpec {
                needs_presence: true,
                literals: BTreeSet::from([lit_low]),
                ..FieldDomainSpec::default()
            },
        );
        assert!(
            cx.combo_respects_same_mirror_source(resp_sig, 0, &fields, &combo, &[false]),
            "OtherPresent remains feasible while untracked narrow closed enum retains `high`"
        );
        Ok(())
    }

    #[test]
    fn r2_05_dbm_try_close_distinguishes_overflow_from_emptiness() {
        // Professor R2-05 fixture: satisfiable DBM whose canonical closure D[0,2] overflows i128.
        let mut dbm = IntDbm::unconstrained(2);
        dbm.set(0, 1, Bound::finite(Bound::MAX_FINITE));
        dbm.set(1, 2, Bound::finite(Bound::MAX_FINITE));
        assert_eq!(dbm.try_close(), DbmCloseOutcome::ArithmeticOverflow);
        assert!(!dbm.is_empty());
        assert_eq!(dbm.get(0, 2), Bound::INF);
        assert!(!dbm.close());
        assert!(!dbm.is_empty());
        assert_eq!(dbm.get(0, 1), Bound::finite(Bound::MAX_FINITE));
        assert_eq!(dbm.get(1, 2), Bound::finite(Bound::MAX_FINITE));

        // Exact boundary overflow at `MAX_FINITE + 1 == i128::MAX` and `MIN_FINITE - 1`.
        let mut hi_edge = IntDbm::unconstrained(2);
        hi_edge.set(0, 1, Bound::finite(Bound::MAX_FINITE));
        hi_edge.set(1, 2, Bound::finite(1));
        assert_eq!(hi_edge.try_close(), DbmCloseOutcome::ArithmeticOverflow);
        assert!(!hi_edge.is_empty());

        let mut lo_edge = IntDbm::unconstrained(2);
        lo_edge.set(0, 1, Bound::finite(Bound::MIN_FINITE));
        lo_edge.set(1, 2, Bound::finite(-1));
        assert_eq!(lo_edge.try_close(), DbmCloseOutcome::ArithmeticOverflow);
        assert!(!lo_edge.is_empty());

        // Positive diagonal entries remain untouched on `ArithmeticOverflow`.
        let mut pos_diag = IntDbm::unconstrained(2);
        pos_diag.set(0, 0, Bound::finite(7));
        pos_diag.set(0, 1, Bound::finite(Bound::MAX_FINITE));
        pos_diag.set(1, 2, Bound::finite(Bound::MAX_FINITE));
        assert_eq!(pos_diag.try_close(), DbmCloseOutcome::ArithmeticOverflow);
        assert_eq!(pos_diag.get(0, 0), Bound::finite(7));
        assert!(!pos_diag.is_empty());

        // Redundant overflowing path with tighter existing finite bound closes cleanly.
        let mut redundant = IntDbm::unconstrained(2);
        redundant.set(0, 1, Bound::finite(Bound::MAX_FINITE));
        redundant.set(1, 2, Bound::finite(Bound::MAX_FINITE));
        redundant.set(0, 2, Bound::finite(10));
        assert_eq!(redundant.try_close(), DbmCloseOutcome::Closed);
        assert!(!redundant.is_empty());
        assert_eq!(redundant.get(0, 2), Bound::finite(10));

        // Intermediate overflowing path (k = 1) subsequently tightened by shorter path (k = 3).
        let mut tightened = IntDbm::unconstrained(3);
        tightened.set(0, 1, Bound::finite(Bound::MAX_FINITE));
        tightened.set(1, 2, Bound::finite(Bound::MAX_FINITE));
        tightened.set(0, 3, Bound::finite(4));
        tightened.set(3, 2, Bound::finite(6));
        assert_eq!(tightened.try_close(), DbmCloseOutcome::Closed);
        assert_eq!(tightened.get(0, 2), Bound::finite(10));

        // Large negative cycle overflowing i128 is detected as Empty.
        let mut neg_cycle = IntDbm::unconstrained(1);
        neg_cycle.set(0, 1, Bound::finite(Bound::MIN_FINITE));
        neg_cycle.set(1, 0, Bound::finite(Bound::MIN_FINITE));
        assert_eq!(neg_cycle.try_close(), DbmCloseOutcome::Empty);
        assert!(neg_cycle.is_empty());

        // Negative cycle takes precedence over an unrelated overflowing path.
        let mut neg_and_overflow = IntDbm::unconstrained(3);
        neg_and_overflow.set(0, 1, Bound::finite(Bound::MAX_FINITE));
        neg_and_overflow.set(1, 2, Bound::finite(Bound::MAX_FINITE));
        neg_and_overflow.set(2, 3, Bound::finite(-1));
        neg_and_overflow.set(3, 2, Bound::finite(-1));
        assert_eq!(neg_and_overflow.try_close(), DbmCloseOutcome::Empty);
        assert!(neg_and_overflow.is_empty());

        // Incremental `constrain_diff` and `delay_interval` preserve non-emptiness on overflow.
        let mut cd = IntDbm::unconstrained(2);
        assert!(cd.constrain_diff(0, 1, Bound::MAX_FINITE));
        assert!(!cd.constrain_diff(1, 2, Bound::MAX_FINITE));
        assert!(!cd.is_empty());
        assert_eq!(cd.get(1, 2), Bound::INF);
        assert_eq!(cd.get(0, 2), Bound::INF);

        let mut dl = IntDbm::unconstrained(1);
        assert!(dl.constrain_ge(0, Bound::MAX_FINITE));
        assert!(!dl.delay_interval(1, None));
        assert!(!dl.is_empty());
        assert_eq!(dl.lower_bound(0), Some(Bound::MAX_FINITE));
    }

    #[test]
    fn r2_05_wide_int_boundary_and_ordering_sanity() {
        for v in [
            0i128,
            1,
            -1,
            i128::MAX,
            i128::MIN,
            Bound::MAX_FINITE,
            Bound::MIN_FINITE,
        ] {
            let w = WideInt::from_i128(v);
            assert_eq!(w.to_i128(), Some(v));
            assert_eq!(w.is_neg(), v < 0);
        }

        let max_w = WideInt::from_i128(i128::MAX);
        let one_w = WideInt::from_i128(1);
        let neg_one_w = WideInt::from_i128(-1);
        let min_w = WideInt::from_i128(i128::MIN);

        let above_max = max_w.checked_add(one_w).expect("i128::MAX + 1 fits");
        assert_eq!(above_max.to_i128(), None);
        assert!(!above_max.is_neg());
        assert!(above_max > max_w);
        assert_eq!(above_max.checked_add(neg_one_w), Some(max_w));

        let below_min = min_w.checked_add(neg_one_w).expect("i128::MIN - 1 fits");
        assert_eq!(below_min.to_i128(), None);
        assert!(below_min.is_neg());
        assert!(below_min < min_w);
        assert_eq!(below_min.checked_add(one_w), Some(min_w));

        let ordered = [
            WideInt {
                hi: -2,
                lo: u128::MAX,
            },
            WideInt { hi: -1, lo: 0 },
            min_w,
            WideInt::from_i128(-2),
            neg_one_w,
            WideInt::ZERO,
            one_w,
            max_w,
            WideInt { hi: 1, lo: 0 },
        ];
        for pair in ordered.windows(2) {
            assert!(pair[0] < pair[1], "{:?} < {:?} failed", pair[0], pair[1]);
        }

        // Carry into `i128::MIN + (-1) + 1 == i128::MIN` must not spuriously overflow.
        assert_eq!(
            WideInt {
                hi: i128::MIN,
                lo: 1,
            }
            .checked_add(neg_one_w),
            Some(WideInt {
                hi: i128::MIN,
                lo: 0,
            })
        );
        assert_eq!(
            WideInt {
                hi: i128::MIN,
                lo: 0,
            }
            .checked_add(neg_one_w),
            None
        );
        assert_eq!(
            WideInt {
                hi: i128::MAX,
                lo: u128::MAX,
            }
            .checked_add(one_w),
            None
        );
    }
}
