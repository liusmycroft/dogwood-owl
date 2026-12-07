//! 时序坐标格提取（CAV 2020 严格树序 + 极性感知隐式 `Reduce` 残余）。
//!
//! 从 `CompiledDogwoodBundle` 的可执行时序叶与 `CompiledEnvBundle` 可达规则构造三类有限有根树：
//! 1. [`TemporalLatticeKind::IntegerIntervalTree`]（[`DimPriority::High`]）：同体同窗 `count`/`sum` 阈值比较的半开整数区间树，保留非空隐式残余。
//! 2. [`TemporalLatticeKind::WindowChain`]（[`DimPriority::High`]）：同体可证单调多窗 `formerly`/`previous`/`since` 的多级嵌套包含链（`Arrival` 乱序下相对化 `previous`/`since` 禁止串链）。
//! 3. [`TemporalLatticeKind::ShannonBranch`]（[`DimPriority::Normal`]）：单窗时序叶与其余一般时序叶的极性感知单子节点布尔树（Option A）。

use std::collections::{BTreeMap, BTreeSet};

use cedar_policy::Effect;
use cedar_policy_core::ast::{
    BinaryOp, Expr, ExprKind, Literal, Policy as CorePolicy, UnaryOp, Var,
};
use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::term_factory;
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::type_abbrevs::Attr;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, CmpOp, Condition, ConditionKind, Predicate, Term as TemporalTerm,
    WithinSpec,
};
use dogwood_symcc::{
    AnalysisConfig, ClockDiscipline, CompiledDogwoodBundle, CompiledEnvBundle,
    ExecutableTemporalLeaf,
};

use super::types::{
    AxisFamily, CompiledPredicateTerm, DimPriority, LatticeNode, TOP_LABEL, TemporalLattice,
    TemporalLatticeKind,
};

/// 表达式遍历时的极性上下文（`Both` 避免在嵌套 `if/then/else` 上重复指数展开）。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PolMode {
    Pos,
    Neg,
    Both,
}

impl PolMode {
    fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
            Self::Both => Self::Both,
        }
    }
}

/// 单个提升时序叶在当前环境可达规则中出现的极性摘要。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct LeafPolarity {
    has_pos: bool,
    has_neg: bool,
}

impl LeafPolarity {
    fn record(&mut self, mode: PolMode) {
        match mode {
            PolMode::Pos => self.has_pos = true,
            PolMode::Neg => self.has_neg = true,
            PolMode::Both => {
                self.has_pos = true;
                self.has_neg = true;
            }
        }
    }

    fn merge(&mut self, other: Self) {
        self.has_pos |= other.has_pos;
        self.has_neg |= other.has_neg;
    }

    fn flipped(self) -> Self {
        Self {
            has_pos: self.has_neg,
            has_neg: self.has_pos,
        }
    }

    fn with_default_pos(self) -> Self {
        if !self.has_pos && !self.has_neg {
            Self {
                has_pos: true,
                has_neg: false,
            }
        } else {
            self
        }
    }

    fn is_neg_only(self) -> bool {
        !self.has_pos && self.has_neg
    }
}

struct AggThresholdLeaf {
    label: String,
    non_negative: bool,
    op: CmpOp,
    lit: i64,
    leaf_term: Term,
    polarity: LeafPolarity,
}

struct WindowChainLeaf {
    label_prefix: String,
    window_secs: u64,
    positive_term: Term,
    polarity: LeafPolarity,
}

struct IntervalCandidate {
    labels: Vec<String>,
    sig: Vec<bool>,
    term: Term,
    pos_hits: i64,
    neg_hits: i64,
}

/// 提取单个 `RequestEnv` 下全部时序坐标树，并预编译节点符号 `Term` 缓存。
pub(crate) fn build_temporal_lattices(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    config: &AnalysisConfig,
) -> Vec<TemporalLattice> {
    let ctx_term = &env_bundle.symenv().request.context;
    let TermType::Record { rty } = ctx_term.type_of() else {
        return Vec::new();
    };

    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .filter(|leaf| rty.contains_key(leaf.id.as_str()))
        .map(|leaf| leaf.id.as_str())
        .collect();
    if leaf_ids.is_empty() {
        return Vec::new();
    }

    let polarities = scan_leaf_polarities(bundle, env_bundle, &leaf_ids);

    let mut agg_groups: BTreeMap<String, Vec<AggThresholdLeaf>> = BTreeMap::new();
    let mut win_groups: BTreeMap<String, Vec<WindowChainLeaf>> = BTreeMap::new();
    let mut fallback_leaves: Vec<(&ExecutableTemporalLeaf, Term, LeafPolarity)> = Vec::new();

    for leaf in bundle.executable_leaves() {
        if !rty.contains_key(leaf.id.as_str()) {
            continue;
        }
        let leaf_term = term_factory::record_get(ctx_term.clone(), &Attr::new(&leaf.id));
        let leaf_pol = polarities
            .get(&leaf.id)
            .copied()
            .unwrap_or_default()
            .with_default_pos();

        if let Some((agg_key, info)) = classify_agg_threshold_leaf(leaf, &leaf_term, leaf_pol) {
            agg_groups.entry(agg_key).or_default().push(info);
            continue;
        }
        if let Some((group_key, info)) =
            classify_window_chain_leaf(leaf, &leaf_term, config.clock, leaf_pol)
        {
            win_groups.entry(group_key).or_default().push(info);
            continue;
        }
        fallback_leaves.push((leaf, leaf_term, leaf_pol));
    }

    let mut out = Vec::new();

    // 1. 同体同窗 count/sum 阈值 -> 互斥半开整数区间树（保留非空隐式 Reduce 残余）。
    for group in agg_groups.into_values() {
        if let Some(lat) = build_agg_interval_lattice(&group) {
            out.push(lat);
        }
    }

    // 2. 同体可证单调多窗 -> 多级嵌套 WindowChain；单窗 -> 极性感知单子节点 ShannonBranch。
    for group in win_groups.into_values() {
        if let Some(lat) = build_window_lattice(group) {
            out.push(lat);
        }
    }

    // 3. 其余一般时序叶 -> 极性感知单子节点 ShannonBranch（Option A）。
    for (leaf, leaf_term, leaf_pol) in fallback_leaves {
        let (label, term) = if leaf_pol.is_neg_only() {
            ("false".to_string(), term_factory::not(leaf_term))
        } else {
            ("true".to_string(), leaf_term)
        };
        out.push(make_single_child_shannon(
            format!("temporal:{}", leaf.id),
            label,
            term,
        ));
    }

    dedup_lattice_keys(&mut out);
    out
}

/// 扫描当前 `env_bundle` 内可达 Cedar 规则，统计各 `context.<leaf_id>` 的正负极性。
fn scan_leaf_polarities(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    leaf_ids: &BTreeSet<&str>,
) -> BTreeMap<String, LeafPolarity> {
    let mut out: BTreeMap<String, LeafPolarity> = BTreeMap::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let pid = policy.id().to_string();
        if env_bundle.rule_match_term(&pid) == Some(Term::from(false)) {
            continue;
        }
        let base_pol = match policy.effect() {
            Effect::Permit => PolMode::Pos,
            Effect::Forbid => PolMode::Neg,
        };
        let core: &CorePolicy = policy.as_ref();
        if let Some(cond) = core.non_scope_constraints() {
            visit_expr_polarity(cond, base_pol, leaf_ids, &mut out);
        }
    }
    out
}

fn bool_lit(expr: &Expr) -> Option<bool> {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::Bool(b)) => Some(*b),
        _ => None,
    }
}

fn record_subexpr_leaves_bipolar(
    expr: &Expr,
    leaf_ids: &BTreeSet<&str>,
    out: &mut BTreeMap<String, LeafPolarity>,
) {
    for sub in expr.subexpressions() {
        if let ExprKind::GetAttr { expr: base, attr } = sub.expr_kind()
            && matches!(base.expr_kind(), ExprKind::Var(Var::Context))
            && leaf_ids.contains(attr.as_str())
        {
            out.entry(attr.to_string())
                .or_default()
                .record(PolMode::Both);
        }
    }
}

fn visit_expr_polarity(
    expr: &Expr,
    pol: PolMode,
    leaf_ids: &BTreeSet<&str>,
    out: &mut BTreeMap<String, LeafPolarity>,
) {
    match expr.expr_kind() {
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
        ExprKind::GetAttr { expr: base, attr }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && leaf_ids.contains(attr.as_str()) =>
        {
            out.entry(attr.to_string()).or_default().record(pol);
        }
        ExprKind::And { left, right } => {
            if bool_lit(left) == Some(false) {
                return;
            }
            visit_expr_polarity(left, pol, leaf_ids, out);
            visit_expr_polarity(right, pol, leaf_ids, out);
        }
        ExprKind::Or { left, right } => {
            if bool_lit(left) == Some(true) {
                return;
            }
            visit_expr_polarity(left, pol, leaf_ids, out);
            visit_expr_polarity(right, pol, leaf_ids, out);
        }
        ExprKind::UnaryApp {
            op: UnaryOp::Not,
            arg,
        } => {
            visit_expr_polarity(arg, pol.flip(), leaf_ids, out);
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => match bool_lit(test_expr) {
            Some(true) => visit_expr_polarity(then_expr, pol, leaf_ids, out),
            Some(false) => visit_expr_polarity(else_expr, pol, leaf_ids, out),
            None => match (bool_lit(then_expr), bool_lit(else_expr)) {
                (Some(true), Some(true)) | (Some(false), Some(false)) => {}
                (Some(true), Some(false)) => visit_expr_polarity(test_expr, pol, leaf_ids, out),
                (Some(false), Some(true)) => {
                    visit_expr_polarity(test_expr, pol.flip(), leaf_ids, out);
                }
                (Some(false), None) => {
                    visit_expr_polarity(test_expr, pol.flip(), leaf_ids, out);
                    visit_expr_polarity(else_expr, pol, leaf_ids, out);
                }
                (None, Some(true)) => {
                    visit_expr_polarity(test_expr, pol.flip(), leaf_ids, out);
                    visit_expr_polarity(then_expr, pol, leaf_ids, out);
                }
                (Some(true), None) => {
                    visit_expr_polarity(test_expr, pol, leaf_ids, out);
                    visit_expr_polarity(else_expr, pol, leaf_ids, out);
                }
                (None, Some(false)) => {
                    visit_expr_polarity(test_expr, pol, leaf_ids, out);
                    visit_expr_polarity(then_expr, pol, leaf_ids, out);
                }
                (None, None) => {
                    visit_expr_polarity(test_expr, PolMode::Both, leaf_ids, out);
                    visit_expr_polarity(then_expr, pol, leaf_ids, out);
                    visit_expr_polarity(else_expr, pol, leaf_ids, out);
                }
            },
        },
        ExprKind::BinaryApp {
            op: BinaryOp::Eq,
            arg1,
            arg2,
        } => {
            if let Some(b) = bool_lit(arg1) {
                visit_expr_polarity(arg2, if b { pol } else { pol.flip() }, leaf_ids, out);
            } else if let Some(b) = bool_lit(arg2) {
                visit_expr_polarity(arg1, if b { pol } else { pol.flip() }, leaf_ids, out);
            } else {
                record_subexpr_leaves_bipolar(arg1, leaf_ids, out);
                record_subexpr_leaves_bipolar(arg2, leaf_ids, out);
            }
        }
        _ => {
            record_subexpr_leaves_bipolar(expr, leaf_ids, out);
        }
    }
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
    let cut_vec: Vec<i128> = cuts.into_iter().filter(|&c| !non_neg || c > 0).collect();
    if cut_vec.is_empty() {
        return None;
    }

    let mut candidates: Vec<IntervalCandidate> = Vec::with_capacity(cut_vec.len() + 1);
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
        let label = match (lo, hi) {
            (None, Some(h)) => format!("< {h}"),
            (Some(0), Some(h)) if non_neg => format!("< {h}"),
            (Some(l), None) => format!(">= {l}"),
            (Some(l), Some(h)) if l + 1 == h => format!("== {l}"),
            (Some(l), Some(h)) => format!("[{l}, {h})"),
            (None, None) => TOP_LABEL.to_string(),
        };
        let sig: Vec<bool> = group
            .iter()
            .map(|item| eval_int_cmp(sample, item.op, i128::from(item.lit)))
            .collect();

        // 仅含 `==`/`!=` 时，两侧补区间（如 `< 10` 与 `>= 11`）共享完全相同的叶真值向量与符号项；
        // 合并同签名区间以保持兄弟节点在符号层严格两两互斥。
        if let Some(existing) = candidates.iter_mut().find(|c| c.sig == sig) {
            existing.labels.push(label);
            continue;
        }

        let mut term = Term::from(true);
        let mut pos_hits: i64 = 0;
        let mut neg_hits: i64 = 0;
        for (item, &holds) in group.iter().zip(sig.iter()) {
            let lit = if holds {
                item.leaf_term.clone()
            } else {
                term_factory::not(item.leaf_term.clone())
            };
            term = term_factory::and(term, lit);
            if item.polarity.has_pos {
                if holds {
                    pos_hits += 1;
                } else {
                    neg_hits += 1;
                }
            }
            if item.polarity.has_neg {
                if holds {
                    neg_hits += 1;
                } else {
                    pos_hits += 1;
                }
            }
        }
        candidates.push(IntervalCandidate {
            labels: vec![label],
            sig,
            term,
            pos_hits,
            neg_hits,
        });
    }

    if candidates.len() < 2 {
        return None;
    }

    let has_zero_pos = candidates.iter().any(|c| c.pos_hits == 0);
    let has_nonzero_pos = candidates.iter().any(|c| c.pos_hits > 0);
    let kept: Vec<(String, Term)> = if has_zero_pos && has_nonzero_pos {
        candidates
            .into_iter()
            .filter(|c| c.pos_hits > 0)
            .map(|c| (c.labels.join(" || "), c.term))
            .collect()
    } else {
        let drop_idx = candidates
            .iter()
            .enumerate()
            .min_by_key(|(_, c)| c.pos_hits - c.neg_hits)
            .map_or(0, |(idx, _)| idx);
        candidates
            .into_iter()
            .enumerate()
            .filter(|(idx, _)| *idx != drop_idx)
            .map(|(_, c)| (c.labels.join(" || "), c.term))
            .collect()
    };

    let child_ids: Vec<usize> = (1..=kept.len()).collect();
    let mut nodes = Vec::with_capacity(kept.len() + 1);
    let mut compiled_terms = Vec::with_capacity(kept.len() + 1);
    nodes.push(LatticeNode {
        id: 0,
        label: TOP_LABEL.to_string(),
        cedar_expr: None,
        parent: None,
        children: child_ids,
    });
    compiled_terms.push(None);
    for (idx, (label, term)) in kept.into_iter().enumerate() {
        let id = idx + 1;
        nodes.push(LatticeNode {
            id,
            label,
            cedar_expr: None,
            parent: Some(0),
            children: Vec::new(),
        });
        compiled_terms.push(Some(CompiledPredicateTerm::new(id, term)));
    }

    Some(TemporalLattice {
        key: format!("temporal:{}", group[0].label),
        family: AxisFamily::Temporal,
        kind: TemporalLatticeKind::IntegerIntervalTree,
        priority: DimPriority::High,
        nodes,
        compiled_terms,
    })
}

fn build_window_lattice(group: Vec<WindowChainLeaf>) -> Option<TemporalLattice> {
    let label_prefix = group.first()?.label_prefix.clone();
    let mut group_pol = LeafPolarity::default();
    let mut by_win: BTreeMap<u64, Vec<Term>> = BTreeMap::new();
    for item in group {
        group_pol.merge(item.polarity);
        by_win
            .entry(item.window_secs)
            .or_default()
            .push(item.positive_term);
    }

    let ordered: Vec<(u64, Vec<Term>)> = by_win.into_iter().collect();
    let neg_only = group_pol.is_neg_only();

    if ordered.len() >= 2 {
        let depth = ordered.len();
        let mut nodes = Vec::with_capacity(depth + 1);
        let mut compiled_terms = Vec::with_capacity(depth + 1);
        nodes.push(LatticeNode {
            id: 0,
            label: TOP_LABEL.to_string(),
            cedar_expr: None,
            parent: None,
            children: vec![1],
        });
        compiled_terms.push(None);

        if neg_only {
            // 仅负极性：按窗口升序串联否定链 `TOP -> !within w_min -> ... -> !within w_max`。
            for (idx, (w, terms)) in ordered.into_iter().enumerate() {
                let id = idx + 1;
                let children = if id < depth { vec![id + 1] } else { Vec::new() };
                nodes.push(LatticeNode {
                    id,
                    label: format!("!within {w}s"),
                    cedar_expr: None,
                    parent: Some(id - 1),
                    children,
                });
                compiled_terms.push(Some(CompiledPredicateTerm::new(
                    id,
                    conjoin_negated_terms(terms),
                )));
            }
        } else {
            // 含正极性：按窗口降序串联正向链 `TOP -> within w_max -> ... -> within w_min`。
            for (idx, (w, terms)) in ordered.into_iter().rev().enumerate() {
                let id = idx + 1;
                let children = if id < depth { vec![id + 1] } else { Vec::new() };
                nodes.push(LatticeNode {
                    id,
                    label: format!("within {w}s"),
                    cedar_expr: None,
                    parent: Some(id - 1),
                    children,
                });
                compiled_terms.push(Some(CompiledPredicateTerm::new(id, conjoin_terms(terms))));
            }
        }

        Some(TemporalLattice {
            key: format!("temporal:{label_prefix}"),
            family: AxisFamily::Temporal,
            kind: TemporalLatticeKind::WindowChain,
            priority: DimPriority::High,
            nodes,
            compiled_terms,
        })
    } else {
        let (w, terms) = ordered.into_iter().next()?;
        let (label, term) = if neg_only {
            (format!("!within {w}s"), conjoin_negated_terms(terms))
        } else {
            (format!("within {w}s"), conjoin_terms(terms))
        };
        Some(make_single_child_shannon(
            format!("temporal:{label_prefix}@{w}s"),
            label,
            term,
        ))
    }
}

fn make_single_child_shannon(
    key: String,
    child_label: String,
    child_term: Term,
) -> TemporalLattice {
    TemporalLattice {
        key,
        family: AxisFamily::Temporal,
        kind: TemporalLatticeKind::ShannonBranch,
        priority: DimPriority::Normal,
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
                label: child_label,
                cedar_expr: None,
                parent: Some(0),
                children: Vec::new(),
            },
        ],
        compiled_terms: vec![None, Some(CompiledPredicateTerm::new(1, child_term))],
    }
}

fn conjoin_terms(terms: impl IntoIterator<Item = Term>) -> Term {
    terms.into_iter().fold(Term::from(true), term_factory::and)
}

fn conjoin_negated_terms(terms: impl IntoIterator<Item = Term>) -> Term {
    terms
        .into_iter()
        .map(term_factory::not)
        .fold(Term::from(true), term_factory::and)
}

fn dedup_lattice_keys(lattices: &mut [TemporalLattice]) {
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut next_suffix: BTreeMap<String, usize> = BTreeMap::new();
    for lat in lattices {
        if used.insert(lat.key.clone()) {
            continue;
        }
        let base = lat.key.clone();
        let counter = next_suffix.entry(base.clone()).or_insert(2);
        let mut candidate = format!("{base}#{counter}");
        while !used.insert(candidate.clone()) {
            *counter += 1;
            candidate = format!("{base}#{counter}");
        }
        *counter += 1;
        lat.key = candidate;
    }
}

fn strip_leading_nots(mut cond: &Condition) -> (&Condition, bool) {
    let mut negated = false;
    while let ConditionKind::Not { inner } = &cond.kind {
        cond = inner.as_ref();
        negated = !negated;
    }
    (cond, negated)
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
    polarity: LeafPolarity,
) -> Option<(String, AggThresholdLeaf)> {
    let (cond, neg) = strip_leading_nots(&leaf.condition);
    let (agg, mut op, lit) = extract_agg_cmp(cond)?;
    if neg {
        op = negate_cmp(op);
    }
    let non_negative = matches!(&agg.kind, AggExprKind::Count { .. });
    let agg_key = canonical_agg_sig(agg);
    let label = short_agg_label(agg);
    Some((
        agg_key,
        AggThresholdLeaf {
            label,
            non_negative,
            op,
            lit,
            leaf_term: leaf_term.clone(),
            polarity,
        },
    ))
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
            let name = var.name();
            if let (Some(agg), Some((op, lit))) =
                (match_agg_eq_var(left, name), match_var_cmp_int(right, name))
            {
                Some((agg, op, lit))
            } else if let (Some(agg), Some((op, lit))) =
                (match_agg_eq_var(right, name), match_var_cmp_int(left, name))
            {
                Some((agg, op, lit))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_agg_eq_var<'a>(cond: &'a Condition, var_name: &str) -> Option<&'a AggExpr> {
    let ConditionKind::Comparison {
        op: CmpOp::Eq,
        left,
        right,
    } = &cond.kind
    else {
        return None;
    };
    match (left, right) {
        (TemporalTerm::Agg(a), TemporalTerm::Var(v)) if v == var_name => Some(a.as_ref()),
        (TemporalTerm::Var(v), TemporalTerm::Agg(a)) if v == var_name => Some(a.as_ref()),
        _ => None,
    }
}

fn match_var_cmp_int(cond: &Condition, var_name: &str) -> Option<(CmpOp, i64)> {
    let ConditionKind::Comparison { op, left, right } = &cond.kind else {
        return None;
    };
    match (left, right) {
        (TemporalTerm::Var(v), TemporalTerm::Integer(n)) if v == var_name => Some((*op, *n)),
        (TemporalTerm::Integer(n), TemporalTerm::Var(v)) if v == var_name => {
            Some((flip_cmp(*op), *n))
        }
        _ => None,
    }
}

fn classify_window_chain_leaf(
    leaf: &ExecutableTemporalLeaf,
    leaf_term: &Term,
    clock: ClockDiscipline,
    leaf_pol: LeafPolarity,
) -> Option<(String, WindowChainLeaf)> {
    let (cond, negated) = strip_leading_nots(&leaf.condition);
    let (positive_term, polarity) = if negated {
        (term_factory::not(leaf_term.clone()), leaf_pol.flipped())
    } else {
        (leaf_term.clone(), leaf_pol)
    };
    let allow_mono_ordered = clock != ClockDiscipline::Arrival || !leaf.relativized;
    match &cond.kind {
        ConditionKind::Formerly { within, body } => {
            let w = within_concrete_u64(within)?;
            Some((
                format!("F|{}", canonical_cond_sig(body)),
                WindowChainLeaf {
                    label_prefix: format!("formerly({})", short_cond_label(body)),
                    window_secs: w,
                    positive_term,
                    polarity,
                },
            ))
        }
        ConditionKind::Previous { within, body } if allow_mono_ordered => {
            let w = within_concrete_u64(within)?;
            Some((
                format!("P|{}", canonical_cond_sig(body)),
                WindowChainLeaf {
                    label_prefix: format!("previous({})", short_cond_label(body)),
                    window_secs: w,
                    positive_term,
                    polarity,
                },
            ))
        }
        ConditionKind::Since {
            left,
            within,
            right,
        } if allow_mono_ordered => {
            let w = within_concrete_u64(within)?;
            Some((
                format!(
                    "S|{}|{}",
                    canonical_cond_sig(left),
                    canonical_cond_sig(right)
                ),
                WindowChainLeaf {
                    label_prefix: format!(
                        "since({},{})",
                        short_cond_label(left),
                        short_cond_label(right)
                    ),
                    window_secs: w,
                    positive_term,
                    polarity,
                },
            ))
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
        u64::try_from(secs).ok()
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
        .map_or_else(|| name.to_string(), |idx| format!("_bv{idx}"))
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
