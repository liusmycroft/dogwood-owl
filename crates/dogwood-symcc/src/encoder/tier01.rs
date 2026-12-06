use std::collections::{BTreeMap, BTreeSet};

use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, CmpOp, Condition, ConditionKind, Predicate, Term as TemporalTerm,
    Type as TemporalType,
};

use crate::bundle::{CompiledDogwoodBundle, ExecutableTemporalLeaf};
use crate::config::{AnalysisConfig, ClockDiscipline};
use crate::encoder::{
    CedarBridge, I64_MAX_STR, I64_MIN_STR, SmtEmitter, SymPayload, SymVal, clamp_i64_smt,
    parse_decimal_scaled, smt_and_many, smt_int, smt_or_many, smt_str, sym_dom_eq_checked,
};
use crate::tier::{concrete_window_u64, is_single_event_condition, match_let_bind, strip_formerly_tp};
use crate::witness::DeploymentSchedule;

/// Tier-1 全域过近似编码器上下文（自由叶位 + 单调包含引理 + 阈值偏序引理）。
struct Tier1Cx<'a> {
    em: &'a mut SmtEmitter,
    clock: ClockDiscipline,
    max_phys: u64,
    /// `(vis_group, body_key)` -> `BTreeMap<window_secs, cnt_int_var>`（用于 `formerly` 与 `count_within`）。
    flat_counts: BTreeMap<(usize, String), BTreeMap<u64, String>>,
    /// `(vis_group, body_key, window_secs)` -> `sum_int_var`（用于同体同窗 `sum_within` 阈值偏序）。
    flat_sums: BTreeMap<(usize, String, u64), String>,
    /// `(vis_group, op_tag, body_key)` -> `BTreeMap<window_secs, bool_var>`（用于非乱序 `previous`/`since` 单调包含）。
    monotone_bools: BTreeMap<(usize, &'static str, String), BTreeMap<u64, String>>,
    /// `(vis_group, canon_ast_key)` -> `bool_var`（用于一般子式同余复用）。
    generic_atoms: BTreeMap<(usize, String), String>,
}

impl<'a> Tier1Cx<'a> {
    fn new(em: &'a mut SmtEmitter, config: &AnalysisConfig) -> Self {
        Self {
            em,
            clock: config.clock,
            max_phys: config.tier2.max_phys_history,
            flat_counts: BTreeMap::new(),
            flat_sums: BTreeMap::new(),
            monotone_bools: BTreeMap::new(),
            generic_atoms: BTreeMap::new(),
        }
    }

    fn get_or_declare_count(&mut self, vis_group: usize, body_key: String, w: u64) -> String {
        let entry = self.flat_counts.entry((vis_group, body_key)).or_default();
        if let Some(v) = entry.get(&w) {
            return v.clone();
        }
        let v = self.em.declare_const("t1_cnt", "Int");
        self.em.assert(format!("(>= {v} 0)"));
        let upper = self.max_phys.saturating_add(1);
        self.em.assert(format!("(<= {v} {upper})"));
        entry.insert(w, v.clone());
        v
    }

    fn get_or_declare_sum(
        &mut self,
        vis_group: usize,
        body_key: String,
        w: u64,
    ) -> String {
        let key = (vis_group, body_key, w);
        if let Some(v) = self.flat_sums.get(&key) {
            return v.clone();
        }
        let v = self.em.declare_const("t1_sum", "Int");
        self.em.assert(format!("(>= {v} {I64_MIN_STR})"));
        self.em.assert(format!("(<= {v} {I64_MAX_STR})"));
        self.flat_sums.insert(key, v.clone());
        v
    }

    fn get_or_declare_mono_bool(
        &mut self,
        vis_group: usize,
        op_tag: &'static str,
        body_key: String,
        w: u64,
    ) -> String {
        let entry = self
            .monotone_bools
            .entry((vis_group, op_tag, body_key))
            .or_default();
        if let Some(v) = entry.get(&w) {
            return v.clone();
        }
        let v = self.em.declare_const("t1_mb", "Bool");
        entry.insert(w, v.clone());
        v
    }

    fn get_or_declare_generic(&mut self, vis_group: usize, key: String) -> String {
        let full = (vis_group, key);
        if let Some(v) = self.generic_atoms.get(&full) {
            return v.clone();
        }
        let v = self.em.declare_const("t1_atom", "Bool");
        self.generic_atoms.insert(full, v.clone());
        v
    }

    /// 发射所有窗口单调性与计数包含引理。
    fn emit_monotonicity_lemmas(&mut self) {
        for windows in self.flat_counts.values() {
            let ordered: Vec<(&u64, &String)> = windows.iter().collect();
            for pair in ordered.windows(2) {
                let (_, v1) = pair[0];
                let (_, v2) = pair[1];
                self.em.assert(format!("(<= {v1} {v2})"));
            }
        }
        for windows in self.monotone_bools.values() {
            let ordered: Vec<(&u64, &String)> = windows.iter().collect();
            for pair in ordered.windows(2) {
                let (_, b1) = pair[0];
                let (_, b2) = pair[1];
                self.em.assert(format!("(=> {b1} {b2})"));
            }
        }
    }

    fn encode_cond(
        &mut self,
        cond: &Condition,
        vis_group: usize,
        relativized: bool,
        bridge: &CedarBridge,
        let_env: &BTreeMap<String, SymVal>,
    ) -> String {
        match &cond.kind {
            ConditionKind::And { left, right } => {
                let l = self.encode_cond(left, vis_group, relativized, bridge, let_env);
                let r = self.encode_cond(right, vis_group, relativized, bridge, let_env);
                smt_and_many(&[&l, &r])
            }
            ConditionKind::Or { left, right } => {
                let l = self.encode_cond(left, vis_group, relativized, bridge, let_env);
                let r = self.encode_cond(right, vis_group, relativized, bridge, let_env);
                smt_or_many(&[&l, &r])
            }
            ConditionKind::Not { inner } => {
                let i = self.encode_cond(inner, vis_group, relativized, bridge, let_env);
                format!("(not {i})")
            }
            ConditionKind::Formerly { within, body } => {
                let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
                if let Some(w) = concrete_window_u64(within)
                    && is_single_event_condition(body, &let_keys)
                {
                    let bkey = canonical_cond_key(body, let_env, &BTreeSet::new());
                    let cnt = self.get_or_declare_count(vis_group, bkey, w);
                    return format!("(>= {cnt} 1)");
                }
                self.get_or_declare_generic(
                    vis_group,
                    canonical_cond_key(cond, let_env, &BTreeSet::new()),
                )
            }
            ConditionKind::Previous { within, body } => {
                let monotone_ok = self.clock != ClockDiscipline::Arrival || !relativized;
                let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
                if monotone_ok
                    && let Some(w) = concrete_window_u64(within)
                    && is_single_event_condition(body, &let_keys)
                {
                    let bkey = canonical_cond_key(body, let_env, &BTreeSet::new());
                    return self.get_or_declare_mono_bool(vis_group, "prev", bkey, w);
                }
                self.get_or_declare_generic(
                    vis_group,
                    canonical_cond_key(cond, let_env, &BTreeSet::new()),
                )
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } => {
                let monotone_ok = self.clock != ClockDiscipline::Arrival || !relativized;
                let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
                if monotone_ok
                    && let Some(w) = concrete_window_u64(within)
                    && is_single_event_condition(left, &let_keys)
                    && is_single_event_condition(right, &let_keys)
                {
                    let bkey = format!(
                        "{}|{}",
                        canonical_cond_key(left, let_env, &BTreeSet::new()),
                        canonical_cond_key(right, let_env, &BTreeSet::new())
                    );
                    return self.get_or_declare_mono_bool(vis_group, "since", bkey, w);
                }
                self.get_or_declare_generic(
                    vis_group,
                    canonical_cond_key(cond, let_env, &BTreeSet::new()),
                )
            }
            ConditionKind::Comparison { op, left, right } => {
                let lv = self.encode_term(left, vis_group, bridge, let_env);
                let rv = self.encode_term(right, vis_group, bridge, let_env);
                if let (Some(l), Some(r)) = (lv, rv)
                    && let Some(expr) = encode_cmp_checked(*op, &l, &r, None)
                {
                    return expr;
                }
                // 遇暂不支持的复合/扩展类型或未绑定项时回退独立自由布尔，避免跨侧错误共享。
                self.em.declare_const("t1_unsup", "Bool")
            }
            ConditionKind::Exists { var, body } => {
                if let Some((expr, rest)) = match_let_bind(var.name(), body)
                    && let Some(val) = self.encode_term(expr, vis_group, bridge, let_env)
                {
                    let mut next = let_env.clone();
                    next.insert(var.name().to_string(), val);
                    return self.encode_cond(rest, vis_group, relativized, bridge, &next);
                }
                self.get_or_declare_generic(
                    vis_group,
                    canonical_cond_key(cond, let_env, &BTreeSet::new()),
                )
            }
            _ => self.get_or_declare_generic(
                vis_group,
                canonical_cond_key(cond, let_env, &BTreeSet::new()),
            ),
        }
    }

    fn encode_term(
        &mut self,
        term: &TemporalTerm,
        vis_group: usize,
        bridge: &CedarBridge,
        let_env: &BTreeMap<String, SymVal>,
    ) -> Option<SymVal> {
        match term {
            TemporalTerm::Integer(n) => Some(SymVal::present_int(smt_int(*n))),
            TemporalTerm::Bool(b) => Some(SymVal::present_bool(b.to_string())),
            TemporalTerm::String(s) => Some(SymVal::present_string(smt_str(s))),
            TemporalTerm::Decimal(d) => parse_decimal_scaled(d).map(|v| SymVal::present_decimal(smt_int(v))),
            TemporalTerm::Entity { ty, id } => Some(SymVal::present_entity(smt_str(ty), smt_str(id))),
            TemporalTerm::ContextField(p) => {
                let v = bridge.resolve_context_path(p);
                if v.unsupported_reason().is_some() {
                    None
                } else {
                    Some(v)
                }
            }
            TemporalTerm::ScopeField(p) => {
                let v = bridge.resolve_scope_path(p);
                if v.unsupported_reason().is_some() {
                    None
                } else {
                    Some(v)
                }
            }
            TemporalTerm::Var(v) => let_env.get(v).cloned(),
            TemporalTerm::Agg(agg) => self.encode_agg(agg, vis_group, let_env),
            TemporalTerm::Array(items) => {
                let mut vals = Vec::with_capacity(items.len());
                for item in items {
                    vals.push(self.encode_term(item, vis_group, bridge, let_env)?);
                }
                Some(SymVal {
                    pres: "true".to_string(),
                    payload: SymPayload::FiniteSet(vals),
                })
            }
            TemporalTerm::Arith { op, left, right } => {
                let l = self.encode_term(left, vis_group, bridge, let_env)?;
                let r = self.encode_term(right, vis_group, bridge, let_env)?;
                if let (SymPayload::Int { smt: ls, .. }, SymPayload::Int { smt: rs, .. }) =
                    (&l.payload, &r.payload)
                {
                    let op_s = match op {
                        ArithOp::Add => "+",
                        ArithOp::Sub => "-",
                        ArithOp::Mul => "*",
                    };
                    let raw = format!("({op_s} {ls} {rs})");
                    let clamped = self.em.define_fun("t1_ar", "Int", &clamp_i64_smt(&raw));
                    Some(SymVal {
                        pres: smt_and_many(&[&l.pres, &r.pres]),
                        payload: SymPayload::Int {
                            smt: clamped,
                            known_slot: None,
                        },
                    })
                } else {
                    Some(SymVal::absent())
                }
            }
            _ => None,
        }
    }

    fn encode_agg(
        &mut self,
        agg: &AggExpr,
        vis_group: usize,
        let_env: &BTreeMap<String, SymVal>,
    ) -> Option<SymVal> {
        let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
        match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                if for_vars.len() == 1 && for_vars[0].ty == TemporalType::Timepoint {
                    let tp = for_vars[0].name();
                    if let Some((w, inner)) = strip_formerly_tp(body, tp)
                        && is_single_event_condition(inner, &let_keys)
                    {
                        let shadow = BTreeSet::from([tp.to_string()]);
                        let cnt = self.get_or_declare_count(
                            vis_group,
                            canonical_cond_key(inner, let_env, &shadow),
                            w,
                        );
                        return Some(SymVal::present_int(cnt));
                    }
                }
                let key = format!("agg_cnt|{}", canonical_agg_key(agg, let_env, &BTreeSet::new()));
                let v = self.get_or_declare_count(vis_group, key, 0);
                Some(SymVal::present_int(v))
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                if for_vars.len() == 2
                    && let Some(tp_v) = for_vars.iter().find(|v| v.ty == TemporalType::Timepoint)
                    && let Some((w, inner)) = strip_formerly_tp(body, tp_v.name())
                {
                    let shadow: BTreeSet<String> =
                        for_vars.iter().map(|v| v.name().to_string()).collect();
                    let bkey = format!(
                        "sum|{}|{}",
                        bound_var.name(),
                        canonical_cond_key(inner, let_env, &shadow)
                    );
                    let s = self.get_or_declare_sum(vis_group, bkey, w);
                    return Some(SymVal::present_int(s));
                }
                let key = format!("agg_sum|{}", canonical_agg_key(agg, let_env, &BTreeSet::new()));
                let s = self.get_or_declare_sum(vis_group, key, 0);
                Some(SymVal::present_int(s))
            }
            AggExprKind::Call(_) => None,
        }
    }
}

/// 执行 Tier-1 全域安全过近似编码：将所有适用时序叶桥接到带单调/偏序引理的抽象变量。
pub fn encode_tier1_over_approx(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) {
    let mut cx = Tier1Cx::new(em, config);
    // 仅当 ColdStart 且两侧事件签名、引擎形态与分区键完全一致时，两侧共享同一可见性分组（vis_group = 0）。
    let share_vis = sides.len() == 2
        && schedule == DeploymentSchedule::ColdStart
        && same_visibility_semantics(sides[0].0, sides[1].0);

    for (side_idx, &(bundle, bridge)) in sides.iter().enumerate() {
        let vis_group = if share_vis { 0 } else { side_idx };
        let empty_let = BTreeMap::new();
        for leaf in bundle.executable_leaves() {
            let Some(leaf_smt) = bridge.leaf_smt.get(&leaf.id) else {
                continue;
            };
            let expr = cx.encode_cond(&leaf.condition, vis_group, leaf.relativized, bridge, &empty_let);
            cx.em.assert(format!("(= {leaf_smt} {expr})"));
        }
    }
    cx.emit_monotonicity_lemmas();
}

fn same_visibility_semantics(a: &CompiledDogwoodBundle, b: &CompiledDogwoodBundle) -> bool {
    if a.engine_mode() != b.engine_mode() {
        return false;
    }
    if a.lowered().partition_keys() != b.lowered().partition_keys() {
        return false;
    }
    let sigs_a: Vec<_> = a.lowered().event_signatures().collect();
    let sigs_b: Vec<_> = b.lowered().event_signatures().collect();
    sigs_a == sigs_b
}

/// 受检比较算子编码：支持 `Record`/`Set`、`known_slot` 静态秩剪枝与 `Unsupported` 安全回退。
pub(crate) fn encode_cmp_checked(
    op: CmpOp,
    l: &SymVal,
    r: &SymVal,
    vis: Option<&[String]>,
) -> Option<String> {
    if l.unsupported_reason().is_some() || r.unsupported_reason().is_some() {
        return None;
    }
    if l.is_statically_absent() || r.is_statically_absent() {
        return Some("false".to_string());
    }
    match op {
        CmpOp::Eq => sym_dom_eq_checked(l, r),
        CmpOp::NotEq => {
            let eq = sym_dom_eq_checked(l, r)?;
            Some(smt_and_many(&[&l.pres, &r.pres, &format!("(not {eq})")]))
        }
        CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {
            if let (
                SymPayload::Int {
                    smt: ls,
                    known_slot: sa,
                },
                SymPayload::Int {
                    smt: rs,
                    known_slot: sb,
                },
            ) = (&l.payload, &r.payload)
            {
                if let (Some(a), Some(b), Some(vis_slice)) = (*sa, *sb, vis) {
                    let ord_expr = encode_known_slot_order(op, a, b, vis_slice);
                    return Some(smt_and_many(&[&l.pres, &r.pres, &ord_expr]));
                }
                let sym = match op {
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                    _ => unreachable!(),
                };
                Some(smt_and_many(&[
                    &l.pres,
                    &r.pres,
                    &format!("({sym} {ls} {rs})"),
                ]))
            } else {
                Some("false".to_string())
            }
        }
    }
}

/// 利用 `rank(i) = sum_{j < i} [V_j]` 的单调性静态剪枝并化简两已知槽位间的序比较。
fn encode_known_slot_order(op: CmpOp, a: usize, b: usize, vis: &[String]) -> String {
    let any_vis = |lo: usize, hi: usize| -> String {
        let refs: Vec<&str> = vis[lo..hi].iter().map(String::as_str).collect();
        smt_or_many(&refs)
    };
    let smt_not = |e: String| -> String {
        if e == "true" {
            "false".to_string()
        } else if e == "false" {
            "true".to_string()
        } else {
            format!("(not {e})")
        }
    };
    match op {
        CmpOp::Lt => {
            if a >= b {
                "false".to_string()
            } else {
                any_vis(a, b)
            }
        }
        CmpOp::Le => {
            if a <= b {
                "true".to_string()
            } else {
                smt_not(any_vis(b, a))
            }
        }
        CmpOp::Gt => {
            if a <= b {
                "false".to_string()
            } else {
                any_vis(b, a)
            }
        }
        CmpOp::Ge => {
            if a >= b {
                "true".to_string()
            } else {
                smt_not(any_vis(a, b))
            }
        }
        _ => unreachable!(),
    }
}

pub(crate) fn canonical_symval_key(sv: &SymVal) -> String {
    let payload_s = match &sv.payload {
        SymPayload::Bool(s) => format!("B:{s}"),
        SymPayload::Int { smt, .. } => format!("I:{smt}"),
        SymPayload::Decimal(s) => format!("D:{s}"),
        SymPayload::String(s) => format!("S:{s}"),
        SymPayload::Entity { ty, eid } => format!("E:{ty}|{eid}"),
        SymPayload::Record(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}={}", canonical_symval_key(v)))
                .collect();
            format!("R:{{{}}}", parts.join(","))
        }
        SymPayload::SmtSet { smt, elem_sort, .. } => format!("SS:{elem_sort}:{smt}"),
        SymPayload::FiniteSet(items) => {
            let parts: Vec<String> = items.iter().map(canonical_symval_key).collect();
            format!("FS:[{}]", parts.join(","))
        }
        SymPayload::Unsupported(r) => format!("U:{r}"),
        SymPayload::Absent => "A".to_string(),
    };
    format!("{}|{payload_s}", sv.pres)
}

pub(crate) fn canonical_cond_key(
    cond: &Condition,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    match &cond.kind {
        ConditionKind::And { left, right } => format!(
            "(&& {} {})",
            canonical_cond_key(left, let_env, shadowed),
            canonical_cond_key(right, let_env, shadowed)
        ),
        ConditionKind::Or { left, right } => format!(
            "(|| {} {})",
            canonical_cond_key(left, let_env, shadowed),
            canonical_cond_key(right, let_env, shadowed)
        ),
        ConditionKind::Not { inner } => {
            format!("(! {})", canonical_cond_key(inner, let_env, shadowed))
        }
        ConditionKind::Formerly { within, body } => format!(
            "(F {:?} {})",
            concrete_window_u64(within),
            canonical_cond_key(body, let_env, shadowed)
        ),
        ConditionKind::Previous { within, body } => format!(
            "(P {:?} {})",
            concrete_window_u64(within),
            canonical_cond_key(body, let_env, shadowed)
        ),
        ConditionKind::Since {
            left,
            within,
            right,
        } => format!(
            "(S {:?} {} {})",
            concrete_window_u64(within),
            canonical_cond_key(left, let_env, shadowed),
            canonical_cond_key(right, let_env, shadowed)
        ),
        ConditionKind::Predicate(p) => canonical_pred_key(p, let_env, shadowed),
        ConditionKind::Comparison { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_key(left, let_env, shadowed),
            canonical_term_key(right, let_env, shadowed)
        ),
        ConditionKind::Exists { var, body } => {
            let mut next_shadow = shadowed.clone();
            next_shadow.insert(var.name().to_string());
            format!(
                "(E {}:{} {})",
                var.name(),
                var.ty.render(),
                canonical_cond_key(body, let_env, &next_shadow)
            )
        }
        ConditionKind::Tp { var } => format!("(tp {})", var.name()),
        other => format!("{other:?}"),
    }
}

fn canonical_pred_key(
    p: &Predicate,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    let mut args: Vec<String> = p
        .args
        .iter()
        .map(|a| format!("{}={}", a.name, canonical_term_key(&a.value, let_env, shadowed)))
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

fn canonical_term_key(
    term: &TemporalTerm,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    match term {
        TemporalTerm::Agg(agg) => canonical_agg_key(agg, let_env, shadowed),
        TemporalTerm::Arith { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_key(left, let_env, shadowed),
            canonical_term_key(right, let_env, shadowed)
        ),
        TemporalTerm::ContextField(p) => format!("ctx:{}", p.join(".")),
        TemporalTerm::ScopeField(p) => format!("scope:{}", p.join(".")),
        TemporalTerm::Entity { ty, id } => format!("ent:{ty}::{id}"),
        TemporalTerm::Integer(n) => format!("int:{n}"),
        TemporalTerm::Decimal(d) => format!("dec:{d}"),
        TemporalTerm::String(s) => format!("str:{s}"),
        TemporalTerm::Bool(b) => format!("bool:{b}"),
        TemporalTerm::Var(v) => {
            if !shadowed.contains(v)
                && let Some(sv) = let_env.get(v)
            {
                format!("let({v}={})", canonical_symval_key(sv))
            } else {
                format!("var:{v}")
            }
        }
        TemporalTerm::Array(items) => {
            let parts: Vec<String> = items
                .iter()
                .map(|i| canonical_term_key(i, let_env, shadowed))
                .collect();
            format!("arr:[{}]", parts.join(","))
        }
        TemporalTerm::Wildcard => "*".to_string(),
        other => format!("{other:?}"),
    }
}

pub(crate) fn canonical_agg_key(
    agg: &AggExpr,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            let mut next_shadow = shadowed.clone();
            let vs: Vec<String> = for_vars
                .iter()
                .map(|v| {
                    next_shadow.insert(v.name().to_string());
                    format!("{}:{}", v.name(), v.ty.render())
                })
                .collect();
            format!(
                "(cnt [{}] {})",
                vs.join(","),
                canonical_cond_key(body, let_env, &next_shadow)
            )
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            let mut next_shadow = shadowed.clone();
            let vs: Vec<String> = for_vars
                .iter()
                .map(|v| {
                    next_shadow.insert(v.name().to_string());
                    format!("{}:{}", v.name(), v.ty.render())
                })
                .collect();
            format!(
                "(sum {} [{}] {})",
                bound_var.name(),
                vs.join(","),
                canonical_cond_key(body, let_env, &next_shadow)
            )
        }
        AggExprKind::Call(c) => format!("(call {})", c.name),
    }
}

/// 辅助函数：收集单个叶涉及的所有窗口（供测试或诊断）。
#[allow(dead_code)]
pub(crate) fn leaf_windows_count(leaf: &ExecutableTemporalLeaf) -> usize {
    let mut stats = crate::tier::FlatFragmentStats::default();
    let _ = crate::tier::analyze_flat_condition(&leaf.condition, &mut stats);
    stats.windows.len()
}
