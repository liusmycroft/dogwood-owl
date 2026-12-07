use std::collections::{BTreeMap, BTreeSet};

use cedar_policy_core::validator::types::{Attributes, EntityKind, Type as ValType};
use cedar_policy_core::validator::{ValidatorActionId, ValidatorSchema};
use dogwood_language::EventPinRoot;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, BinderSlot, CmpOp, Condition, ConditionKind, Predicate,
    Term as TemporalTerm, Type as TemporalType, WithinSpec,
};

use crate::bundle::{CompiledDogwoodBundle, ExecutableTemporalLeaf};
use crate::config::{AnalysisConfig, ClockDiscipline};
use crate::encoder::{
    CedarBridge, EventSigInfo, EventUniverse, I64_MAX_STR, I64_MIN_STR, SmtEmitter, SymPayload,
    SymVal, TemporalSort, clamp_i64_smt, parse_decimal_scaled, smt_and_many, smt_int, smt_or_many,
    smt_str, sym_dom_eq_checked,
};
use crate::sexpr::has_unsupported_smt_unicode;
use crate::tier::{
    binder_slot_name, concrete_window_u64, is_single_event_condition, match_let_bind,
    strip_formerly_tp_cow,
};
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

    fn get_or_declare_count(
        &mut self,
        vis_group: usize,
        body_key: String,
        w: u64,
        single_timepoint: bool,
    ) -> String {
        let entry = self.flat_counts.entry((vis_group, body_key)).or_default();
        if let Some(v) = entry.get(&w) {
            return v.clone();
        }
        let v = self.em.declare_const("t1_cnt", "Int");
        self.em.assert(format!("(>= {v} 0)"));
        if single_timepoint {
            let upper = single_timepoint_count_upper_bound(self.max_phys);
            self.em.assert(format!("(<= {v} {upper})"));
        } else {
            self.em.assert(format!("(<= {v} {I64_MAX_STR})"));
        }
        entry.insert(w, v.clone());
        v
    }

    fn get_or_declare_sum(&mut self, vis_group: usize, body_key: String, w: u64) -> String {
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

    fn gate_int_by_presence(&mut self, expr: String, req_pres: &str) -> String {
        if req_pres == "true" {
            expr
        } else if req_pres == "false" {
            "0".to_string()
        } else {
            self.em
                .define_fun("t1_pg", "Int", &format!("(ite {req_pres} {expr} 0)"))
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
                let empty_shadow = BTreeSet::new();
                let req_pres = necessary_param_presence(body, bridge, let_env, &empty_shadow);
                let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
                let raw = if let Some(w) = concrete_window_u64(within)
                    && is_single_event_condition(body, &let_keys)
                {
                    let bkey = canonical_cond_key(body, let_env, &empty_shadow);
                    let cnt = self.get_or_declare_count(vis_group, bkey, w, true);
                    format!("(>= {cnt} 1)")
                } else {
                    self.get_or_declare_generic(
                        vis_group,
                        canonical_cond_key(cond, let_env, &empty_shadow),
                    )
                };
                gate_bool_by_presence(raw, &req_pres)
            }
            ConditionKind::Previous { within, body } => {
                let empty_shadow = BTreeSet::new();
                let req_pres = necessary_param_presence(body, bridge, let_env, &empty_shadow);
                let monotone_ok = self.clock != ClockDiscipline::Arrival || !relativized;
                let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
                let raw = if monotone_ok
                    && let Some(w) = concrete_window_u64(within)
                    && is_single_event_condition(body, &let_keys)
                {
                    let bkey = canonical_cond_key(body, let_env, &empty_shadow);
                    self.get_or_declare_mono_bool(vis_group, "prev", bkey, w)
                } else {
                    self.get_or_declare_generic(
                        vis_group,
                        canonical_cond_key(cond, let_env, &empty_shadow),
                    )
                };
                gate_bool_by_presence(raw, &req_pres)
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } => {
                let empty_shadow = BTreeSet::new();
                let req_pres = necessary_param_presence(right, bridge, let_env, &empty_shadow);
                let monotone_ok = self.clock != ClockDiscipline::Arrival || !relativized;
                let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
                let raw = if monotone_ok
                    && let Some(w) = concrete_window_u64(within)
                    && is_single_event_condition(left, &let_keys)
                    && is_single_event_condition(right, &let_keys)
                {
                    let bkey = format!(
                        "({},{})",
                        lp_str(&canonical_cond_key(left, let_env, &empty_shadow)),
                        lp_str(&canonical_cond_key(right, let_env, &empty_shadow))
                    );
                    self.get_or_declare_mono_bool(vis_group, "since", bkey, w)
                } else {
                    self.get_or_declare_generic(
                        vis_group,
                        canonical_cond_key(cond, let_env, &empty_shadow),
                    )
                };
                gate_bool_by_presence(raw, &req_pres)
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
                if let Some(vname) = binder_slot_name(&var.slot)
                    && let Some((expr, rest)) = match_let_bind(vname, body)
                    && let Some(val) = self.encode_term(expr, vis_group, bridge, let_env)
                {
                    let pres = val.pres.clone();
                    let mut next = let_env.clone();
                    next.insert(vname.to_string(), val);
                    let mut parts: Vec<String> = Vec::with_capacity(rest.len() + 1);
                    if pres != "true" {
                        parts.push(pres);
                    }
                    for c in rest {
                        parts.push(self.encode_cond(c, vis_group, relativized, bridge, &next));
                    }
                    let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
                    return smt_and_many(&refs);
                }
                let empty_shadow = BTreeSet::new();
                let req_pres = necessary_param_presence(cond, bridge, let_env, &empty_shadow);
                let raw = self.get_or_declare_generic(
                    vis_group,
                    canonical_cond_key(cond, let_env, &empty_shadow),
                );
                gate_bool_by_presence(raw, &req_pres)
            }
            _ => {
                let empty_shadow = BTreeSet::new();
                let req_pres = necessary_param_presence(cond, bridge, let_env, &empty_shadow);
                let raw = self.get_or_declare_generic(
                    vis_group,
                    canonical_cond_key(cond, let_env, &empty_shadow),
                );
                gate_bool_by_presence(raw, &req_pres)
            }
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
            TemporalTerm::String(s) => {
                if has_unsupported_smt_unicode(s) {
                    None
                } else {
                    Some(SymVal::present_string(smt_str(s)))
                }
            }
            TemporalTerm::Decimal(d) => {
                parse_decimal_scaled(d).map(|v| SymVal::present_decimal(smt_int(v)))
            }
            TemporalTerm::Entity { ty, id } => {
                if has_unsupported_smt_unicode(ty) || has_unsupported_smt_unicode(id) {
                    None
                } else {
                    Some(SymVal::present_entity(smt_str(ty), smt_str(id)))
                }
            }
            TemporalTerm::ContextField(p) => {
                let v = bridge.resolve_context_path(p);
                if v.unsupported_reason().is_some() {
                    None
                } else {
                    if let SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) = &v.payload {
                        self.em.prefer_int2bv_bridge(smt);
                    }
                    Some(v)
                }
            }
            TemporalTerm::ScopeField(p) => {
                let v = bridge.resolve_scope_path(p);
                if v.unsupported_reason().is_some() {
                    None
                } else {
                    if let SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) = &v.payload {
                        self.em.prefer_int2bv_bridge(smt);
                    }
                    Some(v)
                }
            }
            TemporalTerm::Var(v) => let_env.get(v).cloned(),
            TemporalTerm::Agg(agg) => self.encode_agg(agg, vis_group, bridge, let_env),
            TemporalTerm::Array(items) => {
                let mut vals = Vec::with_capacity(items.len());
                for item in items {
                    vals.push(self.encode_term(item, vis_group, bridge, let_env)?);
                }
                let pres_refs: Vec<&str> = vals.iter().map(|v| v.pres.as_str()).collect();
                let pres = smt_and_many(&pres_refs);
                Some(SymVal {
                    pres,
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
        bridge: &CedarBridge,
        let_env: &BTreeMap<String, SymVal>,
    ) -> Option<SymVal> {
        let let_keys: BTreeSet<String> = let_env.keys().cloned().collect();
        match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                if for_vars.len() == 1
                    && for_vars[0].ty == TemporalType::Timepoint
                    && let Some(tp) = binder_slot_name(&for_vars[0].slot)
                {
                    let mut inner_keys = let_keys;
                    inner_keys.remove(tp);
                    if let Some((w, inner)) = strip_formerly_tp_cow(body, tp)
                        && is_single_event_condition(&inner, &inner_keys)
                    {
                        let shadow = BTreeSet::from([tp.to_string()]);
                        let req_pres = necessary_param_presence(&inner, bridge, let_env, &shadow);
                        let cnt = self.get_or_declare_count(
                            vis_group,
                            canonical_cond_key(&inner, let_env, &shadow),
                            w,
                            true,
                        );
                        let gated = self.gate_int_by_presence(cnt, &req_pres);
                        return Some(SymVal::present_int(gated));
                    }
                }
                let shadow: BTreeSet<String> = for_vars
                    .iter()
                    .filter_map(|v| binder_slot_name(&v.slot).map(str::to_string))
                    .collect();
                let req_pres = necessary_param_presence(body, bridge, let_env, &shadow);
                let key = format!(
                    "agg_cnt({})",
                    lp_str(&canonical_agg_key(agg, let_env, &BTreeSet::new()))
                );
                let v = self.get_or_declare_count(vis_group, key, 0, false);
                let gated = self.gate_int_by_presence(v, &req_pres);
                Some(SymVal::present_int(gated))
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                let mut shadow: BTreeSet<String> = for_vars
                    .iter()
                    .filter_map(|v| binder_slot_name(&v.slot).map(str::to_string))
                    .collect();
                if let Some(bname) = binder_slot_name(bound_var) {
                    shadow.insert(bname.to_string());
                }
                if for_vars.len() == 2
                    && let Some(tp_v) = for_vars.iter().find(|v| v.ty == TemporalType::Timepoint)
                    && let Some(tp_name) = binder_slot_name(&tp_v.slot)
                    && let Some((w, inner)) = strip_formerly_tp_cow(body, tp_name)
                {
                    let req_pres = necessary_param_presence(&inner, bridge, let_env, &shadow);
                    let bkey = format!(
                        "sum({},{})",
                        lp_binder_slot(bound_var),
                        lp_str(&canonical_cond_key(&inner, let_env, &shadow))
                    );
                    let s = self.get_or_declare_sum(vis_group, bkey, w);
                    let gated = self.gate_int_by_presence(s, &req_pres);
                    return Some(SymVal::present_int(gated));
                }
                let req_pres = necessary_param_presence(body, bridge, let_env, &shadow);
                let key = format!(
                    "agg_sum({})",
                    lp_str(&canonical_agg_key(agg, let_env, &BTreeSet::new()))
                );
                let s = self.get_or_declare_sum(vis_group, key, 0);
                let gated = self.gate_int_by_presence(s, &req_pres);
                Some(SymVal::present_int(gated))
            }
            AggExprKind::Call(_) => None,
        }
    }
}

fn gate_bool_by_presence(expr: String, req_pres: &str) -> String {
    if req_pres == "true" {
        expr
    } else {
        smt_and_many(&[req_pres, &expr])
    }
}

fn collect_term_necessary_presence(
    term: &TemporalTerm,
    bridge: &CedarBridge,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let push_sym = |sv: &SymVal, out: &mut Vec<String>| {
        if sv.unsupported_reason().is_none() {
            if sv.is_statically_absent() {
                out.push("false".to_string());
            } else if sv.pres != "true" {
                out.push(sv.pres.clone());
            }
        }
    };
    match term {
        TemporalTerm::ContextField(path) => {
            if let Some(sv) = bridge.ctx_vals.get(path) {
                push_sym(sv, out);
            }
        }
        TemporalTerm::ScopeField(path) => {
            if let Some(sv) = bridge.scope_vals.get(path) {
                push_sym(sv, out);
            }
        }
        TemporalTerm::Var(v) => {
            if !shadowed.contains(v)
                && let Some(sv) = let_env.get(v)
            {
                push_sym(sv, out);
            }
        }
        TemporalTerm::Arith { left, right, .. } => {
            collect_term_necessary_presence(left, bridge, let_env, shadowed, out);
            collect_term_necessary_presence(right, bridge, let_env, shadowed, out);
        }
        _ => {}
    }
}

/// Computes a conservative SMT `Bool` guard that must hold whenever `cond` evaluates to `true`
/// under `bridge` and `let_env`, ensuring absent optional request parameters force positive
/// predicate matches, `formerly`/`previous`/`since`, `count`, and `sum` to `false` / `0`.
fn necessary_param_presence(
    cond: &Condition,
    bridge: &CedarBridge,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            let mut parts = Vec::new();
            for arg in &p.args {
                collect_term_necessary_presence(&arg.value, bridge, let_env, shadowed, &mut parts);
            }
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            smt_and_many(&refs)
        }
        ConditionKind::Comparison { left, right, .. } => {
            let mut parts = Vec::new();
            collect_term_necessary_presence(left, bridge, let_env, shadowed, &mut parts);
            collect_term_necessary_presence(right, bridge, let_env, shadowed, &mut parts);
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            smt_and_many(&refs)
        }
        ConditionKind::And { left, right } => {
            let l = necessary_param_presence(left, bridge, let_env, shadowed);
            let r = necessary_param_presence(right, bridge, let_env, shadowed);
            smt_and_many(&[&l, &r])
        }
        ConditionKind::Or { left, right } => {
            let l = necessary_param_presence(left, bridge, let_env, shadowed);
            if l == "true" {
                return "true".to_string();
            }
            let r = necessary_param_presence(right, bridge, let_env, shadowed);
            if r == "true" {
                return "true".to_string();
            }
            smt_or_many(&[&l, &r])
        }
        ConditionKind::Formerly { body, .. } | ConditionKind::Previous { body, .. } => {
            necessary_param_presence(body, bridge, let_env, shadowed)
        }
        ConditionKind::Since { right, .. } => {
            necessary_param_presence(right, bridge, let_env, shadowed)
        }
        ConditionKind::Exists { var, body } => {
            let Some(vname) = binder_slot_name(&var.slot) else {
                return "true".to_string();
            };
            let mut next = shadowed.clone();
            next.insert(vname.to_string());
            necessary_param_presence(body, bridge, let_env, &next)
        }
        ConditionKind::Not { .. }
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. }
        | ConditionKind::Refine { .. } => "true".to_string(),
    }
}

/// 执行 Tier-1 全域安全过近似编码（无 `EventUniverse` 时双侧保守分离 `vis_group`）。
pub fn encode_tier1_over_approx(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) {
    encode_tier1_over_approx_with_universe(sides, None, schedule, config, em);
}

/// 执行带 `EventUniverse` 校验的 Tier-1 全域安全过近似编码：仅当 `ColdStart` 且双侧事件签名、
/// 必填字段、字段 sort、实体枚举成员、无 `dynamic_any_fields` 及叶引用请求字段模式完全一致时
/// 才合并双侧 `vis_group = 0`；传入 `universe = None` 时双侧始终使用独立 `vis_group`。
pub fn encode_tier1_over_approx_with_universe(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    universe: Option<&EventUniverse>,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) {
    let mut cx = Tier1Cx::new(em, config);
    let share_vis = sides.len() == 2
        && schedule == DeploymentSchedule::ColdStart
        && same_visibility_semantics(sides[0].0, sides[1].0, universe);

    for (side_idx, &(bundle, bridge)) in sides.iter().enumerate() {
        let vis_group = if share_vis { 0 } else { side_idx };
        let empty_let = BTreeMap::new();
        for leaf in bundle.executable_leaves() {
            let Some(leaf_smt) = bridge.leaf_smt.get(&leaf.id) else {
                continue;
            };
            let expr = cx.encode_cond(
                &leaf.condition,
                vis_group,
                leaf.relativized,
                bridge,
                &empty_let,
            );
            cx.em.assert(format!("(= {leaf_smt} {expr})"));
        }
    }
    cx.emit_monotonicity_lemmas();
}

fn same_visibility_semantics(
    a: &CompiledDogwoodBundle,
    b: &CompiledDogwoodBundle,
    universe: Option<&EventUniverse>,
) -> bool {
    let Some(univ) = universe else {
        return false;
    };
    if a.engine_mode() != b.engine_mode() {
        return false;
    }
    if a.lowered().partition_keys() != b.lowered().partition_keys() {
        return false;
    }
    if univ.side_partition_keys.len() < 2
        || univ.side_partition_keys[0] != univ.side_partition_keys[1]
    {
        return false;
    }
    if univ.side_unlogged_isolation.iter().take(2).any(|&u| u) {
        return false;
    }
    let sigs_a: Vec<_> = a.lowered().event_signatures().collect();
    let sigs_b: Vec<_> = b.lowered().event_signatures().collect();
    if sigs_a != sigs_b || univ.signatures.len() != sigs_a.len() {
        return false;
    }
    let empty_enums = BTreeMap::new();
    let enums0 = univ.side_enum_entities.get(&0).unwrap_or(&empty_enums);
    let enums1 = univ.side_enum_entities.get(&1).unwrap_or(&empty_enums);
    if !enum_maps_equal(enums0, enums1) {
        return false;
    }
    let empty_req = BTreeSet::new();
    let empty_sorts = BTreeMap::new();
    for sig in &univ.signatures {
        if sig.side_valid.len() < 2 || !sig.side_valid[0] || !sig.side_valid[1] {
            return false;
        }
        if !sig.dynamic_any_fields.is_empty() {
            return false;
        }
        if sig_pins_canonical(sig, 0) != sig_pins_canonical(sig, 1) {
            return false;
        }
        let req0 = sig.side_required_fields.get(&0).unwrap_or(&empty_req);
        let req1 = sig.side_required_fields.get(&1).unwrap_or(&empty_req);
        if req0 != req1 {
            return false;
        }
        let sorts0 = sig.side_field_sorts.get(&0).unwrap_or(&empty_sorts);
        let sorts1 = sig.side_field_sorts.get(&1).unwrap_or(&empty_sorts);
        if !side_field_sorts_equal(sorts0, sorts1) {
            return false;
        }
    }
    same_referenced_request_schemas(a, b, univ)
}

fn sig_pins_canonical(
    sig: &EventSigInfo,
    side_idx: usize,
) -> BTreeSet<(Vec<String>, bool, Vec<String>)> {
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

#[derive(Debug, PartialEq, Eq)]
enum AttrPathSchema {
    Missing,
    Resolved {
        ty: ValType,
        step_required: Vec<bool>,
    },
    Indeterminate,
}

#[allow(clippy::too_many_arguments)]
fn action_request_paths_match(
    a: &CompiledDogwoodBundle,
    b: &CompiledDogwoodBundle,
    vs_a: &ValidatorSchema,
    vs_b: &ValidatorSchema,
    ns: &[String],
    act: &str,
    ctx_paths: &BTreeSet<Vec<String>>,
    scope_paths: &BTreeSet<Vec<String>>,
) -> bool {
    let (Some(aid_a), Some(aid_b)) = (
        find_validator_action(vs_a, ns, act),
        find_validator_action(vs_b, ns, act),
    ) else {
        return false;
    };
    let has_any_provider = a.lowered().provider_fields().next().is_some()
        || b.lowered().provider_fields().next().is_some();
    for path in ctx_paths {
        let Some(head) = path.first() else {
            return false;
        };
        let is_provider_ref = (head == "providers" && path.len() == 1 && has_any_provider)
            || a.lowered().provider_fields().any(|pf| {
                pf.id == *head
                    || (head == "providers" && path.get(1).is_some_and(|sub| pf.id == *sub))
            })
            || b.lowered().provider_fields().any(|pf| {
                pf.id == *head
                    || (head == "providers" && path.get(1).is_some_and(|sub| pf.id == *sub))
            });
        if is_provider_ref {
            return false;
        }
        let sa = resolve_action_context_path(vs_a, aid_a, path);
        let sb = resolve_action_context_path(vs_b, aid_b, path);
        if matches!(sa, AttrPathSchema::Indeterminate) || sa != sb {
            return false;
        }
    }
    for path in scope_paths {
        let Some((root, tail)) = path.split_first() else {
            return false;
        };
        match root.as_str() {
            "principal" => {
                if !tail.is_empty() {
                    let etys: BTreeSet<String> = aid_a
                        .applies_to_principals()
                        .chain(aid_b.applies_to_principals())
                        .map(ToString::to_string)
                        .collect();
                    if etys.is_empty() {
                        return false;
                    }
                    for ety in &etys {
                        let sa = resolve_entity_attr_path(vs_a, ety, tail);
                        let sb = resolve_entity_attr_path(vs_b, ety, tail);
                        if matches!(sa, AttrPathSchema::Indeterminate) || sa != sb {
                            return false;
                        }
                    }
                }
            }
            "resource" => {
                if !tail.is_empty() {
                    let etys: BTreeSet<String> = aid_a
                        .applies_to_resources()
                        .chain(aid_b.applies_to_resources())
                        .map(ToString::to_string)
                        .collect();
                    if etys.is_empty() {
                        return false;
                    }
                    for ety in &etys {
                        let sa = resolve_entity_attr_path(vs_a, ety, tail);
                        let sb = resolve_entity_attr_path(vs_b, ety, tail);
                        if matches!(sa, AttrPathSchema::Indeterminate) || sa != sb {
                            return false;
                        }
                    }
                }
            }
            "action" => {
                if !tail.is_empty() {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn same_referenced_request_schemas(
    a: &CompiledDogwoodBundle,
    b: &CompiledDogwoodBundle,
    univ: &EventUniverse,
) -> bool {
    type ActionKey = (Vec<String>, String);
    type PathPair = (BTreeSet<Vec<String>>, BTreeSet<Vec<String>>);

    let mut leaf_ctx_paths = BTreeSet::new();
    let mut leaf_scope_paths = BTreeSet::new();
    let mut pin_paths_by_action: BTreeMap<ActionKey, PathPair> = BTreeMap::new();
    for bundle in [a, b] {
        for leaf in bundle.executable_leaves() {
            if !collect_cond_request_refs(
                &leaf.condition,
                &mut leaf_ctx_paths,
                &mut leaf_scope_paths,
            ) {
                return false;
            }
        }
        for sig in bundle.lowered().event_signatures() {
            let mut pins = sig.pins().peekable();
            if pins.peek().is_none() {
                continue;
            }
            let entry = pin_paths_by_action
                .entry((sig.namespace().to_vec(), sig.action().to_string()))
                .or_default();
            for pin in pins {
                match pin.root() {
                    EventPinRoot::Context => {
                        entry.0.insert(pin.target_path().to_vec());
                    }
                    EventPinRoot::Scope => {
                        entry.1.insert(pin.target_path().to_vec());
                    }
                }
            }
        }
    }
    if leaf_ctx_paths.is_empty() && leaf_scope_paths.is_empty() && pin_paths_by_action.is_empty() {
        return true;
    }

    let vs_a: &ValidatorSchema = a.augmented_schema().as_ref();
    let vs_b: &ValidatorSchema = b.augmented_schema().as_ref();
    if !leaf_ctx_paths.is_empty() || !leaf_scope_paths.is_empty() {
        let mut target_actions: BTreeSet<ActionKey> = BTreeSet::new();
        if !univ.current_decision_sigs.is_empty() {
            for &sig_id in &univ.current_decision_sigs {
                let Some(sig) = univ.signatures.get(sig_id) else {
                    return false;
                };
                target_actions.insert((sig.namespace.clone(), sig.action.clone()));
            }
        } else {
            for vs in [vs_a, vs_b] {
                for aid in vs.action_ids() {
                    let uid = aid.name();
                    let ns: Vec<String> = uid
                        .entity_type()
                        .to_string()
                        .split("::")
                        .map(str::to_string)
                        .collect();
                    target_actions.insert((ns, AsRef::<str>::as_ref(uid.eid()).to_string()));
                }
            }
        }
        if target_actions.is_empty() {
            return false;
        }
        for (ns, act) in &target_actions {
            if !action_request_paths_match(
                a,
                b,
                vs_a,
                vs_b,
                ns,
                act,
                &leaf_ctx_paths,
                &leaf_scope_paths,
            ) {
                return false;
            }
        }
    }

    // Check each historical/decision signature's pin target paths against its own action schema.
    for ((ns, act), (pin_ctx, pin_scope)) in &pin_paths_by_action {
        if !action_request_paths_match(a, b, vs_a, vs_b, ns, act, pin_ctx, pin_scope) {
            return false;
        }
    }
    true
}

fn collect_cond_request_refs(
    cond: &Condition,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> bool {
    match &cond.kind {
        ConditionKind::And { left, right }
        | ConditionKind::Or { left, right }
        | ConditionKind::Since { left, right, .. } => {
            collect_cond_request_refs(left, ctx_paths, scope_paths)
                && collect_cond_request_refs(right, ctx_paths, scope_paths)
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. }
        | ConditionKind::Exists { body: inner, .. } => {
            collect_cond_request_refs(inner, ctx_paths, scope_paths)
        }
        ConditionKind::Predicate(p) => p
            .args
            .iter()
            .all(|a| collect_term_request_refs(&a.value, ctx_paths, scope_paths)),
        ConditionKind::Comparison { left, right, .. } => {
            collect_term_request_refs(left, ctx_paths, scope_paths)
                && collect_term_request_refs(right, ctx_paths, scope_paths)
        }
        ConditionKind::Refine { base, fields, .. } => {
            collect_cond_request_refs(base, ctx_paths, scope_paths)
                && fields
                    .iter()
                    .all(|a| collect_term_request_refs(&a.value, ctx_paths, scope_paths))
        }
        ConditionKind::Tp { .. } => true,
        ConditionKind::Call(_) | ConditionKind::SigilRef { .. } => false,
    }
}

fn collect_term_request_refs(
    term: &TemporalTerm,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) -> bool {
    match term {
        TemporalTerm::ContextField(p) => {
            ctx_paths.insert(p.clone());
            true
        }
        TemporalTerm::ScopeField(p) => {
            scope_paths.insert(p.clone());
            true
        }
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                collect_cond_request_refs(body, ctx_paths, scope_paths)
            }
            AggExprKind::Call(_) => false,
        },
        TemporalTerm::Arith { left, right, .. } => {
            collect_term_request_refs(left, ctx_paths, scope_paths)
                && collect_term_request_refs(right, ctx_paths, scope_paths)
        }
        TemporalTerm::Array(items) => items
            .iter()
            .all(|i| collect_term_request_refs(i, ctx_paths, scope_paths)),
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::Var(_)
        | TemporalTerm::Wildcard => true,
        TemporalTerm::ParamRef(_) | TemporalTerm::BinderRef(_) => false,
    }
}

fn find_validator_action<'a>(
    vs: &'a ValidatorSchema,
    ns: &[String],
    action: &str,
) -> Option<&'a ValidatorActionId> {
    vs.action_ids().find(|aid| {
        let uid = aid.name();
        let ety_str = uid.entity_type().to_string();
        let parts: Vec<&str> = ety_str.split("::").collect();
        let ns_match =
            parts.len() == ns.len() && parts.iter().zip(ns.iter()).all(|(a, b)| *a == b.as_str());
        ns_match && AsRef::<str>::as_ref(uid.eid()) == action
    })
}

fn resolve_action_context_path(
    vs: &ValidatorSchema,
    aid: &ValidatorActionId,
    path: &[String],
) -> AttrPathSchema {
    match aid.context_type() {
        Some(ValType::Record { attrs, .. }) => resolve_attr_path(vs, attrs, path),
        Some(_) => AttrPathSchema::Indeterminate,
        None => AttrPathSchema::Missing,
    }
}

fn resolve_entity_attr_path(
    vs: &ValidatorSchema,
    ety_name: &str,
    path: &[String],
) -> AttrPathSchema {
    let Some(ve) = vs.entity_types().find(|e| e.name().to_string() == ety_name) else {
        return AttrPathSchema::Missing;
    };
    resolve_attr_path(vs, ve.attributes(), path)
}

fn resolve_attr_path<'a>(
    vs: &'a ValidatorSchema,
    mut attrs: &'a Attributes,
    path: &[String],
) -> AttrPathSchema {
    let Some((last, init)) = path.split_last() else {
        return AttrPathSchema::Indeterminate;
    };
    let mut step_required = Vec::with_capacity(path.len());
    for seg in init {
        let Some(attr) = attrs.get_attr(seg) else {
            return AttrPathSchema::Missing;
        };
        step_required.push(attr.is_required());
        match attr.attr_type.as_ref() {
            ValType::Record { attrs: inner, .. } => attrs = inner,
            ValType::Entity(EntityKind::Entity(lub)) => {
                let Some(ety) = lub.get_single_entity() else {
                    return AttrPathSchema::Indeterminate;
                };
                let Some(ve) = vs.get_entity_type(ety) else {
                    return AttrPathSchema::Missing;
                };
                attrs = ve.attributes();
            }
            _ => return AttrPathSchema::Indeterminate,
        }
    }
    let Some(attr) = attrs.get_attr(last) else {
        return AttrPathSchema::Missing;
    };
    step_required.push(attr.is_required());
    AttrPathSchema::Resolved {
        ty: attr.attr_type.as_ref().clone(),
        step_required,
    }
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

/// Computes `min(max_phys + 1, i64::MAX)` for a verified single-`Timepoint` count
/// (at most `max_phys` history events plus the terminal decision event).
fn single_timepoint_count_upper_bound(max_phys: u64) -> u128 {
    u128::from(max_phys).saturating_add(1).min(i64::MAX as u128)
}

/// Injective length-prefixed encoding of an arbitrary UTF-8 string (`<byte_len>:<raw>`).
#[inline]
fn lp_str(s: &str) -> String {
    format!("{}:{s}", s.len())
}

/// Injective length-prefixed encoding of a sequence (`[<count>;<len>:<item>...]`).
fn lp_seq<S: AsRef<str>>(items: &[S]) -> String {
    let mut out = format!("[{}", items.len());
    for item in items {
        let s = item.as_ref();
        out.push(';');
        out.push_str(&s.len().to_string());
        out.push(':');
        out.push_str(s);
    }
    out.push(']');
    out
}

fn lp_binder_slot(slot: &BinderSlot) -> String {
    match slot {
        BinderSlot::Name(n) => format!("bn({})", lp_str(n)),
        BinderSlot::ParamRef(p) => format!("bp({})", lp_str(p)),
        BinderSlot::BinderRef(b) => format!("bb({})", lp_str(b)),
    }
}

fn lp_temporal_type(ty: &TemporalType) -> String {
    match ty {
        TemporalType::Timepoint => "ty(tp)".to_string(),
        TemporalType::Named(path) => format!("ty(named,{})", lp_seq(path)),
    }
}

fn lp_within(within: &WithinSpec) -> String {
    match within {
        WithinSpec::Concrete(iv) => match concrete_window_u64(within) {
            Some(secs) => format!("ws({secs})"),
            None => format!("wraw({},{})", iv.amount, lp_str(iv.unit.token())),
        },
        WithinSpec::ParamRef(p) => format!("wp({})", lp_str(p)),
    }
}

pub(crate) fn canonical_symval_key(sv: &SymVal) -> String {
    let payload_s = match &sv.payload {
        SymPayload::Bool(s) => format!("B({})", lp_str(s)),
        SymPayload::Int { smt, .. } => format!("I({})", lp_str(smt)),
        SymPayload::Decimal(s) => format!("D({})", lp_str(s)),
        SymPayload::String(s) => format!("S({})", lp_str(s)),
        SymPayload::Entity { ty, eid } => format!("E({},{})", lp_str(ty), lp_str(eid)),
        SymPayload::Record(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("({},{})", lp_str(k), lp_str(&canonical_symval_key(v))))
                .collect();
            format!("R({})", lp_seq(&parts))
        }
        SymPayload::SmtSet {
            smt,
            elem_sort,
            elem_ty,
        } => format!(
            "SS({},{},{})",
            lp_str(elem_sort),
            lp_str(&format!("{elem_ty:?}")),
            lp_str(smt)
        ),
        SymPayload::FiniteSet(items) => {
            let parts: Vec<String> = items.iter().map(canonical_symval_key).collect();
            format!("FS({})", lp_seq(&parts))
        }
        SymPayload::Unsupported(r) => format!("U({})", lp_str(r)),
        SymPayload::Absent => "A".to_string(),
    };
    format!("sv({},{})", lp_str(&sv.pres), lp_str(&payload_s))
}

#[derive(Clone, Copy)]
enum LetEnvRef<'a> {
    SymVals(&'a BTreeMap<String, SymVal>),
    ExprKeys(&'a BTreeMap<String, String>),
}

pub(crate) fn canonical_cond_key(
    cond: &Condition,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    canonical_cond_key_with_env(cond, LetEnvRef::SymVals(let_env), shadowed)
}

pub(crate) fn canonical_cond_key_with_let_exprs(
    cond: &Condition,
    let_expr_keys: &BTreeMap<String, String>,
    shadowed: &BTreeSet<String>,
) -> String {
    canonical_cond_key_with_env(cond, LetEnvRef::ExprKeys(let_expr_keys), shadowed)
}

pub(crate) fn canonical_term_key_with_let_exprs(
    term: &TemporalTerm,
    let_expr_keys: &BTreeMap<String, String>,
    shadowed: &BTreeSet<String>,
) -> String {
    canonical_term_key_with_env(term, LetEnvRef::ExprKeys(let_expr_keys), shadowed)
}

pub(crate) fn canonical_sum_feature_key(
    window_secs: u64,
    bound_name: &str,
    tp_name: &str,
    inner: &Condition,
    let_expr_keys: &BTreeMap<String, String>,
) -> String {
    let shadowed = BTreeSet::from([tp_name.to_string(), bound_name.to_string()]);
    format!(
        "S|{window_secs}|{}:{bound_name}|{}",
        bound_name.len(),
        canonical_cond_key_with_let_exprs(inner, let_expr_keys, &shadowed)
    )
}

fn canonical_cond_key_with_env(
    cond: &Condition,
    let_env: LetEnvRef<'_>,
    shadowed: &BTreeSet<String>,
) -> String {
    match &cond.kind {
        ConditionKind::And { left, right } => format!(
            "and({},{})",
            lp_str(&canonical_cond_key_with_env(left, let_env, shadowed)),
            lp_str(&canonical_cond_key_with_env(right, let_env, shadowed))
        ),
        ConditionKind::Or { left, right } => format!(
            "or({},{})",
            lp_str(&canonical_cond_key_with_env(left, let_env, shadowed)),
            lp_str(&canonical_cond_key_with_env(right, let_env, shadowed))
        ),
        ConditionKind::Not { inner } => {
            format!(
                "not({})",
                lp_str(&canonical_cond_key_with_env(inner, let_env, shadowed))
            )
        }
        ConditionKind::Formerly { within, body } => format!(
            "f({},{})",
            lp_within(within),
            lp_str(&canonical_cond_key_with_env(body, let_env, shadowed))
        ),
        ConditionKind::Previous { within, body } => format!(
            "p({},{})",
            lp_within(within),
            lp_str(&canonical_cond_key_with_env(body, let_env, shadowed))
        ),
        ConditionKind::Since {
            left,
            within,
            right,
        } => format!(
            "s({},{},{})",
            lp_within(within),
            lp_str(&canonical_cond_key_with_env(left, let_env, shadowed)),
            lp_str(&canonical_cond_key_with_env(right, let_env, shadowed))
        ),
        ConditionKind::Predicate(p) => canonical_pred_key_with_env(p, let_env, shadowed),
        ConditionKind::Comparison { op, left, right } => format!(
            "cmp({op:?},{},{})",
            lp_str(&canonical_term_key_with_env(left, let_env, shadowed)),
            lp_str(&canonical_term_key_with_env(right, let_env, shadowed))
        ),
        ConditionKind::Exists { var, body } => {
            let mut next_shadow = shadowed.clone();
            if let Some(name) = binder_slot_name(&var.slot) {
                next_shadow.insert(name.to_string());
            }
            format!(
                "exists({},{},{})",
                lp_binder_slot(&var.slot),
                lp_temporal_type(&var.ty),
                lp_str(&canonical_cond_key_with_env(body, let_env, &next_shadow))
            )
        }
        ConditionKind::Tp { var } => format!("tp({})", lp_binder_slot(var)),
        ConditionKind::Call(c) => format!(
            "call({},{})",
            lp_str(&c.name),
            lp_str(&format!("{:?}", c.args))
        ),
        ConditionKind::SigilRef { sigil, name } => {
            format!("sigil({},{})", lp_str(&format!("{sigil:?}")), lp_str(name))
        }
        ConditionKind::Refine { base, fields, .. } => {
            let f_enc: Vec<String> = fields
                .iter()
                .map(|a| {
                    format!(
                        "arg({},{})",
                        lp_seq(&a.field_path()),
                        lp_str(&canonical_term_key_with_env(&a.value, let_env, shadowed))
                    )
                })
                .collect();
            format!(
                "refine({},{})",
                lp_str(&canonical_cond_key_with_env(base, let_env, shadowed)),
                lp_seq(&f_enc)
            )
        }
    }
}

#[cfg(test)]
fn canonical_pred_key(
    p: &Predicate,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    canonical_pred_key_with_env(p, LetEnvRef::SymVals(let_env), shadowed)
}

fn canonical_pred_key_with_env(
    p: &Predicate,
    let_env: LetEnvRef<'_>,
    shadowed: &BTreeSet<String>,
) -> String {
    let mut args: Vec<String> = p
        .args
        .iter()
        .map(|a| {
            format!(
                "arg({},{})",
                lp_seq(&a.field_path()),
                lp_str(&canonical_term_key_with_env(&a.value, let_env, shadowed))
            )
        })
        .collect();
    args.sort();
    format!(
        "pred({},{},{},{})",
        lp_seq(&p.namespace),
        lp_str(&p.action),
        lp_str(&p.kind),
        lp_seq(&args)
    )
}

#[cfg(test)]
fn canonical_term_key(
    term: &TemporalTerm,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    canonical_term_key_with_env(term, LetEnvRef::SymVals(let_env), shadowed)
}

fn canonical_term_key_with_env(
    term: &TemporalTerm,
    let_env: LetEnvRef<'_>,
    shadowed: &BTreeSet<String>,
) -> String {
    match term {
        TemporalTerm::Agg(agg) => {
            format!(
                "agg({})",
                lp_str(&canonical_agg_key_with_env(agg, let_env, shadowed))
            )
        }
        TemporalTerm::Arith { op, left, right } => format!(
            "arith({},{},{})",
            lp_str(op.token()),
            lp_str(&canonical_term_key_with_env(left, let_env, shadowed)),
            lp_str(&canonical_term_key_with_env(right, let_env, shadowed))
        ),
        TemporalTerm::ContextField(p) => format!("ctx({})", lp_seq(p)),
        TemporalTerm::ScopeField(p) => format!("scope({})", lp_seq(p)),
        TemporalTerm::Entity { ty, id } => format!("ent({},{})", lp_str(ty), lp_str(id)),
        TemporalTerm::Integer(n) => format!("int({n})"),
        TemporalTerm::Decimal(d) => format!("dec({})", lp_str(d)),
        TemporalTerm::String(s) => format!("str({})", lp_str(s)),
        TemporalTerm::Bool(b) => format!("bool({b})"),
        TemporalTerm::Var(v) => {
            if !shadowed.contains(v) {
                match let_env {
                    LetEnvRef::SymVals(map) => {
                        if let Some(sv) = map.get(v) {
                            return format!(
                                "let({},{})",
                                lp_str(v),
                                lp_str(&canonical_symval_key(sv))
                            );
                        }
                    }
                    LetEnvRef::ExprKeys(map) => {
                        if let Some(expr_key) = map.get(v) {
                            return format!("letexpr({},{})", lp_str(v), lp_str(expr_key));
                        }
                    }
                }
            }
            format!("var({})", lp_str(v))
        }
        TemporalTerm::Array(items) => {
            let parts: Vec<String> = items
                .iter()
                .map(|i| canonical_term_key_with_env(i, let_env, shadowed))
                .collect();
            format!("arr({})", lp_seq(&parts))
        }
        TemporalTerm::Wildcard => "wildcard".to_string(),
        TemporalTerm::ParamRef(p) => format!("param({})", lp_str(p)),
        TemporalTerm::BinderRef(b) => format!("bref({})", lp_str(b)),
    }
}

pub(crate) fn canonical_agg_key(
    agg: &AggExpr,
    let_env: &BTreeMap<String, SymVal>,
    shadowed: &BTreeSet<String>,
) -> String {
    canonical_agg_key_with_env(agg, LetEnvRef::SymVals(let_env), shadowed)
}

fn canonical_agg_key_with_env(
    agg: &AggExpr,
    let_env: LetEnvRef<'_>,
    shadowed: &BTreeSet<String>,
) -> String {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            let mut next_shadow = shadowed.clone();
            let vs: Vec<String> = for_vars
                .iter()
                .map(|v| {
                    if let Some(name) = binder_slot_name(&v.slot) {
                        next_shadow.insert(name.to_string());
                    }
                    format!("({},{})", lp_binder_slot(&v.slot), lp_temporal_type(&v.ty))
                })
                .collect();
            format!(
                "cnt({},{})",
                lp_seq(&vs),
                lp_str(&canonical_cond_key_with_env(body, let_env, &next_shadow))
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
                    if let Some(name) = binder_slot_name(&v.slot) {
                        next_shadow.insert(name.to_string());
                    }
                    format!("({},{})", lp_binder_slot(&v.slot), lp_temporal_type(&v.ty))
                })
                .collect();
            if let Some(bname) = binder_slot_name(bound_var) {
                next_shadow.insert(bname.to_string());
            }
            format!(
                "sum({},{},{})",
                lp_binder_slot(bound_var),
                lp_seq(&vs),
                lp_str(&canonical_cond_key_with_env(body, let_env, &next_shadow))
            )
        }
        AggExprKind::Call(c) => format!(
            "call({},{})",
            lp_str(&c.name),
            lp_str(&format!("{:?}", c.args))
        ),
    }
}

/// 辅助函数：收集单个叶涉及的所有窗口（供测试或诊断）。
#[allow(dead_code)]
pub(crate) fn leaf_windows_count(leaf: &ExecutableTemporalLeaf) -> usize {
    let mut stats = crate::tier::FlatFragmentStats::default();
    let _ = crate::tier::analyze_flat_condition(&leaf.condition, &mut stats);
    stats.windows.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use dogwood_language::temporal_ast::NamedArg;

    #[test]
    fn canonical_keys_are_injective_against_delimiter_collisions() -> std::result::Result<(), String>
    {
        let env = BTreeMap::new();
        let sh = BTreeSet::new();
        let base = dogwood_language::temporal_ast::parse_condition(
            r#"Owl::Action::"Transfer"::request{}"#,
        )
        .map_err(|e| e.to_string())?;
        let sp = base.span;
        let p_one = Predicate {
            span: sp,
            namespace: vec!["A".into()],
            action: "B".into(),
            kind: "request".into(),
            args: vec![NamedArg {
                name: "x".into(),
                value: TemporalTerm::String("a,y=str:b".into()),
            }],
        };
        let p_two = Predicate {
            span: sp,
            namespace: vec!["A".into()],
            action: "B".into(),
            kind: "request".into(),
            args: vec![
                NamedArg {
                    name: "x".into(),
                    value: TemporalTerm::String("a".into()),
                },
                NamedArg {
                    name: "y".into(),
                    value: TemporalTerm::String("b".into()),
                },
            ],
        };
        assert_ne!(
            canonical_pred_key(&p_one, &env, &sh),
            canonical_pred_key(&p_two, &env, &sh)
        );

        let p_ns1 = Predicate {
            span: sp,
            namespace: vec!["A::B".into()],
            action: "C".into(),
            kind: "req".into(),
            args: Vec::new(),
        };
        let p_ns2 = Predicate {
            span: sp,
            namespace: vec!["A".into(), "B".into()],
            action: "C".into(),
            kind: "req".into(),
            args: Vec::new(),
        };
        assert_ne!(
            canonical_pred_key(&p_ns1, &env, &sh),
            canonical_pred_key(&p_ns2, &env, &sh)
        );

        assert_ne!(
            canonical_term_key(&TemporalTerm::ContextField(vec!["a.b".into()]), &env, &sh),
            canonical_term_key(
                &TemporalTerm::ContextField(vec!["a".into(), "b".into()]),
                &env,
                &sh
            )
        );
        assert_ne!(
            canonical_term_key(&TemporalTerm::ScopeField(vec!["a.b".into()]), &env, &sh),
            canonical_term_key(
                &TemporalTerm::ScopeField(vec!["a".into(), "b".into()]),
                &env,
                &sh
            )
        );
        assert_ne!(
            canonical_term_key(
                &TemporalTerm::Entity {
                    ty: "A::B".into(),
                    id: "C".into(),
                },
                &env,
                &sh
            ),
            canonical_term_key(
                &TemporalTerm::Entity {
                    ty: "A".into(),
                    id: "B::C".into(),
                },
                &env,
                &sh
            )
        );
        assert_ne!(
            canonical_term_key(&TemporalTerm::Decimal("1.0".into()), &env, &sh),
            canonical_term_key(&TemporalTerm::Decimal("1.00".into()), &env, &sh)
        );
        Ok(())
    }

    #[test]
    fn p0_1_let_expr_canonical_keys_never_collide_with_literal_strings()
    -> std::result::Result<(), String> {
        let empty = BTreeMap::new();
        let sh = BTreeSet::new();
        let int1_key = canonical_term_key_with_let_exprs(&TemporalTerm::Integer(1), &empty, &sh);
        let int2_key = canonical_term_key_with_let_exprs(&TemporalTerm::Integer(2), &empty, &sh);
        let str_letval_key = canonical_term_key_with_let_exprs(
            &TemporalTerm::String("(let-val 1)".into()),
            &empty,
            &sh,
        );

        let let_int1 = BTreeMap::from([("x".to_string(), int1_key.clone())]);
        let let_int2 = BTreeMap::from([("x".to_string(), int2_key)]);
        let let_str_letval = BTreeMap::from([("x".to_string(), str_letval_key)]);

        let var_x = TemporalTerm::Var("x".into());
        let k_var_int1 = canonical_term_key_with_let_exprs(&var_x, &let_int1, &sh);
        let k_var_int2 = canonical_term_key_with_let_exprs(&var_x, &let_int2, &sh);
        let k_var_str_letval = canonical_term_key_with_let_exprs(&var_x, &let_str_letval, &sh);
        let k_lit_letval = canonical_term_key_with_let_exprs(
            &TemporalTerm::String("(let-val 1)".into()),
            &empty,
            &sh,
        );
        let k_lit_raw_int1 =
            canonical_term_key_with_let_exprs(&TemporalTerm::String(int1_key), &empty, &sh);
        let k_lit_raw_letexpr = canonical_term_key_with_let_exprs(
            &TemporalTerm::String(k_var_int1.clone()),
            &empty,
            &sh,
        );
        let k_shadowed = canonical_term_key_with_let_exprs(
            &var_x,
            &let_int1,
            &BTreeSet::from(["x".to_string()]),
        );

        assert_ne!(k_var_int1, k_var_int2);
        assert_ne!(k_var_int1, k_var_str_letval);
        assert_ne!(k_var_int1, k_lit_letval);
        assert_ne!(k_var_int1, k_lit_raw_int1);
        assert_ne!(k_var_int1, k_lit_raw_letexpr);
        assert_ne!(k_var_int1, k_shadowed);

        let wrapped_sum = dogwood_language::temporal_ast::parse_condition(
            r#"exists (x: Long). (exists (v: Long). (Owl::Action::"Notice"::request{ input.tag: x, input.amt: v }))"#,
        )
        .map_err(|e| e.to_string())?;
        let sum_inner = match &wrapped_sum.kind {
            ConditionKind::Exists { body, .. } => match &body.kind {
                ConditionKind::Exists { body: inner, .. } => inner.as_ref(),
                _ => return Err("expected nested Exists".to_string()),
            },
            _ => return Err("expected outer Exists".to_string()),
        };
        assert_ne!(
            canonical_sum_feature_key(3600, "v", "t", sum_inner, &let_int1),
            canonical_sum_feature_key(3600, "v", "t", sum_inner, &let_int2),
        );
        // Shadowing `v` by the sum binder ignores outer `let v = ...`.
        let outer_v1 = BTreeMap::from([("v".to_string(), "int(1)".to_string())]);
        let outer_v2 = BTreeMap::from([("v".to_string(), "int(2)".to_string())]);
        let wrapped_shadow = dogwood_language::temporal_ast::parse_condition(
            r#"exists (v: Long). (Owl::Action::"Notice"::request{ input.amt: v })"#,
        )
        .map_err(|e| e.to_string())?;
        let sum_shadow = match &wrapped_shadow.kind {
            ConditionKind::Exists { body, .. } => body.as_ref(),
            _ => return Err("expected Exists".to_string()),
        };
        assert_eq!(
            canonical_sum_feature_key(3600, "v", "t", sum_shadow, &outer_v1),
            canonical_sum_feature_key(3600, "v", "t", sum_shadow, &outer_v2),
        );
        Ok(())
    }

    #[test]
    fn s7_single_timepoint_bound_and_general_count_fallback_uses_i64_max()
    -> std::result::Result<(), String> {
        use crate::encoder::CedarAnchorPlan;
        use crate::sexpr::CedarScriptIndex;
        use dogwood_language::temporal_ast::{Interval, TimeUnit, TypedBinder};

        assert_eq!(single_timepoint_count_upper_bound(0), 1);
        assert_eq!(single_timepoint_count_upper_bound(1), 2);
        assert_eq!(single_timepoint_count_upper_bound(3), 4);
        assert_eq!(
            single_timepoint_count_upper_bound((1u64 << 62) - 1),
            1u128 << 62
        );
        assert_eq!(
            single_timepoint_count_upper_bound(u64::MAX),
            i64::MAX as u128
        );

        let base = dogwood_language::temporal_ast::parse_condition(
            r#"Owl::Action::"Transfer"::request{}"#,
        )
        .map_err(|e| e.to_string())?;
        let sp = base.span;
        let w_1h = WithinSpec::Concrete(Interval {
            amount: 3600,
            unit: TimeUnit::Seconds,
        });
        let mk_pred_var = |v: &str| Condition {
            span: sp,
            kind: ConditionKind::Formerly {
                within: w_1h.clone(),
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Predicate(Predicate {
                        span: sp,
                        namespace: vec!["Owl".into(), "Action".into()],
                        action: "Transfer".into(),
                        kind: "request".into(),
                        args: vec![NamedArg {
                            name: "input.amount".into(),
                            value: TemporalTerm::Var(v.into()),
                        }],
                    }),
                }),
            },
        };
        let sum_eq = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: TemporalTerm::Var("x".into()),
                right: TemporalTerm::Arith {
                    op: ArithOp::Add,
                    left: Box::new(TemporalTerm::Var("a".into())),
                    right: Box::new(TemporalTerm::Var("b".into())),
                },
            },
        };
        let exists_body = Condition {
            span: sp,
            kind: ConditionKind::Exists {
                var: TypedBinder {
                    slot: BinderSlot::Name("a".into()),
                    ty: TemporalType::Named(vec!["Long".into()]),
                },
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Exists {
                        var: TypedBinder {
                            slot: BinderSlot::Name("b".into()),
                            ty: TemporalType::Named(vec!["Long".into()]),
                        },
                        body: Box::new(Condition {
                            span: sp,
                            kind: ConditionKind::And {
                                left: Box::new(Condition {
                                    span: sp,
                                    kind: ConditionKind::And {
                                        left: Box::new(mk_pred_var("a")),
                                        right: Box::new(mk_pred_var("b")),
                                    },
                                }),
                                right: Box::new(sum_eq),
                            },
                        }),
                    },
                }),
            },
        };
        let pairwise_count = AggExpr {
            span: sp,
            kind: AggExprKind::Count {
                for_vars: vec![TypedBinder {
                    slot: BinderSlot::Name("x".into()),
                    ty: TemporalType::Named(vec!["Long".into()]),
                }],
                body: Box::new(exists_body),
            },
        };
        let pairwise_cmp = Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Ge,
                left: TemporalTerm::Agg(Box::new(pairwise_count)),
                right: TemporalTerm::Integer(3),
            },
        };

        // General `Count` with `max_phys_history = 1` must cap only at `i64::MAX`, not `2`.
        let mut cfg_small = AnalysisConfig::default();
        cfg_small.tier2.max_phys_history = 1;
        let mut em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        {
            let mut cx = Tier1Cx::new(&mut em, &cfg_small);
            let _ = cx.encode_cond(&pairwise_cmp, 0, false, &bridge, &BTreeMap::new());
        }
        assert!(
            em.lines
                .iter()
                .any(|l| l.ends_with(&format!(" {I64_MAX_STR}))")))
        );
        assert!(!em.lines.iter().any(|l| l.ends_with(" 2))")));

        // Default `max_phys_history = (1 << 62) - 1` must also cap general `Count` at `i64::MAX`.
        let cfg_def = AnalysisConfig::default();
        let mut em_def = SmtEmitter::new(0);
        {
            let mut cx = Tier1Cx::new(&mut em_def, &cfg_def);
            let _ = cx.encode_cond(&pairwise_cmp, 0, false, &bridge, &BTreeMap::new());
        }
        assert!(
            em_def
                .lines
                .iter()
                .any(|l| l.ends_with(&format!(" {I64_MAX_STR}))")))
        );
        assert!(
            !em_def
                .lines
                .iter()
                .any(|l| l.ends_with(&format!(" {}))", 1u128 << 62)))
        );

        // Verified single-`Timepoint` count retains the tight `max_phys + 1` bound (`2`).
        let tp_count = AggExpr {
            span: sp,
            kind: AggExprKind::Count {
                for_vars: vec![TypedBinder {
                    slot: BinderSlot::Name("t".into()),
                    ty: TemporalType::Timepoint,
                }],
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Formerly {
                        within: w_1h,
                        body: Box::new(Condition {
                            span: sp,
                            kind: ConditionKind::And {
                                left: Box::new(base),
                                right: Box::new(Condition {
                                    span: sp,
                                    kind: ConditionKind::Tp {
                                        var: BinderSlot::Name("t".into()),
                                    },
                                }),
                            },
                        }),
                    },
                }),
            },
        };
        let mut em_tp = SmtEmitter::new(0);
        {
            let mut cx = Tier1Cx::new(&mut em_tp, &cfg_small);
            let _ = cx.encode_agg(&tp_count, 0, &bridge, &BTreeMap::new());
        }
        assert!(em_tp.lines.iter().any(|l| l.ends_with(" 2))")));
        Ok(())
    }

    #[test]
    fn s1_same_visibility_semantics_guards_requiredness_enums_dynamic_and_request_schemas()
    -> std::result::Result<(), String> {
        use crate::encoder::CedarAnchorPlan;
        use crate::sexpr::CedarScriptIndex;
        use dogwood_language::{PolicySchema, ServiceSchema};

        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .map_err(|e| e.to_string())?;
        let cfg = AnalysisConfig::default();
        let mk_bundle = |schema: &str,
                         policy: &str|
         -> std::result::Result<CompiledDogwoodBundle, String> {
            let ps = PolicySchema::from_cedarschema_str(schema).map_err(|e| e.to_string())?;
            CompiledDogwoodBundle::from_source(policy, &svc, &ps, &cfg).map_err(|e| e.to_string())
        };

        let schema_opt = r#"
            namespace Demo {
                entity Role enum ["admin", "ops"];
                entity Agent = { dept: String };
                entity Account;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { note?: String, flag?: Bool, dept?: String } },
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long }, system: { flag: Bool } },
                };
            }
        "#;
        let schema_req = schema_opt.replace("note?: String", "note: String");
        let schema_enum = schema_opt.replace(r#"["admin", "ops"]"#, r#"["admin"]"#);
        let schema_no_sys_flag = schema_opt.replace("system: { flag: Bool }", "system: {}");
        let schema_opt_dept = schema_opt.replace("dept: String", "dept?: String");

        let pol_basic = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#;
        let lhs = mk_bundle(schema_opt, pol_basic)?;
        let rhs_same = mk_bundle(schema_opt, pol_basic)?;
        let rhs_req = mk_bundle(&schema_req, pol_basic)?;
        let rhs_enum = mk_bundle(&schema_enum, pol_basic)?;

        let transfer_env = lhs
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .ok_or("missing Transfer env")?
            .env();
        let univ_same = EventUniverse::build(&[&lhs, &rhs_same], transfer_env);

        // `universe = None` must never equate sides.
        assert!(!same_visibility_semantics(&lhs, &rhs_same, None));
        assert!(same_visibility_semantics(&lhs, &rhs_same, Some(&univ_same)));

        // Optional vs required field on `Approve`.
        let univ_req = EventUniverse::build(&[&lhs, &rhs_req], transfer_env);
        assert!(!same_visibility_semantics(&lhs, &rhs_req, Some(&univ_req)));

        // Narrowed enum entity type on `rhs`.
        let univ_enum = EventUniverse::build(&[&lhs, &rhs_enum], transfer_env);
        assert!(!same_visibility_semantics(
            &lhs,
            &rhs_enum,
            Some(&univ_enum)
        ));

        // Non-empty `dynamic_any_fields` disables visibility merging.
        let mut univ_dyn = univ_same.clone();
        univ_dyn.signatures[0]
            .dynamic_any_fields
            .insert(vec!["extra".into()]);
        assert!(!same_visibility_semantics(&lhs, &rhs_same, Some(&univ_dyn)));

        // Referenced `context.system.flag` present on `lhs` only.
        let pol_ctx = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{ input.flag: context.system.flag } } };
        "#;
        let lhs_ctx = mk_bundle(schema_opt, pol_ctx)?;
        let rhs_no_ctx = mk_bundle(&schema_no_sys_flag, pol_basic)?;
        let univ_ctx = EventUniverse::build(&[&lhs_ctx, &rhs_no_ctx], transfer_env);
        assert!(!same_visibility_semantics(
            &lhs_ctx,
            &rhs_no_ctx,
            Some(&univ_ctx)
        ));

        // Referenced `principal.dept` changes from required to optional.
        let pol_scope_req = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{ input.dept: principal.dept } } };
        "#;
        let pol_scope_opt = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { principal has dept && temporal { formerly within 10m Demo::Action::"Approve"::request{ input.dept: principal.dept } } };
        "#;
        let lhs_scope = mk_bundle(schema_opt, pol_scope_req)?;
        let rhs_opt_scope = mk_bundle(&schema_opt_dept, pol_scope_opt)?;
        let univ_scope = EventUniverse::build(&[&lhs_scope, &rhs_opt_scope], transfer_env);
        assert!(!same_visibility_semantics(
            &lhs_scope,
            &rhs_opt_scope,
            Some(&univ_scope)
        ));

        // Wrapper without universe creates separate `t1_cnt` vars; universe-aware shares one.
        let leaf_id = lhs.executable_leaves()[0].id.clone();
        let mut em_sep = SmtEmitter::new(0);
        let mut b0 = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em_sep,
        );
        b0.leaf_smt.insert(leaf_id.clone(), "l0".into());
        let mut b1 = b0.clone();
        b1.leaf_smt.insert(leaf_id, "l1".into());
        encode_tier1_over_approx(
            &[(&lhs, &b0), (&rhs_same, &b1)],
            DeploymentSchedule::ColdStart,
            &cfg,
            &mut em_sep,
        );
        let sep_cnts = em_sep
            .lines
            .iter()
            .filter(|l| l.starts_with("(declare-const ") && l.contains("_t1_cnt_"))
            .count();
        assert_eq!(sep_cnts, 2);

        let mut em_shared = SmtEmitter::new(0);
        encode_tier1_over_approx_with_universe(
            &[(&lhs, &b0), (&rhs_same, &b1)],
            Some(&univ_same),
            DeploymentSchedule::ColdStart,
            &cfg,
            &mut em_shared,
        );
        let shared_cnts = em_shared
            .lines
            .iter()
            .filter(|l| l.starts_with("(declare-const ") && l.contains("_t1_cnt_"))
            .count();
        assert_eq!(shared_cnts, 1);
        Ok(())
    }

    #[test]
    fn s8_tier1_array_term_propagates_element_presence() {
        use crate::encoder::CedarAnchorPlan;
        use crate::sexpr::CedarScriptIndex;

        let cfg = AnalysisConfig::default();
        let mut em = SmtEmitter::new(0);
        let mut bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        bridge.ctx_vals.insert(
            vec!["input".into(), "opt".into()],
            SymVal {
                pres: "p_opt".into(),
                payload: SymPayload::Int {
                    smt: "v_opt".into(),
                    known_slot: None,
                },
            },
        );
        let mut cx = Tier1Cx::new(&mut em, &cfg);
        let empty = cx
            .encode_term(&TemporalTerm::Array(vec![]), 0, &bridge, &BTreeMap::new())
            .expect("empty array");
        assert_eq!(empty.pres, "true");

        let with_opt = cx
            .encode_term(
                &TemporalTerm::Array(vec![TemporalTerm::ContextField(vec![
                    "input".into(),
                    "opt".into(),
                ])]),
                0,
                &bridge,
                &BTreeMap::new(),
            )
            .expect("optional array");
        assert_eq!(with_opt.pres, "p_opt");

        let with_absent = cx
            .encode_term(
                &TemporalTerm::Array(vec![TemporalTerm::ContextField(vec![
                    "input".into(),
                    "missing".into(),
                ])]),
                0,
                &bridge,
                &BTreeMap::new(),
            )
            .expect("absent array");
        assert_eq!(with_absent.pres, "false");
        assert_eq!(
            encode_cmp_checked(CmpOp::Eq, &with_absent, &empty, None),
            Some("false".to_string())
        );
        let one = SymVal {
            pres: "true".into(),
            payload: SymPayload::FiniteSet(vec![SymVal::present_int("1".into())]),
        };
        assert_eq!(
            encode_cmp_checked(CmpOp::NotEq, &with_absent, &one, None),
            Some("false".to_string())
        );
    }

    #[test]
    fn ap_b_m2_tier1_gates_optional_request_param_presence() -> std::result::Result<(), String> {
        use crate::encoder::CedarAnchorPlan;
        use crate::sexpr::CedarScriptIndex;

        let cfg = AnalysisConfig::default();
        let mut em = SmtEmitter::new(0);
        let mut bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        bridge.ctx_vals.insert(
            vec!["input".into(), "opt".into()],
            SymVal {
                pres: "p_opt".into(),
                payload: SymPayload::String("v_opt".into()),
            },
        );
        let f_cond = dogwood_language::temporal_ast::parse_condition(
            r#"formerly within 10m Demo::Action::"Start"::request{ input.x: context.input.opt }"#,
        )
        .map_err(|e| e.to_string())?;
        let neg_cond = dogwood_language::temporal_ast::parse_condition(
            r#"formerly within 10m (!(Demo::Action::"Start"::request{ input.x: context.input.opt }))"#,
        )
        .map_err(|e| e.to_string())?;
        let mut cx = Tier1Cx::new(&mut em, &cfg);
        let f_smt = cx.encode_cond(&f_cond, 0, false, &bridge, &BTreeMap::new());
        assert!(f_smt.contains("p_opt"), "expected presence guard: {f_smt}");
        // Under `Not`, absent `opt` still makes `!P` true, so no `p_opt` guard may be added.
        let neg_smt = cx.encode_cond(&neg_cond, 0, false, &bridge, &BTreeMap::new());
        assert!(
            !neg_smt.contains("p_opt"),
            "negated predicate must not require p_opt: {neg_smt}"
        );
        Ok(())
    }
}
