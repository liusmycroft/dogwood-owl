use std::collections::BTreeMap;

use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, CmpOp, Condition, ConditionKind, Predicate,
    Term as TemporalTerm, TypedBinder,
};

use crate::bundle::{CompiledDogwoodBundle, normalize_unorder_timepoints};
use crate::config::{AnalysisConfig, ClockDiscipline, EngineMode, MirrorMode};
use crate::encoder::tier01::encode_cmp_checked;
use crate::encoder::{
    CedarBridge, EventUniverse, I64_MAX_STR, I64_MIN_STR, SmtEmitter, SymEventSlot, SymPayload,
    SymVal, clamp_i64_smt, declare_event_slot, parse_decimal_scaled, same_partition_key,
    side_event_ok, smt_and_many, smt_int, smt_or_many, smt_str, sym_dom_eq_checked,
    sym_opt_dom_eq_checked,
};
use crate::sexpr::has_unsupported_smt_unicode;
use crate::tier::{binder_slot_name, concrete_window_u64, cond_mentions_free_var};
use crate::witness::DeploymentSchedule;

/// Tier-3（及 Tier-0 $K=0$）单个时间槽的 SMT 变量描述。
#[derive(Debug, Clone)]
pub struct Tier3SlotVars {
    pub active_var: String,
    pub ts_var: String,
    pub event_slot: SymEventSlot,
}

/// Tier-3 有界展开产物元数据（供 `witness.rs` 还原完整有序 `Vec<Event>`）。
#[derive(Debug, Clone)]
pub struct Tier3EncodedMeta {
    /// 共 `k + 1` 个槽：`0..k` 为历史前缀槽，`k` 为固定末端决策槽。
    pub slots: Vec<Tier3SlotVars>,
}

/// 守卫关系行 $(g, \eta)$（对应数学规范 §3.4）。
#[derive(Debug, Clone)]
struct SymRow {
    guard: String,
    bindings: BTreeMap<String, SymVal>,
}

/// 执行 Tier-3 有界 $K$ 步（或 Tier-0 $K=0$ 零历史）精确无量词编码与双历史投影。
pub fn encode_tier3_bounded(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    universe: &EventUniverse,
    history_k: usize,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> Tier3EncodedMeta {
    let n = history_k;
    let mut slots = Vec::with_capacity(n + 1);

    // 1. 声明 0..n 历史槽与末端决策槽 n。
    for j in 0..=n {
        let is_cur = j == n;
        let active_var = if is_cur {
            "true".to_string()
        } else {
            let h = em.declare_const(&format!("t3_h{j}"), "Bool");
            em.query_value(h.clone());
            h
        };
        let ts_var = em.declare_const(&format!("t3_s{j}"), "Int");
        em.assert(format!("(>= {ts_var} {I64_MIN_STR})"));
        em.assert(format!("(<= {ts_var} {I64_MAX_STR})"));
        em.query_value(ts_var.clone());

        let event_slot = declare_event_slot(
            em,
            universe,
            &format!("t3_e{j}"),
            is_cur.then_some(universe.current_decision_sigs.as_slice()),
            is_cur,
            sides[0].1,
            config.mirror,
            &active_var,
        );
        slots.push(Tier3SlotVars {
            active_var,
            ts_var,
            event_slot,
        });
    }

    // 2. 活跃前缀紧凑约束：h_{j+1} => h_j。
    for j in 0..n.saturating_sub(1) {
        em.assert(format!(
            "(=> {} {})",
            slots[j + 1].active_var,
            slots[j].active_var
        ));
    }

    // 2b. `LiveUpdate { switch_at }`（switch_at >= 1）双侧切换后搜索要求活跃历史长度 k_act >= switch_at。
    // 配合前缀紧凑单调公理 `h_{j+1} => h_j`，断言 `slots[switch_at - 1].active_var` 为真即可确保
    // 槽 `0..switch_at` 全部激活，杜绝短迹提前切换伪反例。
    if sides.len() == 2
        && let DeploymentSchedule::LiveUpdate { switch_at } = schedule
        && switch_at >= 1
    {
        if switch_at <= n && switch_at - 1 < slots.len() {
            em.assert(slots[switch_at - 1].active_var.clone());
        } else {
            em.note_unsupported(format!(
                "LiveUpdate(switch_at={switch_at}) 要求历史槽数 history_k >= {switch_at}，当前为 {n}"
            ));
        }
    }

    // 3. 时钟纪律约束（Nondecreasing / StrictTicks / Arrival）。
    match config.clock {
        ClockDiscipline::Nondecreasing => {
            for j in 0..n {
                em.assert(format!(
                    "(=> {} (<= {} {}))",
                    slots[j].active_var, slots[j].ts_var, slots[n].ts_var
                ));
                if j + 1 < n {
                    em.assert(format!(
                        "(=> {} (<= {} {}))",
                        slots[j + 1].active_var,
                        slots[j].ts_var,
                        slots[j + 1].ts_var
                    ));
                }
            }
        }
        ClockDiscipline::StrictTicks => {
            for j in 0..n {
                em.assert(format!(
                    "(=> {} (< {} {}))",
                    slots[j].active_var, slots[j].ts_var, slots[n].ts_var
                ));
                if j + 1 < n {
                    em.assert(format!(
                        "(=> {} (< {} {}))",
                        slots[j + 1].active_var,
                        slots[j].ts_var,
                        slots[j + 1].ts_var
                    ));
                }
            }
        }
        ClockDiscipline::Arrival => {}
    }

    // 4. 逐侧构造双历史投影 Π_hist^(ν) = (o_j^ν, V_j^ν, rank_j^ν) 并桥接全部时序叶。
    for (side_idx, &(bundle, bridge)) in sides.iter().enumerate() {
        let mut vis = Vec::with_capacity(n + 1);
        let pks = &universe.side_partition_keys[side_idx];
        let unlogged_iso = universe
            .side_unlogged_isolation
            .get(side_idx)
            .copied()
            .unwrap_or(false);
        let bundle_pks: Vec<Vec<String>> = bundle
            .lowered()
            .partition_keys()
            .iter()
            .map(|pk| pk.field_path.clone())
            .collect();
        let same_ingest_all_steps = match schedule {
            DeploymentSchedule::ColdStart => true,
            DeploymentSchedule::LiveUpdate { switch_at } => {
                sides.len() < 2 || side_idx != 0 || switch_at == 0
            }
        };
        let all_sides_same_pks = sides
            .iter()
            .all(|&(b, _)| b.lowered().partition_keys() == bundle.lowered().partition_keys());
        let all_pks_scalar_tracked = !bundle_pks.is_empty()
            && bundle_pks.iter().all(|pk| {
                let Some(tracked_sort) = universe.tracked_fields.get(pk) else {
                    return false;
                };
                universe.signatures.iter().all(|s| {
                    if !s.side_valid.get(side_idx).copied().unwrap_or(false) {
                        return true;
                    }
                    if s.dynamic_any_fields.contains(pk) {
                        return false;
                    }
                    s.side_field_sorts
                        .get(&side_idx)
                        .and_then(|m| m.get(pk))
                        .is_some_and(|ss| {
                            std::mem::discriminant(ss) == std::mem::discriminant(tracked_sort)
                        })
                })
            });
        let use_global_localized = bundle.engine_mode() == EngineMode::Global
            && config.engine_mode == EngineMode::Global
            && config.mirror == MirrorMode::Strict
            && config.clock != ClockDiscipline::Arrival
            && pks.is_empty()
            && !unlogged_iso
            && same_ingest_all_steps
            && all_sides_same_pks
            && all_pks_scalar_tracked;
        let effective_pks: &[Vec<String>] = if use_global_localized {
            &bundle_pks
        } else {
            pks.as_slice()
        };
        for j in 0..=n {
            let ingest_version_idx = match schedule {
                DeploymentSchedule::ColdStart => side_idx,
                DeploymentSchedule::LiveUpdate { switch_at } => {
                    if sides.len() == 2 && side_idx == 0 && j < n && j < switch_at {
                        1
                    } else {
                        side_idx
                    }
                }
            };
            let ev_ok = side_event_ok(
                &slots[j].event_slot,
                ingest_version_idx,
                universe,
                config.mirror,
                (j == n).then_some(bridge),
                em,
            );
            let o_j = smt_and_many(&[&slots[j].active_var, &ev_ok]);
            let v_j = if j == n {
                o_j
            } else {
                let sk = if effective_pks.is_empty() {
                    "true".to_string()
                } else {
                    same_partition_key(&slots[j].event_slot, &slots[n].event_slot, effective_pks)
                };
                if unlogged_iso {
                    let u_same = em.declare_const(&format!("t3_ulk_s{side_idx}_{j}"), "Bool");
                    em.query_value(u_same.clone());
                    smt_and_many(&[&o_j, &sk, &u_same])
                } else {
                    smt_and_many(&[&o_j, &sk])
                }
            };
            let v_def = em.define_fun(&format!("t3_v_s{side_idx}_{j}"), "Bool", &v_j);
            vis.push(v_def);
        }

        let mut ranks = Vec::with_capacity(n + 1);
        for i in 0..=n {
            if i == 0 {
                ranks.push("0".to_string());
            } else {
                let terms: Vec<String> = (0..i).map(|j| format!("(ite {} 1 0)", vis[j])).collect();
                let sum = if terms.len() == 1 {
                    terms[0].clone()
                } else {
                    format!("(+ {})", terms.join(" "))
                };
                ranks.push(em.define_fun(&format!("t3_rk_s{side_idx}_{i}"), "Int", &sum));
            }
        }

        let mut cx = Tier3SideCx {
            em,
            universe,
            bridge,
            slots: &slots,
            vis: &vis,
            ranks: &ranks,
        };
        let empty_env = BTreeMap::new();
        if use_global_localized {
            for field in bundle.lowered().nonrelativized_temporal_fields() {
                let Some(leaf_smt) = bridge.leaf_smt.get(&field.id) else {
                    continue;
                };
                let normalized = normalize_unorder_timepoints(&field.condition.condition);
                let expr = cx.compile_bool(n, &empty_env, &normalized);
                cx.em.assert(format!("(= {leaf_smt} {expr})"));
            }
        } else {
            for leaf in bundle.executable_leaves() {
                let Some(leaf_smt) = bridge.leaf_smt.get(&leaf.id) else {
                    continue;
                };
                let expr = cx.compile_bool(n, &empty_env, &leaf.condition);
                cx.em.assert(format!("(= {leaf_smt} {expr})"));
            }
        }
    }

    Tier3EncodedMeta { slots }
}

struct Tier3SideCx<'a> {
    em: &'a mut SmtEmitter,
    universe: &'a EventUniverse,
    bridge: &'a CedarBridge,
    slots: &'a [Tier3SlotVars],
    vis: &'a [String],
    ranks: &'a [String],
}

impl<'a> Tier3SideCx<'a> {
    /// 闭窗测试 $W_w(i, j) = V_j \land 0 \le S_{64}(s_i - s_j) \le w$（$j \le i$）。
    fn in_window(&mut self, i: usize, j: usize, w: u64) -> String {
        if j == i {
            return self.vis[j].clone();
        }
        let diff = format!("(- {} {})", self.slots[i].ts_var, self.slots[j].ts_var);
        let ge0 = format!("(>= {diff} 0)");
        let raw = if w == u64::MAX {
            smt_and_many(&[&self.vis[j], &ge0])
        } else {
            let le_w = format!("(<= {diff} {w})");
            smt_and_many(&[&self.vis[j], &ge0, &le_w])
        };
        self.em.define_fun("t3_w", "Bool", &raw)
    }

    /// 唯一直接可见前驱 $P(i, j) = V_j \land \bigwedge_{j < k < i} \neg V_k$（$j < i$）。
    fn is_prev(&mut self, i: usize, j: usize) -> String {
        let mut parts = vec![self.vis[j].clone()];
        for vk in &self.vis[(j + 1)..i] {
            parts.push(format!("(not {vk})"));
        }
        let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
        let raw = smt_and_many(&refs);
        self.em.define_fun("t3_prev", "Bool", &raw)
    }

    fn compile_bool(
        &mut self,
        i: usize,
        env: &BTreeMap<String, SymVal>,
        cond: &Condition,
    ) -> String {
        match &cond.kind {
            ConditionKind::Predicate(p) => self.match_pred_row(i, env, p).guard,
            ConditionKind::Tp { var } => {
                let Some(name) = binder_slot_name(var) else {
                    self.em.note_unsupported("Tier-3 tp 含未展开的绑定符");
                    return "false".to_string();
                };
                match env.get(name) {
                    Some(bound) => {
                        let cur = SymVal::present_slot_rank(self.ranks[i].clone(), i);
                        match sym_dom_eq_checked(bound, &cur) {
                            Some(eq) => eq,
                            None => {
                                self.em.note_unsupported("Tier-3 tp 比较含不支持类型");
                                "false".to_string()
                            }
                        }
                    }
                    None => "true".to_string(),
                }
            }
            ConditionKind::Comparison { op, left, right } => {
                let lv = self.compile_term(i, env, left);
                let rv = self.compile_term(i, env, right);
                let raw = match encode_cmp_checked(*op, &lv, &rv, Some(self.vis)) {
                    Some(e) => e,
                    None => {
                        self.em.note_unsupported(format!(
                            "Tier-3 比较算子 {op:?} 含暂不支持的复合或扩展类型"
                        ));
                        "false".to_string()
                    }
                };
                self.em.define_fun("t3_cmp", "Bool", &raw)
            }
            ConditionKind::And { left, right } => {
                if let ConditionKind::Predicate(p) = &left.kind {
                    let row = self.match_pred_row(i, env, p);
                    if row.guard == "false" {
                        return "false".to_string();
                    }
                    let mut ext = env.clone();
                    ext.extend(row.bindings);
                    let r = self.compile_bool(i, &ext, right);
                    let raw = smt_and_many(&[&row.guard, &r]);
                    self.em.define_fun("t3_and", "Bool", &raw)
                } else {
                    let l = self.compile_bool(i, env, left);
                    if l == "false" {
                        return "false".to_string();
                    }
                    let r = self.compile_bool(i, env, right);
                    let raw = smt_and_many(&[&l, &r]);
                    self.em.define_fun("t3_and", "Bool", &raw)
                }
            }
            ConditionKind::Or { left, right } => {
                let l = self.compile_bool(i, env, left);
                let r = self.compile_bool(i, env, right);
                let raw = smt_or_many(&[&l, &r]);
                self.em.define_fun("t3_or", "Bool", &raw)
            }
            ConditionKind::Not { inner } => {
                let b = self.compile_bool(i, env, inner);
                if b == "true" {
                    "false".to_string()
                } else if b == "false" {
                    "true".to_string()
                } else {
                    self.em.define_fun("t3_not", "Bool", &format!("(not {b})"))
                }
            }
            ConditionKind::Exists { var, body } => {
                let Some(name) = binder_slot_name(&var.slot) else {
                    self.em.note_unsupported("Tier-3 exists 含未展开的绑定符");
                    return "false".to_string();
                };
                let mut inner_env = env.clone();
                inner_env.remove(name);
                let rows = self.compile_rel(i, &inner_env, body);
                let guards: Vec<&str> = rows.iter().map(|r| r.guard.as_str()).collect();
                let raw = smt_or_many(&guards);
                self.em.define_fun("t3_ex", "Bool", &raw)
            }
            ConditionKind::Formerly { within, body } => {
                let Some(w) = concrete_window_u64(within) else {
                    return "false".to_string();
                };
                let mut branches = Vec::with_capacity(i + 1);
                for j in 0..=i {
                    let bj = self.compile_bool(j, env, body);
                    if bj == "false" {
                        continue;
                    }
                    let wj = self.in_window(i, j, w);
                    branches.push(smt_and_many(&[&wj, &bj]));
                }
                let refs: Vec<&str> = branches.iter().map(String::as_str).collect();
                let raw = smt_or_many(&refs);
                self.em.define_fun("t3_f", "Bool", &raw)
            }
            ConditionKind::Previous { within, body } => {
                if i == 0 {
                    return "false".to_string();
                }
                let Some(w) = concrete_window_u64(within) else {
                    return "false".to_string();
                };
                let mut branches = Vec::with_capacity(i);
                for j in 0..i {
                    let bj = self.compile_bool(j, env, body);
                    if bj == "false" {
                        continue;
                    }
                    let pj = self.is_prev(i, j);
                    let wj = self.in_window(i, j, w);
                    branches.push(smt_and_many(&[&pj, &wj, &bj]));
                }
                let refs: Vec<&str> = branches.iter().map(String::as_str).collect();
                let raw = smt_or_many(&refs);
                self.em.define_fun("t3_p", "Bool", &raw)
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } => {
                let Some(w) = concrete_window_u64(within) else {
                    self.em.note_unsupported("Tier-3 since 含非具体窗口");
                    return "false".to_string();
                };
                // Lazily compile `left` at most once per step `k` in `1..=i` to avoid
                // O(i^2) / O(K^{2d}) repeated compilation across nested `Since` formulas.
                let mut left_imp: Vec<Option<String>> = vec![None; i + 1];
                let mut branches = Vec::with_capacity(i + 1);
                for j in 0..=i {
                    let rj = self.compile_bool(j, env, right);
                    if rj == "false" {
                        continue;
                    }
                    let wj = self.in_window(i, j, w);
                    let mut all_left = vec![wj, rj];
                    for (k, slot) in left_imp.iter_mut().enumerate().skip(j + 1) {
                        let imp = match slot {
                            Some(cached) => cached.clone(),
                            None => {
                                let lk = self.compile_bool(k, env, left);
                                let built = format!("(=> {} {lk})", self.vis[k]);
                                *slot = Some(built.clone());
                                built
                            }
                        };
                        all_left.push(imp);
                    }
                    let refs: Vec<&str> = all_left.iter().map(String::as_str).collect();
                    branches.push(smt_and_many(&refs));
                }
                let refs: Vec<&str> = branches.iter().map(String::as_str).collect();
                let raw = smt_or_many(&refs);
                self.em.define_fun("t3_s", "Bool", &raw)
            }
            other => {
                self.em
                    .note_unsupported(format!("Tier-3 暂不支持的布尔条件 {other:?}"));
                "false".to_string()
            }
        }
    }

    fn compile_rel(
        &mut self,
        i: usize,
        env: &BTreeMap<String, SymVal>,
        cond: &Condition,
    ) -> Vec<SymRow> {
        match &cond.kind {
            ConditionKind::Predicate(p) => {
                let row = self.match_pred_row(i, env, p);
                if row.guard == "false" {
                    Vec::new()
                } else {
                    vec![row]
                }
            }
            ConditionKind::Tp { var } => {
                let Some(name) = binder_slot_name(var) else {
                    self.em.note_unsupported("Tier-3 关系 tp 含未展开的绑定符");
                    return Vec::new();
                };
                let cur = SymVal::present_slot_rank(self.ranks[i].clone(), i);
                let guard = match env.get(name) {
                    Some(bound) => match sym_dom_eq_checked(bound, &cur) {
                        Some(eq) => eq,
                        None => {
                            self.em.note_unsupported("Tier-3 关系 tp 比较含不支持类型");
                            "false".to_string()
                        }
                    },
                    None => "true".to_string(),
                };
                if guard == "false" {
                    return Vec::new();
                }
                let mut bindings = BTreeMap::new();
                bindings.insert(name.to_string(), cur);
                vec![SymRow { guard, bindings }]
            }
            ConditionKind::Comparison {
                op: CmpOp::Eq,
                left,
                right,
            } => {
                let unbound = |t: &TemporalTerm| match t {
                    TemporalTerm::Var(name) if !env.contains_key(name) => Some(name.clone()),
                    _ => None,
                };
                match (unbound(left), unbound(right)) {
                    (Some(name), None) => {
                        let v = self.compile_term(i, env, right);
                        if v.is_statically_absent() {
                            Vec::new()
                        } else {
                            let guard = v.pres.clone();
                            let mut bindings = BTreeMap::new();
                            bindings.insert(name, v);
                            vec![SymRow { guard, bindings }]
                        }
                    }
                    (None, Some(name)) => {
                        let v = self.compile_term(i, env, left);
                        if v.is_statically_absent() {
                            Vec::new()
                        } else {
                            let guard = v.pres.clone();
                            let mut bindings = BTreeMap::new();
                            bindings.insert(name, v);
                            vec![SymRow { guard, bindings }]
                        }
                    }
                    _ => self.filter_row(i, env, cond),
                }
            }
            ConditionKind::And { left, right } => {
                let lrows = self.compile_rel(i, env, left);
                let mut out = Vec::new();
                for lrow in lrows {
                    if lrow.guard == "false" {
                        continue;
                    }
                    let mut env2 = env.clone();
                    env2.extend(lrow.bindings.clone());
                    for rrow in self.compile_rel(i, &env2, right) {
                        if rrow.guard == "false" {
                            continue;
                        }
                        if let Some(joined) = self.join_sym_rows(&lrow, &rrow) {
                            out.push(joined);
                        }
                    }
                }
                out
            }
            ConditionKind::Or { left, right } => {
                let mut out = self.compile_rel(i, env, left);
                out.extend(self.compile_rel(i, env, right));
                self.collapse_binding_free_rows(out, "t3_or_rel")
            }
            ConditionKind::Not { .. } => self.filter_row(i, env, cond),
            ConditionKind::Exists { var, body } => {
                let Some(name) = binder_slot_name(&var.slot) else {
                    self.em
                        .note_unsupported("Tier-3 关系 exists 含未展开的绑定符");
                    return Vec::new();
                };
                let mut inner_env = env.clone();
                inner_env.remove(name);
                let mut rows = self.compile_rel(i, &inner_env, body);
                for r in &mut rows {
                    r.bindings.remove(name);
                }
                self.collapse_binding_free_rows(rows, "t3_ex_rel")
            }
            ConditionKind::Formerly { within, body } => {
                let Some(w) = concrete_window_u64(within) else {
                    return Vec::new();
                };
                let mut out = Vec::new();
                for j in 0..=i {
                    let sub = self.compile_rel(j, env, body);
                    if sub.is_empty() {
                        continue;
                    }
                    let wj = self.in_window(i, j, w);
                    for mut r in sub {
                        let g = smt_and_many(&[&wj, &r.guard]);
                        if g != "false" {
                            r.guard = self.em.define_fun("t3_rg", "Bool", &g);
                            out.push(r);
                        }
                    }
                }
                self.collapse_binding_free_rows(out, "t3_f_rel")
            }
            ConditionKind::Previous { within, body } => {
                if i == 0 {
                    return Vec::new();
                }
                let Some(w) = concrete_window_u64(within) else {
                    return Vec::new();
                };
                let mut out = Vec::new();
                for j in 0..i {
                    let sub = self.compile_rel(j, env, body);
                    if sub.is_empty() {
                        continue;
                    }
                    let pj = self.is_prev(i, j);
                    let wj = self.in_window(i, j, w);
                    for mut r in sub {
                        let g = smt_and_many(&[&pj, &wj, &r.guard]);
                        if g != "false" {
                            r.guard = self.em.define_fun("t3_rg", "Bool", &g);
                            out.push(r);
                        }
                    }
                }
                self.collapse_binding_free_rows(out, "t3_p_rel")
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } => {
                let Some(w) = concrete_window_u64(within) else {
                    self.em.note_unsupported("Tier-3 关系 since 含非具体窗口");
                    return Vec::new();
                };
                // Reuse `left(k)` compiled under the outer `env` whenever an anchor introduces
                // no bindings referenced free by `left` (including all binding-free anchors).
                let mut base_left_imp: Vec<Option<String>> = vec![None; i + 1];
                let mut out = Vec::new();
                for j in 0..=i {
                    let anchors = self.compile_rel(j, env, right);
                    if anchors.is_empty() {
                        continue;
                    }
                    let wj = self.in_window(i, j, w);
                    for mut anchor in anchors {
                        let uses_anchor_binding = anchor
                            .bindings
                            .keys()
                            .any(|name| cond_mentions_free_var(left, name));
                        let mut parts = vec![wj.clone(), anchor.guard.clone()];
                        if !uses_anchor_binding {
                            for (k, slot) in base_left_imp.iter_mut().enumerate().skip(j + 1) {
                                let imp = match slot {
                                    Some(cached) => cached.clone(),
                                    None => {
                                        let lk = self.compile_bool(k, env, left);
                                        let built = format!("(=> {} {lk})", self.vis[k]);
                                        *slot = Some(built.clone());
                                        built
                                    }
                                };
                                parts.push(imp);
                            }
                        } else {
                            let mut env2 = env.clone();
                            env2.extend(anchor.bindings.clone());
                            for k in (j + 1)..=i {
                                let lk = self.compile_bool(k, &env2, left);
                                parts.push(format!("(=> {} {lk})", self.vis[k]));
                            }
                        }
                        let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
                        let g = smt_and_many(&refs);
                        if g != "false" {
                            anchor.guard = self.em.define_fun("t3_sg", "Bool", &g);
                            out.push(anchor);
                        }
                    }
                }
                self.collapse_binding_free_rows(out, "t3_s_rel")
            }
            _ => self.filter_row(i, env, cond),
        }
    }

    /// 当所有候选行均不含绑定列时，用单个析取守卫合并为空绑定单行，消除相对化 μ 笛卡尔爆炸。
    fn collapse_binding_free_rows(&mut self, rows: Vec<SymRow>, tag: &str) -> Vec<SymRow> {
        if rows.len() <= 1 || !rows.iter().all(|r| r.bindings.is_empty()) {
            return rows;
        }
        let guards: Vec<&str> = rows.iter().map(|r| r.guard.as_str()).collect();
        let raw = smt_or_many(&guards);
        if raw == "false" {
            return Vec::new();
        }
        let guard = self.em.define_fun(tag, "Bool", &raw);
        vec![SymRow {
            guard,
            bindings: BTreeMap::new(),
        }]
    }

    fn filter_row(
        &mut self,
        i: usize,
        env: &BTreeMap<String, SymVal>,
        cond: &Condition,
    ) -> Vec<SymRow> {
        let g = self.compile_bool(i, env, cond);
        if g == "false" {
            Vec::new()
        } else {
            vec![SymRow {
                guard: g,
                bindings: BTreeMap::new(),
            }]
        }
    }

    fn join_sym_rows(&mut self, a: &SymRow, b: &SymRow) -> Option<SymRow> {
        let mut guards = vec![a.guard.clone(), b.guard.clone()];
        let mut merged = a.bindings.clone();
        for (k, vb) in &b.bindings {
            if let Some(va) = merged.get(k) {
                let eq = match sym_dom_eq_checked(va, vb) {
                    Some(e) => e,
                    None => {
                        self.em
                            .note_unsupported(format!("Tier-3 关系连接变量 `{k}` 含不支持类型"));
                        return None;
                    }
                };
                if eq == "false" {
                    return None;
                }
                guards.push(eq);
            } else {
                merged.insert(k.clone(), vb.clone());
            }
        }
        let refs: Vec<&str> = guards.iter().map(String::as_str).collect();
        let g = smt_and_many(&refs);
        if g == "false" {
            None
        } else {
            let g_def = self.em.define_fun("t3_jg", "Bool", &g);
            Some(SymRow {
                guard: g_def,
                bindings: merged,
            })
        }
    }

    fn match_pred_row(
        &mut self,
        i: usize,
        env: &BTreeMap<String, SymVal>,
        p: &Predicate,
    ) -> SymRow {
        let Some(sig) = self.universe.find_sig(&p.namespace, &p.action, &p.kind) else {
            return SymRow {
                guard: "false".to_string(),
                bindings: BTreeMap::new(),
            };
        };
        let slot = &self.slots[i].event_slot;
        let head_eq = slot.matches_sig(sig.id);
        if head_eq == "false" {
            return SymRow {
                guard: "false".to_string(),
                bindings: BTreeMap::new(),
            };
        }
        // m-1 守卫：槽位 `i` 上的任何正谓词均要求该槽在当前侧可见（覆盖顶层裸 Predicate 与 Exists）。
        let mut conds = vec![self.vis[i].clone(), head_eq];
        let mut new_binds: BTreeMap<String, SymVal> = BTreeMap::new();
        for arg in &p.args {
            let fval = slot.field_val(&arg.field_path());
            if fval.is_statically_absent() {
                return SymRow {
                    guard: "false".to_string(),
                    bindings: BTreeMap::new(),
                };
            }
            match &arg.value {
                TemporalTerm::Wildcard => conds.push(fval.pres.clone()),
                TemporalTerm::Var(name) => {
                    if let Some(existing) = env.get(name).or_else(|| new_binds.get(name)) {
                        match sym_dom_eq_checked(existing, &fval) {
                            Some(eq) => conds.push(eq),
                            None => {
                                self.em.note_unsupported(format!(
                                    "Tier-3 谓词变量 `{name}` 比较含不支持类型"
                                ));
                                return SymRow {
                                    guard: "false".to_string(),
                                    bindings: BTreeMap::new(),
                                };
                            }
                        }
                    } else {
                        conds.push(fval.pres.clone());
                        new_binds.insert(name.clone(), fval);
                    }
                }
                other => {
                    let expected = self.compile_term(i, env, other);
                    match sym_dom_eq_checked(&expected, &fval) {
                        Some(eq) => conds.push(eq),
                        None => {
                            self.em.note_unsupported(format!(
                                "Tier-3 谓词字段 `{}` 比较含不支持类型",
                                arg.name
                            ));
                            return SymRow {
                                guard: "false".to_string(),
                                bindings: BTreeMap::new(),
                            };
                        }
                    }
                }
            }
        }
        let refs: Vec<&str> = conds.iter().map(String::as_str).collect();
        let raw = smt_and_many(&refs);
        let guard = self.em.define_fun("t3_pm", "Bool", &raw);
        SymRow {
            guard,
            bindings: new_binds,
        }
    }

    fn compile_term(
        &mut self,
        i: usize,
        env: &BTreeMap<String, SymVal>,
        term: &TemporalTerm,
    ) -> SymVal {
        match term {
            TemporalTerm::Integer(n) => SymVal::present_int(smt_int(*n)),
            TemporalTerm::Bool(b) => SymVal::present_bool(b.to_string()),
            TemporalTerm::String(s) => {
                if has_unsupported_smt_unicode(s) {
                    self.em.note_unsupported(
                        "Tier-3 字符串字面量含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点",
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
                        "Tier-3 实体字面量含超出 SMT-LIB 0x2FFFF 范围的 Unicode 码点",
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
            TemporalTerm::Var(v) => env.get(v).cloned().unwrap_or_else(SymVal::absent),
            TemporalTerm::Agg(agg) => self.compile_agg(i, env, agg),
            TemporalTerm::Array(items) => {
                let vals: Vec<SymVal> = items
                    .iter()
                    .map(|item| self.compile_term(i, env, item))
                    .collect();
                let pres_refs: Vec<&str> = vals.iter().map(|v| v.pres.as_str()).collect();
                let pres = smt_and_many(&pres_refs);
                SymVal {
                    pres,
                    payload: SymPayload::FiniteSet(vals),
                }
            }
            TemporalTerm::Arith { op, left, right } => {
                let l = self.compile_term(i, env, left);
                let r = self.compile_term(i, env, right);
                if let (SymPayload::Int { smt: ls, .. }, SymPayload::Int { smt: rs, .. }) =
                    (&l.payload, &r.payload)
                {
                    let op_s = match op {
                        ArithOp::Add => "+",
                        ArithOp::Sub => "-",
                        ArithOp::Mul => "*",
                    };
                    let raw = format!("({op_s} {ls} {rs})");
                    let clamped = self.em.define_fun("t3_ar", "Int", &clamp_i64_smt(&raw));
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
                    .note_unsupported(format!("Tier-3 暂不支持的时序项 {other:?}"));
                SymVal::unsupported(format!("{other:?}"))
            }
        }
    }

    fn compile_agg(&mut self, i: usize, env: &BTreeMap<String, SymVal>, agg: &AggExpr) -> SymVal {
        match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                let (rows, unique) = self.project_unique(i, env, for_vars, body);
                let _ = rows;
                if unique.is_empty() {
                    return SymVal::present_int("0".into());
                }
                let terms: Vec<String> = unique.iter().map(|u| format!("(ite {u} 1 0)")).collect();
                let raw = if terms.len() == 1 {
                    terms[0].clone()
                } else {
                    format!("(+ {})", terms.join(" "))
                };
                SymVal::present_int(self.em.define_fun("t3_cnt", "Int", &raw))
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                let Some(bname) = binder_slot_name(bound_var) else {
                    self.em.note_unsupported("Tier-3 sum 含未展开的绑定符");
                    return SymVal::unsupported("unexpanded sum bound_var");
                };
                let (rows, unique) = self.project_unique(i, env, for_vars, body);
                let mut terms = Vec::new();
                for (row, u) in rows.iter().zip(unique.iter()) {
                    if let Some(val) = row.bindings.get(bname)
                        && let SymPayload::Int { smt, .. } = &val.payload
                    {
                        let g = smt_and_many(&[u, &val.pres]);
                        terms.push(format!("(ite {g} {smt} 0)"));
                    }
                }
                let raw = match terms.len() {
                    0 => "0".to_string(),
                    1 => terms[0].clone(),
                    _ => format!("(+ {})", terms.join(" ")),
                };
                let unclamped = self.em.define_fun("t3_sumraw", "Int", &raw);
                let clamped = self
                    .em
                    .define_fun("t3_sum", "Int", &clamp_i64_smt(&unclamped));
                SymVal::present_int(clamped)
            }
            AggExprKind::Call(call) => {
                self.em
                    .note_unsupported(format!("Tier-3 暂不支持未展开的聚合调用 {call:?}"));
                SymVal::unsupported("unexpanded aggregate call")
            }
        }
    }

    /// 遮蔽 `for_vars`、编译关系、投影到 `for_vars` 并生成去重唯一位 $u_j$。
    fn project_unique(
        &mut self,
        i: usize,
        env: &BTreeMap<String, SymVal>,
        for_vars: &[TypedBinder],
        body: &Condition,
    ) -> (Vec<SymRow>, Vec<String>) {
        let mut var_names = Vec::with_capacity(for_vars.len());
        let mut inner_env = env.clone();
        for v in for_vars {
            let Some(name) = binder_slot_name(&v.slot) else {
                self.em.note_unsupported("Tier-3 聚合投影含未展开的绑定符");
                return (Vec::new(), Vec::new());
            };
            inner_env.remove(name);
            var_names.push(name);
        }
        let rows = self.compile_rel(i, &inner_env, body);
        let mut unique = Vec::with_capacity(rows.len());
        for idx in 0..rows.len() {
            let mut parts = vec![rows[idx].guard.clone()];
            for prev in 0..idx {
                let col_eqs: Vec<String> = var_names
                    .iter()
                    .map(|&name| {
                        match sym_opt_dom_eq_checked(
                            rows[prev].bindings.get(name),
                            rows[idx].bindings.get(name),
                        ) {
                            Some(eq) => eq,
                            None => {
                                self.em.note_unsupported(format!(
                                    "Tier-3 聚合投影去重变量 `{name}` 含不支持类型"
                                ));
                                "false".to_string()
                            }
                        }
                    })
                    .collect();
                let col_refs: Vec<&str> = col_eqs.iter().map(String::as_str).collect();
                let same_tuple = smt_and_many(&col_refs);
                if same_tuple == "false" {
                    continue;
                }
                let dup = smt_and_many(&[&rows[prev].guard, &same_tuple]);
                if dup != "false" {
                    parts.push(format!("(not {dup})"));
                }
            }
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            let u = self.em.define_fun("t3_u", "Bool", &smt_and_many(&refs));
            unique.push(u);
        }
        (rows, unique)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoder::CedarAnchorPlan;
    use crate::sexpr::CedarScriptIndex;
    use dogwood_language::{PolicySchema, ServiceSchema, UNPINNED_EVENT_SCHEMA};

    fn minimal_universe() -> std::result::Result<EventUniverse, String> {
        let svc = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"namespace Demo { entity A; entity R; action "Go" appliesTo { principal: [A], resource: [R], context: { input: {} } }; }"#,
        )
        .map_err(|e| e.to_string())?;
        let bundle = CompiledDogwoodBundle::from_source(
            r#"permit(principal, action, resource);"#,
            &svc,
            &ps,
            &AnalysisConfig::default(),
        )
        .map_err(|e| e.to_string())?;
        Ok(EventUniverse::build(&[&bundle], bundle.envs()[0].env()))
    }

    #[test]
    fn s8_tier3_array_term_propagates_presence_and_preserves_unsupported()
    -> std::result::Result<(), String> {
        let univ = minimal_universe()?;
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
        bridge.ctx_vals.insert(
            vec!["input".into(), "bad".into()],
            SymVal::unsupported("unsupported extension"),
        );
        let mut cx = Tier3SideCx {
            em: &mut em,
            universe: &univ,
            bridge: &bridge,
            slots: &[],
            vis: &[],
            ranks: &[],
        };
        let empty = cx.compile_term(0, &BTreeMap::new(), &TemporalTerm::Array(vec![]));
        assert_eq!(empty.pres, "true");

        let opt_arr = cx.compile_term(
            0,
            &BTreeMap::new(),
            &TemporalTerm::Array(vec![TemporalTerm::ContextField(vec![
                "input".into(),
                "opt".into(),
            ])]),
        );
        assert_eq!(opt_arr.pres, "p_opt");

        let mixed = cx.compile_term(
            0,
            &BTreeMap::new(),
            &TemporalTerm::Array(vec![
                TemporalTerm::ContextField(vec!["input".into(), "missing".into()]),
                TemporalTerm::ContextField(vec!["input".into(), "bad".into()]),
            ]),
        );
        assert_eq!(mixed.pres, "false");
        assert!(mixed.unsupported_reason().is_some());
        assert!(!em.unsupported_reasons.is_empty());
        Ok(())
    }

    #[test]
    fn s17_tier3_rejects_unicode_above_0x2ffff() -> std::result::Result<(), String> {
        let univ = minimal_universe()?;
        let mut em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        let mut cx = Tier3SideCx {
            em: &mut em,
            universe: &univ,
            bridge: &bridge,
            slots: &[],
            vis: &[],
            ranks: &[],
        };

        let ok_str = cx.compile_term(
            0,
            &BTreeMap::new(),
            &TemporalTerm::String("ok-\u{2FFFF}".into()),
        );
        assert!(ok_str.unsupported_reason().is_none());
        assert!(cx.em.unsupported_reasons.is_empty());

        let bad_str = cx.compile_term(
            0,
            &BTreeMap::new(),
            &TemporalTerm::String("\u{30001}".into()),
        );
        assert!(bad_str.unsupported_reason().is_some());
        assert_eq!(cx.em.unsupported_reasons.len(), 1);

        let bad_ent = cx.compile_term(
            0,
            &BTreeMap::new(),
            &TemporalTerm::Entity {
                ty: "Demo::A".into(),
                id: "\u{30000}".into(),
            },
        );
        assert!(bad_ent.unsupported_reason().is_some());
        assert_eq!(em.unsupported_reasons.len(), 2);
        Ok(())
    }

    #[test]
    fn ap_b_perf5_tier3_since_precomputes_left_linearly_and_preserves_semantics()
    -> std::result::Result<(), String> {
        let svc = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .map_err(|e| e.to_string())?;
        let ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity A;
                entity R;
                action "Go" appliesTo { principal: [A], resource: [R], context: { input: {} } };
                action "Stop" appliesTo { principal: [A], resource: [R], context: { input: {} } };
            }
            "#,
        )
        .map_err(|e| e.to_string())?;
        let bundle = CompiledDogwoodBundle::from_source(
            r#"permit(principal, action, resource);"#,
            &svc,
            &ps,
            &AnalysisConfig::default(),
        )
        .map_err(|e| e.to_string())?;
        let univ = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let mut em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(
            &CedarAnchorPlan::default(),
            &CedarScriptIndex::default(),
            &mut em,
        );
        let k_steps = 5usize;
        let mut slots = Vec::with_capacity(k_steps + 1);
        let mut vis = Vec::with_capacity(k_steps + 1);
        let mut ranks = Vec::with_capacity(k_steps + 1);
        for j in 0..=k_steps {
            slots.push(Tier3SlotVars {
                active_var: "true".into(),
                ts_var: format!("ts_{j}"),
                event_slot: declare_event_slot(
                    &mut em,
                    &univ,
                    &format!("t3_e{j}"),
                    None,
                    false,
                    &bridge,
                    crate::config::MirrorMode::Strict,
                    "true",
                ),
            });
            vis.push(format!("v_{j}"));
            ranks.push(format!("r_{j}"));
        }
        let cond = dogwood_language::temporal_ast::parse_condition(
            r#"(!(Demo::Action::"Go"::request{})) since within 60s Demo::Action::"Go"::request{}"#,
        )
        .map_err(|e| e.to_string())?;

        let count_not_defs = |lines: &[String]| -> usize {
            lines
                .iter()
                .filter(|l| {
                    l.starts_with("(define-fun ")
                        && l.split_whitespace()
                            .nth(1)
                            .is_some_and(|name| name.contains("_t3_not_"))
                })
                .count()
        };

        let lines_before = em.lines.len();
        let mut cx = Tier3SideCx {
            em: &mut em,
            universe: &univ,
            bridge: &bridge,
            slots: &slots,
            vis: &vis,
            ranks: &ranks,
        };
        let compiled_bool = cx.compile_bool(k_steps, &BTreeMap::new(), &cond);
        assert_ne!(compiled_bool, "false");
        // Without precomputation, `!(Go)` would emit k*(k+1)/2 = 15 `t3_not` defs;
        // with per-step lazy precomputation, exactly `k_steps = 5` `t3_not` defs are emitted.
        assert_eq!(count_not_defs(&em.lines[lines_before..]), k_steps);

        let lines_rel = em.lines.len();
        let mut cx_rel = Tier3SideCx {
            em: &mut em,
            universe: &univ,
            bridge: &bridge,
            slots: &slots,
            vis: &vis,
            ranks: &ranks,
        };
        let rel_rows = cx_rel.compile_rel(k_steps, &BTreeMap::new(), &cond);
        assert_eq!(rel_rows.len(), 1);
        assert_eq!(count_not_defs(&em.lines[lines_rel..]), k_steps);

        // Unexpanded macro binder in `Tp` records `note_unsupported` without panicking.
        let bad_tp = Condition {
            span: cond.span,
            kind: ConditionKind::Tp {
                var: dogwood_language::temporal_ast::BinderSlot::ParamRef("p".into()),
            },
        };
        let mut cx_bad = Tier3SideCx {
            em: &mut em,
            universe: &univ,
            bridge: &bridge,
            slots: &slots,
            vis: &vis,
            ranks: &ranks,
        };
        assert_eq!(cx_bad.compile_bool(0, &BTreeMap::new(), &bad_tp), "false");
        assert!(!em.unsupported_reasons.is_empty());
        Ok(())
    }
}
