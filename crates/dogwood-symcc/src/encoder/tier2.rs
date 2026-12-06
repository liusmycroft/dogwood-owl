use std::collections::{BTreeMap, BTreeSet};

use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, Condition, ConditionKind, Predicate, Term as TemporalTerm,
    Type as TemporalType,
};

use crate::bundle::CompiledDogwoodBundle;
use crate::config::{AnalysisConfig, ClockDiscipline};
use crate::encoder::tier01::{canonical_agg_key, encode_cmp_checked};
use crate::encoder::{
    CedarBridge, EventUniverse, I64_MAX_STR, I64_MIN_STR, SmtEmitter, SymEventSlot, SymPayload,
    SymVal, clamp_i64_smt, declare_event_slot, parse_decimal_scaled, same_partition_key,
    side_event_ok, smt_and_many, smt_int, smt_or_many, smt_str, sym_dom_eq_checked,
};
use crate::tier::{
    BucketAgeRange, concrete_window_u64, match_let_bind, strip_formerly_tp,
    sum_var_bound_by_single_positive_pred,
};

/// Tier-2 年龄桶定义（支持非负年龄区间与 `Arrival` 未来时间戳桶）。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tier2Bucket {
    AgeRange(BucketAgeRange),
    FutureArrival,
}

impl Tier2Bucket {
    pub fn in_window(&self, w: u64) -> bool {
        match self {
            Self::AgeRange(r) => r.max_age <= w,
            Self::FutureArrival => false,
        }
    }
}

/// 单个重数槽在 SMT 中的变量描述（供 `witness.rs` 解码与时间分配）。
#[derive(Debug, Clone)]
pub struct Tier2SlotVars {
    pub mult_var: String,
    pub bucket_var: String,
    pub event_slot: SymEventSlot,
}

/// Tier-2 扁平重数编码产物元数据（供 `witness.rs` 具象化或签发 `SymbolicSatOverBudget`）。
#[derive(Debug, Clone)]
pub struct Tier2EncodedMeta {
    pub current_ts_var: String,
    pub current_slot: SymEventSlot,
    pub buckets: Vec<Tier2Bucket>,
    pub slots: Vec<Tier2SlotVars>,
}

/// 对扁平重数片段执行精确无量词 LIA 重数槽编码（支持单侧与 `ColdStart` 双侧共享槽）。
pub fn encode_tier2_flat_multiplicity(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    universe: &EventUniverse,
    num_slots: usize,
    max_total_history_override: Option<u64>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> Tier2EncodedMeta {
    encode_tier2_flat_multiplicity_with_windows(
        sides,
        universe,
        num_slots,
        max_total_history_override,
        &[],
        config,
        em,
    )
}

/// 附带额外年龄桶窗口端点的 Tier-2 扁平重数编码（供周界与配额查询复用）。
pub fn encode_tier2_flat_multiplicity_with_windows(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge)],
    universe: &EventUniverse,
    num_slots: usize,
    max_total_history_override: Option<u64>,
    extra_windows: &[u64],
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> Tier2EncodedMeta {
    let mut windows: BTreeSet<u64> = extra_windows.iter().copied().collect();
    for &(bundle, _) in sides {
        let mut stats = crate::tier::FlatFragmentStats::default();
        for leaf in bundle.executable_leaves() {
            let _ = crate::tier::analyze_flat_condition(&leaf.condition, &mut stats);
        }
        windows.extend(stats.windows);
    }
    let buckets = build_age_buckets(&windows, config.clock);

    // 1. 声明当前时间戳 s_n ∈ [i64::MIN, i64::MAX]。
    let current_ts_var = em.declare_const("t2_sn", "Int");
    em.assert(format!("(>= {current_ts_var} {I64_MIN_STR})"));
    em.assert(format!("(<= {current_ts_var} {I64_MAX_STR})"));
    em.query_value(current_ts_var.clone());

    // 2. 声明当前决策步事件槽 u_n（支持该动作下多个决策事件签名集合）。
    let current_slot = declare_event_slot(
        em,
        universe,
        "t2_cur",
        Some(&universe.current_decision_sigs),
        true,
        sides[0].1,
        config.mirror,
        "true",
    );

    // 3. 声明 S 个代表重数槽。
    let mut slots = Vec::with_capacity(num_slots);
    let mut mult_vars = Vec::with_capacity(num_slots);
    for l in 0..num_slots {
        let mult_var = em.declare_const(&format!("t2_m{l}"), "Int");
        em.assert(format!("(>= {mult_var} 0)"));
        em.query_value(mult_var.clone());

        let bucket_var = em.declare_const(&format!("t2_b{l}"), "Int");
        em.assert(format!("(>= {bucket_var} 0)"));
        em.assert(format!("(< {bucket_var} {})", buckets.len()));
        em.query_value(bucket_var.clone());

        let active = format!("(> {mult_var} 0)");
        let event_slot = declare_event_slot(
            em,
            universe,
            &format!("t2_s{l}"),
            None,
            false,
            sides[0].1,
            config.mirror,
            &active,
        );
        mult_vars.push(mult_var.clone());
        slots.push(Tier2SlotVars {
            mult_var,
            bucket_var,
            event_slot,
        });
    }

    // 4. 施加物理总重数硬上界 ∑ m_l <= M_phys（根除 mod 2^64 幽灵反例）。
    let cap = max_total_history_override
        .map_or(config.tier2.max_phys_history, |o| {
            o.min(config.tier2.max_phys_history)
        });
    if !mult_vars.is_empty() {
        let sum_m = if mult_vars.len() == 1 {
            mult_vars[0].clone()
        } else {
            format!("(+ {})", mult_vars.join(" "))
        };
        em.assert(format!("(<= {sum_m} {cap})"));
    }

    // 5. 施加各年龄桶容量上限约束。
    emit_bucket_capacity_constraints(&current_ts_var, &buckets, &slots, config.clock, em);

    // 6. 为每侧计算可见位并桥接全部适用时序叶（跨侧共享按位乘法缓存，单侧共享相同聚合结果）。
    let mut mul_cache: BTreeMap<(usize, String), String> = BTreeMap::new();
    for (side_idx, &(bundle, bridge)) in sides.iter().enumerate() {
        let o_n = side_event_ok(
            &current_slot,
            side_idx,
            universe,
            config.mirror,
            Some(bridge),
            em,
        );
        let pks = &universe.side_partition_keys[side_idx];
        let unlogged_iso = universe
            .side_unlogged_isolation
            .get(side_idx)
            .copied()
            .unwrap_or(false);
        let mut slot_vis = Vec::with_capacity(slots.len());
        for (l, sv) in slots.iter().enumerate() {
            let o_l = side_event_ok(
                &sv.event_slot,
                side_idx,
                universe,
                config.mirror,
                None,
                em,
            );
            let same_k = same_partition_key(&sv.event_slot, &current_slot, pks);
            let mult_pos = format!("(> {} 0)", sv.mult_var);
            let vis_raw = if unlogged_iso {
                let u_same = em.declare_const(&format!("t2_ulk_s{side_idx}_l{l}"), "Bool");
                em.query_value(u_same.clone());
                smt_and_many(&[&mult_pos, &o_l, &same_k, &u_same])
            } else {
                smt_and_many(&[&mult_pos, &o_l, &same_k])
            };
            let vis = em.define_fun(&format!("t2_v_s{side_idx}_l{l}"), "Bool", &vis_raw);
            slot_vis.push(vis);
        }

        let mut cx = Tier2SideCx {
            em,
            universe,
            bridge,
            buckets: &buckets,
            current_slot: &current_slot,
            current_vis: &o_n,
            slots: &slots,
            slot_vis: &slot_vis,
            mul_cache: &mut mul_cache,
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

    Tier2EncodedMeta {
        current_ts_var,
        current_slot,
        buckets,
        slots,
    }
}

pub(crate) fn build_age_buckets(windows: &BTreeSet<u64>, clock: ClockDiscipline) -> Vec<Tier2Bucket> {
    let mut out = Vec::new();
    let mut prev_hi: Option<u64> = None;
    for &w in windows {
        let lo = prev_hi.map_or(0, |p| p.saturating_add(1));
        if lo <= w {
            out.push(Tier2Bucket::AgeRange(BucketAgeRange {
                min_age: lo,
                max_age: w,
            }));
            prev_hi = Some(w);
        }
    }
    let tail_lo = prev_hi.map_or(0, |p| p.saturating_add(1));
    if prev_hi != Some(u64::MAX) {
        out.push(Tier2Bucket::AgeRange(BucketAgeRange {
            min_age: tail_lo,
            max_age: u64::MAX,
        }));
    }
    if clock == ClockDiscipline::Arrival {
        out.push(Tier2Bucket::FutureArrival);
    }
    out
}

pub(crate) fn emit_bucket_capacity_constraints(
    sn: &str,
    buckets: &[Tier2Bucket],
    slots: &[Tier2SlotVars],
    clock: ClockDiscipline,
    em: &mut SmtEmitter,
) {
    let max_valid_age = em.define_fun("t2_maxage", "Int", &format!("(- {sn} {I64_MIN_STR})"));
    let min_valid = if clock == ClockDiscipline::StrictTicks {
        1u64
    } else {
        0u64
    };
    for (bi, bucket) in buckets.iter().enumerate() {
        let avail_expr = match bucket {
            Tier2Bucket::AgeRange(r) => {
                let eff_lo = r.min_age.max(min_valid);
                let hi_lit = r.max_age.to_string();
                let eff_hi = em.define_fun(
                    &format!("t2_bhi{bi}"),
                    "Int",
                    &format!("(ite (< {hi_lit} {max_valid_age}) {hi_lit} {max_valid_age})"),
                );
                em.define_fun(
                    &format!("t2_bav{bi}"),
                    "Int",
                    &format!("(ite (> {eff_lo} {eff_hi}) 0 (+ (- {eff_hi} {eff_lo}) 1))"),
                )
            }
            Tier2Bucket::FutureArrival => {
                em.define_fun(&format!("t2_bav{bi}"), "Int", &format!("(- {I64_MAX_STR} {sn})"))
            }
        };

        if clock == ClockDiscipline::StrictTicks {
            let terms: Vec<String> = slots
                .iter()
                .map(|s| format!("(ite (= {} {bi}) {} 0)", s.bucket_var, s.mult_var))
                .collect();
            let used = if terms.len() == 1 {
                terms[0].clone()
            } else {
                format!("(+ {})", terms.join(" "))
            };
            em.assert(format!("(<= {used} {avail_expr})"));
        } else {
            for s in slots {
                em.assert(format!(
                    "(=> (and (> {} 0) (= {} {bi})) (> {avail_expr} 0))",
                    s.mult_var, s.bucket_var
                ));
            }
        }
    }
}

pub(crate) struct Tier2SideCx<'a> {
    pub(crate) em: &'a mut SmtEmitter,
    pub(crate) universe: &'a EventUniverse,
    pub(crate) bridge: &'a CedarBridge,
    pub(crate) buckets: &'a [Tier2Bucket],
    pub(crate) current_slot: &'a SymEventSlot,
    pub(crate) current_vis: &'a str,
    pub(crate) slots: &'a [Tier2SlotVars],
    pub(crate) slot_vis: &'a [String],
    pub(crate) mul_cache: &'a mut BTreeMap<(usize, String), String>,
    pub(crate) agg_cache: BTreeMap<String, SymVal>,
}

impl<'a> Tier2SideCx<'a> {
    pub(crate) fn bucket_in_window_expr(&self, bucket_var: &str, w: u64) -> String {
        let eqs: Vec<String> = self
            .buckets
            .iter()
            .enumerate()
            .filter(|(_, b)| b.in_window(w))
            .map(|(bi, _)| format!("(= {bucket_var} {bi})"))
            .collect();
        let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
        smt_or_many(&refs)
    }

    pub(crate) fn compile_cond(&mut self, cond: &Condition, let_env: &BTreeMap<String, SymVal>) -> String {
        match &cond.kind {
            ConditionKind::And { left, right } => {
                let l = self.compile_cond(left, let_env);
                let r = self.compile_cond(right, let_env);
                let combined = smt_and_many(&[&l, &r]);
                self.em.define_fun("t2_and", "Bool", &combined)
            }
            ConditionKind::Or { left, right } => {
                let l = self.compile_cond(left, let_env);
                let r = self.compile_cond(right, let_env);
                let combined = smt_or_many(&[&l, &r]);
                self.em.define_fun("t2_or", "Bool", &combined)
            }
            ConditionKind::Not { inner } => {
                let i = self.compile_cond(inner, let_env);
                self.em.define_fun("t2_not", "Bool", &format!("(not {i})"))
            }
            ConditionKind::Formerly { within, body } => {
                let Some(w) = concrete_window_u64(within) else {
                    return "false".to_string();
                };
                let mut disj = Vec::with_capacity(self.slots.len() + 1);
                let m0 = self.eval_single_event_bool(self.current_slot, body, let_env);
                disj.push(smt_and_many(&[self.current_vis, &m0]));
                for l in 0..self.slots.len() {
                    let in_w = self.bucket_in_window_expr(&self.slots[l].bucket_var, w);
                    let ml = self.eval_single_event_bool(&self.slots[l].event_slot, body, let_env);
                    disj.push(smt_and_many(&[&self.slot_vis[l], &in_w, &ml]));
                }
                let refs: Vec<&str> = disj.iter().map(String::as_str).collect();
                let res = smt_or_many(&refs);
                self.em.define_fun("t2_f", "Bool", &res)
            }
            ConditionKind::Predicate(_) => {
                let m0 = self.eval_single_event_bool(self.current_slot, cond, let_env);
                smt_and_many(&[self.current_vis, &m0])
            }
            ConditionKind::Comparison { op, left, right } => {
                let lv = self.compile_term(left, let_env);
                let rv = self.compile_term(right, let_env);
                let expr = match encode_cmp_checked(*op, &lv, &rv, None) {
                    Some(e) => e,
                    None => {
                        self.em.note_unsupported(format!(
                            "Tier-2 比较算子 {op:?} 含暂不支持的复合或扩展类型"
                        ));
                        "false".to_string()
                    }
                };
                self.em.define_fun("t2_cmp", "Bool", &expr)
            }
            ConditionKind::Exists { var, body } => {
                if let Some((expr, rest)) = match_let_bind(var.name(), body) {
                    let val = self.compile_term(expr, let_env);
                    let mut next = let_env.clone();
                    next.insert(var.name().to_string(), val);
                    self.compile_cond(rest, &next)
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
            TemporalTerm::String(s) => SymVal::present_string(smt_str(s)),
            TemporalTerm::Decimal(d) => parse_decimal_scaled(d)
                .map(|v| SymVal::present_decimal(smt_int(v)))
                .unwrap_or_else(SymVal::absent),
            TemporalTerm::Entity { ty, id } => SymVal::present_entity(smt_str(ty), smt_str(id)),
            TemporalTerm::ContextField(p) => {
                let v = self.bridge.resolve_context_path(p);
                if let Some(reason) = v.unsupported_reason() {
                    self.em.note_unsupported(reason.to_string());
                }
                v
            }
            TemporalTerm::ScopeField(p) => {
                let v = self.bridge.resolve_scope_path(p);
                if let Some(reason) = v.unsupported_reason() {
                    self.em.note_unsupported(reason.to_string());
                }
                v
            }
            TemporalTerm::Var(v) => let_env.get(v).cloned().unwrap_or_else(SymVal::absent),
            TemporalTerm::Agg(agg) => self.compile_agg(agg, let_env),
            TemporalTerm::Array(items) => {
                let vals: Vec<SymVal> = items
                    .iter()
                    .map(|item| self.compile_term(item, let_env))
                    .collect();
                SymVal {
                    pres: "true".to_string(),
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
                    let clamped = self.em.define_fun("t2_ar", "Int", &clamp_i64_smt(&raw));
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
                    .note_unsupported(format!("Tier-2 暂不支持的时序项 {other:?}"));
                SymVal::unsupported(format!("{other:?}"))
            }
        }
    }

    fn compile_agg(&mut self, agg: &AggExpr, let_env: &BTreeMap<String, SymVal>) -> SymVal {
        let cache_key = canonical_agg_key(agg, let_env, &BTreeSet::new());
        if let Some(cached) = self.agg_cache.get(&cache_key) {
            return cached.clone();
        }
        let result = match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                let Some(tp) = for_vars.first() else {
                    return SymVal::present_int("0".into());
                };
                let Some((w, inner)) = strip_formerly_tp(body, tp.name()) else {
                    return SymVal::present_int("0".into());
                };
                let m0 = self.eval_single_event_bool(self.current_slot, inner, let_env);
                let p0 = smt_and_many(&[self.current_vis, &m0]);
                let mut sum_terms = vec![format!("(ite {p0} 1 0)")];
                for l in 0..self.slots.len() {
                    let in_w = self.bucket_in_window_expr(&self.slots[l].bucket_var, w);
                    let ml = self.eval_single_event_bool(&self.slots[l].event_slot, inner, let_env);
                    let pl = smt_and_many(&[&self.slot_vis[l], &in_w, &ml]);
                    sum_terms.push(format!("(ite {pl} {} 0)", self.slots[l].mult_var));
                }
                let raw = if sum_terms.len() == 1 {
                    sum_terms[0].clone()
                } else {
                    format!("(+ {})", sum_terms.join(" "))
                };
                let cnt = self.em.define_fun("t2_cnt", "Int", &raw);
                SymVal::present_int(cnt)
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                let Some(tp_v) = for_vars.iter().find(|v| v.ty == TemporalType::Timepoint) else {
                    return SymVal::present_int("0".into());
                };
                let Some((w, inner)) = strip_formerly_tp(body, tp_v.name()) else {
                    return SymVal::present_int("0".into());
                };
                let bname = bound_var.name();
                let mut sum_terms = Vec::with_capacity(self.slots.len() + 1);

                // 当前决策步贡献。
                let (m0, v0) = self.eval_single_event_with_var(self.current_slot, inner, bname, let_env);
                if let SymPayload::Int { smt: x0, .. } = &v0.payload {
                    let p0 = smt_and_many(&[self.current_vis, &m0, &v0.pres]);
                    sum_terms.push(format!("(ite {p0} {x0} 0)"));
                }

                // 各代表重数槽贡献：按 `(slot_idx, x_smt)` 复用 64 位纯 LIA 位分解乘积。
                for l in 0..self.slots.len() {
                    let in_w = self.bucket_in_window_expr(&self.slots[l].bucket_var, w);
                    let (ml, vl) = self.eval_single_event_with_var(
                        &self.slots[l].event_slot,
                        inner,
                        bname,
                        let_env,
                    );
                    if let SymPayload::Int { smt: xl, .. } = &vl.payload {
                        let pl = smt_and_many(&[&self.slot_vis[l], &in_w, &ml, &vl.pres]);
                        let mkey = (l, xl.clone());
                        let prod = if let Some(cached) = self.mul_cache.get(&mkey) {
                            cached.clone()
                        } else {
                            let p = emit_lia_mul_i64(&self.slots[l].mult_var, xl, self.em);
                            self.mul_cache.insert(mkey, p.clone());
                            p
                        };
                        sum_terms.push(format!("(ite {pl} {prod} 0)"));
                    }
                }
                let raw = match sum_terms.len() {
                    0 => "0".to_string(),
                    1 => sum_terms[0].clone(),
                    _ => format!("(+ {})", sum_terms.join(" ")),
                };
                let unclamped = self.em.define_fun("t2_sumraw", "Int", &raw);
                let clamped = self
                    .em
                    .define_fun("t2_sum", "Int", &clamp_i64_smt(&unclamped));
                SymVal::present_int(clamped)
            }
            AggExprKind::Call(_) => SymVal::present_int("0".into()),
        };
        self.agg_cache.insert(cache_key, result.clone());
        result
    }

    fn eval_single_event_bool(
        &mut self,
        slot: &SymEventSlot,
        cond: &Condition,
        env: &BTreeMap<String, SymVal>,
    ) -> String {
        self.eval_single_event_with_var(slot, cond, "", env).0
    }

    /// 在单个事件槽上求值单事件条件，同时提取目标绑定变量 `target_var`（供 `Sum` 读取）。
    fn eval_single_event_with_var(
        &mut self,
        slot: &SymEventSlot,
        cond: &Condition,
        target_var: &str,
        env: &BTreeMap<String, SymVal>,
    ) -> (String, SymVal) {
        let mut local_env = env.clone();
        let guard = self.eval_single_event_mut(slot, cond, target_var, &mut local_env);
        let bound = if target_var.is_empty() {
            SymVal::absent()
        } else {
            local_env.get(target_var).cloned().unwrap_or_else(SymVal::absent)
        };
        (guard, bound)
    }

    fn eval_single_event_mut(
        &mut self,
        slot: &SymEventSlot,
        cond: &Condition,
        target_var: &str,
        env: &mut BTreeMap<String, SymVal>,
    ) -> String {
        match &cond.kind {
            ConditionKind::Predicate(p) => self.match_pred_on_slot(slot, p, target_var, env),
            ConditionKind::And { left, right } => {
                // 若右支正谓词先绑定目标变量而左支仅过滤，先求值右支再求值左支。
                let right_binds_first = !target_var.is_empty()
                    && !env.contains_key(target_var)
                    && !sum_var_bound_by_single_positive_pred(left, target_var)
                    && sum_var_bound_by_single_positive_pred(right, target_var);
                if right_binds_first {
                    let rg = self.eval_single_event_mut(slot, right, target_var, env);
                    let lg = self.eval_single_event_mut(slot, left, target_var, env);
                    smt_and_many(&[&lg, &rg])
                } else {
                    let lg = self.eval_single_event_mut(slot, left, target_var, env);
                    let rg = self.eval_single_event_mut(slot, right, target_var, env);
                    smt_and_many(&[&lg, &rg])
                }
            }
            ConditionKind::Or { left, right } => {
                let mut e1 = env.clone();
                let lg = self.eval_single_event_mut(slot, left, target_var, &mut e1);
                let mut e2 = env.clone();
                let rg = self.eval_single_event_mut(slot, right, target_var, &mut e2);
                if !target_var.is_empty()
                    && let Some(merged) = ite_merge_sym_val(
                        &lg,
                        &rg,
                        e1.get(target_var),
                        e2.get(target_var),
                        self.em,
                    )
                {
                    env.insert(target_var.to_string(), merged);
                }
                smt_or_many(&[&lg, &rg])
            }
            ConditionKind::Not { inner } => {
                let mut sub = env.clone();
                let g = self.eval_single_event_mut(slot, inner, target_var, &mut sub);
                format!("(not {g})")
            }
            ConditionKind::Comparison { op, left, right } => {
                let lv = self.compile_term(left, env);
                let rv = self.compile_term(right, env);
                match encode_cmp_checked(*op, &lv, &rv, None) {
                    Some(e) => e,
                    None => {
                        self.em.note_unsupported(format!(
                            "Tier-2 单事件比较 {op:?} 含暂不支持的复合或扩展类型"
                        ));
                        "false".to_string()
                    }
                }
            }
            _ => "false".to_string(),
        }
    }

    fn match_pred_on_slot(
        &mut self,
        slot: &SymEventSlot,
        p: &Predicate,
        target_var: &str,
        env: &mut BTreeMap<String, SymVal>,
    ) -> String {
        let Some(sig) = self.universe.find_sig(&p.namespace, &p.action, &p.kind) else {
            return "false".to_string();
        };
        let head_eq = slot.matches_sig(sig.id);
        if head_eq == "false" {
            return "false".to_string();
        }
        let mut conds = vec![head_eq];
        let mut new_binds: BTreeMap<String, SymVal> = BTreeMap::new();
        for arg in &p.args {
            let fval = slot.field_val(&arg.field_path());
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
                                self.em
                                    .note_unsupported(format!("Tier-2 谓词变量 `{name}` 含不支持类型"));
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
                                "Tier-2 谓词字段 `{}` 比较含不支持类型",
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

/// 纯 LIA 64 位有符号整数乘法：$m \cdot x = \sum_{t=0}^{62} 2^t \operatorname{ite}(d_t, m, 0) - 2^{63} \operatorname{ite}(d_{63}, m, 0)$。
pub(crate) fn emit_lia_mul_i64(mult_var: &str, x_smt: &str, em: &mut SmtEmitter) -> String {
    if let Ok(c) = x_smt.parse::<i64>() {
        return if c == 0 {
            "0".to_string()
        } else if c == 1 {
            mult_var.to_string()
        } else {
            format!("(* {} {mult_var})", smt_int(c))
        };
    }
    let mut x_bits = Vec::with_capacity(64);
    let mut p_bits = Vec::with_capacity(64);
    for t in 0..64u32 {
        let d = em.declare_const(&format!("bit{t}"), "Bool");
        if t < 63 {
            let w = 1u64 << t;
            x_bits.push(format!("(ite {d} {w} 0)"));
            p_bits.push(format!("(ite {d} (* {w} {mult_var}) 0)"));
        } else {
            x_bits.push(format!("(ite {d} {I64_MIN_STR} 0)"));
            p_bits.push(format!("(ite {d} (* {I64_MIN_STR} {mult_var}) 0)"));
        }
    }
    let guard = format!("(and (not (= {mult_var} 0)) (not (= {mult_var} 1)))");
    em.assert(format!("(=> {guard} (= {x_smt} (+ {})))", x_bits.join(" ")));
    em.define_fun(
        "t2_prod",
        "Int",
        &format!(
            "(ite (= {mult_var} 0) 0 (ite (= {mult_var} 1) {x_smt} (+ {})))",
            p_bits.join(" ")
        ),
    )
}

/// 按左支守卫 `lg` 与右支守卫 `rg` 合并 `Or` 分支中的绑定符号值 `(ite lg v1 v2)`。
fn ite_merge_sym_val(
    lg: &str,
    rg: &str,
    v1: Option<&SymVal>,
    v2: Option<&SymVal>,
    em: &mut SmtEmitter,
) -> Option<SymVal> {
    match (v1, v2) {
        (None, None) => None,
        (Some(a), None) => Some(SymVal {
            pres: smt_and_many(&[lg, &a.pres]),
            payload: a.payload.clone(),
        }),
        (None, Some(b)) => Some(SymVal {
            pres: smt_and_many(&[&format!("(not {lg})"), rg, &b.pres]),
            payload: b.payload.clone(),
        }),
        (Some(a), Some(b)) => {
            if a == b {
                return Some(a.clone());
            }
            let pres = em.define_fun("t2_orp", "Bool", &format!("(ite {lg} {} {})", a.pres, b.pres));
            let payload = match (&a.payload, &b.payload) {
                (SymPayload::Int { smt: s1, .. }, SymPayload::Int { smt: s2, .. }) => {
                    let s = em.define_fun("t2_orv", "Int", &format!("(ite {lg} {s1} {s2})"));
                    SymPayload::Int {
                        smt: s,
                        known_slot: None,
                    }
                }
                (SymPayload::Decimal(s1), SymPayload::Decimal(s2)) => {
                    let s = em.define_fun("t2_orv", "Int", &format!("(ite {lg} {s1} {s2})"));
                    SymPayload::Decimal(s)
                }
                (SymPayload::Bool(s1), SymPayload::Bool(s2)) => {
                    let s = em.define_fun("t2_orv", "Bool", &format!("(ite {lg} {s1} {s2})"));
                    SymPayload::Bool(s)
                }
                (SymPayload::String(s1), SymPayload::String(s2)) => {
                    let s = em.define_fun("t2_orv", "String", &format!("(ite {lg} {s1} {s2})"));
                    SymPayload::String(s)
                }
                (
                    SymPayload::Entity { ty: t1, eid: e1 },
                    SymPayload::Entity { ty: t2, eid: e2 },
                ) => {
                    let ty = em.define_fun("t2_orty", "String", &format!("(ite {lg} {t1} {t2})"));
                    let eid = em.define_fun("t2_oreid", "String", &format!("(ite {lg} {e1} {e2})"));
                    SymPayload::Entity { ty, eid }
                }
                _ => {
                    em.note_unsupported("Tier-2 Or 分支绑定载荷类型不兼容");
                    SymPayload::Unsupported("Or 分支绑定类型不兼容".into())
                }
            };
            Some(SymVal { pres, payload })
        }
    }
}
