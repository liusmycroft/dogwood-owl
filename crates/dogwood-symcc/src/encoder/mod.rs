pub mod bapa_distinct;
pub mod clock_monitor;
pub mod parikh;
pub mod rhai_compiler;
pub mod tier01;
pub mod tier2;
pub mod tier3;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::sync::{Arc, Mutex, OnceLock};

use cedar_policy::RequestEnv;
use cedar_policy_core::validator::types::{Attributes, EntityKind, Type as ValType};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::temporal_ast::{AggExprKind, Condition, ConditionKind, Term as TemporalTerm};
use dogwood_language::{
    Arg as ProviderArg, EventFieldType, EventPin, EventPinRoot, EventSignature, Implementation,
    ParamType, ProviderField,
};
use smol_str::SmolStr;

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle};
use crate::config::{AnalysisConfig, EngineMode, MirrorMode};
use crate::encoder::rhai_compiler::{
    PointwiseProviderCache, RhaiCompileOutcome, RhaiExpr, RhaiSmtArg, RhaiTy, emit_rhai_fn_smt,
    rhai_fn_prefers_bv64, try_compile_provider_field, try_emit_rhai_fn_bv64_smt,
};
use crate::sexpr::{
    CedarScriptIndex, encode_smt_string, entity_literal_smt, has_unsupported_smt_unicode,
};
use crate::solver::{DOGWOOD_ANCHOR_PREFIX, DOGWOOD_EXT_PREFIX};
use crate::witness::{ProviderArgPath, ProviderModelTier, normalize_provider_arg_path};

pub const I64_MIN_STR: &str = "(- 9223372036854775808)";
pub const I64_MAX_STR: &str = "9223372036854775807";

/// 跨签名或跨侧 `TemporalSort` 判别式冲突记录：`(字段路径, [(签名 ID, 声明 sort)])`。
pub type TrackedFieldSortCollision = (Vec<String>, Vec<(usize, TemporalSort)>);

/// 时序编码器内部使用的强类型标量 sort。
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TemporalSort {
    Bool,
    Int,
    Decimal,
    String,
    /// 实体值由 `(ty: String, eid: String)` 构成；若已知允许类型集合，记录于 `allowed_types`。
    Entity {
        allowed_types: Vec<String>,
    },
}

/// 符号时序值载荷。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymPayload {
    Bool(String),
    Int {
        smt: String,
        /// 若来源于 `tp(x)`，记录已知槽位索引以在编译期剪枝不相等分支。
        known_slot: Option<usize>,
    },
    Decimal(String),
    String(String),
    Entity {
        ty: String,
        eid: String,
    },
    /// 复合记录值（按字段名保存子值与各自在场位）。
    Record(BTreeMap<String, SymVal>),
    /// Cedar 符号集合（保留 SMT 表达式、元素 sort 与元素类型）。
    SmtSet {
        smt: String,
        elem_sort: String,
        elem_ty: TermType,
    },
    /// 有限元素集合（来自时序数组字面量）。
    FiniteSet(Vec<SymVal>),
    /// 暂不支持精确编码的复杂或扩展类型，严禁静默折叠为 `Absent`。
    Unsupported(String),
    Absent,
}

/// 带在场位的符号时序值。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymVal {
    pub pres: String,
    pub payload: SymPayload,
}

impl SymVal {
    pub fn absent() -> Self {
        Self {
            pres: "false".to_string(),
            payload: SymPayload::Absent,
        }
    }

    pub fn present_bool(smt: String) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::Bool(smt),
        }
    }

    pub fn present_int(smt: String) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::Int {
                smt,
                known_slot: None,
            },
        }
    }

    pub fn present_slot_rank(smt: String, slot: usize) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::Int {
                smt,
                known_slot: Some(slot),
            },
        }
    }

    pub fn present_decimal(smt: String) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::Decimal(smt),
        }
    }

    pub fn present_string(smt: String) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::String(smt),
        }
    }

    pub fn present_entity(ty: String, eid: String) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::Entity { ty, eid },
        }
    }

    pub fn unsupported(reason: impl Into<String>) -> Self {
        Self {
            pres: "true".to_string(),
            payload: SymPayload::Unsupported(reason.into()),
        }
    }

    pub fn is_statically_absent(&self) -> bool {
        self.pres == "false" || matches!(self.payload, SymPayload::Absent)
    }

    pub fn unsupported_reason(&self) -> Option<&str> {
        match &self.payload {
            SymPayload::Unsupported(r) => Some(r.as_str()),
            SymPayload::Record(fields) => fields.values().find_map(SymVal::unsupported_reason),
            SymPayload::FiniteSet(items) => items.iter().find_map(SymVal::unsupported_reason),
            _ => None,
        }
    }
}

/// 生成有符号 64 位整数 SMT 字面量文本。
pub fn smt_int(v: i64) -> String {
    if v < 0 {
        format!("(- {})", (v as i128).unsigned_abs())
    } else {
        v.to_string()
    }
}

/// 生成 SMT 字符串字面量文本。
pub fn smt_str(s: &str) -> String {
    format!("\"{}\"", encode_smt_string(s))
}

/// 生成 64 位有符号整数裁剪表达式 `clamp_64(expr)`。
pub fn clamp_i64_smt(expr: &str) -> String {
    format!(
        "(ite (< {expr} {I64_MIN_STR}) {I64_MIN_STR} (ite (> {expr} {I64_MAX_STR}) {I64_MAX_STR} {expr}))"
    )
}

/// 解析 Cedar decimal 字符串为 `10^4` 定点 `i64`。
pub fn parse_decimal_scaled(s: &str) -> Option<i64> {
    let (int_str, frac_str) = s.split_once('.')?;
    if frac_str.is_empty() || frac_str.len() > 4 || !frac_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let neg = int_str.starts_with('-');
    let digits = int_str.strip_prefix('-').unwrap_or(int_str);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let whole: i128 = int_str.parse().ok()?;
    let scale = 10i128.pow(4 - frac_str.len() as u32);
    let frac: i128 = frac_str.parse::<i128>().ok()?.checked_mul(scale)?;
    let scaled_whole = whole.checked_mul(10_000)?;
    let total = if neg {
        scaled_whole.checked_sub(frac)?
    } else {
        scaled_whole.checked_add(frac)?
    };
    i64::try_from(total).ok()
}

/// 两个符号时序值的受检 `dom_eq`：遇到不支持的复合或扩展类型返回 `None` 供上层保守回退。
pub fn sym_dom_eq_checked(a: &SymVal, b: &SymVal) -> Option<String> {
    if a.unsupported_reason().is_some() || b.unsupported_reason().is_some() {
        return None;
    }
    if a.is_statically_absent() || b.is_statically_absent() {
        return Some("false".to_string());
    }
    let payload_eq = sym_payload_eq_checked(&a.payload, &b.payload)?;
    if payload_eq == "false" {
        return Some("false".to_string());
    }
    Some(smt_and_many(&[&a.pres, &b.pres, &payload_eq]))
}

/// 两个符号时序值的 `dom_eq` 谓词（双方均须在场且同类型同值）。
pub fn sym_dom_eq(a: &SymVal, b: &SymVal) -> String {
    sym_dom_eq_checked(a, b).unwrap_or_else(|| "false".to_string())
}

/// 两个符号时序值的受检载荷相等（不检查顶层 `pres`）；不支持的跨类型集合比较返回 `None`。
pub fn sym_payload_eq_checked(a: &SymPayload, b: &SymPayload) -> Option<String> {
    match (a, b) {
        (SymPayload::Unsupported(_), _) | (_, SymPayload::Unsupported(_)) => None,
        (SymPayload::Bool(x), SymPayload::Bool(y))
        | (SymPayload::Decimal(x), SymPayload::Decimal(y))
        | (SymPayload::String(x), SymPayload::String(y)) => Some(if x == y {
            "true".to_string()
        } else {
            format!("(= {x} {y})")
        }),
        (
            SymPayload::Int {
                smt: x,
                known_slot: sx,
            },
            SymPayload::Int {
                smt: y,
                known_slot: sy,
            },
        ) => {
            if let (Some(a_slot), Some(b_slot)) = (sx, sy) {
                return Some(if a_slot == b_slot {
                    "true".to_string()
                } else {
                    "false".to_string()
                });
            }
            Some(if x == y {
                "true".to_string()
            } else {
                format!("(= {x} {y})")
            })
        }
        (SymPayload::Entity { ty: t1, eid: e1 }, SymPayload::Entity { ty: t2, eid: e2 }) => {
            let ty_eq = if t1 == t2 {
                "true".to_string()
            } else {
                format!("(= {t1} {t2})")
            };
            let eid_eq = if e1 == e2 {
                "true".to_string()
            } else {
                format!("(= {e1} {e2})")
            };
            Some(smt_and_many(&[&ty_eq, &eid_eq]))
        }
        (SymPayload::Record(m1), SymPayload::Record(m2)) => {
            let mut keys: BTreeSet<&String> = BTreeSet::new();
            keys.extend(m1.keys());
            keys.extend(m2.keys());
            let mut eqs = Vec::with_capacity(keys.len());
            for k in keys {
                eqs.push(sym_opt_dom_eq_checked(m1.get(k), m2.get(k))?);
            }
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            Some(smt_and_many(&refs))
        }
        (
            SymPayload::SmtSet {
                smt: s1,
                elem_sort: es1,
                elem_ty: et1,
            },
            SymPayload::SmtSet {
                smt: s2,
                elem_sort: es2,
                elem_ty: et2,
            },
        ) => {
            if es1 == es2 && et1 == et2 {
                Some(if s1 == s2 {
                    "true".to_string()
                } else {
                    format!("(= {s1} {s2})")
                })
            } else {
                None
            }
        }
        (SymPayload::FiniteSet(xs), SymPayload::FiniteSet(ys)) => {
            let mut parts = Vec::with_capacity(xs.len() + ys.len());
            for x in xs {
                let mut hit = Vec::with_capacity(ys.len());
                for y in ys {
                    hit.push(sym_dom_eq_checked(x, y)?);
                }
                let refs: Vec<&str> = hit.iter().map(String::as_str).collect();
                let rhs = smt_or_many(&refs);
                parts.push(if x.pres == "true" {
                    rhs
                } else {
                    format!("(=> {} {rhs})", x.pres)
                });
            }
            for y in ys {
                let mut hit = Vec::with_capacity(xs.len());
                for x in xs {
                    hit.push(sym_dom_eq_checked(y, x)?);
                }
                let refs: Vec<&str> = hit.iter().map(String::as_str).collect();
                let rhs = smt_or_many(&refs);
                parts.push(if y.pres == "true" {
                    rhs
                } else {
                    format!("(=> {} {rhs})", y.pres)
                });
            }
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            Some(smt_and_many(&refs))
        }
        (
            SymPayload::SmtSet {
                smt,
                elem_sort,
                elem_ty,
            },
            SymPayload::FiniteSet(items),
        )
        | (
            SymPayload::FiniteSet(items),
            SymPayload::SmtSet {
                smt,
                elem_sort,
                elem_ty,
            },
        ) => {
            let constructed = build_smt_set_from_finite(items, elem_sort, elem_ty)?;
            Some(format!("(= {smt} {constructed})"))
        }
        _ => Some("false".to_string()),
    }
}

fn build_smt_set_from_finite(
    items: &[SymVal],
    elem_sort: &str,
    elem_ty: &TermType,
) -> Option<String> {
    let empty = format!("(as set.empty (Set {elem_sort}))");
    let mut acc = empty.clone();
    for item in items {
        if item.unsupported_reason().is_some() {
            return None;
        }
        if item.is_statically_absent() {
            continue;
        }
        let elem_smt = match (&item.payload, elem_ty) {
            (SymPayload::Bool(s), TermType::Bool) | (SymPayload::String(s), TermType::String) => {
                s.clone()
            }
            (SymPayload::Int { smt, .. }, TermType::Bitvec { n }) if n.get() == 64 => {
                format!("((_ int_to_bv 64) {smt})")
            }
            (
                SymPayload::Decimal(s),
                TermType::Ext {
                    xty: cedar_policy_symcc::type_abbrevs::ExtType::Decimal,
                },
            ) => format!("(Decimal ((_ int_to_bv 64) {s}))"),
            _ => return None,
        };
        let sing = format!("(set.singleton {elem_smt})");
        let piece = if item.pres == "true" {
            sing
        } else {
            format!("(ite {} {sing} {empty})", item.pres)
        };
        acc = if acc == empty {
            piece
        } else {
            format!("(set.union {acc} {piece})")
        };
    }
    Some(acc)
}

/// 可选列投影去重相等（受检版）：遇到不支持类型返回 `None`。
pub fn sym_opt_dom_eq_checked(a: Option<&SymVal>, b: Option<&SymVal>) -> Option<String> {
    match (a, b) {
        (None, None) => Some("true".to_string()),
        (Some(x), None) => {
            if x.unsupported_reason().is_some() {
                return None;
            }
            Some(format!("(not {})", x.pres))
        }
        (None, Some(y)) => {
            if y.unsupported_reason().is_some() {
                return None;
            }
            Some(format!("(not {})", y.pres))
        }
        (Some(x), Some(y)) => {
            let both_eq = sym_dom_eq_checked(x, y)?;
            let both_abs =
                smt_and_many(&[&format!("(not {})", x.pres), &format!("(not {})", y.pres)]);
            Some(smt_or_many(&[&both_abs, &both_eq]))
        }
    }
}

/// 可选列投影去重相等（双方均缺席或双方均在场且 `dom_eq`）。
pub fn sym_opt_dom_eq(a: Option<&SymVal>, b: Option<&SymVal>) -> String {
    sym_opt_dom_eq_checked(a, b).unwrap_or_else(|| "false".to_string())
}

pub fn smt_and_many(parts: &[&str]) -> String {
    let mut kept: Vec<&str> = Vec::new();
    for &p in parts {
        if p == "false" {
            return "false".to_string();
        }
        if p != "true" {
            kept.push(p);
        }
    }
    match kept.len() {
        0 => "true".to_string(),
        1 => kept[0].to_string(),
        _ => format!("(and {})", kept.join(" ")),
    }
}

pub fn smt_or_many(parts: &[&str]) -> String {
    let mut kept: Vec<&str> = Vec::new();
    for &p in parts {
        if p == "true" {
            return "true".to_string();
        }
        if p != "false" {
            kept.push(p);
        }
    }
    match kept.len() {
        0 => "false".to_string(),
        1 => kept[0].to_string(),
        _ => format!("(or {})", kept.join(" ")),
    }
}

/// 增量生成唯一 `dw_q<frame_id>_*` SMT 语句并登记 `get-value` 列表。
#[derive(Debug, Default)]
pub struct SmtEmitter {
    pub frame_id: u64,
    pub lines: Vec<String>,
    pub value_queries: Vec<String>,
    /// 编码期间遇见的暂不支持类型或算子说明（非空时精确/有界层须保守返回 `Unknown`）。
    pub unsupported_reasons: Vec<String>,
    next_id: usize,
    bv_to_int: BTreeMap<String, String>,
    int_to_bv: BTreeMap<String, String>,
    int_bridge_line_idx: BTreeMap<String, usize>,
    bridged_int_peers: BTreeMap<String, Vec<String>>,
    shared_event_contexts: BTreeSet<(String, String)>,
}

impl SmtEmitter {
    pub fn new(frame_id: u64) -> Self {
        Self {
            frame_id,
            lines: Vec::new(),
            value_queries: Vec::new(),
            unsupported_reasons: Vec::new(),
            next_id: 0,
            bv_to_int: BTreeMap::new(),
            int_to_bv: BTreeMap::new(),
            int_bridge_line_idx: BTreeMap::new(),
            bridged_int_peers: BTreeMap::new(),
            shared_event_contexts: BTreeSet::new(),
        }
    }

    pub(crate) fn record_shared_event_contexts(&mut self, a_ctx: &str, b_ctx: &str) {
        let pair = if a_ctx <= b_ctx {
            (a_ctx.to_string(), b_ctx.to_string())
        } else {
            (b_ctx.to_string(), a_ctx.to_string())
        };
        self.shared_event_contexts.insert(pair);
    }

    pub(crate) fn are_shared_event_contexts(&self, a_ctx: &str, b_ctx: &str) -> bool {
        if a_ctx == b_ctx {
            return true;
        }
        let pair = if a_ctx <= b_ctx {
            (a_ctx.to_string(), b_ctx.to_string())
        } else {
            (b_ctx.to_string(), a_ctx.to_string())
        };
        self.shared_event_contexts.contains(&pair)
    }

    pub fn record_bv_int_bridge(&mut self, bv_expr: &str, int_var: &str) {
        self.bv_to_int
            .insert(bv_expr.to_string(), int_var.to_string());
        self.int_to_bv
            .insert(int_var.to_string(), bv_expr.to_string());
    }

    fn record_bv_int_bridge_at(&mut self, bv_expr: &str, int_var: &str, line_idx: usize) {
        self.record_bv_int_bridge(bv_expr, int_var);
        self.int_bridge_line_idx
            .insert(int_var.to_string(), line_idx);
    }

    fn record_int_bridge_peer(&mut self, a: &str, b: &str) {
        if a == b {
            return;
        }
        let ea = self.bridged_int_peers.entry(a.to_string()).or_default();
        if !ea.iter().any(|x| x == b) {
            ea.push(b.to_string());
        }
        let eb = self.bridged_int_peers.entry(b.to_string()).or_default();
        if !eb.iter().any(|x| x == a) {
            eb.push(a.to_string());
        }
    }

    pub fn bridged_int_of_bv(&self, bv_expr: &str) -> Option<&str> {
        self.bv_to_int.get(bv_expr).map(String::as_str)
    }

    pub fn bridged_bv_of_int(&self, int_var: &str) -> Option<&str> {
        self.int_to_bv.get(int_var).map(String::as_str)
    }

    /// 将已发出的 `(= iv (sbv_to_int bv))` 桥接断言切换为逻辑等价的 `(= bv ((_ int2bv 64) iv))`
    /// （二者在 `[i64::MIN, i64::MAX]` 上为精确补码双射），用于纯 Rhai 静态编译入参与绑定 `pin`
    /// 的 `Long`/`Decimal` 字段，并同步切换跨侧配对的整型桥接变量，避免 `cvc5 1.4.2` 混合
    /// `sbv_to_int` 与整数算术时超时，同时保持未引用字段沿用默认 `sbv_to_int`。
    pub fn prefer_int2bv_bridge(&mut self, int_var: &str) {
        let mut stack = vec![int_var.to_string()];
        let mut visited = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(bv_expr) = self.int_to_bv.get(&cur).cloned() {
                let old_line = format!("(assert (= {cur} (sbv_to_int {bv_expr})))");
                let new_line = format!("(assert (= {bv_expr} ((_ int2bv 64) {cur})))");
                let updated_fast = self
                    .int_bridge_line_idx
                    .get(&cur)
                    .copied()
                    .and_then(|idx| self.lines.get_mut(idx))
                    .is_some_and(|slot| {
                        if *slot == old_line {
                            *slot = new_line.clone();
                            true
                        } else {
                            *slot == new_line
                        }
                    });
                if !updated_fast {
                    for line in &mut self.lines {
                        if *line == old_line {
                            *line = new_line.clone();
                        }
                    }
                }
            }
            if let Some(peers) = self.bridged_int_peers.get(&cur) {
                for p in peers {
                    if !visited.contains(p) {
                        stack.push(p.clone());
                    }
                }
            }
        }
    }

    pub fn note_unsupported(&mut self, reason: impl Into<String>) {
        let msg = reason.into();
        if !self.unsupported_reasons.contains(&msg) {
            self.unsupported_reasons.push(msg);
        }
    }

    pub fn fresh(&mut self, tag: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("{DOGWOOD_EXT_PREFIX}{}_{tag}_{id}", self.frame_id)
    }

    pub fn declare_const(&mut self, tag: &str, sort: &str) -> String {
        let name = self.fresh(tag);
        self.lines.push(format!("(declare-const {name} {sort})"));
        name
    }

    pub fn define_fun(&mut self, tag: &str, sort: &str, body: &str) -> String {
        if body == "true" || body == "false" || !body.starts_with('(') {
            return body.to_string();
        }
        let name = self.fresh(tag);
        self.lines
            .push(format!("(define-fun {name} () {sort} {body})"));
        name
    }

    pub fn assert(&mut self, expr: impl Into<String>) {
        let e = expr.into();
        if e != "true" {
            self.lines.push(format!("(assert {e})"));
        }
    }

    pub fn query_value(&mut self, sym: impl Into<String>) {
        self.value_queries.push(sym.into());
    }
}

/// 单个派生事件签名在联合签名表中的元数据。
#[derive(Debug, Clone)]
pub struct EventSigInfo {
    pub id: usize,
    pub namespace: Vec<String>,
    pub action: String,
    pub kind: String,
    pub is_decision: bool,
    /// 各字段路径 -> `(TemporalSort, required_in_all_valid_sides)`。
    pub fields: BTreeMap<Vec<String>, (TemporalSort, bool)>,
    /// 该签名在左侧（index 0）与右侧（index 1，若双侧）是否合法、以及对应 pin 列表。
    pub side_valid: Vec<bool>,
    pub side_pins: Vec<Vec<EventPin>>,
    /// 声明类型为未知 / `CType::Any` / 未精确建模类型的字段路径集合。
    pub dynamic_any_fields: BTreeSet<Vec<String>>,
    /// 各侧（`side_idx`）在此签名下的必填字段路径集合。
    pub side_required_fields: BTreeMap<usize, BTreeSet<Vec<String>>>,
    /// 各侧（`side_idx`）在此签名下的精确字段 sort 映射。
    pub side_field_sorts: BTreeMap<usize, BTreeMap<Vec<String>, TemporalSort>>,
}

/// 所有参与编码的策略共享的事件签名与字段宇宙。
#[derive(Debug, Clone)]
pub struct EventUniverse {
    pub signatures: Vec<EventSigInfo>,
    /// 联合编码需要为每个历史槽声明 SMT 变量的引用字段路径 -> `TemporalSort`。
    pub tracked_fields: BTreeMap<Vec<String>, TemporalSort>,
    /// 当前 `RequestEnv` 对应动作的全部决策事件签名编号集合（为空表示该环境无可达决策点）。
    pub current_decision_sigs: Vec<usize>,
    /// 各侧（0=lhs, 1=rhs）的分区键路径列表（仅 `EngineMode::Partitioned` 且非空时有值）。
    pub side_partition_keys: Vec<Vec<Vec<String>>>,
    /// 各侧是否包含未记录于事件签名中的期望隔离键（用于单迹双掩码差分检查 [m-4]）。
    pub side_unlogged_isolation: Vec<bool>,
    /// 跨侧去重并集后的实体枚举类型名 -> 合法枚举值列表。
    pub enum_entities: BTreeMap<String, Vec<String>>,
    /// 各侧（`side_idx`）精确的实体枚举类型名 -> 合法枚举值列表。
    pub side_enum_entities: BTreeMap<usize, BTreeMap<String, Vec<String>>>,
}

impl EventUniverse {
    /// 从单侧或双侧 `CompiledDogwoodBundle` 与目标 `RequestEnv` 构造共享 `EventUniverse`。
    pub fn build(bundles: &[&CompiledDogwoodBundle], req_env: &RequestEnv) -> Self {
        Self::build_with_extra_fields(bundles, req_env, &[])
    }

    /// 构造共享 `EventUniverse`，并额外追踪 `extra_fields` 中声明的日志字段路径。
    pub fn build_with_extra_fields(
        bundles: &[&CompiledDogwoodBundle],
        req_env: &RequestEnv,
        extra_fields: &[Vec<String>],
    ) -> Self {
        type SigKey = (Vec<String>, String, String);
        let mut sig_keys: BTreeSet<SigKey> = BTreeSet::new();
        let mut side_sigs: Vec<BTreeMap<SigKey, EventSignature>> = Vec::new();
        let mut enum_entities: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut side_enum_entities: BTreeMap<usize, BTreeMap<String, Vec<String>>> =
            BTreeMap::new();

        for (side_idx, b) in bundles.iter().enumerate() {
            let mut map = BTreeMap::new();
            for sig in b.lowered().event_signatures() {
                let key = (
                    sig.namespace().to_vec(),
                    sig.action().to_string(),
                    sig.kind().to_string(),
                );
                sig_keys.insert(key.clone());
                map.insert(key, sig);
            }
            side_sigs.push(map);
            let mut side_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
            let vs = b.augmented_schema().as_ref();
            for ve in vs.entity_types() {
                if let cedar_policy_core::validator::ValidatorEntityTypeKind::Enum(choices) =
                    &ve.kind
                {
                    let ety_name = ve.name().to_string();
                    let mut members: Vec<String> = Vec::new();
                    for c in choices {
                        let m = AsRef::<str>::as_ref(c).to_string();
                        if !members.contains(&m) {
                            members.push(m);
                        }
                    }
                    let merged = enum_entities.entry(ety_name.clone()).or_default();
                    for m in &members {
                        if !merged.contains(m) {
                            merged.push(m.clone());
                        }
                    }
                    side_enums.insert(ety_name, members);
                }
            }
            side_enum_entities.insert(side_idx, side_enums);
        }

        type RawFieldMeta = (Option<ValType>, String, bool);
        let is_multi_bundle = bundles.len() > 1;
        let mut signatures = Vec::new();
        let mut sig_raw_fields: Vec<BTreeMap<usize, BTreeMap<Vec<String>, RawFieldMeta>>> =
            Vec::new();
        for (id, key) in sig_keys.into_iter().enumerate() {
            let mut fields: BTreeMap<Vec<String>, (TemporalSort, bool)> = BTreeMap::new();
            let mut is_decision = false;
            let mut side_valid = Vec::with_capacity(bundles.len());
            let mut side_pins = Vec::with_capacity(bundles.len());
            let mut dynamic_any_fields: BTreeSet<Vec<String>> = BTreeSet::new();
            let mut side_required_fields: BTreeMap<usize, BTreeSet<Vec<String>>> = BTreeMap::new();
            let mut side_field_sorts: BTreeMap<usize, BTreeMap<Vec<String>, TemporalSort>> =
                BTreeMap::new();
            let mut raw_by_side: BTreeMap<usize, BTreeMap<Vec<String>, RawFieldMeta>> =
                BTreeMap::new();
            let mut valid_sides: Vec<usize> = Vec::with_capacity(bundles.len());

            for (s_idx, b) in bundles.iter().enumerate() {
                if let Some(sig) = side_sigs[s_idx].get(&key) {
                    side_valid.push(true);
                    valid_sides.push(s_idx);
                    is_decision |= sig.is_decision();
                    let pins: Vec<EventPin> = sig.pins().cloned().collect();
                    side_pins.push(pins);
                    let req_set = side_required_fields.entry(s_idx).or_default();
                    let sort_map = side_field_sorts.entry(s_idx).or_default();
                    let vs = b.augmented_schema().as_ref();
                    let action_ctx = find_action_context_attrs(vs, &key.0, &key.1);
                    for f in sig.fields() {
                        let path = f.path().to_vec();
                        let spliced =
                            matches!(path.first().map(String::as_str), Some("input" | "output"));
                        let spliced_vt = spliced
                            .then(|| action_ctx.and_then(|a| lookup_attrs_valtype(a, &path)))
                            .flatten();
                        // 对齐 `dogwood_language::conformance::event_fields` (`conformance.rs:901-904`)：
                        // 凡 `input.*` / `output.*` 在动作 Cedar `context` 中存在对应属性，一律以其已展开
                        // common-type 别名的 `ValType` 覆盖 `.dwschema` 声明类型（即便未写 `...inputs(A)`）。
                        let (sort, is_dynamic_any) = match spliced_vt {
                            Some(vt) => valtype_to_sort(vt),
                            None => field_type_to_sort(f.field_type(), &key.0, vs),
                        };
                        if is_dynamic_any {
                            dynamic_any_fields.insert(path.clone());
                        }
                        if is_multi_bundle {
                            let canon_ft =
                                canonicalize_cedar_field_type(f.field_type(), &key.0, vs);
                            raw_by_side.entry(s_idx).or_default().insert(
                                path.clone(),
                                (spliced_vt.cloned(), canon_ft, is_dynamic_any),
                            );
                        }
                        sort_map.insert(path.clone(), sort.clone());
                        let req =
                            matches!(path.first().map(String::as_str), Some("input" | "output"))
                                && action_ctx.is_some_and(|a| is_path_required(a, &path));
                        if req {
                            req_set.insert(path.clone());
                        }
                        if let Some((prev_sort, r)) = fields.get_mut(&path) {
                            *prev_sort = merge_temporal_sorts(Some(prev_sort.clone()), sort);
                            *r &= req;
                        } else {
                            fields.insert(path, (sort, req));
                        }
                    }
                } else {
                    side_valid.push(false);
                    side_pins.push(Vec::new());
                }
            }

            // 仅在所有声明该签名的侧均必填时，才将合并字段标为全局必填；
            // 避免单侧新增必填字段误阻断另一侧缺少该字段的合法事件。
            for (path, (_, r)) in &mut fields {
                *r = !valid_sides.is_empty()
                    && valid_sides.iter().all(|s_idx| {
                        side_required_fields
                            .get(s_idx)
                            .is_some_and(|set| set.contains(path))
                    });
            }

            signatures.push(EventSigInfo {
                id,
                namespace: key.0,
                action: key.1,
                kind: key.2,
                is_decision,
                fields,
                side_valid,
                side_pins,
                dynamic_any_fields,
                side_required_fields,
                side_field_sorts,
            });
            if is_multi_bundle {
                sig_raw_fields.push(raw_by_side);
            }
        }

        // 收集所有时序叶谓词引用的字段、所有 pin 字段及分区键字段。
        let mut referenced_paths: BTreeSet<Vec<String>> = BTreeSet::new();
        for b in bundles {
            for leaf in b.executable_leaves() {
                collect_pred_field_paths(&leaf.condition, &mut referenced_paths);
            }
            for pk in b.lowered().partition_keys() {
                referenced_paths.insert(pk.field_path.clone());
            }
        }
        for sig in &signatures {
            for pins in &sig.side_pins {
                for pin in pins {
                    referenced_paths.insert(pin.field_path().to_vec());
                }
            }
            if sig
                .fields
                .contains_key(&vec!["callerPrincipal".to_string()])
            {
                referenced_paths.insert(vec!["callerPrincipal".to_string()]);
            }
            if sig.fields.contains_key(&vec!["callerResource".to_string()]) {
                referenced_paths.insert(vec!["callerResource".to_string()]);
            }
        }
        // 双侧/多侧对比时，将任一签名上存在跨侧必填性、sort、动态/扩展类型或引用枚举成员差异的
        // 未引用字段纳入 `tracked_fields`，使 `side_event_ok` 与 `declare_event_slot` 完整捕捉合规差异；
        // 单侧（`bundles.len() == 1`）保持紧凑以避免槽位膨胀。
        if is_multi_bundle {
            let mut diff_enum_types: BTreeSet<String> = BTreeSet::new();
            for ety in enum_entities.keys() {
                let first_members: Option<BTreeSet<&str>> = side_enum_entities
                    .get(&0)
                    .and_then(|m| m.get(ety))
                    .map(|v| v.iter().map(String::as_str).collect());
                let differs = (1..bundles.len()).any(|s_idx| {
                    let cur: Option<BTreeSet<&str>> = side_enum_entities
                        .get(&s_idx)
                        .and_then(|m| m.get(ety))
                        .map(|v| v.iter().map(String::as_str).collect());
                    cur != first_members
                });
                if differs {
                    diff_enum_types.insert(ety.clone());
                }
            }
            for (sig, raw_by_side) in signatures.iter_mut().zip(sig_raw_fields.iter()) {
                let valid_sides = sig_valid_sides(sig);
                if valid_sides.len() <= 1 {
                    continue;
                }
                let first_s = valid_sides[0];
                let rest_s = &valid_sides[1..];
                let paths: Vec<Vec<String>> = sig.fields.keys().cloned().collect();
                for path in paths {
                    let first_req = sig
                        .side_required_fields
                        .get(&first_s)
                        .is_some_and(|set| set.contains(&path));
                    let req_diff = rest_s.iter().any(|s| {
                        sig.side_required_fields
                            .get(s)
                            .is_some_and(|set| set.contains(&path))
                            != first_req
                    });

                    let first_sort = sig
                        .side_field_sorts
                        .get(&first_s)
                        .and_then(|m| m.get(&path));
                    let sort_diff = rest_s.iter().any(|s| {
                        let cur = sig.side_field_sorts.get(s).and_then(|m| m.get(&path));
                        !opt_temporal_sorts_eq(first_sort, cur)
                    });

                    let first_raw = raw_by_side.get(&first_s).and_then(|m| m.get(&path));
                    let is_any_dynamic = sig.dynamic_any_fields.contains(&path);
                    let dyn_diff = rest_s.iter().any(|s| {
                        let cur = raw_by_side.get(s).and_then(|m| m.get(&path));
                        let flag_diff = first_raw.map(|r| r.2) != cur.map(|r| r.2);
                        let raw_type_diff = is_any_dynamic
                            && match (first_raw, cur) {
                                (Some((Some(lvt), _, _)), Some((Some(rvt), _, _))) => {
                                    !valtypes_structurally_eq(lvt, rvt)
                                }
                                (Some((None, lc, _)), Some((None, rc, _))) => lc != rc,
                                (None, None) => false,
                                _ => true,
                            };
                        flag_diff || raw_type_diff
                    }) || (is_any_dynamic
                        && !diff_enum_types.is_empty()
                        && valid_sides.iter().any(|s| {
                            raw_by_side.get(s).and_then(|m| m.get(&path)).is_some_and(
                                |(vt_opt, _, is_dyn)| {
                                    *is_dyn
                                        && vt_opt.as_ref().is_none_or(|vt| {
                                            valtype_mentions_any_entity(vt, &diff_enum_types)
                                        })
                                },
                            )
                        }));

                    let enum_diff = !diff_enum_types.is_empty()
                        && valid_sides.iter().any(|s| {
                            matches!(
                                sig.side_field_sorts.get(s).and_then(|m| m.get(&path)),
                                Some(TemporalSort::Entity { allowed_types })
                                    if allowed_types.is_empty()
                                        || allowed_types
                                            .iter()
                                            .any(|t| diff_enum_types.contains(t))
                            )
                        });

                    if req_diff || sort_diff || dyn_diff || enum_diff {
                        if dyn_diff {
                            sig.dynamic_any_fields.insert(path.clone());
                        }
                        referenced_paths.insert(path);
                    }
                }
            }
        }
        for extra in extra_fields {
            referenced_paths.insert(extra.clone());
        }

        let mut tracked_fields = BTreeMap::new();
        for path in referenced_paths {
            let mut chosen: Option<TemporalSort> = None;
            for sig in &signatures {
                if let Some((sort, _)) = sig.fields.get(&path) {
                    chosen = Some(merge_temporal_sorts(chosen, sort.clone()));
                }
            }
            if let Some(sort) = chosen {
                tracked_fields.insert(path, sort);
            }
        }

        let cur_ns: Vec<String> = req_env
            .action()
            .type_name()
            .to_string()
            .split("::")
            .map(str::to_string)
            .collect();
        let cur_act = AsRef::<str>::as_ref(req_env.action().id()).to_string();
        let current_decision_sigs: Vec<usize> = signatures
            .iter()
            .filter(|s| s.namespace == cur_ns && s.action == cur_act && s.is_decision)
            .map(|s| s.id)
            .collect();

        let side_partition_keys = bundles
            .iter()
            .map(|b| {
                if b.engine_mode() == EngineMode::Partitioned {
                    b.lowered()
                        .partition_keys()
                        .iter()
                        .map(|pk| pk.field_path.clone())
                        .collect()
                } else {
                    Vec::new()
                }
            })
            .collect();

        let side_unlogged_isolation = vec![false; bundles.len()];

        Self {
            signatures,
            tracked_fields,
            current_decision_sigs,
            side_partition_keys,
            side_unlogged_isolation,
            enum_entities,
            side_enum_entities,
        }
    }

    pub fn has_decision_sig(&self) -> bool {
        !self.current_decision_sigs.is_empty()
    }

    pub fn find_sig(&self, ns: &[String], action: &str, kind: &str) -> Option<&EventSigInfo> {
        self.signatures
            .iter()
            .find(|s| s.namespace == ns && s.action == action && s.kind == kind)
    }

    /// 返回所有存在跨签名或跨侧 `TemporalSort` 判别式冲突的被追踪字段路径及其声明列表。
    pub fn tracked_field_sort_collisions(&self) -> Vec<TrackedFieldSortCollision> {
        let mut out = Vec::new();
        for (path, tracked_sort) in &self.tracked_fields {
            let tracked_disc = std::mem::discriminant(tracked_sort);
            let mut decls = Vec::new();
            let mut has_collision = false;
            for sig in &self.signatures {
                if let Some((sig_sort, _)) = sig.fields.get(path) {
                    if std::mem::discriminant(sig_sort) != tracked_disc {
                        has_collision = true;
                    }
                    decls.push((sig.id, sig_sort.clone()));
                }
                for side_map in sig.side_field_sorts.values() {
                    if let Some(side_sort) = side_map.get(path)
                        && std::mem::discriminant(side_sort) != tracked_disc
                    {
                        has_collision = true;
                        let side_disc = std::mem::discriminant(side_sort);
                        if !decls.iter().any(|(sid, s)| {
                            *sid == sig.id && std::mem::discriminant(s) == side_disc
                        }) {
                            decls.push((sig.id, side_sort.clone()));
                        }
                    }
                }
            }
            if has_collision {
                out.push((path.clone(), decls));
            }
        }
        out
    }
}

fn opt_temporal_sorts_eq(a: Option<&TemporalSort>, b: Option<&TemporalSort>) -> bool {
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
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

fn valtype_mentions_any_entity(vt: &ValType, targets: &BTreeSet<String>) -> bool {
    if targets.is_empty() {
        return false;
    }
    match vt {
        ValType::Entity(EntityKind::Entity(lub)) => lub
            .get_single_entity()
            .is_none_or(|ety| targets.contains(&ety.to_string())),
        ValType::Entity(EntityKind::AnyEntity) => true,
        ValType::Set {
            element_type: Some(elem),
        } => valtype_mentions_any_entity(elem.as_ref(), targets),
        ValType::Set { element_type: None } => true,
        ValType::Record { attrs, .. } => attrs
            .iter()
            .any(|(_, a)| valtype_mentions_any_entity(a.attr_type.as_ref(), targets)),
        _ => false,
    }
}

fn merge_temporal_sorts(prev: Option<TemporalSort>, next: TemporalSort) -> TemporalSort {
    match (prev, next) {
        (None, n) => n,
        (
            Some(TemporalSort::Entity { mut allowed_types }),
            TemporalSort::Entity {
                allowed_types: more,
            },
        ) => {
            if allowed_types.is_empty() || more.is_empty() {
                return TemporalSort::Entity {
                    allowed_types: Vec::new(),
                };
            }
            for t in more {
                if !allowed_types.contains(&t) {
                    allowed_types.push(t);
                }
            }
            TemporalSort::Entity { allowed_types }
        }
        (Some(p), _) => p,
    }
}

fn field_type_to_sort(
    ft: &EventFieldType,
    ns: &[String],
    vs: &cedar_policy_core::validator::ValidatorSchema,
) -> (TemporalSort, bool) {
    match ft {
        EventFieldType::EntityTypes(types) => {
            let resolved = types
                .iter()
                .map(|t| resolve_entity_name(t, ns, vs))
                .collect();
            (
                TemporalSort::Entity {
                    allowed_types: resolved,
                },
                false,
            )
        }
        EventFieldType::Cedar(text) => {
            let t = text.trim();
            match t {
                "Bool" | "Boolean" => (TemporalSort::Bool, false),
                "Long" => (TemporalSort::Int, false),
                "decimal" => (TemporalSort::Decimal, false),
                "String" => (TemporalSort::String, false),
                other => {
                    let resolved = resolve_entity_name(other, ns, vs);
                    if vs.entity_types().any(|e| e.name().to_string() == resolved) {
                        (
                            TemporalSort::Entity {
                                allowed_types: vec![resolved],
                            },
                            false,
                        )
                    } else {
                        // 保留 `TemporalSort::String` 占位以维持现有穷举分支兼容，同时通过
                        // `is_dynamic_any = true` 记录至 `EventSigInfo::dynamic_any_fields`。
                        (TemporalSort::String, true)
                    }
                }
            }
        }
    }
}

fn valtype_to_sort(vt: &ValType) -> (TemporalSort, bool) {
    match vt {
        ValType::Bool(_) => (TemporalSort::Bool, false),
        ValType::Long => (TemporalSort::Int, false),
        ValType::String => (TemporalSort::String, false),
        ValType::ExtensionType { name } => match name.basename().as_ref() {
            "decimal" => (TemporalSort::Decimal, false),
            _ => (TemporalSort::String, true),
        },
        ValType::Entity(EntityKind::Entity(lub)) => match lub.get_single_entity() {
            Some(ety) => (
                TemporalSort::Entity {
                    allowed_types: vec![ety.to_string()],
                },
                false,
            ),
            None => (
                TemporalSort::Entity {
                    allowed_types: Vec::new(),
                },
                false,
            ),
        },
        ValType::Entity(EntityKind::AnyEntity) => (
            TemporalSort::Entity {
                allowed_types: Vec::new(),
            },
            false,
        ),
        ValType::Never | ValType::Set { .. } | ValType::Record { .. } => {
            (TemporalSort::String, true)
        }
    }
}

fn valtypes_structurally_eq(a: &ValType, b: &ValType) -> bool {
    match (a, b) {
        (ValType::Never, ValType::Never)
        | (ValType::Bool(_), ValType::Bool(_))
        | (ValType::Long, ValType::Long)
        | (ValType::String, ValType::String)
        | (ValType::Entity(EntityKind::AnyEntity), ValType::Entity(EntityKind::AnyEntity)) => true,
        (ValType::ExtensionType { name: na }, ValType::ExtensionType { name: nb }) => na == nb,
        (ValType::Entity(EntityKind::Entity(la)), ValType::Entity(EntityKind::Entity(lb))) => {
            la == lb
        }
        (ValType::Set { element_type: ea }, ValType::Set { element_type: eb }) => match (ea, eb) {
            (Some(ta), Some(tb)) => valtypes_structurally_eq(ta.as_ref(), tb.as_ref()),
            (None, None) => true,
            _ => false,
        },
        (
            ValType::Record {
                attrs: aa,
                open_attributes: oa,
            },
            ValType::Record {
                attrs: ab,
                open_attributes: ob,
            },
        ) => {
            oa == ob
                && aa.iter().all(|(k, fa)| {
                    ab.get_attr(k.as_str()).is_some_and(|fb| {
                        fa.is_required() == fb.is_required()
                            && valtypes_structurally_eq(
                                fa.attr_type.as_ref(),
                                fb.attr_type.as_ref(),
                            )
                    })
                })
                && ab.iter().all(|(k, _)| aa.get_attr(k.as_str()).is_some())
        }
        _ => false,
    }
}

fn canonicalize_cedar_field_type(
    ft: &EventFieldType,
    ns: &[String],
    vs: &cedar_policy_core::validator::ValidatorSchema,
) -> String {
    match ft {
        EventFieldType::EntityTypes(names) => {
            let resolved: BTreeSet<String> = names
                .iter()
                .map(|n| resolve_entity_name(n, ns, vs))
                .collect();
            format!(
                "Entities({})",
                resolved.into_iter().collect::<Vec<_>>().join("|")
            )
        }
        EventFieldType::Cedar(text) => canonicalize_cedar_text(text, ns, vs),
    }
}

fn canonicalize_cedar_text(
    text: &str,
    ns: &[String],
    vs: &cedar_policy_core::validator::ValidatorSchema,
) -> String {
    let t = text.trim();
    match t {
        "String" | "Long" | "decimal" | "ipaddr" | "datetime" | "duration" => t.to_string(),
        "Bool" | "Boolean" => "Bool".to_string(),
        _ => {
            if let Some(inner) = t
                .strip_prefix("Set")
                .map(str::trim)
                .and_then(|rest| rest.strip_prefix('<'))
                .and_then(|rest| rest.strip_suffix('>'))
            {
                return format!("Set<{}>", canonicalize_cedar_text(inner, ns, vs));
            }
            let resolved = resolve_entity_name(t, ns, vs);
            if vs.entity_types().any(|e| e.name().to_string() == resolved) {
                format!("Entity({resolved})")
            } else {
                format!("Unknown({t})")
            }
        }
    }
}

fn resolve_entity_name(
    raw: &str,
    action_ns: &[String],
    vs: &cedar_policy_core::validator::ValidatorSchema,
) -> String {
    // 对齐 `dogwood_language::conformance::resolve_entity_type` (`conformance.rs:285-297`)：
    // 先按动作所属命名空间（去掉末段 `Action`）查找限定实体名，再回退到未限定原始名。
    let ns_prefix = action_ns
        .split_last()
        .filter(|(last, _)| last.as_str() == "Action")
        .map(|(_, init)| init)
        .unwrap_or(action_ns);
    if !ns_prefix.is_empty() {
        let candidate = format!("{}::{raw}", ns_prefix.join("::"));
        if vs.entity_types().any(|e| e.name().to_string() == candidate) {
            return candidate;
        }
    }
    raw.to_string()
}

pub(crate) fn find_action_context_attrs<'a>(
    vs: &'a cedar_policy_core::validator::ValidatorSchema,
    ns: &[String],
    action: &str,
) -> Option<&'a Attributes> {
    for aid in vs.action_ids() {
        let uid = aid.name();
        let ety_str = uid.entity_type().to_string();
        let parts: Vec<&str> = ety_str.split("::").collect();
        let ns_match =
            parts.len() == ns.len() && parts.iter().zip(ns.iter()).all(|(a, b)| *a == b.as_str());
        if ns_match
            && AsRef::<str>::as_ref(uid.eid()) == action
            && let Some(ValType::Record { attrs, .. }) = aid.context_type()
        {
            return Some(attrs);
        }
    }
    None
}

fn lookup_attrs_valtype<'a>(mut attrs: &'a Attributes, path: &[String]) -> Option<&'a ValType> {
    let (last, init) = path.split_last()?;
    for seg in init {
        let a = attrs.get_attr(seg)?;
        match a.attr_type.as_ref() {
            ValType::Record { attrs: inner, .. } => attrs = inner,
            _ => return None,
        }
    }
    attrs.get_attr(last).map(|a| a.attr_type.as_ref())
}

/// 按路径从动作上下文 Schema 中查找精确的 Cedar `ValType`（用于补齐 Set/Record/扩展类型默认 logged 字段）。
pub(crate) fn lookup_action_context_valtype<'a>(
    vs: &'a cedar_policy_core::validator::ValidatorSchema,
    ns: &[String],
    action: &str,
    path: &[String],
) -> Option<&'a ValType> {
    let attrs = find_action_context_attrs(vs, ns, action)?;
    lookup_attrs_valtype(attrs, path)
}

fn is_path_required(mut attrs: &Attributes, path: &[String]) -> bool {
    let Some((last, init)) = path.split_last() else {
        return false;
    };
    for seg in init {
        let Some(a) = attrs.get_attr(seg) else {
            return false;
        };
        if !a.is_required() {
            return false;
        }
        match a.attr_type.as_ref() {
            ValType::Record { attrs: inner, .. } => attrs = inner,
            _ => return false,
        }
    }
    attrs.get_attr(last).is_some_and(|a| a.is_required())
}

fn collect_pred_field_paths(cond: &Condition, out: &mut BTreeSet<Vec<String>>) {
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            for arg in &p.args {
                out.insert(arg.field_path());
            }
        }
        ConditionKind::And { left, right }
        | ConditionKind::Or { left, right }
        | ConditionKind::Since { left, right, .. } => {
            collect_pred_field_paths(left, out);
            collect_pred_field_paths(right, out);
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. }
        | ConditionKind::Exists { body: inner, .. } => collect_pred_field_paths(inner, out),
        ConditionKind::Comparison { left, right, .. } => {
            collect_term_pred_paths(left, out);
            collect_term_pred_paths(right, out);
        }
        _ => {}
    }
}

fn collect_term_pred_paths(term: &TemporalTerm, out: &mut BTreeSet<Vec<String>>) {
    match term {
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                collect_pred_field_paths(body, out);
            }
            AggExprKind::Call(_) => {}
        },
        TemporalTerm::Arith { left, right, .. } => {
            collect_term_pred_paths(left, out);
            collect_term_pred_paths(right, out);
        }
        _ => {}
    }
}

/// 单个锚定路径在 Cedar `Asserts` 中注入的新鲜变量名对（在场位 + 载荷值）。
#[derive(Debug, Clone)]
pub struct AnchoredPathVar {
    pub pres_var: Option<String>,
    pub val_var: String,
    pub val_ty: TermType,
}

/// 针对单个 `CompiledEnvBundle` 构造的新鲜类型锚集合，用于防短路及无侵入桥接。
#[derive(Debug, Clone, Default)]
pub struct CedarAnchorPlan {
    pub asserts: Vec<Term>,
    pub principal_var: String,
    pub principal_ty: String,
    pub resource_var: String,
    pub resource_ty: String,
    pub context_var: String,
    pub leaf_vars: BTreeMap<String, String>,
    pub provider_vars: BTreeMap<String, (String, TermType)>,
    pub context_paths: BTreeMap<Vec<String>, AnchoredPathVar>,
    pub scope_paths: BTreeMap<Vec<String>, AnchoredPathVar>,
    /// 非提升基础上下文叶路径（用于双策略对比时强制两侧共享同一原始请求上下文）。
    pub base_context_leaf_paths: Vec<Vec<String>>,
    pub principal_attrs_var: Option<(String, TermType)>,
    pub resource_attrs_var: Option<(String, TermType)>,
}

/// 为单个 `CompiledEnvBundle` 生成全部新鲜类型锚断言。
///
/// `include_all_base_context` 为 `true` 时全量锚定非提升基础上下文字段（用于双策略对比桥接）；
/// 为 `false` 时仅锚定时序叶、Provider 与 pin 实际引用的上下文路径（单侧查询剪除死桥接变量）。
pub fn build_cedar_anchor_plan(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    extra_ctx_paths: &BTreeSet<Vec<String>>,
    extra_scope_paths: &BTreeSet<Vec<String>>,
    include_all_base_context: bool,
) -> CedarAnchorPlan {
    let symenv = env_bundle.symenv();
    let mut plan = CedarAnchorPlan {
        principal_ty: env_bundle.env().principal().to_string(),
        resource_ty: env_bundle.env().resource().to_string(),
        ..CedarAnchorPlan::default()
    };

    // 1. 布尔真锚：确保 symcc 0.8.0 不因恒真断言跳过求解器回调。
    let guard_var = Term::Var(TermVar {
        id: SmolStr::new(format!("{DOGWOOD_ANCHOR_PREFIX}guard")),
        ty: TermType::Bool,
    });
    plan.asserts
        .push(term_factory::eq(guard_var, Term::from(true)));

    // 2. 锚定 principal / resource / context 根变量。
    plan.principal_var = add_term_anchor(
        &mut plan.asserts,
        "principal",
        symenv.request.principal.clone(),
    );
    plan.resource_var = add_term_anchor(
        &mut plan.asserts,
        "resource",
        symenv.request.resource.clone(),
    );
    plan.context_var =
        add_term_anchor(&mut plan.asserts, "context", symenv.request.context.clone());

    // 3. 锚定 principal / resource 的 attrs 记录（用于实体属性读取与双侧对齐）。
    if let TermType::Entity { ety } = symenv.request.principal.type_of()
        && let Some(uf) = symenv.entities.attrs(&ety)
    {
        let t = term_factory::app(uf.clone(), symenv.request.principal.clone());
        let ty = t.type_of();
        let name = add_term_anchor(&mut plan.asserts, "p_attrs", t);
        plan.principal_attrs_var = Some((name, ty));
    }
    if let TermType::Entity { ety } = symenv.request.resource.type_of()
        && let Some(uf) = symenv.entities.attrs(&ety)
    {
        let t = term_factory::app(uf.clone(), symenv.request.resource.clone());
        let ty = t.type_of();
        let name = add_term_anchor(&mut plan.asserts, "r_attrs", t);
        plan.resource_attrs_var = Some((name, ty));
    }

    // 4. 锚定所有在当前 RequestEnv 上下文中存在的时序叶 `context.<leaf_id>`。
    let ctx_fields = match symenv.request.context.type_of() {
        TermType::Record { rty } => Some(rty),
        _ => None,
    };
    for leaf in bundle.executable_leaves() {
        if ctx_fields
            .as_ref()
            .is_some_and(|rty| rty.contains_key(leaf.id.as_str()))
        {
            let attr = SmolStr::new(&leaf.id);
            let get_t = term_factory::record_get(symenv.request.context.clone(), &attr);
            let anchor_id = add_term_anchor(&mut plan.asserts, &format!("leaf_{}", leaf.id), get_t);
            plan.leaf_vars.insert(leaf.id.clone(), anchor_id);
        }
    }

    // 5. 锚定所有在当前 RequestEnv 上下文中存在的 Provider 槽 `context.providers.<id>`。
    if let Some(rty) = &ctx_fields
        && let Some(prov_ty) = rty.get("providers")
        && let TermType::Record { rty: prov_rty } = prov_ty
    {
        let prov_rec = term_factory::record_get(
            symenv.request.context.clone(),
            &SmolStr::new_static("providers"),
        );
        for pf in bundle.lowered().provider_fields() {
            if let Some(ft) = prov_rty.get(pf.id.as_str()) {
                let get_p = term_factory::record_get(prov_rec.clone(), &SmolStr::new(&pf.id));
                let anchor_id =
                    add_term_anchor(&mut plan.asserts, &format!("prov_{}", pf.id), get_p);
                plan.provider_vars
                    .insert(pf.id.clone(), (anchor_id, ft.clone()));
            }
        }
    }

    // 6. 收集需要锚定的 context 路径与 scope 属性路径。
    let mut ctx_paths = extra_ctx_paths.clone();
    let mut scope_paths = extra_scope_paths.clone();
    for leaf in bundle.executable_leaves() {
        collect_term_refs(&leaf.condition, &mut ctx_paths, &mut scope_paths);
    }
    for pf in bundle.lowered().provider_fields() {
        collect_provider_arg_refs(&pf.invocation.args, &mut ctx_paths, &mut scope_paths);
        for m in &pf.methods {
            collect_provider_arg_refs(&m.args, &mut ctx_paths, &mut scope_paths);
        }
    }
    let hoisted_names: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .chain(std::iter::once("providers"))
        .collect();
    if include_all_base_context && let Some(rty) = &ctx_fields {
        let mut base_leaves = Vec::new();
        collect_record_leaf_paths(rty, &hoisted_names, &mut Vec::new(), &mut base_leaves);
        for p in &base_leaves {
            ctx_paths.insert(p.clone());
        }
        plan.base_context_leaf_paths = base_leaves;
    }

    for (idx, path) in ctx_paths.into_iter().enumerate() {
        if let Some(anchored) = anchor_record_path(
            &mut plan.asserts,
            symenv,
            symenv.request.context.clone(),
            &path,
            &format!("ctx_{idx}"),
        ) {
            plan.context_paths.insert(path, anchored);
        }
    }

    for (idx, path) in scope_paths.into_iter().enumerate() {
        let Some((root, tail)) = path.split_first() else {
            continue;
        };
        if tail.is_empty() {
            continue;
        }
        let base_entity = match root.as_str() {
            "principal" => symenv.request.principal.clone(),
            "resource" => symenv.request.resource.clone(),
            _ => continue,
        };
        let TermType::Entity { ety } = base_entity.type_of() else {
            continue;
        };
        let Some(uf) = symenv.entities.attrs(&ety) else {
            continue;
        };
        let attrs_term = term_factory::app(uf.clone(), base_entity);
        if let Some(anchored) = anchor_record_path(
            &mut plan.asserts,
            symenv,
            attrs_term,
            tail,
            &format!("scope_{idx}"),
        ) {
            plan.scope_paths.insert(path, anchored);
        }
    }

    plan
}

fn add_term_anchor(asserts: &mut Vec<Term>, suffix: &str, target: Term) -> String {
    let id = format!("{DOGWOOD_ANCHOR_PREFIX}{suffix}");
    let var = Term::Var(TermVar {
        id: SmolStr::new(&id),
        ty: target.type_of(),
    });
    asserts.push(term_factory::eq(var, target));
    id
}

fn anchor_record_path(
    asserts: &mut Vec<Term>,
    symenv: &SymEnv,
    mut cur: Term,
    path: &[String],
    tag: &str,
) -> Option<AnchoredPathVar> {
    let mut pres_cond: Option<Term> = None;
    for seg in path {
        if let TermType::Option { ty } = cur.type_of() {
            let is_s = term_factory::is_some(cur.clone());
            pres_cond = Some(match pres_cond {
                Some(p) => term_factory::and(p, is_s),
                None => is_s,
            });
            cur = term_factory::ite(
                term_factory::is_some(cur.clone()),
                term_factory::option_get(cur),
                ty.default_literal(symenv),
            );
        }
        let TermType::Record { rty } = cur.type_of() else {
            return None;
        };
        if !rty.contains_key(seg.as_str()) {
            return None;
        }
        cur = term_factory::record_get(cur, &SmolStr::new(seg));
    }
    if let TermType::Option { ty } = cur.type_of() {
        let is_s = term_factory::is_some(cur.clone());
        pres_cond = Some(match pres_cond {
            Some(p) => term_factory::and(p, is_s),
            None => is_s,
        });
        cur = term_factory::ite(
            term_factory::is_some(cur.clone()),
            term_factory::option_get(cur),
            ty.default_literal(symenv),
        );
    }
    let val_ty = cur.type_of();
    let pres_var = pres_cond.map(|p| add_term_anchor(asserts, &format!("{tag}_pres"), p));
    let val_var = add_term_anchor(asserts, &format!("{tag}_val"), cur);
    Some(AnchoredPathVar {
        pres_var,
        val_var,
        val_ty,
    })
}

fn collect_record_leaf_paths(
    rty: &BTreeMap<SmolStr, TermType>,
    skip_top: &BTreeSet<&str>,
    prefix: &mut Vec<String>,
    out: &mut Vec<Vec<String>>,
) {
    for (k, v) in rty {
        if prefix.is_empty()
            && (skip_top.contains(k.as_str()) || is_hoisted_context_attr(k.as_str()))
        {
            continue;
        }
        prefix.push(k.to_string());
        let inner = match v {
            TermType::Option { ty } => ty.as_ref(),
            other => other,
        };
        match inner {
            TermType::Record { rty: sub } if !sub.is_empty() => {
                collect_record_leaf_paths(sub, skip_top, prefix, out);
            }
            _ => out.push(prefix.clone()),
        }
        prefix.pop();
    }
}

fn collect_term_refs(
    cond: &Condition,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) {
    match &cond.kind {
        ConditionKind::And { left, right }
        | ConditionKind::Or { left, right }
        | ConditionKind::Since { left, right, .. } => {
            collect_term_refs(left, ctx_paths, scope_paths);
            collect_term_refs(right, ctx_paths, scope_paths);
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. }
        | ConditionKind::Exists { body: inner, .. } => {
            collect_term_refs(inner, ctx_paths, scope_paths);
        }
        ConditionKind::Predicate(p) => {
            for a in &p.args {
                collect_tterm_refs(&a.value, ctx_paths, scope_paths);
            }
        }
        ConditionKind::Comparison { left, right, .. } => {
            collect_tterm_refs(left, ctx_paths, scope_paths);
            collect_tterm_refs(right, ctx_paths, scope_paths);
        }
        _ => {}
    }
}

fn collect_tterm_refs(
    term: &TemporalTerm,
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) {
    match term {
        TemporalTerm::ContextField(p) => {
            ctx_paths.insert(p.clone());
        }
        TemporalTerm::ScopeField(p) => {
            scope_paths.insert(p.clone());
        }
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                collect_term_refs(body, ctx_paths, scope_paths);
            }
            AggExprKind::Call(_) => {}
        },
        TemporalTerm::Arith { left, right, .. } => {
            collect_tterm_refs(left, ctx_paths, scope_paths);
            collect_tterm_refs(right, ctx_paths, scope_paths);
        }
        TemporalTerm::Array(items) => {
            for i in items {
                collect_tterm_refs(i, ctx_paths, scope_paths);
            }
        }
        _ => {}
    }
}

fn collect_provider_arg_refs(
    args: &[ProviderArg],
    ctx_paths: &mut BTreeSet<Vec<String>>,
    scope_paths: &mut BTreeSet<Vec<String>>,
) {
    for arg in args {
        match arg {
            ProviderArg::Field(raw) => match normalize_provider_arg_path(raw) {
                ProviderArgPath::Principal(tail) => {
                    let mut p = vec!["principal".to_string()];
                    p.extend(tail);
                    scope_paths.insert(p);
                }
                ProviderArgPath::Resource(tail) => {
                    let mut p = vec!["resource".to_string()];
                    p.extend(tail);
                    scope_paths.insert(p);
                }
                ProviderArgPath::Context {
                    nested,
                    fallback_top_key,
                } => {
                    if !nested.is_empty() {
                        ctx_paths.insert(nested);
                    }
                    if let Some(k) = fallback_top_key {
                        ctx_paths.insert(vec![k]);
                    }
                }
            },
            ProviderArg::Set(items) => collect_provider_arg_refs(items, ctx_paths, scope_paths),
            _ => {}
        }
    }
}

/// 已解析的 Cedar 块到时序 SMT 空间的符号桥接器。
#[derive(Debug, Clone)]
pub struct CedarBridge {
    pub principal: SymVal,
    pub resource: SymVal,
    pub leaf_smt: BTreeMap<String, String>,
    pub provider_smt: BTreeMap<String, (String, TermType)>,
    /// 各 Provider 输出锚 `context.providers.<id>` 对应的精确 SMT sort 字符串。
    pub provider_smt_sorts: BTreeMap<String, String>,
    pub ctx_vals: BTreeMap<Vec<String>, SymVal>,
    pub scope_vals: BTreeMap<Vec<String>, SymVal>,
    /// 当前请求 `context` 根锚常量名，用于判定双侧桥接是否共享同一请求事件。
    pub(crate) context_smt: Option<String>,
}

impl CedarBridge {
    /// 基于捕获的 `CedarScriptIndex` 与 `CedarAnchorPlan` 构造桥接表，
    /// 并为 Cedar `(_ BitVec 64)` 锚生成高效双向 `int_to_bv` 整数桥接常量。
    pub fn build(plan: &CedarAnchorPlan, index: &CedarScriptIndex, em: &mut SmtEmitter) -> Self {
        let mut bv_cache: BTreeMap<String, String> = BTreeMap::new();
        let principal = resolve_entity_anchor(&plan.principal_var, &plan.principal_ty, index, em);
        let resource = resolve_entity_anchor(&plan.resource_var, &plan.resource_ty, index, em);

        let mut leaf_smt = BTreeMap::new();
        for (leaf_id, anchor_id) in &plan.leaf_vars {
            if let Some((smt_name, _)) = index.var_smt(anchor_id) {
                leaf_smt.insert(leaf_id.clone(), smt_name.to_string());
            }
        }

        let mut provider_smt = BTreeMap::new();
        let mut provider_smt_sorts = BTreeMap::new();
        for (pid, (anchor_id, ty)) in &plan.provider_vars {
            if let Some((smt_name, smt_sort)) = index.var_smt(anchor_id) {
                provider_smt.insert(pid.clone(), (smt_name.to_string(), ty.clone()));
                provider_smt_sorts.insert(pid.clone(), smt_sort.to_string());
            }
        }
        let context_smt = index
            .var_smt(&plan.context_var)
            .map(|(smt_name, _)| smt_name.to_string());

        let mut ctx_vals = BTreeMap::new();
        for (path, ap) in &plan.context_paths {
            let val = resolve_anchored_path(ap, index, em, &mut bv_cache);
            ctx_vals.insert(path.clone(), val);
        }

        let mut scope_vals = BTreeMap::new();
        scope_vals.insert(vec!["principal".to_string()], principal.clone());
        scope_vals.insert(vec!["resource".to_string()], resource.clone());
        for (path, ap) in &plan.scope_paths {
            let val = resolve_anchored_path(ap, index, em, &mut bv_cache);
            scope_vals.insert(path.clone(), val);
        }

        Self {
            principal,
            resource,
            leaf_smt,
            provider_smt,
            provider_smt_sorts,
            ctx_vals,
            scope_vals,
            context_smt,
        }
    }

    /// 返回已锚定 Provider 输出 `provider_id` 的精确 SMT sort 字符串。
    pub fn provider_anchor_sort(&self, provider_id: &str) -> Option<&str> {
        self.provider_smt_sorts.get(provider_id).map(String::as_str)
    }

    /// 返回已锚定 Provider 输出的 `(smt_name, smt_sort, term_type)` 三元组。
    pub fn provider_anchor(&self, provider_id: &str) -> Option<(&str, &str, &TermType)> {
        let (smt_name, ty) = self.provider_smt.get(provider_id)?;
        let smt_sort = self.provider_smt_sorts.get(provider_id)?;
        Some((smt_name.as_str(), smt_sort.as_str(), ty))
    }

    pub fn resolve_context_path(&self, path: &[String]) -> SymVal {
        self.ctx_vals
            .get(path)
            .cloned()
            .unwrap_or_else(SymVal::absent)
    }

    pub fn resolve_scope_path(&self, path: &[String]) -> SymVal {
        self.scope_vals
            .get(path)
            .cloned()
            .unwrap_or_else(SymVal::absent)
    }

    pub fn resolve_pin_target(&self, pin: &EventPin) -> SymVal {
        match pin.root() {
            EventPinRoot::Scope => self.resolve_scope_path(pin.target_path()),
            EventPinRoot::Context => self.resolve_context_path(pin.target_path()),
        }
    }
}

fn resolve_entity_anchor(
    anchor_id: &str,
    cedar_ty: &str,
    index: &CedarScriptIndex,
    em: &mut SmtEmitter,
) -> SymVal {
    let Some((smt_name, sort)) = index.var_smt(anchor_id) else {
        return SymVal::absent();
    };
    let Some(eid_expr) = entity_eid_smt_checked(smt_name, sort, index) else {
        let msg =
            format!("枚举实体 `{cedar_ty}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID");
        em.note_unsupported(msg.as_str());
        return SymVal::unsupported(msg);
    };
    SymVal::present_entity(smt_str(cedar_ty), eid_expr)
}

/// 受检版 `entity_eid_smt`：若枚举实体包含超出 `0x0..=0x2FFFF` 的成员 EID，返回 `None` 避免码点折叠。
pub fn entity_eid_smt_checked(
    smt_expr: &str,
    sort: &str,
    index: &CedarScriptIndex,
) -> Option<String> {
    if let Some(info) = index.entity_types_by_sort.get(sort)
        && let Some(members) = &info.enum_members
    {
        if members.iter().any(|m| has_unsupported_smt_unicode(m)) {
            return None;
        }
        let mut acc = smt_str(members.last().map(String::as_str).unwrap_or(""));
        for (i, m) in members.iter().enumerate().rev().skip(1) {
            let ctor = format!("{sort}_m{i}");
            acc = format!("(ite (= {smt_expr} {ctor}) {} {acc})", smt_str(m));
        }
        return Some(acc);
    }
    Some(format!("({sort}_eid {smt_expr})"))
}

#[allow(dead_code)]
pub(crate) fn entity_eid_smt(
    smt_expr: &str,
    sort: &str,
    index: &CedarScriptIndex,
) -> Option<String> {
    entity_eid_smt_checked(smt_expr, sort, index)
}

fn bridge_bv64_to_int(
    bv_expr: &str,
    em: &mut SmtEmitter,
    cache: &mut BTreeMap<String, String>,
) -> String {
    if let Some(existing) = cache.get(bv_expr) {
        return existing.clone();
    }
    let iv = em.declare_const("bvint", "Int");
    em.assert(format!("(>= {iv} {I64_MIN_STR})"));
    em.assert(format!("(<= {iv} {I64_MAX_STR})"));
    let line_idx = em.lines.len();
    em.assert(format!("(= {iv} (sbv_to_int {bv_expr}))"));
    em.record_bv_int_bridge_at(bv_expr, &iv, line_idx);
    cache.insert(bv_expr.to_string(), iv.clone());
    iv
}

fn unwrap_option_sort(sort: &str) -> Option<&str> {
    sort.trim()
        .strip_prefix("(Option ")
        .and_then(|s| s.strip_suffix(')'))
        .map(str::trim)
}

fn unwrap_set_sort(sort: &str) -> Option<&str> {
    sort.trim()
        .strip_prefix("(Set ")
        .and_then(|s| s.strip_suffix(')'))
        .map(str::trim)
}

fn resolve_cedar_term_to_symval(
    val_smt: &str,
    val_sort: &str,
    val_ty: &TermType,
    pres: String,
    index: &CedarScriptIndex,
    em: &mut SmtEmitter,
    bv_cache: &mut BTreeMap<String, String>,
) -> SymVal {
    match val_ty {
        TermType::Bool => SymVal {
            pres,
            payload: SymPayload::Bool(val_smt.to_string()),
        },
        TermType::Bitvec { n } if n.get() == 64 => {
            let iv = bridge_bv64_to_int(val_smt, em, bv_cache);
            SymVal {
                pres,
                payload: SymPayload::Int {
                    smt: iv,
                    known_slot: None,
                },
            }
        }
        TermType::String => SymVal {
            pres,
            payload: SymPayload::String(val_smt.to_string()),
        },
        TermType::Entity { ety } => {
            let Some(eid) = entity_eid_smt_checked(val_smt, val_sort, index) else {
                let msg = format!(
                    "枚举实体 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                );
                em.note_unsupported(msg.as_str());
                return SymVal::unsupported(msg);
            };
            SymVal {
                pres,
                payload: SymPayload::Entity {
                    ty: smt_str(&ety.to_string()),
                    eid,
                },
            }
        }
        TermType::Ext {
            xty: cedar_policy_symcc::type_abbrevs::ExtType::Decimal,
        } => {
            let dec_bv = format!("(decimalVal {val_smt})");
            let iv = bridge_bv64_to_int(&dec_bv, em, bv_cache);
            SymVal {
                pres,
                payload: SymPayload::Decimal(iv),
            }
        }
        TermType::Option { ty } => {
            let is_some = format!("((_ is some) {val_smt})");
            let inner_pres = smt_and_many(&[&pres, &is_some]);
            let Some(inner_sort) = unwrap_option_sort(val_sort) else {
                return SymVal::unsupported(format!("无法解析 Option sort `{val_sort}`"));
            };
            let inner_smt = format!("(val {val_smt})");
            resolve_cedar_term_to_symval(
                &inner_smt, inner_sort, ty, inner_pres, index, em, bv_cache,
            )
        }
        TermType::Record { rty } => {
            if rty.is_empty() {
                return SymVal {
                    pres,
                    payload: SymPayload::Record(BTreeMap::new()),
                };
            }
            let Some(rec_info) = index.record_types_by_sort.get(val_sort) else {
                return SymVal::unsupported(format!("缺少记录 sort `{val_sort}` 元数据"));
            };
            if rec_info.fields.len() != rty.len() {
                return SymVal::unsupported(format!(
                    "记录 sort `{val_sort}` 选择器数量 ({}) 与 TermType 字段数 ({}) 不匹配",
                    rec_info.fields.len(),
                    rty.len()
                ));
            }
            let mut fields = BTreeMap::new();
            // `cedar-policy-symcc` 按 `BTreeMap` 键序发出 `{val_sort}_a{idx}`，直接与 `rty.iter()` 按位对齐，
            // 避免属性名含 `", "` 时被注释拆分破坏。
            for (idx, ((fname, fty), (_, fsort))) in
                rty.iter().zip(rec_info.fields.iter()).enumerate()
            {
                let sel = format!("({val_sort}_a{idx} {val_smt})");
                let fval = resolve_cedar_term_to_symval(
                    &sel,
                    fsort,
                    fty,
                    "true".to_string(),
                    index,
                    em,
                    bv_cache,
                );
                fields.insert(fname.to_string(), fval);
            }
            SymVal {
                pres,
                payload: SymPayload::Record(fields),
            }
        }
        TermType::Set { ty } => {
            let Some(elem_sort) = unwrap_set_sort(val_sort) else {
                return SymVal::unsupported(format!("无法解析 Set sort `{val_sort}`"));
            };
            SymVal {
                pres,
                payload: SymPayload::SmtSet {
                    smt: val_smt.to_string(),
                    elem_sort: elem_sort.to_string(),
                    elem_ty: (**ty).clone(),
                },
            }
        }
        other => SymVal::unsupported(format!("暂不支持的上下文/属性类型 {other:?}")),
    }
}

fn resolve_anchored_path(
    ap: &AnchoredPathVar,
    index: &CedarScriptIndex,
    em: &mut SmtEmitter,
    bv_cache: &mut BTreeMap<String, String>,
) -> SymVal {
    let Some((val_smt, val_sort)) = index.var_smt(&ap.val_var) else {
        return SymVal::absent();
    };
    let pres = match &ap.pres_var {
        Some(pv) => index
            .var_smt(pv)
            .map(|(s, _)| s.to_string())
            .unwrap_or_else(|| "true".to_string()),
        None => "true".to_string(),
    };
    resolve_cedar_term_to_symval(val_smt, val_sort, &ap.val_ty, pres, index, em, bv_cache)
}

const MAX_DERIVED_ENTITY_DEPTH: usize = 8;
const MAX_DERIVED_ENTITY_PAIRS: usize = 64;
const MAX_SHARED_STORE_ACKERMANN_PAIRS: usize = 256;

#[derive(Debug, Clone)]
struct DerivedEntityPair {
    guard: String,
    ety: String,
    l_expr: String,
    r_expr: String,
}

#[derive(Debug, Clone)]
struct SideEntityTerm {
    guard: String,
    ety: String,
    expr: String,
    sort: String,
    lit_eid: Option<String>,
}

fn combine_smt_guards(a: &str, b: &str) -> String {
    match (a, b) {
        ("true", other) | (other, "true") => other.to_string(),
        (x, y) if x == y => x.to_string(),
        (x, y) => format!("(and {x} {y})"),
    }
}

fn assert_guarded(em: &mut SmtEmitter, guard: &str, expr: String) {
    if expr == "true" {
        return;
    }
    if guard == "true" {
        em.assert(expr);
    } else {
        em.assert(format!("(=> {guard} {expr})"));
    }
}

fn note_unsupported_residual_tag_uufs(
    index: &CedarScriptIndex,
    side_label: &str,
    em: &mut SmtEmitter,
) {
    for uuf_id in index.uufs_by_id.keys() {
        if uuf_id.starts_with("tagKeys[") || uuf_id.starts_with("tagVals[") {
            em.note_unsupported(format!(
                "{side_label} Cedar 符号索引包含未消除的标签 UUF `{uuf_id}`（上游 EntityRecord 不支持标签）"
            ));
        }
    }
}

fn term_entity_uuf_depth(term: &Term, memo: &mut BTreeMap<Term, usize>) -> usize {
    if let Some(&depth) = memo.get(term) {
        return depth;
    }
    let depth = match term {
        Term::Prim(_) | Term::Var(_) | Term::None(_) => 0,
        Term::Some(inner) => term_entity_uuf_depth(inner, memo),
        Term::Set { elts, .. } => elts
            .iter()
            .map(|e| term_entity_uuf_depth(e, memo))
            .max()
            .unwrap_or(0),
        Term::Record(rec) => rec
            .values()
            .map(|v| term_entity_uuf_depth(v, memo))
            .max()
            .unwrap_or(0),
        Term::App { op, args, .. } => {
            let child_max = args
                .iter()
                .map(|a| term_entity_uuf_depth(a, memo))
                .max()
                .unwrap_or(0);
            let is_entity_uuf = matches!(
                op,
                Op::Uuf(uuf)
                    if uuf.id.starts_with("attrs[")
                        || uuf.id.starts_with("ancs[")
                        || uuf.id.starts_with("tagKeys[")
                        || uuf.id.starts_with("tagVals[")
            );
            if is_entity_uuf {
                child_max.saturating_add(1)
            } else {
                child_max
            }
        }
    };
    memo.insert(term.clone(), depth);
    depth
}

fn collect_env_entity_uuf_depth(env: &CompiledEnvBundle) -> usize {
    let mut memo = BTreeMap::new();
    let mut max_depth = 0usize;
    for t in env.enforce_terms() {
        max_depth = max_depth.max(term_entity_uuf_depth(t, &mut memo));
    }
    max_depth = max_depth.max(term_entity_uuf_depth(env.cedar_raw_allow(), &mut memo));
    max_depth = max_depth.max(term_entity_uuf_depth(env.cedar_error_term(), &mut memo));
    for r in env.compiled_rules() {
        max_depth = max_depth.max(term_entity_uuf_depth(&r.error_term, &mut memo));
    }
    max_depth
}

fn entity_has_any_uuf(index: &CedarScriptIndex, ety: &str) -> bool {
    let attrs_key = format!("attrs[{ety}]");
    if index.uufs_by_id.contains_key(&attrs_key) {
        return true;
    }
    let ancs_prefix = format!("ancs[{ety}, ");
    index
        .uufs_by_id
        .keys()
        .any(|k| k.starts_with(&ancs_prefix) && k.ends_with(']'))
}

fn entity_schema_ancestors_match(
    lhs_env: &CompiledEnvBundle,
    rhs_env: &CompiledEnvBundle,
    ety: &str,
) -> bool {
    let l_ancs: Option<BTreeSet<String>> = lhs_env
        .symenv()
        .entities
        .iter()
        .find(|(k, _)| k.to_string() == ety)
        .map(|(_, d)| d.ancestors.keys().map(ToString::to_string).collect());
    let r_ancs: Option<BTreeSet<String>> = rhs_env
        .symenv()
        .entities
        .iter()
        .find(|(k, _)| k.to_string() == ety)
        .map(|(_, d)| d.ancestors.keys().map(ToString::to_string).collect());
    l_ancs == r_ancs
}

fn entity_sort_for_type<'a>(index: &'a CedarScriptIndex, ety: &str) -> Option<&'a str> {
    index
        .entity_types_by_sort
        .iter()
        .find(|(_, info)| info.cedar_type == ety)
        .map(|(sort, _)| sort.as_str())
}

fn extract_side_entities_from_value(
    expr: &str,
    sort: &str,
    ty: &TermType,
    index: &CedarScriptIndex,
    guard: &str,
    out: &mut Vec<SideEntityTerm>,
    em: &mut SmtEmitter,
) {
    match ty {
        TermType::Option { ty: inner } => {
            if let Some(inner_sort) = unwrap_option_sort(sort) {
                let is_some = format!("((_ is some) {expr})");
                let inner_guard = combine_smt_guards(guard, &is_some);
                extract_side_entities_from_value(
                    &format!("(val {expr})"),
                    inner_sort,
                    inner,
                    index,
                    &inner_guard,
                    out,
                    em,
                );
            }
        }
        TermType::Entity { ety } => {
            out.push(SideEntityTerm {
                guard: guard.to_string(),
                ety: ety.to_string(),
                expr: expr.to_string(),
                sort: sort.to_string(),
                lit_eid: None,
            });
        }
        TermType::Record { rty } => {
            if rty.is_empty() {
                return;
            }
            let Some(rec_info) = index.record_types_by_sort.get(sort) else {
                return;
            };
            if rec_info.fields.len() != rty.len() {
                return;
            }
            for (i, ((_, fty), (_, fsort))) in rty.iter().zip(rec_info.fields.iter()).enumerate() {
                let sel = format!("({sort}_a{i} {expr})");
                extract_side_entities_from_value(&sel, fsort, fty, index, guard, out, em);
            }
        }
        TermType::Set { ty: elem_ty } if term_type_contains_entity(elem_ty) => {
            let is_closed_enum = matches!(elem_ty.as_ref(), TermType::Entity { ety } if {
                unwrap_set_sort(sort)
                    .and_then(|es| index.entity_types_by_sort.get(es))
                    .is_some_and(|info| info.cedar_type == ety.to_string() && info.enum_members.is_some())
            });
            if !is_closed_enum {
                em.note_unsupported(format!("共享实体存储桥接暂不支持开放实体集合属性 `{sort}`"));
            }
        }
        _ => {}
    }
}

fn collect_side_entity_terms(
    env: &CompiledEnvBundle,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    max_uuf_depth: usize,
    em: &mut SmtEmitter,
) -> BTreeMap<String, Vec<SideEntityTerm>> {
    let mut by_ty: BTreeMap<String, Vec<SideEntityTerm>> = BTreeMap::new();
    let mut seen: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut worklist: VecDeque<(SideEntityTerm, usize, bool)> = VecDeque::new();
    let mut derived_count = 0usize;

    let enqueue = |term: SideEntityTerm,
                   depth: usize,
                   is_root: bool,
                   seen: &mut BTreeSet<(String, String, String)>,
                   worklist: &mut VecDeque<(SideEntityTerm, usize, bool)>,
                   derived_count: &mut usize,
                   em: &mut SmtEmitter| {
        let key = (term.ety.clone(), term.expr.clone(), term.guard.clone());
        if !seen.insert(key) {
            return;
        }
        if !is_root && depth > 0 {
            *derived_count += 1;
            if *derived_count > MAX_DERIVED_ENTITY_PAIRS {
                em.note_unsupported(format!(
                    "共享实体存储桥接派生实体数量超过上限 {MAX_DERIVED_ENTITY_PAIRS}"
                ));
                return;
            }
        }
        worklist.push_back((term, depth, is_root));
    };

    if let Some((ps, psort)) = index.var_smt(&plan.principal_var) {
        enqueue(
            SideEntityTerm {
                guard: "true".to_string(),
                ety: plan.principal_ty.clone(),
                expr: ps.to_string(),
                sort: psort.to_string(),
                lit_eid: None,
            },
            0,
            true,
            &mut seen,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }
    if let Some((rs, rsort)) = index.var_smt(&plan.resource_var) {
        enqueue(
            SideEntityTerm {
                guard: "true".to_string(),
                ety: plan.resource_ty.clone(),
                expr: rs.to_string(),
                sort: rsort.to_string(),
                lit_eid: None,
            },
            0,
            true,
            &mut seen,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }
    for (ety, eid) in literal_entities {
        if let (Some(es), Some(esort)) = (
            entity_literal_smt(ety, eid, index),
            entity_sort_for_type(index, ety),
        ) {
            enqueue(
                SideEntityTerm {
                    guard: "true".to_string(),
                    ety: ety.clone(),
                    expr: es,
                    sort: esort.to_string(),
                    lit_eid: Some(eid.clone()),
                },
                0,
                true,
                &mut seen,
                &mut worklist,
                &mut derived_count,
                em,
            );
        }
    }
    for info in index.entity_types_by_sort.values() {
        if is_action_entity_type(&info.cedar_type) {
            continue;
        }
        if let Some(members) = &info.enum_members {
            for m in members {
                if let Some(es) = entity_literal_smt(&info.cedar_type, m, index) {
                    enqueue(
                        SideEntityTerm {
                            guard: "true".to_string(),
                            ety: info.cedar_type.clone(),
                            expr: es,
                            sort: info.smt_sort.clone(),
                            lit_eid: Some(m.clone()),
                        },
                        0,
                        true,
                        &mut seen,
                        &mut worklist,
                        &mut derived_count,
                        em,
                    );
                }
            }
        }
    }
    let mut anchored_extracted = Vec::new();
    for (path, ap) in &plan.context_paths {
        if path
            .first()
            .is_some_and(|k| is_hoisted_context_attr(k) || plan.leaf_vars.contains_key(k))
        {
            continue;
        }
        let Some((vs, vsort)) = index.var_smt(&ap.val_var) else {
            continue;
        };
        let guard = ap
            .pres_var
            .as_deref()
            .and_then(|v| index.var_smt(v))
            .map(|(s, _)| s)
            .unwrap_or("true");
        extract_side_entities_from_value(
            vs,
            vsort,
            &ap.val_ty,
            index,
            guard,
            &mut anchored_extracted,
            em,
        );
    }
    for t in anchored_extracted.drain(..) {
        enqueue(
            t,
            0,
            false,
            &mut seen,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }
    for (path, ap) in &plan.scope_paths {
        let Some((vs, vsort)) = index.var_smt(&ap.val_var) else {
            continue;
        };
        let guard = ap
            .pres_var
            .as_deref()
            .and_then(|v| index.var_smt(v))
            .map(|(s, _)| s)
            .unwrap_or("true");
        let depth = usize::from(path.len() >= 2);
        extract_side_entities_from_value(
            vs,
            vsort,
            &ap.val_ty,
            index,
            guard,
            &mut anchored_extracted,
            em,
        );
        for t in anchored_extracted.drain(..) {
            enqueue(
                t,
                depth,
                false,
                &mut seen,
                &mut worklist,
                &mut derived_count,
                em,
            );
        }
    }

    while let Some((term, depth, _is_root)) = worklist.pop_front() {
        by_ty
            .entry(term.ety.clone())
            .or_default()
            .push(term.clone());
        if depth >= max_uuf_depth || is_action_entity_type(&term.ety) {
            continue;
        }
        let attrs_key = format!("attrs[{}]", term.ety);
        let (Some(uuf), Some(attrs_ty)) = (
            index.uufs_by_id.get(&attrs_key),
            lookup_entity_attrs_term_type(env, &term.ety),
        ) else {
            continue;
        };
        let attrs_expr = format!("({} {})", uuf.smt_name, term.expr);
        let mut next_terms = Vec::new();
        extract_side_entities_from_value(
            &attrs_expr,
            &uuf.ret_sort,
            &attrs_ty,
            index,
            &term.guard,
            &mut next_terms,
            em,
        );
        for nt in next_terms {
            enqueue(
                nt,
                depth + 1,
                false,
                &mut seen,
                &mut worklist,
                &mut derived_count,
                em,
            );
            if derived_count > MAX_DERIVED_ENTITY_PAIRS {
                break;
            }
        }
    }
    by_ty
}

/// 强制双策略查询的 `lhs` 与 `rhs` 两个 Cedar 块共享同一原始请求（`principal`、`resource`、基础 `context` 与实体属性/祖先）。
#[allow(clippy::too_many_arguments)]
pub fn emit_dual_side_cedar_bridge(
    lhs_env: &CompiledEnvBundle,
    lhs_plan: &CedarAnchorPlan,
    lhs_idx: &CedarScriptIndex,
    lhs_bridge: &CedarBridge,
    rhs_env: &CompiledEnvBundle,
    rhs_plan: &CedarAnchorPlan,
    rhs_idx: &CedarScriptIndex,
    rhs_bridge: &CedarBridge,
    literal_entities: &BTreeSet<(String, String)>,
    em: &mut SmtEmitter,
) {
    note_unsupported_residual_tag_uufs(lhs_idx, "左侧", em);
    note_unsupported_residual_tag_uufs(rhs_idx, "右侧", em);

    if let (Some(lc), Some(rc)) = (
        lhs_bridge.context_smt.as_deref(),
        rhs_bridge.context_smt.as_deref(),
    ) {
        em.record_shared_event_contexts(lc, rc);
    }
    let mut p_enum_ok = true;
    if lhs_plan.principal_ty == rhs_plan.principal_ty
        && let (Some((_, lsort)), Some((_, rsort))) = (
            lhs_idx.var_smt(&lhs_plan.principal_var),
            rhs_idx.var_smt(&rhs_plan.principal_var),
        )
    {
        p_enum_ok =
            check_entity_enum_compat(&lhs_plan.principal_ty, lsort, lhs_idx, rsort, rhs_idx, em);
    }
    if p_enum_ok && let Some(peq) = sym_dom_eq_checked(&lhs_bridge.principal, &rhs_bridge.principal)
    {
        em.assert(peq);
    }
    let mut r_enum_ok = true;
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && let (Some((_, lsort)), Some((_, rsort))) = (
            lhs_idx.var_smt(&lhs_plan.resource_var),
            rhs_idx.var_smt(&rhs_plan.resource_var),
        )
    {
        r_enum_ok =
            check_entity_enum_compat(&lhs_plan.resource_ty, lsort, lhs_idx, rsort, rhs_idx, em);
    }
    if r_enum_ok && let Some(req) = sym_dom_eq_checked(&lhs_bridge.resource, &rhs_bridge.resource) {
        em.assert(req);
    }
    check_dual_context_schema_compat(lhs_env, lhs_plan, rhs_env, rhs_plan, em);

    let max_uuf_depth =
        collect_env_entity_uuf_depth(lhs_env).max(collect_env_entity_uuf_depth(rhs_env));
    if max_uuf_depth > MAX_DERIVED_ENTITY_DEPTH {
        em.note_unsupported(format!(
            "双侧 Cedar 派生实体解引用深度 {max_uuf_depth} 超过有界桥接上限 {MAX_DERIVED_ENTITY_DEPTH}"
        ));
    }
    let eff_max_depth = max_uuf_depth.min(MAX_DERIVED_ENTITY_DEPTH);

    // 收集各实体类型的候选跨块句柄对 `(guard, lhs_smt, rhs_smt)`（含字面实体、枚举成员、作用域实体及派生实体）。
    let mut candidates_by_ty: BTreeMap<String, Vec<(String, String, String)>> = BTreeMap::new();
    let mut push_cand = |ety: &str, guard: String, l: String, r: String| {
        let entry = candidates_by_ty.entry(ety.to_string()).or_default();
        let triple = (guard, l, r);
        if !entry.contains(&triple) {
            entry.push(triple);
        }
    };

    let mut worklist: VecDeque<(DerivedEntityPair, usize, bool, bool)> = VecDeque::new();
    let mut seen_pairs: BTreeSet<(String, String, String, String)> = BTreeSet::new();
    let mut derived_count = 0usize;
    let enqueue_pair = |pair: DerivedEntityPair,
                        depth: usize,
                        is_root: bool,
                        attrs_bridged: bool,
                        seen_pairs: &mut BTreeSet<(String, String, String, String)>,
                        worklist: &mut VecDeque<(DerivedEntityPair, usize, bool, bool)>,
                        derived_count: &mut usize,
                        em: &mut SmtEmitter| {
        let key = (
            pair.ety.clone(),
            pair.l_expr.clone(),
            pair.r_expr.clone(),
            pair.guard.clone(),
        );
        if !seen_pairs.insert(key) {
            return;
        }
        if !is_root && depth > 0 {
            *derived_count += 1;
            if *derived_count > MAX_DERIVED_ENTITY_PAIRS {
                em.note_unsupported(format!(
                    "双侧 Cedar 派生实体桥接对数量超过上限 {MAX_DERIVED_ENTITY_PAIRS}"
                ));
                return;
            }
        }
        worklist.push_back((pair, depth, is_root, attrs_bridged));
    };

    // 对齐共享的非提升 context 叶路径与 scope 路径，并收集其中出现的实体句柄对。
    let is_lhs_hoisted_path = |path: &[String]| {
        path.first()
            .is_some_and(|k| is_hoisted_context_attr(k) || lhs_plan.leaf_vars.contains_key(k))
    };
    let is_rhs_hoisted_path = |path: &[String]| {
        path.first()
            .is_some_and(|k| is_hoisted_context_attr(k) || rhs_plan.leaf_vars.contains_key(k))
    };
    let mut discovered = Vec::new();
    for path in &lhs_plan.base_context_leaf_paths {
        if is_lhs_hoisted_path(path) {
            continue;
        }
        match (
            lhs_plan.context_paths.get(path),
            rhs_plan.context_paths.get(path),
        ) {
            (Some(lap), Some(rap)) => {
                bridge_anchored_path_pair(lap, lhs_idx, rap, rhs_idx, em, Some(&mut discovered));
                for pair in discovered.drain(..) {
                    enqueue_pair(
                        pair,
                        0,
                        false,
                        false,
                        &mut seen_pairs,
                        &mut worklist,
                        &mut derived_count,
                        em,
                    );
                }
            }
            (Some(_), None) => {
                em.note_unsupported(format!(
                    "双侧 Cedar 上下文叶路径 `{}` 仅在左侧存在，封闭记录语义下无法无损桥接",
                    path.join(".")
                ));
            }
            _ => {}
        }
    }
    for path in &rhs_plan.base_context_leaf_paths {
        if is_rhs_hoisted_path(path) {
            continue;
        }
        if rhs_plan.context_paths.contains_key(path) && !lhs_plan.context_paths.contains_key(path) {
            em.note_unsupported(format!(
                "双侧 Cedar 上下文叶路径 `{}` 仅在右侧存在，封闭记录语义下无法无损桥接",
                path.join(".")
            ));
        }
    }
    for (path, lap) in &lhs_plan.scope_paths {
        if let Some(rap) = rhs_plan.scope_paths.get(path) {
            bridge_anchored_path_pair(lap, lhs_idx, rap, rhs_idx, em, Some(&mut discovered));
            let depth = usize::from(path.len() >= 2);
            for pair in discovered.drain(..) {
                enqueue_pair(
                    pair,
                    depth,
                    false,
                    false,
                    &mut seen_pairs,
                    &mut worklist,
                    &mut derived_count,
                    em,
                );
            }
        }
    }

    // 桥接 principal / resource 的完整属性记录锚点，并提取其深度 1 的派生实体属性（如 `principal.manager`）。
    let p_attrs_bridged = bridge_entity_attrs_var_pair(
        lhs_plan.principal_attrs_var.as_ref(),
        lhs_idx,
        rhs_plan.principal_attrs_var.as_ref(),
        rhs_idx,
        em,
        Some(&mut discovered),
    );
    for pair in discovered.drain(..) {
        enqueue_pair(
            pair,
            1,
            false,
            false,
            &mut seen_pairs,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }
    let r_attrs_bridged = bridge_entity_attrs_var_pair(
        lhs_plan.resource_attrs_var.as_ref(),
        lhs_idx,
        rhs_plan.resource_attrs_var.as_ref(),
        rhs_idx,
        em,
        Some(&mut discovered),
    );
    for pair in discovered.drain(..) {
        enqueue_pair(
            pair,
            1,
            false,
            false,
            &mut seen_pairs,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }

    if lhs_plan.principal_ty == rhs_plan.principal_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.principal_var),
            rhs_idx.var_smt(&rhs_plan.principal_var),
        )
    {
        enqueue_pair(
            DerivedEntityPair {
                guard: "true".to_string(),
                ety: lhs_plan.principal_ty.clone(),
                l_expr: ls.to_string(),
                r_expr: rs.to_string(),
            },
            0,
            true,
            p_attrs_bridged,
            &mut seen_pairs,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.resource_var),
            rhs_idx.var_smt(&rhs_plan.resource_var),
        )
    {
        enqueue_pair(
            DerivedEntityPair {
                guard: "true".to_string(),
                ety: lhs_plan.resource_ty.clone(),
                l_expr: ls.to_string(),
                r_expr: rs.to_string(),
            },
            0,
            true,
            r_attrs_bridged,
            &mut seen_pairs,
            &mut worklist,
            &mut derived_count,
            em,
        );
    }
    for (ety, eid) in literal_entities {
        if let (Some(ls), Some(rs)) = (
            entity_literal_smt(ety, eid, lhs_idx),
            entity_literal_smt(ety, eid, rhs_idx),
        ) {
            enqueue_pair(
                DerivedEntityPair {
                    guard: "true".to_string(),
                    ety: ety.clone(),
                    l_expr: ls,
                    r_expr: rs,
                },
                0,
                true,
                false,
                &mut seen_pairs,
                &mut worklist,
                &mut derived_count,
                em,
            );
        }
    }
    for info in lhs_idx.entity_types_by_sort.values() {
        if let Some(members) = &info.enum_members {
            let need_uuf = !is_action_entity_type(&info.cedar_type)
                && (entity_has_any_uuf(lhs_idx, &info.cedar_type)
                    || entity_has_any_uuf(rhs_idx, &info.cedar_type));
            for m in members {
                if let (Some(ls), Some(rs)) = (
                    entity_literal_smt(&info.cedar_type, m, lhs_idx),
                    entity_literal_smt(&info.cedar_type, m, rhs_idx),
                ) {
                    push_cand(&info.cedar_type, "true".to_string(), ls.clone(), rs.clone());
                    if need_uuf {
                        enqueue_pair(
                            DerivedEntityPair {
                                guard: "true".to_string(),
                                ety: info.cedar_type.clone(),
                                l_expr: ls,
                                r_expr: rs,
                            },
                            0,
                            false,
                            false,
                            &mut seen_pairs,
                            &mut worklist,
                            &mut derived_count,
                            em,
                        );
                    }
                }
            }
        }
    }

    // 有界 BFS 递归桥接派生实体的 `attrs[*]`，同时补全跨 sort `ancs[*]` 所需的候选实体集合。
    let mut ancs_targets: Vec<(DerivedEntityPair, usize, bool)> = Vec::new();
    while let Some((pair, depth, is_root, attrs_bridged)) = worklist.pop_front() {
        push_cand(
            &pair.ety,
            pair.guard.clone(),
            pair.l_expr.clone(),
            pair.r_expr.clone(),
        );
        if !attrs_bridged && !is_action_entity_type(&pair.ety) && (is_root || depth < eff_max_depth)
        {
            let attrs_key = format!("attrs[{}]", pair.ety);
            if let (Some(lty), Some(rty)) = (
                lookup_entity_attrs_term_type(lhs_env, &pair.ety),
                lookup_entity_attrs_term_type(rhs_env, &pair.ety),
            ) {
                if let (Some(lu), Some(ru)) = (
                    lhs_idx.uufs_by_id.get(&attrs_key),
                    rhs_idx.uufs_by_id.get(&attrs_key),
                ) {
                    let l_expr = format!("({} {})", lu.smt_name, pair.l_expr);
                    let r_expr = format!("({} {})", ru.smt_name, pair.r_expr);
                    let mut next_entities = Vec::new();
                    if let Some(eq) = bridge_smt_values_inner(
                        &l_expr,
                        &lu.ret_sort,
                        &lty,
                        lhs_idx,
                        &r_expr,
                        &ru.ret_sort,
                        &rty,
                        rhs_idx,
                        em,
                        &pair.guard,
                        Some(&mut next_entities),
                    ) {
                        assert_guarded(em, &pair.guard, eq);
                    }
                    if depth < eff_max_depth {
                        for next in next_entities {
                            enqueue_pair(
                                next,
                                depth + 1,
                                false,
                                false,
                                &mut seen_pairs,
                                &mut worklist,
                                &mut derived_count,
                                em,
                            );
                            if derived_count > MAX_DERIVED_ENTITY_PAIRS {
                                break;
                            }
                        }
                    }
                } else if lty != rty {
                    em.note_unsupported(format!(
                        "双侧实体 `{}` 属性记录类型不一致（{lty:?} vs {rty:?}），无法无损桥接",
                        pair.ety
                    ));
                }
            }
        }
        ancs_targets.push((pair, depth, is_root));
    }

    for (pair, depth, is_root) in &ancs_targets {
        if *is_root || *depth < eff_max_depth {
            let eqs = collect_entity_ancestors_eqs_guarded(
                &pair.l_expr,
                &pair.r_expr,
                &pair.ety,
                lhs_env,
                lhs_idx,
                rhs_env,
                rhs_idx,
                &candidates_by_ty,
                *is_root,
                em,
            );
            for eq in eqs {
                assert_guarded(em, &pair.guard, eq);
            }
        }
    }
}

/// 跨不同请求块桥接同一实体存储（对齐字面实体、枚举成员及有界深度内任意同 UID 实体/派生实体的祖先与属性，不强制主体或资源相等）。
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_shared_entity_store_bridge(
    lhs_env: &CompiledEnvBundle,
    lhs_plan: &CedarAnchorPlan,
    lhs_idx: &CedarScriptIndex,
    lhs_bridge: &CedarBridge,
    rhs_env: &CompiledEnvBundle,
    rhs_plan: &CedarAnchorPlan,
    rhs_idx: &CedarScriptIndex,
    rhs_bridge: &CedarBridge,
    literal_entities: &BTreeSet<(String, String)>,
    em: &mut SmtEmitter,
) {
    note_unsupported_residual_tag_uufs(lhs_idx, "左侧", em);
    note_unsupported_residual_tag_uufs(rhs_idx, "右侧", em);

    let max_uuf_depth =
        collect_env_entity_uuf_depth(lhs_env).max(collect_env_entity_uuf_depth(rhs_env));
    if max_uuf_depth > MAX_DERIVED_ENTITY_DEPTH {
        em.note_unsupported(format!(
            "共享实体存储桥接派生实体解引用深度 {max_uuf_depth} 超过上限 {MAX_DERIVED_ENTITY_DEPTH}"
        ));
    }
    let eff_max_depth = max_uuf_depth.min(MAX_DERIVED_ENTITY_DEPTH);

    let lhs_terms = collect_side_entity_terms(
        lhs_env,
        lhs_plan,
        lhs_idx,
        literal_entities,
        eff_max_depth,
        em,
    );
    let rhs_terms = collect_side_entity_terms(
        rhs_env,
        rhs_plan,
        rhs_idx,
        literal_entities,
        eff_max_depth,
        em,
    );

    let mut candidates_by_ty: BTreeMap<String, Vec<(String, String, String)>> = BTreeMap::new();
    let mut uncond_lits: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut push_cand = |ety: &str, l: String, r: String| {
        let entry = candidates_by_ty.entry(ety.to_string()).or_default();
        let triple = ("true".to_string(), l, r);
        if !entry.contains(&triple) {
            entry.push(triple);
        }
    };
    for (ety, eid) in literal_entities {
        if let (Some(ls), Some(rs)) = (
            entity_literal_smt(ety, eid, lhs_idx),
            entity_literal_smt(ety, eid, rhs_idx),
        ) {
            push_cand(ety, ls, rs);
            uncond_lits
                .entry(ety.clone())
                .or_default()
                .insert(eid.clone());
        }
    }
    for info in lhs_idx.entity_types_by_sort.values() {
        if let Some(members) = &info.enum_members {
            for m in members {
                if let (Some(ls), Some(rs)) = (
                    entity_literal_smt(&info.cedar_type, m, lhs_idx),
                    entity_literal_smt(&info.cedar_type, m, rhs_idx),
                ) {
                    push_cand(&info.cedar_type, ls, rs);
                    if !is_action_entity_type(&info.cedar_type) {
                        uncond_lits
                            .entry(info.cedar_type.clone())
                            .or_default()
                            .insert(m.clone());
                    }
                }
            }
        }
    }

    let mut ackermann_pairs = 0usize;
    let push_cross_anc_members = |ety: &str,
                                  l_smt: &str,
                                  r_smt: &str,
                                  prem: &str,
                                  eqs: &mut Vec<String>,
                                  ackermann_pairs: &mut usize,
                                  em: &mut SmtEmitter| {
        let prefix = format!("ancs[{ety}, ");
        for (uuf_id, l_uuf) in &lhs_idx.uufs_by_id {
            let Some(anc_ety) = uuf_id
                .strip_prefix(&prefix)
                .and_then(|s| s.strip_suffix(']'))
            else {
                continue;
            };
            let Some(r_uuf) = rhs_idx.uufs_by_id.get(uuf_id) else {
                continue;
            };
            if l_uuf.ret_sort == r_uuf.ret_sort {
                continue;
            }
            let (Some(l_ancs), Some(r_ancs)) = (lhs_terms.get(anc_ety), rhs_terms.get(anc_ety))
            else {
                continue;
            };
            let l_set = format!("({} {l_smt})", l_uuf.smt_name);
            let r_set = format!("({} {r_smt})", r_uuf.smt_name);
            let shared_lits = uncond_lits.get(anc_ety);
            for la in l_ancs {
                if la
                    .lit_eid
                    .as_ref()
                    .is_some_and(|e| shared_lits.is_some_and(|s| s.contains(e)))
                {
                    continue;
                }
                for ra in r_ancs {
                    if ra
                        .lit_eid
                        .as_ref()
                        .is_some_and(|e| shared_lits.is_some_and(|s| s.contains(e)))
                    {
                        continue;
                    }
                    if let (Some(lk), Some(rk)) = (&la.lit_eid, &ra.lit_eid)
                        && lk != rk
                    {
                        continue;
                    }
                    *ackermann_pairs += 1;
                    if *ackermann_pairs > MAX_SHARED_STORE_ACKERMANN_PAIRS {
                        em.note_unsupported(format!(
                            "共享实体存储 Ackermann 同余对数量超过上限 {MAX_SHARED_STORE_ACKERMANN_PAIRS}"
                        ));
                        return;
                    }
                    let (Some(le), Some(re)) = (
                        entity_eid_smt_checked(&la.expr, &la.sort, lhs_idx),
                        entity_eid_smt_checked(&ra.expr, &ra.sort, rhs_idx),
                    ) else {
                        em.note_unsupported(format!(
                            "枚举实体 `{anc_ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                        ));
                        continue;
                    };
                    let cond = combine_smt_guards(
                        prem,
                        &combine_smt_guards(
                            &combine_smt_guards(&la.guard, &ra.guard),
                            &format!("(= {le} {re})"),
                        ),
                    );
                    let mem_eq = format!(
                        "(= (set.member {} {l_set}) (set.member {} {r_set}))",
                        la.expr, ra.expr
                    );
                    if cond == "true" {
                        eqs.push(mem_eq);
                    } else {
                        eqs.push(format!("(=> {cond} {mem_eq})"));
                    }
                }
            }
        }
    };

    // 1. 无条件桥接双侧共享的字面实体与封闭枚举成员。
    for (ety, eids) in &uncond_lits {
        let is_lit_root = literal_entities.iter().any(|(t, _)| t == ety);
        if !is_lit_root && !entity_has_any_uuf(lhs_idx, ety) && !entity_has_any_uuf(rhs_idx, ety) {
            continue;
        }
        let attrs_key = format!("attrs[{ety}]");
        for eid in eids {
            let (Some(ls), Some(rs)) = (
                entity_literal_smt(ety, eid, lhs_idx),
                entity_literal_smt(ety, eid, rhs_idx),
            ) else {
                continue;
            };
            let strict_root = literal_entities.contains(&(ety.clone(), eid.clone()));
            let mut eqs = collect_entity_ancestors_eqs_guarded(
                &ls,
                &rs,
                ety,
                lhs_env,
                lhs_idx,
                rhs_env,
                rhs_idx,
                &candidates_by_ty,
                strict_root,
                em,
            );
            push_cross_anc_members(ety, &ls, &rs, "true", &mut eqs, &mut ackermann_pairs, em);
            for eq in eqs {
                em.assert(eq);
            }
            if !is_action_entity_type(ety)
                && let (Some(lu), Some(ru)) = (
                    lhs_idx.uufs_by_id.get(&attrs_key),
                    rhs_idx.uufs_by_id.get(&attrs_key),
                )
                && let (Some(lty), Some(rty)) = (
                    lookup_entity_attrs_term_type(lhs_env, ety),
                    lookup_entity_attrs_term_type(rhs_env, ety),
                )
            {
                let l_expr = format!("({} {ls})", lu.smt_name);
                let r_expr = format!("({} {rs})", ru.smt_name);
                if let Some(eq) = bridge_smt_values(
                    &l_expr,
                    &lu.ret_sort,
                    &lty,
                    lhs_idx,
                    &r_expr,
                    &ru.ret_sort,
                    &rty,
                    rhs_idx,
                    em,
                ) {
                    em.assert(eq);
                }
            }
        }
    }

    // 2. 对双侧同类型的符号实体项（含作用域实体、上下文实体与派生实体属性）施加有界 Ackermann 同余。
    let all_tys: BTreeSet<String> = lhs_terms
        .keys()
        .filter(|t| rhs_terms.contains_key(*t))
        .cloned()
        .collect();
    for ety in &all_tys {
        if is_action_entity_type(ety) {
            continue;
        }
        let attrs_key = format!("attrs[{ety}]");
        let has_shared_attrs = lhs_idx.uufs_by_id.contains_key(&attrs_key)
            && rhs_idx.uufs_by_id.contains_key(&attrs_key);
        let ancs_prefix = format!("ancs[{ety}, ");
        let has_any_ancs = lhs_idx
            .uufs_by_id
            .keys()
            .chain(rhs_idx.uufs_by_id.keys())
            .any(|k| k.starts_with(&ancs_prefix) && k.ends_with(']'));
        if !has_shared_attrs && !has_any_ancs {
            continue;
        }
        let shared_lits = uncond_lits.get(ety);
        let (Some(l_list), Some(r_list)) = (lhs_terms.get(ety), rhs_terms.get(ety)) else {
            continue;
        };
        for lt in l_list {
            if lt
                .lit_eid
                .as_ref()
                .is_some_and(|e| shared_lits.is_some_and(|s| s.contains(e)))
            {
                continue;
            }
            for rt in r_list {
                if rt
                    .lit_eid
                    .as_ref()
                    .is_some_and(|e| shared_lits.is_some_and(|s| s.contains(e)))
                {
                    continue;
                }
                if let (Some(lk), Some(rk)) = (&lt.lit_eid, &rt.lit_eid)
                    && lk != rk
                {
                    continue;
                }
                ackermann_pairs += 1;
                if ackermann_pairs > MAX_SHARED_STORE_ACKERMANN_PAIRS {
                    em.note_unsupported(format!(
                        "共享实体存储 Ackermann 同余对数量超过上限 {MAX_SHARED_STORE_ACKERMANN_PAIRS}"
                    ));
                    return;
                }
                if !check_entity_enum_compat(ety, &lt.sort, lhs_idx, &rt.sort, rhs_idx, em) {
                    continue;
                }
                let (Some(l_eid), Some(r_eid)) = (
                    entity_eid_smt_checked(&lt.expr, &lt.sort, lhs_idx),
                    entity_eid_smt_checked(&rt.expr, &rt.sort, rhs_idx),
                ) else {
                    em.note_unsupported(format!(
                        "枚举实体 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                    ));
                    continue;
                };
                let is_scope_root_pair = (ety == &lhs_plan.principal_ty
                    && ety == &rhs_plan.principal_ty
                    && lhs_idx
                        .var_smt(&lhs_plan.principal_var)
                        .is_some_and(|(s, _)| s == lt.expr)
                    && rhs_idx
                        .var_smt(&rhs_plan.principal_var)
                        .is_some_and(|(s, _)| s == rt.expr))
                    || (ety == &lhs_plan.resource_ty
                        && ety == &rhs_plan.resource_ty
                        && lhs_idx
                            .var_smt(&lhs_plan.resource_var)
                            .is_some_and(|(s, _)| s == lt.expr)
                        && rhs_idx
                            .var_smt(&rhs_plan.resource_var)
                            .is_some_and(|(s, _)| s == rt.expr));
                let prem = combine_smt_guards(
                    &combine_smt_guards(&lt.guard, &rt.guard),
                    &format!("(= {l_eid} {r_eid})"),
                );
                let mut eqs = collect_entity_ancestors_eqs_guarded(
                    &lt.expr,
                    &rt.expr,
                    ety,
                    lhs_env,
                    lhs_idx,
                    rhs_env,
                    rhs_idx,
                    &candidates_by_ty,
                    is_scope_root_pair,
                    em,
                );
                if has_shared_attrs
                    && let (Some(lu), Some(ru)) = (
                        lhs_idx.uufs_by_id.get(&attrs_key),
                        rhs_idx.uufs_by_id.get(&attrs_key),
                    )
                    && let (Some(lty), Some(rty)) = (
                        lookup_entity_attrs_term_type(lhs_env, ety),
                        lookup_entity_attrs_term_type(rhs_env, ety),
                    )
                {
                    let l_expr = format!("({} {})", lu.smt_name, lt.expr);
                    let r_expr = format!("({} {})", ru.smt_name, rt.expr);
                    if let Some(eq) = bridge_smt_values(
                        &l_expr,
                        &lu.ret_sort,
                        &lty,
                        lhs_idx,
                        &r_expr,
                        &ru.ret_sort,
                        &rty,
                        rhs_idx,
                        em,
                    ) {
                        eqs.push(eq);
                    }
                }
                if !eqs.is_empty() {
                    let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                    assert_guarded(em, &prem, smt_and_many(&refs));
                }
                let mut cross_eqs = Vec::new();
                push_cross_anc_members(
                    ety,
                    &lt.expr,
                    &rt.expr,
                    &prem,
                    &mut cross_eqs,
                    &mut ackermann_pairs,
                    em,
                );
                for ceq in cross_eqs {
                    em.assert(ceq);
                }
            }
        }
    }

    // 3. 保留主/资源属性锚点变量兜底（当索引未直接暴露 `attrs[*]` UUF 时仍对齐）。
    let p_attrs_key = format!("attrs[{}]", lhs_plan.principal_ty);
    if lhs_plan.principal_ty == rhs_plan.principal_ty
        && !(lhs_idx.uufs_by_id.contains_key(&p_attrs_key)
            && rhs_idx.uufs_by_id.contains_key(&p_attrs_key))
        && lhs_idx.var_smt(&lhs_plan.principal_var).is_some()
        && rhs_idx.var_smt(&rhs_plan.principal_var).is_some()
        && let Some(eq) = collect_entity_attrs_var_eq(
            lhs_plan.principal_attrs_var.as_ref(),
            lhs_idx,
            rhs_plan.principal_attrs_var.as_ref(),
            rhs_idx,
            em,
            None,
        )
    {
        let same_p = sym_dom_eq(&lhs_bridge.principal, &rhs_bridge.principal);
        assert_guarded(em, &same_p, eq);
    }
    let r_attrs_key = format!("attrs[{}]", lhs_plan.resource_ty);
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && !(lhs_idx.uufs_by_id.contains_key(&r_attrs_key)
            && rhs_idx.uufs_by_id.contains_key(&r_attrs_key))
        && lhs_idx.var_smt(&lhs_plan.resource_var).is_some()
        && rhs_idx.var_smt(&rhs_plan.resource_var).is_some()
        && let Some(eq) = collect_entity_attrs_var_eq(
            lhs_plan.resource_attrs_var.as_ref(),
            lhs_idx,
            rhs_plan.resource_attrs_var.as_ref(),
            rhs_idx,
            em,
            None,
        )
    {
        let same_r = sym_dom_eq(&lhs_bridge.resource, &rhs_bridge.resource);
        assert_guarded(em, &same_r, eq);
    }
}

fn lookup_entity_attrs_term_type(env_bundle: &CompiledEnvBundle, ety: &str) -> Option<TermType> {
    env_bundle
        .symenv()
        .entities
        .iter()
        .find(|(k, _)| k.to_string() == ety)
        .map(|(_, data)| data.attrs.out_type().clone())
}

fn is_hoisted_context_attr(name: &str) -> bool {
    name == "providers"
        || name.rsplit_once("__temporal_").is_some_and(|(_, suffix)| {
            !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
        })
}

fn is_action_entity_type(ety: &str) -> bool {
    ety == "Action" || ety.ends_with("::Action")
}

fn term_type_contains_entity(ty: &TermType) -> bool {
    match ty {
        TermType::Entity { .. } => true,
        TermType::Option { ty } | TermType::Set { ty } => term_type_contains_entity(ty),
        TermType::Record { rty } => rty.values().any(term_type_contains_entity),
        _ => false,
    }
}

fn check_entity_enum_compat(
    ety: &str,
    l_sort: &str,
    lhs_idx: &CedarScriptIndex,
    r_sort: &str,
    rhs_idx: &CedarScriptIndex,
    em: &mut SmtEmitter,
) -> bool {
    let lm = lhs_idx
        .entity_types_by_sort
        .get(l_sort)
        .and_then(|i| i.enum_members.as_ref());
    let rm = rhs_idx
        .entity_types_by_sort
        .get(r_sort)
        .and_then(|i| i.enum_members.as_ref());
    match (lm, rm) {
        (None, None) => true,
        (Some(l_members), Some(r_members)) => {
            let l_set: BTreeSet<&str> = l_members.iter().map(String::as_str).collect();
            let r_set: BTreeSet<&str> = r_members.iter().map(String::as_str).collect();
            if l_set == r_set && l_members.len() == l_set.len() && r_members.len() == r_set.len() {
                true
            } else {
                em.note_unsupported(format!(
                    "双侧封闭枚举实体 `{ety}` 成员集合不一致（左侧 {} 项，右侧 {} 项），无法无损桥接",
                    l_set.len(),
                    r_set.len()
                ));
                false
            }
        }
        (Some(_), None) | (None, Some(_)) => {
            em.note_unsupported(format!(
                "双侧实体 `{ety}` 一侧为封闭枚举而另一侧为开放实体，无法无损桥接"
            ));
            false
        }
    }
}

fn same_ordered_enum_defs(
    l_sort: &str,
    ty: &TermType,
    lhs_idx: &CedarScriptIndex,
    r_sort: &str,
    rhs_idx: &CedarScriptIndex,
) -> bool {
    match ty {
        TermType::Entity { .. } => {
            let lm = lhs_idx
                .entity_types_by_sort
                .get(l_sort)
                .and_then(|i| i.enum_members.as_ref());
            let rm = rhs_idx
                .entity_types_by_sort
                .get(r_sort)
                .and_then(|i| i.enum_members.as_ref());
            lm == rm
        }
        TermType::Option { ty: inner } => {
            let (Some(ls), Some(rs)) = (unwrap_option_sort(l_sort), unwrap_option_sort(r_sort))
            else {
                return false;
            };
            same_ordered_enum_defs(ls, inner, lhs_idx, rs, rhs_idx)
        }
        TermType::Set { ty: inner } => {
            let (Some(ls), Some(rs)) = (unwrap_set_sort(l_sort), unwrap_set_sort(r_sort)) else {
                return false;
            };
            same_ordered_enum_defs(ls, inner, lhs_idx, rs, rhs_idx)
        }
        TermType::Record { rty } => {
            if rty.is_empty() {
                return true;
            }
            let (Some(lr), Some(rr)) = (
                lhs_idx.record_types_by_sort.get(l_sort),
                rhs_idx.record_types_by_sort.get(r_sort),
            ) else {
                return false;
            };
            lr.fields.len() == rty.len()
                && rr.fields.len() == rty.len()
                && rty.values().enumerate().all(|(i, fty)| {
                    same_ordered_enum_defs(&lr.fields[i].1, fty, lhs_idx, &rr.fields[i].1, rhs_idx)
                })
        }
        _ => true,
    }
}

fn check_term_type_schema_compat(
    path: &str,
    l_ty: &TermType,
    r_ty: &TermType,
    em: &mut SmtEmitter,
) {
    if l_ty == r_ty {
        return;
    }
    match (l_ty, r_ty) {
        (TermType::Option { ty: lt }, TermType::Option { ty: rt }) => {
            check_term_type_schema_compat(path, lt, rt, em);
        }
        (TermType::Option { .. }, _) | (_, TermType::Option { .. }) => {
            em.note_unsupported(format!(
                "双侧 Cedar 上下文属性 `{path}` 必填性不一致（一侧可选、一侧必填），无法无损桥接"
            ));
        }
        (TermType::Record { rty: l_rty }, TermType::Record { rty: r_rty }) => {
            for (k, lt) in l_rty.iter() {
                let sub = format!("{path}.{k}");
                match r_rty.get(k) {
                    Some(rt) => check_term_type_schema_compat(&sub, lt, rt, em),
                    None => em.note_unsupported(format!(
                        "双侧 Cedar 上下文封闭记录属性 `{sub}` 仅在左侧声明，无法无损桥接"
                    )),
                }
            }
            for k in r_rty.keys() {
                if !l_rty.contains_key(k) {
                    em.note_unsupported(format!(
                        "双侧 Cedar 上下文封闭记录属性 `{path}.{k}` 仅在右侧声明，无法无损桥接"
                    ));
                }
            }
        }
        _ => {
            em.note_unsupported(format!(
                "双侧 Cedar 上下文属性 `{path}` 类型不一致（{l_ty:?} vs {r_ty:?}），无法无损桥接"
            ));
        }
    }
}

fn check_dual_context_schema_compat(
    lhs_env: &CompiledEnvBundle,
    lhs_plan: &CedarAnchorPlan,
    rhs_env: &CompiledEnvBundle,
    rhs_plan: &CedarAnchorPlan,
    em: &mut SmtEmitter,
) {
    if std::ptr::eq(lhs_env, rhs_env) {
        return;
    }
    let l_ctx_ty = lhs_env.symenv().request.context.type_of();
    let r_ctx_ty = rhs_env.symenv().request.context.type_of();
    match (&l_ctx_ty, &r_ctx_ty) {
        (TermType::Record { rty: l_rty }, TermType::Record { rty: r_rty }) => {
            let l_skip = |k: &str| is_hoisted_context_attr(k) || lhs_plan.leaf_vars.contains_key(k);
            let r_skip = |k: &str| is_hoisted_context_attr(k) || rhs_plan.leaf_vars.contains_key(k);
            for (k, lt) in l_rty.iter() {
                if l_skip(k.as_str()) {
                    continue;
                }
                let path = format!("context.{k}");
                match r_rty.get(k) {
                    Some(rt) if !r_skip(k.as_str()) => {
                        check_term_type_schema_compat(&path, lt, rt, em);
                    }
                    _ => {
                        em.note_unsupported(format!(
                            "双侧 Cedar 上下文属性 `{path}` 仅在左侧声明，封闭记录语义下无法无损桥接"
                        ));
                    }
                }
            }
            for k in r_rty.keys() {
                if r_skip(k.as_str()) {
                    continue;
                }
                if !l_rty.contains_key(k) || l_skip(k.as_str()) {
                    em.note_unsupported(format!(
                        "双侧 Cedar 上下文属性 `context.{k}` 仅在右侧声明，封闭记录语义下无法无损桥接"
                    ));
                }
            }
        }
        _ => {
            if l_ctx_ty != r_ctx_ty {
                em.note_unsupported(format!(
                    "双侧 Cedar 上下文根类型不一致（{l_ctx_ty:?} vs {r_ctx_ty:?}），无法无损桥接"
                ));
            }
        }
    }
}

fn bridge_anchored_path_pair(
    lap: &AnchoredPathVar,
    lhs_idx: &CedarScriptIndex,
    rap: &AnchoredPathVar,
    rhs_idx: &CedarScriptIndex,
    em: &mut SmtEmitter,
    out_entities: Option<&mut Vec<DerivedEntityPair>>,
) {
    let l_is_opt = lap.pres_var.is_some();
    let r_is_opt = rap.pres_var.is_some();
    let (Some((ls, lsort)), Some((rs, rsort))) =
        (lhs_idx.var_smt(&lap.val_var), rhs_idx.var_smt(&rap.val_var))
    else {
        if l_is_opt != r_is_opt {
            em.note_unsupported(format!(
                "双侧 Cedar 锚定路径必填性不一致（`{}` vs `{}`），无法无损桥接",
                lap.val_var, rap.val_var
            ));
        } else if lap.val_ty != rap.val_ty {
            em.note_unsupported(format!(
                "双侧 Cedar 锚定路径类型不一致（`{}`: {:?} vs `{}`: {:?}），无法无损桥接",
                lap.val_var, lap.val_ty, rap.val_var, rap.val_ty
            ));
        }
        return;
    };
    let lp = lap
        .pres_var
        .as_deref()
        .and_then(|v| lhs_idx.var_smt(v))
        .map(|(s, _)| s)
        .unwrap_or("true");
    let rp = rap
        .pres_var
        .as_deref()
        .and_then(|v| rhs_idx.var_smt(v))
        .map(|(s, _)| s)
        .unwrap_or("true");
    let req_mismatch = l_is_opt != r_is_opt || (lp == "true") != (rp == "true");
    if req_mismatch {
        em.note_unsupported(format!(
            "双侧 Cedar 锚定路径必填性不一致（`{}` vs `{}`），无法无损桥接",
            lap.val_var, rap.val_var
        ));
    } else if lp != "true" || rp != "true" {
        em.assert(format!("(= {lp} {rp})"));
    }
    let guard = if req_mismatch {
        smt_and_many(&[lp, rp])
    } else {
        lp.to_string()
    };
    if let Some(val_eq) = bridge_smt_values_inner(
        ls,
        lsort,
        &lap.val_ty,
        lhs_idx,
        rs,
        rsort,
        &rap.val_ty,
        rhs_idx,
        em,
        &guard,
        out_entities,
    ) {
        assert_guarded(em, &guard, val_eq);
    }
    if lsort == rsort && lap.val_ty == rap.val_ty {
        let int_pair = em
            .bridged_int_of_bv(ls)
            .zip(em.bridged_int_of_bv(rs))
            .or_else(|| {
                let l_dec = format!("(decimalVal {ls})");
                let r_dec = format!("(decimalVal {rs})");
                em.bridged_int_of_bv(&l_dec)
                    .zip(em.bridged_int_of_bv(&r_dec))
            })
            .map(|(li, ri)| (li.to_string(), ri.to_string()));
        if let Some((li, ri)) = int_pair {
            let ieq = format!("(= {li} {ri})");
            if guard == "true" {
                em.assert(ieq);
            } else {
                em.assert(format!("(=> {guard} {ieq})"));
            }
            em.record_int_bridge_peer(&li, &ri);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_entity_ancestors_eqs_guarded(
    l_smt: &str,
    r_smt: &str,
    ety: &str,
    lhs_env: &CompiledEnvBundle,
    lhs_idx: &CedarScriptIndex,
    rhs_env: &CompiledEnvBundle,
    rhs_idx: &CedarScriptIndex,
    candidates_by_ty: &BTreeMap<String, Vec<(String, String, String)>>,
    strict_one_sided: bool,
    em: &mut SmtEmitter,
) -> Vec<String> {
    let mut eqs = Vec::new();
    let prefix = format!("ancs[{ety}, ");
    let schema_match = entity_schema_ancestors_match(lhs_env, rhs_env, ety);
    for (uuf_id, l_uuf) in &lhs_idx.uufs_by_id {
        let Some(anc_ety) = uuf_id
            .strip_prefix(&prefix)
            .and_then(|s| s.strip_suffix(']'))
        else {
            continue;
        };
        let Some(r_uuf) = rhs_idx.uufs_by_id.get(uuf_id) else {
            let anc_schema_match =
                schema_match && entity_schema_ancestors_match(lhs_env, rhs_env, anc_ety);
            if !anc_schema_match {
                em.note_unsupported(format!(
                    "双侧实体祖先关系 `{uuf_id}` 仅存在于左侧 Cedar 符号索引，无法无损桥接"
                ));
            }
            continue;
        };
        if let (Some(l_es), Some(r_es)) = (
            unwrap_set_sort(&l_uuf.ret_sort),
            unwrap_set_sort(&r_uuf.ret_sort),
        ) && !check_entity_enum_compat(anc_ety, l_es, lhs_idx, r_es, rhs_idx, em)
        {
            continue;
        }
        let l_set = format!("({} {l_smt})", l_uuf.smt_name);
        let r_set = format!("({} {r_smt})", r_uuf.smt_name);
        if l_uuf.ret_sort == r_uuf.ret_sort {
            eqs.push(format!("(= {l_set} {r_set})"));
        } else {
            let l_empty = format!("(= {l_set} (as set.empty {}))", l_uuf.ret_sort);
            let r_empty = format!("(= {r_set} (as set.empty {}))", r_uuf.ret_sort);
            eqs.push(format!("(= {l_empty} {r_empty})"));
            if let Some(cands) = candidates_by_ty.get(anc_ety) {
                for (cg, cl, cr) in cands {
                    let mem_eq = format!("(= (set.member {cl} {l_set}) (set.member {cr} {r_set}))");
                    if cg == "true" {
                        eqs.push(mem_eq);
                    } else {
                        eqs.push(format!("(=> {cg} {mem_eq})"));
                    }
                }
            }
        }
    }
    for uuf_id in rhs_idx.uufs_by_id.keys() {
        if uuf_id.starts_with(&prefix)
            && uuf_id.ends_with(']')
            && !lhs_idx.uufs_by_id.contains_key(uuf_id)
            && (strict_one_sided || !schema_match)
        {
            em.note_unsupported(format!(
                "双侧实体祖先关系 `{uuf_id}` 仅存在于右侧 Cedar 符号索引，无法无损桥接"
            ));
        }
    }
    eqs
}

fn collect_entity_attrs_var_eq(
    lhs_attr: Option<&(String, TermType)>,
    lhs_idx: &CedarScriptIndex,
    rhs_attr: Option<&(String, TermType)>,
    rhs_idx: &CedarScriptIndex,
    em: &mut SmtEmitter,
    out_entities: Option<&mut Vec<DerivedEntityPair>>,
) -> Option<String> {
    let (l_var, l_ty, r_var, r_ty) = match (lhs_attr, rhs_attr) {
        (Some((lv, lt)), Some((rv, rt))) => (lv, lt, rv, rt),
        (None, None) => return None,
        (Some((_, lt)), None) => {
            if !matches!(lt, TermType::Record { rty } if rty.is_empty()) {
                em.note_unsupported(format!(
                    "双侧实体属性记录仅在左侧声明（{lt:?}），无法无损桥接"
                ));
            }
            return None;
        }
        (None, Some((_, rt))) => {
            if !matches!(rt, TermType::Record { rty } if rty.is_empty()) {
                em.note_unsupported(format!(
                    "双侧实体属性记录仅在右侧声明（{rt:?}），无法无损桥接"
                ));
            }
            return None;
        }
    };
    let (Some((l_smt, l_sort)), Some((r_smt, r_sort))) =
        (lhs_idx.var_smt(l_var), rhs_idx.var_smt(r_var))
    else {
        if l_ty != r_ty {
            em.note_unsupported(format!(
                "双侧实体属性记录类型不一致（{l_ty:?} vs {r_ty:?}），无法无损桥接"
            ));
        }
        return None;
    };
    bridge_smt_values_inner(
        l_smt,
        l_sort,
        l_ty,
        lhs_idx,
        r_smt,
        r_sort,
        r_ty,
        rhs_idx,
        em,
        "true",
        out_entities,
    )
}

fn bridge_entity_attrs_var_pair(
    lhs_attr: Option<&(String, TermType)>,
    lhs_idx: &CedarScriptIndex,
    rhs_attr: Option<&(String, TermType)>,
    rhs_idx: &CedarScriptIndex,
    em: &mut SmtEmitter,
    out_entities: Option<&mut Vec<DerivedEntityPair>>,
) -> bool {
    if let Some(eq) =
        collect_entity_attrs_var_eq(lhs_attr, lhs_idx, rhs_attr, rhs_idx, em, out_entities)
    {
        em.assert(eq);
        true
    } else {
        false
    }
}

#[allow(clippy::too_many_arguments)]
fn bridge_smt_values(
    l_expr: &str,
    l_sort: &str,
    l_ty: &TermType,
    lhs_idx: &CedarScriptIndex,
    r_expr: &str,
    r_sort: &str,
    r_ty: &TermType,
    rhs_idx: &CedarScriptIndex,
    em: &mut SmtEmitter,
) -> Option<String> {
    bridge_smt_values_inner(
        l_expr, l_sort, l_ty, lhs_idx, r_expr, r_sort, r_ty, rhs_idx, em, "true", None,
    )
}

#[allow(clippy::too_many_arguments)]
fn bridge_smt_values_inner(
    l_expr: &str,
    l_sort: &str,
    l_ty: &TermType,
    lhs_idx: &CedarScriptIndex,
    r_expr: &str,
    r_sort: &str,
    r_ty: &TermType,
    rhs_idx: &CedarScriptIndex,
    em: &mut SmtEmitter,
    guard: &str,
    mut out_entities: Option<&mut Vec<DerivedEntityPair>>,
) -> Option<String> {
    if l_sort == r_sort
        && l_ty == r_ty
        && (std::ptr::eq(lhs_idx, rhs_idx)
            || !term_type_contains_entity(l_ty)
            || (out_entities.is_none()
                && same_ordered_enum_defs(l_sort, l_ty, lhs_idx, r_sort, rhs_idx)))
    {
        return Some(format!("(= {l_expr} {r_expr})"));
    }
    match (l_ty, r_ty) {
        (TermType::Option { ty: lt }, TermType::Option { ty: rt }) => {
            let (Some(l_inner_sort), Some(r_inner_sort)) =
                (unwrap_option_sort(l_sort), unwrap_option_sort(r_sort))
            else {
                em.note_unsupported(format!(
                    "双侧 Cedar 桥接无法解析 Option sort `{l_sort}` vs `{r_sort}`"
                ));
                return None;
            };
            let l_is = format!("((_ is some) {l_expr})");
            let r_is = format!("((_ is some) {r_expr})");
            let pres_eq = format!("(= {l_is} {r_is})");
            let inner_guard = combine_smt_guards(guard, &l_is);
            let before = em.unsupported_reasons.len();
            let inner = bridge_smt_values_inner(
                &format!("(val {l_expr})"),
                l_inner_sort,
                lt,
                lhs_idx,
                &format!("(val {r_expr})"),
                r_inner_sort,
                rt,
                rhs_idx,
                em,
                &inner_guard,
                out_entities.as_deref_mut(),
            );
            match inner {
                Some(eq) => Some(smt_and_many(&[&pres_eq, &format!("(=> {l_is} {eq})")])),
                None => {
                    if em.unsupported_reasons.len() == before {
                        em.note_unsupported(format!(
                            "双侧 Cedar 桥接 Option 内部类型不兼容或暂不支持（`{l_inner_sort}` vs `{r_inner_sort}`）"
                        ));
                    }
                    None
                }
            }
        }
        (TermType::Option { .. }, _) | (_, TermType::Option { .. }) => {
            em.note_unsupported(format!(
                "双侧 Cedar 桥接属性必填性不一致（{l_ty:?} / `{l_sort}` vs {r_ty:?} / `{r_sort}`）"
            ));
            None
        }
        (TermType::Entity { ety: le }, TermType::Entity { ety: re }) if le == re => {
            let ety_name = le.to_string();
            if !check_entity_enum_compat(&ety_name, l_sort, lhs_idx, r_sort, rhs_idx, em) {
                return None;
            }
            let (Some(l_eid), Some(r_eid)) = (
                entity_eid_smt_checked(l_expr, l_sort, lhs_idx),
                entity_eid_smt_checked(r_expr, r_sort, rhs_idx),
            ) else {
                em.note_unsupported(format!(
                    "枚举实体 `{le}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                ));
                return None;
            };
            if let Some(out) = out_entities {
                out.push(DerivedEntityPair {
                    guard: guard.to_string(),
                    ety: ety_name,
                    l_expr: l_expr.to_string(),
                    r_expr: r_expr.to_string(),
                });
            }
            Some(format!("(= {l_eid} {r_eid})"))
        }
        (TermType::Record { rty: l_rty }, TermType::Record { rty: r_rty }) => {
            if l_rty.is_empty() && r_rty.is_empty() {
                return Some("true".to_string());
            }
            let mut had_mismatch = false;
            for lname in l_rty.keys() {
                if !r_rty.contains_key(lname) {
                    em.note_unsupported(format!(
                        "双侧封闭记录属性 `{lname}` 仅在左侧声明，无法无损桥接"
                    ));
                    had_mismatch = true;
                }
            }
            for rname in r_rty.keys() {
                if !l_rty.contains_key(rname) {
                    em.note_unsupported(format!(
                        "双侧封闭记录属性 `{rname}` 仅在右侧声明，无法无损桥接"
                    ));
                    had_mismatch = true;
                }
            }
            let (Some(l_rec), Some(r_rec)) = (
                lhs_idx.record_types_by_sort.get(l_sort),
                rhs_idx.record_types_by_sort.get(r_sort),
            ) else {
                if !had_mismatch {
                    em.note_unsupported(format!(
                        "双侧 Cedar 桥接缺少记录 sort 元数据 `{l_sort}` vs `{r_sort}`"
                    ));
                }
                return None;
            };
            if l_rec.fields.len() != l_rty.len() || r_rec.fields.len() != r_rty.len() {
                em.note_unsupported(format!(
                    "双侧 Cedar 桥接记录 sort 选择器数量不匹配 `{l_sort}` vs `{r_sort}`"
                ));
                return None;
            }
            let mut eqs = Vec::new();
            for (li, (lname, lfty)) in l_rty.iter().enumerate() {
                let Some((ri, (_, rfty))) = r_rty.iter().enumerate().find(|item| item.1.0 == lname)
                else {
                    continue;
                };
                let lfsort = &l_rec.fields[li].1;
                let rfsort = &r_rec.fields[ri].1;
                let l_sel = format!("({l_sort}_a{li} {l_expr})");
                let r_sel = format!("({r_sort}_a{ri} {r_expr})");
                let before = em.unsupported_reasons.len();
                match bridge_smt_values_inner(
                    &l_sel,
                    lfsort,
                    lfty,
                    lhs_idx,
                    &r_sel,
                    rfsort,
                    rfty,
                    rhs_idx,
                    em,
                    guard,
                    out_entities.as_deref_mut(),
                ) {
                    Some(sub) => eqs.push(sub),
                    None => {
                        if em.unsupported_reasons.len() == before {
                            em.note_unsupported(format!(
                                "双侧封闭记录属性 `{lname}` 类型不兼容或暂不支持（`{lfsort}` vs `{rfsort}`）"
                            ));
                        }
                        had_mismatch = true;
                    }
                }
            }
            if had_mismatch {
                None
            } else {
                let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                Some(smt_and_many(&refs))
            }
        }
        (TermType::Set { ty: lt }, TermType::Set { ty: rt }) => {
            if lt != rt {
                em.note_unsupported(format!(
                    "双侧 Cedar 桥接集合元素类型不一致（{lt:?} / `{l_sort}` vs {rt:?} / `{r_sort}`）"
                ));
                return None;
            }
            if let TermType::Entity { ety } = lt.as_ref()
                && let (Some(l_es), Some(r_es)) = (unwrap_set_sort(l_sort), unwrap_set_sort(r_sort))
            {
                let ety_name = ety.to_string();
                if !check_entity_enum_compat(&ety_name, l_es, lhs_idx, r_es, rhs_idx, em) {
                    return None;
                }
                if let (Some(l_info), Some(r_info)) = (
                    lhs_idx.entity_types_by_sort.get(l_es),
                    rhs_idx.entity_types_by_sort.get(r_es),
                ) && let (Some(lm), Some(rm)) = (&l_info.enum_members, &r_info.enum_members)
                {
                    if lm.iter().any(|m| has_unsupported_smt_unicode(m))
                        || rm.iter().any(|m| has_unsupported_smt_unicode(m))
                    {
                        em.note_unsupported(format!(
                            "枚举实体 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                        ));
                        return None;
                    }
                    let mut eqs = Vec::with_capacity(lm.len());
                    for (li, m) in lm.iter().enumerate() {
                        let cl = format!("{l_es}_m{li}");
                        let Some(ri) = rm.iter().position(|x| x == m) else {
                            em.note_unsupported(format!(
                                "双侧封闭枚举实体 `{ety}` 成员集合不一致，无法无损桥接"
                            ));
                            return None;
                        };
                        let cr = format!("{r_es}_m{ri}");
                        eqs.push(format!(
                            "(= (set.member {cl} {l_expr}) (set.member {cr} {r_expr}))"
                        ));
                    }
                    let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                    return Some(smt_and_many(&refs));
                }
            }
            em.note_unsupported(format!(
                "双侧 Cedar 桥接暂不支持跨 sort 集合类型 `{l_sort}` vs `{r_sort}`（如 `Set<Record>` 或开放 `Set<Entity>`）"
            ));
            None
        }
        _ => {
            em.note_unsupported(format!(
                "双侧 Cedar 桥接遇到不兼容的值类型（{l_ty:?} / `{l_sort}` vs {r_ty:?} / `{r_sort}`）"
            ));
            None
        }
    }
}

const MAX_RHAI_COMPILE_CACHE_ENTRIES: usize = 512;

type RhaiCompileCacheKey = (String, usize, Vec<usize>);

/// 有界缓存 `try_compile_provider_field` 结果，避免在多阶段/多查询编码中重复词法与语法解析。
fn cached_compile_provider_field(pf: &ProviderField) -> Arc<RhaiCompileOutcome> {
    static CACHE: OnceLock<Mutex<BTreeMap<RhaiCompileCacheKey, Arc<RhaiCompileOutcome>>>> =
        OnceLock::new();
    let key: RhaiCompileCacheKey = (
        provider_impl_identity(pf),
        pf.invocation.args.len(),
        pf.methods.iter().map(|m| m.args.len()).collect(),
    );
    let mutex = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = mutex.lock()
        && let Some(hit) = guard.get(&key)
    {
        return Arc::clone(hit);
    }
    let outcome = Arc::new(try_compile_provider_field(pf));
    if let Ok(mut guard) = mutex.lock() {
        if guard.len() >= MAX_RHAI_COMPILE_CACHE_ENTRIES && !guard.contains_key(&key) {
            guard.clear();
        }
        guard.insert(key, Arc::clone(&outcome));
    }
    outcome
}

/// 单个 Provider 调用点的符号绑定描述（静态纯 Rhai 编译或逐点 CEGAR 观测）。
#[derive(Debug, Clone)]
pub struct ProviderCallBinding {
    pub side_idx: usize,
    pub provider_id: String,
    pub identity: String,
    pub compiled: bool,
    /// 若经纯 Rhai 静态编译，记录 `(val_smt, err_smt)` 中的错误布尔表达式；否则为 `None`。
    pub out_err_smt: Option<String>,
    /// 输出类型是否为 `TermType::Option { .. }`。
    pub out_is_optional: bool,
    /// 全部实参是否均可无损转换为逐点 CEGAR 标量 SMT 表达式（含 0 参调用）。
    pub pointwise_args_supported: bool,
    /// 可用于逐点 CEGAR 匹配的标量实参 SMT 表达式列表。
    pub pointwise_arg_smts: Vec<String>,
    /// 可用于逐点 CEGAR 匹配的标量输出域 SMT 表达式（非标量或可选输出时为 `None`）。
    pub pointwise_out_smt: Option<String>,
    pub out_ty: TermType,
}

/// 判定单个 `RequestEnv` 下策略 Provider 的精确建模层级。
///
/// - 若策略无 `provider_fields` 或环境 `context` 不含 `"providers"`（或无匹配的 Provider 字段），返回 `ProviderModelTier::None`；
/// - 若 `config.tier2.compile_pure_rhai` 为 `true`，且当前环境 `providers` 记录中的全部 `ProviderField`
///   均通过 `try_compile_provider_field` 静态编译，且参数与标量返回类型可无损映射至 `RhaiSmtArg` / SMT sort，
///   返回 `ProviderModelTier::ExactKnown`；
/// - 否则保守返回 `ProviderModelTier::UninterpretedCongruence`。
pub fn bundle_env_provider_tier(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    config: &AnalysisConfig,
) -> ProviderModelTier {
    let mut fields = bundle.lowered().provider_fields().peekable();
    if fields.peek().is_none() {
        return ProviderModelTier::None;
    }
    let symenv = env_bundle.symenv();
    let ctx_ty = symenv.request.context.type_of();
    let prov_rty = match &ctx_ty {
        TermType::Record { rty } => match rty.get("providers") {
            Some(TermType::Record { rty: pr }) => Some(pr),
            Some(_) => return ProviderModelTier::UninterpretedCongruence,
            None => None,
        },
        _ => None,
    };

    let mut matched = 0usize;
    let mut has_external = false;
    let mut has_uninterpreted = false;
    for pf in fields {
        let is_external_resolver = pf
            .declaration
            .as_ref()
            .is_some_and(|d| d.implementation.is_none());
        if let Some(out_ty) = prov_rty.and_then(|pr| pr.get(pf.id.as_str())) {
            matched += 1;
            if is_external_resolver {
                has_external = true;
                continue;
            }
            if !config.tier2.compile_pure_rhai {
                has_uninterpreted = true;
                continue;
            }
            let compile_outcome = cached_compile_provider_field(pf);
            let RhaiCompileOutcome::Compiled(compiled) = compile_outcome.as_ref() else {
                has_uninterpreted = true;
                continue;
            };
            if !rhai_scalar_ret_matches_term_type(&compiled.ret_ty, out_ty) {
                has_uninterpreted = true;
                continue;
            }
            let all_args: Vec<&ProviderArg> = pf
                .invocation
                .args
                .iter()
                .chain(pf.methods.iter().flat_map(|m| m.args.iter()))
                .collect();
            if all_args.len() != compiled.params.len() {
                has_uninterpreted = true;
                continue;
            }
            if !all_args
                .iter()
                .zip(compiled.params.iter())
                .all(|(arg, (_, pty))| provider_arg_matches_rhai_ty(arg, pty, symenv))
            {
                has_uninterpreted = true;
            }
        } else if is_external_resolver {
            // 外部宿主 `ProviderResolver`（`implementation: None`）在每个决策事件上无条件求值，
            // 严禁宣称 `ExactKnown` 或 `None`，诚实标记为 `ContractOverApprox`（`VerifiedAssuming`）。
            has_external = true;
        } else if !provider_field_is_statically_infallible_for_env(pf, None, symenv, config) {
            // `dogwood-language` 在每个决策事件上无条件执行全部已声明 Provider（`api.rs:1840-1859`），
            // 即使该动作上下文不含 `context.providers`；未能静态证明无错时须保守标为 `UninterpretedCongruence`。
            has_uninterpreted = true;
        }
    }

    if has_external {
        ProviderModelTier::ContractOverApprox
    } else if has_uninterpreted {
        ProviderModelTier::UninterpretedCongruence
    } else if matched == 0 {
        ProviderModelTier::None
    } else {
        ProviderModelTier::ExactKnown
    }
}

/// 检查当前决策环境中是否存在任何非可选且可能触发运行时错误或输出不合声明的 Provider：
/// 覆盖未静态编译（`UninterpretedCongruence`）、已编译但 `err_smt` 可能为 `true`，
/// 以及因 `dogwood-language` 无条件执行而作用于不含 `context.providers` 动作的声明 Provider。
pub fn bundle_env_has_fallible_non_opt_provider(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    config: &AnalysisConfig,
) -> bool {
    let mut fields = bundle.lowered().provider_fields().peekable();
    if fields.peek().is_none() {
        return false;
    }
    let symenv = env_bundle.symenv();
    let ctx_ty = symenv.request.context.type_of();
    let prov_rty = match &ctx_ty {
        TermType::Record { rty } => match rty.get("providers") {
            Some(TermType::Record { rty: pr }) => Some(pr),
            Some(_) => return true,
            None => None,
        },
        _ => None,
    };
    for pf in fields {
        let out_ty = prov_rty.and_then(|pr| pr.get(pf.id.as_str()));
        if matches!(out_ty, Some(TermType::Option { .. })) {
            continue;
        }
        if !provider_field_is_statically_infallible_for_env(pf, out_ty, symenv, config) {
            return true;
        }
    }
    false
}

fn provider_field_is_statically_infallible_for_env(
    pf: &ProviderField,
    out_ty: Option<&TermType>,
    symenv: &SymEnv,
    config: &AnalysisConfig,
) -> bool {
    if !config.tier2.compile_pure_rhai {
        return false;
    }
    let compile_outcome = cached_compile_provider_field(pf);
    let RhaiCompileOutcome::Compiled(compiled) = compile_outcome.as_ref() else {
        return false;
    };
    match out_ty {
        Some(ty) => {
            if !rhai_scalar_ret_matches_term_type(&compiled.ret_ty, ty) {
                return false;
            }
        }
        None => {
            if !matches!(compiled.ret_ty, RhaiTy::Int | RhaiTy::Bool | RhaiTy::String) {
                return false;
            }
        }
    }
    let all_args: Vec<&ProviderArg> = pf
        .invocation
        .args
        .iter()
        .chain(pf.methods.iter().flat_map(|m| m.args.iter()))
        .collect();
    if all_args.len() != compiled.params.len() {
        return false;
    }
    let mut unit_vars: BTreeSet<String> = BTreeSet::new();
    for (arg, (pname, pty)) in all_args.iter().zip(compiled.params.iter()) {
        match provider_arg_matches_rhai_ty_or_unit(arg, pty, symenv) {
            Some(false) => {}
            Some(true) => {
                if out_ty.is_some() || !pf.methods.is_empty() {
                    return false;
                }
                unit_vars.insert(pname.clone());
            }
            None => {
                if !(out_ty.is_none()
                    && pf.methods.is_empty()
                    && !rhai_expr_uses_var(&compiled.body, pname))
                {
                    return false;
                }
            }
        }
    }
    let (may_err, may_be_unit) = rhai_expr_may_error_with_unit_vars(&compiled.body, &unit_vars);
    !may_err && !may_be_unit
}

fn provider_field_is_statically_infallible_with_symvals(
    pf: &ProviderField,
    args: &[SymVal],
    config: &AnalysisConfig,
) -> bool {
    if !config.tier2.compile_pure_rhai || !pf.methods.is_empty() {
        return false;
    }
    let compile_outcome = cached_compile_provider_field(pf);
    let RhaiCompileOutcome::Compiled(compiled) = compile_outcome.as_ref() else {
        return false;
    };
    if !matches!(compiled.ret_ty, RhaiTy::Int | RhaiTy::Bool | RhaiTy::String)
        || args.len() != compiled.params.len()
    {
        return false;
    }
    let mut unit_vars: BTreeSet<String> = BTreeSet::new();
    for (sv, (pname, pty)) in args.iter().zip(compiled.params.iter()) {
        if sv.is_statically_absent() {
            unit_vars.insert(pname.clone());
        } else if sympayload_to_rhai_smt_arg(&sv.payload, pty).is_some() {
            if sv.pres != "true" {
                unit_vars.insert(pname.clone());
            }
        } else if rhai_expr_uses_var(&compiled.body, pname) {
            return false;
        }
    }
    let (may_err, may_be_unit) = rhai_expr_may_error_with_unit_vars(&compiled.body, &unit_vars);
    !may_err && !may_be_unit
}

fn rhai_expr_uses_var(expr: &RhaiExpr, target: &str) -> bool {
    match expr {
        RhaiExpr::IntLit(_) | RhaiExpr::BoolLit(_) | RhaiExpr::StrLit(_) => false,
        RhaiExpr::Var { name, .. } => name == target,
        RhaiExpr::Unary { expr, .. } | RhaiExpr::FieldAccess { base: expr, .. } => {
            rhai_expr_uses_var(expr, target)
        }
        RhaiExpr::Binary { left, right, .. } => {
            rhai_expr_uses_var(left, target) || rhai_expr_uses_var(right, target)
        }
        RhaiExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            rhai_expr_uses_var(cond, target)
                || rhai_expr_uses_var(then_branch, target)
                || rhai_expr_uses_var(else_branch, target)
        }
        RhaiExpr::Let {
            name, init, body, ..
        } => {
            rhai_expr_uses_var(init, target) || (name != target && rhai_expr_uses_var(body, target))
        }
        RhaiExpr::StrMethod { base, arg, .. } => {
            rhai_expr_uses_var(base, target)
                || arg
                    .as_deref()
                    .is_some_and(|a| rhai_expr_uses_var(a, target))
        }
    }
}

/// 返回 `(may_error, may_be_unit)`：在 `unit_vars` 可能为 `Dynamic::UNIT` (`()`) 的前提下，
/// 按 `rhai 1.27.0` 内建语义保守判定表达式是否可能报错或产出 `()`。
fn rhai_expr_may_error_with_unit_vars(
    expr: &RhaiExpr,
    unit_vars: &BTreeSet<String>,
) -> (bool, bool) {
    use crate::encoder::rhai_compiler::{RhaiBinOp, RhaiUnOp};
    match expr {
        RhaiExpr::IntLit(_) | RhaiExpr::BoolLit(_) | RhaiExpr::StrLit(_) => (false, false),
        RhaiExpr::Var { name, .. } => (false, unit_vars.contains(name)),
        RhaiExpr::Unary { op, expr, .. } => {
            let (e, u) = rhai_expr_may_error_with_unit_vars(expr, unit_vars);
            match op {
                RhaiUnOp::Neg => (true, false),
                RhaiUnOp::Not => (e || u, false),
            }
        }
        RhaiExpr::Binary {
            op, left, right, ..
        } => {
            let (le, lu) = rhai_expr_may_error_with_unit_vars(left, unit_vars);
            let (re, ru) = rhai_expr_may_error_with_unit_vars(right, unit_vars);
            match op {
                RhaiBinOp::Add
                | RhaiBinOp::Sub
                | RhaiBinOp::Mul
                | RhaiBinOp::Div
                | RhaiBinOp::Rem => (true, false),
                RhaiBinOp::And | RhaiBinOp::Or => (le || lu || re || ru, false),
                // `rhai 1.27.0` `func/builtin.rs` 中 `()` 与标量或 `()` 的比较永不报错，返回 `bool`。
                RhaiBinOp::Eq
                | RhaiBinOp::Ne
                | RhaiBinOp::Lt
                | RhaiBinOp::Le
                | RhaiBinOp::Gt
                | RhaiBinOp::Ge => (le || re, false),
            }
        }
        RhaiExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            let (ce, cu) = rhai_expr_may_error_with_unit_vars(cond, unit_vars);
            let (te, tu) = rhai_expr_may_error_with_unit_vars(then_branch, unit_vars);
            let (ee, eu) = rhai_expr_may_error_with_unit_vars(else_branch, unit_vars);
            (ce || cu || te || ee, tu || eu)
        }
        RhaiExpr::Let {
            name, init, body, ..
        } => {
            let (ie, iu) = rhai_expr_may_error_with_unit_vars(init, unit_vars);
            let mut next_unit = unit_vars.clone();
            if iu {
                next_unit.insert(name.clone());
            } else {
                next_unit.remove(name);
            }
            let (be, bu) = rhai_expr_may_error_with_unit_vars(body, &next_unit);
            (ie || be, bu)
        }
        RhaiExpr::FieldAccess { base, required, .. } => {
            let (be, bu) = rhai_expr_may_error_with_unit_vars(base, unit_vars);
            if !*required || bu {
                (true, true)
            } else {
                (be, false)
            }
        }
        RhaiExpr::StrMethod { base, arg, .. } => {
            let (be, bu) = rhai_expr_may_error_with_unit_vars(base, unit_vars);
            let (ae, au) = arg.as_deref().map_or((false, false), |a| {
                rhai_expr_may_error_with_unit_vars(a, unit_vars)
            });
            (be || bu || ae || au, false)
        }
    }
}

/// 决策 1A：对所有相同实现身份 $I_j$ 的外部 Rhai `Provider` 施加 EUF 同余公理与返回类型约束。
pub fn emit_provider_euf_congruence(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge, &CedarScriptIndex)],
    em: &mut SmtEmitter,
) {
    let cfg = AnalysisConfig {
        tier2: crate::config::Tier2Config {
            compile_pure_rhai: false,
            ..crate::config::Tier2Config::default()
        },
        ..AnalysisConfig::default()
    };
    let _ = emit_provider_constraints(sides, None, &cfg, em);
}

/// 发射全部 Provider 符号约束：
/// 1. 始终对同实现身份的调用发射 Ackermann EUF 同余公理；
/// 2. 当 `config.tier2.compile_pure_rhai` 为 `true` 且 `try_compile_provider_field` 编译成功、
///    参数与标量返回类型均兼容时，静态发射精确 `(val_smt, err_smt)` SMT-LIB2 定义并关联 `out_smt`：
///    - `Option<T>`：`err_smt => (not ((_ is some) out_smt))`，`(not err_smt) => (and ((_ is some) out_smt) eq((val out_smt), val_smt))`；
///    - 非可选 `T`：`(not err_smt) => eq(out_smt, val_smt)`，并通过 `ProviderCallBinding::out_err_smt`
///      交由调用方按查询语义精确处理 `err_smt`（例如 `Allow => (not err_smt)`，绝不掩盖 `check_never_errors` / `check_always_allows` 报错）；
/// 3. 对未静态编译的调用，若 `pointwise_cache` 为 `Some(cache)`，按实现身份发射已学到的逐点 CEGAR 公理。
pub fn emit_provider_constraints(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge, &CedarScriptIndex)],
    pointwise_cache: Option<&PointwiseProviderCache>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> Vec<ProviderCallBinding> {
    struct ProvEntry<'a> {
        side_idx: usize,
        pf: &'a ProviderField,
        identity: String,
        raw_args: Vec<&'a ProviderArg>,
        args: Vec<SymVal>,
        /// 当前动作上下文暴露的 `(out_smt, out_sort, out_ty)`；未暴露 `context.providers.<id>` 时为 `None`
        /// （运行时仍无条件求值并按错误 fail-closed）。
        out: Option<(String, Option<String>, TermType)>,
        context_smt: Option<&'a str>,
        index: &'a CedarScriptIndex,
    }

    let mut entries: Vec<ProvEntry<'_>> = Vec::new();
    for (side_idx, &(bundle, bridge, index)) in sides.iter().enumerate() {
        for pf in bundle.lowered().provider_fields() {
            let out = bridge.provider_smt.get(&pf.id).map(|(s, t)| {
                let sort = bridge.provider_smt_sorts.get(&pf.id).cloned();
                (s.clone(), sort, t.clone())
            });
            let identity = provider_impl_identity(pf);
            let mut raw_args = Vec::new();
            let mut args = Vec::new();
            for a in &pf.invocation.args {
                raw_args.push(a);
                args.push(resolve_provider_arg_sym(a, bridge, em));
            }
            for m in &pf.methods {
                for a in &m.args {
                    raw_args.push(a);
                    args.push(resolve_provider_arg_sym(a, bridge, em));
                }
            }
            entries.push(ProvEntry {
                side_idx,
                pf,
                identity,
                raw_args,
                args,
                out,
                context_smt: bridge.context_smt.as_deref(),
                index,
            });
        }
    }

    // 1. 静态纯 Rhai 编译与逐点 CEGAR 公理（优先编译以便跳过双方均已静态编译的冗余 O(n^2) Ackermann 同余）。
    let mut bindings = Vec::with_capacity(entries.len());
    for (entry_idx, entry) in entries.iter().enumerate() {
        let out_is_optional = entry
            .out
            .as_ref()
            .is_some_and(|(_, _, ty)| matches!(ty, TermType::Option { .. }));
        let mut compiled_err: Option<String> = None;
        let mut is_compiled = false;

        if config.tier2.compile_pure_rhai {
            let compile_outcome = cached_compile_provider_field(entry.pf);
            if let RhaiCompileOutcome::Compiled(compiled) = compile_outcome.as_ref()
                && entry.args.len() == compiled.params.len()
            {
                let ret_ok = match &entry.out {
                    Some((_, _, out_ty)) => {
                        rhai_scalar_ret_matches_term_type(&compiled.ret_ty, out_ty)
                    }
                    None => matches!(compiled.ret_ty, RhaiTy::Int | RhaiTy::Bool | RhaiTy::String),
                };
                if ret_ok {
                    let smt_args_opt: Option<Vec<RhaiSmtArg>> = entry
                        .args
                        .iter()
                        .zip(compiled.params.iter())
                        .map(|(sv, (_, pty))| symval_to_rhai_smt_arg(sv, pty))
                        .collect();
                    if let Some(smt_args) = smt_args_opt {
                        let tag = format!("rhai_s{}_{entry_idx}", entry.side_idx);
                        let bv_emitted = if rhai_fn_prefers_bv64(compiled) {
                            let bv_args_opt: Option<Vec<RhaiSmtArg>> = smt_args
                                .iter()
                                .map(|a| match a {
                                    RhaiSmtArg::Bool(b) => Some(RhaiSmtArg::Bool(b.clone())),
                                    RhaiSmtArg::Int(s) => {
                                        if let Some(bv) = em.int_to_bv.get(s) {
                                            Some(RhaiSmtArg::Int(bv.clone()))
                                        } else {
                                            parse_smt_i64_literal(s).map(|k| {
                                                RhaiSmtArg::Int(format!("(_ bv{} 64)", k as u64))
                                            })
                                        }
                                    }
                                    _ => None,
                                })
                                .collect();
                            bv_args_opt.and_then(|bv_args| {
                                try_emit_rhai_fn_bv64_smt(compiled, &bv_args, em, &tag)
                            })
                        } else {
                            None
                        };
                        if let Some(out_pair) = bv_emitted {
                            if let Some((out_smt, _, out_ty)) = &entry.out {
                                bind_compiled_rhai_bv64_output(
                                    out_smt,
                                    out_ty,
                                    &compiled.ret_ty,
                                    &out_pair.val_smt,
                                    &out_pair.err_smt,
                                    em,
                                );
                            }
                            compiled_err = Some(out_pair.err_smt);
                            is_compiled = true;
                        } else {
                            prefer_int2bv_for_rhai_args(&smt_args, em);
                            let out_pair = emit_rhai_fn_smt(compiled, &smt_args, em, &tag);
                            if !out_pair.val_smt.is_empty() {
                                if let Some((out_smt, _, out_ty)) = &entry.out {
                                    bind_compiled_rhai_output(
                                        out_smt,
                                        out_ty,
                                        &compiled.ret_ty,
                                        &out_pair.val_smt,
                                        &out_pair.err_smt,
                                        em,
                                    );
                                }
                                compiled_err = Some(out_pair.err_smt);
                                is_compiled = true;
                            }
                        }
                    }
                }
            }
        }

        if !is_compiled
            && entry.out.is_none()
            && provider_field_is_statically_infallible_with_symvals(entry.pf, &entry.args, config)
        {
            compiled_err = Some("false".to_string());
            is_compiled = true;
        }

        let (pointwise_args_supported, pointwise_arg_smts) =
            match symvals_to_pointwise_arg_smts(&entry.args, em) {
                Some(v) => (true, v),
                None => (false, Vec::new()),
            };
        let pointwise_out_smt = entry
            .out
            .as_ref()
            .and_then(|(s, _, t)| provider_out_smt_as_scalar_domain(s, t));

        if !is_compiled
            && pointwise_args_supported
            && let (Some(cache), Some(out_dom)) = (pointwise_cache, pointwise_out_smt.as_deref())
        {
            cache.emit_axioms(&entry.identity, &pointwise_arg_smts, out_dom, None, em);
        }

        bindings.push(ProviderCallBinding {
            side_idx: entry.side_idx,
            provider_id: entry.pf.id.clone(),
            identity: entry.identity.clone(),
            compiled: is_compiled,
            out_err_smt: compiled_err,
            out_is_optional,
            pointwise_args_supported,
            pointwise_arg_smts,
            pointwise_out_smt,
            out_ty: entry
                .out
                .as_ref()
                .map(|(_, _, t)| t.clone())
                .unwrap_or(TermType::Bool),
        });
    }

    // 2. 对未同时静态编译的同实现身份且同参数个数的 Provider 调用，施加 Ackermann 同余公理；
    // - 双方均已静态编译为纯 Rhai SMT 函数时，确定性函数等价已由 `(val_smt, err_smt)` 逻辑蕴含，跳过冗余断言；
    // - `Set` / `Decimal` / `Record` 实参仅在语法完全相同的 `ProviderArg` 且共享同一请求事件（或纯字面量）时触发同余；
    // - 任一实参含 `SymPayload::Unsupported` 或无法受检比较时跳过该对，绝不伪造 `(=> true (= p_0 p_1))`。
    for i in 0..entries.len() {
        for j in (i + 1)..entries.len() {
            if bindings[i].compiled && bindings[j].compiled {
                continue;
            }
            let a = &entries[i];
            let b = &entries[j];
            let (
                Some((a_out_smt, Some(a_out_sort), a_out_ty)),
                Some((b_out_smt, Some(b_out_sort), b_out_ty)),
            ) = (&a.out, &b.out)
            else {
                continue;
            };
            if a.identity != b.identity || a.args.len() != b.args.len() {
                continue;
            }
            if a_out_ty != b_out_ty {
                continue;
            }
            let same_shared_event = a.side_idx == b.side_idx
                || matches!(
                    (a.context_smt, b.context_smt),
                    (Some(ac), Some(bc)) if em.are_shared_event_contexts(ac, bc)
                );
            let Some(arg_eqs) = a
                .raw_args
                .iter()
                .zip(a.args.iter())
                .zip(b.raw_args.iter().zip(b.args.iter()))
                .map(|((&rx, sx), (&ry, sy))| {
                    ackermann_arg_eq(rx, sx, ry, sy, same_shared_event, em)
                })
                .collect::<Option<Vec<String>>>()
            else {
                continue;
            };
            let refs: Vec<&str> = arg_eqs.iter().map(String::as_str).collect();
            let prem = smt_and_many(&refs);
            if let Some(concl) = smt_term_eq_across_indices(
                a_out_smt, a_out_sort, a_out_ty, a.index, b_out_smt, b_out_sort, b_out_ty, b.index,
            ) {
                em.assert(format!("(=> {prem} {concl})"));
            }
        }
    }

    bindings
}

/// 对所有非可选且已静态编译的 Provider 调用施加 `(not err_smt)`（适用于仅在 `Allow` 时成立的坏状态查询）。
pub fn assert_provider_bindings_no_error(bindings: &[ProviderCallBinding], em: &mut SmtEmitter) {
    for b in bindings {
        if !b.out_is_optional
            && let Some(err) = &b.out_err_smt
            && err != "false"
        {
            em.assert(format!("(not {err})"));
        }
    }
}

fn bind_compiled_rhai_bv64_output(
    out_smt: &str,
    out_ty: &TermType,
    ret_ty: &RhaiTy,
    val_smt: &str,
    err_smt: &str,
    em: &mut SmtEmitter,
) {
    match (out_ty, ret_ty) {
        (TermType::Option { ty }, RhaiTy::Int) if matches!(ty.as_ref(), TermType::Bitvec { n } if n.get() == 64) => {
            if err_smt == "true" {
                em.assert(format!("(not ((_ is some) {out_smt}))"));
            } else if err_smt == "false" {
                em.assert(format!("((_ is some) {out_smt})"));
                em.assert(format!("(= (val {out_smt}) {val_smt})"));
            } else {
                em.assert(format!(
                    "(= {out_smt} (ite {err_smt} (as none (Option (_ BitVec 64))) ((as some (Option (_ BitVec 64))) {val_smt})))"
                ));
            }
        }
        (TermType::Option { ty }, RhaiTy::Bool) if matches!(ty.as_ref(), TermType::Bool) => {
            if err_smt == "true" {
                em.assert(format!("(not ((_ is some) {out_smt}))"));
            } else if err_smt == "false" {
                em.assert(format!("((_ is some) {out_smt})"));
                em.assert(format!("(= (val {out_smt}) {val_smt})"));
            } else {
                em.assert(format!(
                    "(= {out_smt} (ite {err_smt} (as none (Option Bool)) ((as some (Option Bool)) {val_smt})))"
                ));
            }
        }
        (TermType::Bitvec { n }, RhaiTy::Int) if n.get() == 64 => {
            if err_smt == "false" {
                em.assert(format!("(= {out_smt} {val_smt})"));
            } else if err_smt != "true" {
                em.assert(format!("(=> (not {err_smt}) (= {out_smt} {val_smt}))"));
            }
        }
        (TermType::Bool, RhaiTy::Bool) => {
            if err_smt == "false" {
                em.assert(format!("(= {out_smt} {val_smt})"));
            } else if err_smt != "true" {
                em.assert(format!("(=> (not {err_smt}) (= {out_smt} {val_smt}))"));
            }
        }
        _ => {}
    }
}

fn bind_compiled_rhai_output(
    out_smt: &str,
    out_ty: &TermType,
    ret_ty: &RhaiTy,
    val_smt: &str,
    err_smt: &str,
    em: &mut SmtEmitter,
) {
    match out_ty {
        TermType::Option { ty } => {
            let is_some = format!("((_ is some) {out_smt})");
            let inner_expr = format!("(val {out_smt})");
            if matches!(ret_ty, RhaiTy::Int)
                && matches!(ty.as_ref(), TermType::Bitvec { n } if n.get() == 64)
            {
                if err_smt == "true" {
                    em.assert(format!("(not {is_some})"));
                    return;
                }
                let val_var = em.declare_const("rhai_val", "Int");
                em.assert(format!("(= {val_var} {val_smt})"));
                if err_smt == "false" {
                    em.assert(format!("(>= {val_var} {I64_MIN_STR})"));
                    em.assert(format!("(<= {val_var} {I64_MAX_STR})"));
                    em.assert(is_some);
                    em.assert(format!("(= {inner_expr} ((_ int2bv 64) {val_var}))"));
                } else {
                    em.assert(format!(
                        "(= {out_smt} (ite {err_smt} (as none (Option (_ BitVec 64))) ((as some (Option (_ BitVec 64))) ((_ int2bv 64) {val_var}))))"
                    ));
                }
                return;
            }
            if let Some(eq) = compiled_scalar_eq(&inner_expr, ty, ret_ty, val_smt) {
                if err_smt == "false" {
                    em.assert(is_some);
                    em.assert(eq);
                } else if err_smt == "true" {
                    em.assert(format!("(not {is_some})"));
                } else {
                    em.assert(format!("(=> {err_smt} (not {is_some}))"));
                    em.assert(format!("(=> (not {err_smt}) (and {is_some} {eq}))"));
                }
            }
        }
        other => {
            if matches!(ret_ty, RhaiTy::Int)
                && matches!(other, TermType::Bitvec { n } if n.get() == 64)
            {
                if err_smt == "true" {
                    return;
                }
                // `rhai_compiler` 已在 `(not err_smt)` 下保证 `val_smt ∈ [i64::MIN, i64::MAX]`；
                // 使用顶层 `(= out ((_ int2bv 64) (ite err fb val_var)))` 保持 `err` 分支完全无约束，
                // 同时避免 cvc5 在蕴含内对 `int2bv` 做位爆超时。
                let val_var = em.declare_const("rhai_val", "Int");
                em.assert(format!("(= {val_var} {val_smt})"));
                if err_smt == "false" {
                    em.assert(format!("(= {out_smt} ((_ int2bv 64) {val_var}))"));
                } else {
                    let fb = em.declare_const("rhai_err_fb", "Int");
                    em.assert(format!(
                        "(= {out_smt} ((_ int2bv 64) (ite {err_smt} {fb} {val_var})))"
                    ));
                }
                return;
            }
            if let Some(eq) = compiled_scalar_eq(out_smt, other, ret_ty, val_smt) {
                if err_smt == "false" {
                    em.assert(eq);
                } else if err_smt != "true" {
                    em.assert(format!("(=> (not {err_smt}) {eq})"));
                }
            }
        }
    }
}

fn compiled_scalar_eq(
    out_expr: &str,
    out_ty: &TermType,
    ret_ty: &RhaiTy,
    val_smt: &str,
) -> Option<String> {
    match (ret_ty, out_ty) {
        (RhaiTy::Int, TermType::Bitvec { n }) if n.get() == 64 => {
            // 在 `[i64::MIN, i64::MAX]` 上 `((_ int2bv 64) val)` 为精确补码双射，且避免 cvc5 在 `sbv_to_int` 上的位爆超时。
            Some(format!(
                "(and (>= {val_smt} {I64_MIN_STR}) (<= {val_smt} {I64_MAX_STR}) (= {out_expr} ((_ int2bv 64) {val_smt})))"
            ))
        }
        (RhaiTy::Bool, TermType::Bool) | (RhaiTy::String, TermType::String) => {
            Some(format!("(= {out_expr} {val_smt})"))
        }
        _ => None,
    }
}

fn rhai_scalar_ret_matches_term_type(ret_ty: &RhaiTy, out_ty: &TermType) -> bool {
    let inner = match out_ty {
        TermType::Option { ty } => ty.as_ref(),
        other => other,
    };
    match (ret_ty, inner) {
        (RhaiTy::Int, TermType::Bitvec { n }) => n.get() == 64,
        (RhaiTy::Bool, TermType::Bool) => true,
        (RhaiTy::String, TermType::String) => true,
        _ => false,
    }
}

fn term_type_matches_rhai_ty(ty: &TermType, expected: &RhaiTy) -> bool {
    match (ty, expected) {
        (TermType::Bitvec { n }, RhaiTy::Int) => n.get() == 64,
        (TermType::Bool, RhaiTy::Bool) => true,
        (TermType::String, RhaiTy::String) => true,
        (TermType::Record { rty }, RhaiTy::Record(expected_fields)) => {
            expected_fields
                .iter()
                .all(|(fname, (fty, required))| match rty.get(fname.as_str()) {
                    Some(TermType::Option { ty: inner }) => {
                        !*required && term_type_matches_rhai_ty(inner, fty)
                    }
                    Some(present_ty) => term_type_matches_rhai_ty(present_ty, fty),
                    None => !*required,
                })
        }
        _ => false,
    }
}

/// 查找记录类型路径，返回 `(剥离末端 Option 后的类型, 路径上是否含任意 Option)`；路径为空或不存在时返回 `None`。
fn lookup_record_path_opt<'a>(
    mut cur: &'a TermType,
    path: &[String],
) -> Option<(&'a TermType, bool)> {
    if path.is_empty() {
        return None;
    }
    let mut saw_opt = false;
    for seg in path {
        if let TermType::Option { ty } = cur {
            saw_opt = true;
            cur = ty.as_ref();
        }
        let TermType::Record { rty } = cur else {
            return None;
        };
        cur = rty.get(seg.as_str())?;
    }
    if let TermType::Option { ty } = cur {
        saw_opt = true;
        cur = ty.as_ref();
    }
    Some((cur, saw_opt))
}

fn provider_arg_matches_rhai_ty(arg: &ProviderArg, expected: &RhaiTy, symenv: &SymEnv) -> bool {
    provider_arg_matches_rhai_ty_or_unit(arg, expected, symenv) == Some(false)
}

/// 返回 `Some(false)` 表示实参必然为 `expected` 类型；`Some(true)` 表示实参在运行时为 `expected` 或 `()`（可选/缺失字段）；
/// `None` 表示实参类型与 `expected` 不兼容。
fn provider_arg_matches_rhai_ty_or_unit(
    arg: &ProviderArg,
    expected: &RhaiTy,
    symenv: &SymEnv,
) -> Option<bool> {
    match arg {
        ProviderArg::Bool(_) => matches!(expected, RhaiTy::Bool).then_some(false),
        ProviderArg::Integer(_) => matches!(expected, RhaiTy::Int).then_some(false),
        ProviderArg::String(s) => {
            (matches!(expected, RhaiTy::String) && !has_unsupported_smt_unicode(s)).then_some(false)
        }
        ProviderArg::Decimal(_) | ProviderArg::Set(_) => None,
        ProviderArg::Field(raw) => match normalize_provider_arg_path(raw) {
            ProviderArgPath::Principal(tail) => {
                if tail.is_empty() {
                    return None;
                }
                let TermType::Entity { ety } = symenv.request.principal.type_of() else {
                    return None;
                };
                let Some(uf) = symenv.entities.attrs(&ety) else {
                    return Some(true);
                };
                let attrs_ty =
                    term_factory::app(uf.clone(), symenv.request.principal.clone()).type_of();
                match lookup_record_path_opt(&attrs_ty, &tail) {
                    Some((t, saw_opt)) => term_type_matches_rhai_ty(t, expected).then_some(saw_opt),
                    None => Some(true),
                }
            }
            ProviderArgPath::Resource(tail) => {
                if tail.is_empty() {
                    return None;
                }
                let TermType::Entity { ety } = symenv.request.resource.type_of() else {
                    return None;
                };
                let Some(uf) = symenv.entities.attrs(&ety) else {
                    return Some(true);
                };
                let attrs_ty =
                    term_factory::app(uf.clone(), symenv.request.resource.clone()).type_of();
                match lookup_record_path_opt(&attrs_ty, &tail) {
                    Some((t, saw_opt)) => term_type_matches_rhai_ty(t, expected).then_some(saw_opt),
                    None => Some(true),
                }
            }
            ProviderArgPath::Context {
                nested,
                fallback_top_key,
            } => {
                let ctx_ty = symenv.request.context.type_of();
                let has_distinct_fallback = fallback_top_key.as_ref().is_some_and(|k| {
                    nested.as_slice() != std::slice::from_ref(k)
                        && lookup_record_path_opt(&ctx_ty, std::slice::from_ref(k)).is_some()
                });
                if let Some((t, saw_opt)) = lookup_record_path_opt(&ctx_ty, &nested) {
                    if saw_opt && has_distinct_fallback {
                        None
                    } else {
                        term_type_matches_rhai_ty(t, expected).then_some(saw_opt)
                    }
                } else if has_distinct_fallback {
                    None
                } else {
                    Some(true)
                }
            }
        },
    }
}

fn default_rhai_smt_arg(ty: &RhaiTy) -> RhaiSmtArg {
    match ty {
        RhaiTy::Int => RhaiSmtArg::Int("0".to_string()),
        RhaiTy::Bool => RhaiSmtArg::Bool("false".to_string()),
        RhaiTy::String => RhaiSmtArg::String("\"\"".to_string()),
        RhaiTy::Record(fields) => {
            let map = fields
                .iter()
                .map(|(k, (fty, req))| {
                    let pres = if *req {
                        None
                    } else {
                        Some("false".to_string())
                    };
                    (k.clone(), (default_rhai_smt_arg(fty), pres))
                })
                .collect();
            RhaiSmtArg::Record(map)
        }
    }
}

fn symval_to_rhai_smt_arg(val: &SymVal, expected: &RhaiTy) -> Option<RhaiSmtArg> {
    if val.pres != "true" {
        return None;
    }
    sympayload_to_rhai_smt_arg(&val.payload, expected)
}

fn sympayload_to_rhai_smt_arg(payload: &SymPayload, expected: &RhaiTy) -> Option<RhaiSmtArg> {
    match (payload, expected) {
        (SymPayload::Int { smt, .. }, RhaiTy::Int) => Some(RhaiSmtArg::Int(smt.clone())),
        (SymPayload::Bool(smt), RhaiTy::Bool) => Some(RhaiSmtArg::Bool(smt.clone())),
        (SymPayload::String(smt), RhaiTy::String) => Some(RhaiSmtArg::String(smt.clone())),
        (SymPayload::Record(fields), RhaiTy::Record(expected_fields)) => {
            let mut out = BTreeMap::new();
            for (fname, (fty, required)) in expected_fields {
                match fields.get(fname) {
                    Some(fv) if !fv.is_statically_absent() => {
                        if *required && fv.pres != "true" {
                            return None;
                        }
                        let sub = sympayload_to_rhai_smt_arg(&fv.payload, fty)?;
                        let opt_pres = if *required || fv.pres == "true" {
                            None
                        } else {
                            Some(fv.pres.clone())
                        };
                        out.insert(fname.clone(), (sub, opt_pres));
                    }
                    _ if !*required => {
                        out.insert(
                            fname.clone(),
                            (default_rhai_smt_arg(fty), Some("false".to_string())),
                        );
                    }
                    _ => return None,
                }
            }
            Some(RhaiSmtArg::Record(out))
        }
        _ => None,
    }
}

fn parse_smt_i64_literal(s: &str) -> Option<i64> {
    let trimmed = s.trim();
    if let Some(inner) = trimmed
        .strip_prefix("(- ")
        .and_then(|rest| rest.strip_suffix(')'))
    {
        let mag: u64 = inner.trim().parse().ok()?;
        if mag == (1u64 << 63) {
            return Some(i64::MIN);
        }
        return i64::try_from(mag).ok().map(|v| -v);
    }
    trimmed.parse::<i64>().ok()
}

fn symvals_to_pointwise_arg_smts(args: &[SymVal], em: &SmtEmitter) -> Option<Vec<String>> {
    let mut out = Vec::with_capacity(args.len());
    for sv in args {
        if sv.pres != "true" {
            return None;
        }
        match &sv.payload {
            SymPayload::Bool(s) | SymPayload::String(s) => out.push(s.clone()),
            SymPayload::Int { smt: s, .. } => {
                if let Some(bv) = em.bridged_bv_of_int(s) {
                    out.push(bv.to_string());
                } else {
                    let n = parse_smt_i64_literal(s)?;
                    out.push(format!("(_ bv{} 64)", n as u64));
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

fn prefer_int2bv_for_rhai_args(args: &[RhaiSmtArg], em: &mut SmtEmitter) {
    for a in args {
        match a {
            RhaiSmtArg::Int(iv) => em.prefer_int2bv_bridge(iv),
            RhaiSmtArg::Record(fields) => {
                for (fv, _) in fields.values() {
                    prefer_int2bv_for_rhai_args(std::slice::from_ref(fv), em);
                }
            }
            RhaiSmtArg::Bool(_) | RhaiSmtArg::String(_) => {}
        }
    }
}

fn provider_arg_is_pure_literal(arg: &ProviderArg) -> bool {
    match arg {
        ProviderArg::Bool(_)
        | ProviderArg::Integer(_)
        | ProviderArg::String(_)
        | ProviderArg::Decimal(_) => true,
        ProviderArg::Set(items) => items.iter().all(provider_arg_is_pure_literal),
        ProviderArg::Field(_) => false,
    }
}

fn provider_arg_is_repr_sensitive(raw: &ProviderArg, sym: &SymVal) -> bool {
    matches!(raw, ProviderArg::Decimal(_) | ProviderArg::Set(_))
        || matches!(
            sym.payload,
            SymPayload::Decimal(_)
                | SymPayload::Record(_)
                | SymPayload::SmtSet { .. }
                | SymPayload::FiniteSet(_)
        )
}

/// Ackermann 同余实参相等：对 `Set` / `Decimal` / `Record`（Rhai 可观测数组顺序/重复、decimal 精度、
/// 显式 `null` 记录键）仅允许同一共享事件上的语法全等 `ProviderArg`（或语法全等纯字面量）。
fn ackermann_arg_eq(
    raw_x: &ProviderArg,
    sym_x: &SymVal,
    raw_y: &ProviderArg,
    sym_y: &SymVal,
    same_shared_event: bool,
    em: &SmtEmitter,
) -> Option<String> {
    if provider_arg_is_repr_sensitive(raw_x, sym_x) || provider_arg_is_repr_sensitive(raw_y, sym_y)
    {
        if raw_x != raw_y {
            return None;
        }
        if provider_arg_is_pure_literal(raw_x) || same_shared_event {
            return Some("true".to_string());
        }
        return None;
    }
    sym_arg_eq_prefer_bv(sym_x, sym_y, em)
}

fn sym_arg_eq_prefer_bv(x: &SymVal, y: &SymVal, em: &SmtEmitter) -> Option<String> {
    if x.unsupported_reason().is_some() || y.unsupported_reason().is_some() {
        return None;
    }
    let both_absent = format!("(and (not {}) (not {}))", x.pres, y.pres);
    let bv_pair = match (&x.payload, &y.payload) {
        (SymPayload::Int { smt: ix, .. }, SymPayload::Int { smt: iy, .. })
        | (SymPayload::Decimal(ix), SymPayload::Decimal(iy)) => {
            em.bridged_bv_of_int(ix).zip(em.bridged_bv_of_int(iy))
        }
        _ => None,
    };
    if let Some((bx, by)) = bv_pair {
        let both_eq = smt_and_many(&[&x.pres, &y.pres, &format!("(= {bx} {by})")]);
        return Some(smt_or_many(&[&both_absent, &both_eq]));
    }
    sym_opt_dom_eq_checked(Some(x), Some(y))
}

fn provider_out_smt_as_scalar_domain(out_smt: &str, out_ty: &TermType) -> Option<String> {
    match out_ty {
        TermType::Bool | TermType::String => Some(out_smt.to_string()),
        // 64 位有符号整数输出直接以 `(_ BitVec 64)` 域做逐点等式断言，避免 `sbv_to_int` 引发 cvc5 位爆超时。
        TermType::Bitvec { n } if n.get() == 64 => Some(out_smt.to_string()),
        _ => None,
    }
}

fn push_len_prefixed(out: &mut String, s: &str) {
    let _ = write!(out, "{}:{s};", s.len());
}

fn push_count(out: &mut String, n: usize) {
    let _ = write!(out, "#{n};");
}

fn push_param_type_canonical(out: &mut String, pt: &ParamType) {
    push_len_prefixed(out, &pt.param_type);
    match &pt.entity_type {
        Some(et) => {
            out.push('1');
            push_len_prefixed(out, et);
        }
        None => out.push('0'),
    }
    match &pt.items {
        Some(it) => {
            out.push('1');
            push_param_type_canonical(out, it);
        }
        None => out.push('0'),
    }
    push_count(out, pt.fields.len());
    for (fname, fty) in &pt.fields {
        push_len_prefixed(out, fname);
        push_param_type_canonical(out, fty);
    }
    let req_sorted: BTreeSet<&str> = pt.required.iter().map(String::as_str).collect();
    push_count(out, req_sorted.len());
    for r in req_sorted {
        push_len_prefixed(out, r);
    }
}

/// 长度前缀无碰撞 Provider 实现身份编码：
/// - 显式编码主调用键、主调用元数与每一级链式方法名及元数；
/// - 仅编码被调方法的声明签名，忽略未调用的 `methods` 与枚举 `annotations`；
/// - 对 `Implementation::Rhai` 仅编码解析后的脚本正文 `rhai_script()`，忽略 `script_file` 路径，
///   使来自不同路径（如 `"v1/p.rhai"` 与 `"v2/p.rhai"`）的相同脚本共享 EUF 同余；
/// - 对 `implementation: None`（外部宿主 `ProviderResolver`）保留规范签名编码，并由
///   [`bundle_env_provider_tier`] 标记为 `ProviderModelTier::ContractOverApprox`（`VerifiedAssuming`）。
fn provider_impl_identity(pf: &ProviderField) -> String {
    let mut out = String::new();
    push_len_prefixed(&mut out, &pf.invocation.key());
    push_count(&mut out, pf.invocation.args.len());
    push_count(&mut out, pf.methods.len());
    for mc in &pf.methods {
        push_len_prefixed(&mut out, &mc.name);
        push_count(&mut out, mc.args.len());
    }
    match &pf.declaration {
        None => out.push_str("U;"),
        Some(d) => {
            out.push_str("D;");
            push_count(&mut out, d.argument_types.len());
            for at in &d.argument_types {
                push_param_type_canonical(&mut out, at);
            }
            push_param_type_canonical(&mut out, &d.output_type);
            push_count(&mut out, pf.methods.len());
            for mc in &pf.methods {
                push_len_prefixed(&mut out, &mc.name);
                match d.methods.get(&mc.name) {
                    Some(md) => {
                        out.push('M');
                        match &md.input_type {
                            Some(it) => {
                                out.push('1');
                                push_param_type_canonical(&mut out, it);
                            }
                            None => out.push('0'),
                        }
                        push_count(&mut out, md.argument_types.len());
                        for at in &md.argument_types {
                            push_param_type_canonical(&mut out, at);
                        }
                        push_param_type_canonical(&mut out, &md.output_type);
                    }
                    None => out.push('N'),
                }
            }
            match &d.implementation {
                Some(imp @ Implementation::Rhai { .. }) => match imp.rhai_script() {
                    Some(body) => {
                        out.push_str("R1");
                        push_len_prefixed(&mut out, body);
                    }
                    None => out.push_str("R0;"),
                },
                None => out.push_str("E;"),
            }
        }
    }
    push_count(&mut out, pf.entity_types.len());
    for (name, etd) in &pf.entity_types {
        push_len_prefixed(&mut out, name);
        push_count(&mut out, etd.values.len());
        for v in &etd.values {
            push_len_prefixed(&mut out, v);
        }
    }
    push_count(&mut out, pf.entity_type_names.len());
    for (name, exported) in &pf.entity_type_names {
        push_len_prefixed(&mut out, name);
        push_len_prefixed(&mut out, exported);
    }
    out
}

fn resolve_provider_arg_sym(
    arg: &ProviderArg,
    bridge: &CedarBridge,
    em: &mut SmtEmitter,
) -> SymVal {
    match arg {
        ProviderArg::Bool(b) => SymVal::present_bool(b.to_string()),
        ProviderArg::Integer(n) => SymVal::present_int(smt_int(*n)),
        ProviderArg::String(s) => {
            if has_unsupported_smt_unicode(s) {
                let msg = "Provider 字符串字面量参数包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的 Unicode 码点";
                em.note_unsupported(msg);
                SymVal::unsupported(msg)
            } else {
                SymVal::present_string(smt_str(s))
            }
        }
        ProviderArg::Decimal(d) => parse_decimal_scaled(d)
            .map(|v| SymVal::present_decimal(smt_int(v)))
            .unwrap_or_else(|| {
                SymVal::unsupported(format!("无法解析 Provider decimal 字面量 `{d}`"))
            }),
        ProviderArg::Field(raw) => match normalize_provider_arg_path(raw) {
            ProviderArgPath::Principal(tail) => {
                let mut p = vec!["principal".to_string()];
                p.extend(tail);
                bridge.resolve_scope_path(&p)
            }
            ProviderArgPath::Resource(tail) => {
                let mut p = vec!["resource".to_string()];
                p.extend(tail);
                bridge.resolve_scope_path(&p)
            }
            ProviderArgPath::Context {
                nested,
                fallback_top_key,
            } => {
                let v = bridge.resolve_context_path(&nested);
                let distinct_fallback_key = fallback_top_key.as_deref().filter(|k| {
                    (nested.len() != 1 || nested.first().map(String::as_str) != Some(*k))
                        && !bridge
                            .resolve_context_path(&[(*k).to_string()])
                            .is_statically_absent()
                });
                if v.is_statically_absent() {
                    if let Some(k) = distinct_fallback_key {
                        SymVal::unsupported(format!(
                            "缺失嵌套 Provider 参数 `{}` 命中顶层 context 回退字段 `{k}`（显式 null 可抑制回退）",
                            nested.join(".")
                        ))
                    } else {
                        SymVal::absent()
                    }
                } else if v.pres != "true"
                    && let Some(k) = distinct_fallback_key
                {
                    SymVal::unsupported(format!(
                        "可选嵌套 Provider 参数 `{}` 与顶层 context 回退字段 `{k}` 存在动态回退歧义",
                        nested.join(".")
                    ))
                } else {
                    v
                }
            }
        },
        ProviderArg::Set(_) => SymVal::unsupported("暂不支持精确比较 Provider Set 字面量参数"),
    }
}

/// 跨两个 `CedarScriptIndex` 构造良类型的结构化等式（用于正向 Ackermann 同余后件）；
/// 遇到跨 sort `Set`、缺失/不匹配 sort 元数据或含 `> 0x2FFFF` 枚举成员时保守返回 `None`。
#[allow(clippy::too_many_arguments)]
pub(crate) fn smt_term_eq_across_indices(
    a_smt: &str,
    a_sort: &str,
    a_ty: &TermType,
    a_idx: &CedarScriptIndex,
    b_smt: &str,
    b_sort: &str,
    b_ty: &TermType,
    b_idx: &CedarScriptIndex,
) -> Option<String> {
    if a_ty != b_ty {
        return None;
    }
    let eq_direct = || {
        if a_smt == b_smt {
            "true".to_string()
        } else {
            format!("(= {a_smt} {b_smt})")
        }
    };
    match a_ty {
        TermType::Bool => (a_sort == "Bool" && b_sort == "Bool").then(eq_direct),
        TermType::String => (a_sort == "String" && b_sort == "String").then(eq_direct),
        TermType::Bitvec { n } => {
            let expected = format!("(_ BitVec {})", n.get());
            (a_sort == expected && b_sort == expected).then(eq_direct)
        }
        TermType::Ext { .. } => (a_sort == b_sort).then(eq_direct),
        TermType::Entity { ety } => {
            if a_sort == b_sort && std::ptr::eq(a_idx, b_idx) {
                return Some(eq_direct());
            }
            let a_info = a_idx.entity_types_by_sort.get(a_sort)?;
            let b_info = b_idx.entity_types_by_sort.get(b_sort)?;
            let ety_name = ety.to_string();
            if a_info.cedar_type != ety_name || b_info.cedar_type != ety_name {
                return None;
            }
            if a_sort == b_sort && a_info.enum_members == b_info.enum_members {
                return Some(eq_direct());
            }
            let ae = entity_eid_smt_checked(a_smt, a_sort, a_idx)?;
            let be = entity_eid_smt_checked(b_smt, b_sort, b_idx)?;
            Some(format!("(= {ae} {be})"))
        }
        TermType::Option { ty } => {
            if a_sort == b_sort && std::ptr::eq(a_idx, b_idx) {
                return Some(eq_direct());
            }
            let a_inner_sort = unwrap_option_sort(a_sort)?;
            let b_inner_sort = unwrap_option_sort(b_sort)?;
            let a_val = format!("(val {a_smt})");
            let b_val = format!("(val {b_smt})");
            let inner_eq = smt_term_eq_across_indices(
                &a_val,
                a_inner_sort,
                ty,
                a_idx,
                &b_val,
                b_inner_sort,
                ty,
                b_idx,
            )?;
            if a_sort == b_sort
                && (inner_eq == "true" || inner_eq == format!("(= {a_val} {b_val})"))
            {
                return Some(eq_direct());
            }
            let a_is = format!("((_ is some) {a_smt})");
            let b_is = format!("((_ is some) {b_smt})");
            let pres_eq = format!("(= {a_is} {b_is})");
            Some(smt_and_many(&[
                &pres_eq,
                &format!("(=> {a_is} {inner_eq})"),
            ]))
        }
        TermType::Record { rty } => {
            if a_sort == b_sort && std::ptr::eq(a_idx, b_idx) {
                return Some(eq_direct());
            }
            if rty.is_empty() {
                return Some("true".to_string());
            }
            let a_rec = a_idx.record_types_by_sort.get(a_sort)?;
            let b_rec = b_idx.record_types_by_sort.get(b_sort)?;
            if a_rec.fields.len() != rty.len() || b_rec.fields.len() != rty.len() {
                return None;
            }
            let mut eqs = Vec::with_capacity(rty.len());
            for (i, ((fname, fty), ((a_fname, a_fsort), (b_fname, b_fsort)))) in rty
                .iter()
                .zip(a_rec.fields.iter().zip(b_rec.fields.iter()))
                .enumerate()
            {
                if fname.as_str() != a_fname.as_str() || fname.as_str() != b_fname.as_str() {
                    return None;
                }
                let la = format!("({a_sort}_a{i} {a_smt})");
                let rb = format!("({b_sort}_a{i} {b_smt})");
                if let Some(sub) =
                    smt_term_eq_across_indices(&la, a_fsort, fty, a_idx, &rb, b_fsort, fty, b_idx)
                {
                    eqs.push(sub);
                }
            }
            if eqs.is_empty() {
                None
            } else {
                let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                Some(smt_and_many(&refs))
            }
        }
        TermType::Set { .. } => {
            if a_sort == b_sort {
                Some(eq_direct())
            } else {
                None
            }
        }
    }
}

/// 单个事件槽中一个被追踪字段的 SMT 变量句柄（同时用于 `get-value` 解码）。
#[derive(Debug, Clone)]
pub struct SymFieldVar {
    pub sort: TemporalSort,
    pub pres_var: String,
    pub val_var: String,
    pub ty_var: Option<String>,
}

impl SymFieldVar {
    pub fn as_sym_val(&self) -> SymVal {
        let payload = match &self.sort {
            TemporalSort::Bool => SymPayload::Bool(self.val_var.clone()),
            TemporalSort::Int => SymPayload::Int {
                smt: self.val_var.clone(),
                known_slot: None,
            },
            TemporalSort::Decimal => SymPayload::Decimal(self.val_var.clone()),
            TemporalSort::String => SymPayload::String(self.val_var.clone()),
            TemporalSort::Entity { .. } => SymPayload::Entity {
                ty: self.ty_var.clone().unwrap_or_else(|| smt_str("")),
                eid: self.val_var.clone(),
            },
        };
        SymVal {
            pres: self.pres_var.clone(),
            payload,
        }
    }
}

/// 单个符号事件槽（用于 Tier-2 代表事件槽、Tier-3 历史槽与当前决策步槽）。
#[derive(Debug, Clone)]
pub struct SymEventSlot {
    pub sig_var: String,
    pub fixed_sig: Option<usize>,
    pub fields: BTreeMap<Vec<String>, SymFieldVar>,
}

impl SymEventSlot {
    pub fn field_val(&self, path: &[String]) -> SymVal {
        self.fields
            .get(path)
            .map(SymFieldVar::as_sym_val)
            .unwrap_or_else(SymVal::absent)
    }

    pub fn matches_sig(&self, sig_id: usize) -> String {
        match self.fixed_sig {
            Some(f) if f == sig_id => "true".to_string(),
            Some(_) => "false".to_string(),
            None => format!("(= {} {sig_id})", self.sig_var),
        }
    }
}

/// 按 `MirrorMode` 构造当前决策步字段镜像断言。
///
/// `Strict` 要求左右双向同在场同值；`Current` 仅在请求侧在场时要求记录字段与之域相等，允许右项缺席时保留左项。
pub fn mirror_eq_expr(fv: &SymVal, target: &SymVal, mirror: MirrorMode) -> String {
    match mirror {
        MirrorMode::Unchecked => "true".to_string(),
        MirrorMode::Strict => sym_opt_dom_eq(Some(fv), Some(target)),
        MirrorMode::Current => {
            if target.is_statically_absent() {
                "true".to_string()
            } else if target.pres == "true" {
                sym_dom_eq(fv, target)
            } else {
                format!("(=> {} {})", target.pres, sym_dom_eq(fv, target))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum SlotMirrorSource {
    Principal,
    Resource,
    Context(Vec<String>),
}

fn pin_mirror_source(pin: &EventPin) -> Option<SlotMirrorSource> {
    match pin.root() {
        EventPinRoot::Context => Some(SlotMirrorSource::Context(pin.target_path().to_vec())),
        EventPinRoot::Scope => match pin.target_path() {
            [r] if r == "principal" => Some(SlotMirrorSource::Principal),
            [r] if r == "resource" => Some(SlotMirrorSource::Resource),
            _ => None,
        },
    }
}

fn prefer_int2bv_for_symval(val: &SymVal, em: &mut SmtEmitter) {
    match &val.payload {
        SymPayload::Int { smt: iv, .. } | SymPayload::Decimal(iv) => {
            em.prefer_int2bv_bridge(iv);
        }
        SymPayload::Record(fields) => {
            for fv in fields.values() {
                prefer_int2bv_for_symval(fv, em);
            }
        }
        SymPayload::FiniteSet(items) => {
            for item in items {
                prefer_int2bv_for_symval(item, em);
            }
        }
        _ => {}
    }
}

fn is_symmetric_pin(pin: &EventPin) -> bool {
    pin_mirror_source(pin).is_some()
}

fn sig_valid_sides(sig: &EventSigInfo) -> Vec<usize> {
    sig.side_valid
        .iter()
        .enumerate()
        .filter_map(|(s_idx, &valid)| valid.then_some(s_idx))
        .collect()
}

fn side_declares_field(sig: &EventSigInfo, side_idx: usize, path: &[String]) -> bool {
    match sig.side_field_sorts.get(&side_idx) {
        Some(m) => m.contains_key(path),
        None => sig.fields.contains_key(path),
    }
}

fn side_has_any_pin_for(sig: &EventSigInfo, side_idx: usize, path: &[String]) -> bool {
    sig.side_pins
        .get(side_idx)
        .is_some_and(|pins| pins.iter().any(|p| p.field_path() == path))
}

fn should_globally_mirror_scope_field(
    sig: &EventSigInfo,
    valid_sides: &[usize],
    path: &[String],
) -> bool {
    !valid_sides.is_empty()
        && valid_sides.contains(&0)
        && valid_sides
            .iter()
            .all(|&s_idx| side_declares_field(sig, s_idx, path))
        && !valid_sides
            .iter()
            .any(|&s_idx| side_has_any_pin_for(sig, s_idx, path))
}

/// 声明一个原始事件槽的签名与字段 SMT 变量，并施加类型域、必填位及当前步共享镜像等式。
#[allow(clippy::too_many_arguments)]
pub fn declare_event_slot(
    em: &mut SmtEmitter,
    universe: &EventUniverse,
    tag: &str,
    allowed_sigs: Option<&[usize]>,
    is_current_step: bool,
    current_bridge: &CedarBridge,
    mirror: MirrorMode,
    active_cond: &str,
) -> SymEventSlot {
    let (sig_var, fixed_sig) = match allowed_sigs {
        Some([single]) => (single.to_string(), Some(*single)),
        Some(multi) if !multi.is_empty() => {
            let v = em.declare_const(&format!("{tag}_sig"), "Int");
            let choices: Vec<String> = multi.iter().map(|s| format!("(= {v} {s})")).collect();
            let refs: Vec<&str> = choices.iter().map(String::as_str).collect();
            em.assert(smt_or_many(&refs));
            em.query_value(v.clone());
            (v, None)
        }
        _ => {
            let v = em.declare_const(&format!("{tag}_sig"), "Int");
            em.assert(format!("(>= {v} 0)"));
            em.assert(format!("(< {v} {})", universe.signatures.len().max(1)));
            em.query_value(v.clone());
            (v, None)
        }
    };

    let mut fields = BTreeMap::new();
    for (idx, (path, sort)) in universe.tracked_fields.iter().enumerate() {
        let pres_var = em.declare_const(&format!("{tag}_f{idx}_p"), "Bool");
        em.query_value(pres_var.clone());
        let (val_var, ty_var) = match sort {
            TemporalSort::Bool => {
                let v = em.declare_const(&format!("{tag}_f{idx}_v"), "Bool");
                em.query_value(v.clone());
                (v, None)
            }
            TemporalSort::Int | TemporalSort::Decimal => {
                let v = em.declare_const(&format!("{tag}_f{idx}_v"), "Int");
                em.assert(format!("(>= {v} {I64_MIN_STR})"));
                em.assert(format!("(<= {v} {I64_MAX_STR})"));
                em.query_value(v.clone());
                (v, None)
            }
            TemporalSort::String => {
                let v = em.declare_const(&format!("{tag}_f{idx}_v"), "String");
                em.query_value(v.clone());
                (v, None)
            }
            TemporalSort::Entity { allowed_types } => {
                let ty = em.declare_const(&format!("{tag}_f{idx}_ty"), "String");
                let eid = em.declare_const(&format!("{tag}_f{idx}_eid"), "String");
                if !allowed_types.is_empty() {
                    let choices: Vec<String> = allowed_types
                        .iter()
                        .map(|t| format!("(= {ty} {})", smt_str(t)))
                        .collect();
                    let refs: Vec<&str> = choices.iter().map(String::as_str).collect();
                    em.assert(format!("(=> {pres_var} {})", smt_or_many(&refs)));
                }
                for (ety, members) in &universe.enum_entities {
                    if !allowed_types.is_empty() && !allowed_types.iter().any(|t| t == ety) {
                        continue;
                    }
                    let globally_enum = universe.side_enum_entities.len() <= 1
                        || universe
                            .side_enum_entities
                            .values()
                            .all(|m| m.contains_key(ety));
                    if globally_enum && !members.is_empty() {
                        if members.iter().any(|m| has_unsupported_smt_unicode(m)) {
                            em.note_unsupported(format!(
                                "枚举实体 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                            ));
                            continue;
                        }
                        let m_eqs: Vec<String> = members
                            .iter()
                            .map(|m| format!("(= {eid} {})", smt_str(m)))
                            .collect();
                        let refs: Vec<&str> = m_eqs.iter().map(String::as_str).collect();
                        em.assert(format!(
                            "(=> (and {pres_var} (= {ty} {})) {})",
                            smt_str(ety),
                            smt_or_many(&refs)
                        ));
                    }
                }
                em.query_value(ty.clone());
                em.query_value(eid.clone());
                (eid, Some(ty))
            }
        };
        fields.insert(
            path.clone(),
            SymFieldVar {
                sort: sort.clone(),
                pres_var,
                val_var,
                ty_var,
            },
        );
    }

    let slot = SymEventSlot {
        sig_var,
        fixed_sig,
        fields,
    };

    // 接入 `tracked_field_sort_collisions`：对当前槽位可达签名上存在跨签名/跨侧 sort 判别式冲突的字段保守标记。
    for (path, decls) in universe.tracked_field_sort_collisions() {
        let tracked_disc = universe
            .tracked_fields
            .get(&path)
            .map(std::mem::discriminant);
        let hits_slot = decls.is_empty()
            || decls.iter().any(|(sig_id, s)| {
                slot.matches_sig(*sig_id) != "false"
                    && Some(std::mem::discriminant(s)) != tracked_disc
            });
        if hits_slot {
            em.note_unsupported(format!(
                "被追踪字段 `{}` 存在跨签名或跨侧类型冲突",
                path.join(".")
            ));
        }
    }

    // 施加各签名的字段声明/必填/实体类型收窄约束。
    for sig in &universe.signatures {
        let is_sig = slot.matches_sig(sig.id);
        if is_sig == "false" {
            continue;
        }
        let valid_sides = sig_valid_sides(sig);
        let all_valid_have_sorts = valid_sides.len() > 1
            && valid_sides
                .iter()
                .all(|s| sig.side_field_sorts.contains_key(s));
        for (path, fv) in &slot.fields {
            if sig.dynamic_any_fields.contains(path) {
                em.note_unsupported(format!(
                    "事件签名 {}::{}::{} 的被引用字段 `{}` 为未知或动态类型",
                    sig.namespace.join("::"),
                    sig.action,
                    sig.kind,
                    path.join(".")
                ));
            }
            let mut side_disc: Option<std::mem::Discriminant<TemporalSort>> = None;
            let cross_side_mismatch = sig.side_field_sorts.values().any(|m| {
                let Some(ss) = m.get(path) else {
                    return false;
                };
                let d = std::mem::discriminant(ss);
                match side_disc {
                    None => {
                        side_disc = Some(d);
                        false
                    }
                    Some(prev) => prev != d,
                }
            });
            if cross_side_mismatch {
                em.note_unsupported(format!(
                    "事件签名 {}::{}::{} 的字段 `{}` 在双侧具有不兼容的类型",
                    sig.namespace.join("::"),
                    sig.action,
                    sig.kind,
                    path.join(".")
                ));
            }
            if all_valid_have_sorts {
                let declared_sides: Vec<usize> = valid_sides
                    .iter()
                    .copied()
                    .filter(|s| {
                        sig.side_field_sorts
                            .get(s)
                            .is_some_and(|m| m.contains_key(path))
                    })
                    .collect();
                if !declared_sides.is_empty() && declared_sides.len() < valid_sides.len() {
                    let any_declaring_optional = declared_sides.iter().any(|&s| {
                        let is_req = sig
                            .side_required_fields
                            .get(&s)
                            .is_some_and(|r| r.contains(path));
                        let is_pinned =
                            mirror != MirrorMode::Unchecked && side_has_any_pin_for(sig, s, path);
                        !is_req && !is_pinned
                    });
                    if any_declaring_optional {
                        em.note_unsupported(format!(
                            "事件签名 {}::{}::{} 的可选字段 `{}` 仅在部分策略版本中声明，单 sort 槽无法表达非声明侧的异类型值",
                            sig.namespace.join("::"),
                            sig.action,
                            sig.kind,
                            path.join(".")
                        ));
                    }
                }
            }
            match sig.fields.get(path) {
                None => {
                    let prem = smt_and_many(&[active_cond, &is_sig]);
                    em.assert(format!("(=> {prem} (not {}))", fv.pres_var));
                }
                Some((sig_sort, required)) => {
                    if std::mem::discriminant(sig_sort) != std::mem::discriminant(&fv.sort) {
                        em.note_unsupported(format!(
                            "事件签名 {}::{}::{} 的字段 `{}` 类型 ({sig_sort:?}) 与共享槽类型 ({:?}) 冲突",
                            sig.namespace.join("::"),
                            sig.action,
                            sig.kind,
                            path.join("."),
                            fv.sort
                        ));
                    }
                    if *required {
                        let prem = smt_and_many(&[active_cond, &is_sig]);
                        em.assert(format!("(=> {prem} {})", fv.pres_var));
                    }
                    if let (TemporalSort::Entity { allowed_types }, Some(ty_var)) =
                        (sig_sort, &fv.ty_var)
                        && !allowed_types.is_empty()
                    {
                        let choices: Vec<String> = allowed_types
                            .iter()
                            .map(|t| format!("(= {ty_var} {})", smt_str(t)))
                            .collect();
                        let refs: Vec<&str> = choices.iter().map(String::as_str).collect();
                        let prem = smt_and_many(&[active_cond, &is_sig, &fv.pres_var]);
                        em.assert(format!("(=> {prem} {})", smt_or_many(&refs)));
                    }
                }
            }
        }
    }

    // 当前决策步按 MirrorMode 绑定两侧共享 pin 与隐式 callerPrincipal / callerResource 镜像等式。
    // 双侧对比时单侧独有 pin 仅在各侧 `side_event_ok` 中判定，避免误升为全局硬约束。
    if is_current_step && mirror != MirrorMode::Unchecked {
        for &sig_id in &universe.current_decision_sigs {
            let Some(sig) = universe.signatures.get(sig_id) else {
                continue;
            };
            let is_sig = slot.matches_sig(sig.id);
            if is_sig == "false" {
                continue;
            }
            let emit_guarded = |em: &mut SmtEmitter, expr: String| {
                if expr == "true" {
                    return;
                }
                if is_sig == "true" {
                    em.assert(expr);
                } else {
                    em.assert(format!("(=> {is_sig} {expr})"));
                }
            };
            let valid_sides = sig_valid_sides(sig);
            if valid_sides.is_empty() {
                continue;
            }
            let mut bound_mirrors: BTreeSet<Vec<String>> = BTreeSet::new();
            let shared_pins: Vec<&EventPin> = match valid_sides.as_slice() {
                [] => Vec::new(),
                [only] => sig
                    .side_pins
                    .get(*only)
                    .map(|v| v.iter().collect())
                    .unwrap_or_default(),
                [first, rest @ ..] => sig
                    .side_pins
                    .get(*first)
                    .map(|first_pins| {
                        first_pins
                            .iter()
                            .filter(|p| {
                                rest.iter().all(|&other_idx| {
                                    sig.side_pins.get(other_idx).is_some_and(|other| {
                                        other.iter().any(|q| {
                                            q.field_path() == p.field_path()
                                                && q.root() == p.root()
                                                && q.target_path() == p.target_path()
                                        })
                                    })
                                })
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
            };
            let primary_side_valid = valid_sides.contains(&0);
            let mut deferred_pins: BTreeSet<Vec<String>> = BTreeSet::new();
            for pin in shared_pins {
                if let Some(fv) = slot.fields.get(pin.field_path()) {
                    if primary_side_valid
                        && is_symmetric_pin(pin)
                        && bound_mirrors.insert(pin.field_path().to_vec())
                    {
                        let target = current_bridge.resolve_pin_target(pin);
                        prefer_int2bv_for_symval(&target, em);
                        if let Some(reason) = target.unsupported_reason() {
                            em.note_unsupported(reason.to_string());
                            deferred_pins.insert(pin.field_path().to_vec());
                            continue;
                        }
                        if valid_sides.len() > 1 {
                            if target.is_statically_absent() {
                                if mirror == MirrorMode::Strict {
                                    // 主侧缺少共享 pin 目标路径而其他侧可能存在该路径时，严禁全局同时断言
                                    // `fv.pres == true` 与 `(not fv.pres)` 导致整帧空真 UNSAT；交由各侧 `side_event_ok` 判定。
                                    em.note_unsupported(format!(
                                        "双侧共享 pin `{}` 在主侧缺少目标路径 `{}`，交由逐侧 `side_event_ok` 判定",
                                        pin.field_path().join("."),
                                        pin.target_path().join(".")
                                    ));
                                    deferred_pins.insert(pin.field_path().to_vec());
                                } else {
                                    emit_guarded(em, fv.pres_var.clone());
                                }
                                continue;
                            }
                            let fv_sym = fv.as_sym_val();
                            if matches!(
                                sym_dom_eq_checked(&fv_sym, &target).as_deref(),
                                None | Some("false")
                            ) {
                                em.note_unsupported(format!(
                                    "双侧共享 pin `{}` 与主侧目标路径 `{}` 类型不兼容，交由逐侧 `side_event_ok` 判定",
                                    pin.field_path().join("."),
                                    pin.target_path().join(".")
                                ));
                                deferred_pins.insert(pin.field_path().to_vec());
                                continue;
                            }
                            emit_guarded(em, fv.pres_var.clone());
                            emit_guarded(em, mirror_eq_expr(&fv_sym, &target, mirror));
                        } else {
                            emit_guarded(em, fv.pres_var.clone());
                            emit_guarded(em, mirror_eq_expr(&fv.as_sym_val(), &target, mirror));
                        }
                    } else if !deferred_pins.contains(pin.field_path()) {
                        emit_guarded(em, fv.pres_var.clone());
                    }
                }
            }
            for (field_name, scope_val) in [
                ("callerPrincipal", &current_bridge.principal),
                ("callerResource", &current_bridge.resource),
            ] {
                let field_path = vec![field_name.to_string()];
                if should_globally_mirror_scope_field(sig, &valid_sides, &field_path)
                    && let Some(fv) = slot.fields.get(&field_path)
                {
                    if let Some(reason) = scope_val.unsupported_reason() {
                        em.note_unsupported(reason.to_string());
                        continue;
                    }
                    if valid_sides.len() > 1 && scope_val.is_statically_absent() {
                        continue;
                    }
                    emit_guarded(em, mirror_eq_expr(&fv.as_sym_val(), scope_val, mirror));
                }
            }
        }
    }

    slot
}

/// 计算单侧事件符合性谓词 $\operatorname{EventOK}_\nu(u)$（按侧隔离 pin 与当前步镜像判定）。
pub fn side_event_ok(
    slot: &SymEventSlot,
    side_idx: usize,
    universe: &EventUniverse,
    mirror: MirrorMode,
    current_bridge: Option<&CedarBridge>,
    em: &mut SmtEmitter,
) -> String {
    let mut branches = Vec::new();
    for sig in &universe.signatures {
        if !sig.side_valid.get(side_idx).copied().unwrap_or(false) {
            continue;
        }
        let is_sig = slot.matches_sig(sig.id);
        if is_sig == "false" {
            continue;
        }
        let mut conds = vec![is_sig];
        if let Some(req_paths) = sig.side_required_fields.get(&side_idx) {
            for req_path in req_paths {
                if let Some(fv) = slot.fields.get(req_path)
                    && !conds.contains(&fv.pres_var)
                {
                    conds.push(fv.pres_var.clone());
                }
            }
        }
        if let Some(side_sorts) = sig.side_field_sorts.get(&side_idx) {
            for (path, side_sort) in side_sorts {
                if let (TemporalSort::Entity { allowed_types }, Some(fv)) =
                    (side_sort, slot.fields.get(path))
                    && let Some(ty_var) = &fv.ty_var
                    && !allowed_types.is_empty()
                {
                    let choices: Vec<String> = allowed_types
                        .iter()
                        .map(|t| format!("(= {ty_var} {})", smt_str(t)))
                        .collect();
                    let refs: Vec<&str> = choices.iter().map(String::as_str).collect();
                    conds.push(format!("(=> {} {})", fv.pres_var, smt_or_many(&refs)));
                }
            }
        }
        if let Some(side_enums) = universe.side_enum_entities.get(&side_idx) {
            for (path, fv) in &slot.fields {
                let Some(ty_var) = &fv.ty_var else {
                    continue;
                };
                let (applies_to_side, side_allowed) = match sig.side_field_sorts.get(&side_idx) {
                    Some(m) => match m.get(path) {
                        Some(TemporalSort::Entity { allowed_types }) => {
                            (true, Some(allowed_types.as_slice()))
                        }
                        _ => (false, None),
                    },
                    None => match sig.fields.get(path) {
                        Some((TemporalSort::Entity { allowed_types }, _)) => {
                            (true, Some(allowed_types.as_slice()))
                        }
                        _ => (false, None),
                    },
                };
                if !applies_to_side {
                    continue;
                }
                for (ety, members) in side_enums {
                    if let Some(allowed) = side_allowed
                        && !allowed.is_empty()
                        && !allowed.iter().any(|t| t == ety)
                    {
                        continue;
                    }
                    if !members.is_empty() {
                        if members.iter().any(|m| has_unsupported_smt_unicode(m)) {
                            em.note_unsupported(format!(
                                "枚举实体 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
                            ));
                            continue;
                        }
                        let m_eqs: Vec<String> = members
                            .iter()
                            .map(|m| format!("(= {} {})", fv.val_var, smt_str(m)))
                            .collect();
                        let refs: Vec<&str> = m_eqs.iter().map(String::as_str).collect();
                        conds.push(format!(
                            "(=> (and {} (= {ty_var} {})) {})",
                            fv.pres_var,
                            smt_str(ety),
                            smt_or_many(&refs)
                        ));
                    }
                }
            }
        }
        if mirror != MirrorMode::Unchecked {
            if let Some(pins) = sig.side_pins.get(side_idx) {
                for pin in pins {
                    if let Some(fv) = slot.fields.get(pin.field_path()) {
                        if !conds.contains(&fv.pres_var) {
                            conds.push(fv.pres_var.clone());
                        }
                        if let Some(bridge) = current_bridge
                            && is_symmetric_pin(pin)
                        {
                            let target = bridge.resolve_pin_target(pin);
                            prefer_int2bv_for_symval(&target, em);
                            if let Some(reason) = target.unsupported_reason() {
                                em.note_unsupported(reason.to_string());
                            } else if target.is_statically_absent() && mirror == MirrorMode::Strict
                            {
                                conds.push("false".to_string());
                            } else {
                                conds.push(mirror_eq_expr(&fv.as_sym_val(), &target, mirror));
                            }
                        }
                    }
                }
            }
            if let Some(bridge) = current_bridge {
                let valid_sides = sig_valid_sides(sig);
                let is_cur_sig = universe.current_decision_sigs.contains(&sig.id);
                for (field_name, scope_val) in [
                    ("callerPrincipal", &bridge.principal),
                    ("callerResource", &bridge.resource),
                ] {
                    let field_path = vec![field_name.to_string()];
                    let globally_mirrored = is_cur_sig
                        && should_globally_mirror_scope_field(sig, &valid_sides, &field_path);
                    let need_per_side = !globally_mirrored
                        || (valid_sides.len() > 1 && scope_val.is_statically_absent());
                    if need_per_side
                        && side_declares_field(sig, side_idx, &field_path)
                        && !side_has_any_pin_for(sig, side_idx, &field_path)
                        && let Some(fv) = slot.fields.get(&field_path)
                    {
                        if let Some(reason) = scope_val.unsupported_reason() {
                            em.note_unsupported(reason.to_string());
                        } else {
                            conds.push(mirror_eq_expr(&fv.as_sym_val(), scope_val, mirror));
                        }
                    }
                }
            } else if mirror == MirrorMode::Strict {
                // `dogwood-language` `conformance.rs:524-575`：在 `MirrorRule::Strict` 下，
                // 同一签名同侧绑定到相同 `MirrorSource`（含隐式未固定 `callerPrincipal` /
                // `callerResource` 与多个对称 `pin`）的字段在合规历史事件中必须同在场且 `dom_eq`。
                let mut mirrors_by_source: BTreeMap<SlotMirrorSource, Vec<Vec<String>>> =
                    BTreeMap::new();
                if let Some(pins) = sig.side_pins.get(side_idx) {
                    for pin in pins {
                        if let Some(src) = pin_mirror_source(pin) {
                            let fp = pin.field_path().to_vec();
                            let group = mirrors_by_source.entry(src).or_default();
                            if !group.contains(&fp) {
                                group.push(fp);
                            }
                        }
                    }
                }
                for (field_name, src) in [
                    ("callerPrincipal", SlotMirrorSource::Principal),
                    ("callerResource", SlotMirrorSource::Resource),
                ] {
                    let fp = vec![field_name.to_string()];
                    if side_declares_field(sig, side_idx, &fp)
                        && !side_has_any_pin_for(sig, side_idx, &fp)
                    {
                        let group = mirrors_by_source.entry(src).or_default();
                        if !group.contains(&fp) {
                            group.push(fp);
                        }
                    }
                }
                for group in mirrors_by_source.values() {
                    let fvs: Vec<(&[String], &SymFieldVar)> = group
                        .iter()
                        .filter_map(|p| slot.fields.get(p).map(|fv| (p.as_slice(), fv)))
                        .collect();
                    let Some(((first_path, first_fv), rest)) = fvs.split_first() else {
                        continue;
                    };
                    let first_sv = first_fv.as_sym_val();
                    for &(other_path, other_fv) in rest {
                        let other_sv = other_fv.as_sym_val();
                        match sym_opt_dom_eq_checked(Some(&first_sv), Some(&other_sv)) {
                            Some(eq) => {
                                if eq != "true" {
                                    conds.push(eq);
                                }
                            }
                            None => {
                                em.note_unsupported(format!(
                                    "事件签名 {}::{}::{} 同源镜像字段 `{}` 与 `{}` 无法受检比较",
                                    sig.namespace.join("::"),
                                    sig.action,
                                    sig.kind,
                                    first_path.join("."),
                                    other_path.join(".")
                                ));
                            }
                        }
                    }
                }
            }
        }
        let refs: Vec<&str> = conds.iter().map(String::as_str).collect();
        branches.push(smt_and_many(&refs));
    }
    let refs: Vec<&str> = branches.iter().map(String::as_str).collect();
    let expr = smt_or_many(&refs);
    em.define_fun(&format!("evok_s{side_idx}"), "Bool", &expr)
}

/// 计算两个槽在给定分区键向量上是否同键。
pub fn same_partition_key(
    slot_a: &SymEventSlot,
    slot_b: &SymEventSlot,
    partition_keys: &[Vec<String>],
) -> String {
    if partition_keys.is_empty() {
        return "true".to_string();
    }
    let eqs: Vec<String> = partition_keys
        .iter()
        .map(|pk| {
            let va = slot_a.field_val(pk);
            let vb = slot_b.field_val(pk);
            sym_opt_dom_eq(Some(&va), Some(&vb))
        })
        .collect();
    let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
    smt_and_many(&refs)
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;
    use std::str::FromStr;

    use cedar_policy::EntityTypeName;
    use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};

    use super::*;
    use crate::sexpr::{EntityTypeDeclInfo, RecordTypeDeclInfo};

    fn dummy_bridge(principal_eid: &str, resource_eid: &str) -> CedarBridge {
        CedarBridge {
            principal: SymVal::present_entity(smt_str("Demo::Agent"), principal_eid.to_string()),
            resource: SymVal::present_entity(smt_str("Demo::Account"), resource_eid.to_string()),
            leaf_smt: BTreeMap::new(),
            provider_smt: BTreeMap::new(),
            provider_smt_sorts: BTreeMap::new(),
            ctx_vals: BTreeMap::new(),
            scope_vals: BTreeMap::new(),
            context_smt: Some("ctx_0".to_string()),
        }
    }

    #[test]
    fn s28_parse_decimal_scaled_checked_overflow() {
        // 2^124 fits in i128 but overflows `whole * 10_000`.
        assert_eq!(
            parse_decimal_scaled("21267647932558653966460912964485513216.0"),
            None
        );
        assert_eq!(
            parse_decimal_scaled("-170141183460469231731687303715884105728.0"),
            None
        );
        assert_eq!(
            parse_decimal_scaled("-922337203685477.5808"),
            Some(i64::MIN)
        );
        assert_eq!(parse_decimal_scaled("922337203685477.5807"), Some(i64::MAX));
        assert_eq!(parse_decimal_scaled("922337203685477.5808"), None);
        assert_eq!(parse_decimal_scaled("-0.5"), Some(-5_000));
    }

    #[test]
    fn s2_cross_signature_tracked_fields_sort_collision_marks_unsupported() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "A" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { value: Long } },
                };
                action "B" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { value: String } },
                };
                action "C" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { tag: String } },
                };
            }
        "#;
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let src = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"C", resource is Demo::Account);
            forbid(principal is Demo::Agent, action == Demo::Action::"C", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"B"::request{ input.value: "secret" } } };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg).expect("bundle");
        let env_c = bundle
            .envs()
            .iter()
            .find(|e| AsRef::<str>::as_ref(e.env().action().id()) == "C")
            .expect("action C env");
        let universe = EventUniverse::build(&[&bundle], env_c.env());
        let collisions = universe.tracked_field_sort_collisions();
        assert_eq!(collisions.len(), 1);
        assert_eq!(
            collisions[0].0,
            vec!["input".to_string(), "value".to_string()]
        );

        let mut em = SmtEmitter::new(1);
        let bridge = dummy_bridge("p_eid", "r_eid");
        let _slot = declare_event_slot(
            &mut em,
            &universe,
            "h0",
            None,
            false,
            &bridge,
            MirrorMode::Strict,
            "true",
        );
        assert!(
            !em.unsupported_reasons.is_empty(),
            "cross-signature sort collision must record unsupported reason"
        );
    }

    #[test]
    fn s15_provider_fallback_top_key_and_repr_sensitive_ackermann() {
        let mut bridge = dummy_bridge("p_eid", "r_eid");
        bridge.ctx_vals.insert(
            vec!["input".to_string(), "x".to_string()],
            SymVal {
                pres: "p_opt".to_string(),
                payload: SymPayload::Int {
                    smt: "iv_in".to_string(),
                    known_slot: None,
                },
            },
        );
        bridge.ctx_vals.insert(
            vec!["input".to_string(), "req".to_string()],
            SymVal::present_int("iv_req".to_string()),
        );
        bridge
            .ctx_vals
            .insert(vec!["x".to_string()], SymVal::present_int("42".to_string()));
        bridge.ctx_vals.insert(
            vec!["req".to_string()],
            SymVal::present_int("99".to_string()),
        );
        bridge.ctx_vals.insert(
            vec!["only_top".to_string()],
            SymVal {
                pres: "p_top".to_string(),
                payload: SymPayload::Int {
                    smt: "iv_top".to_string(),
                    known_slot: None,
                },
            },
        );

        let mut em = SmtEmitter::new(2);
        // Optional nested path with matching top-level fallback -> Unsupported.
        let opt_nested = resolve_provider_arg_sym(
            &ProviderArg::Field(vec!["context".into(), "input".into(), "x".into()]),
            &bridge,
            &mut em,
        );
        assert!(opt_nested.unsupported_reason().is_some());

        // Missing nested path with matching top-level fallback (explicit null suppression) -> Unsupported.
        let missing_nested = resolve_provider_arg_sym(
            &ProviderArg::Field(vec!["context".into(), "other".into(), "x".into()]),
            &bridge,
            &mut em,
        );
        assert!(missing_nested.unsupported_reason().is_some());

        // Required nested path never falls back -> exact value preserved.
        let req_nested = resolve_provider_arg_sym(
            &ProviderArg::Field(vec!["context".into(), "input".into(), "req".into()]),
            &bridge,
            &mut em,
        );
        assert!(req_nested.unsupported_reason().is_none());

        // Single-segment optional `context.only_top` has no distinct fallback -> preserved.
        let single_seg = resolve_provider_arg_sym(
            &ProviderArg::Field(vec!["context".into(), "only_top".into()]),
            &bridge,
            &mut em,
        );
        assert!(single_seg.unsupported_reason().is_none());

        // `provider_arg_matches_rhai_ty_or_unit` rejects optional/missing nested path with top-level fallback.
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: { x?: Long },
                        x: Long,
                        solo?: Long,
                    },
                };
            }
        "#;
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Go", resource is Demo::Account);"#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let symenv = bundle.envs()[0].symenv();
        assert_eq!(
            provider_arg_matches_rhai_ty_or_unit(
                &ProviderArg::Field(vec!["context".into(), "input".into(), "x".into()]),
                &RhaiTy::Int,
                symenv,
            ),
            None
        );
        assert_eq!(
            provider_arg_matches_rhai_ty_or_unit(
                &ProviderArg::Field(vec!["context".into(), "missing".into(), "x".into()]),
                &RhaiTy::Int,
                symenv,
            ),
            None
        );
        assert_eq!(
            provider_arg_matches_rhai_ty_or_unit(
                &ProviderArg::Field(vec!["context".into(), "solo".into()]),
                &RhaiTy::Int,
                symenv,
            ),
            Some(true)
        );

        // Ackermann congruence on Decimal / Set / Record requires identical `ProviderArg` on same event.
        let d10 = ProviderArg::Decimal("1.0".into());
        let d100 = ProviderArg::Decimal("1.00".into());
        let d_sym = SymVal::present_decimal("10000".into());
        assert_eq!(
            ackermann_arg_eq(&d10, &d_sym, &d100, &d_sym, true, &em),
            None
        );
        assert_eq!(
            ackermann_arg_eq(&d10, &d_sym, &d10, &d_sym, false, &em).as_deref(),
            Some("true")
        );

        let r1 = ProviderArg::Field(vec!["context".into(), "input".into(), "r1".into()]);
        let r2 = ProviderArg::Field(vec!["context".into(), "input".into(), "r2".into()]);
        let rec_sym = SymVal {
            pres: "true".into(),
            payload: SymPayload::Record(BTreeMap::from([(
                "a".into(),
                SymVal::present_int("1".into()),
            )])),
        };
        assert_eq!(
            ackermann_arg_eq(&r1, &rec_sym, &r2, &rec_sym, true, &em),
            None
        );
        assert_eq!(
            ackermann_arg_eq(&r1, &rec_sym, &r1, &rec_sym, true, &em).as_deref(),
            Some("true")
        );
        assert_eq!(
            ackermann_arg_eq(&r1, &rec_sym, &r1, &rec_sym, false, &em),
            None
        );

        let s1 = ProviderArg::Field(vec!["context".into(), "input".into(), "s1".into()]);
        let s2 = ProviderArg::Field(vec!["context".into(), "input".into(), "s2".into()]);
        let set_sym = SymVal {
            pres: "true".into(),
            payload: SymPayload::SmtSet {
                smt: "sv".into(),
                elem_sort: "String".into(),
                elem_ty: TermType::String,
            },
        };
        assert_eq!(
            ackermann_arg_eq(&s1, &set_sym, &s2, &set_sym, true, &em),
            None
        );
    }

    #[test]
    fn s16_implicit_caller_principal_mirror_respects_asymmetric_and_single_side_pins() {
        let schema_src = r#"
            namespace Demo {
                entity Agent = { delegate: Agent };
                entity Account;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { actor: Agent } },
                };
            }
        "#;
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let cfg = AnalysisConfig::default();
        let src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Go", resource is Demo::Account);"#;

        // 1. Single-side asymmetric pin `pin callerPrincipal = principal.delegate` must disable
        //    implicit `callerPrincipal == principal`.
        let asym_ev = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal.delegate,
                callerResource: resourceType(A),
            }
        "#;
        let svc_asym = ServiceSchema::builder()
            .event_schema_str(asym_ev)
            .build()
            .expect("asym svc");
        let b_asym =
            CompiledDogwoodBundle::from_source(src, &svc_asym, &pol, &cfg).expect("bundle");
        let u_asym = EventUniverse::build(&[&b_asym], b_asym.envs()[0].env());
        let mut em = SmtEmitter::new(3);
        let br = dummy_bridge("req_p_eid", "req_r_eid");
        let cur = declare_event_slot(
            &mut em,
            &u_asym,
            "cur",
            Some(&u_asym.current_decision_sigs),
            true,
            &br,
            MirrorMode::Strict,
            "true",
        );
        let _ok = side_event_ok(&cur, 0, &u_asym, MirrorMode::Strict, Some(&br), &mut em);
        assert!(
            !em.lines.iter().any(|l| l.contains("req_p_eid")),
            "asymmetric pin on callerPrincipal must not emit implicit principal mirror: {:?}",
            em.lines
        );
        assert!(
            em.lines.iter().any(|l| l.contains("req_r_eid")),
            "unpinned callerResource must still mirror resource"
        );

        // 2. Dual-side: side 0 pins callerPrincipal to context.input.actor; side 1 leaves it unpinned.
        let ctx_pin_ev = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = context.input.actor,
            }
        "#;
        let unpinned_ev = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
            }
        "#;
        let svc_lhs = ServiceSchema::builder()
            .event_schema_str(ctx_pin_ev)
            .build()
            .expect("lhs svc");
        let svc_rhs = ServiceSchema::builder()
            .event_schema_str(unpinned_ev)
            .build()
            .expect("rhs svc");
        let b_lhs = CompiledDogwoodBundle::from_source(src, &svc_lhs, &pol, &cfg).expect("lhs");
        let b_rhs = CompiledDogwoodBundle::from_source(src, &svc_rhs, &pol, &cfg).expect("rhs");
        let u_dual = EventUniverse::build(&[&b_lhs, &b_rhs], b_lhs.envs()[0].env());

        let mut em_dual = SmtEmitter::new(4);
        let mut lhs_br = dummy_bridge("lhs_p_eid", "lhs_r_eid");
        lhs_br.ctx_vals.insert(
            vec!["input".into(), "actor".into()],
            SymVal::present_entity(smt_str("Demo::Agent"), "lhs_actor_eid".into()),
        );
        let rhs_br = dummy_bridge("rhs_p_eid", "rhs_r_eid");
        let cur_dual = declare_event_slot(
            &mut em_dual,
            &u_dual,
            "cur",
            Some(&u_dual.current_decision_sigs),
            true,
            &lhs_br,
            MirrorMode::Strict,
            "true",
        );
        let before_ok_len = em_dual.lines.len();
        assert!(
            !em_dual.lines.iter().any(|l| l.contains("lhs_p_eid")),
            "must not emit global implicit callerPrincipal mirror when side 0 pins it"
        );
        let _ok0 = side_event_ok(
            &cur_dual,
            0,
            &u_dual,
            MirrorMode::Strict,
            Some(&lhs_br),
            &mut em_dual,
        );
        let after_ok0_len = em_dual.lines.len();
        assert!(
            em_dual.lines[before_ok_len..after_ok0_len]
                .iter()
                .any(|l| l.contains("lhs_actor_eid"))
                && !em_dual.lines[before_ok_len..after_ok0_len]
                    .iter()
                    .any(|l| l.contains("lhs_p_eid"))
        );
        let _ok1 = side_event_ok(
            &cur_dual,
            1,
            &u_dual,
            MirrorMode::Strict,
            Some(&rhs_br),
            &mut em_dual,
        );
        assert!(
            em_dual.lines[after_ok0_len..]
                .iter()
                .any(|l| l.contains("rhs_p_eid")),
            "unpinned side 1 must enforce per-side implicit callerPrincipal mirror inside side_event_ok"
        );

        // 3. Dual-side where side 1 does not declare the signature (`side_valid = [true, false]`):
        //    `shared_pins` must intersect only across valid sides so side 0's pin is retained.
        let mut u_one_valid = u_dual;
        u_one_valid.signatures[0].side_valid = vec![true, false];
        u_one_valid.signatures[0].side_pins[1].clear();
        let mut em_one = SmtEmitter::new(10);
        let _cur_one = declare_event_slot(
            &mut em_one,
            &u_one_valid,
            "cur",
            Some(&u_one_valid.current_decision_sigs),
            true,
            &lhs_br,
            MirrorMode::Strict,
            "true",
        );
        assert!(
            em_one.lines.iter().any(|l| l.contains("lhs_actor_eid"))
                && !em_one.lines.iter().any(|l| l.contains("lhs_p_eid")),
            "invalid side 1 must not wipe out side 0 pin or trigger implicit callerPrincipal mirror"
        );
    }

    #[test]
    fn s17_provider_string_and_enum_member_above_2ffff_unsupported() {
        let mut em = SmtEmitter::new(5);
        let br = dummy_bridge("p_eid", "r_eid");
        let bad = resolve_provider_arg_sym(&ProviderArg::String("\u{30000}".into()), &br, &mut em);
        assert!(bad.unsupported_reason().is_some());
        assert!(!em.unsupported_reasons.is_empty());

        let mut idx = CedarScriptIndex::default();
        idx.entity_types_by_sort.insert(
            "E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Role".into(),
                smt_sort: "E0".into(),
                enum_members: Some(vec!["\u{30000}".into(), "\u{30001}".into()]),
            },
        );
        assert_eq!(entity_eid_smt_checked("x", "E0", &idx), None);

        let role_path = vec!["input".into(), "role".into()];
        let role_sort = TemporalSort::Entity {
            allowed_types: vec!["Demo::Role".into()],
        };
        let universe = EventUniverse {
            signatures: vec![EventSigInfo {
                id: 0,
                namespace: vec!["Demo".into(), "Action".into()],
                action: "Go".into(),
                kind: "request".into(),
                is_decision: true,
                fields: BTreeMap::from([(role_path.clone(), (role_sort.clone(), true))]),
                side_valid: vec![true],
                side_pins: vec![Vec::new()],
                dynamic_any_fields: BTreeSet::new(),
                side_required_fields: BTreeMap::new(),
                side_field_sorts: BTreeMap::from([(
                    0,
                    BTreeMap::from([(role_path.clone(), role_sort.clone())]),
                )]),
            }],
            tracked_fields: BTreeMap::from([(role_path, role_sort)]),
            current_decision_sigs: vec![0],
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::from([(
                "Demo::Role".into(),
                vec!["\u{30000}".into(), "\u{30001}".into()],
            )]),
            side_enum_entities: BTreeMap::from([(
                0,
                BTreeMap::from([(
                    "Demo::Role".into(),
                    vec!["\u{30000}".into(), "\u{30001}".into()],
                )]),
            )]),
        };
        let mut em_slot = SmtEmitter::new(6);
        let _slot = declare_event_slot(
            &mut em_slot,
            &universe,
            "s0",
            Some(&[0]),
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(!em_slot.unsupported_reasons.is_empty());
        assert!(!em_slot.lines.iter().any(|l| l.contains("fffd")));
    }

    #[test]
    fn s18_smt_term_eq_across_indices_option_record_and_set() {
        let user_ety = EntityTypeName::from_str("Demo::User").expect("ety");
        let mut lhs_idx = CedarScriptIndex::default();
        let mut rhs_idx = CedarScriptIndex::default();
        lhs_idx.entity_types_by_sort.insert(
            "lhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::User".into(),
                smt_sort: "lhs_E0".into(),
                enum_members: None,
            },
        );
        rhs_idx.entity_types_by_sort.insert(
            "rhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::User".into(),
                smt_sort: "rhs_E0".into(),
                enum_members: None,
            },
        );
        lhs_idx.record_types_by_sort.insert(
            "lhs_R0".into(),
            RecordTypeDeclInfo {
                smt_sort: "lhs_R0".into(),
                fields: vec![("x".into(), "(_ BitVec 64)".into())],
            },
        );
        lhs_idx.record_types_by_sort.insert(
            "lhs_R1".into(),
            RecordTypeDeclInfo {
                smt_sort: "lhs_R1".into(),
                fields: vec![("x".into(), "String".into())],
            },
        );
        rhs_idx.record_types_by_sort.insert(
            "rhs_R0".into(),
            RecordTypeDeclInfo {
                smt_sort: "rhs_R0".into(),
                fields: vec![("x".into(), "(_ BitVec 64)".into())],
            },
        );
        rhs_idx.record_types_by_sort.insert(
            "rhs_R1".into(),
            RecordTypeDeclInfo {
                smt_sort: "rhs_R1".into(),
                fields: vec![("x".into(), "String".into())],
            },
        );

        let ent_ty = TermType::Entity { ety: user_ety };
        let opt_ent_ty = TermType::option_of(ent_ty.clone());
        let opt_eq = smt_term_eq_across_indices(
            "lp",
            "(Option lhs_E0)",
            &opt_ent_ty,
            &lhs_idx,
            "rp",
            "(Option rhs_E0)",
            &opt_ent_ty,
            &rhs_idx,
        )
        .expect("Option<Entity> structural eq");
        assert!(opt_eq.contains("lhs_E0_eid") && opt_eq.contains("rhs_E0_eid"));
        assert!(!opt_eq.contains("(= lp rp)"));

        let set_ent_ty = TermType::set_of(ent_ty);
        assert_eq!(
            smt_term_eq_across_indices(
                "ls",
                "(Set lhs_E0)",
                &set_ent_ty,
                &lhs_idx,
                "rs",
                "(Set rhs_E0)",
                &set_ent_ty,
                &rhs_idx,
            ),
            None
        );

        // Two distinct record types share field name `x` (`Long` in R0 vs `String` in R1);
        // exact sort lookup picks `R1_a0`, never `R0_a0`.
        let str_rec_ty = TermType::Record {
            rty: Arc::new(BTreeMap::from([(SmolStr::new("x"), TermType::String)])),
        };
        let rec_eq = smt_term_eq_across_indices(
            "lr",
            "lhs_R1",
            &str_rec_ty,
            &lhs_idx,
            "rr",
            "rhs_R1",
            &str_rec_ty,
            &rhs_idx,
        )
        .expect("exact record eq");
        assert_eq!(rec_eq, "(= (lhs_R1_a0 lr) (rhs_R1_a0 rr))");

        // Mismatched declared sort (`lhs_R0` has `BitVec 64` while TermType expects `String`) returns `None`.
        assert_eq!(
            smt_term_eq_across_indices(
                "lr",
                "lhs_R0",
                &str_rec_ty,
                &lhs_idx,
                "rr",
                "rhs_R1",
                &str_rec_ty,
                &rhs_idx,
            ),
            None
        );
    }

    #[test]
    fn p8_skip_ackermann_on_compiled_rhai_and_filter_enum_entities() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { a: Long, b: Long } },
                };
            }
        "#;
        let prov = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Score": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(x) { x + 1 }" }
                    }
                }
            }"#,
        )
        .expect("prov");
        let svc = ServiceSchema::builder()
            .providers(prov)
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let cfg_compiled = AnalysisConfig::default();
        let src = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Go", resource is Demo::Account)
            when { Risk::Score(context.input.a) > 0 && Risk::Score(context.input.b) > 0 };
        "#;
        let bundle =
            CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg_compiled).expect("bundle");
        let pfs: Vec<&ProviderField> = bundle.lowered().provider_fields().collect();
        assert_eq!(pfs.len(), 2);

        // Cache hit returns the same `Arc<RhaiCompileOutcome>`.
        let c1 = cached_compile_provider_field(pfs[0]);
        let c2 = cached_compile_provider_field(pfs[0]);
        assert!(Arc::ptr_eq(&c1, &c2));

        let bv64 = TermType::Bitvec {
            n: NonZeroU32::new(64).expect("64"),
        };
        let mut br = dummy_bridge("p_eid", "r_eid");
        br.ctx_vals.insert(
            vec!["input".into(), "a".into()],
            SymVal::present_int("iv_a".into()),
        );
        br.ctx_vals.insert(
            vec!["input".into(), "b".into()],
            SymVal::present_int("iv_b".into()),
        );
        br.provider_smt
            .insert(pfs[0].id.clone(), ("p_out_0".into(), bv64.clone()));
        br.provider_smt
            .insert(pfs[1].id.clone(), ("p_out_1".into(), bv64));
        br.provider_smt_sorts
            .insert(pfs[0].id.clone(), "(_ BitVec 64)".into());
        br.provider_smt_sorts
            .insert(pfs[1].id.clone(), "(_ BitVec 64)".into());
        let idx = CedarScriptIndex::default();

        let mut em_compiled = SmtEmitter::new(7);
        let b_compiled = emit_provider_constraints(
            &[(&bundle, &br, &idx)],
            None,
            &cfg_compiled,
            &mut em_compiled,
        );
        assert!(b_compiled.iter().all(|b| b.compiled));
        assert!(
            !em_compiled
                .lines
                .iter()
                .any(|l| l.contains("(= p_out_0 p_out_1)")),
            "both-compiled pair must skip redundant Ackermann congruence"
        );

        let cfg_uncompiled = AnalysisConfig {
            tier2: crate::config::Tier2Config {
                compile_pure_rhai: false,
                ..crate::config::Tier2Config::default()
            },
            ..AnalysisConfig::default()
        };
        let mut em_uncompiled = SmtEmitter::new(8);
        let _ = emit_provider_constraints(
            &[(&bundle, &br, &idx)],
            None,
            &cfg_uncompiled,
            &mut em_uncompiled,
        );
        assert!(
            em_uncompiled
                .lines
                .iter()
                .any(|l| l.contains("(= p_out_0 p_out_1)")),
            "uncompiled pair must still emit Ackermann congruence"
        );

        // `enum_entities` filtering skips unrelated enums when `allowed_types` is non-empty,
        // and preserves them when `allowed_types` is empty (unconstrained).
        let f_constrained = vec!["callerPrincipal".into()];
        let f_open = vec!["anyEntity".into()];
        let s_constrained = TemporalSort::Entity {
            allowed_types: vec!["Demo::Agent".into()],
        };
        let s_open = TemporalSort::Entity {
            allowed_types: Vec::new(),
        };
        let u_enum = EventUniverse {
            signatures: vec![EventSigInfo {
                id: 0,
                namespace: vec!["Demo".into(), "Action".into()],
                action: "Go".into(),
                kind: "request".into(),
                is_decision: true,
                fields: BTreeMap::from([
                    (f_constrained.clone(), (s_constrained.clone(), false)),
                    (f_open.clone(), (s_open.clone(), false)),
                ]),
                side_valid: vec![true],
                side_pins: vec![Vec::new()],
                dynamic_any_fields: BTreeSet::new(),
                side_required_fields: BTreeMap::new(),
                side_field_sorts: BTreeMap::new(),
            }],
            tracked_fields: BTreeMap::from([(f_constrained, s_constrained), (f_open, s_open)]),
            current_decision_sigs: vec![0],
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::from([(
                "Demo::UnusedEnum".into(),
                vec!["x".into(), "y".into()],
            )]),
            side_enum_entities: BTreeMap::new(),
        };
        let mut em_enum = SmtEmitter::new(9);
        let slot = declare_event_slot(
            &mut em_enum,
            &u_enum,
            "e0",
            Some(&[0]),
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        let open_key = ["anyEntity".to_string()];
        let closed_key = ["callerPrincipal".to_string()];
        let open_ty = slot
            .fields
            .get(open_key.as_slice())
            .and_then(|fv| fv.ty_var.as_deref())
            .expect("open ty");
        let closed_ty = slot
            .fields
            .get(closed_key.as_slice())
            .and_then(|fv| fv.ty_var.as_deref())
            .expect("closed ty");
        assert!(
            em_enum
                .lines
                .iter()
                .any(|l| l.contains(open_ty) && l.contains("Demo::UnusedEnum"))
        );
        assert!(
            !em_enum
                .lines
                .iter()
                .any(|l| l.contains(closed_ty) && l.contains("Demo::UnusedEnum"))
        );
    }

    #[test]
    fn c1_dual_side_tracks_unreferenced_field_diffs_and_extension_types() {
        let base_schema = r#"
            namespace Demo {
                entity Role enum ["admin", "ops"];
                entity Agent;
                entity Account;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { note?: String, role?: Role } },
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long } },
                };
            }
        "#;
        let pol_src = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#;
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let mk = |schema: &str| {
            let ps = PolicySchema::from_cedarschema_str(schema).expect("schema");
            CompiledDogwoodBundle::from_source(pol_src, &svc, &ps, &cfg).expect("bundle")
        };

        let lhs = mk(base_schema);
        let transfer_env = lhs
            .envs()
            .iter()
            .find(|e| AsRef::<str>::as_ref(e.env().action().id()) == "Transfer")
            .expect("Transfer env")
            .env();
        let note_path = vec!["input".to_string(), "note".to_string()];
        let role_path = vec!["input".to_string(), "role".to_string()];
        let extra_path = vec!["input".to_string(), "extra".to_string()];

        // Single-bundle stays compact: unreferenced fields are omitted from `tracked_fields`.
        let u_single = EventUniverse::build(&[&lhs], transfer_env);
        assert!(!u_single.tracked_fields.contains_key(&note_path));
        assert!(!u_single.tracked_fields.contains_key(&role_path));

        // 1. Optional vs required unreferenced `input.note`.
        let rhs_req = mk(&base_schema.replace("note?: String", "note: String"));
        let u_req = EventUniverse::build(&[&lhs, &rhs_req], transfer_env);
        assert!(u_req.tracked_fields.contains_key(&note_path));
        let mut em_req = SmtEmitter::new(20);
        let br = dummy_bridge("p_eid", "r_eid");
        let h_req = declare_event_slot(
            &mut em_req,
            &u_req,
            "h0",
            None,
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(em_req.unsupported_reasons.is_empty());
        let note_pres = h_req.fields[&note_path].pres_var.clone();
        let start0 = em_req.lines.len();
        let _ok0 = side_event_ok(&h_req, 0, &u_req, MirrorMode::Strict, None, &mut em_req);
        let start1 = em_req.lines.len();
        let _ok1 = side_event_ok(&h_req, 1, &u_req, MirrorMode::Strict, None, &mut em_req);
        assert!(
            !em_req.lines[start0..start1]
                .iter()
                .any(|l| l.contains(&note_pres))
        );
        assert!(
            em_req.lines[start1..]
                .iter()
                .any(|l| l.contains(&note_pres))
        );

        // 2. Narrowed unreferenced enum `Demo::Role` (`["admin", "ops"]` vs `["admin"]`).
        let rhs_enum = mk(&base_schema.replace(r#"["admin", "ops"]"#, r#"["admin"]"#));
        let u_enum = EventUniverse::build(&[&lhs, &rhs_enum], transfer_env);
        assert!(u_enum.tracked_fields.contains_key(&role_path));
        let mut em_enum = SmtEmitter::new(21);
        let h_enum = declare_event_slot(
            &mut em_enum,
            &u_enum,
            "h0",
            None,
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(em_enum.unsupported_reasons.is_empty());
        let e0_start = em_enum.lines.len();
        let _ok0 = side_event_ok(&h_enum, 0, &u_enum, MirrorMode::Strict, None, &mut em_enum);
        let e1_start = em_enum.lines.len();
        let _ok1 = side_event_ok(&h_enum, 1, &u_enum, MirrorMode::Strict, None, &mut em_enum);
        assert!(
            em_enum.lines[e0_start..e1_start]
                .iter()
                .any(|l| l.contains("\"ops\""))
        );
        assert!(
            !em_enum.lines[e1_start..]
                .iter()
                .any(|l| l.contains("\"ops\""))
        );

        // 3. Added unreferenced extension field `extra?: ipaddr` on `rhs` -> conservative unsupported.
        let rhs_ext = mk(&base_schema.replace("role?: Role", "role?: Role, extra?: ipaddr"));
        let u_ext = EventUniverse::build(&[&lhs, &rhs_ext], transfer_env);
        assert!(u_ext.tracked_fields.contains_key(&extra_path));
        let mut em_ext = SmtEmitter::new(22);
        let _h_ext = declare_event_slot(
            &mut em_ext,
            &u_ext,
            "h0",
            None,
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(!em_ext.unsupported_reasons.is_empty());

        // 4. Added unreferenced optional scalar `extra?: String` on `rhs` -> conservative unsupported.
        let rhs_opt_scalar = mk(&base_schema.replace("role?: Role", "role?: Role, extra?: String"));
        let u_opt_scalar = EventUniverse::build(&[&lhs, &rhs_opt_scalar], transfer_env);
        assert!(u_opt_scalar.tracked_fields.contains_key(&extra_path));
        let mut em_opt_scalar = SmtEmitter::new(23);
        let _h_opt = declare_event_slot(
            &mut em_opt_scalar,
            &u_opt_scalar,
            "h0",
            None,
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(!em_opt_scalar.unsupported_reasons.is_empty());

        // 5. Cross-side sort collision (`note: String` vs `note: Long`) -> collision reported & unsupported.
        let rhs_sort = mk(&base_schema.replace("note?: String", "note: Long"));
        let u_sort = EventUniverse::build(&[&lhs, &rhs_sort], transfer_env);
        let cols = u_sort.tracked_field_sort_collisions();
        assert!(cols.iter().any(|(p, _)| p == &note_path));
        let mut em_sort = SmtEmitter::new(24);
        let _h_sort = declare_event_slot(
            &mut em_sort,
            &u_sort,
            "h0",
            None,
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(!em_sort.unsupported_reasons.is_empty());
    }

    #[test]
    fn c1_historical_slot_same_mirror_source_consistency() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { k: Long } },
                };
            }
        "#;
        let ev_src = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
                pin actor: principalType(A) = principal,
                pin k1: Long = context.input.k,
                pin k2: Long = context.input.k,
            }
        "#;
        let svc = ServiceSchema::builder()
            .event_schema_str(ev_src)
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let cfg = AnalysisConfig::default();
        let src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Go", resource is Demo::Account);"#;
        let bundle = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg).expect("bundle");
        let univ = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let br = dummy_bridge("p_eid", "r_eid");

        let mut em_strict = SmtEmitter::new(25);
        let h_strict = declare_event_slot(
            &mut em_strict,
            &univ,
            "h0",
            Some(&[0]),
            false,
            &br,
            MirrorMode::Strict,
            "true",
        );
        let before = em_strict.lines.len();
        let _ok = side_event_ok(
            &h_strict,
            0,
            &univ,
            MirrorMode::Strict,
            None,
            &mut em_strict,
        );
        let strict_text = em_strict.lines[before..].join("\n");
        let cp = &h_strict.fields[&vec!["callerPrincipal".to_string()]];
        let actor = &h_strict.fields[&vec!["actor".to_string()]];
        let k1 = &h_strict.fields[&vec!["k1".to_string()]];
        let k2 = &h_strict.fields[&vec!["k2".to_string()]];
        assert!(strict_text.contains(&cp.val_var) && strict_text.contains(&actor.val_var));
        assert!(strict_text.contains(&cp.pres_var) && strict_text.contains(&actor.pres_var));
        assert!(strict_text.contains(&k1.val_var) && strict_text.contains(&k2.val_var));

        // Under `MirrorMode::Current`, a historical event with absent request-side scope allows distinct values.
        let mut em_cur = SmtEmitter::new(26);
        let h_cur = declare_event_slot(
            &mut em_cur,
            &univ,
            "h0",
            Some(&[0]),
            false,
            &br,
            MirrorMode::Current,
            "true",
        );
        let before_cur = em_cur.lines.len();
        let _ok_cur = side_event_ok(&h_cur, 0, &univ, MirrorMode::Current, None, &mut em_cur);
        let cur_text = em_cur.lines[before_cur..].join("\n");
        let cp_cur = &h_cur.fields[&vec!["callerPrincipal".to_string()]];
        assert!(!cur_text.contains(&cp_cur.val_var));
    }

    #[test]
    fn m5_pinned_long_prefers_int2bv_while_unpinned_stays_sbv_to_int() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long, unused: Long } },
                };
            }
        "#;
        let ev_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin amount: Long = context.input.amount,
            }
        "#;
        let svc = ServiceSchema::builder()
            .event_schema_str(ev_src)
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let cfg = AnalysisConfig::default();
        let src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let bundle = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg).expect("bundle");
        let univ = EventUniverse::build(&[&bundle], bundle.envs()[0].env());

        let mut em = SmtEmitter::new(27);
        let mut bv_cache = BTreeMap::new();
        let iv_amt = bridge_bv64_to_int("bv_amt", &mut em, &mut bv_cache);
        let iv_amt_peer = bridge_bv64_to_int("rhs_bv_amt", &mut em, &mut bv_cache);
        let iv_unused = bridge_bv64_to_int("bv_unused", &mut em, &mut bv_cache);
        em.record_int_bridge_peer(&iv_amt, &iv_amt_peer);

        let mut br = dummy_bridge("p_eid", "r_eid");
        br.ctx_vals.insert(
            vec!["input".into(), "amount".into()],
            SymVal::present_int(iv_amt.clone()),
        );
        br.ctx_vals.insert(
            vec!["input".into(), "unused".into()],
            SymVal::present_int(iv_unused.clone()),
        );

        let cur = declare_event_slot(
            &mut em,
            &univ,
            "cur",
            Some(&univ.current_decision_sigs),
            true,
            &br,
            MirrorMode::Strict,
            "true",
        );
        let _ok = side_event_ok(&cur, 0, &univ, MirrorMode::Strict, Some(&br), &mut em);

        assert!(
            em.lines
                .iter()
                .any(|l| l == &format!("(assert (= bv_amt ((_ int2bv 64) {iv_amt})))"))
        );
        assert!(
            em.lines
                .iter()
                .any(|l| l == &format!("(assert (= rhs_bv_amt ((_ int2bv 64) {iv_amt_peer})))"))
        );
        assert!(
            em.lines
                .iter()
                .any(|l| l == &format!("(assert (= {iv_unused} (sbv_to_int bv_unused)))"))
        );
    }

    #[test]
    fn m8_bridge_smt_values_handles_closed_enum_and_rejects_set_record_or_open_entity_set() {
        let role_ety = EntityTypeName::from_str("Demo::Role").expect("role ety");
        let group_ety = EntityTypeName::from_str("Demo::Group").expect("group ety");
        let mut lhs_idx = CedarScriptIndex::default();
        let mut rhs_idx = CedarScriptIndex::default();
        lhs_idx.entity_types_by_sort.insert(
            "lhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Role".into(),
                smt_sort: "lhs_E0".into(),
                enum_members: Some(vec!["admin".into(), "ops".into()]),
            },
        );
        rhs_idx.entity_types_by_sort.insert(
            "rhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Role".into(),
                smt_sort: "rhs_E0".into(),
                enum_members: Some(vec!["admin".into()]),
            },
        );
        lhs_idx.entity_types_by_sort.insert(
            "lhs_E1".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Group".into(),
                smt_sort: "lhs_E1".into(),
                enum_members: None,
            },
        );
        rhs_idx.entity_types_by_sort.insert(
            "rhs_E1".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Group".into(),
                smt_sort: "rhs_E1".into(),
                enum_members: None,
            },
        );

        // Same-sort `Set<String>` uses O(1) direct equality.
        let mut em_ok = SmtEmitter::new(28);
        let set_str = TermType::set_of(TermType::String);
        assert_eq!(
            bridge_smt_values(
                "ls",
                "(Set String)",
                &set_str,
                &lhs_idx,
                "rs",
                "(Set String)",
                &set_str,
                &rhs_idx,
                &mut em_ok,
            )
            .as_deref(),
            Some("(= ls rs)")
        );
        // Closed-enum `Set<Role>` with identical member sets (even reordered) bridges exactly.
        let mut rhs_same_idx = CedarScriptIndex::default();
        rhs_same_idx.entity_types_by_sort.insert(
            "rhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Role".into(),
                smt_sort: "rhs_E0".into(),
                enum_members: Some(vec!["ops".into(), "admin".into()]),
            },
        );
        let role_ty = TermType::Entity { ety: role_ety };
        let set_role = TermType::set_of(role_ty.clone());
        let role_eq = bridge_smt_values(
            "lr",
            "(Set lhs_E0)",
            &set_role,
            &lhs_idx,
            "rr",
            "(Set rhs_E0)",
            &set_role,
            &rhs_same_idx,
            &mut em_ok,
        )
        .expect("same-member closed enum set eq");
        assert!(role_eq.contains("(= (set.member lhs_E0_m0 lr) (set.member rhs_E0_m1 rr))"));
        assert!(role_eq.contains("(= (set.member lhs_E0_m1 lr) (set.member rhs_E0_m0 rr))"));
        assert!(!role_eq.contains("(not (set.member"));
        let scalar_same = bridge_smt_values(
            "lr_s",
            "lhs_E0",
            &role_ty,
            &lhs_idx,
            "rr_s",
            "rhs_E0",
            &role_ty,
            &rhs_same_idx,
            &mut em_ok,
        )
        .expect("same-member scalar closed enum eq");
        assert!(scalar_same.starts_with("(= "));
        assert!(em_ok.unsupported_reasons.is_empty());

        // Contracted closed-enum `Set<Role>` (`["admin", "ops"]` vs `["admin"]`) must call `note_unsupported`
        // instead of intersecting domains with `(not (set.member lhs_E0_m1 lr))`.
        let mut em_set_contract = SmtEmitter::new(280);
        assert_eq!(
            bridge_smt_values(
                "lr",
                "(Set lhs_E0)",
                &set_role,
                &lhs_idx,
                "rr",
                "(Set rhs_E0)",
                &set_role,
                &rhs_idx,
                &mut em_set_contract,
            ),
            None
        );
        assert!(!em_set_contract.unsupported_reasons.is_empty());

        // Contracted scalar closed-enum `Role` (`["admin", "ops"]` vs `["admin"]`) must also call `note_unsupported`.
        let mut em_scalar_contract = SmtEmitter::new(281);
        assert_eq!(
            bridge_smt_values(
                "lr_s",
                "lhs_E0",
                &role_ty,
                &lhs_idx,
                "rr_s",
                "rhs_E0",
                &role_ty,
                &rhs_idx,
                &mut em_scalar_contract,
            ),
            None
        );
        assert!(!em_scalar_contract.unsupported_reasons.is_empty());

        // Closed-enum vs open `Role` (both scalar and set) must call `note_unsupported`.
        let mut rhs_open_role_idx = CedarScriptIndex::default();
        rhs_open_role_idx.entity_types_by_sort.insert(
            "rhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Demo::Role".into(),
                smt_sort: "rhs_E0".into(),
                enum_members: None,
            },
        );
        let mut em_closed_open = SmtEmitter::new(282);
        assert_eq!(
            bridge_smt_values(
                "lr_s",
                "lhs_E0",
                &role_ty,
                &lhs_idx,
                "rr_s",
                "rhs_E0",
                &role_ty,
                &rhs_open_role_idx,
                &mut em_closed_open,
            ),
            None
        );
        assert!(!em_closed_open.unsupported_reasons.is_empty());

        // Open `Set<Group>` across distinct renamed sorts must call `note_unsupported`.
        let mut em_open = SmtEmitter::new(29);
        let set_group = TermType::set_of(TermType::Entity { ety: group_ety });
        assert_eq!(
            bridge_smt_values(
                "lg",
                "(Set lhs_E1)",
                &set_group,
                &lhs_idx,
                "rg",
                "(Set rhs_E1)",
                &set_group,
                &rhs_idx,
                &mut em_open,
            ),
            None
        );
        assert!(!em_open.unsupported_reasons.is_empty());

        // `Set<Record>` across distinct renamed sorts must call `note_unsupported`.
        let mut em_rec = SmtEmitter::new(30);
        let rec_ty = TermType::Record {
            rty: Arc::new(BTreeMap::from([(SmolStr::new("id"), TermType::String)])),
        };
        let set_rec = TermType::set_of(rec_ty);
        assert_eq!(
            bridge_smt_values(
                "li",
                "(Set lhs_R0)",
                &set_rec,
                &lhs_idx,
                "ri",
                "(Set rhs_R0)",
                &set_rec,
                &rhs_idx,
                &mut em_rec,
            ),
            None
        );
        assert!(!em_rec.unsupported_reasons.is_empty());
    }

    #[test]
    fn r2_a_bridge_requiredness_closed_record_and_incompatible_types_note_unsupported() {
        let bv64 = TermType::Bitvec {
            n: NonZeroU32::new(64).expect("64"),
        };
        let empty_idx = CedarScriptIndex::default();

        // 1. `Option<Long>` vs `Option<String>` must return `None` (never `Some(pres_eq)`) and call `note_unsupported`.
        let mut em_opt = SmtEmitter::new(31);
        assert_eq!(
            bridge_smt_values(
                "lo",
                "(Option (_ BitVec 64))",
                &TermType::option_of(bv64.clone()),
                &empty_idx,
                "ro",
                "(Option String)",
                &TermType::option_of(TermType::String),
                &empty_idx,
                &mut em_opt,
            ),
            None
        );
        assert!(!em_opt.unsupported_reasons.is_empty());

        // 2. `Option<String>` vs `String` (requiredness mismatch) calls `note_unsupported`.
        let mut em_req_val = SmtEmitter::new(32);
        assert_eq!(
            bridge_smt_values(
                "lo",
                "(Option String)",
                &TermType::option_of(TermType::String),
                &empty_idx,
                "rs",
                "String",
                &TermType::String,
                &empty_idx,
                &mut em_req_val,
            ),
            None
        );
        assert!(!em_req_val.unsupported_reasons.is_empty());

        // 3. Incompatible primitives, entities, and set element types all call `note_unsupported`.
        let mut em_prim = SmtEmitter::new(33);
        assert_eq!(
            bridge_smt_values(
                "lx",
                "(_ BitVec 64)",
                &bv64,
                &empty_idx,
                "rx",
                "String",
                &TermType::String,
                &empty_idx,
                &mut em_prim,
            ),
            None
        );
        assert!(!em_prim.unsupported_reasons.is_empty());

        let mut em_set = SmtEmitter::new(34);
        assert_eq!(
            bridge_smt_values(
                "ls",
                "(Set (_ BitVec 64))",
                &TermType::set_of(bv64),
                &empty_idx,
                "rs",
                "(Set String)",
                &TermType::set_of(TermType::String),
                &empty_idx,
                &mut em_set,
            ),
            None
        );
        assert!(!em_set.unsupported_reasons.is_empty());

        // 4. Closed-record one-sided attributes (either side) call `note_unsupported`.
        let mut lhs_rec_idx = CedarScriptIndex::default();
        let mut rhs_rec_idx = CedarScriptIndex::default();
        lhs_rec_idx.record_types_by_sort.insert(
            "lhs_R0".into(),
            RecordTypeDeclInfo {
                smt_sort: "lhs_R0".into(),
                fields: vec![
                    ("a".into(), "String".into()),
                    ("extra".into(), "(Option String)".into()),
                ],
            },
        );
        rhs_rec_idx.record_types_by_sort.insert(
            "rhs_R0".into(),
            RecordTypeDeclInfo {
                smt_sort: "rhs_R0".into(),
                fields: vec![("a".into(), "String".into())],
            },
        );
        let rec_with_extra = TermType::Record {
            rty: Arc::new(BTreeMap::from([
                (SmolStr::new("a"), TermType::String),
                (SmolStr::new("extra"), TermType::option_of(TermType::String)),
            ])),
        };
        let rec_base = TermType::Record {
            rty: Arc::new(BTreeMap::from([(SmolStr::new("a"), TermType::String)])),
        };
        let mut em_rec_l = SmtEmitter::new(35);
        assert_eq!(
            bridge_smt_values(
                "lr",
                "lhs_R0",
                &rec_with_extra,
                &lhs_rec_idx,
                "rr",
                "rhs_R0",
                &rec_base,
                &rhs_rec_idx,
                &mut em_rec_l,
            ),
            None
        );
        assert!(!em_rec_l.unsupported_reasons.is_empty());

        let mut em_rec_r = SmtEmitter::new(36);
        assert_eq!(
            bridge_smt_values(
                "rr",
                "rhs_R0",
                &rec_base,
                &rhs_rec_idx,
                "lr",
                "lhs_R0",
                &rec_with_extra,
                &lhs_rec_idx,
                &mut em_rec_r,
            ),
            None
        );
        assert!(!em_rec_r.unsupported_reasons.is_empty());

        // 5. `bridge_anchored_path_pair` on optional vs required notes unsupported without forcing `(= lp true)`.
        let mut l_ap_idx = CedarScriptIndex::default();
        let mut r_ap_idx = CedarScriptIndex::default();
        l_ap_idx
            .vars
            .insert("l_pres".into(), ("lp_smt".into(), "Bool".into()));
        l_ap_idx
            .vars
            .insert("l_val".into(), ("lv_smt".into(), "String".into()));
        r_ap_idx
            .vars
            .insert("r_val".into(), ("rv_smt".into(), "String".into()));
        let lap = AnchoredPathVar {
            pres_var: Some("l_pres".into()),
            val_var: "l_val".into(),
            val_ty: TermType::String,
        };
        let rap = AnchoredPathVar {
            pres_var: None,
            val_var: "r_val".into(),
            val_ty: TermType::String,
        };
        let mut em_ap = SmtEmitter::new(37);
        bridge_anchored_path_pair(&lap, &l_ap_idx, &rap, &r_ap_idx, &mut em_ap, None);
        assert!(!em_ap.unsupported_reasons.is_empty());
        assert!(!em_ap.lines.iter().any(|l| l.contains("(= lp_smt true)")));
        assert!(
            em_ap
                .lines
                .iter()
                .any(|l| l == "(assert (=> lp_smt (= lv_smt rv_smt)))")
        );

        // 6. Identical base Cedar schemas emit zero `unsupported_reasons` even when `lhs` hoists
        //    synthetic `__temporal_` leaf attributes and `providers` while `rhs` is pure Cedar.
        let base_schema = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long } },
                };
            }
        "#;
        let prov = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Score": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(x) { x + 1 }" }
                    }
                }
            }"#,
        )
        .expect("prov");
        let svc_prov = ServiceSchema::builder()
            .providers(prov)
            .build()
            .expect("svc_prov");
        let svc_plain = ServiceSchema::defaults();
        let ps_base = PolicySchema::from_cedarschema_str(base_schema).expect("ps_base");
        let cfg = AnalysisConfig::default();
        let lhs_hoisted = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Score(context.input.amount) > 0 && temporal { formerly within 10m Demo::Action::"Transfer"::request{} } };
            "#,
            &svc_prov,
            &ps_base,
            &cfg,
        )
        .expect("lhs_hoisted");
        let rhs_plain = CompiledDogwoodBundle::from_source(
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#,
            &svc_plain,
            &ps_base,
            &cfg,
        )
        .expect("rhs_plain");
        let l_plan = build_cedar_anchor_plan(
            &lhs_hoisted,
            &lhs_hoisted.envs()[0],
            &BTreeSet::new(),
            &BTreeSet::new(),
            true,
        );
        let r_plan = build_cedar_anchor_plan(
            &rhs_plain,
            &rhs_plain.envs()[0],
            &BTreeSet::new(),
            &BTreeSet::new(),
            true,
        );
        let mut em_same = SmtEmitter::new(38);
        let br_l = dummy_bridge("lp_eid", "lr_eid");
        let br_r = dummy_bridge("rp_eid", "rr_eid");
        emit_dual_side_cedar_bridge(
            &lhs_hoisted.envs()[0],
            &l_plan,
            &empty_idx,
            &br_l,
            &rhs_plain.envs()[0],
            &r_plan,
            &empty_idx,
            &br_r,
            &BTreeSet::new(),
            &mut em_same,
        );
        assert!(
            em_same.unsupported_reasons.is_empty(),
            "same base schema with synthetic __temporal_/providers must emit zero unsupported: {:?}",
            em_same.unsupported_reasons
        );

        // 7. `emit_dual_side_cedar_bridge` flags requiredness, one-sided closed-record, and nested optionality diffs.
        for (tag, l_ctx, r_ctx) in [
            ("req", "{ note?: String }", "{ note: String }"),
            ("extra_lhs", "{ extra?: String }", "{}"),
            ("extra_rhs", "{}", "{ extra?: String }"),
            (
                "nested_opt",
                "{ meta?: { a: Long } }",
                "{ meta: { a?: Long } }",
            ),
        ] {
            let mk_b = |ctx: &str| {
                let s = format!(
                    r#"
                    namespace Demo {{
                        entity Agent;
                        entity Account;
                        action "Transfer" appliesTo {{
                            principal: [Agent],
                            resource: [Account],
                            context: {ctx},
                        }};
                    }}
                    "#
                );
                let ps = PolicySchema::from_cedarschema_str(&s).expect("schema");
                CompiledDogwoodBundle::from_source(
                    r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#,
                    &svc_plain,
                    &ps,
                    &cfg,
                )
                .expect("bundle")
            };
            let bl = mk_b(l_ctx);
            let br = mk_b(r_ctx);
            let pl = build_cedar_anchor_plan(
                &bl,
                &bl.envs()[0],
                &BTreeSet::new(),
                &BTreeSet::new(),
                true,
            );
            let pr = build_cedar_anchor_plan(
                &br,
                &br.envs()[0],
                &BTreeSet::new(),
                &BTreeSet::new(),
                true,
            );
            let mut em_diff = SmtEmitter::new(39);
            emit_dual_side_cedar_bridge(
                &bl.envs()[0],
                &pl,
                &empty_idx,
                &br_l,
                &br.envs()[0],
                &pr,
                &empty_idx,
                &br_r,
                &BTreeSet::new(),
                &mut em_diff,
            );
            assert!(
                !em_diff.unsupported_reasons.is_empty(),
                "case `{tag}` ({l_ctx} vs {r_ctx}) must call note_unsupported"
            );
        }
    }

    #[test]
    fn r2_a_resolve_entity_name_prefers_action_home_namespace() {
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let ev_src = r#"
            decision event <A>::request {
                pin role: Sub::Role = context.role,
            }
        "#;
        let svc = ServiceSchema::builder()
            .event_schema_str(ev_src)
            .build()
            .expect("svc");
        let cfg = AnalysisConfig::default();

        let lhs_ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo::Sub {
                entity Role;
            }
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { role: Demo::Sub::Role },
                };
            }
            "#,
        )
        .expect("lhs ps");
        let rhs_ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Sub {
                entity Role;
            }
            namespace Demo::Sub {
                entity Role;
            }
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { role: Demo::Sub::Role },
                };
            }
            "#,
        )
        .expect("rhs ps");
        let raw_only_ps = PolicySchema::from_cedarschema_str(
            r#"
            namespace Sub {
                entity Role;
            }
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { role: Sub::Role },
                };
            }
            "#,
        )
        .expect("raw_only ps");

        let lhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &lhs_ps, &cfg).expect("lhs");
        let rhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &rhs_ps, &cfg).expect("rhs");
        let raw_only =
            CompiledDogwoodBundle::from_source(pol_src, &svc, &raw_only_ps, &cfg).expect("raw");
        let ns = vec!["Demo".to_string(), "Action".to_string()];

        assert_eq!(
            resolve_entity_name("Sub::Role", &ns, rhs.augmented_schema().as_ref()),
            "Demo::Sub::Role"
        );
        assert_eq!(
            resolve_entity_name("Sub::Role", &ns, raw_only.augmented_schema().as_ref()),
            "Sub::Role"
        );

        let univ = EventUniverse::build(&[&lhs, &rhs], lhs.envs()[0].env());
        let role_path = vec!["role".to_string()];
        let expected = TemporalSort::Entity {
            allowed_types: vec!["Demo::Sub::Role".to_string()],
        };
        let req_sig = univ
            .find_sig(&ns, "Transfer", "request")
            .expect("Transfer::request");
        assert_eq!(req_sig.side_field_sorts[&0][&role_path], expected);
        assert_eq!(req_sig.side_field_sorts[&1][&role_path], expected);
    }

    #[test]
    fn r2_a_explicit_input_output_override_and_common_type_alias_divergence() {
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let cfg = AnalysisConfig::default();

        // 1. Explicit `input: { x: String }, output: { code: String }` without `...inputs(A)` must still
        //    be overridden by Cedar schema `context_attrs` (`conformance.rs:901-904`).
        let explicit_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    input: { x: String },
                    output: { code: String },
                }
                "#,
            )
            .build()
            .expect("explicit svc");
        let ps_long = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { x: Long }, output: { code: Long } },
                };
            }
            "#,
        )
        .expect("ps_long");
        let ps_str = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { x: String }, output: { code: String } },
                };
            }
            "#,
        )
        .expect("ps_str");
        let b_long =
            CompiledDogwoodBundle::from_source(pol_src, &explicit_svc, &ps_long, &cfg).expect("l");
        let b_str =
            CompiledDogwoodBundle::from_source(pol_src, &explicit_svc, &ps_str, &cfg).expect("s");
        let u_exp = EventUniverse::build(&[&b_long, &b_str], b_long.envs()[0].env());
        let in_x = vec!["input".to_string(), "x".to_string()];
        let out_code = vec!["output".to_string(), "code".to_string()];
        assert_eq!(
            u_exp.signatures[0].side_field_sorts[&0][&in_x],
            TemporalSort::Int
        );
        assert_eq!(
            u_exp.signatures[0].side_field_sorts[&1][&in_x],
            TemporalSort::String
        );
        assert_eq!(
            u_exp.signatures[0].side_field_sorts[&0][&out_code],
            TemporalSort::Int
        );
        assert_eq!(
            u_exp.signatures[0].side_field_sorts[&1][&out_code],
            TemporalSort::String
        );
        let cols_exp = u_exp.tracked_field_sort_collisions();
        assert!(cols_exp.iter().any(|(p, _)| p == &in_x));
        assert!(cols_exp.iter().any(|(p, _)| p == &out_code));

        // 2. Common-type alias divergence (`type Alias = Long` vs `String`, `Set<Long>` vs `Set<String>`).
        let default_svc = ServiceSchema::defaults();
        let ps_alias_long = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                type Alias = Long;
                type SetAlias = Set<Long>;
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { extra?: Alias, items?: SetAlias } },
                };
            }
            "#,
        )
        .expect("alias long");
        let ps_alias_str = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                type Alias = String;
                type SetAlias = Set<String>;
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { extra?: Alias, items?: SetAlias } },
                };
            }
            "#,
        )
        .expect("alias str");
        let ps_direct_long = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { extra?: Long, items?: Set<Long> } },
                };
            }
            "#,
        )
        .expect("direct long");

        let b_al = CompiledDogwoodBundle::from_source(pol_src, &default_svc, &ps_alias_long, &cfg)
            .expect("al");
        let b_as = CompiledDogwoodBundle::from_source(pol_src, &default_svc, &ps_alias_str, &cfg)
            .expect("as");
        let b_dl = CompiledDogwoodBundle::from_source(pol_src, &default_svc, &ps_direct_long, &cfg)
            .expect("dl");

        let extra_path = vec!["input".to_string(), "extra".to_string()];
        let items_path = vec!["input".to_string(), "items".to_string()];
        let u_alias_diff = EventUniverse::build(&[&b_al, &b_as], b_al.envs()[0].env());
        assert!(u_alias_diff.tracked_fields.contains_key(&extra_path));
        assert!(u_alias_diff.tracked_fields.contains_key(&items_path));
        assert!(
            u_alias_diff
                .tracked_field_sort_collisions()
                .iter()
                .any(|(p, _)| p == &extra_path)
        );
        let alias_req = u_alias_diff
            .find_sig(
                &["Demo".to_string(), "Action".to_string()],
                "Transfer",
                "request",
            )
            .expect("Transfer::request sig");
        assert!(alias_req.dynamic_any_fields.contains(&items_path));

        let mut em_alias = SmtEmitter::new(40);
        let br = dummy_bridge("p_eid", "r_eid");
        let _slot = declare_event_slot(
            &mut em_alias,
            &u_alias_diff,
            "cur",
            Some(&u_alias_diff.current_decision_sigs),
            true,
            &br,
            MirrorMode::Strict,
            "true",
        );
        assert!(!em_alias.unsupported_reasons.is_empty());

        // Equivalent resolved type (`type Alias = Long` vs direct `Long`) must not spuriously track.
        let u_alias_same = EventUniverse::build(&[&b_al, &b_dl], b_al.envs()[0].env());
        assert!(!u_alias_same.tracked_fields.contains_key(&extra_path));
        assert!(!u_alias_same.tracked_fields.contains_key(&items_path));
    }

    #[test]
    fn r2_a_shared_pin_missing_context_target_avoids_global_contradiction() {
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin x: Long = context.x,
                }
                "#,
            )
            .build()
            .expect("svc");
        let ps_empty = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {},
                };
            }
            "#,
        )
        .expect("ps_empty");
        let ps_with_x = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { x: Long },
                };
            }
            "#,
        )
        .expect("ps_with_x");
        let cfg = AnalysisConfig::default();
        let lhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &ps_empty, &cfg).expect("lhs");
        let rhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &ps_with_x, &cfg).expect("rhs");
        let univ = EventUniverse::build(&[&lhs, &rhs], lhs.envs()[0].env());

        let lhs_br = dummy_bridge("lp_eid", "lr_eid");
        let mut rhs_br = dummy_bridge("rp_eid", "rr_eid");
        rhs_br
            .ctx_vals
            .insert(vec!["x".into()], SymVal::present_int("rhs_ctx_x".into()));

        let x_path = vec!["x".to_string()];
        let mut em_strict = SmtEmitter::new(41);
        let cur = declare_event_slot(
            &mut em_strict,
            &univ,
            "t0_cur",
            Some(&univ.current_decision_sigs),
            true,
            &lhs_br,
            MirrorMode::Strict,
            "true",
        );
        let pres = &cur.fields[&x_path].pres_var;
        assert!(
            !em_strict
                .lines
                .iter()
                .any(|l| l == &format!("(assert {pres})")),
            "must not globally assert pin presence when primary side misses target: {:?}",
            em_strict.lines
        );
        assert!(
            !em_strict
                .lines
                .iter()
                .any(|l| l.contains(&format!("(not {pres})"))),
            "must not globally assert negated pin presence when primary side misses target: {:?}",
            em_strict.lines
        );
        assert!(!em_strict.unsupported_reasons.is_empty());

        let ok0 = side_event_ok(
            &cur,
            0,
            &univ,
            MirrorMode::Strict,
            Some(&lhs_br),
            &mut em_strict,
        );
        assert_eq!(ok0, "false");
        let before_ok1 = em_strict.lines.len();
        let ok1 = side_event_ok(
            &cur,
            1,
            &univ,
            MirrorMode::Strict,
            Some(&rhs_br),
            &mut em_strict,
        );
        assert_ne!(ok1, "false");
        assert!(
            em_strict.lines[before_ok1..]
                .iter()
                .any(|l| l.contains("rhs_ctx_x"))
        );

        let mut em_cur = SmtEmitter::new(42);
        let cur_m = declare_event_slot(
            &mut em_cur,
            &univ,
            "t0_cur",
            Some(&univ.current_decision_sigs),
            true,
            &lhs_br,
            MirrorMode::Current,
            "true",
        );
        assert!(em_cur.unsupported_reasons.is_empty());
        let ok0_c = side_event_ok(
            &cur_m,
            0,
            &univ,
            MirrorMode::Current,
            Some(&lhs_br),
            &mut em_cur,
        );
        assert_ne!(ok0_c, "false");
        let before_ok1_c = em_cur.lines.len();
        let ok1_c = side_event_ok(
            &cur_m,
            1,
            &univ,
            MirrorMode::Current,
            Some(&rhs_br),
            &mut em_cur,
        );
        assert_ne!(ok1_c, "false");
        assert!(
            em_cur.lines[before_ok1_c..]
                .iter()
                .any(|l| l.contains("rhs_ctx_x"))
        );
    }

    #[test]
    fn p0_5_provider_impl_identity_canonical_collision_free_and_external_tier() {
        let schema_src = r#"
            namespace P5 {
                entity Agent;
                entity Account;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { x: Long, y: Long } },
                };
            }
        "#;
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let cfg = AnalysisConfig::default();

        let prov_v1 = ProviderDeclarations::from_json(
            r#"{
                "entityTypes": {
                    "Risk::Level": {
                        "enum": ["low", "high"],
                        "annotations": { "doc": "v1 annotation" }
                    }
                },
                "availableProviders": {
                    "Risk::Check": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "entity", "entityType": "Risk::Level" },
                        "availableMethods": {
                            "tag": {
                                "argumentTypes": [{ "paramType": "integer" }],
                                "outputType": { "paramType": "bool" }
                            },
                            "unused_extra": {
                                "argumentTypes": [{ "paramType": "string" }],
                                "outputType": { "paramType": "integer" }
                            }
                        },
                        "implementation": {
                            "kind": "rhai",
                            "script": "fn evaluate(x) { \"low\" } fn tag(v, y) { y > 0 }"
                        }
                    }
                }
            }"#,
        )
        .expect("prov_v1");
        let prov_v2 = ProviderDeclarations::from_json(
            r#"{
                "entityTypes": {
                    "Risk::Level": {
                        "enum": ["low", "high"],
                        "annotations": { "doc": "v2 completely different annotation" }
                    }
                },
                "availableProviders": {
                    "Risk::Check": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "entity", "entityType": "Risk::Level" },
                        "availableMethods": {
                            "tag": {
                                "argumentTypes": [{ "paramType": "integer" }],
                                "outputType": { "paramType": "bool" }
                            }
                        },
                        "implementation": {
                            "kind": "rhai",
                            "script": "fn evaluate(x) { \"low\" } fn tag(v, y) { y > 0 }"
                        }
                    }
                }
            }"#,
        )
        .expect("prov_v2");
        let svc_v1 = ServiceSchema::builder()
            .providers(prov_v1)
            .build()
            .expect("svc_v1");
        let svc_v2 = ServiceSchema::builder()
            .providers(prov_v2)
            .build()
            .expect("svc_v2");
        let src = r#"
            permit(principal is P5::Agent, action == P5::Action::"Go", resource is P5::Account)
            when { Risk::Check(context.input.x).tag(context.input.y) };
        "#;
        let b1 = CompiledDogwoodBundle::from_source(src, &svc_v1, &pol, &cfg).expect("b1");
        let b2 = CompiledDogwoodBundle::from_source(src, &svc_v2, &pol, &cfg).expect("b2");
        let mut pf1 = b1.lowered().provider_fields().next().expect("pf1").clone();
        let mut pf2 = b2.lowered().provider_fields().next().expect("pf2").clone();
        if let Some(d1) = pf1.declaration.as_mut() {
            d1.implementation = Some(Implementation::Rhai {
                script: Some("fn evaluate(x) { \"low\" } fn tag(v, y) { y > 0 }".to_string()),
                script_file: Some("v1/p.rhai".to_string()),
            });
        }
        if let Some(d2) = pf2.declaration.as_mut() {
            d2.implementation = Some(Implementation::Rhai {
                script: Some("fn evaluate(x) { \"low\" } fn tag(v, y) { y > 0 }".to_string()),
                script_file: Some("v2/p.rhai".to_string()),
            });
        }
        assert_eq!(
            provider_impl_identity(&pf1),
            provider_impl_identity(&pf2),
            "identical Rhai script bodies with different script_file, annotations, and uncalled methods must share identity"
        );

        // Changing script body must break equality.
        let mut pf_diff_body = pf2.clone();
        if let Some(d) = pf_diff_body.declaration.as_mut() {
            d.implementation = Some(Implementation::Rhai {
                script: Some("fn evaluate(x) { \"high\" } fn tag(v, y) { y > 0 }".to_string()),
                script_file: Some("v1/p.rhai".to_string()),
            });
        }
        assert_ne!(
            provider_impl_identity(&pf1),
            provider_impl_identity(&pf_diff_body)
        );

        // Collision resistance: shifting an arg from primary call to chained method (even undeclared).
        let mut shift_a = pf1.clone();
        shift_a.declaration = None;
        let mut shift_b = shift_a.clone();
        let moved_arg = shift_b.methods[0].args.remove(0);
        shift_b.invocation.args.push(moved_arg);
        assert_ne!(
            provider_impl_identity(&shift_a),
            provider_impl_identity(&shift_b),
            "P::Check(x).tag(y) and P::Check(x, y).tag() must never collide"
        );

        // Collision resistance: single method `"a.b"` vs chained `["a", "b"]`.
        let mut dot_single = shift_a.clone();
        dot_single.methods[0].name = "a.b".to_string();
        dot_single.methods[0].args.clear();
        let mut dot_chain = dot_single.clone();
        let mut m2 = dot_single.methods[0].clone();
        dot_chain.methods[0].name = "a".to_string();
        m2.name = "b".to_string();
        dot_chain.methods.push(m2);
        assert_ne!(
            provider_impl_identity(&dot_single),
            provider_impl_identity(&dot_chain)
        );

        // External host `ProviderResolver` (`implementation: None`) reports `ContractOverApprox`.
        let prov_ext = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Ext::Gate": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "bool" }
                    }
                }
            }"#,
        )
        .expect("prov_ext");
        let svc_ext = ServiceSchema::builder()
            .providers(prov_ext)
            .build()
            .expect("svc_ext");
        let b_ext = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is P5::Agent, action == P5::Action::"Go", resource is P5::Account)
            when { Ext::Gate(context.input.x) };
            "#,
            &svc_ext,
            &pol,
            &cfg,
        )
        .expect("b_ext");
        assert_eq!(
            bundle_env_provider_tier(&b_ext, &b_ext.envs()[0], &cfg),
            ProviderModelTier::ContractOverApprox
        );
    }

    #[test]
    fn p0_11_rhai_expr_may_error_flags_non_literal_str_method() {
        use crate::encoder::rhai_compiler::{RhaiStrMethod, compile_rhai_fn};
        let empty = BTreeSet::new();
        let RhaiCompileOutcome::Compiled(var_len) = compile_rhai_fn(
            "P",
            "fn evaluate(s) { s.len() >= 0 }",
            "evaluate",
            &[RhaiTy::String],
            &RhaiTy::Bool,
        ) else {
            panic!("expected var_len to compile");
        };
        assert_eq!(
            rhai_expr_may_error_with_unit_vars(&var_len.body, &empty),
            (false, false)
        );

        let lit_len = RhaiExpr::StrMethod {
            base: Box::new(RhaiExpr::StrLit("abc".to_string())),
            method: RhaiStrMethod::Len,
            arg: None,
            ty: RhaiTy::Int,
        };
        assert_eq!(
            rhai_expr_may_error_with_unit_vars(&lit_len, &empty),
            (false, false)
        );
    }

    #[test]
    fn p0_9_dual_derived_entity_manager_active_bridge_and_p4_6_eid() {
        use crate::sexpr::UufDeclInfo;

        let schema_src = r#"
            namespace Org {
                entity Employee = {
                    active: Bool,
                    manager: Employee,
                };
                action "Approve" appliesTo {
                    principal: [Employee],
                    resource: [Employee],
                };
            }
        "#;
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("org schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let src = r#"
            permit(principal is Org::Employee, action == Org::Action::"Approve", resource is Org::Employee)
            when { principal.manager.active };
        "#;
        let bl = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg).expect("bl");
        let br = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg).expect("br");
        let pl =
            build_cedar_anchor_plan(&bl, &bl.envs()[0], &BTreeSet::new(), &BTreeSet::new(), true);
        let pr =
            build_cedar_anchor_plan(&br, &br.envs()[0], &BTreeSet::new(), &BTreeSet::new(), true);

        let mut l_idx = CedarScriptIndex::default();
        l_idx.entity_types_by_sort.insert(
            "E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Org::Employee".into(),
                smt_sort: "E0".into(),
                enum_members: None,
            },
        );
        l_idx.record_types_by_sort.insert(
            "R0".into(),
            RecordTypeDeclInfo {
                smt_sort: "R0".into(),
                fields: vec![
                    ("active".into(), "Bool".into()),
                    ("manager".into(), "E0".into()),
                ],
            },
        );
        l_idx
            .vars
            .insert(pl.principal_var.clone(), ("lp".into(), "E0".into()));
        l_idx
            .vars
            .insert(pl.resource_var.clone(), ("lr".into(), "E0".into()));
        let lp_attrs_id = pl
            .principal_attrs_var
            .as_ref()
            .expect("principal_attrs_var")
            .0
            .clone();
        l_idx
            .vars
            .insert(lp_attrs_id, ("lp_attrs".into(), "R0".into()));
        l_idx.uufs_by_id.insert(
            "attrs[Org::Employee]".into(),
            UufDeclInfo {
                cedar_id: "attrs[Org::Employee]".into(),
                smt_name: "uuf_attrs_emp".into(),
                arg_sort: "E0".into(),
                ret_sort: "R0".into(),
            },
        );

        let mut r_idx = CedarScriptIndex::default();
        r_idx.entity_types_by_sort.insert(
            "rhs_E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Org::Employee".into(),
                smt_sort: "rhs_E0".into(),
                enum_members: None,
            },
        );
        r_idx.record_types_by_sort.insert(
            "rhs_R0".into(),
            RecordTypeDeclInfo {
                smt_sort: "rhs_R0".into(),
                fields: vec![
                    ("active".into(), "Bool".into()),
                    ("manager".into(), "rhs_E0".into()),
                ],
            },
        );
        r_idx
            .vars
            .insert(pr.principal_var.clone(), ("rp".into(), "rhs_E0".into()));
        r_idx
            .vars
            .insert(pr.resource_var.clone(), ("rr".into(), "rhs_E0".into()));
        let rp_attrs_id = pr
            .principal_attrs_var
            .as_ref()
            .expect("rhs principal_attrs_var")
            .0
            .clone();
        r_idx
            .vars
            .insert(rp_attrs_id, ("rp_attrs".into(), "rhs_R0".into()));
        r_idx.uufs_by_id.insert(
            "attrs[Org::Employee]".into(),
            UufDeclInfo {
                cedar_id: "attrs[Org::Employee]".into(),
                smt_name: "rhs_uuf_attrs_emp".into(),
                arg_sort: "rhs_E0".into(),
                ret_sort: "rhs_R0".into(),
            },
        );

        let mut em = SmtEmitter::new(74);
        let l_br = CedarBridge {
            principal: SymVal::present_entity(smt_str("Org::Employee"), "(E0_eid lp)".into()),
            resource: SymVal::present_entity(smt_str("Org::Employee"), "(E0_eid lr)".into()),
            ..dummy_bridge("lp", "lr")
        };
        let r_br = CedarBridge {
            principal: SymVal::present_entity(smt_str("Org::Employee"), "(rhs_E0_eid rp)".into()),
            resource: SymVal::present_entity(smt_str("Org::Employee"), "(rhs_E0_eid rr)".into()),
            ..dummy_bridge("rp", "rr")
        };
        emit_dual_side_cedar_bridge(
            &bl.envs()[0],
            &pl,
            &l_idx,
            &l_br,
            &br.envs()[0],
            &pr,
            &r_idx,
            &r_br,
            &BTreeSet::new(),
            &mut em,
        );
        assert!(
            em.unsupported_reasons.is_empty(),
            "unexpected unsupported reasons: {:?}",
            em.unsupported_reasons
        );
        assert!(
            em.lines.iter().any(|l| {
                l.contains("(R0_a0 (uuf_attrs_emp (R0_a1 lp_attrs)))")
                    && l.contains("(rhs_R0_a0 (rhs_uuf_attrs_emp (rhs_R0_a1 rp_attrs)))")
            }),
            "derived entity `principal.manager.active` must be bridged across sides; lines={:?}",
            em.lines
        );

        // P4-6: narrowed `entity_eid_smt` rejects codepoints > U+2FFFF.
        let mut bad_idx = CedarScriptIndex::default();
        bad_idx.entity_types_by_sort.insert(
            "E0".into(),
            EntityTypeDeclInfo {
                cedar_type: "Org::Bad".into(),
                smt_sort: "E0".into(),
                enum_members: Some(vec!["\u{30000}".into()]),
            },
        );
        assert_eq!(entity_eid_smt("x", "E0", &bad_idx), None);
    }
}
