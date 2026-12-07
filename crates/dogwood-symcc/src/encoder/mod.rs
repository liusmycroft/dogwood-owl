pub mod bapa_distinct;
pub mod clock_monitor;
pub mod parikh;
pub mod rhai_compiler;
pub mod tier01;
pub mod tier2;
pub mod tier3;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock};

use cedar_policy::RequestEnv;
use cedar_policy_core::validator::types::{Attributes, Type as ValType};
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::temporal_ast::{AggExprKind, Condition, ConditionKind, Term as TemporalTerm};
use dogwood_language::{
    Arg as ProviderArg, EventFieldType, EventPin, EventPinRoot, EventSignature, ProviderField,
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

    pub fn bridged_int_of_bv(&self, bv_expr: &str) -> Option<&str> {
        self.bv_to_int.get(bv_expr).map(String::as_str)
    }

    pub fn bridged_bv_of_int(&self, int_var: &str) -> Option<&str> {
        self.int_to_bv.get(int_var).map(String::as_str)
    }

    /// 将已发出的 `(= iv (sbv_to_int bv))` 桥接断言切换为逻辑等价的 `(= bv ((_ int2bv 64) iv))`
    /// （二者在 `[i64::MIN, i64::MAX]` 上为精确补码双射），专用于纯 Rhai 静态编译入参，
    /// 以匹配 `int2bv` 输出桥接并避免 `cvc5 1.4.2` 混合 `sbv_to_int` 与条件算术时超时。
    pub fn prefer_int2bv_bridge(&mut self, int_var: &str) {
        let Some(bv_expr) = self.int_to_bv.get(int_var).cloned() else {
            return;
        };
        let old_line = format!("(assert (= {int_var} (sbv_to_int {bv_expr})))");
        let new_line = format!("(assert (= {bv_expr} ((_ int2bv 64) {int_var})))");
        for line in &mut self.lines {
            if *line == old_line {
                *line = new_line.clone();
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

        let mut signatures = Vec::new();
        for (id, key) in sig_keys.into_iter().enumerate() {
            let mut fields: BTreeMap<Vec<String>, (TemporalSort, bool)> = BTreeMap::new();
            let mut is_decision = false;
            let mut side_valid = Vec::with_capacity(bundles.len());
            let mut side_pins = Vec::with_capacity(bundles.len());
            let mut dynamic_any_fields: BTreeSet<Vec<String>> = BTreeSet::new();
            let mut side_required_fields: BTreeMap<usize, BTreeSet<Vec<String>>> = BTreeMap::new();
            let mut side_field_sorts: BTreeMap<usize, BTreeMap<Vec<String>, TemporalSort>> =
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
                        let (sort, is_dynamic_any) = field_type_to_sort(f.field_type(), &key.0, vs);
                        if is_dynamic_any {
                            dynamic_any_fields.insert(path.clone());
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

fn resolve_entity_name(
    raw: &str,
    action_ns: &[String],
    vs: &cedar_policy_core::validator::ValidatorSchema,
) -> String {
    if vs.entity_types().any(|e| e.name().to_string() == raw) {
        return raw.to_string();
    }
    // 动作命名空间形如 ["Demo", "Action"]，去掉末段 Action 后拼接相对实体名。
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

/// 按路径从动作上下文 Schema 中查找精确的 Cedar `ValType`（用于补齐 Set/Record/扩展类型默认 logged 字段）。
pub(crate) fn lookup_action_context_valtype<'a>(
    vs: &'a cedar_policy_core::validator::ValidatorSchema,
    ns: &[String],
    action: &str,
    path: &[String],
) -> Option<&'a ValType> {
    let mut attrs = find_action_context_attrs(vs, ns, action)?;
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
        if prefix.is_empty() && skip_top.contains(k.as_str()) {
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

pub fn entity_eid_smt(smt_expr: &str, sort: &str, index: &CedarScriptIndex) -> String {
    if let Some(info) = index.entity_types_by_sort.get(sort)
        && let Some(members) = &info.enum_members
    {
        let mut acc = smt_str(members.last().map(String::as_str).unwrap_or(""));
        for (i, m) in members.iter().enumerate().rev().skip(1) {
            let ctor = format!("{sort}_m{i}");
            acc = format!("(ite (= {smt_expr} {ctor}) {} {acc})", smt_str(m));
        }
        return acc;
    }
    format!("({sort}_eid {smt_expr})")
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
    em.assert(format!("(= {iv} (sbv_to_int {bv_expr}))"));
    em.record_bv_int_bridge(bv_expr, &iv);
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
    if let (Some(lc), Some(rc)) = (
        lhs_bridge.context_smt.as_deref(),
        rhs_bridge.context_smt.as_deref(),
    ) {
        em.record_shared_event_contexts(lc, rc);
    }
    if let Some(peq) = sym_dom_eq_checked(&lhs_bridge.principal, &rhs_bridge.principal) {
        em.assert(peq);
    }
    if let Some(req) = sym_dom_eq_checked(&lhs_bridge.resource, &rhs_bridge.resource) {
        em.assert(req);
    }

    // 收集各实体类型的候选跨块句柄对 `(lhs_smt, rhs_smt)`（含字面实体、枚举成员与作用域实体）。
    let mut candidates_by_ty: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut push_cand = |ety: &str, l: String, r: String| {
        let entry = candidates_by_ty.entry(ety.to_string()).or_default();
        let pair = (l, r);
        if !entry.contains(&pair) {
            entry.push(pair);
        }
    };
    if lhs_plan.principal_ty == rhs_plan.principal_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.principal_var),
            rhs_idx.var_smt(&rhs_plan.principal_var),
        )
    {
        push_cand(&lhs_plan.principal_ty, ls.to_string(), rs.to_string());
    }
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.resource_var),
            rhs_idx.var_smt(&rhs_plan.resource_var),
        )
    {
        push_cand(&lhs_plan.resource_ty, ls.to_string(), rs.to_string());
    }
    for (ety, eid) in literal_entities {
        if let (Some(ls), Some(rs)) = (
            entity_literal_smt(ety, eid, lhs_idx),
            entity_literal_smt(ety, eid, rhs_idx),
        ) {
            push_cand(ety, ls, rs);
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
                }
            }
        }
    }

    // 对齐共享的非提升 context 叶路径与 scope 路径（直接递归桥接 Cedar SMT 值，覆盖 Record/Option/Set/Ext）。
    for path in &lhs_plan.base_context_leaf_paths {
        if let (Some(lap), Some(rap)) = (
            lhs_plan.context_paths.get(path),
            rhs_plan.context_paths.get(path),
        ) {
            bridge_anchored_path_pair(lap, lhs_idx, rap, rhs_idx, &candidates_by_ty, em);
        }
    }
    for (path, lap) in &lhs_plan.scope_paths {
        if let Some(rap) = rhs_plan.scope_paths.get(path) {
            bridge_anchored_path_pair(lap, lhs_idx, rap, rhs_idx, &candidates_by_ty, em);
        }
    }

    // 对齐 principal、resource 与全部策略字面实体的祖先集合和完整属性记录。
    if lhs_plan.principal_ty == rhs_plan.principal_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.principal_var),
            rhs_idx.var_smt(&rhs_plan.principal_var),
        )
    {
        bridge_entity_ancestors_for_pair(
            ls,
            rs,
            &lhs_plan.principal_ty,
            lhs_idx,
            rhs_idx,
            &candidates_by_ty,
            em,
        );
    }
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.resource_var),
            rhs_idx.var_smt(&rhs_plan.resource_var),
        )
    {
        bridge_entity_ancestors_for_pair(
            ls,
            rs,
            &lhs_plan.resource_ty,
            lhs_idx,
            rhs_idx,
            &candidates_by_ty,
            em,
        );
    }
    bridge_entity_attrs_var_pair(
        lhs_plan.principal_attrs_var.as_ref(),
        lhs_idx,
        rhs_plan.principal_attrs_var.as_ref(),
        rhs_idx,
        &candidates_by_ty,
        em,
    );
    bridge_entity_attrs_var_pair(
        lhs_plan.resource_attrs_var.as_ref(),
        lhs_idx,
        rhs_plan.resource_attrs_var.as_ref(),
        rhs_idx,
        &candidates_by_ty,
        em,
    );

    for (ety, eid) in literal_entities {
        let (Some(ls), Some(rs)) = (
            entity_literal_smt(ety, eid, lhs_idx),
            entity_literal_smt(ety, eid, rhs_idx),
        ) else {
            continue;
        };
        bridge_entity_ancestors_for_pair(&ls, &rs, ety, lhs_idx, rhs_idx, &candidates_by_ty, em);
        let attrs_key = format!("attrs[{ety}]");
        if let (Some(lu), Some(ru)) = (
            lhs_idx.uufs_by_id.get(&attrs_key),
            rhs_idx.uufs_by_id.get(&attrs_key),
        ) && let (Some(lty), Some(rty)) = (
            lookup_entity_attrs_term_type(lhs_env, ety),
            lookup_entity_attrs_term_type(rhs_env, ety),
        ) {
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
                &candidates_by_ty,
            ) {
                em.assert(eq);
            }
        }
    }
}

/// 跨不同请求块桥接同一实体存储（仅对齐字面实体、枚举成员及同名主体/资源的祖先与属性，不强制主体或资源相等）。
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
    let mut candidates_by_ty: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    let mut push_cand = |ety: &str, l: String, r: String| {
        let entry = candidates_by_ty.entry(ety.to_string()).or_default();
        let pair = (l, r);
        if !entry.contains(&pair) {
            entry.push(pair);
        }
    };
    for (ety, eid) in literal_entities {
        if let (Some(ls), Some(rs)) = (
            entity_literal_smt(ety, eid, lhs_idx),
            entity_literal_smt(ety, eid, rhs_idx),
        ) {
            push_cand(ety, ls, rs);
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
                }
            }
        }
    }

    for (ety, eid) in literal_entities {
        let (Some(ls), Some(rs)) = (
            entity_literal_smt(ety, eid, lhs_idx),
            entity_literal_smt(ety, eid, rhs_idx),
        ) else {
            continue;
        };
        bridge_entity_ancestors_for_pair(&ls, &rs, ety, lhs_idx, rhs_idx, &candidates_by_ty, em);
        let attrs_key = format!("attrs[{ety}]");
        if let (Some(lu), Some(ru)) = (
            lhs_idx.uufs_by_id.get(&attrs_key),
            rhs_idx.uufs_by_id.get(&attrs_key),
        ) && let (Some(lty), Some(rty)) = (
            lookup_entity_attrs_term_type(lhs_env, ety),
            lookup_entity_attrs_term_type(rhs_env, ety),
        ) {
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
                &candidates_by_ty,
            ) {
                em.assert(eq);
            }
        }
    }

    // 若两块的主体或资源取到相同实体 UID，强制其祖先集合与属性一致。
    if lhs_plan.principal_ty == rhs_plan.principal_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.principal_var),
            rhs_idx.var_smt(&rhs_plan.principal_var),
        )
    {
        let same_p = sym_dom_eq(&lhs_bridge.principal, &rhs_bridge.principal);
        let mut eqs = collect_entity_ancestors_eqs(
            ls,
            rs,
            &lhs_plan.principal_ty,
            lhs_idx,
            rhs_idx,
            &candidates_by_ty,
        );
        if let Some(eq) = collect_entity_attrs_var_eq(
            lhs_plan.principal_attrs_var.as_ref(),
            lhs_idx,
            rhs_plan.principal_attrs_var.as_ref(),
            rhs_idx,
            &candidates_by_ty,
        ) {
            eqs.push(eq);
        }
        if !eqs.is_empty() {
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            em.assert(format!("(=> {same_p} {})", smt_and_many(&refs)));
        }
    }
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.resource_var),
            rhs_idx.var_smt(&rhs_plan.resource_var),
        )
    {
        let same_r = sym_dom_eq(&lhs_bridge.resource, &rhs_bridge.resource);
        let mut eqs = collect_entity_ancestors_eqs(
            ls,
            rs,
            &lhs_plan.resource_ty,
            lhs_idx,
            rhs_idx,
            &candidates_by_ty,
        );
        if let Some(eq) = collect_entity_attrs_var_eq(
            lhs_plan.resource_attrs_var.as_ref(),
            lhs_idx,
            rhs_plan.resource_attrs_var.as_ref(),
            rhs_idx,
            &candidates_by_ty,
        ) {
            eqs.push(eq);
        }
        if !eqs.is_empty() {
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            em.assert(format!("(=> {same_r} {})", smt_and_many(&refs)));
        }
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

fn bridge_anchored_path_pair(
    lap: &AnchoredPathVar,
    lhs_idx: &CedarScriptIndex,
    rap: &AnchoredPathVar,
    rhs_idx: &CedarScriptIndex,
    candidates_by_ty: &BTreeMap<String, Vec<(String, String)>>,
    em: &mut SmtEmitter,
) {
    let (Some((ls, lsort)), Some((rs, rsort))) =
        (lhs_idx.var_smt(&lap.val_var), rhs_idx.var_smt(&rap.val_var))
    else {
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
    if lp != "true" || rp != "true" {
        em.assert(format!("(= {lp} {rp})"));
    }
    if let Some(val_eq) = bridge_smt_values(
        ls,
        lsort,
        &lap.val_ty,
        lhs_idx,
        rs,
        rsort,
        &rap.val_ty,
        rhs_idx,
        candidates_by_ty,
    ) {
        if lp == "true" {
            em.assert(val_eq);
        } else {
            em.assert(format!("(=> {lp} {val_eq})"));
        }
    }
    if lsort == rsort
        && lap.val_ty == rap.val_ty
        && let (Some(li), Some(ri)) = (em.bridged_int_of_bv(ls), em.bridged_int_of_bv(rs))
    {
        let ieq = format!("(= {li} {ri})");
        if lp == "true" {
            em.assert(ieq);
        } else {
            em.assert(format!("(=> {lp} {ieq})"));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_entity_ancestors_eqs(
    l_smt: &str,
    r_smt: &str,
    ety: &str,
    lhs_idx: &CedarScriptIndex,
    rhs_idx: &CedarScriptIndex,
    candidates_by_ty: &BTreeMap<String, Vec<(String, String)>>,
) -> Vec<String> {
    let mut eqs = Vec::new();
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
        let l_set = format!("({} {l_smt})", l_uuf.smt_name);
        let r_set = format!("({} {r_smt})", r_uuf.smt_name);
        if l_uuf.ret_sort == r_uuf.ret_sort {
            eqs.push(format!("(= {l_set} {r_set})"));
        } else {
            let l_empty = format!("(= {l_set} (as set.empty {}))", l_uuf.ret_sort);
            let r_empty = format!("(= {r_set} (as set.empty {}))", r_uuf.ret_sort);
            eqs.push(format!("(= {l_empty} {r_empty})"));
            if let Some(cands) = candidates_by_ty.get(anc_ety) {
                for (cl, cr) in cands {
                    eqs.push(format!(
                        "(= (set.member {cl} {l_set}) (set.member {cr} {r_set}))"
                    ));
                }
            }
        }
    }
    eqs
}

#[allow(clippy::too_many_arguments)]
fn bridge_entity_ancestors_for_pair(
    l_smt: &str,
    r_smt: &str,
    ety: &str,
    lhs_idx: &CedarScriptIndex,
    rhs_idx: &CedarScriptIndex,
    candidates_by_ty: &BTreeMap<String, Vec<(String, String)>>,
    em: &mut SmtEmitter,
) {
    for eq in collect_entity_ancestors_eqs(l_smt, r_smt, ety, lhs_idx, rhs_idx, candidates_by_ty) {
        em.assert(eq);
    }
}

fn collect_entity_attrs_var_eq(
    lhs_attr: Option<&(String, TermType)>,
    lhs_idx: &CedarScriptIndex,
    rhs_attr: Option<&(String, TermType)>,
    rhs_idx: &CedarScriptIndex,
    candidates_by_ty: &BTreeMap<String, Vec<(String, String)>>,
) -> Option<String> {
    let (Some((l_var, l_ty)), Some((r_var, r_ty))) = (lhs_attr, rhs_attr) else {
        return None;
    };
    let (Some((l_smt, l_sort)), Some((r_smt, r_sort))) =
        (lhs_idx.var_smt(l_var), rhs_idx.var_smt(r_var))
    else {
        return None;
    };
    bridge_smt_values(
        l_smt,
        l_sort,
        l_ty,
        lhs_idx,
        r_smt,
        r_sort,
        r_ty,
        rhs_idx,
        candidates_by_ty,
    )
}

fn bridge_entity_attrs_var_pair(
    lhs_attr: Option<&(String, TermType)>,
    lhs_idx: &CedarScriptIndex,
    rhs_attr: Option<&(String, TermType)>,
    rhs_idx: &CedarScriptIndex,
    candidates_by_ty: &BTreeMap<String, Vec<(String, String)>>,
    em: &mut SmtEmitter,
) {
    if let Some(eq) =
        collect_entity_attrs_var_eq(lhs_attr, lhs_idx, rhs_attr, rhs_idx, candidates_by_ty)
    {
        em.assert(eq);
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
    candidates_by_ty: &BTreeMap<String, Vec<(String, String)>>,
) -> Option<String> {
    if l_sort == r_sort && l_ty == r_ty {
        return Some(format!("(= {l_expr} {r_expr})"));
    }
    match (l_ty, r_ty) {
        (TermType::Option { ty: lt }, TermType::Option { ty: rt }) => {
            let l_inner_sort = unwrap_option_sort(l_sort)?;
            let r_inner_sort = unwrap_option_sort(r_sort)?;
            let l_is = format!("((_ is some) {l_expr})");
            let r_is = format!("((_ is some) {r_expr})");
            let pres_eq = format!("(= {l_is} {r_is})");
            let inner = bridge_smt_values(
                &format!("(val {l_expr})"),
                l_inner_sort,
                lt,
                lhs_idx,
                &format!("(val {r_expr})"),
                r_inner_sort,
                rt,
                rhs_idx,
                candidates_by_ty,
            );
            match inner {
                Some(eq) => Some(smt_and_many(&[&pres_eq, &format!("(=> {l_is} {eq})")])),
                None => Some(pres_eq),
            }
        }
        (TermType::Entity { ety: le }, TermType::Entity { ety: re }) if le == re => {
            let l_eid = entity_eid_smt_checked(l_expr, l_sort, lhs_idx)?;
            let r_eid = entity_eid_smt_checked(r_expr, r_sort, rhs_idx)?;
            Some(format!("(= {l_eid} {r_eid})"))
        }
        (TermType::Record { rty: l_rty }, TermType::Record { rty: r_rty }) => {
            let l_rec = lhs_idx.record_types_by_sort.get(l_sort)?;
            let r_rec = rhs_idx.record_types_by_sort.get(r_sort)?;
            if l_rec.fields.len() != l_rty.len() || r_rec.fields.len() != r_rty.len() {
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
                if let Some(sub) = bridge_smt_values(
                    &l_sel,
                    lfsort,
                    lfty,
                    lhs_idx,
                    &r_sel,
                    rfsort,
                    rfty,
                    rhs_idx,
                    candidates_by_ty,
                ) {
                    eqs.push(sub);
                }
            }
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            Some(smt_and_many(&refs))
        }
        (TermType::Set { ty: lt }, TermType::Set { ty: rt }) if lt == rt => {
            if let TermType::Entity { ety } = lt.as_ref() {
                let mut eqs = vec![format!(
                    "(= (= {l_expr} (as set.empty {l_sort})) (= {r_expr} (as set.empty {r_sort})))"
                )];
                if let Some(cands) = candidates_by_ty.get(&ety.to_string()) {
                    for (cl, cr) in cands {
                        eqs.push(format!(
                            "(= (set.member {cl} {l_expr}) (set.member {cr} {r_expr}))"
                        ));
                    }
                }
                let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                Some(smt_and_many(&refs))
            } else {
                None
            }
        }
        _ => None,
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
    for pf in fields {
        if let Some(out_ty) = prov_rty.and_then(|pr| pr.get(pf.id.as_str())) {
            matched += 1;
            if !config.tier2.compile_pure_rhai {
                return ProviderModelTier::UninterpretedCongruence;
            }
            let compile_outcome = cached_compile_provider_field(pf);
            let RhaiCompileOutcome::Compiled(compiled) = compile_outcome.as_ref() else {
                return ProviderModelTier::UninterpretedCongruence;
            };
            if !rhai_scalar_ret_matches_term_type(&compiled.ret_ty, out_ty) {
                return ProviderModelTier::UninterpretedCongruence;
            }
            let all_args: Vec<&ProviderArg> = pf
                .invocation
                .args
                .iter()
                .chain(pf.methods.iter().flat_map(|m| m.args.iter()))
                .collect();
            if all_args.len() != compiled.params.len() {
                return ProviderModelTier::UninterpretedCongruence;
            }
            if !all_args
                .iter()
                .zip(compiled.params.iter())
                .all(|(arg, (_, pty))| provider_arg_matches_rhai_ty(arg, pty, symenv))
            {
                return ProviderModelTier::UninterpretedCongruence;
            }
        } else if !provider_field_is_statically_infallible_for_env(pf, None, symenv, config) {
            // `dogwood-language` 在每个决策事件上无条件执行全部已声明 Provider（`api.rs:1840-1859`），
            // 即使该动作上下文不含 `context.providers`；未能静态证明无错时须保守标为 `UninterpretedCongruence`。
            return ProviderModelTier::UninterpretedCongruence;
        }
    }

    if matched == 0 {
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
        (SymPayload::Int { smt: ix, .. }, SymPayload::Int { smt: iy, .. }) => {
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

fn provider_impl_identity(pf: &ProviderField) -> String {
    let methods: Vec<&str> = pf.methods.iter().map(|m| m.name.as_str()).collect();
    let decl_sig = pf
        .declaration
        .as_ref()
        .map(|d| {
            let method_sigs: Vec<String> = pf
                .methods
                .iter()
                .map(|mc| match d.methods.get(&mc.name) {
                    Some(md) => format!(
                        "{}({:?}|{:?}->{:?})",
                        mc.name, md.input_type, md.argument_types, md.output_type
                    ),
                    None => format!("{}(undeclared)", mc.name),
                })
                .collect();
            format!(
                "args={:?}|out={:?}|msigs=[{}]|impl={:?}",
                d.argument_types,
                d.output_type,
                method_sigs.join(","),
                d.implementation
            )
        })
        .unwrap_or_else(|| "undeclared".to_string());
    format!(
        "{}|{}|{decl_sig}|enums={:?}|enames={:?}",
        pf.invocation.key(),
        methods.join("."),
        pf.entity_types,
        pf.entity_type_names
    )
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

fn is_symmetric_pin(pin: &EventPin) -> bool {
    match pin.root() {
        EventPinRoot::Context => true,
        EventPinRoot::Scope => matches!(
            pin.target_path(),
            [r] if r == "principal" || r == "resource"
        ),
    }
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

    // 施加各签名的字段声明/必填/实体类型收窄约束。
    for sig in &universe.signatures {
        let is_sig = slot.matches_sig(sig.id);
        if is_sig == "false" {
            continue;
        }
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
            for pin in shared_pins {
                if let Some(fv) = slot.fields.get(pin.field_path()) {
                    emit_guarded(em, fv.pres_var.clone());
                    if primary_side_valid
                        && is_symmetric_pin(pin)
                        && bound_mirrors.insert(pin.field_path().to_vec())
                    {
                        let target = current_bridge.resolve_pin_target(pin);
                        emit_guarded(em, mirror_eq_expr(&fv.as_sym_val(), &target, mirror));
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
                            conds.push(mirror_eq_expr(&fv.as_sym_val(), &target, mirror));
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
                    if !globally_mirrored
                        && side_declares_field(sig, side_idx, &field_path)
                        && !side_has_any_pin_for(sig, side_idx, &field_path)
                        && let Some(fv) = slot.fields.get(&field_path)
                    {
                        conds.push(mirror_eq_expr(&fv.as_sym_val(), scope_val, mirror));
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
}
