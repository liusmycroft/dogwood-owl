pub mod tier01;
pub mod tier2;
pub mod tier3;

use std::collections::{BTreeMap, BTreeSet};

use cedar_policy::RequestEnv;
use cedar_policy_core::validator::types::{Attributes, Type as ValType};
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::temporal_ast::{
    AggExprKind, Condition, ConditionKind, Term as TemporalTerm,
};
use dogwood_language::{
    Arg as ProviderArg, EventFieldType, EventPin, EventPinRoot, EventSignature, ProviderField,
};
use smol_str::SmolStr;

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle};
use crate::config::{EngineMode, MirrorMode};
use crate::sexpr::{CedarScriptIndex, encode_smt_string, entity_literal_smt};
use crate::solver::{DOGWOOD_ANCHOR_PREFIX, DOGWOOD_EXT_PREFIX};
use crate::witness::{ProviderArgPath, normalize_provider_arg_path};

pub const I64_MIN_STR: &str = "(- 9223372036854775808)";
pub const I64_MAX_STR: &str = "9223372036854775807";

/// 时序编码器内部使用的强类型标量 sort。
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TemporalSort {
    Bool,
    Int,
    Decimal,
    String,
    /// 实体值由 `(ty: String, eid: String)` 构成；若已知允许类型集合，记录于 `allowed_types`。
    Entity { allowed_types: Vec<String> },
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
    format!("(ite (< {expr} {I64_MIN_STR}) {I64_MIN_STR} (ite (> {expr} {I64_MAX_STR}) {I64_MAX_STR} {expr}))")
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
    let frac: i128 = frac_str.parse::<i128>().ok()? * scale;
    let total = if neg {
        whole * 10_000 - frac
    } else {
        whole * 10_000 + frac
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
        | (SymPayload::String(x), SymPayload::String(y)) => {
            Some(if x == y {
                "true".to_string()
            } else {
                format!("(= {x} {y})")
            })
        }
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
        (
            SymPayload::Entity { ty: t1, eid: e1 },
            SymPayload::Entity { ty: t2, eid: e2 },
        ) => {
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
            let both_abs = smt_and_many(&[
                &format!("(not {})", x.pres),
                &format!("(not {})", y.pres),
            ]);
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
}

impl SmtEmitter {
    pub fn new(frame_id: u64) -> Self {
        Self {
            frame_id,
            lines: Vec::new(),
            value_queries: Vec::new(),
            unsupported_reasons: Vec::new(),
            next_id: 0,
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
    /// 各字段路径 -> `(TemporalSort, required_in_action_schema)`。
    pub fields: BTreeMap<Vec<String>, (TemporalSort, bool)>,
    /// 该签名在左侧（index 0）与右侧（index 1，若双侧）是否合法、以及对应 pin 列表。
    pub side_valid: Vec<bool>,
    pub side_pins: Vec<Vec<EventPin>>,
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
    /// 各侧实体枚举类型名 -> 合法枚举值列表。
    pub enum_entities: BTreeMap<String, Vec<String>>,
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

        for b in bundles {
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
            let vs = b.augmented_schema().as_ref();
            for ve in vs.entity_types() {
                if let cedar_policy_core::validator::ValidatorEntityTypeKind::Enum(choices) =
                    &ve.kind
                {
                    enum_entities.insert(
                        ve.name().to_string(),
                        choices
                            .iter()
                            .map(|c| AsRef::<str>::as_ref(c).to_string())
                            .collect(),
                    );
                }
            }
        }

        let mut signatures = Vec::new();
        for (id, key) in sig_keys.into_iter().enumerate() {
            let mut fields: BTreeMap<Vec<String>, (TemporalSort, bool)> = BTreeMap::new();
            let mut is_decision = false;
            let mut side_valid = Vec::with_capacity(bundles.len());
            let mut side_pins = Vec::with_capacity(bundles.len());

            for (s_idx, b) in bundles.iter().enumerate() {
                if let Some(sig) = side_sigs[s_idx].get(&key) {
                    side_valid.push(true);
                    is_decision |= sig.is_decision();
                    let pins: Vec<EventPin> = sig.pins().cloned().collect();
                    side_pins.push(pins);
                    let vs = b.augmented_schema().as_ref();
                    let action_ctx = find_action_context_attrs(vs, &key.0, &key.1);
                    for f in sig.fields() {
                        let path = f.path().to_vec();
                        let sort = field_type_to_sort(f.field_type(), &key.0, vs);
                        let req = matches!(path.first().map(String::as_str), Some("input" | "output"))
                            && action_ctx.is_some_and(|a| is_path_required(a, &path));
                        fields
                            .entry(path)
                            .and_modify(|(_, r)| *r |= req)
                            .or_insert((sort, req));
                    }
                } else {
                    side_valid.push(false);
                    side_pins.push(Vec::new());
                }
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
            if sig.fields.contains_key(&vec!["callerPrincipal".to_string()]) {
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
) -> TemporalSort {
    match ft {
        EventFieldType::EntityTypes(types) => {
            let resolved = types
                .iter()
                .map(|t| resolve_entity_name(t, ns, vs))
                .collect();
            TemporalSort::Entity {
                allowed_types: resolved,
            }
        }
        EventFieldType::Cedar(text) => {
            let t = text.trim();
            match t {
                "Bool" | "Boolean" => TemporalSort::Bool,
                "Long" => TemporalSort::Int,
                "decimal" => TemporalSort::Decimal,
                "String" => TemporalSort::String,
                other => {
                    let resolved = resolve_entity_name(other, ns, vs);
                    if vs.entity_types().any(|e| e.name().to_string() == resolved) {
                        TemporalSort::Entity {
                            allowed_types: vec![resolved],
                        }
                    } else {
                        TemporalSort::String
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
        let ns_match = parts.len() == ns.len()
            && parts.iter().zip(ns.iter()).all(|(a, b)| *a == b.as_str());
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
    plan.principal_var = add_term_anchor(&mut plan.asserts, "principal", symenv.request.principal.clone());
    plan.resource_var = add_term_anchor(&mut plan.asserts, "resource", symenv.request.resource.clone());
    plan.context_var = add_term_anchor(&mut plan.asserts, "context", symenv.request.context.clone());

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
            let anchor_id = add_term_anchor(
                &mut plan.asserts,
                &format!("leaf_{}", leaf.id),
                get_t,
            );
            plan.leaf_vars.insert(leaf.id.clone(), anchor_id);
        }
    }

    // 5. 锚定所有在当前 RequestEnv 上下文中存在的 Provider 槽 `context.providers.<id>`。
    if let Some(rty) = &ctx_fields
        && let Some(prov_ty) = rty.get("providers")
        && let TermType::Record { rty: prov_rty } = prov_ty
    {
        let prov_rec =
            term_factory::record_get(symenv.request.context.clone(), &SmolStr::new_static("providers"));
        for pf in bundle.lowered().provider_fields() {
            if let Some(ft) = prov_rty.get(pf.id.as_str()) {
                let get_p = term_factory::record_get(prov_rec.clone(), &SmolStr::new(&pf.id));
                let anchor_id = add_term_anchor(
                    &mut plan.asserts,
                    &format!("prov_{}", pf.id),
                    get_p,
                );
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
    if include_all_base_context
        && let Some(rty) = &ctx_fields
    {
        let mut base_leaves = Vec::new();
        collect_record_leaf_paths(rty, &hoisted_names, &mut Vec::new(), &mut base_leaves);
        for p in &base_leaves {
            ctx_paths.insert(p.clone());
        }
        plan.base_context_leaf_paths = base_leaves;
    }

    for (idx, path) in ctx_paths.into_iter().enumerate() {
        if let Some(anchored) =
            anchor_record_path(&mut plan.asserts, symenv, symenv.request.context.clone(), &path, &format!("ctx_{idx}"))
        {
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
        if let Some(anchored) =
            anchor_record_path(&mut plan.asserts, symenv, attrs_term, tail, &format!("scope_{idx}"))
        {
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
    pub ctx_vals: BTreeMap<Vec<String>, SymVal>,
    pub scope_vals: BTreeMap<Vec<String>, SymVal>,
}

impl CedarBridge {
    /// 基于捕获的 `CedarScriptIndex` 与 `CedarAnchorPlan` 构造桥接表，
    /// 并为 Cedar `(_ BitVec 64)` 锚生成高效双向 `int_to_bv` 整数桥接常量。
    pub fn build(
        plan: &CedarAnchorPlan,
        index: &CedarScriptIndex,
        em: &mut SmtEmitter,
    ) -> Self {
        let mut bv_cache: BTreeMap<String, String> = BTreeMap::new();
        let principal = resolve_entity_anchor(&plan.principal_var, &plan.principal_ty, index);
        let resource = resolve_entity_anchor(&plan.resource_var, &plan.resource_ty, index);

        let mut leaf_smt = BTreeMap::new();
        for (leaf_id, anchor_id) in &plan.leaf_vars {
            if let Some((smt_name, _)) = index.var_smt(anchor_id) {
                leaf_smt.insert(leaf_id.clone(), smt_name.to_string());
            }
        }

        let mut provider_smt = BTreeMap::new();
        for (pid, (anchor_id, ty)) in &plan.provider_vars {
            if let Some((smt_name, _)) = index.var_smt(anchor_id) {
                provider_smt.insert(pid.clone(), (smt_name.to_string(), ty.clone()));
            }
        }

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
            ctx_vals,
            scope_vals,
        }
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

fn resolve_entity_anchor(anchor_id: &str, cedar_ty: &str, index: &CedarScriptIndex) -> SymVal {
    let Some((smt_name, sort)) = index.var_smt(anchor_id) else {
        return SymVal::absent();
    };
    let eid_expr = entity_eid_smt(smt_name, sort, index);
    SymVal::present_entity(smt_str(cedar_ty), eid_expr)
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
        TermType::Entity { ety } => SymVal {
            pres,
            payload: SymPayload::Entity {
                ty: smt_str(&ety.to_string()),
                eid: entity_eid_smt(val_smt, val_sort, index),
            },
        },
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
            resolve_cedar_term_to_symval(&inner_smt, inner_sort, ty, inner_pres, index, em, bv_cache)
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
            let mut fields = BTreeMap::new();
            for (idx, (fname, fsort)) in rec_info.fields.iter().enumerate() {
                let Some(fty) = rty.get(fname.as_str()) else {
                    continue;
                };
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
                fields.insert(fname.clone(), fval);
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
    em.assert(sym_dom_eq(&lhs_bridge.principal, &rhs_bridge.principal));
    em.assert(sym_dom_eq(&lhs_bridge.resource, &rhs_bridge.resource));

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
            ls, rs, &lhs_plan.principal_ty, lhs_idx, rhs_idx, &candidates_by_ty, em,
        );
    }
    if lhs_plan.resource_ty == rhs_plan.resource_ty
        && let (Some((ls, _)), Some((rs, _))) = (
            lhs_idx.var_smt(&lhs_plan.resource_var),
            rhs_idx.var_smt(&rhs_plan.resource_var),
        )
    {
        bridge_entity_ancestors_for_pair(
            ls, rs, &lhs_plan.resource_ty, lhs_idx, rhs_idx, &candidates_by_ty, em,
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
        bridge_entity_ancestors_for_pair(
            &ls, &rs, ety, lhs_idx, rhs_idx, &candidates_by_ty, em,
        );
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
                &l_expr, &lu.ret_sort, &lty, lhs_idx,
                &r_expr, &ru.ret_sort, &rty, rhs_idx,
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
        bridge_entity_ancestors_for_pair(
            &ls, &rs, ety, lhs_idx, rhs_idx, &candidates_by_ty, em,
        );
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
                &l_expr, &lu.ret_sort, &lty, lhs_idx,
                &r_expr, &ru.ret_sort, &rty, rhs_idx,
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
            ls, rs, &lhs_plan.principal_ty, lhs_idx, rhs_idx, &candidates_by_ty,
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
            ls, rs, &lhs_plan.resource_ty, lhs_idx, rhs_idx, &candidates_by_ty,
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
        ls, lsort, &lap.val_ty, lhs_idx,
        rs, rsort, &rap.val_ty, rhs_idx,
        candidates_by_ty,
    ) {
        if lp == "true" {
            em.assert(val_eq);
        } else {
            em.assert(format!("(=> {lp} {val_eq})"));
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
        let Some(anc_ety) = uuf_id.strip_prefix(&prefix).and_then(|s| s.strip_suffix(']')) else {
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
        l_smt, l_sort, l_ty, lhs_idx,
        r_smt, r_sort, r_ty, rhs_idx,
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
    if let Some(eq) = collect_entity_attrs_var_eq(
        lhs_attr, lhs_idx, rhs_attr, rhs_idx, candidates_by_ty,
    ) {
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
                &format!("(val {l_expr})"), l_inner_sort, lt, lhs_idx,
                &format!("(val {r_expr})"), r_inner_sort, rt, rhs_idx,
                candidates_by_ty,
            );
            match inner {
                Some(eq) => Some(smt_and_many(&[&pres_eq, &format!("(=> {l_is} {eq})")])),
                None => Some(pres_eq),
            }
        }
        (TermType::Entity { ety: le }, TermType::Entity { ety: re }) if le == re => {
            let l_eid = entity_eid_smt(l_expr, l_sort, lhs_idx);
            let r_eid = entity_eid_smt(r_expr, r_sort, rhs_idx);
            Some(format!("(= {l_eid} {r_eid})"))
        }
        (TermType::Record { rty: l_rty }, TermType::Record { rty: r_rty }) => {
            let l_rec = lhs_idx.record_types_by_sort.get(l_sort)?;
            let r_rec = rhs_idx.record_types_by_sort.get(r_sort)?;
            let mut eqs = Vec::new();
            for (li, (lname, lfsort)) in l_rec.fields.iter().enumerate() {
                let Some(ri) = r_rec.fields.iter().position(|(rn, _)| rn == lname) else {
                    continue;
                };
                let (Some(lfty), Some(rfty)) = (l_rty.get(lname.as_str()), r_rty.get(lname.as_str()))
                else {
                    continue;
                };
                let rfsort = &r_rec.fields[ri].1;
                let l_sel = format!("({l_sort}_a{li} {l_expr})");
                let r_sel = format!("({r_sort}_a{ri} {r_expr})");
                if let Some(sub) = bridge_smt_values(
                    &l_sel, lfsort, lfty, lhs_idx,
                    &r_sel, rfsort, rfty, rhs_idx,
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

/// 决策 1A：对所有相同实现身份 $I_j$ 的外部 Rhai `Provider` 施加 EUF 同余公理与返回类型约束。
pub fn emit_provider_euf_congruence(
    sides: &[(&CompiledDogwoodBundle, &CedarBridge, &CedarScriptIndex)],
    em: &mut SmtEmitter,
) {
    struct ProvEntry<'a> {
        identity: String,
        args: Vec<SymVal>,
        out_smt: String,
        out_ty: TermType,
        index: &'a CedarScriptIndex,
    }

    let mut entries: Vec<ProvEntry<'_>> = Vec::new();
    for &(bundle, bridge, index) in sides {
        for pf in bundle.lowered().provider_fields() {
            let Some((out_smt, out_ty)) = bridge.provider_smt.get(&pf.id) else {
                continue;
            };
            let identity = provider_impl_identity(pf);
            let mut args = Vec::new();
            for a in &pf.invocation.args {
                args.push(resolve_provider_arg_sym(a, bridge));
            }
            for m in &pf.methods {
                for a in &m.args {
                    args.push(resolve_provider_arg_sym(a, bridge));
                }
            }
            entries.push(ProvEntry {
                identity,
                args,
                out_smt: out_smt.clone(),
                out_ty: out_ty.clone(),
                index,
            });
        }
    }

    // 对每一对同实现身份且同参数个数的 Provider 调用，施加 Ackermann 同余公理。
    for i in 0..entries.len() {
        for j in (i + 1)..entries.len() {
            let a = &entries[i];
            let b = &entries[j];
            if a.identity != b.identity || a.args.len() != b.args.len() {
                continue;
            }
            if a.out_ty != b.out_ty {
                continue;
            }
            let arg_eqs: Vec<String> = a
                .args
                .iter()
                .zip(b.args.iter())
                .map(|(x, y)| sym_opt_dom_eq(Some(x), Some(y)))
                .collect();
            let refs: Vec<&str> = arg_eqs.iter().map(String::as_str).collect();
            let prem = smt_and_many(&refs);
            if let Some(concl) = smt_term_eq_across_indices(
                &a.out_smt, &a.out_ty, a.index, &b.out_smt, &b.out_ty, b.index,
            ) {
                em.assert(format!("(=> {prem} {concl})"));
            }
        }
    }
}

fn provider_impl_identity(pf: &ProviderField) -> String {
    let methods: Vec<&str> = pf.methods.iter().map(|m| m.name.as_str()).collect();
    let impl_dbg = pf
        .declaration
        .as_ref()
        .map(|d| format!("{:?}", d.implementation))
        .unwrap_or_else(|| "undeclared".to_string());
    format!("{}|{}|{impl_dbg}", pf.invocation.key(), methods.join("."))
}

fn resolve_provider_arg_sym(arg: &ProviderArg, bridge: &CedarBridge) -> SymVal {
    match arg {
        ProviderArg::Bool(b) => SymVal::present_bool(b.to_string()),
        ProviderArg::Integer(n) => SymVal::present_int(smt_int(*n)),
        ProviderArg::String(s) => SymVal::present_string(smt_str(s)),
        ProviderArg::Decimal(d) => parse_decimal_scaled(d)
            .map(|v| SymVal::present_decimal(smt_int(v)))
            .unwrap_or_else(SymVal::absent),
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
                if !v.is_statically_absent() {
                    v
                } else if let Some(k) = fallback_top_key {
                    bridge.resolve_context_path(&[k])
                } else {
                    SymVal::absent()
                }
            }
        },
        ProviderArg::Set(_) => SymVal::absent(),
    }
}

fn smt_term_eq_across_indices(
    a_smt: &str,
    a_ty: &TermType,
    a_idx: &CedarScriptIndex,
    b_smt: &str,
    b_ty: &TermType,
    b_idx: &CedarScriptIndex,
) -> Option<String> {
    if a_ty != b_ty {
        return None;
    }
    match a_ty {
        TermType::Bool | TermType::String | TermType::Bitvec { .. } | TermType::Ext { .. } => {
            Some(format!("(= {a_smt} {b_smt})"))
        }
        TermType::Entity { ety } => {
            let ety_name = ety.to_string();
            let a_sort = a_idx.entity_sort_by_name.get(&ety_name)?;
            let b_sort = b_idx.entity_sort_by_name.get(&ety_name)?;
            if a_sort == b_sort {
                Some(format!("(= {a_smt} {b_smt})"))
            } else {
                let ae = entity_eid_smt(a_smt, a_sort, a_idx);
                let be = entity_eid_smt(b_smt, b_sort, b_idx);
                Some(format!("(= {ae} {be})"))
            }
        }
        TermType::Record { rty } => {
            // 若两个索引指向同一块（同 sort），直接相等；否则逐字段等式。
            if std::ptr::eq(a_idx, b_idx) {
                return Some(format!("(= {a_smt} {b_smt})"));
            }
            let a_rec = find_record_sort_for_fields(a_idx, rty)?;
            let b_rec = find_record_sort_for_fields(b_idx, rty)?;
            let mut eqs = Vec::new();
            for (i, (fname, fty)) in rty.iter().enumerate() {
                let la = format!("({a_rec}_a{i} {a_smt})");
                let rb = format!("({b_rec}_a{i} {b_smt})");
                let _ = fname;
                if let Some(sub) = smt_term_eq_across_indices(&la, fty, a_idx, &rb, fty, b_idx) {
                    eqs.push(sub);
                }
            }
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            Some(smt_and_many(&refs))
        }
        _ => Some(format!("(= {a_smt} {b_smt})")),
    }
}

fn find_record_sort_for_fields(
    idx: &CedarScriptIndex,
    rty: &BTreeMap<SmolStr, TermType>,
) -> Option<String> {
    let keys: Vec<&str> = rty.keys().map(SmolStr::as_str).collect();
    for (sort, info) in &idx.record_types_by_sort {
        let info_keys: Vec<&str> = info.fields.iter().map(|(k, _)| k.as_str()).collect();
        if info_keys == keys {
            return Some(sort.clone());
        }
    }
    None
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
                    if !members.is_empty() {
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
            match sig.fields.get(path) {
                None => {
                    let prem = smt_and_many(&[active_cond, &is_sig]);
                    em.assert(format!("(=> {prem} (not {}))", fv.pres_var));
                }
                Some((sig_sort, required)) => {
                    if *required {
                        let prem = smt_and_many(&[active_cond, &is_sig]);
                        em.assert(format!("(=> {prem} {})", fv.pres_var));
                    }
                    if let (
                        TemporalSort::Entity { allowed_types },
                        Some(ty_var),
                    ) = (sig_sort, &fv.ty_var)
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
            let mut bound_mirrors: BTreeSet<Vec<String>> = BTreeSet::new();
            let shared_pins: Vec<&EventPin> = if sig.side_pins.len() <= 1 {
                sig.side_pins.first().map(|v| v.iter().collect()).unwrap_or_default()
            } else {
                sig.side_pins[0]
                    .iter()
                    .filter(|p| {
                        sig.side_pins[1..].iter().all(|other| {
                            other.iter().any(|q| {
                                q.field_path() == p.field_path()
                                    && q.root() == p.root()
                                    && q.target_path() == p.target_path()
                            })
                        })
                    })
                    .collect()
            };
            for pin in shared_pins {
                if let Some(fv) = slot.fields.get(pin.field_path()) {
                    emit_guarded(em, fv.pres_var.clone());
                    if is_symmetric_pin(pin) && bound_mirrors.insert(pin.field_path().to_vec()) {
                        let target = current_bridge.resolve_pin_target(pin);
                        emit_guarded(em, mirror_eq_expr(&fv.as_sym_val(), &target, mirror));
                    }
                }
            }
            let cp = vec!["callerPrincipal".to_string()];
            if sig.fields.contains_key(&cp) && !bound_mirrors.contains(&cp)
                && let Some(fv) = slot.fields.get(&cp)
            {
                emit_guarded(
                    em,
                    mirror_eq_expr(&fv.as_sym_val(), &current_bridge.principal, mirror),
                );
            }
            let cr = vec!["callerResource".to_string()];
            if sig.fields.contains_key(&cr) && !bound_mirrors.contains(&cr)
                && let Some(fv) = slot.fields.get(&cr)
            {
                emit_guarded(
                    em,
                    mirror_eq_expr(&fv.as_sym_val(), &current_bridge.resource, mirror),
                );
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
        if mirror != MirrorMode::Unchecked
            && let Some(pins) = sig.side_pins.get(side_idx)
        {
            for pin in pins {
                if let Some(fv) = slot.fields.get(pin.field_path()) {
                    conds.push(fv.pres_var.clone());
                    if let Some(bridge) = current_bridge
                        && is_symmetric_pin(pin)
                    {
                        let target = bridge.resolve_pin_target(pin);
                        conds.push(mirror_eq_expr(&fv.as_sym_val(), &target, mirror));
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
