use std::collections::{BTreeMap, BTreeSet};

use cedar_policy_core::validator::types::{Attributes, Type as ValType};
use cedar_policy_core::validator::{ValidatorEntityTypeKind, ValidatorSchema};

use crate::config::{Error, Result};
use crate::solver::RESERVED_SMT_SYMBOLS;

/// SMT-LIB2 S-表达式节点。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    Symbol(String),
    StringLit(String),
    List(Vec<SExpr>),
}

impl SExpr {
    pub fn as_symbol(&self) -> Option<&str> {
        match self {
            Self::Symbol(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[SExpr]> {
        match self {
            Self::List(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    /// 序列化回合法的 SMT-LIB2 文本。
    pub fn render(&self) -> String {
        match self {
            Self::Symbol(s) => s.clone(),
            Self::StringLit(s) => format!("\"{}\"", encode_smt_string(s)),
            Self::List(items) => {
                let inner: Vec<String> = items.iter().map(Self::render).collect();
                format!("({})", inner.join(" "))
            }
        }
    }
}

/// Maximum Unicode scalar value supported by SMT-LIB 2.6/2.7 (`cvc5 1.4.2`) strings (Planes 0–2).
pub const SMT_LIB_MAX_CODE_POINT: u32 = 0x2_FFFF;

/// Returns `true` iff `cp` is a non-surrogate Unicode scalar value within SMT-LIB's `0x0..=0x2FFFF`
/// string alphabet.
const fn is_valid_smt_unicode_scalar(cp: u32) -> bool {
    cp <= SMT_LIB_MAX_CODE_POINT && (cp < 0xD800 || cp > 0xDFFF)
}

/// Returns `true` iff `s` contains any Unicode scalar value above `0x2FFFF` that SMT-LIB 2.6/2.7
/// (`cvc5 1.4.2`) cannot represent via `\u{...}`.
pub fn has_unsupported_smt_unicode(s: &str) -> bool {
    s.chars().any(|c| !is_valid_smt_unicode_scalar(c as u32))
}

/// Fallibly encodes a Rust string into SMT-LIB 2.6/2.7 string literal content (without outer
/// quotes), returning `None` if any character lies outside `0x0..=0x2FFFF` or is a surrogate.
pub fn try_encode_smt_string(s: &str) -> Option<String> {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let cp = ch as u32;
        if ch == '"' {
            out.push_str("\"\"");
        } else if ch == '\\' {
            out.push_str("\\u{5c}");
        } else if (0x20..=0x7e).contains(&cp) {
            out.push(ch);
        } else if is_valid_smt_unicode_scalar(cp) {
            out.push_str(&format!("\\u{{{cp:x}}}"));
        } else {
            return None;
        }
    }
    Some(out)
}

/// 将 Rust 字符串编码为 SMT-LIB2 2.6/2.7 字符串字面量内容（不含外层引号）。
///
/// 仅 `0x0..=0x2FFFF` 内的非代理 Unicode 标量值（BMP/SMP/SIP）受 `cvc5 1.4.2` 支持；
/// 需严格拒绝超范围码点的调用方应先检查 [`has_unsupported_smt_unicode`] 或调用
/// [`try_encode_smt_string`]。
pub fn encode_smt_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let cp = ch as u32;
        if ch == '"' {
            out.push_str("\"\"");
        } else if ch == '\\' {
            out.push_str("\\u{5c}");
        } else if (0x20..=0x7e).contains(&cp) {
            out.push(ch);
        } else if is_valid_smt_unicode_scalar(cp) {
            out.push_str(&format!("\\u{{{cp:x}}}"));
        } else {
            // SMT-LIB 2.6 has no escape above 0x2FFFF (`cvc5` reads `\u{30000}` as 9 ASCII chars);
            // emit U+FFFD so the encoded literal remains a single valid SMT Unicode character.
            out.push_str("\\u{fffd}");
        }
    }
    out
}

/// 解码 SMT-LIB2 2.6/2.7 字符串字面量内容（处理 `""` 与 `0x0..=0x2FFFF` 非代理 `\u{...}` / `\uXXXX`）。
pub fn decode_smt_string(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(raw.len());
    let mut i = 0;
    let as_hex = |b: u8| -> Option<u32> {
        match b {
            b'0'..=b'9' => Some(u32::from(b - b'0')),
            b'a'..=b'f' => Some(u32::from(b - b'a' + 10)),
            b'A'..=b'F' => Some(u32::from(b - b'A' + 10)),
            _ => None,
        }
    };
    while i < bytes.len() {
        if bytes[i] == b'"' {
            out.push('"');
            i += if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                2
            } else {
                1
            };
            continue;
        }
        if bytes[i] == b'\\' && i + 1 < bytes.len() && bytes[i + 1] == b'u' {
            if i + 2 < bytes.len() && bytes[i + 2] == b'{' {
                let mut j = i + 3;
                let mut v = 0u32;
                let mut ok = true;
                // SMT-LIB 2.6/2.7 allows 1 to 5 hex digits in `\u{...}` (0x0..=0x2FFFF).
                while j < bytes.len() && bytes[j] != b'}' && j < i + 8 {
                    if let Some(d) = as_hex(bytes[j]) {
                        v = (v << 4) | d;
                        j += 1;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok
                    && j > i + 3
                    && j < bytes.len()
                    && bytes[j] == b'}'
                    && is_valid_smt_unicode_scalar(v)
                    && let Some(ch) = char::from_u32(v)
                {
                    out.push(ch);
                    i = j + 1;
                    continue;
                }
            } else if i + 5 < bytes.len()
                && let (Some(d1), Some(d2), Some(d3), Some(d4)) = (
                    as_hex(bytes[i + 2]),
                    as_hex(bytes[i + 3]),
                    as_hex(bytes[i + 4]),
                    as_hex(bytes[i + 5]),
                )
            {
                let v = (d1 << 12) | (d2 << 8) | (d3 << 4) | d4;
                if is_valid_smt_unicode_scalar(v)
                    && let Some(ch) = char::from_u32(v)
                {
                    out.push(ch);
                    i += 6;
                    continue;
                }
            }
        }
        let ch = raw[i..].chars().next().unwrap_or('\0');
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// 顶层 SMT 条目：附带紧邻的前置注释（Cedar `Encoder` 用注释标记变量与 UUF 身份）。
#[derive(Debug, Clone)]
pub struct TopLevelItem {
    pub comment: Option<String>,
    pub expr: SExpr,
}

/// 解析完整的 SMT-LIB2 文本为顶层条目列表。
pub fn parse_smt_items(src: &str) -> Result<Vec<TopLevelItem>> {
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut items = Vec::new();
    let mut pending_comment: Option<String> = None;

    while i < bytes.len() {
        skip_ws(bytes, &mut i);
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b';' {
            let start = i + 1;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            let text = src[start..i].trim().to_string();
            pending_comment = Some(text);
            continue;
        }
        let expr = parse_one_sexpr(src, &mut i)?;
        items.push(TopLevelItem {
            comment: pending_comment.take(),
            expr,
        });
    }
    Ok(items)
}

/// 解析单个 S-表达式。
pub fn parse_single_sexpr(src: &str) -> Result<SExpr> {
    let mut i = 0;
    skip_ws_and_comments(src.as_bytes(), &mut i);
    parse_one_sexpr(src, &mut i)
}

fn skip_ws(bytes: &[u8], i: &mut usize) {
    while *i < bytes.len() && bytes[*i].is_ascii_whitespace() {
        *i += 1;
    }
}

fn skip_ws_and_comments(bytes: &[u8], i: &mut usize) {
    loop {
        skip_ws(bytes, i);
        if *i < bytes.len() && bytes[*i] == b';' {
            while *i < bytes.len() && bytes[*i] != b'\n' {
                *i += 1;
            }
        } else {
            break;
        }
    }
}

fn parse_one_sexpr(src: &str, i: &mut usize) -> Result<SExpr> {
    let bytes = src.as_bytes();
    skip_ws_and_comments(bytes, i);
    if *i >= bytes.len() {
        return Err(Error::Serialization("SMT S-表达式意外结束".into()));
    }
    match bytes[*i] {
        b'(' => {
            *i += 1;
            let mut list = Vec::new();
            loop {
                skip_ws_and_comments(bytes, i);
                if *i >= bytes.len() {
                    return Err(Error::Serialization("SMT S-表达式缺少右括号".into()));
                }
                if bytes[*i] == b')' {
                    *i += 1;
                    return Ok(SExpr::List(list));
                }
                list.push(parse_one_sexpr(src, i)?);
            }
        }
        b'"' => {
            *i += 1;
            let start = *i;
            while *i < bytes.len() {
                if bytes[*i] == b'"' {
                    if *i + 1 < bytes.len() && bytes[*i + 1] == b'"' {
                        *i += 2;
                        continue;
                    }
                    let raw = &src[start..*i];
                    *i += 1;
                    return Ok(SExpr::StringLit(decode_smt_string(raw)));
                }
                *i += 1;
            }
            Err(Error::Serialization("SMT 字符串字面量未闭合".into()))
        }
        b'|' => {
            let start = *i;
            *i += 1;
            while *i < bytes.len() && bytes[*i] != b'|' {
                *i += 1;
            }
            if *i >= bytes.len() {
                return Err(Error::Serialization("SMT 引号符号未闭合".into()));
            }
            *i += 1;
            Ok(SExpr::Symbol(src[start..*i].to_string()))
        }
        b')' => Err(Error::Serialization("SMT S-表达式存在多余右括号".into())),
        _ => {
            let start = *i;
            while *i < bytes.len()
                && !bytes[*i].is_ascii_whitespace()
                && !matches!(bytes[*i], b'(' | b')' | b';')
            {
                *i += 1;
            }
            Ok(SExpr::Symbol(src[start..*i].to_string()))
        }
    }
}

/// 单个 Cedar 实体类型的 SMT 声明元数据。
#[derive(Debug, Clone)]
pub struct EntityTypeDeclInfo {
    pub cedar_type: String,
    pub smt_sort: String,
    /// `None` 表示常规实体（含 `{smt_sort}_eid` 选择器）；`Some` 表示枚举实体成员列表。
    pub enum_members: Option<Vec<String>>,
}

/// 单个 Cedar 记录类型的 SMT 声明元数据。
#[derive(Debug, Clone)]
pub struct RecordTypeDeclInfo {
    pub smt_sort: String,
    pub fields: Vec<(String, String)>,
}

/// 单个 Cedar 未解释一元函数（`attrs[E]` / `ancs[E, A]` 等）的 SMT 声明元数据。
#[derive(Debug, Clone)]
pub struct UufDeclInfo {
    pub cedar_id: String,
    pub smt_name: String,
    pub arg_sort: String,
    pub ret_sort: String,
}

/// 从 Cedar `Encoder` 产出的 SMT-LIB2 脚本中提取的完整符号索引。
#[derive(Debug, Clone, Default)]
pub struct CedarScriptIndex {
    /// Cedar `TermVar.id`（例如 `"principal"`, `"dw_anchor_leaf___temporal_0"`）-> `(smt_const, smt_sort)`。
    pub vars: BTreeMap<String, (String, String)>,
    /// SMT 实体 sort（例如 `"E0"`）-> 实体声明信息。
    pub entity_types_by_sort: BTreeMap<String, EntityTypeDeclInfo>,
    /// Cedar 实体类型名（例如 `"Demo::Agent"`）-> SMT 实体 sort。
    pub entity_sort_by_name: BTreeMap<String, String>,
    /// SMT 记录 sort（例如 `"R0"`）-> 字段名与字段 sort 列表（按声明顺序）。
    pub record_types_by_sort: BTreeMap<String, RecordTypeDeclInfo>,
    /// Cedar UUF id（例如 `"attrs[Demo::Agent]"`, `"ancs[Demo::Agent, Demo::Group]"`）-> UUF 元数据。
    pub uufs_by_id: BTreeMap<String, UufDeclInfo>,
    /// SMT 函数名（例如 `"f0"`）-> Cedar UUF id。
    pub uuf_id_by_smt: BTreeMap<String, String>,
    /// 本块已声明的内置保留 datatype（例如 `Option`, `Decimal`）。
    pub declared_builtins: BTreeSet<String>,
    /// 原始记录 datatype 注释花括号内文本（供 `apply_validator_schema` 还原含 `", "` 的属性名）。
    pub(crate) raw_record_comments: BTreeMap<String, String>,
    /// 枚举实体 datatype 声明的构造器数量（供 `apply_validator_schema_enums` 校验匹配）。
    pub(crate) enum_ctor_counts: BTreeMap<String, usize>,
}

impl CedarScriptIndex {
    pub fn var_smt(&self, cedar_var_id: &str) -> Option<(&str, &str)> {
        self.vars
            .get(cedar_var_id)
            .map(|(n, s)| (n.as_str(), s.as_str()))
    }
}

/// 扫描 Cedar `Encoder` 产出的顶层 SMT 条目，建立符号索引。
pub fn index_cedar_items(items: &[TopLevelItem]) -> CedarScriptIndex {
    let mut idx = CedarScriptIndex::default();
    let reserved: BTreeSet<&str> = RESERVED_SMT_SYMBOLS.iter().copied().collect();

    for item in items {
        let Some(list) = item.expr.as_list() else {
            continue;
        };
        let Some(head) = list.first().and_then(SExpr::as_symbol) else {
            continue;
        };
        match head {
            "declare-datatype" if list.len() >= 3 => {
                let Some(sort_name) = list[1].as_symbol() else {
                    continue;
                };
                if reserved.contains(sort_name) {
                    idx.declared_builtins.insert(sort_name.to_string());
                    continue;
                }
                let comment = item.comment.as_deref().unwrap_or("");
                if sort_name.starts_with('E') || sort_name.contains("_E") {
                    if let Some((ety, rest)) = comment.split_once("::[") {
                        let inner = rest.strip_suffix(']').unwrap_or(rest);
                        let ctor_count = list[2].as_list().map_or(0, <[SExpr]>::len);
                        let members = if inner.is_empty() {
                            if ctor_count == 1 {
                                vec![String::new()]
                            } else {
                                Vec::new()
                            }
                        } else {
                            inner.split(", ").map(str::to_string).collect()
                        };
                        idx.enum_ctor_counts
                            .insert(sort_name.to_string(), ctor_count);
                        idx.entity_sort_by_name
                            .insert(ety.to_string(), sort_name.to_string());
                        idx.entity_types_by_sort.insert(
                            sort_name.to_string(),
                            EntityTypeDeclInfo {
                                cedar_type: ety.to_string(),
                                smt_sort: sort_name.to_string(),
                                enum_members: Some(members),
                            },
                        );
                    } else if !comment.is_empty() {
                        idx.entity_sort_by_name
                            .insert(comment.to_string(), sort_name.to_string());
                        idx.entity_types_by_sort.insert(
                            sort_name.to_string(),
                            EntityTypeDeclInfo {
                                cedar_type: comment.to_string(),
                                smt_sort: sort_name.to_string(),
                                enum_members: None,
                            },
                        );
                    }
                } else if (sort_name.starts_with('R') || sort_name.contains("_R"))
                    && let Some(inner) = comment.strip_prefix('{').and_then(|s| s.strip_suffix('}'))
                {
                    let sorts = extract_record_selector_sorts(&list[2]);
                    let names: Vec<String> = if inner.is_empty() {
                        if sorts.len() == 1 {
                            vec![String::new()]
                        } else {
                            Vec::new()
                        }
                    } else {
                        inner.split(", ").map(str::to_string).collect()
                    };
                    let fields = names.into_iter().zip(sorts).collect();
                    idx.raw_record_comments
                        .insert(sort_name.to_string(), inner.to_string());
                    idx.record_types_by_sort.insert(
                        sort_name.to_string(),
                        RecordTypeDeclInfo {
                            smt_sort: sort_name.to_string(),
                            fields,
                        },
                    );
                }
            }
            "declare-const" if list.len() == 3 => {
                if let Some(smt_name) = list[1].as_symbol()
                    && let Some(raw_comment) = item.comment.as_deref()
                {
                    let var_id = unquote_debug_comment(raw_comment);
                    idx.vars
                        .insert(var_id, (smt_name.to_string(), list[2].render()));
                }
            }
            "declare-fun" if list.len() == 4 => {
                if let Some(smt_name) = list[1].as_symbol()
                    && let Some(args) = list[2].as_list()
                    && args.len() == 1
                    && let Some(uuf_id) = item.comment.as_deref()
                {
                    idx.uuf_id_by_smt
                        .insert(smt_name.to_string(), uuf_id.to_string());
                    idx.uufs_by_id.insert(
                        uuf_id.to_string(),
                        UufDeclInfo {
                            cedar_id: uuf_id.to_string(),
                            smt_name: smt_name.to_string(),
                            arg_sort: args[0].render(),
                            ret_sort: list[3].render(),
                        },
                    );
                }
            }
            _ => {}
        }
    }
    idx
}

/// 扫描 Cedar `Encoder` 产出的顶层 SMT 条目，并用 `ValidatorSchema` 精确回填枚举成员与记录字段名，
/// 防止 EID 含 `]` / `", "` 或记录属性名含 `", "` 时被注释分隔符破坏。
pub fn index_cedar_items_with_schema(
    items: &[TopLevelItem],
    schema: &ValidatorSchema,
) -> CedarScriptIndex {
    let mut idx = index_cedar_items(items);
    apply_validator_schema(&mut idx, schema);
    idx
}

/// 用 `ValidatorSchema` 精确覆盖 `index` 中的枚举实体（含动作实体类型）成员列表。
///
/// `cedar-policy-symcc 0.8.0` 以 `BTreeSet<SmolStr>` 字典序发出 `E{n}_m0, E{n}_m1, ...` 构造器，
/// 本函数按相同顺序回填，避免 `; E::[...]` 注释中未转义的 `]` 或 `", "` 导致成员错位。
pub fn apply_validator_schema_enums(index: &mut CedarScriptIndex, schema: &ValidatorSchema) {
    let mut schema_enums: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for ve in schema.entity_types() {
        if let ValidatorEntityTypeKind::Enum(choices) = &ve.kind {
            let set = schema_enums.entry(ve.name().to_string()).or_default();
            for c in choices {
                set.insert(AsRef::<str>::as_ref(c).to_string());
            }
        }
    }
    for aid in schema.action_ids() {
        let uid = aid.name();
        schema_enums
            .entry(uid.entity_type().to_string())
            .or_default()
            .insert(AsRef::<str>::as_ref(uid.eid()).to_string());
    }
    for info in index.entity_types_by_sort.values_mut() {
        if info.enum_members.is_none() {
            continue;
        }
        let Some(members_set) = schema_enums.get(&info.cedar_type) else {
            continue;
        };
        if index
            .enum_ctor_counts
            .get(&info.smt_sort)
            .is_some_and(|&n| n != members_set.len())
        {
            continue;
        }
        info.enum_members = Some(members_set.iter().cloned().collect());
    }
}

/// 用 `ValidatorSchema` 精确回填 `index` 中的枚举实体成员列表与记录属性名。
pub fn apply_validator_schema(index: &mut CedarScriptIndex, schema: &ValidatorSchema) {
    apply_validator_schema_enums(index, schema);

    let mut candidates: BTreeMap<(usize, String), Option<Vec<String>>> = BTreeMap::new();
    for ve in schema.entity_types() {
        collect_schema_record_keys(ve.attributes(), &mut candidates);
        if let Some(tag_ty) = ve.tag_type() {
            collect_schema_valtype_records(tag_ty, &mut candidates);
        }
    }
    for aid in schema.action_ids() {
        if let Some(ctx_ty) = aid.context_type() {
            collect_schema_valtype_records(ctx_ty, &mut candidates);
        }
    }

    for (sort, rec_info) in &mut index.record_types_by_sort {
        let Some(raw_inner) = index.raw_record_comments.get(sort) else {
            continue;
        };
        let lookup_key = (rec_info.fields.len(), raw_inner.clone());
        if let Some(Some(exact_keys)) = candidates.get(&lookup_key) {
            for ((fname, _), exact) in rec_info.fields.iter_mut().zip(exact_keys.iter()) {
                *fname = exact.clone();
            }
        }
    }
}

fn collect_schema_record_keys(
    attrs: &Attributes,
    candidates: &mut BTreeMap<(usize, String), Option<Vec<String>>>,
) {
    let mut keys: Vec<String> = Vec::new();
    for (k, attr_ty) in attrs.iter() {
        keys.push(k.to_string());
        collect_schema_valtype_records(attr_ty.attr_type.as_ref(), candidates);
    }
    let key = (keys.len(), keys.join(", "));
    if let Some(slot) = candidates.get_mut(&key) {
        if slot.as_ref() != Some(&keys) {
            *slot = None;
        }
    } else {
        candidates.insert(key, Some(keys));
    }
}

fn collect_schema_valtype_records(
    ty: &ValType,
    candidates: &mut BTreeMap<(usize, String), Option<Vec<String>>>,
) {
    match ty {
        ValType::Record { attrs, .. } => collect_schema_record_keys(attrs, candidates),
        ValType::Set {
            element_type: Some(elem),
        } => collect_schema_valtype_records(elem.as_ref(), candidates),
        _ => {}
    }
}

fn extract_record_selector_sorts(ctors_sexpr: &SExpr) -> Vec<String> {
    let mut sorts = Vec::new();
    let Some(ctors) = ctors_sexpr.as_list() else {
        return sorts;
    };
    let Some(ctor) = ctors.first().and_then(SExpr::as_list) else {
        return sorts;
    };
    for sel in ctor.iter().skip(1) {
        if let Some(parts) = sel.as_list()
            && parts.len() == 2
        {
            sorts.push(parts[1].render());
        }
    }
    sorts
}

fn unquote_debug_comment(comment: &str) -> String {
    if let Some(inner) = comment.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        inner.replace("\\\"", "\"").replace("\\\\", "\\")
    } else {
        comment.to_string()
    }
}

/// 收集块内所有非保留的顶层声明符号（包含 datatype 构造器与选择器）。
pub fn collect_block_declared_symbols(items: &[TopLevelItem]) -> BTreeSet<String> {
    let reserved: BTreeSet<&str> = RESERVED_SMT_SYMBOLS.iter().copied().collect();
    let mut syms = BTreeSet::new();
    for item in items {
        let Some(list) = item.expr.as_list() else {
            continue;
        };
        let Some(head) = list.first().and_then(SExpr::as_symbol) else {
            continue;
        };
        match head {
            "declare-const" | "declare-fun" | "define-fun" if list.len() >= 2 => {
                if let Some(name) = list[1].as_symbol()
                    && !reserved.contains(name)
                {
                    syms.insert(name.to_string());
                }
            }
            "declare-datatype" if list.len() >= 3 => {
                if let Some(name) = list[1].as_symbol()
                    && !reserved.contains(name)
                {
                    syms.insert(name.to_string());
                    collect_datatype_ctors_and_selectors(&list[2], &reserved, &mut syms);
                }
            }
            _ => {}
        }
    }
    syms
}

fn collect_datatype_ctors_and_selectors(
    body: &SExpr,
    reserved: &BTreeSet<&str>,
    out: &mut BTreeSet<String>,
) {
    let ctors_node = match body.as_list() {
        Some([SExpr::Symbol(par), _, inner]) if par == "par" => inner,
        _ => body,
    };
    let Some(ctors) = ctors_node.as_list() else {
        return;
    };
    for ctor in ctors {
        let Some(parts) = ctor.as_list() else {
            continue;
        };
        if let Some(cname) = parts.first().and_then(SExpr::as_symbol)
            && !reserved.contains(cname)
        {
            out.insert(cname.to_string());
        }
        for sel in parts.iter().skip(1) {
            if let Some(sp) = sel.as_list()
                && let Some(sname) = sp.first().and_then(SExpr::as_symbol)
                && !reserved.contains(sname)
            {
                out.insert(sname.to_string());
            }
        }
    }
}

/// 对 Cedar SMT 块执行跨块前缀重命名，保护 `RESERVED_SMT_SYMBOLS` 并跳过已声明的共享内置 datatype。
pub fn rename_cedar_block(
    items: &[TopLevelItem],
    prefix: &str,
    already_declared_builtins: &mut BTreeSet<String>,
) -> Vec<TopLevelItem> {
    let reserved: BTreeSet<&str> = RESERVED_SMT_SYMBOLS.iter().copied().collect();
    let declared = collect_block_declared_symbols(items);
    let mut out = Vec::with_capacity(items.len());

    for item in items {
        let Some(list) = item.expr.as_list() else {
            continue;
        };
        let Some(head) = list.first().and_then(SExpr::as_symbol) else {
            continue;
        };
        if matches!(
            head,
            "reset" | "set-logic" | "set-option" | "check-sat" | "get-model"
        ) {
            continue;
        }
        if head == "declare-datatype"
            && let Some(name) = list.get(1).and_then(SExpr::as_symbol)
            && reserved.contains(name)
        {
            if !already_declared_builtins.insert(name.to_string()) {
                continue;
            }
            out.push(item.clone());
            continue;
        }
        let renamed_expr = if prefix.is_empty() {
            item.expr.clone()
        } else {
            rename_sexpr(&item.expr, prefix, &declared, &BTreeSet::new())
        };
        out.push(TopLevelItem {
            comment: item.comment.clone(),
            expr: renamed_expr,
        });
    }
    out
}

fn rename_sexpr(
    expr: &SExpr,
    prefix: &str,
    declared: &BTreeSet<String>,
    bound: &BTreeSet<String>,
) -> SExpr {
    match expr {
        SExpr::Symbol(s) => {
            if declared.contains(s) && !bound.contains(s) {
                SExpr::Symbol(format!("{prefix}{s}"))
            } else {
                SExpr::Symbol(s.clone())
            }
        }
        SExpr::StringLit(s) => SExpr::StringLit(s.clone()),
        SExpr::List(items) => {
            if let Some(head) = items.first().and_then(SExpr::as_symbol)
                && matches!(head, "forall" | "exists")
                && items.len() == 3
                && let Some(binders) = items[1].as_list()
            {
                let mut inner_bound = bound.clone();
                let mut new_binders = Vec::with_capacity(binders.len());
                for b in binders {
                    if let Some([SExpr::Symbol(v), ty]) = b.as_list() {
                        inner_bound.insert(v.clone());
                        new_binders.push(SExpr::List(vec![
                            SExpr::Symbol(v.clone()),
                            rename_sexpr(ty, prefix, declared, bound),
                        ]));
                    } else {
                        new_binders.push(rename_sexpr(b, prefix, declared, bound));
                    }
                }
                return SExpr::List(vec![
                    SExpr::Symbol(head.to_string()),
                    SExpr::List(new_binders),
                    rename_sexpr(&items[2], prefix, declared, &inner_bound),
                ]);
            }
            if let Some(head) = items.first().and_then(SExpr::as_symbol)
                && head == "let"
                && items.len() == 3
                && let Some(bindings) = items[1].as_list()
            {
                let mut inner_bound = bound.clone();
                let mut new_bindings = Vec::with_capacity(bindings.len());
                for b in bindings {
                    if let Some([SExpr::Symbol(v), val]) = b.as_list() {
                        inner_bound.insert(v.clone());
                        new_bindings.push(SExpr::List(vec![
                            SExpr::Symbol(v.clone()),
                            rename_sexpr(val, prefix, declared, bound),
                        ]));
                    } else {
                        new_bindings.push(rename_sexpr(b, prefix, declared, bound));
                    }
                }
                return SExpr::List(vec![
                    SExpr::Symbol("let".to_string()),
                    SExpr::List(new_bindings),
                    rename_sexpr(&items[2], prefix, declared, &inner_bound),
                ]);
            }
            SExpr::List(
                items
                    .iter()
                    .map(|e| rename_sexpr(e, prefix, declared, bound))
                    .collect(),
            )
        }
    }
}

/// 过滤 cvc5 `(get-model)` 响应：剥离扩展符号、二元及以上函数和超出 `u128` 的大整数，
/// 防止 `cedar-policy-symcc 0.8.0` 原生解码器报错。
pub fn filter_model_for_symcc(raw_model: &str, ext_prefixes: &[&str]) -> Result<String> {
    let parsed = parse_single_sexpr(raw_model)?;
    let Some(cmds) = parsed.as_list() else {
        return Ok(raw_model.to_string());
    };
    let mut kept = Vec::new();
    for cmd in cmds {
        let Some(parts) = cmd.as_list() else {
            continue;
        };
        if parts.len() != 5 || parts[0].as_symbol() != Some("define-fun") {
            continue;
        }
        let Some(name) = parts[1].as_symbol() else {
            continue;
        };
        if ext_prefixes.iter().any(|p| name.starts_with(p)) {
            continue;
        }
        let Some(args) = parts[2].as_list() else {
            continue;
        };
        if args.len() > 1 {
            continue;
        }
        if contains_oversized_numeral(&parts[4]) || mentions_int_sort(&parts[3]) {
            continue;
        }
        kept.push(format!("  {}", cmd.render()));
    }
    if kept.is_empty() {
        Ok("(\n)\n".to_string())
    } else {
        Ok(format!("(\n{}\n)\n", kept.join("\n")))
    }
}

fn mentions_int_sort(sort: &SExpr) -> bool {
    match sort {
        SExpr::Symbol(s) => s == "Int" || s == "Real",
        SExpr::List(items) => items.iter().any(mentions_int_sort),
        SExpr::StringLit(_) => false,
    }
}

fn contains_oversized_numeral(expr: &SExpr) -> bool {
    match expr {
        SExpr::Symbol(s) => {
            !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && s.parse::<u128>().is_err()
        }
        SExpr::List(items) => items.iter().any(contains_oversized_numeral),
        SExpr::StringLit(_) => false,
    }
}

/// 解析 cvc5 `(get-value (...))` 返回的 `((term val) ...)` 列表。
pub fn parse_get_value_pairs(raw: &str) -> Result<Vec<(String, SExpr)>> {
    let parsed = parse_single_sexpr(raw)?;
    let Some(entries) = parsed.as_list() else {
        return Err(Error::Serialization(format!(
            "get-value 返回非列表结构: {raw}"
        )));
    };
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        let Some(pair) = entry.as_list() else {
            return Err(Error::Serialization(format!(
                "get-value 条目非二元组: {}",
                entry.render()
            )));
        };
        if pair.len() != 2 {
            return Err(Error::Serialization(format!(
                "get-value 条目长度不为 2: {}",
                entry.render()
            )));
        }
        out.push((pair[0].render(), pair[1].clone()));
    }
    Ok(out)
}

/// 扫描 Cedar SMT 块中的断言与定义，提取全部出现的字面实体 `(cedar_type, eid)`。
pub fn collect_literal_entities_from_items(
    items: &[TopLevelItem],
    index: &CedarScriptIndex,
) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for item in items {
        if let Some(parts) = item.expr.as_list()
            && let Some(head) = parts.first().and_then(SExpr::as_symbol)
            && matches!(head, "declare-datatype" | "declare-const" | "declare-fun")
        {
            continue;
        }
        collect_sexpr_literal_entities(&item.expr, index, &mut out);
    }
    out
}

fn collect_sexpr_literal_entities(
    expr: &SExpr,
    index: &CedarScriptIndex,
    out: &mut BTreeSet<(String, String)>,
) {
    match expr {
        SExpr::Symbol(sym) => {
            for (sort, info) in &index.entity_types_by_sort {
                if let Some(members) = &info.enum_members
                    && let Some(rest) = sym.strip_prefix(&format!("{sort}_m"))
                    && let Ok(mi) = rest.parse::<usize>()
                    && let Some(m) = members.get(mi)
                {
                    out.insert((info.cedar_type.clone(), m.clone()));
                    return;
                }
            }
        }
        SExpr::List(parts) => {
            if parts.len() == 2
                && let Some(sort) = parts[0].as_symbol()
                && let Some(info) = index.entity_types_by_sort.get(sort)
                && let SExpr::StringLit(eid) = &parts[1]
            {
                out.insert((info.cedar_type.clone(), eid.clone()));
                return;
            }
            for sub in parts {
                collect_sexpr_literal_entities(sub, index, out);
            }
        }
        SExpr::StringLit(_) => {}
    }
}

/// 按索引将 `(cedar_type, eid)` 构造为当前 SMT 块内的实体字面表达式。
pub fn entity_literal_smt(ety: &str, eid: &str, index: &CedarScriptIndex) -> Option<String> {
    let sort = index.entity_sort_by_name.get(ety)?;
    let info = index.entity_types_by_sort.get(sort)?;
    if let Some(members) = &info.enum_members {
        let pos = members.iter().position(|m| m == eid)?;
        Some(format!("{sort}_m{pos}"))
    } else {
        Some(format!("({sort} \"{}\")", encode_smt_string(eid)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smt_unicode_range_and_surrogate_guards() {
        // BMP, SMP (emoji), and SIP (0x2FFFF) round-trip cleanly.
        let valid = "hi \"\\中😀\u{2ffff}";
        assert!(!has_unsupported_smt_unicode(valid));
        let enc = try_encode_smt_string(valid);
        assert_eq!(
            enc.as_deref(),
            Some(r#"hi ""\u{5c}\u{4e2d}\u{1f600}\u{2ffff}"#)
        );
        assert_eq!(
            encode_smt_string(valid),
            r#"hi ""\u{5c}\u{4e2d}\u{1f600}\u{2ffff}"#
        );
        assert_eq!(decode_smt_string(&encode_smt_string(valid)), valid);

        // Code points above 0x2FFFF are flagged as unsupported and never emitted as `\u{30000}`.
        let above = "a\u{30000}b";
        assert!(has_unsupported_smt_unicode(above));
        assert_eq!(try_encode_smt_string(above), None);
        assert_eq!(encode_smt_string(above), r"a\u{fffd}b");

        // Surrogate escapes and >0x2FFFF / 6-digit escapes are kept as raw text when decoding,
        // matching cvc5 1.4.2 and avoiding invalid surrogates.
        assert_eq!(decode_smt_string(r"\u{d800}"), r"\u{d800}");
        assert_eq!(decode_smt_string(r"\udfff"), r"\udfff");
        assert_eq!(decode_smt_string(r"\u{30000}"), r"\u{30000}");
        assert_eq!(decode_smt_string(r"\u{000041}"), r"\u{000041}");
        assert_eq!(decode_smt_string(r"\u{00041}"), "A");
        assert_eq!(decode_smt_string(r"\u0041"), "A");
    }

    #[test]
    fn s33_index_cedar_items_strip_suffix_and_schema_backfill() {
        let raw_smt = r#"
            ; Demo::Bracket::[[admin]]
            (declare-datatype E0 ((E0_m0)))
            ; Demo::EmptyEid::[]
            (declare-datatype E1 ((E1_m0)))
            ; Demo::Role::[[admin], a, b, c]
            (declare-datatype E2 ((E2_m0) (E2_m1) (E2_m2)))
            ; {a, b, c}
            (declare-datatype R3 ((R3 (R3_a0 (_ BitVec 64)) (R3_a1 String))))
        "#;
        let items = parse_smt_items(raw_smt).expect("parse SMT items");

        // `strip_suffix(']')` keeps trailing `]` inside enum member EIDs and preserves single `""`.
        let plain = index_cedar_items(&items);
        assert_eq!(
            plain.entity_types_by_sort["E0"].enum_members.as_deref(),
            Some(&["[admin]".to_string()][..])
        );
        assert_eq!(
            plain.entity_types_by_sort["E1"].enum_members.as_deref(),
            Some(&[String::new()][..])
        );

        // Schema-backed indexing restores exact enum members and record attribute names containing `", "`.
        let schema_src = r#"
            namespace Demo {
                entity Bracket enum ["[admin]"];
                entity EmptyEid enum [""];
                entity Role enum ["c", "a, b", "[admin]"];
                entity Box = {
                    "a, b": Long,
                    c: String,
                };
            }
        "#;
        let (schema, _) =
            cedar_policy::Schema::from_cedarschema_str(schema_src).expect("parse Cedar schema");
        let enriched = index_cedar_items_with_schema(&items, schema.as_ref());
        assert_eq!(
            enriched.entity_types_by_sort["E2"].enum_members.as_deref(),
            Some(&["[admin]".to_string(), "a, b".to_string(), "c".to_string()][..])
        );
        assert_eq!(
            enriched.record_types_by_sort["R3"].fields,
            vec![
                ("a, b".to_string(), "(_ BitVec 64)".to_string()),
                ("c".to_string(), "String".to_string()),
            ]
        );
    }
}
