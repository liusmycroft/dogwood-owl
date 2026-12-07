//! Static SMT-LIB2 compiler for the pure loop-free Rhai provider subset, plus a bounded
//! pointwise CEGAR axiom cache for fallback deterministic providers.
//!
//! Verified against `dogwood-language` (`c7124710`, `rhai` 1.27.0):
//! - Provider scripts use `Implementation::Rhai { script, script_file }` with entry point
//!   `fn evaluate(arg0, ...)` and optional post-processor methods `fn <m>(input, args...)`.
//! - Runtime engine caps (`extension/provider/eval.rs`): `MAX_OPERATIONS = 1_000_000`,
//!   `MAX_CALL_LEVELS = 64`, `MAX_STRING_SIZE = 65_536` bytes.
//! - Arithmetic uses checked `i64` ops (`checked_add`, `checked_sub`, `checked_mul`,
//!   `checked_div`, `checked_rem`, `checked_neg`), truncating toward zero on `/` and `%`.
//! - String `.len()` counts Unicode scalar values (`chars().count()`, clamped to `i64::MAX`),
//!   matching SMT-LIB 2.7 `str.len`. String `+` is rejected because Rhai enforces a UTF-8
//!   byte cap (`MAX_STRING_SIZE`).
//! - Every compiled expression denotes a `(value, err)` pair so short-circuit `&&`/`||`
//!   and unexecuted `if`/`else` branches never propagate errors.

use std::collections::{BTreeMap, BTreeSet};

use dogwood_language::{Implementation, ParamType, ProviderField};

use crate::encoder::{
    I64_MAX_STR, I64_MIN_STR, SmtEmitter, smt_and_many, smt_int, smt_or_many, smt_str,
};

/// Compiler version tag folded into every script identity digest.
pub const RHAI_SMT_COMPILER_VERSION: &str = "rhai-smt-v2";

/// Pinned Rhai runtime version matching `dogwood-language` (`Cargo.lock`).
pub const RHAI_RUNTIME_VERSION: &str = "rhai-1.27.0";

/// Operation budget enforced by `dogwood-language`'s sandboxed Rhai engine.
pub const RHAI_MAX_OPERATIONS: u64 = 1_000_000;

/// Call-depth budget enforced by `dogwood-language`'s sandboxed Rhai engine.
pub const RHAI_MAX_CALL_LEVELS: usize = 64;

/// Maximum UTF-8 byte length of any string enforced by `dogwood-language`'s sandboxed Rhai engine.
pub const RHAI_MAX_STRING_SIZE: usize = 64 * 1024;

/// Maximum array element count enforced by `dogwood-language`'s sandboxed Rhai engine.
pub const RHAI_MAX_ARRAY_SIZE: usize = 4_096;

/// Maximum object map entry count enforced by `dogwood-language`'s sandboxed Rhai engine.
pub const RHAI_MAX_MAP_SIZE: usize = 4_096;

/// Maximum AST nodes accepted by the static compiler (guarantees scripts stay well below
/// `RHAI_MAX_OPERATIONS` without loops or recursion).
pub const MAX_COMPILED_EXPR_NODES: usize = 4_096;

/// Unified conservative recursive-descent parser nesting depth (`16` across debug and
/// release builds).
///
/// `rhai 1.27.0` sets `default_limits::MAX_FUNCTION_EXPR_DEPTH` to `16` under
/// `debug_assertions` and `32` otherwise. Because Cargo supports per-package
/// `debug-assertions` overrides (decoupling `dogwood-symcc` from `rhai`), fixing a single
/// build-independent limit of `16` prevents false proofs when depth `17..=32` triggers
/// `ExprTooDeep` at runtime; deeper scripts fall back to `PointRefined`.
const MAX_PARSE_DEPTH: usize = 16;

/// Maximum Unicode scalar value representable in SMT-LIB 2.6 / `cvc5 1.4.2` string literals.
const SMT_MAX_UNICODE_SCALAR: u32 = 0x2_FFFF;

/// Built-in Rhai methods that a top-level helper `fn` inside the same script could shadow.
const SHADOWABLE_BUILTIN_METHODS: &[&str] = &[
    "len",
    "contains",
    "starts_with",
    "ends_with",
    "is_empty",
    "trim",
    "to_upper",
    "to_lower",
    "sub_string",
    "chars",
    "bytes",
    "index_of",
    "replace",
    "split",
    "crop",
    "truncate",
    "pad",
    "append",
    "clear",
    "pop",
    "remove",
    "to_string",
    "to_debug",
    "type_of",
    "clone",
    "is_shared",
    "keys",
    "values",
    "get",
    "set",
];

/// Statically typed value domain supported by the pure Rhai SMT subset.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RhaiTy {
    Int,
    Bool,
    String,
    /// Map from field name to `(field_type, required)`.
    Record(BTreeMap<String, (RhaiTy, bool)>),
}

impl RhaiTy {
    fn encode_canonical(&self, out: &mut String) {
        match self {
            Self::Int => out.push('I'),
            Self::Bool => out.push('B'),
            Self::String => out.push('S'),
            Self::Record(fields) => {
                out.push_str("R{");
                for (name, (ty, req)) in fields {
                    out.push_str(&name.len().to_string());
                    out.push(':');
                    out.push_str(name);
                    out.push(':');
                    out.push(if *req { '!' } else { '?' });
                    ty.encode_canonical(out);
                    out.push(';');
                }
                out.push('}');
            }
        }
    }

    fn is_scalar(&self) -> bool {
        matches!(self, Self::Int | Self::Bool | Self::String)
    }
}

/// Convert a Dogwood provider [`ParamType`] into a supported [`RhaiTy`].
///
/// Rejects `decimal`, `set`, `entity` (closed enum coercion), and unknown `paramType`s.
pub fn param_type_to_rhai_ty(pt: &ParamType) -> Option<RhaiTy> {
    match pt.param_type.as_str() {
        "integer" | "long" => Some(RhaiTy::Int),
        "bool" | "boolean" => Some(RhaiTy::Bool),
        "string" => Some(RhaiTy::String),
        "record" => {
            let mut fields = BTreeMap::new();
            for (name, fpt) in &pt.fields {
                let fty = param_type_to_rhai_ty(fpt)?;
                let required = pt.required.contains(name);
                fields.insert(name.clone(), (fty, required));
            }
            Some(RhaiTy::Record(fields))
        }
        _ => None,
    }
}

/// Deterministic 128-bit FNV-1a hex digest identifying a compiled or observed provider script
/// together with compiler version, runtime version/budget, signature, and method chain.
pub fn compute_script_identity(
    provider_name: &str,
    script: &str,
    param_types: &[RhaiTy],
    ret_ty: &RhaiTy,
    method_chain: &[&str],
) -> String {
    const FNV_OFFSET_BASIS_128: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const FNV_PRIME_128: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;

    struct Fnv1a128(u128);
    impl Fnv1a128 {
        fn write_bytes(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 ^= u128::from(b);
                self.0 = self.0.wrapping_mul(FNV_PRIME_128);
            }
        }
        fn write_u64(&mut self, n: u64) {
            self.write_bytes(&n.to_le_bytes());
        }
        fn write_str(&mut self, s: &str) {
            self.write_u64(s.len() as u64);
            self.write_bytes(s.as_bytes());
        }
    }

    let mut h = Fnv1a128(FNV_OFFSET_BASIS_128);
    h.write_str(RHAI_SMT_COMPILER_VERSION);
    h.write_str(RHAI_RUNTIME_VERSION);
    h.write_u64(RHAI_MAX_OPERATIONS);
    h.write_u64(RHAI_MAX_CALL_LEVELS as u64);
    h.write_u64(RHAI_MAX_STRING_SIZE as u64);
    h.write_u64(RHAI_MAX_ARRAY_SIZE as u64);
    h.write_u64(RHAI_MAX_MAP_SIZE as u64);
    h.write_u64(MAX_PARSE_DEPTH as u64);
    h.write_str(provider_name);
    h.write_str(script);

    h.write_u64(param_types.len() as u64);
    let mut ty_buf = String::new();
    for pt in param_types {
        ty_buf.clear();
        pt.encode_canonical(&mut ty_buf);
        h.write_str(&ty_buf);
    }

    ty_buf.clear();
    ret_ty.encode_canonical(&mut ty_buf);
    h.write_str(&ty_buf);

    h.write_u64(method_chain.len() as u64);
    for m in method_chain {
        h.write_str(m);
    }

    format!("{:032x}", h.0)
}

/// Outcome of attempting to statically compile a Rhai provider function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RhaiCompileOutcome {
    Compiled(CompiledRhaiFn),
    Fallback { reason: String },
}

/// Statically typed, loop-free Rhai function ready for SMT codegen or concrete evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledRhaiFn {
    pub fn_name: String,
    pub params: Vec<(String, RhaiTy)>,
    pub ret_ty: RhaiTy,
    pub identity: String,
    pub body: RhaiExpr,
}

/// Unary operator in typed Rhai IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RhaiUnOp {
    Not,
    Neg,
}

/// Binary operator in typed Rhai IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RhaiBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

/// Supported pure string method in typed Rhai IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RhaiStrMethod {
    Len,
    Contains,
    StartsWith,
    EndsWith,
}

/// Statically typed, pure loop-free Rhai expression IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RhaiExpr {
    IntLit(i64),
    BoolLit(bool),
    StrLit(String),
    Var {
        name: String,
        ty: RhaiTy,
    },
    Unary {
        op: RhaiUnOp,
        expr: Box<RhaiExpr>,
        ty: RhaiTy,
    },
    Binary {
        op: RhaiBinOp,
        left: Box<RhaiExpr>,
        right: Box<RhaiExpr>,
        operand_ty: RhaiTy,
        ty: RhaiTy,
    },
    If {
        cond: Box<RhaiExpr>,
        then_branch: Box<RhaiExpr>,
        else_branch: Box<RhaiExpr>,
        ty: RhaiTy,
    },
    Let {
        name: String,
        init: Box<RhaiExpr>,
        body: Box<RhaiExpr>,
        ty: RhaiTy,
    },
    FieldAccess {
        base: Box<RhaiExpr>,
        field: String,
        required: bool,
        ty: RhaiTy,
    },
    StrMethod {
        base: Box<RhaiExpr>,
        method: RhaiStrMethod,
        arg: Option<Box<RhaiExpr>>,
        ty: RhaiTy,
    },
}

impl RhaiExpr {
    /// Return the static [`RhaiTy`] of this expression.
    pub fn ty(&self) -> RhaiTy {
        match self {
            Self::IntLit(_) => RhaiTy::Int,
            Self::BoolLit(_) => RhaiTy::Bool,
            Self::StrLit(_) => RhaiTy::String,
            Self::Var { ty, .. }
            | Self::Unary { ty, .. }
            | Self::Binary { ty, .. }
            | Self::If { ty, .. }
            | Self::Let { ty, .. }
            | Self::FieldAccess { ty, .. }
            | Self::StrMethod { ty, .. } => ty.clone(),
        }
    }

    /// Count total IR nodes (used to verify static operation budget sufficiency).
    pub fn node_count(&self) -> usize {
        let mut count = 0usize;
        let mut stack = vec![self];
        while let Some(cur) = stack.pop() {
            count = count.saturating_add(1);
            match cur {
                Self::IntLit(_) | Self::BoolLit(_) | Self::StrLit(_) | Self::Var { .. } => {}
                Self::Unary { expr, .. } | Self::FieldAccess { base: expr, .. } => {
                    stack.push(expr);
                }
                Self::Binary { left, right, .. } => {
                    stack.push(left);
                    stack.push(right);
                }
                Self::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    stack.push(cond);
                    stack.push(then_branch);
                    stack.push(else_branch);
                }
                Self::Let { init, body, .. } => {
                    stack.push(init);
                    stack.push(body);
                }
                Self::StrMethod { base, arg, .. } => {
                    stack.push(base);
                    if let Some(a) = arg.as_deref() {
                        stack.push(a);
                    }
                }
            }
        }
        count
    }

    fn alpha_rename(&mut self, renames: &BTreeMap<String, String>) {
        match self {
            Self::IntLit(_) | Self::BoolLit(_) | Self::StrLit(_) => {}
            Self::Var { name, .. } => {
                if let Some(mapped) = renames.get(name) {
                    *name = mapped.clone();
                }
            }
            Self::Unary { expr, .. } | Self::FieldAccess { base: expr, .. } => {
                expr.alpha_rename(renames);
            }
            Self::Binary { left, right, .. } => {
                left.alpha_rename(renames);
                right.alpha_rename(renames);
            }
            Self::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                cond.alpha_rename(renames);
                then_branch.alpha_rename(renames);
                else_branch.alpha_rename(renames);
            }
            Self::Let {
                name, init, body, ..
            } => {
                init.alpha_rename(renames);
                if renames.contains_key(name) {
                    let mut shadowed = renames.clone();
                    shadowed.remove(name);
                    body.alpha_rename(&shadowed);
                } else {
                    body.alpha_rename(renames);
                }
            }
            Self::StrMethod { base, arg, .. } => {
                base.alpha_rename(renames);
                if let Some(a) = arg {
                    a.alpha_rename(renames);
                }
            }
        }
    }
}

/// Compile a single named function `fn <fn_name>(...)` inside `script` against the given
/// parameter types and expected return type.
pub fn compile_rhai_fn(
    provider_name: &str,
    script: &str,
    fn_name: &str,
    param_types: &[RhaiTy],
    ret_ty: &RhaiTy,
) -> RhaiCompileOutcome {
    let fns = match parse_script_functions(script) {
        Ok(f) => f,
        Err(reason) => return RhaiCompileOutcome::Fallback { reason },
    };
    compile_parsed_fn(
        provider_name,
        script,
        &fns,
        fn_name,
        param_types,
        ret_ty,
        &[],
    )
}

/// Inspect a Dogwood [`ProviderField`], compile its Rhai `evaluate(...)` implementation,
/// and compose any declared pure post-processor method chain left-to-right.
pub fn try_compile_provider_field(pf: &ProviderField) -> RhaiCompileOutcome {
    let provider_name = pf.invocation.key();
    let Some(decl) = &pf.declaration else {
        return RhaiCompileOutcome::Fallback {
            reason: format!("provider `{provider_name}` has no declaration"),
        };
    };
    if !pf.entity_types.is_empty() {
        return RhaiCompileOutcome::Fallback {
            reason: format!("provider `{provider_name}` uses closed enum entity types"),
        };
    }
    let Some(implementation) = &decl.implementation else {
        return RhaiCompileOutcome::Fallback {
            reason: format!("provider `{provider_name}` has no implementation"),
        };
    };
    let script = match implementation {
        Implementation::Rhai { .. } => match implementation.rhai_script() {
            Some(s) => s,
            None => {
                return RhaiCompileOutcome::Fallback {
                    reason: format!("provider `{provider_name}` scriptFile is unresolved"),
                };
            }
        },
    };

    if pf.invocation.args.len() != decl.argument_types.len() {
        return RhaiCompileOutcome::Fallback {
            reason: format!(
                "provider `{provider_name}` arity mismatch: call has {}, declaration has {}",
                pf.invocation.args.len(),
                decl.argument_types.len()
            ),
        };
    }

    let mut base_param_tys = Vec::with_capacity(decl.argument_types.len());
    for (i, pt) in decl.argument_types.iter().enumerate() {
        let Some(rt) = param_type_to_rhai_ty(pt) else {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "provider `{provider_name}` argument {i} has unsupported paramType `{}`",
                    pt.param_type
                ),
            };
        };
        base_param_tys.push(rt);
    }
    let Some(base_ret_ty) = param_type_to_rhai_ty(&decl.output_type) else {
        return RhaiCompileOutcome::Fallback {
            reason: format!(
                "provider `{provider_name}` output has unsupported paramType `{}`",
                decl.output_type.param_type
            ),
        };
    };

    let parsed_fns = match parse_script_functions(script) {
        Ok(f) => f,
        Err(reason) => return RhaiCompileOutcome::Fallback { reason },
    };

    let base_compiled = match compile_parsed_fn(
        &provider_name,
        script,
        &parsed_fns,
        "evaluate",
        &base_param_tys,
        &base_ret_ty,
        &[],
    ) {
        RhaiCompileOutcome::Compiled(c) => c,
        fallback @ RhaiCompileOutcome::Fallback { .. } => return fallback,
    };

    if pf.methods.is_empty() {
        return RhaiCompileOutcome::Compiled(base_compiled);
    }

    // Compose method chain left-to-right: m_n(...m_1(evaluate(args), a_1)..., a_n).
    let mut combined_params = base_compiled.params;
    let mut combined_body = base_compiled.body;
    let mut cur_ty = base_compiled.ret_ty;
    let mut method_names: Vec<&str> = Vec::with_capacity(pf.methods.len());

    for (stage_idx, mc) in pf.methods.iter().enumerate() {
        let Some(mdecl) = decl.methods.get(&mc.name) else {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "provider `{provider_name}` method `{}` is not declared",
                    mc.name
                ),
            };
        };
        if mc.args.len() != mdecl.argument_types.len() {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "provider `{provider_name}` method `{}` arity mismatch",
                    mc.name
                ),
            };
        }
        if let Some(expected_in) = &mdecl.input_type {
            match param_type_to_rhai_ty(expected_in) {
                Some(in_ty) if in_ty == cur_ty => {}
                _ => {
                    return RhaiCompileOutcome::Fallback {
                        reason: format!(
                            "provider `{provider_name}` method `{}` inputType mismatch",
                            mc.name
                        ),
                    };
                }
            }
        }
        let mut stage_param_tys = Vec::with_capacity(1 + mdecl.argument_types.len());
        stage_param_tys.push(cur_ty.clone());
        for (ai, apt) in mdecl.argument_types.iter().enumerate() {
            let Some(rt) = param_type_to_rhai_ty(apt) else {
                return RhaiCompileOutcome::Fallback {
                    reason: format!(
                        "provider `{provider_name}` method `{}` arg {ai} has unsupported paramType `{}`",
                        mc.name, apt.param_type
                    ),
                };
            };
            stage_param_tys.push(rt);
        }
        let Some(stage_ret_ty) = param_type_to_rhai_ty(&mdecl.output_type) else {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "provider `{provider_name}` method `{}` output has unsupported paramType `{}`",
                    mc.name, mdecl.output_type.param_type
                ),
            };
        };

        let mut stage_fn = match compile_parsed_fn(
            &provider_name,
            script,
            &parsed_fns,
            &mc.name,
            &stage_param_tys,
            &stage_ret_ty,
            &[],
        ) {
            RhaiCompileOutcome::Compiled(c) => c,
            fallback @ RhaiCompileOutcome::Fallback { .. } => return fallback,
        };

        // Alpha-rename all method parameters to avoid variable capture across stages.
        let mut renames = BTreeMap::new();
        let input_bind = format!("__dw_m{stage_idx}_in");
        if let Some((orig_in, _)) = stage_fn.params.first() {
            renames.insert(orig_in.clone(), input_bind.clone());
        }
        for (j, (orig_name, pty)) in stage_fn.params.iter().enumerate().skip(1) {
            let fresh = format!("__dw_m{stage_idx}_p{j}");
            renames.insert(orig_name.clone(), fresh.clone());
            combined_params.push((fresh, pty.clone()));
        }
        stage_fn.body.alpha_rename(&renames);

        combined_body = RhaiExpr::Let {
            name: input_bind,
            init: Box::new(combined_body),
            body: Box::new(stage_fn.body),
            ty: stage_ret_ty.clone(),
        };
        if combined_body.node_count() > MAX_COMPILED_EXPR_NODES {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "provider `{provider_name}` composed AST exceeds {MAX_COMPILED_EXPR_NODES} nodes"
                ),
            };
        }
        cur_ty = stage_ret_ty;
        method_names.push(mc.name.as_str());
    }

    let all_param_tys: Vec<RhaiTy> = combined_params.iter().map(|(_, t)| t.clone()).collect();
    let identity = compute_script_identity(
        &provider_name,
        script,
        &all_param_tys,
        &cur_ty,
        &method_names,
    );

    RhaiCompileOutcome::Compiled(CompiledRhaiFn {
        fn_name: "evaluate".to_string(),
        params: combined_params,
        ret_ty: cur_ty,
        identity,
        body: combined_body,
    })
}

fn compile_parsed_fn(
    provider_name: &str,
    script: &str,
    parsed_fns: &[RawFn],
    fn_name: &str,
    param_types: &[RhaiTy],
    ret_ty: &RhaiTy,
    method_chain: &[&str],
) -> RhaiCompileOutcome {
    for f in parsed_fns {
        let is_target = f.name == fn_name && f.params.len() == param_types.len();
        if !is_target && SHADOWABLE_BUILTIN_METHODS.contains(&f.name.as_str()) {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "non-entry function `{}` shadows built-in Rhai method",
                    f.name
                ),
            };
        }
    }

    let matches: Vec<&RawFn> = parsed_fns
        .iter()
        .filter(|f| f.name == fn_name && f.params.len() == param_types.len())
        .collect();
    let raw_fn = match matches.as_slice() {
        [only] => *only,
        [] => {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "function `{fn_name}` with {} parameter(s) not found",
                    param_types.len()
                ),
            };
        }
        _ => {
            return RhaiCompileOutcome::Fallback {
                reason: format!(
                    "duplicate overload for function `{fn_name}` with {} parameter(s)",
                    param_types.len()
                ),
            };
        }
    };

    let mut env = BTreeMap::new();
    let mut params = Vec::with_capacity(raw_fn.params.len());
    for (pname, pty) in raw_fn.params.iter().zip(param_types.iter()) {
        if env.contains_key(pname) {
            return RhaiCompileOutcome::Fallback {
                reason: format!("duplicate parameter `{pname}` in `{fn_name}`"),
            };
        }
        env.insert(pname.clone(), pty.clone());
        params.push((pname.clone(), pty.clone()));
    }

    let body = match typecheck_expr(&raw_fn.body, &env) {
        Ok(e) => e,
        Err(reason) => return RhaiCompileOutcome::Fallback { reason },
    };
    if expr_calls_str_method_named(&body, fn_name) {
        return RhaiCompileOutcome::Fallback {
            reason: format!("entry function `{fn_name}` shadows built-in method `.{fn_name}(...)`"),
        };
    }
    let actual_ty = body.ty();
    if &actual_ty != ret_ty {
        return RhaiCompileOutcome::Fallback {
            reason: format!(
                "return type mismatch in `{fn_name}`: expected {ret_ty:?}, got {actual_ty:?}"
            ),
        };
    }
    let nodes = body.node_count();
    if nodes > MAX_COMPILED_EXPR_NODES {
        return RhaiCompileOutcome::Fallback {
            reason: format!(
                "function `{fn_name}` has {nodes} AST nodes (exceeds static cap {MAX_COMPILED_EXPR_NODES})"
            ),
        };
    }

    let identity =
        compute_script_identity(provider_name, script, param_types, ret_ty, method_chain);
    RhaiCompileOutcome::Compiled(CompiledRhaiFn {
        fn_name: fn_name.to_string(),
        params,
        ret_ty: ret_ty.clone(),
        identity,
        body,
    })
}

fn expr_calls_str_method_named(expr: &RhaiExpr, target: &str) -> bool {
    match expr {
        RhaiExpr::IntLit(_) | RhaiExpr::BoolLit(_) | RhaiExpr::StrLit(_) | RhaiExpr::Var { .. } => {
            false
        }
        RhaiExpr::Unary { expr, .. } | RhaiExpr::FieldAccess { base: expr, .. } => {
            expr_calls_str_method_named(expr, target)
        }
        RhaiExpr::Binary { left, right, .. } => {
            expr_calls_str_method_named(left, target) || expr_calls_str_method_named(right, target)
        }
        RhaiExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            expr_calls_str_method_named(cond, target)
                || expr_calls_str_method_named(then_branch, target)
                || expr_calls_str_method_named(else_branch, target)
        }
        RhaiExpr::Let { init, body, .. } => {
            expr_calls_str_method_named(init, target) || expr_calls_str_method_named(body, target)
        }
        RhaiExpr::StrMethod {
            base, method, arg, ..
        } => {
            let mname = match method {
                RhaiStrMethod::Len => "len",
                RhaiStrMethod::Contains => "contains",
                RhaiStrMethod::StartsWith => "starts_with",
                RhaiStrMethod::EndsWith => "ends_with",
            };
            mname == target
                || expr_calls_str_method_named(base, target)
                || arg
                    .as_deref()
                    .is_some_and(|a| expr_calls_str_method_named(a, target))
        }
    }
}

// ---------------------------------------------------------------------------
// Lexer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Fn,
    Let,
    If,
    Else,
    Return,
    True,
    False,
    Ident(String),
    Int {
        value: u128,
        radix: u32,
        adjacent_to_prev: bool,
    },
    Str(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Dot,
    Eq,
    EqEq,
    BangEq,
    Bang,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    AndAnd,
    OrOr,
}

const REJECTED_KEYWORDS: &[&str] = &[
    // `rhai 1.27.0` keywords (`types/token.rs` `KEYWORDS_LIST`)
    "as",
    "break",
    "catch",
    "const",
    "continue",
    "do",
    "export",
    "for",
    "import",
    "in",
    "loop",
    "private",
    "switch",
    "throw",
    "try",
    "until",
    "while",
    // `rhai 1.27.0` reserved keywords (`types/token.rs` `RESERVED_LIST`)
    "Fn",
    "async",
    "await",
    "call",
    "case",
    "curry",
    "debug",
    "default",
    "eval",
    "go",
    "goto",
    "is",
    "is_def_fn",
    "is_def_var",
    "is_shared",
    "match",
    "module",
    "new",
    "nil",
    "null",
    "package",
    "print",
    "protected",
    "public",
    "shared",
    "spawn",
    "static",
    "super",
    "sync",
    "this",
    "thread",
    "type_of",
    "use",
    "var",
    "void",
    "with",
    "yield",
    // Additional disallowed symbols/host functions
    "global",
    "fn_ptr",
    "timestamp",
    "http_get",
];

/// Matches `rhai 1.27.0` `types/token.rs::is_valid_identifier` (ASCII mode): zero or more `_`,
/// followed by at least one ASCII letter before any digit.
fn is_valid_rhai_identifier(name: &str) -> bool {
    let mut first_alphabetic = false;
    for b in name.bytes() {
        match b {
            b'_' => {}
            _ if b.is_ascii_alphabetic() => first_alphabetic = true,
            _ if !first_alphabetic => return false,
            _ if b.is_ascii_alphanumeric() => {}
            _ => return false,
        }
    }
    first_alphabetic
}

fn lex_rhai(src: &str) -> Result<Vec<Token>, String> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut prev_tok_end = 0usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Single-line comment `// ...` (terminates on LF or bare CR, matching `rhai 1.27.0`).
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            continue;
        }
        // Block comment `/* ... */` (supports nesting as in Rhai).
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth > 0 {
                return Err("unterminated block comment".to_string());
            }
            continue;
        }

        // String literal `"..."`
        if b == b'"' {
            i += 1;
            let s = lex_string_literal(src, &mut i)?;
            tokens.push(Token::Str(s));
            prev_tok_end = i;
            continue;
        }
        if b == b'`' {
            return Err("interpolated template strings are not supported".to_string());
        }
        if b == b'\'' {
            return Err("character literals are not supported".to_string());
        }

        // Numeric literal (integers only; reject floats explicitly).
        if b.is_ascii_digit() {
            let start = i;
            let adjacent_to_prev = !tokens.is_empty() && start == prev_tok_end;
            let (value, radix) = lex_int_literal(bytes, &mut i)?;
            tokens.push(Token::Int {
                value,
                radix,
                adjacent_to_prev,
            });
            prev_tok_end = i;
            continue;
        }

        // Identifier or keyword.
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &src[start..i];
            let tok = match word {
                "fn" => Token::Fn,
                "let" => Token::Let,
                "if" => Token::If,
                "else" => Token::Else,
                "return" => Token::Return,
                "true" => Token::True,
                "false" => Token::False,
                kw if REJECTED_KEYWORDS.contains(&kw) => {
                    return Err(format!("unsupported keyword or symbol `{kw}`"));
                }
                id if !is_valid_rhai_identifier(id) => {
                    return Err(format!("invalid Rhai identifier `{id}`"));
                }
                id if id.starts_with("__dw_") => {
                    return Err(format!(
                        "identifier `{id}` uses reserved compiler prefix `__dw_`"
                    ));
                }
                _ => Token::Ident(word.to_string()),
            };
            tokens.push(tok);
            prev_tok_end = i;
            continue;
        }

        // Two- and three-character operators and rejected reserved symbols.
        let next = bytes.get(i + 1).copied();
        match (b, next) {
            (b'=', Some(b'=')) if bytes.get(i + 2) == Some(&b'=') => {
                return Err("reserved operator `===` is not supported".to_string());
            }
            (b'=', Some(b'=')) => {
                tokens.push(Token::EqEq);
                i += 2;
            }
            (b'=', Some(b'>')) => return Err("unsupported operator `=>`".to_string()),
            (b'!', Some(b'=')) if bytes.get(i + 2) == Some(&b'=') => {
                return Err("reserved operator `!==` is not supported".to_string());
            }
            (b'!', Some(b'=')) => {
                tokens.push(Token::BangEq);
                i += 2;
            }
            (b'!', Some(b'.')) => return Err("reserved operator `!.` is not supported".to_string()),
            (b'<', Some(b'=')) => {
                tokens.push(Token::Le);
                i += 2;
            }
            (b'<', Some(b'<')) => return Err("bitwise shift `<<` is not supported".to_string()),
            (b'<', Some(b'-')) => return Err("reserved operator `<-` is not supported".to_string()),
            (b'<', Some(b'|')) => return Err("reserved operator `<|` is not supported".to_string()),
            (b'>', Some(b'=')) => {
                tokens.push(Token::Ge);
                i += 2;
            }
            (b'>', Some(b'>')) => return Err("bitwise shift `>>` is not supported".to_string()),
            (b'&', Some(b'&')) => {
                tokens.push(Token::AndAnd);
                i += 2;
            }
            (b'&', _) => return Err("bitwise/compound `&` is not supported".to_string()),
            (b'|', Some(b'|')) => {
                tokens.push(Token::OrOr);
                i += 2;
            }
            (b'|', _) => return Err("closures and bitwise `|` are not supported".to_string()),
            (b'+', Some(b'+')) => return Err("reserved operator `++` is not supported".to_string()),
            (b'-', Some(b'-')) => return Err("reserved operator `--` is not supported".to_string()),
            (b'-', Some(b'>')) => return Err("reserved operator `->` is not supported".to_string()),
            (b'(', Some(b'*')) => return Err("reserved symbol `(*` is not supported".to_string()),
            (b'*', Some(b')')) => return Err("reserved symbol `*)` is not supported".to_string()),
            (b'+', Some(b'='))
            | (b'-', Some(b'='))
            | (b'*', Some(b'='))
            | (b'/', Some(b'='))
            | (b'%', Some(b'=')) => {
                return Err("compound mutable assignment is not supported".to_string());
            }
            (b'*', Some(b'*')) => return Err("exponentiation `**` is not supported".to_string()),
            (b'.', Some(b'.')) => return Err("range literals are not supported".to_string()),
            (b':', Some(b':')) => return Err("module paths `::` are not supported".to_string()),
            (b'#', Some(b'{')) => return Err("object map literals are not supported".to_string()),
            (b'?', _) => {
                return Err("null-coalescing / optional chaining is not supported".to_string());
            }
            (b'[', _) | (b']', _) => {
                return Err("array literals and indexing are not supported".to_string());
            }
            (b'^', _) | (b'~', _) => return Err("bitwise operators are not supported".to_string()),
            (b'(', _) => {
                tokens.push(Token::LParen);
                i += 1;
            }
            (b')', _) => {
                tokens.push(Token::RParen);
                i += 1;
            }
            (b'{', _) => {
                tokens.push(Token::LBrace);
                i += 1;
            }
            (b'}', _) => {
                tokens.push(Token::RBrace);
                i += 1;
            }
            (b',', _) => {
                tokens.push(Token::Comma);
                i += 1;
            }
            (b';', _) => {
                tokens.push(Token::Semi);
                i += 1;
            }
            (b'.', _) => {
                tokens.push(Token::Dot);
                i += 1;
            }
            (b'=', _) => {
                tokens.push(Token::Eq);
                i += 1;
            }
            (b'!', _) => {
                tokens.push(Token::Bang);
                i += 1;
            }
            (b'<', _) => {
                tokens.push(Token::Lt);
                i += 1;
            }
            (b'>', _) => {
                tokens.push(Token::Gt);
                i += 1;
            }
            (b'+', _) => {
                tokens.push(Token::Plus);
                i += 1;
            }
            (b'-', _) => {
                tokens.push(Token::Minus);
                i += 1;
            }
            (b'*', _) => {
                tokens.push(Token::Star);
                i += 1;
            }
            (b'/', _) => {
                tokens.push(Token::Slash);
                i += 1;
            }
            (b'%', _) => {
                tokens.push(Token::Percent);
                i += 1;
            }
            _ => {
                let ch = src[i..].chars().next().unwrap_or('?');
                return Err(format!("unsupported character `{ch}` in Rhai script"));
            }
        }
        prev_tok_end = i;
    }

    Ok(tokens)
}

fn push_checked_string_char(out: &mut String, ch: char) -> Result<(), String> {
    if (ch as u32) > SMT_MAX_UNICODE_SCALAR {
        return Err(format!(
            "string literal contains Unicode scalar U+{:04X} outside SMT-LIB range 0..=0x2FFFF",
            ch as u32
        ));
    }
    if out.len().saturating_add(ch.len_utf8()) > RHAI_MAX_STRING_SIZE {
        return Err(format!(
            "string literal exceeds Rhai MAX_STRING_SIZE ({RHAI_MAX_STRING_SIZE} UTF-8 bytes)"
        ));
    }
    out.push(ch);
    Ok(())
}

fn lex_string_literal(src: &str, i: &mut usize) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::new();
    while *i < bytes.len() {
        let b = bytes[*i];
        if b == b'"' {
            *i += 1;
            if bytes.get(*i) == Some(&b'"') {
                return Err(
                    "doubled-quote escape `\"\"` inside string literal is not supported"
                        .to_string(),
                );
            }
            return Ok(out);
        }
        if b == b'\n' || b == b'\r' {
            return Err("raw unescaped newline in string literal is not supported".to_string());
        }
        if b == b'\\' {
            *i += 1;
            if *i >= bytes.len() {
                return Err("unterminated escape in string literal".to_string());
            }
            let esc = bytes[*i];
            *i += 1;
            let ch = match esc {
                b'"' => '"',
                b'\\' => '\\',
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                b'x' => {
                    let v = lex_fixed_hex(bytes, i, 2)?;
                    char::from_u32(v)
                        .ok_or_else(|| "invalid \\x escape in string literal".to_string())?
                }
                b'u' => {
                    // `rhai 1.27.0` only accepts fixed 4-digit `\uHHHH` (NOT Rust-style `\u{...}`).
                    if bytes.get(*i) == Some(&b'{') {
                        return Err(
                            "unsupported `\\u{...}` escape (rejected by Rhai 1.27)".to_string()
                        );
                    }
                    let v = lex_fixed_hex(bytes, i, 4)?;
                    char::from_u32(v)
                        .ok_or_else(|| "invalid Unicode scalar in \\u escape".to_string())?
                }
                b'0' => {
                    return Err("unsupported `\\0` escape (rejected by Rhai 1.27)".to_string());
                }
                b'\'' => {
                    return Err(
                        "unsupported `\\'` escape in double-quoted string (rejected by Rhai 1.27)"
                            .to_string(),
                    );
                }
                other => {
                    return Err(format!("unsupported string escape `\\{}`", other as char));
                }
            };
            push_checked_string_char(&mut out, ch)?;
        } else {
            let ch = src[*i..]
                .chars()
                .next()
                .ok_or_else(|| "invalid UTF-8 in string literal".to_string())?;
            push_checked_string_char(&mut out, ch)?;
            *i += ch.len_utf8();
        }
    }
    Err("unterminated string literal".to_string())
}

fn hex_digit(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some(u32::from(b - b'0')),
        b'a'..=b'f' => Some(u32::from(b - b'a' + 10)),
        b'A'..=b'F' => Some(u32::from(b - b'A' + 10)),
        _ => None,
    }
}

fn lex_fixed_hex(bytes: &[u8], i: &mut usize, len: usize) -> Result<u32, String> {
    if *i + len > bytes.len() {
        return Err("truncated hex escape in string literal".to_string());
    }
    let mut acc = 0u32;
    for _ in 0..len {
        let d =
            hex_digit(bytes[*i]).ok_or_else(|| "invalid hex digit in string escape".to_string())?;
        acc = (acc << 4) | d;
        *i += 1;
    }
    Ok(acc)
}

fn lex_int_literal(bytes: &[u8], i: &mut usize) -> Result<(u128, u32), String> {
    let (radix, prefix_len) = if bytes[*i] == b'0' && *i + 1 < bytes.len() {
        match bytes[*i + 1] {
            b'x' | b'X' => (16u32, 2usize),
            b'o' | b'O' => (8u32, 2usize),
            b'b' | b'B' => (2u32, 2usize),
            _ => (10u32, 0usize),
        }
    } else {
        (10u32, 0usize)
    };
    *i += prefix_len;
    let mut acc: u128 = 0;
    let mut saw_digit = false;
    while *i < bytes.len() {
        let b = bytes[*i];
        if b == b'_' {
            *i += 1;
            continue;
        }
        let digit = match b {
            b'0'..=b'9' => Some(u32::from(b - b'0')),
            b'a'..=b'f' => Some(u32::from(b - b'a' + 10)),
            b'A'..=b'F' => Some(u32::from(b - b'A' + 10)),
            _ => None,
        };
        if let Some(d) = digit
            && d < radix
        {
            saw_digit = true;
            acc = acc
                .checked_mul(u128::from(radix))
                .and_then(|v| v.checked_add(u128::from(d)))
                .ok_or_else(|| "integer literal overflow".to_string())?;
            *i += 1;
        } else {
            break;
        }
    }
    if !saw_digit {
        return Err("expected digits in integer literal".to_string());
    }
    // Reject floating-point literals (`1.5`, `1e5`, `1E-2`).
    if radix == 10 && *i < bytes.len() {
        if bytes[*i] == b'.' && *i + 1 < bytes.len() && bytes[*i + 1].is_ascii_digit() {
            return Err("floating-point literals are not supported".to_string());
        }
        if bytes[*i] == b'e' || bytes[*i] == b'E' {
            return Err("floating-point literals are not supported".to_string());
        }
    }
    Ok((acc, radix))
}

// ---------------------------------------------------------------------------
// Recursive-descent parser (untyped AST)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RawFn {
    name: String,
    params: Vec<String>,
    body: RawExpr,
}

#[derive(Debug, Clone)]
enum RawExpr {
    IntLit(i64),
    BoolLit(bool),
    StrLit(String),
    Var(String),
    Unary(RhaiUnOp, Box<RawExpr>),
    Binary(RhaiBinOp, Box<RawExpr>, Box<RawExpr>),
    If {
        cond: Box<RawExpr>,
        then_br: Box<RawExpr>,
        else_br: Box<RawExpr>,
    },
    Let {
        name: String,
        init: Box<RawExpr>,
        body: Box<RawExpr>,
    },
    Field {
        base: Box<RawExpr>,
        field: String,
    },
    MethodCall {
        base: Box<RawExpr>,
        method: String,
        args: Vec<RawExpr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReturnFlow {
    must_return: bool,
    may_return: bool,
}

impl ReturnFlow {
    const NONE: Self = Self {
        must_return: false,
        may_return: false,
    };

    const ALWAYS: Self = Self {
        must_return: true,
        may_return: true,
    };

    fn branch(a: Self, b: Self) -> Self {
        Self {
            must_return: a.must_return && b.must_return,
            may_return: a.may_return || b.may_return,
        }
    }
}

fn is_ambiguous_post_block_token(tok: Option<&Token>) -> bool {
    matches!(
        tok,
        Some(
            Token::Dot
                | Token::Plus
                | Token::Minus
                | Token::Star
                | Token::Slash
                | Token::Percent
                | Token::EqEq
                | Token::BangEq
                | Token::Lt
                | Token::Le
                | Token::Gt
                | Token::Ge
                | Token::AndAnd
                | Token::OrOr
                | Token::Bang
                | Token::LParen
        )
    )
}

enum SeqPrefix {
    Let {
        name: String,
        init: RawExpr,
    },
    GuardIf {
        cond: RawExpr,
        then_br: RawExpr,
        then_flow: ReturnFlow,
    },
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    node_count: usize,
    discard_counter: usize,
}

fn parse_script_functions(script: &str) -> Result<Vec<RawFn>, String> {
    let tokens = lex_rhai(script)?;
    let mut p = Parser {
        tokens,
        pos: 0,
        depth: 0,
        node_count: 0,
        discard_counter: 0,
    };
    let mut fns = Vec::new();
    let mut seen_sigs: BTreeSet<(String, usize)> = BTreeSet::new();
    while !p.is_eof() {
        if p.peek() != Some(&Token::Fn) {
            return Err("only top-level `fn` definitions are supported".to_string());
        }
        let f = p.parse_fn()?;
        if !seen_sigs.insert((f.name.clone(), f.params.len())) {
            return Err(format!(
                "duplicate function declaration `{}` with {} parameter(s)",
                f.name,
                f.params.len()
            ));
        }
        fns.push(f);
    }
    if fns.is_empty() {
        return Err("script defines no functions".to_string());
    }
    // Validate compile-time checks (e.g. `ensure_bool_expr` on `if`, `&&`, `||`) across ALL
    // functions in the script, including unused non-entry helpers, matching `rhai::Engine::compile`.
    for f in &fns {
        validate_raw_expr_compile_time(&f.body, &f.name)?;
    }
    Ok(fns)
}

fn validate_raw_expr_compile_time(root: &RawExpr, fn_name: &str) -> Result<(), String> {
    let mut stack = vec![root];
    while let Some(expr) = stack.pop() {
        match expr {
            RawExpr::IntLit(_) | RawExpr::BoolLit(_) | RawExpr::StrLit(_) | RawExpr::Var(_) => {}
            RawExpr::Unary(_, inner) | RawExpr::Field { base: inner, .. } => {
                stack.push(inner);
            }
            RawExpr::Binary(op, left, right) => {
                if matches!(op, RhaiBinOp::And | RhaiBinOp::Or) {
                    ensure_bool_raw_expr(left, fn_name)?;
                    ensure_bool_raw_expr(right, fn_name)?;
                }
                stack.push(right);
                stack.push(left);
            }
            RawExpr::If {
                cond,
                then_br,
                else_br,
            } => {
                ensure_bool_raw_expr(cond, fn_name)?;
                stack.push(else_br);
                stack.push(then_br);
                stack.push(cond);
            }
            RawExpr::Let { init, body, .. } => {
                stack.push(body);
                stack.push(init);
            }
            RawExpr::MethodCall { base, args, .. } => {
                for a in args {
                    stack.push(a);
                }
                stack.push(base);
            }
        }
    }
    Ok(())
}

/// Conservative mirror of `rhai 1.27.0` `Expr::ensure_bool_expr` applied to every `if` condition
/// and `&&`/`||` operand in every function of the script (including unused functions).
fn ensure_bool_raw_expr(expr: &RawExpr, fn_name: &str) -> Result<(), String> {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            RawExpr::IntLit(_) => {
                return Err(format!(
                    "expecting a boolean expression in `{fn_name}`, got integer literal"
                ));
            }
            RawExpr::StrLit(_) => {
                return Err(format!(
                    "expecting a boolean expression in `{fn_name}`, got string literal"
                ));
            }
            RawExpr::Unary(RhaiUnOp::Neg, _) => {
                return Err(format!(
                    "expecting a boolean expression in `{fn_name}`, got arithmetic negation"
                ));
            }
            RawExpr::Unary(RhaiUnOp::Not, inner) => {
                stack.push(inner);
            }
            RawExpr::Binary(
                RhaiBinOp::Add | RhaiBinOp::Sub | RhaiBinOp::Mul | RhaiBinOp::Div | RhaiBinOp::Rem,
                _,
                _,
            ) => {
                return Err(format!(
                    "expecting a boolean expression in `{fn_name}`, got arithmetic expression"
                ));
            }
            RawExpr::MethodCall { method, args, .. } if method == "len" && args.is_empty() => {
                return Err(format!(
                    "expecting a boolean expression in `{fn_name}`, got `.len()` integer expression"
                ));
            }
            RawExpr::Let { body, .. } => stack.push(body),
            RawExpr::If {
                then_br, else_br, ..
            } => {
                stack.push(then_br);
                stack.push(else_br);
            }
            RawExpr::BoolLit(_)
            | RawExpr::Var(_)
            | RawExpr::Binary(
                RhaiBinOp::Eq
                | RhaiBinOp::Ne
                | RhaiBinOp::Lt
                | RhaiBinOp::Le
                | RhaiBinOp::Gt
                | RhaiBinOp::Ge
                | RhaiBinOp::And
                | RhaiBinOp::Or,
                _,
                _,
            )
            | RawExpr::Field { .. }
            | RawExpr::MethodCall { .. } => {}
        }
    }
    Ok(())
}

impl Parser {
    fn is_eof(&self) -> bool {
        self.pos >= self.tokens.len()
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn peek_at(&self, offset: usize) -> Option<&Token> {
        self.tokens.get(self.pos + offset)
    }

    fn advance(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos).cloned();
        if tok.is_some() {
            self.pos += 1;
        }
        tok
    }

    fn expect_token(&mut self, expected: &Token) -> Result<(), String> {
        match self.advance() {
            Some(ref t) if t == expected => Ok(()),
            Some(other) => Err(format!("expected {expected:?}, got {other:?}")),
            None => Err(format!("expected {expected:?}, reached end of script")),
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        match self.advance() {
            Some(Token::Ident(s)) => Ok(s),
            Some(other) => Err(format!("expected identifier, got {other:?}")),
            None => Err("expected identifier, reached end of script".to_string()),
        }
    }

    fn enter(&mut self) -> Result<(), String> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(format!(
                "expression nesting exceeds maximum depth {MAX_PARSE_DEPTH}"
            ));
        }
        self.depth += 1;
        Ok(())
    }

    fn with_saved_depth<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        let saved = self.depth;
        let res = f(self);
        self.depth = saved;
        res
    }

    fn bump_node(&mut self) -> Result<(), String> {
        self.node_count = self.node_count.saturating_add(1);
        if self.node_count > MAX_COMPILED_EXPR_NODES {
            return Err(format!(
                "script AST exceeds maximum static node cap {MAX_COMPILED_EXPR_NODES}"
            ));
        }
        Ok(())
    }

    fn fresh_discard(&mut self) -> String {
        let id = self.discard_counter;
        self.discard_counter += 1;
        format!("__dw_discard_{id}")
    }

    fn parse_if_cond(&mut self) -> Result<RawExpr, String> {
        if self.peek() == Some(&Token::LBrace) {
            return Err(
                "block expression `{ ... }` is not allowed as `if` condition in Rhai 1.27"
                    .to_string(),
            );
        }
        self.parse_expr()
    }

    fn parse_fn(&mut self) -> Result<RawFn, String> {
        self.with_saved_depth(|this| {
            this.enter()?;
            this.expect_token(&Token::Fn)?;
            let name = this.expect_ident()?;
            this.expect_token(&Token::LParen)?;
            let mut params = Vec::new();
            if this.peek() != Some(&Token::RParen) {
                loop {
                    let pname = this.expect_ident()?;
                    if params.contains(&pname) {
                        return Err(format!("duplicate parameter `{pname}` in `{name}`"));
                    }
                    params.push(pname);
                    if this.peek() == Some(&Token::Comma) {
                        this.advance();
                        if this.peek() == Some(&Token::RParen) {
                            break;
                        }
                    } else {
                        break;
                    }
                }
            }
            this.expect_token(&Token::RParen)?;
            let (body, _flow) = this.parse_block(true)?;
            Ok(RawFn { name, params, body })
        })
    }

    /// Parse `{ stmt*; tail_expr? }`, returning `(expr, return_flow)`.
    ///
    /// `allow_return` is `true` only in function-tail positions so a `return` inside a
    /// sub-expression block (`let y = { return 1; };`) is rejected instead of miscompiled.
    fn parse_block(&mut self, allow_return: bool) -> Result<(RawExpr, ReturnFlow), String> {
        self.with_saved_depth(|this| {
            this.enter()?;
            this.parse_block_inner(allow_return)
        })
    }

    fn parse_block_inner(&mut self, allow_return: bool) -> Result<(RawExpr, ReturnFlow), String> {
        self.expect_token(&Token::LBrace)?;
        let res = self.parse_block_seq(allow_return)?;
        self.expect_token(&Token::RBrace)?;
        Ok(res)
    }

    fn parse_block_seq(&mut self, allow_return: bool) -> Result<(RawExpr, ReturnFlow), String> {
        let mut prefixes: Vec<SeqPrefix> = Vec::new();
        let (mut tail, mut flow) = loop {
            // Consume any stray empty semicolons.
            while self.peek() == Some(&Token::Semi) {
                self.advance();
            }
            if self.peek() == Some(&Token::RBrace) {
                return Err("block evaluates to unit `()`, which is not supported".to_string());
            }

            // `let x = init; rest` (`rhai 1.27.0`: `parse_stmt` + `parse_let` + `parse_expr`).
            if self.peek() == Some(&Token::Let) {
                self.advance();
                let name = self.expect_ident()?;
                self.expect_token(&Token::Eq)?;
                let init = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.enter()?;
                    this.parse_expr()
                })?;
                self.expect_token(&Token::Semi)?;
                self.bump_node()?;
                prefixes.push(SeqPrefix::Let { name, init });
                continue;
            }

            // `return expr;`
            if self.peek() == Some(&Token::Return) {
                if !allow_return {
                    return Err(
                        "`return` inside nested sub-expression is not supported".to_string()
                    );
                }
                self.advance();
                if matches!(self.peek(), Some(Token::Semi | Token::RBrace)) {
                    return Err("bare `return;` returning unit `()` is not supported".to_string());
                }
                let val = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.parse_expr()
                })?;
                while self.peek() == Some(&Token::Semi) {
                    self.advance();
                }
                if self.peek() != Some(&Token::RBrace) {
                    return Err(
                        "unreachable statements after `return` are not supported".to_string()
                    );
                }
                break (val, ReturnFlow::ALWAYS);
            }

            // Statement-position `{ ... }` block (self-terminated in Rhai 1.27; never rewind past `}`).
            // `rhai 1.27.0`: `parse_stmt` calls `level_up()` before entering `parse_block` (`level_up()`).
            if self.peek() == Some(&Token::LBrace) {
                let (blk, blk_flow) = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.parse_block(allow_return)
                })?;
                let has_semi = if self.peek() == Some(&Token::Semi) {
                    self.advance();
                    true
                } else {
                    false
                };
                if !has_semi && is_ambiguous_post_block_token(self.peek()) {
                    return Err(
                        "ambiguous operator or token after statement-position block `{ ... }` without `;` or parentheses"
                            .to_string(),
                    );
                }
                while self.peek() == Some(&Token::Semi) {
                    self.advance();
                }
                if self.peek() == Some(&Token::RBrace) {
                    if has_semi && !blk_flow.must_return {
                        return Err("trailing `;` yields unit `()`".to_string());
                    }
                    if blk_flow.may_return && !allow_return {
                        return Err("`return` inside nested block is not supported".to_string());
                    }
                    break (blk, blk_flow);
                }
                if blk_flow.may_return {
                    return Err(
                        "partial or dead `return` inside block before trailing statements is not supported"
                            .to_string(),
                    );
                }
                self.bump_node()?;
                let discard = self.fresh_discard();
                prefixes.push(SeqPrefix::Let {
                    name: discard,
                    init: blk,
                });
                continue;
            }

            // `if cond { ... } [else ...]` inside a block (self-terminated in Rhai 1.27; never rewind past `}`).
            // `rhai 1.27.0`: `parse_stmt` calls `level_up()` before entering `parse_if` (`level_up()`).
            if self.peek() == Some(&Token::If) {
                let (cond, then_br, then_flow, else_opt) = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.enter()?;
                    this.advance();
                    let cond = this.parse_if_cond()?;
                    let (then_br, then_flow) = this.parse_block(allow_return)?;
                    let else_opt = if this.peek() == Some(&Token::Else) {
                        this.advance();
                        Some(this.parse_else_tail(allow_return)?)
                    } else {
                        None
                    };
                    Ok((cond, then_br, then_flow, else_opt))
                })?;
                if let Some((else_br, else_flow)) = else_opt {
                    let if_flow = ReturnFlow::branch(then_flow, else_flow);
                    let has_semi = if self.peek() == Some(&Token::Semi) {
                        self.advance();
                        true
                    } else {
                        false
                    };
                    if !has_semi && is_ambiguous_post_block_token(self.peek()) {
                        return Err(
                            "ambiguous operator or token after statement-position `if`/`else` without `;` or parentheses"
                                .to_string(),
                        );
                    }
                    while self.peek() == Some(&Token::Semi) {
                        self.advance();
                    }
                    self.bump_node()?;
                    let if_expr = RawExpr::If {
                        cond: Box::new(cond),
                        then_br: Box::new(then_br),
                        else_br: Box::new(else_br),
                    };
                    if self.peek() == Some(&Token::RBrace) {
                        if has_semi && !if_flow.must_return {
                            return Err("trailing `;` yields unit `()`".to_string());
                        }
                        if if_flow.may_return && !allow_return {
                            return Err("mixed `return` in non-tail `if`/`else`".to_string());
                        }
                        break (if_expr, if_flow);
                    }
                    // Followed by more statements in the block: reject ANY `may_return` (including
                    // nested partial early `return`s inside `then_br` or `else_br`).
                    if if_flow.may_return {
                        return Err(
                            "partial or dead `return` inside `if`/`else` before trailing statements is not supported"
                                .to_string(),
                        );
                    }
                    self.bump_node()?;
                    let discard = self.fresh_discard();
                    prefixes.push(SeqPrefix::Let {
                        name: discard,
                        init: if_expr,
                    });
                    continue;
                }
                // No `else` branch: only allowed as an early-return guard followed by `rest`.
                // Reject ambiguous tokens immediately after `}` without `;` (e.g. `-9223372036854775808`
                // folds to `f64` in `rhai 1.27.0` because `}` has `is_next_unary() == false`).
                let has_semi = if self.peek() == Some(&Token::Semi) {
                    self.advance();
                    true
                } else {
                    false
                };
                if !has_semi && is_ambiguous_post_block_token(self.peek()) {
                    return Err(
                        "ambiguous operator or token after statement-position `if` without `;` or parentheses"
                            .to_string(),
                    );
                }
                while self.peek() == Some(&Token::Semi) {
                    self.advance();
                }
                if allow_return && then_flow.must_return && self.peek() != Some(&Token::RBrace) {
                    self.bump_node()?;
                    prefixes.push(SeqPrefix::GuardIf {
                        cond,
                        then_br,
                        then_flow,
                    });
                    continue;
                }
                return Err(
                    "`if` without `else` is only supported with guaranteed early `return`"
                        .to_string(),
                );
            }

            // Plain expression (either mutable reassignment -> reject, expression statement, or tail).
            // `rhai 1.27.0`: `parse_stmt` calls `level_up()` before entering `parse_expr_stmt` -> `parse_expr`.
            if matches!(self.peek(), Some(Token::Ident(_))) && self.peek_at(1) == Some(&Token::Eq) {
                return Err("mutable variable assignment `=` is not supported".to_string());
            }
            let expr = self.with_saved_depth(|this| {
                this.enter()?;
                this.parse_expr()
            })?;
            if self.peek() == Some(&Token::Eq) {
                return Err("mutable assignment `=` is not supported".to_string());
            }
            if self.peek() == Some(&Token::Semi) {
                self.advance();
                while self.peek() == Some(&Token::Semi) {
                    self.advance();
                }
                if self.peek() == Some(&Token::RBrace) {
                    return Err("trailing `;` yields unit `()`".to_string());
                }
                self.bump_node()?;
                let discard = self.fresh_discard();
                prefixes.push(SeqPrefix::Let {
                    name: discard,
                    init: expr,
                });
                continue;
            }
            break (expr, ReturnFlow::NONE);
        };

        for prefix in prefixes.into_iter().rev() {
            match prefix {
                SeqPrefix::Let { name, init } => {
                    tail = RawExpr::Let {
                        name,
                        init: Box::new(init),
                        body: Box::new(tail),
                    };
                }
                SeqPrefix::GuardIf {
                    cond,
                    then_br,
                    then_flow,
                } => {
                    tail = RawExpr::If {
                        cond: Box::new(cond),
                        then_br: Box::new(then_br),
                        else_br: Box::new(tail),
                    };
                    flow = ReturnFlow::branch(then_flow, flow);
                }
            }
        }
        Ok((tail, flow))
    }

    fn parse_else_tail(&mut self, allow_return: bool) -> Result<(RawExpr, ReturnFlow), String> {
        if self.peek() == Some(&Token::If) {
            self.with_saved_depth(|this| {
                this.enter()?;
                this.advance();
                let cond = this.parse_if_cond()?;
                let (then_br, then_flow) = this.parse_block(allow_return)?;
                if this.peek() != Some(&Token::Else) {
                    return Err("`else if` chain requires a final `else` branch".to_string());
                }
                this.advance();
                let (else_br, else_flow) = this.parse_else_tail(allow_return)?;
                this.bump_node()?;
                Ok((
                    RawExpr::If {
                        cond: Box::new(cond),
                        then_br: Box::new(then_br),
                        else_br: Box::new(else_br),
                    },
                    ReturnFlow::branch(then_flow, else_flow),
                ))
            })
        } else {
            self.parse_block(allow_return)
        }
    }

    fn parse_expr(&mut self) -> Result<RawExpr, String> {
        // Keep `depth` monotonic across all binary/postfix operator chains within one expression
        // (matching `rhai 1.27.0`'s `parse_binary_op` `settings = settings.level_up()?` even across
        // decreasing precedence chains), then restore on exit.
        self.with_saved_depth(|this| {
            this.enter()?;
            this.parse_or()
        })
    }

    fn parse_or(&mut self) -> Result<RawExpr, String> {
        let mut lhs = self.parse_and()?;
        while self.peek() == Some(&Token::OrOr) {
            self.enter()?;
            self.advance();
            let rhs = self.parse_and()?;
            self.bump_node()?;
            lhs = RawExpr::Binary(RhaiBinOp::Or, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<RawExpr, String> {
        let mut lhs = self.parse_cmp()?;
        while self.peek() == Some(&Token::AndAnd) {
            self.enter()?;
            self.advance();
            let rhs = self.parse_cmp()?;
            self.bump_node()?;
            lhs = RawExpr::Binary(RhaiBinOp::And, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<RawExpr, String> {
        let lhs = self.parse_add()?;
        let op = match self.peek() {
            Some(Token::EqEq) => RhaiBinOp::Eq,
            Some(Token::BangEq) => RhaiBinOp::Ne,
            Some(Token::Lt) => RhaiBinOp::Lt,
            Some(Token::Le) => RhaiBinOp::Le,
            Some(Token::Gt) => RhaiBinOp::Gt,
            Some(Token::Ge) => RhaiBinOp::Ge,
            _ => return Ok(lhs),
        };
        self.enter()?;
        self.advance();
        let rhs = self.parse_add()?;
        if matches!(
            self.peek(),
            Some(Token::EqEq | Token::BangEq | Token::Lt | Token::Le | Token::Gt | Token::Ge)
        ) {
            return Err("chained comparison operators are not supported".to_string());
        }
        self.bump_node()?;
        Ok(RawExpr::Binary(op, Box::new(lhs), Box::new(rhs)))
    }

    fn parse_add(&mut self) -> Result<RawExpr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(Token::Plus) => RhaiBinOp::Add,
                Some(Token::Minus) => RhaiBinOp::Sub,
                _ => break,
            };
            self.enter()?;
            self.advance();
            let rhs = self.parse_mul()?;
            self.bump_node()?;
            lhs = RawExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<RawExpr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                Some(Token::Star) => RhaiBinOp::Mul,
                Some(Token::Slash) => RhaiBinOp::Div,
                Some(Token::Percent) => RhaiBinOp::Rem,
                _ => break,
            };
            self.enter()?;
            self.advance();
            let rhs = self.parse_unary()?;
            self.bump_node()?;
            lhs = RawExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<RawExpr, String> {
        match self.peek() {
            Some(Token::Bang) => {
                self.advance();
                let inner = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.parse_unary()
                })?;
                self.bump_node()?;
                Ok(RawExpr::Unary(RhaiUnOp::Not, Box::new(inner)))
            }
            Some(Token::Minus) => {
                if self.peek_at(1) == Some(&Token::Minus) {
                    return Err("chained unary `--` is not supported".to_string());
                }
                if let Some(&Token::Int {
                    value: mag,
                    radix,
                    adjacent_to_prev,
                }) = self.peek_at(1)
                {
                    if radix != 10 {
                        return Err(
                            "negated non-decimal integer literal (`-0x`/`-0o`/`-0b`) is not supported"
                                .to_string(),
                        );
                    }
                    if self.peek_at(2) != Some(&Token::Dot) {
                        let after_closing_delim = matches!(
                            self.pos.checked_sub(1).and_then(|p| self.tokens.get(p)),
                            Some(Token::RBrace | Token::RParen)
                        );
                        // Conservatively count `parse_unary`'s `level_up()` even when `-` is
                        // adjacent to digits (matches `Token::UnaryMinus` in `rhai 1.27.0`).
                        self.with_saved_depth(Self::enter)?;
                        let min_mag = (i64::MIN as i128).unsigned_abs();
                        if mag == min_mag {
                            if !adjacent_to_prev {
                                return Err(
                                    "whitespace between `-` and `9223372036854775808` folds to float in Rhai 1.27"
                                        .to_string(),
                                );
                            }
                            if after_closing_delim {
                                return Err(
                                    "`-9223372036854775808` after closing delimiter folds to float in Rhai 1.27"
                                        .to_string(),
                                );
                            }
                            self.advance();
                            self.advance();
                            self.bump_node()?;
                            return Ok(RawExpr::IntLit(i64::MIN));
                        }
                        self.advance();
                        self.advance();
                        let pos = i64::try_from(mag)
                            .map_err(|_| format!("integer literal `-{mag}` overflows i64"))?;
                        self.bump_node()?;
                        return Ok(RawExpr::IntLit(-pos));
                    }
                }
                self.advance();
                let inner = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.parse_unary()
                })?;
                if matches!(inner, RawExpr::IntLit(i64::MIN)) {
                    return Err(
                        "unary negation of `i64::MIN` literal folds to float in Rhai 1.27"
                            .to_string(),
                    );
                }
                self.bump_node()?;
                Ok(RawExpr::Unary(RhaiUnOp::Neg, Box::new(inner)))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<RawExpr, String> {
        let mut expr = self.parse_primary()?;
        while self.peek() == Some(&Token::Dot) {
            self.enter()?;
            self.advance();
            let member = self.expect_ident()?;
            if self.peek() == Some(&Token::LParen) {
                self.advance();
                let mut args = Vec::new();
                if self.peek() != Some(&Token::RParen) {
                    // `rhai 1.27.0`: `parse_fn_call` calls `level_up()` for non-empty argument lists.
                    self.with_saved_depth(|this| {
                        this.enter()?;
                        loop {
                            args.push(this.parse_expr()?);
                            if this.peek() == Some(&Token::Comma) {
                                this.advance();
                                if this.peek() == Some(&Token::RParen) {
                                    break;
                                }
                            } else {
                                break;
                            }
                        }
                        Ok(())
                    })?;
                }
                self.expect_token(&Token::RParen)?;
                self.bump_node()?;
                expr = RawExpr::MethodCall {
                    base: Box::new(expr),
                    method: member,
                    args,
                };
            } else {
                self.bump_node()?;
                expr = RawExpr::Field {
                    base: Box::new(expr),
                    field: member,
                };
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<RawExpr, String> {
        match self.peek().cloned() {
            Some(Token::Int { value: mag, .. }) => {
                self.advance();
                let v = i64::try_from(mag)
                    .map_err(|_| format!("integer literal `{mag}` overflows i64"))?;
                self.bump_node()?;
                Ok(RawExpr::IntLit(v))
            }
            Some(Token::True) => {
                self.advance();
                self.bump_node()?;
                Ok(RawExpr::BoolLit(true))
            }
            Some(Token::False) => {
                self.advance();
                self.bump_node()?;
                Ok(RawExpr::BoolLit(false))
            }
            Some(Token::Str(s)) => {
                self.advance();
                self.bump_node()?;
                Ok(RawExpr::StrLit(s))
            }
            Some(Token::Ident(name)) => {
                self.advance();
                if self.peek() == Some(&Token::LParen) {
                    return Err(format!(
                        "function call `{name}(...)` (recursion or host/external call) is not supported"
                    ));
                }
                self.bump_node()?;
                Ok(RawExpr::Var(name))
            }
            Some(Token::LParen) => {
                self.advance();
                let inner = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.parse_expr()
                })?;
                self.expect_token(&Token::RParen)?;
                Ok(inner)
            }
            Some(Token::LBrace) => {
                // `rhai 1.27.0`: `parse_primary` calls `level_up()` before `parse_block` (`level_up()`).
                let (blk, _) = self.with_saved_depth(|this| {
                    this.enter()?;
                    this.parse_block(false)
                })?;
                Ok(blk)
            }
            Some(Token::If) => self.with_saved_depth(|this| {
                // `rhai 1.27.0`: `parse_primary` calls `level_up()` before `parse_if` (`level_up()`).
                this.enter()?;
                this.enter()?;
                this.advance();
                let cond = this.parse_if_cond()?;
                let (then_br, _) = this.parse_block(false)?;
                if this.peek() != Some(&Token::Else) {
                    return Err("`if` expression requires an `else` branch".to_string());
                }
                this.advance();
                let (else_br, _) = this.parse_else_tail(false)?;
                this.bump_node()?;
                Ok(RawExpr::If {
                    cond: Box::new(cond),
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                })
            }),
            Some(other) => Err(format!("unexpected token `{other:?}` in expression")),
            None => Err("unexpected end of script in expression".to_string()),
        }
    }
}

// ---------------------------------------------------------------------------
// Static Type Checker
// ---------------------------------------------------------------------------

fn typecheck_expr(raw: &RawExpr, env: &BTreeMap<String, RhaiTy>) -> Result<RhaiExpr, String> {
    let mut let_stack: Vec<(String, RhaiExpr)> = Vec::new();
    let mut owned_env: Option<BTreeMap<String, RhaiTy>> = None;
    let mut cur = raw;
    while let RawExpr::Let { name, init, body } = cur {
        let active_env = owned_env.as_ref().unwrap_or(env);
        let iv = typecheck_expr(init, active_env)?;
        let map = owned_env.get_or_insert_with(|| env.clone());
        map.insert(name.clone(), iv.ty());
        let_stack.push((name.clone(), iv));
        cur = body;
    }
    let env = owned_env.as_ref().unwrap_or(env);
    let mut result = match cur {
        RawExpr::IntLit(n) => Ok(RhaiExpr::IntLit(*n)),
        RawExpr::BoolLit(b) => Ok(RhaiExpr::BoolLit(*b)),
        RawExpr::StrLit(s) => Ok(RhaiExpr::StrLit(s.clone())),
        RawExpr::Var(name) => {
            let ty = env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unbound variable `{name}`"))?;
            Ok(RhaiExpr::Var {
                name: name.clone(),
                ty,
            })
        }
        RawExpr::Unary(op, inner) => {
            let e = typecheck_expr(inner, env)?;
            let ety = e.ty();
            match (op, &ety) {
                (RhaiUnOp::Not, RhaiTy::Bool) => Ok(RhaiExpr::Unary {
                    op: RhaiUnOp::Not,
                    expr: Box::new(e),
                    ty: RhaiTy::Bool,
                }),
                (RhaiUnOp::Neg, RhaiTy::Int) => {
                    if matches!(e, RhaiExpr::IntLit(i64::MIN)) {
                        return Err(
                            "unary negation of `i64::MIN` literal folds to float in Rhai 1.27"
                                .to_string(),
                        );
                    }
                    Ok(RhaiExpr::Unary {
                        op: RhaiUnOp::Neg,
                        expr: Box::new(e),
                        ty: RhaiTy::Int,
                    })
                }
                _ => Err(format!(
                    "unary operator {op:?} unsupported for type {ety:?}"
                )),
            }
        }
        RawExpr::Binary(op, left, right) => {
            let l = typecheck_expr(left, env)?;
            let r = typecheck_expr(right, env)?;
            let lt = l.ty();
            let rt = r.ty();
            match op {
                RhaiBinOp::Add
                | RhaiBinOp::Sub
                | RhaiBinOp::Mul
                | RhaiBinOp::Div
                | RhaiBinOp::Rem => {
                    if lt != RhaiTy::Int || rt != RhaiTy::Int {
                        return Err(format!(
                            "arithmetic operator {op:?} requires (Int, Int), got ({lt:?}, {rt:?})"
                        ));
                    }
                    Ok(RhaiExpr::Binary {
                        op: *op,
                        left: Box::new(l),
                        right: Box::new(r),
                        operand_ty: RhaiTy::Int,
                        ty: RhaiTy::Int,
                    })
                }
                RhaiBinOp::And | RhaiBinOp::Or => {
                    if lt != RhaiTy::Bool || rt != RhaiTy::Bool {
                        return Err(format!(
                            "logical operator {op:?} requires (Bool, Bool), got ({lt:?}, {rt:?})"
                        ));
                    }
                    Ok(RhaiExpr::Binary {
                        op: *op,
                        left: Box::new(l),
                        right: Box::new(r),
                        operand_ty: RhaiTy::Bool,
                        ty: RhaiTy::Bool,
                    })
                }
                RhaiBinOp::Eq
                | RhaiBinOp::Ne
                | RhaiBinOp::Lt
                | RhaiBinOp::Le
                | RhaiBinOp::Gt
                | RhaiBinOp::Ge => {
                    if lt != rt || !lt.is_scalar() {
                        return Err(format!(
                            "comparison {op:?} requires matching scalar types, got ({lt:?}, {rt:?})"
                        ));
                    }
                    Ok(RhaiExpr::Binary {
                        op: *op,
                        left: Box::new(l),
                        right: Box::new(r),
                        operand_ty: lt,
                        ty: RhaiTy::Bool,
                    })
                }
            }
        }
        RawExpr::If {
            cond,
            then_br,
            else_br,
        } => {
            let c = typecheck_expr(cond, env)?;
            if c.ty() != RhaiTy::Bool {
                return Err(format!("`if` condition must be Bool, got {:?}", c.ty()));
            }
            let t = typecheck_expr(then_br, env)?;
            let e = typecheck_expr(else_br, env)?;
            let tt = t.ty();
            let et = e.ty();
            if tt != et {
                return Err(format!(
                    "`if` branches have mismatched types: {tt:?} vs {et:?}"
                ));
            }
            Ok(RhaiExpr::If {
                cond: Box::new(c),
                then_branch: Box::new(t),
                else_branch: Box::new(e),
                ty: tt,
            })
        }
        RawExpr::Let { .. } => Err("internal error: unflattened `let` node".to_string()),
        RawExpr::Field { base, field } => {
            let b = typecheck_expr(base, env)?;
            let RhaiTy::Record(fields) = b.ty() else {
                return Err(format!(
                    "field access `.{field}` on non-record type {:?}",
                    b.ty()
                ));
            };
            let Some((fty, required)) = fields.get(field) else {
                return Err(format!("unknown record field `.{field}`"));
            };
            if !*required {
                return Err(format!(
                    "optional record field access `.{field}` returns unit `()` when absent in Rhai 1.27 and is not supported"
                ));
            }
            Ok(RhaiExpr::FieldAccess {
                base: Box::new(b),
                field: field.clone(),
                required: *required,
                ty: fty.clone(),
            })
        }
        RawExpr::MethodCall { base, method, args } => {
            let b = typecheck_expr(base, env)?;
            if b.ty() != RhaiTy::String {
                return Err(format!(
                    "method `.{method}(...)` is unsupported on type {:?}",
                    b.ty()
                ));
            }
            match (method.as_str(), args.as_slice()) {
                ("len", []) => Ok(RhaiExpr::StrMethod {
                    base: Box::new(b),
                    method: RhaiStrMethod::Len,
                    arg: None,
                    ty: RhaiTy::Int,
                }),
                ("contains", [a]) => {
                    let ta = typecheck_expr(a, env)?;
                    if ta.ty() != RhaiTy::String {
                        return Err(format!(
                            "`.contains` requires String argument, got {:?}",
                            ta.ty()
                        ));
                    }
                    Ok(RhaiExpr::StrMethod {
                        base: Box::new(b),
                        method: RhaiStrMethod::Contains,
                        arg: Some(Box::new(ta)),
                        ty: RhaiTy::Bool,
                    })
                }
                ("starts_with", [a]) => {
                    let ta = typecheck_expr(a, env)?;
                    if ta.ty() != RhaiTy::String {
                        return Err(format!(
                            "`.starts_with` requires String argument, got {:?}",
                            ta.ty()
                        ));
                    }
                    Ok(RhaiExpr::StrMethod {
                        base: Box::new(b),
                        method: RhaiStrMethod::StartsWith,
                        arg: Some(Box::new(ta)),
                        ty: RhaiTy::Bool,
                    })
                }
                ("ends_with", [a]) => {
                    let ta = typecheck_expr(a, env)?;
                    if ta.ty() != RhaiTy::String {
                        return Err(format!(
                            "`.ends_with` requires String argument, got {:?}",
                            ta.ty()
                        ));
                    }
                    Ok(RhaiExpr::StrMethod {
                        base: Box::new(b),
                        method: RhaiStrMethod::EndsWith,
                        arg: Some(Box::new(ta)),
                        ty: RhaiTy::Bool,
                    })
                }
                _ => Err(format!(
                    "unsupported string method `.{method}` with {} argument(s)",
                    args.len()
                )),
            }
        }
    }?;
    let ty = result.ty();
    for (name, init) in let_stack.into_iter().rev() {
        result = RhaiExpr::Let {
            name,
            init: Box::new(init),
            body: Box::new(result),
            ty: ty.clone(),
        };
    }
    Ok(result)
}

// ---------------------------------------------------------------------------
// SMT-LIB2 Codegen
// ---------------------------------------------------------------------------

/// Symbolic argument passed into [`emit_rhai_fn_smt`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RhaiSmtArg {
    Int(String),
    Bool(String),
    String(String),
    /// Record fields mapped to `(value, optional_presence_bool_smt)`.
    /// Required fields pass `None` (treated as `"true"`).
    Record(BTreeMap<String, (RhaiSmtArg, Option<String>)>),
}

/// SMT-LIB2 output pair `(val_smt, err_smt)` for a compiled Rhai function invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledRhaiSmt {
    pub val_smt: String,
    pub err_smt: String,
    pub identity: String,
}

#[derive(Debug, Clone)]
struct SmtPair {
    val: RhaiSmtArg,
    err: String,
}

/// Return `true` when `compiled` contains a non-constant integer division or remainder and
/// operates strictly over scalar `Int` / `Bool` values so emitting native 64-bit bitvectors
/// (`bvsdiv` / `bvsrem`) avoids `cvc5`'s nonlinear `Int`/`int2bv` stall.
pub fn rhai_fn_prefers_bv64(compiled: &CompiledRhaiFn) -> bool {
    fn is_scalar_bv_ty(ty: &RhaiTy) -> bool {
        matches!(ty, RhaiTy::Int | RhaiTy::Bool)
    }
    if !is_scalar_bv_ty(&compiled.ret_ty)
        || !compiled.params.iter().all(|(_, ty)| is_scalar_bv_ty(ty))
    {
        return false;
    }
    let mut stack = vec![&compiled.body];
    let mut has_sym_div_rem = false;
    while let Some(expr) = stack.pop() {
        if !is_scalar_bv_ty(&expr.ty()) {
            return false;
        }
        match expr {
            RhaiExpr::IntLit(_) | RhaiExpr::BoolLit(_) | RhaiExpr::Var { .. } => {}
            RhaiExpr::StrLit(_) | RhaiExpr::FieldAccess { .. } | RhaiExpr::StrMethod { .. } => {
                return false;
            }
            RhaiExpr::Unary { expr, .. } => stack.push(expr),
            RhaiExpr::Binary {
                op,
                left,
                right,
                operand_ty,
                ..
            } => {
                if !is_scalar_bv_ty(operand_ty) {
                    return false;
                }
                if matches!(op, RhaiBinOp::Div | RhaiBinOp::Rem)
                    && !matches!(right.as_ref(), RhaiExpr::IntLit(_))
                {
                    has_sym_div_rem = true;
                }
                stack.push(left);
                stack.push(right);
            }
            RhaiExpr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(cond);
                stack.push(then_branch);
                stack.push(else_branch);
            }
            RhaiExpr::Let { init, body, .. } => {
                stack.push(init);
                stack.push(body);
            }
        }
    }
    has_sym_div_rem
}

fn bv64_lit(v: i64) -> String {
    format!("(_ bv{} 64)", v as u64)
}

/// Emit pure 64-bit two's-complement bitvector / `Bool` SMT-LIB2 definitions for `compiled`
/// when all `Int` arguments are provided as `(_ BitVec 64)` terms (`RhaiSmtArg::Int(bv_smt)`).
///
/// Overflow checks match checked `i64` arithmetic exactly; `bvsdiv` and `bvsrem` truncate toward
/// zero matching Rust/Rhai `i64::checked_div` and `i64::checked_rem`.
pub fn try_emit_rhai_fn_bv64_smt(
    compiled: &CompiledRhaiFn,
    bv_arg_vals: &[RhaiSmtArg],
    em: &mut SmtEmitter,
    tag: &str,
) -> Option<CompiledRhaiSmt> {
    if bv_arg_vals.len() != compiled.params.len() {
        return None;
    }
    let mut env: BTreeMap<String, (String, RhaiTy)> = BTreeMap::new();
    for ((pname, pty), arg) in compiled.params.iter().zip(bv_arg_vals.iter()) {
        match (pty, arg) {
            (RhaiTy::Int, RhaiSmtArg::Int(bv)) => {
                env.insert(pname.clone(), (bv.clone(), RhaiTy::Int));
            }
            (RhaiTy::Bool, RhaiSmtArg::Bool(b)) => {
                env.insert(pname.clone(), (b.clone(), RhaiTy::Bool));
            }
            _ => return None,
        }
    }
    let (val_smt, err_smt) = emit_bv64_expr(&compiled.body, &mut env, em, tag)?;
    Some(CompiledRhaiSmt {
        val_smt,
        err_smt,
        identity: compiled.identity.clone(),
    })
}

fn restore_env_binding<V>(env: &mut BTreeMap<String, V>, name: &str, prev: Option<V>) {
    match prev {
        Some(old) => {
            env.insert(name.to_string(), old);
        }
        None => {
            env.remove(name);
        }
    }
}

fn emit_bv64_expr(
    expr: &RhaiExpr,
    env: &mut BTreeMap<String, (String, RhaiTy)>,
    em: &mut SmtEmitter,
    tag: &str,
) -> Option<(String, String)> {
    const BV64_MIN: &str = "#x8000000000000000";
    const BV64_NEG_ONE: &str = "#xffffffffffffffff";
    const BV64_ZERO: &str = "(_ bv0 64)";
    const BV64_ONE: &str = "(_ bv1 64)";

    match expr {
        RhaiExpr::IntLit(v) => Some((bv64_lit(*v), "false".to_string())),
        RhaiExpr::BoolLit(b) => Some((
            if *b { "true" } else { "false" }.to_string(),
            "false".to_string(),
        )),
        RhaiExpr::Var { name, .. } => env.get(name).map(|(s, _)| (s.clone(), "false".to_string())),
        RhaiExpr::StrLit(_) | RhaiExpr::FieldAccess { .. } | RhaiExpr::StrMethod { .. } => None,
        RhaiExpr::Unary { op, expr, .. } => {
            let (inner_v, inner_e) = emit_bv64_expr(expr, env, em, tag)?;
            match op {
                RhaiUnOp::Not => Some((format!("(not {inner_v})"), inner_e)),
                RhaiUnOp::Neg => {
                    let ovf = format!("(= {inner_v} {BV64_MIN})");
                    let err = em.define_fun(
                        &format!("{tag}_bnerr"),
                        "Bool",
                        &smt_or_many(&[&inner_e, &ovf]),
                    );
                    let val = em.define_fun(
                        &format!("{tag}_bnval"),
                        "(_ BitVec 64)",
                        &format!("(ite {err} {BV64_ZERO} (bvneg {inner_v}))"),
                    );
                    Some((val, err))
                }
            }
        }
        RhaiExpr::Binary {
            op,
            left,
            right,
            operand_ty,
            ..
        } => {
            let (lv, le) = emit_bv64_expr(left, env, em, tag)?;
            match op {
                RhaiBinOp::And => {
                    let (rv, re) = emit_bv64_expr(right, env, em, tag)?;
                    let rhs_guard = smt_and_many(&[&lv, &re]);
                    let err = em.define_fun(
                        &format!("{tag}_baerr"),
                        "Bool",
                        &smt_or_many(&[&le, &rhs_guard]),
                    );
                    let val =
                        em.define_fun(&format!("{tag}_baval"), "Bool", &smt_and_many(&[&lv, &rv]));
                    return Some((val, err));
                }
                RhaiBinOp::Or => {
                    let (rv, re) = emit_bv64_expr(right, env, em, tag)?;
                    let not_l = format!("(not {lv})");
                    let rhs_guard = smt_and_many(&[&not_l, &re]);
                    let err = em.define_fun(
                        &format!("{tag}_boerr"),
                        "Bool",
                        &smt_or_many(&[&le, &rhs_guard]),
                    );
                    let val =
                        em.define_fun(&format!("{tag}_boval"), "Bool", &smt_or_many(&[&lv, &rv]));
                    return Some((val, err));
                }
                _ => {}
            }
            let (rv, re) = emit_bv64_expr(right, env, em, tag)?;
            let base_err = smt_or_many(&[&le, &re]);
            match op {
                RhaiBinOp::Add | RhaiBinOp::Sub => {
                    let bv_op = if matches!(op, RhaiBinOp::Add) {
                        "bvadd"
                    } else {
                        "bvsub"
                    };
                    let ext = em.define_fun(
                        &format!("{tag}_bext"),
                        "(_ BitVec 65)",
                        &format!("({bv_op} ((_ sign_extend 1) {lv}) ((_ sign_extend 1) {rv}))"),
                    );
                    let ovf =
                        format!("(distinct ((_ extract 64 64) {ext}) ((_ extract 63 63) {ext}))");
                    let err = em.define_fun(
                        &format!("{tag}_boerr"),
                        "Bool",
                        &smt_or_many(&[&base_err, &ovf]),
                    );
                    let val = em.define_fun(
                        &format!("{tag}_boval"),
                        "(_ BitVec 64)",
                        &format!("(ite {err} {BV64_ZERO} ((_ extract 63 0) {ext}))"),
                    );
                    Some((val, err))
                }
                RhaiBinOp::Mul => {
                    let prod = em.define_fun(
                        &format!("{tag}_bprod"),
                        "(_ BitVec 128)",
                        &format!("(bvmul ((_ sign_extend 64) {lv}) ((_ sign_extend 64) {rv}))"),
                    );
                    let lo = format!("((_ extract 63 0) {prod})");
                    let ovf = format!("(distinct ((_ sign_extend 64) {lo}) {prod})");
                    let err = em.define_fun(
                        &format!("{tag}_bmerr"),
                        "Bool",
                        &smt_or_many(&[&base_err, &ovf]),
                    );
                    let val = em.define_fun(
                        &format!("{tag}_bmval"),
                        "(_ BitVec 64)",
                        &format!("(ite {err} {BV64_ZERO} {lo})"),
                    );
                    Some((val, err))
                }
                RhaiBinOp::Div | RhaiBinOp::Rem => {
                    let div_zero = format!("(= {rv} {BV64_ZERO})");
                    let min_ovf = format!("(and (= {lv} {BV64_MIN}) (= {rv} {BV64_NEG_ONE}))");
                    let bad_div = smt_or_many(&[&div_zero, &min_ovf]);
                    let err = em.define_fun(
                        &format!("{tag}_bderr"),
                        "Bool",
                        &smt_or_many(&[&base_err, &bad_div]),
                    );
                    let safe_r = em.define_fun(
                        &format!("{tag}_bsr"),
                        "(_ BitVec 64)",
                        &format!("(ite {bad_div} {BV64_ONE} {rv})"),
                    );
                    let bv_op = if matches!(op, RhaiBinOp::Div) {
                        "bvsdiv"
                    } else {
                        "bvsrem"
                    };
                    let val = em.define_fun(
                        &format!("{tag}_bdval"),
                        "(_ BitVec 64)",
                        &format!("(ite {err} {BV64_ZERO} ({bv_op} {lv} {safe_r}))"),
                    );
                    Some((val, err))
                }
                RhaiBinOp::Eq => Some((format!("(= {lv} {rv})"), base_err)),
                RhaiBinOp::Ne => Some((format!("(distinct {lv} {rv})"), base_err)),
                RhaiBinOp::Lt | RhaiBinOp::Le | RhaiBinOp::Gt | RhaiBinOp::Ge => {
                    if !matches!(operand_ty, RhaiTy::Int) {
                        return None;
                    }
                    let cmp = match op {
                        RhaiBinOp::Lt => "bvslt",
                        RhaiBinOp::Le => "bvsle",
                        RhaiBinOp::Gt => "bvsgt",
                        RhaiBinOp::Ge => "bvsge",
                        _ => return None,
                    };
                    Some((format!("({cmp} {lv} {rv})"), base_err))
                }
                RhaiBinOp::And | RhaiBinOp::Or => None,
            }
        }
        RhaiExpr::If {
            cond,
            then_branch,
            else_branch,
            ty,
        } => {
            let (cv, ce) = emit_bv64_expr(cond, env, em, tag)?;
            let (tv, te) = emit_bv64_expr(then_branch, env, em, tag)?;
            let (ev, ee) = emit_bv64_expr(else_branch, env, em, tag)?;
            let sort = match ty {
                RhaiTy::Int => "(_ BitVec 64)",
                RhaiTy::Bool => "Bool",
                _ => return None,
            };
            let branch_err = format!("(ite {cv} {te} {ee})");
            let err = em.define_fun(
                &format!("{tag}_bierr"),
                "Bool",
                &smt_or_many(&[&ce, &branch_err]),
            );
            let val = em.define_fun(
                &format!("{tag}_bival"),
                sort,
                &format!("(ite {cv} {tv} {ev})"),
            );
            Some((val, err))
        }
        RhaiExpr::Let {
            name, init, body, ..
        } => {
            let (iv, ie) = emit_bv64_expr(init, env, em, tag)?;
            let prev = env.insert(name.clone(), (iv, init.ty()));
            let body_res = emit_bv64_expr(body, env, em, tag);
            restore_env_binding(env, name, prev);
            let (bv, be) = body_res?;
            let err = em.define_fun(&format!("{tag}_blerr"), "Bool", &smt_or_many(&[&ie, &be]));
            Some((bv, err))
        }
    }
}

/// Emit pure SMT-LIB2 `(val, err)` definitions for `compiled` applied to `arg_vals`.
///
/// Checked `i64` arithmetic guards overflow against `[i64::MIN, i64::MAX]`, division and
/// remainder use exact truncating-toward-zero semantics, and short-circuit `&&`/`||` plus
/// `if`/`else` isolate errors in unexecuted branches.
pub fn emit_rhai_fn_smt(
    compiled: &CompiledRhaiFn,
    arg_vals: &[RhaiSmtArg],
    em: &mut SmtEmitter,
    tag: &str,
) -> CompiledRhaiSmt {
    let mut env: BTreeMap<String, RhaiSmtArg> = BTreeMap::new();
    for (idx, (pname, pty)) in compiled.params.iter().enumerate() {
        let arg = arg_vals
            .get(idx)
            .cloned()
            .unwrap_or_else(|| default_smt_arg(pty));
        env.insert(pname.clone(), arg);
    }

    let pair = if arg_vals.len() != compiled.params.len() {
        em.note_unsupported(format!(
            "Rhai SMT codegen arity mismatch for `{}`: expected {}, got {}",
            compiled.fn_name,
            compiled.params.len(),
            arg_vals.len()
        ));
        SmtPair {
            val: default_smt_arg(&compiled.ret_ty),
            err: "true".to_string(),
        }
    } else {
        emit_expr_smt(&compiled.body, &mut env, em, tag)
    };

    let err_smt = em.define_fun(&format!("{tag}_err"), "Bool", &pair.err);
    let val_smt = match pair.val {
        RhaiSmtArg::Int(s) => em.define_fun(&format!("{tag}_val"), "Int", &s),
        RhaiSmtArg::Bool(s) => em.define_fun(&format!("{tag}_val"), "Bool", &s),
        RhaiSmtArg::String(s) => em.define_fun(&format!("{tag}_val"), "String", &s),
        RhaiSmtArg::Record(_) => {
            em.note_unsupported(format!(
                "Rhai SMT scalar projection requested for record-returning `{}`",
                compiled.fn_name
            ));
            String::new()
        }
    };

    CompiledRhaiSmt {
        val_smt,
        err_smt,
        identity: compiled.identity.clone(),
    }
}

fn default_smt_arg(ty: &RhaiTy) -> RhaiSmtArg {
    match ty {
        RhaiTy::Int => RhaiSmtArg::Int("0".to_string()),
        RhaiTy::Bool => RhaiSmtArg::Bool("false".to_string()),
        RhaiTy::String => RhaiSmtArg::String(smt_str("")),
        RhaiTy::Record(fields) => {
            let mut m = BTreeMap::new();
            for (k, (fty, req)) in fields {
                let pres = if *req {
                    None
                } else {
                    Some("false".to_string())
                };
                m.insert(k.clone(), (default_smt_arg(fty), pres));
            }
            RhaiSmtArg::Record(m)
        }
    }
}

fn as_int_smt(arg: &RhaiSmtArg) -> Option<&str> {
    match arg {
        RhaiSmtArg::Int(s) => Some(s.as_str()),
        _ => None,
    }
}

fn as_bool_smt(arg: &RhaiSmtArg) -> Option<&str> {
    match arg {
        RhaiSmtArg::Bool(s) => Some(s.as_str()),
        _ => None,
    }
}

fn as_str_smt(arg: &RhaiSmtArg) -> Option<&str> {
    match arg {
        RhaiSmtArg::String(s) => Some(s.as_str()),
        _ => None,
    }
}

fn smt_not(e: &str) -> String {
    if e == "true" {
        "false".to_string()
    } else if e == "false" {
        "true".to_string()
    } else {
        format!("(not {e})")
    }
}

fn smt_ite(cond: &str, t: &str, e: &str) -> String {
    if cond == "true" {
        t.to_string()
    } else if cond == "false" || t == e {
        e.to_string()
    } else {
        format!("(ite {cond} {t} {e})")
    }
}

fn ite_smt_arg(
    cond: &str,
    t: &RhaiSmtArg,
    e: &RhaiSmtArg,
    em: &mut SmtEmitter,
    tag: &str,
) -> RhaiSmtArg {
    match (t, e) {
        (RhaiSmtArg::Int(ts), RhaiSmtArg::Int(es)) => {
            RhaiSmtArg::Int(em.define_fun(&format!("{tag}_itei"), "Int", &smt_ite(cond, ts, es)))
        }
        (RhaiSmtArg::Bool(ts), RhaiSmtArg::Bool(es)) => {
            RhaiSmtArg::Bool(em.define_fun(&format!("{tag}_iteb"), "Bool", &smt_ite(cond, ts, es)))
        }
        (RhaiSmtArg::String(ts), RhaiSmtArg::String(es)) => RhaiSmtArg::String(em.define_fun(
            &format!("{tag}_ites"),
            "String",
            &smt_ite(cond, ts, es),
        )),
        (RhaiSmtArg::Record(tm), RhaiSmtArg::Record(em_map)) => {
            let mut merged = BTreeMap::new();
            for (k, (tv, tp)) in tm {
                if let Some((ev, ep)) = em_map.get(k) {
                    let mv = ite_smt_arg(cond, tv, ev, em, tag);
                    let mp = match (tp, ep) {
                        (None, None) => None,
                        (a, b) => {
                            let ap = a.as_deref().unwrap_or("true");
                            let bp = b.as_deref().unwrap_or("true");
                            Some(em.define_fun(
                                &format!("{tag}_itep"),
                                "Bool",
                                &smt_ite(cond, ap, bp),
                            ))
                        }
                    };
                    merged.insert(k.clone(), (mv, mp));
                }
            }
            RhaiSmtArg::Record(merged)
        }
        _ => t.clone(),
    }
}

fn emit_expr_smt(
    expr: &RhaiExpr,
    env: &mut BTreeMap<String, RhaiSmtArg>,
    em: &mut SmtEmitter,
    tag: &str,
) -> SmtPair {
    match expr {
        RhaiExpr::IntLit(n) => SmtPair {
            val: RhaiSmtArg::Int(smt_int(*n)),
            err: "false".to_string(),
        },
        RhaiExpr::BoolLit(b) => SmtPair {
            val: RhaiSmtArg::Bool(b.to_string()),
            err: "false".to_string(),
        },
        RhaiExpr::StrLit(s) => {
            if s.chars().any(|c| (c as u32) > SMT_MAX_UNICODE_SCALAR) {
                em.note_unsupported(
                    "Rhai string literal contains Unicode scalar outside SMT-LIB range 0..=0x2FFFF",
                );
            }
            SmtPair {
                val: RhaiSmtArg::String(smt_str(s)),
                err: "false".to_string(),
            }
        }
        RhaiExpr::Var { name, ty } => match env.get(name) {
            Some(v) => SmtPair {
                val: v.clone(),
                err: "false".to_string(),
            },
            None => SmtPair {
                val: default_smt_arg(ty),
                err: "true".to_string(),
            },
        },
        RhaiExpr::Unary { op, expr, ty } => {
            let inner = emit_expr_smt(expr, env, em, tag);
            match op {
                RhaiUnOp::Not => {
                    let Some(bs) = as_bool_smt(&inner.val) else {
                        return SmtPair {
                            val: default_smt_arg(ty),
                            err: "true".to_string(),
                        };
                    };
                    let v = em.define_fun(
                        &format!("{tag}_not"),
                        "Bool",
                        &smt_ite(&inner.err, "false", &smt_not(bs)),
                    );
                    SmtPair {
                        val: RhaiSmtArg::Bool(v),
                        err: inner.err,
                    }
                }
                RhaiUnOp::Neg => {
                    let Some(is) = as_int_smt(&inner.val) else {
                        return SmtPair {
                            val: default_smt_arg(ty),
                            err: "true".to_string(),
                        };
                    };
                    // Checked i64::MIN negation overflow.
                    let ovf = format!("(= {is} {I64_MIN_STR})");
                    let err = em.define_fun(
                        &format!("{tag}_neg_e"),
                        "Bool",
                        &smt_or_many(&[&inner.err, &ovf]),
                    );
                    let neg_expr = format!("(- {is})");
                    let v =
                        em.define_fun(&format!("{tag}_neg"), "Int", &smt_ite(&err, "0", &neg_expr));
                    SmtPair {
                        val: RhaiSmtArg::Int(v),
                        err,
                    }
                }
            }
        }
        RhaiExpr::Binary {
            op: RhaiBinOp::And,
            left,
            right,
            ..
        } => {
            // Short-circuit `&&`: when `lhs == false` (with `!lhs.err`), RHS error MUST NOT propagate.
            let l = emit_expr_smt(left, env, em, tag);
            let r = emit_expr_smt(right, env, em, tag);
            let (Some(lv), Some(rv)) = (as_bool_smt(&l.val), as_bool_smt(&r.val)) else {
                return SmtPair {
                    val: RhaiSmtArg::Bool("false".to_string()),
                    err: "true".to_string(),
                };
            };
            let rhs_err_live = smt_and_many(&[lv, &r.err]);
            let err = em.define_fun(
                &format!("{tag}_and_e"),
                "Bool",
                &smt_or_many(&[&l.err, &rhs_err_live]),
            );
            let val = em.define_fun(
                &format!("{tag}_and"),
                "Bool",
                &smt_and_many(&[&smt_not(&l.err), lv, &smt_not(&r.err), rv]),
            );
            SmtPair {
                val: RhaiSmtArg::Bool(val),
                err,
            }
        }
        RhaiExpr::Binary {
            op: RhaiBinOp::Or,
            left,
            right,
            ..
        } => {
            // Short-circuit `||`: when `lhs == true` (with `!lhs.err`), RHS error MUST NOT propagate.
            let l = emit_expr_smt(left, env, em, tag);
            let r = emit_expr_smt(right, env, em, tag);
            let (Some(lv), Some(rv)) = (as_bool_smt(&l.val), as_bool_smt(&r.val)) else {
                return SmtPair {
                    val: RhaiSmtArg::Bool("false".to_string()),
                    err: "true".to_string(),
                };
            };
            let rhs_err_live = smt_and_many(&[&smt_not(lv), &r.err]);
            let err = em.define_fun(
                &format!("{tag}_or_e"),
                "Bool",
                &smt_or_many(&[&l.err, &rhs_err_live]),
            );
            let rhs_ok_val = smt_ite(&r.err, "false", rv);
            let val_expr = smt_ite(&l.err, "false", &smt_ite(lv, "true", &rhs_ok_val));
            let val = em.define_fun(&format!("{tag}_or"), "Bool", &val_expr);
            SmtPair {
                val: RhaiSmtArg::Bool(val),
                err,
            }
        }
        RhaiExpr::Binary {
            op,
            left,
            right,
            operand_ty,
            ty,
        } => {
            let l = emit_expr_smt(left, env, em, tag);
            let r = emit_expr_smt(right, env, em, tag);
            let base_err = smt_or_many(&[&l.err, &r.err]);
            match op {
                RhaiBinOp::Add | RhaiBinOp::Sub | RhaiBinOp::Mul => {
                    let (Some(a), Some(b)) = (as_int_smt(&l.val), as_int_smt(&r.val)) else {
                        return SmtPair {
                            val: default_smt_arg(ty),
                            err: "true".to_string(),
                        };
                    };
                    let sym = match op {
                        RhaiBinOp::Sub => "-",
                        RhaiBinOp::Mul => "*",
                        _ => "+",
                    };
                    let raw =
                        em.define_fun(&format!("{tag}_araw"), "Int", &format!("({sym} {a} {b})"));
                    let ovf = format!("(or (< {raw} {I64_MIN_STR}) (> {raw} {I64_MAX_STR}))");
                    let err = em.define_fun(
                        &format!("{tag}_aerr"),
                        "Bool",
                        &smt_or_many(&[&base_err, &ovf]),
                    );
                    let val =
                        em.define_fun(&format!("{tag}_aval"), "Int", &smt_ite(&err, "0", &raw));
                    SmtPair {
                        val: RhaiSmtArg::Int(val),
                        err,
                    }
                }
                RhaiBinOp::Div | RhaiBinOp::Rem => {
                    let (Some(a), Some(b)) = (as_int_smt(&l.val), as_int_smt(&r.val)) else {
                        return SmtPair {
                            val: default_smt_arg(ty),
                            err: "true".to_string(),
                        };
                    };
                    // Checked div-by-zero AND i64::MIN / -1 (and i64::MIN % -1) overflow.
                    let div_zero = format!("(= {b} 0)");
                    let min_ovf = format!("(and (= {a} {I64_MIN_STR}) (= {b} (- 1)))");
                    let err = em.define_fun(
                        &format!("{tag}_derr"),
                        "Bool",
                        &smt_or_many(&[&base_err, &div_zero, &min_ovf]),
                    );
                    // Exact truncating-toward-zero semantics over non-negative magnitudes
                    // (avoids SMT-LIB Euclidean div/mod sign mismatch for negative operands).
                    let abs_a = em.define_fun(
                        &format!("{tag}_absa"),
                        "Int",
                        &format!("(ite (< {a} 0) (- {a}) {a})"),
                    );
                    let abs_b = em.define_fun(
                        &format!("{tag}_absb"),
                        "Int",
                        &format!("(ite (< {b} 0) (- {b}) {b})"),
                    );
                    let safe_b = em.define_fun(
                        &format!("{tag}_safeb"),
                        "Int",
                        &format!("(ite (= {b} 0) 1 {abs_b})"),
                    );
                    let raw = if matches!(op, RhaiBinOp::Div) {
                        let q_mag = em.define_fun(
                            &format!("{tag}_qmag"),
                            "Int",
                            &format!("(div {abs_a} {safe_b})"),
                        );
                        let same_sign = format!("(= (>= {a} 0) (>= {b} 0))");
                        em.define_fun(
                            &format!("{tag}_tdiv"),
                            "Int",
                            &format!("(ite {same_sign} {q_mag} (- {q_mag}))"),
                        )
                    } else {
                        let r_mag = em.define_fun(
                            &format!("{tag}_rmag"),
                            "Int",
                            &format!("(mod {abs_a} {safe_b})"),
                        );
                        em.define_fun(
                            &format!("{tag}_trem"),
                            "Int",
                            &format!("(ite (< {a} 0) (- {r_mag}) {r_mag})"),
                        )
                    };
                    let val =
                        em.define_fun(&format!("{tag}_dval"), "Int", &smt_ite(&err, "0", &raw));
                    SmtPair {
                        val: RhaiSmtArg::Int(val),
                        err,
                    }
                }
                RhaiBinOp::Eq
                | RhaiBinOp::Ne
                | RhaiBinOp::Lt
                | RhaiBinOp::Le
                | RhaiBinOp::Gt
                | RhaiBinOp::Ge => {
                    let cmp_expr = match operand_ty {
                        RhaiTy::Int => {
                            let (Some(a), Some(b)) = (as_int_smt(&l.val), as_int_smt(&r.val))
                            else {
                                return SmtPair {
                                    val: RhaiSmtArg::Bool("false".to_string()),
                                    err: "true".to_string(),
                                };
                            };
                            match op {
                                RhaiBinOp::Eq => format!("(= {a} {b})"),
                                RhaiBinOp::Ne => format!("(not (= {a} {b}))"),
                                RhaiBinOp::Lt => format!("(< {a} {b})"),
                                RhaiBinOp::Le => format!("(<= {a} {b})"),
                                RhaiBinOp::Gt => format!("(> {a} {b})"),
                                RhaiBinOp::Ge => format!("(>= {a} {b})"),
                                _ => "false".to_string(),
                            }
                        }
                        RhaiTy::String => {
                            let (Some(a), Some(b)) = (as_str_smt(&l.val), as_str_smt(&r.val))
                            else {
                                return SmtPair {
                                    val: RhaiSmtArg::Bool("false".to_string()),
                                    err: "true".to_string(),
                                };
                            };
                            match op {
                                RhaiBinOp::Eq => format!("(= {a} {b})"),
                                RhaiBinOp::Ne => format!("(not (= {a} {b}))"),
                                RhaiBinOp::Lt => format!("(str.< {a} {b})"),
                                RhaiBinOp::Le => format!("(str.<= {a} {b})"),
                                RhaiBinOp::Gt => format!("(str.< {b} {a})"),
                                RhaiBinOp::Ge => format!("(str.<= {b} {a})"),
                                _ => "false".to_string(),
                            }
                        }
                        RhaiTy::Bool => {
                            let (Some(a), Some(b)) = (as_bool_smt(&l.val), as_bool_smt(&r.val))
                            else {
                                return SmtPair {
                                    val: RhaiSmtArg::Bool("false".to_string()),
                                    err: "true".to_string(),
                                };
                            };
                            match op {
                                RhaiBinOp::Eq => format!("(= {a} {b})"),
                                RhaiBinOp::Ne => format!("(not (= {a} {b}))"),
                                RhaiBinOp::Lt => format!("(and (not {a}) {b})"),
                                RhaiBinOp::Le => format!("(=> {a} {b})"),
                                RhaiBinOp::Gt => format!("(and {a} (not {b}))"),
                                RhaiBinOp::Ge => format!("(=> {b} {a})"),
                                _ => "false".to_string(),
                            }
                        }
                        RhaiTy::Record(_) => {
                            return SmtPair {
                                val: RhaiSmtArg::Bool("false".to_string()),
                                err: "true".to_string(),
                            };
                        }
                    };
                    let err = em.define_fun(&format!("{tag}_ce"), "Bool", &base_err);
                    let val = em.define_fun(
                        &format!("{tag}_cv"),
                        "Bool",
                        &smt_ite(&err, "false", &cmp_expr),
                    );
                    SmtPair {
                        val: RhaiSmtArg::Bool(val),
                        err,
                    }
                }
                RhaiBinOp::And | RhaiBinOp::Or => SmtPair {
                    val: RhaiSmtArg::Bool("false".to_string()),
                    err: "true".to_string(),
                },
            }
        }
        RhaiExpr::If {
            cond,
            then_branch,
            else_branch,
            ty,
        } => {
            // Unexecuted branch error MUST NOT propagate.
            let c = emit_expr_smt(cond, env, em, tag);
            let Some(cv) = as_bool_smt(&c.val) else {
                return SmtPair {
                    val: default_smt_arg(ty),
                    err: "true".to_string(),
                };
            };
            let t = emit_expr_smt(then_branch, env, em, tag);
            let e = emit_expr_smt(else_branch, env, em, tag);
            let branch_err = smt_ite(cv, &t.err, &e.err);
            let err = em.define_fun(
                &format!("{tag}_ife"),
                "Bool",
                &smt_ite(&c.err, "true", &branch_err),
            );
            let val = ite_smt_arg(cv, &t.val, &e.val, em, tag);
            SmtPair { val, err }
        }
        RhaiExpr::Let {
            name, init, body, ..
        } => {
            let iv = emit_expr_smt(init, env, em, tag);
            let prev = env.insert(name.clone(), iv.val);
            let bv = emit_expr_smt(body, env, em, tag);
            restore_env_binding(env, name, prev);
            let err = em.define_fun(
                &format!("{tag}_lete"),
                "Bool",
                &smt_or_many(&[&iv.err, &bv.err]),
            );
            SmtPair { val: bv.val, err }
        }
        RhaiExpr::FieldAccess {
            base,
            field,
            required,
            ty,
        } => {
            let b = emit_expr_smt(base, env, em, tag);
            let RhaiSmtArg::Record(fields) = &b.val else {
                return SmtPair {
                    val: default_smt_arg(ty),
                    err: "true".to_string(),
                };
            };
            let Some((fval, fpres)) = fields.get(field) else {
                return SmtPair {
                    val: default_smt_arg(ty),
                    err: "true".to_string(),
                };
            };
            let err = if *required {
                b.err
            } else {
                em.note_unsupported(format!(
                    "optional record field access `.{field}` returns unit `()` when absent in Rhai 1.27"
                ));
                let pres_s = fpres.as_deref().unwrap_or("true");
                em.define_fun(
                    &format!("{tag}_flde"),
                    "Bool",
                    &smt_or_many(&[&b.err, &smt_not(pres_s)]),
                )
            };
            SmtPair {
                val: fval.clone(),
                err,
            }
        }
        RhaiExpr::StrMethod {
            base, method, arg, ..
        } => {
            let b = emit_expr_smt(base, env, em, tag);
            let Some(bs) = as_str_smt(&b.val) else {
                return SmtPair {
                    val: default_smt_arg(&expr.ty()),
                    err: "true".to_string(),
                };
            };
            // Verified against `rhai 1.27.0` (`func/func_call.rs:580-656`) + `rhai_codegen 3.3.0`
            // (`function.rs:749`) + `packages/string_more.rs:191,536,567,596`:
            // all four read-only string methods take `string: &str` (`is_method_call() == false`),
            // so `ArgBackup` swaps `args[0]` to a clone and generated plugin glue consumes it via
            // `core::mem::take(args[0])`, leaving `Dynamic::UNIT` when `func_call.rs:655` calls
            // `check_data_size(&*args[0], pos)`. Thus none of these four methods raises
            // `ErrorDataTooLarge` on `> 65_536`-byte input strings (only script string literals
            // and mutating string ops do, and string `+` / `+=` are excluded from this IR).
            match method {
                RhaiStrMethod::Len => {
                    let raw = format!("(str.len {bs})");
                    // Every representable 64-bit Rust `String` has byte length `<= isize::MAX == i64::MAX`,
                    // hence `chars().count() <= i64::MAX`. Bounding `(str.len bs)` directly avoids an
                    // `(ite (> (str.len bs) i64::MAX) ...)` branch that causes `cvc5 1.4.2` to pick
                    // unmaterializable 2^63-char `(witness ...)` string models.
                    if b.err == "false" {
                        em.assert(format!("(<= {raw} {I64_MAX_STR})"));
                    } else {
                        em.assert(format!("(=> (not {}) (<= {raw} {I64_MAX_STR}))", b.err));
                    }
                    let val =
                        em.define_fun(&format!("{tag}_slen"), "Int", &smt_ite(&b.err, "0", &raw));
                    SmtPair {
                        val: RhaiSmtArg::Int(val),
                        err: b.err,
                    }
                }
                RhaiStrMethod::Contains | RhaiStrMethod::StartsWith | RhaiStrMethod::EndsWith => {
                    let Some(arg_expr) = arg else {
                        return SmtPair {
                            val: RhaiSmtArg::Bool("false".to_string()),
                            err: "true".to_string(),
                        };
                    };
                    let a = emit_expr_smt(arg_expr, env, em, tag);
                    let Some(as_s) = as_str_smt(&a.val) else {
                        return SmtPair {
                            val: RhaiSmtArg::Bool("false".to_string()),
                            err: "true".to_string(),
                        };
                    };
                    let err = em.define_fun(
                        &format!("{tag}_sme"),
                        "Bool",
                        &smt_or_many(&[&b.err, &a.err]),
                    );
                    // Note SMT-LIB 2.7 argument orders:
                    // - `(str.contains haystack needle)`
                    // - `(str.prefixof prefix haystack)`
                    // - `(str.suffixof suffix haystack)`
                    let raw = match method {
                        RhaiStrMethod::Contains => format!("(str.contains {bs} {as_s})"),
                        RhaiStrMethod::StartsWith => format!("(str.prefixof {as_s} {bs})"),
                        RhaiStrMethod::EndsWith => format!("(str.suffixof {as_s} {bs})"),
                        RhaiStrMethod::Len => "false".to_string(),
                    };
                    let val =
                        em.define_fun(&format!("{tag}_smv"), "Bool", &smt_ite(&err, "false", &raw));
                    SmtPair {
                        val: RhaiSmtArg::Bool(val),
                        err,
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Concrete Reference Evaluator (differential testing against SMT & native Rhai)
// ---------------------------------------------------------------------------

/// Concrete runtime value for [`eval_rhai_ir_concrete`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RhaiConcreteVal {
    Int(i64),
    Bool(bool),
    String(String),
    Record(BTreeMap<String, RhaiConcreteVal>),
}

/// Evaluate a [`CompiledRhaiFn`] directly over concrete inputs with checked `i64`
/// arithmetic, lazy short-circuiting, and lazy `if`/`else`.
pub fn eval_rhai_ir_concrete(
    compiled: &CompiledRhaiFn,
    args: &[RhaiConcreteVal],
) -> std::result::Result<RhaiConcreteVal, String> {
    if args.len() != compiled.params.len() {
        return Err(format!(
            "arity mismatch calling `{}`: expected {}, got {}",
            compiled.fn_name,
            compiled.params.len(),
            args.len()
        ));
    }
    let mut env = BTreeMap::new();
    for ((pname, pty), val) in compiled.params.iter().zip(args.iter()) {
        if !concrete_val_matches_ty(val, pty) {
            return Err(format!(
                "argument `{pname}` type mismatch calling `{}`: expected {pty:?}, got {val:?}",
                compiled.fn_name
            ));
        }
        env.insert(pname.clone(), val.clone());
    }
    eval_expr_concrete(&compiled.body, &mut env)
}

fn concrete_val_matches_ty(val: &RhaiConcreteVal, ty: &RhaiTy) -> bool {
    match (val, ty) {
        (RhaiConcreteVal::Int(_), RhaiTy::Int)
        | (RhaiConcreteVal::Bool(_), RhaiTy::Bool)
        | (RhaiConcreteVal::String(_), RhaiTy::String) => true,
        (RhaiConcreteVal::Record(map), RhaiTy::Record(fields)) => {
            fields.iter().all(|(k, (fty, req))| match map.get(k) {
                Some(v) => concrete_val_matches_ty(v, fty),
                None => !*req,
            })
        }
        _ => false,
    }
}

fn eval_expr_concrete(
    expr: &RhaiExpr,
    env: &mut BTreeMap<String, RhaiConcreteVal>,
) -> std::result::Result<RhaiConcreteVal, String> {
    match expr {
        RhaiExpr::IntLit(n) => Ok(RhaiConcreteVal::Int(*n)),
        RhaiExpr::BoolLit(b) => Ok(RhaiConcreteVal::Bool(*b)),
        RhaiExpr::StrLit(s) => Ok(RhaiConcreteVal::String(s.clone())),
        RhaiExpr::Var { name, .. } => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound variable `{name}`")),
        RhaiExpr::Unary { op, expr, .. } => match (op, eval_expr_concrete(expr, env)?) {
            (RhaiUnOp::Not, RhaiConcreteVal::Bool(b)) => Ok(RhaiConcreteVal::Bool(!b)),
            (RhaiUnOp::Neg, RhaiConcreteVal::Int(n)) => n
                .checked_neg()
                .map(RhaiConcreteVal::Int)
                .ok_or_else(|| format!("negation overflow: -{n}")),
            (op, other) => Err(format!("type error in unary {op:?}: got {other:?}")),
        },
        RhaiExpr::Binary {
            op: RhaiBinOp::And,
            left,
            right,
            ..
        } => match eval_expr_concrete(left, env)? {
            RhaiConcreteVal::Bool(false) => Ok(RhaiConcreteVal::Bool(false)),
            RhaiConcreteVal::Bool(true) => match eval_expr_concrete(right, env)? {
                RhaiConcreteVal::Bool(b) => Ok(RhaiConcreteVal::Bool(b)),
                other => Err(format!("type error on RHS of `&&`: got {other:?}")),
            },
            other => Err(format!("type error on LHS of `&&`: got {other:?}")),
        },
        RhaiExpr::Binary {
            op: RhaiBinOp::Or,
            left,
            right,
            ..
        } => match eval_expr_concrete(left, env)? {
            RhaiConcreteVal::Bool(true) => Ok(RhaiConcreteVal::Bool(true)),
            RhaiConcreteVal::Bool(false) => match eval_expr_concrete(right, env)? {
                RhaiConcreteVal::Bool(b) => Ok(RhaiConcreteVal::Bool(b)),
                other => Err(format!("type error on RHS of `||`: got {other:?}")),
            },
            other => Err(format!("type error on LHS of `||`: got {other:?}")),
        },
        RhaiExpr::Binary {
            op, left, right, ..
        } => {
            let lv = eval_expr_concrete(left, env)?;
            let rv = eval_expr_concrete(right, env)?;
            match (op, lv, rv) {
                (RhaiBinOp::Add, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => a
                    .checked_add(b)
                    .map(RhaiConcreteVal::Int)
                    .ok_or_else(|| format!("addition overflow: {a} + {b}")),
                (RhaiBinOp::Sub, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => a
                    .checked_sub(b)
                    .map(RhaiConcreteVal::Int)
                    .ok_or_else(|| format!("subtraction overflow: {a} - {b}")),
                (RhaiBinOp::Mul, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => a
                    .checked_mul(b)
                    .map(RhaiConcreteVal::Int)
                    .ok_or_else(|| format!("multiplication overflow: {a} * {b}")),
                (RhaiBinOp::Div, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => a
                    .checked_div(b)
                    .map(RhaiConcreteVal::Int)
                    .ok_or_else(|| format!("division by zero or overflow: {a} / {b}")),
                (RhaiBinOp::Rem, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => a
                    .checked_rem(b)
                    .map(RhaiConcreteVal::Int)
                    .ok_or_else(|| format!("remainder by zero or overflow: {a} % {b}")),
                (RhaiBinOp::Eq, a, b) => Ok(RhaiConcreteVal::Bool(a == b)),
                (RhaiBinOp::Ne, a, b) => Ok(RhaiConcreteVal::Bool(a != b)),
                (RhaiBinOp::Lt, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => {
                    Ok(RhaiConcreteVal::Bool(a < b))
                }
                (RhaiBinOp::Le, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => {
                    Ok(RhaiConcreteVal::Bool(a <= b))
                }
                (RhaiBinOp::Gt, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => {
                    Ok(RhaiConcreteVal::Bool(a > b))
                }
                (RhaiBinOp::Ge, RhaiConcreteVal::Int(a), RhaiConcreteVal::Int(b)) => {
                    Ok(RhaiConcreteVal::Bool(a >= b))
                }
                (RhaiBinOp::Lt, RhaiConcreteVal::String(a), RhaiConcreteVal::String(b)) => {
                    Ok(RhaiConcreteVal::Bool(a < b))
                }
                (RhaiBinOp::Le, RhaiConcreteVal::String(a), RhaiConcreteVal::String(b)) => {
                    Ok(RhaiConcreteVal::Bool(a <= b))
                }
                (RhaiBinOp::Gt, RhaiConcreteVal::String(a), RhaiConcreteVal::String(b)) => {
                    Ok(RhaiConcreteVal::Bool(a > b))
                }
                (RhaiBinOp::Ge, RhaiConcreteVal::String(a), RhaiConcreteVal::String(b)) => {
                    Ok(RhaiConcreteVal::Bool(a >= b))
                }
                (RhaiBinOp::Lt, RhaiConcreteVal::Bool(a), RhaiConcreteVal::Bool(b)) => {
                    Ok(RhaiConcreteVal::Bool(!a && b))
                }
                (RhaiBinOp::Le, RhaiConcreteVal::Bool(a), RhaiConcreteVal::Bool(b)) => {
                    Ok(RhaiConcreteVal::Bool(a <= b))
                }
                (RhaiBinOp::Gt, RhaiConcreteVal::Bool(a), RhaiConcreteVal::Bool(b)) => {
                    Ok(RhaiConcreteVal::Bool(a && !b))
                }
                (RhaiBinOp::Ge, RhaiConcreteVal::Bool(a), RhaiConcreteVal::Bool(b)) => {
                    Ok(RhaiConcreteVal::Bool(a >= b))
                }
                (op, a, b) => Err(format!("type error in binary {op:?}: ({a:?}, {b:?})")),
            }
        }
        RhaiExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => match eval_expr_concrete(cond, env)? {
            RhaiConcreteVal::Bool(true) => eval_expr_concrete(then_branch, env),
            RhaiConcreteVal::Bool(false) => eval_expr_concrete(else_branch, env),
            other => Err(format!("type error in `if` condition: got {other:?}")),
        },
        RhaiExpr::Let {
            name, init, body, ..
        } => {
            let iv = eval_expr_concrete(init, env)?;
            let prev = env.insert(name.clone(), iv);
            let res = eval_expr_concrete(body, env);
            restore_env_binding(env, name, prev);
            res
        }
        RhaiExpr::FieldAccess { base, field, .. } => match eval_expr_concrete(base, env)? {
            RhaiConcreteVal::Record(fields) => fields
                .get(field)
                .cloned()
                .ok_or_else(|| format!("missing record field `.{field}`")),
            other => Err(format!("field access `.{field}` on non-record {other:?}")),
        },
        RhaiExpr::StrMethod {
            base, method, arg, ..
        } => {
            let RhaiConcreteVal::String(s) = eval_expr_concrete(base, env)? else {
                return Err(format!("string method {method:?} on non-string value"));
            };
            match method {
                RhaiStrMethod::Len => {
                    let len = i64::try_from(s.chars().count()).unwrap_or(i64::MAX);
                    Ok(RhaiConcreteVal::Int(len))
                }
                RhaiStrMethod::Contains | RhaiStrMethod::StartsWith | RhaiStrMethod::EndsWith => {
                    let Some(ae) = arg else {
                        return Err(format!("missing argument to string method {method:?}"));
                    };
                    let RhaiConcreteVal::String(needle) = eval_expr_concrete(ae, env)? else {
                        return Err(format!("string method {method:?} requires String argument"));
                    };
                    let res = match method {
                        RhaiStrMethod::Contains => s.contains(needle.as_str()),
                        RhaiStrMethod::StartsWith => s.starts_with(needle.as_str()),
                        RhaiStrMethod::EndsWith => s.ends_with(needle.as_str()),
                        RhaiStrMethod::Len => false,
                    };
                    Ok(RhaiConcreteVal::Bool(res))
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Bounded Pointwise CEGAR Axiom Learner
// ---------------------------------------------------------------------------

/// Concrete observed outcome for one deterministic provider evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PointwiseResult {
    /// Successful evaluation returning the SMT-LIB2 literal expression.
    Value(String),
    /// Runtime error (fails closed in `Authorizer`).
    Error,
}

/// One ground `(impl_identity, arg_smts) -> result` observation learned during CEGAR.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PointwiseObservation {
    pub impl_identity: String,
    pub arg_smts: Vec<String>,
    pub result: PointwiseResult,
}

/// Bounded cache of pointwise provider axioms for deterministic fallback providers.
#[derive(Debug, Clone, Default)]
pub struct PointwiseProviderCache {
    observations: Vec<PointwiseObservation>,
    max_rounds: usize,
}

impl PointwiseProviderCache {
    /// Create a cache allowing at most `max_rounds` distinct recorded observations.
    pub fn new(max_rounds: usize) -> Self {
        Self {
            observations: Vec::new(),
            max_rounds,
        }
    }

    /// Record a new pointwise observation.
    ///
    /// Returns `false` if the round cap has been reached or an observation for the same
    /// `(impl_identity, arg_smts)` tuple is already cached (preventing redundant or
    /// contradictory axioms for deterministic providers).
    pub fn record(&mut self, obs: PointwiseObservation) -> bool {
        if self.observations.len() >= self.max_rounds {
            return false;
        }
        if self
            .observations
            .iter()
            .any(|o| o.impl_identity == obs.impl_identity && o.arg_smts == obs.arg_smts)
        {
            return false;
        }
        self.observations.push(obs);
        true
    }

    /// Emit all cached pointwise axioms matching `(impl_identity, call_arg_smts.len())`.
    ///
    /// When `out_err_smt` is `Some(err_var)`, `PointwiseResult::Value(v)` implies
    /// `(and (not err_var) (= out_val_smt v))` and `PointwiseResult::Error` implies
    /// `err_var`. When `out_err_smt` is `None` (caller assumes non-erroring provider
    /// outputs), `PointwiseResult::Error` blocks that concrete argument tuple via
    /// `(not prem)`.
    pub fn emit_axioms(
        &self,
        impl_identity: &str,
        call_arg_smts: &[String],
        out_val_smt: &str,
        out_err_smt: Option<&str>,
        em: &mut SmtEmitter,
    ) {
        for obs in &self.observations {
            if obs.impl_identity != impl_identity || obs.arg_smts.len() != call_arg_smts.len() {
                continue;
            }
            let eqs: Vec<String> = call_arg_smts
                .iter()
                .zip(obs.arg_smts.iter())
                .map(|(call_a, obs_a)| format!("(= {call_a} {obs_a})"))
                .collect();
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            let prem = smt_and_many(&refs);

            let axiom = match &obs.result {
                PointwiseResult::Value(v) => {
                    let eq = format!("(= {out_val_smt} {v})");
                    let concl = match out_err_smt {
                        Some(err_s) => format!("(and (not {err_s}) {eq})"),
                        None => eq,
                    };
                    if prem == "true" {
                        concl
                    } else {
                        format!("(=> {prem} {concl})")
                    }
                }
                PointwiseResult::Error => match out_err_smt {
                    Some(err_s) => {
                        if prem == "true" {
                            err_s.to_string()
                        } else {
                            format!("(=> {prem} {err_s})")
                        }
                    }
                    None => {
                        if prem == "true" {
                            "false".to_string()
                        } else {
                            format!("(not {prem})")
                        }
                    }
                },
            };
            em.assert(axiom);
        }
    }

    /// Number of observations currently stored.
    pub fn rounds_used(&self) -> usize {
        self.observations.len()
    }

    /// Maximum number of observations permitted.
    pub fn max_rounds(&self) -> usize {
        self.max_rounds
    }

    /// Whether the cache has reached `max_rounds`.
    pub fn is_exhausted(&self) -> bool {
        self.observations.len() >= self.max_rounds
    }

    /// Read-only view of stored observations in insertion order.
    pub fn observations(&self) -> &[PointwiseObservation] {
        &self.observations
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn s14_lexer_and_parser_reject_rhai_127_divergences() {
        assert_eq!(RHAI_SMT_COMPILER_VERSION, "rhai-smt-v2");

        // 1. Bare CR terminates `//` single-line comments, matching `rhai 1.27.0`.
        let cr_unreachable = "fn evaluate(x) { // comment\rreturn 1;\n 2 }";
        assert!(matches!(
            compile_rhai_fn(
                "P",
                cr_unreachable,
                "evaluate",
                &[RhaiTy::Int],
                &RhaiTy::Int
            ),
            RhaiCompileOutcome::Fallback { .. }
        ));
        let cr_return = "fn evaluate(x) { // comment\rreturn 1;\n}";
        let RhaiCompileOutcome::Compiled(cr_fn) =
            compile_rhai_fn("P", cr_return, "evaluate", &[RhaiTy::Int], &RhaiTy::Int)
        else {
            panic!("expected bare-CR return script to compile");
        };
        assert_eq!(
            eval_rhai_ir_concrete(&cr_fn, &[RhaiConcreteVal::Int(0)]),
            Ok(RhaiConcreteVal::Int(1))
        );

        // 2. Unified profile-independent depth limit (`16`) catches iterative binary/postfix chains (`level_up()`).
        let chain_16 = format!("fn evaluate(x) {{ x{} }}", " + 0".repeat(16));
        assert!(matches!(
            compile_rhai_fn("P", &chain_16, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Fallback { .. }
        ));
        let chain_32 = format!("fn evaluate(x) {{ x{} }}", " + 0".repeat(32));
        assert!(matches!(
            compile_rhai_fn("P", &chain_32, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Fallback { .. }
        ));
        let mixed_chain = format!(
            "fn evaluate(x) {{ x{}{} }}",
            " * 1".repeat(8),
            " + 0".repeat(8)
        );
        assert!(matches!(
            compile_rhai_fn("P", &mixed_chain, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Fallback { .. }
        ));
        assert!(matches!(
            compile_rhai_fn(
                "P",
                "fn evaluate(x) { x + 1 + 2 }",
                "evaluate",
                &[RhaiTy::Int],
                &RhaiTy::Int
            ),
            RhaiCompileOutcome::Compiled(_)
        ));

        // 3. `-9223372036854775808` after `if` without `else` or `;` must fall back.
        let post_if_min = "fn evaluate(x) { if x > 0 { return true; } -9223372036854775808 == x }";
        assert!(matches!(
            compile_rhai_fn("P", post_if_min, "evaluate", &[RhaiTy::Int], &RhaiTy::Bool),
            RhaiCompileOutcome::Fallback { .. }
        ));
        let post_if_semi =
            "fn evaluate(x) { if x > 0 { return true; }; -9223372036854775808 == x }";
        assert!(matches!(
            compile_rhai_fn("P", post_if_semi, "evaluate", &[RhaiTy::Int], &RhaiTy::Bool),
            RhaiCompileOutcome::Compiled(_)
        ));

        // 4. Non-entry unused functions undergo `ensure_bool_expr` compile-time validation.
        for bad_unused in [
            "fn evaluate(x) { x } fn unused() { if 1 { 2 } else { 3 } }",
            "fn evaluate(x) { x } fn unused() { if \"s\" { 2 } else { 3 } }",
            "fn evaluate(x) { x } fn unused() { 1 && true }",
            "fn evaluate(x) { x } fn unused() { false || \"no\" }",
        ] {
            assert!(
                matches!(
                    compile_rhai_fn("P", bad_unused, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
                    RhaiCompileOutcome::Fallback { .. }
                ),
                "expected fallback for `{bad_unused}`"
            );
        }
        assert!(matches!(
            compile_rhai_fn(
                "P",
                "fn evaluate(x) { x } fn unused(y) { if y > 0 { 1 } else { 2 } }",
                "evaluate",
                &[RhaiTy::Int],
                &RhaiTy::Int
            ),
            RhaiCompileOutcome::Compiled(_)
        ));

        // 5. Pathological sequential `let` chains hit `MAX_COMPILED_EXPR_NODES` without stack overflow.
        let huge_lets = format!("fn evaluate(x) {{ {}x }}", "let a = 1; ".repeat(5_000));
        assert!(matches!(
            compile_rhai_fn("P", &huge_lets, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Fallback { .. }
        ));
    }

    #[test]
    fn m1_depth_matches_rhai_127_and_let_env_restores_in_place() {
        let chain_12 = format!("fn evaluate(x) {{ x{} }}", " + 0".repeat(12));
        let chain_13 = format!("fn evaluate(x) {{ x{} }}", " + 0".repeat(13));
        let chain_29 = format!("fn evaluate(x) {{ x{} }}", " + 0".repeat(29));
        let if_4_arith = "fn evaluate(x) { if x > 0 { if x > 1 { if x > 2 { if x > 3 { x + 1 } else { 0 } } else { 0 } } else { 0 } } else { 0 } }";
        let if_4_return_expr = "fn evaluate(x) { return if x > 0 { if x > 1 { if x > 2 { if x > 3 { 1 } else { 0 } } else { 0 } } else { 0 } } else { 0 }; }";
        let if_4_let_expr = "fn evaluate(x) { let r = if x > 0 { if x > 1 { if x > 2 { if x > 3 { 1 } else { 0 } } else { 0 } } else { 0 } } else { 0 }; r }";
        let if_5_lit = "fn evaluate(x) { if x > 0 { if x > 1 { if x > 2 { if x > 3 { if x > 4 { 1 } else { 0 } } else { 0 } } else { 0 } } else { 0 } } else { 0 } }";
        let blocks_6 = format!("fn evaluate(x) {{ {}x{} }}", "{".repeat(6), "}".repeat(6));
        let blocks_7 = format!("fn evaluate(x) {{ {}x{} }}", "{".repeat(7), "}".repeat(7));
        let blocks_13 = format!("fn evaluate(x) {{ {}x{} }}", "{".repeat(13), "}".repeat(13));
        let blocks_15 = format!("fn evaluate(x) {{ {}x{} }}", "{".repeat(15), "}".repeat(15));

        assert!(matches!(
            compile_rhai_fn("P", &chain_12, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Compiled(_)
        ));
        assert!(matches!(
            compile_rhai_fn("P", &blocks_6, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Compiled(_)
        ));
        assert!(matches!(
            compile_rhai_fn("P", &chain_29, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Fallback { .. }
        ));
        assert!(matches!(
            compile_rhai_fn("P", &blocks_15, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
            RhaiCompileOutcome::Fallback { .. }
        ));

        for rejected in [
            chain_13.as_str(),
            if_4_arith,
            if_4_return_expr,
            if_4_let_expr,
            if_5_lit,
            blocks_7.as_str(),
            blocks_13.as_str(),
        ] {
            assert!(
                matches!(
                    compile_rhai_fn("P", rejected, "evaluate", &[RhaiTy::Int], &RhaiTy::Int),
                    RhaiCompileOutcome::Fallback { .. }
                ),
                "expected unified Fallback for `{rejected}`"
            );
        }

        // In-place `Let` env save/restore preserves shadowed outer bindings across concrete, Int SMT, and BV64 SMT.
        let shadow_src = "fn evaluate(x) { let y = { let x = 100 / x; x }; x + y }";
        let RhaiCompileOutcome::Compiled(shadow_fn) =
            compile_rhai_fn("P", shadow_src, "evaluate", &[RhaiTy::Int], &RhaiTy::Int)
        else {
            panic!("expected shadow script to compile");
        };
        assert_eq!(
            eval_rhai_ir_concrete(&shadow_fn, &[RhaiConcreteVal::Int(4)]),
            Ok(RhaiConcreteVal::Int(29))
        );
        let mut em_int = SmtEmitter::new(31);
        let _int_out = emit_rhai_fn_smt(
            &shadow_fn,
            &[RhaiSmtArg::Int("iv_x".to_string())],
            &mut em_int,
            "sh",
        );
        assert!(
            em_int
                .lines
                .iter()
                .any(|l| l.contains("(+ iv_x ") && !l.contains("(+ iv_x iv_x)"))
        );
        let mut em_bv = SmtEmitter::new(32);
        let bv_out = try_emit_rhai_fn_bv64_smt(
            &shadow_fn,
            &[RhaiSmtArg::Int("bv_x".to_string())],
            &mut em_bv,
            "sbv",
        );
        assert!(bv_out.is_some());
        assert!(em_bv.lines.iter().any(|l| {
            l.contains("(bvadd ((_ sign_extend 1) bv_x) ")
                && !l.contains("((_ sign_extend 1) bv_x) ((_ sign_extend 1) bv_x)")
        }));

        // Sequential `let` chain evaluates cleanly without cloning `env` at each node.
        let seq_lets = format!(
            "fn evaluate(x) {{ let v = x; {}v }}",
            "let v = v + 1; ".repeat(200)
        );
        let RhaiCompileOutcome::Compiled(seq_fn) =
            compile_rhai_fn("P", &seq_lets, "evaluate", &[RhaiTy::Int], &RhaiTy::Int)
        else {
            panic!("expected sequential let chain to compile");
        };
        assert_eq!(
            eval_rhai_ir_concrete(&seq_fn, &[RhaiConcreteVal::Int(7)]),
            Ok(RhaiConcreteVal::Int(207))
        );
    }

    #[test]
    fn p0_11_str_method_exact_rhai_1_27_semantics_and_p4_7_depth() {
        assert_eq!(MAX_PARSE_DEPTH, 16);

        let RhaiCompileOutcome::Compiled(len_fn) = compile_rhai_fn(
            "P",
            "fn evaluate(s) { s.len() >= 0 }",
            "evaluate",
            &[RhaiTy::String],
            &RhaiTy::Bool,
        ) else {
            panic!("expected s.len() >= 0 to compile");
        };
        let mut em_var = SmtEmitter::new(71);
        let out_var = emit_rhai_fn_smt(
            &len_fn,
            &[RhaiSmtArg::String("sv_s".to_string())],
            &mut em_var,
            "sl",
        );
        // `rhai 1.27.0` consumes the cloned `ArgBackup` slot via `mem::take` before
        // `func_call.rs:655`'s `check_data_size`, so read-only `&str` methods never raise
        // `ErrorDataTooLarge` on `> 65_536`-byte input strings.
        assert_eq!(out_var.err_smt, "false");
        assert!(!em_var.lines.iter().any(|l| l.contains("_sovf")));

        // Script string literals exceeding 65_536 UTF-8 bytes are still rejected at compile time.
        let huge_lit_script = format!("fn evaluate(s) {{ \"{}\".len() >= 0 }}", "a".repeat(65_537));
        assert!(matches!(
            compile_rhai_fn(
                "P",
                &huge_lit_script,
                "evaluate",
                &[RhaiTy::String],
                &RhaiTy::Bool,
            ),
            RhaiCompileOutcome::Fallback { .. }
        ));

        // Concrete evaluator matches `rhai 1.27.0` across ASCII and multibyte > 64 KiB inputs.
        for payload in [
            "a".repeat(65_536),
            "a".repeat(65_537),
            "中".repeat(21_845),
            "中".repeat(21_846),
        ] {
            assert_eq!(
                eval_rhai_ir_concrete(&len_fn, &[RhaiConcreteVal::String(payload)]),
                Ok(RhaiConcreteVal::Bool(true))
            );
        }
    }
}
