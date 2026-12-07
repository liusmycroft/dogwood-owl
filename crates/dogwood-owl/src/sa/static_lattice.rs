use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

use cedar_policy::{Policy, PolicyId, PolicySet, RequestEnv, ValidationMode, Validator};
use cedar_policy_core::ast::{
    ActionConstraint, BinaryOp, Effect as CoreEffect, EntityReference, EntityType, EntityUID, Expr,
    ExprKind, Literal, Policy as CorePolicy, PrincipalOrResourceConstraint, UnaryOp, Var,
};
use cedar_policy_core::validator::ValidatorSchema;
use cedar_policy_core::validator::types::{AttributeType, EntityKind, EntityLUB, OpenTag, Type};
use cedar_policy_symcc::term::Term;
use dogwood_symcc::{CompiledDogwoodBundle, CompiledEnvBundle};

use super::cidr::{Cidr, build_cidr_lattice, extract_ip_literal};
use super::single_parent::{
    collect_single_parent_axioms, entity_type_can_be_in, is_safe_single_parent_relation,
};
use super::types::{
    AxisFamily, CompiledPredicateTerm, DimPriority, LatticeNode, TOP_LABEL, TemporalLattice,
    TemporalLatticeKind, compile_cedar_predicate_term,
};

// ---------------------------------------------------------------------------
// Schema 相关性、静态环境折叠与严格守卫提取（对齐 `cedar-owl`）
// ---------------------------------------------------------------------------

fn action_uid_in(schema: &ValidatorSchema, a_uid: &EntityUID, target: &EntityUID) -> bool {
    a_uid == target
        || schema
            .get_action_id(target)
            .is_some_and(|act| act.descendants().any(|d| d == a_uid))
}

fn action_matches_env(
    schema: &ValidatorSchema,
    a_uid: &EntityUID,
    constraint: &ActionConstraint,
) -> bool {
    match constraint {
        ActionConstraint::Any => true,
        ActionConstraint::Eq(u) => u.as_ref() == a_uid,
        ActionConstraint::In(uids) => uids
            .iter()
            .any(|u| action_uid_in(schema, a_uid, u.as_ref())),
    }
}

fn entity_constraint_matches_env(
    schema: &ValidatorSchema,
    target_ty: &EntityType,
    constraint: &PrincipalOrResourceConstraint,
) -> bool {
    match constraint {
        PrincipalOrResourceConstraint::Any => true,
        PrincipalOrResourceConstraint::Is(ety) => ety.as_ref() == target_ty,
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(euid)) => {
            euid.entity_type() == target_ty
        }
        PrincipalOrResourceConstraint::In(EntityReference::EUID(euid)) => {
            entity_type_can_be_in(schema, target_ty, euid.entity_type())
        }
        PrincipalOrResourceConstraint::IsIn(ety, EntityReference::EUID(euid)) => {
            ety.as_ref() == target_ty
                && entity_type_can_be_in(schema, target_ty, euid.entity_type())
        }
        PrincipalOrResourceConstraint::IsIn(ety, EntityReference::Slot(_)) => {
            ety.as_ref() == target_ty
        }
        PrincipalOrResourceConstraint::Eq(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::In(EntityReference::Slot(_)) => true,
    }
}

/// 判定单条 Cedar 策略作用域是否匹配给定 `RequestEnv`（含 action 组后代闭包）。
pub(crate) fn policy_matches_env(
    schema: &ValidatorSchema,
    env: &RequestEnv,
    policy: &CorePolicy,
) -> bool {
    action_matches_env(schema, env.action().as_ref(), policy.action_constraint())
        && entity_constraint_matches_env(
            schema,
            env.principal().as_ref(),
            policy.principal_constraint().as_inner(),
        )
        && entity_constraint_matches_env(
            schema,
            env.resource().as_ref(),
            policy.resource_constraint().as_inner(),
        )
}

fn entity_in_target_statically_false(
    schema: &ValidatorSchema,
    var_ty: &EntityType,
    target_expr: &Expr,
) -> bool {
    match target_expr.expr_kind() {
        ExprKind::Lit(Literal::EntityUID(u)) => {
            !entity_type_can_be_in(schema, var_ty, u.entity_type())
        }
        ExprKind::Set(elems)
            if elems
                .iter()
                .all(|e| matches!(e.expr_kind(), ExprKind::Lit(Literal::EntityUID(_)))) =>
        {
            !elems.iter().any(|e| {
                matches!(
                    e.expr_kind(),
                    ExprKind::Lit(Literal::EntityUID(u))
                        if entity_type_can_be_in(schema, var_ty, u.entity_type())
                )
            })
        }
        _ => false,
    }
}

/// 在给定 `RequestEnv` 下折叠真值已静态确定的布尔表达式
///（`principal/resource/action is T`、`action == A`、`action in [...]`、布尔字面量及
/// `!` / `&&` / `||` / `if` 组合）。
pub(crate) fn eval_static_bool_in_env(
    expr: &Expr,
    schema: &ValidatorSchema,
    env: &RequestEnv,
) -> Option<bool> {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::Bool(b)) => Some(*b),
        ExprKind::Is {
            expr: inner,
            entity_type,
        } => match inner.expr_kind() {
            ExprKind::Var(Var::Principal) => Some(entity_type == env.principal().as_ref()),
            ExprKind::Var(Var::Resource) => Some(entity_type == env.resource().as_ref()),
            ExprKind::Var(Var::Action) => Some(entity_type == env.action().as_ref().entity_type()),
            _ => None,
        },
        ExprKind::BinaryApp {
            op: BinaryOp::Eq,
            arg1,
            arg2,
        } => match (arg1.expr_kind(), arg2.expr_kind()) {
            (ExprKind::Var(Var::Action), ExprKind::Lit(Literal::EntityUID(u)))
            | (ExprKind::Lit(Literal::EntityUID(u)), ExprKind::Var(Var::Action)) => {
                Some(u.as_ref() == env.action().as_ref())
            }
            (ExprKind::Var(Var::Principal), ExprKind::Lit(Literal::EntityUID(u)))
            | (ExprKind::Lit(Literal::EntityUID(u)), ExprKind::Var(Var::Principal))
                if u.entity_type() != env.principal().as_ref() =>
            {
                Some(false)
            }
            (ExprKind::Var(Var::Resource), ExprKind::Lit(Literal::EntityUID(u)))
            | (ExprKind::Lit(Literal::EntityUID(u)), ExprKind::Var(Var::Resource))
                if u.entity_type() != env.resource().as_ref() =>
            {
                Some(false)
            }
            (ExprKind::Lit(Literal::Bool(b)), _) => {
                eval_static_bool_in_env(arg2, schema, env).map(|v| v == *b)
            }
            (_, ExprKind::Lit(Literal::Bool(b))) => {
                eval_static_bool_in_env(arg1, schema, env).map(|v| v == *b)
            }
            _ => None,
        },
        ExprKind::BinaryApp {
            op: BinaryOp::In,
            arg1,
            arg2,
        } => match arg1.expr_kind() {
            ExprKind::Var(Var::Action) => match arg2.expr_kind() {
                ExprKind::Lit(Literal::EntityUID(u)) => {
                    Some(action_uid_in(schema, env.action().as_ref(), u.as_ref()))
                }
                ExprKind::Set(elems)
                    if elems
                        .iter()
                        .all(|e| matches!(e.expr_kind(), ExprKind::Lit(Literal::EntityUID(_)))) =>
                {
                    Some(elems.iter().any(|e| {
                        matches!(
                            e.expr_kind(),
                            ExprKind::Lit(Literal::EntityUID(u))
                                if action_uid_in(schema, env.action().as_ref(), u.as_ref())
                        )
                    }))
                }
                _ => None,
            },
            ExprKind::Var(Var::Principal) => {
                entity_in_target_statically_false(schema, env.principal().as_ref(), arg2)
                    .then_some(false)
            }
            ExprKind::Var(Var::Resource) => {
                entity_in_target_statically_false(schema, env.resource().as_ref(), arg2)
                    .then_some(false)
            }
            _ => None,
        },
        ExprKind::UnaryApp {
            op: UnaryOp::Not,
            arg,
        } => eval_static_bool_in_env(arg, schema, env).map(|b| !b),
        ExprKind::And { left, right } => {
            let l = eval_static_bool_in_env(left, schema, env);
            if l == Some(false) {
                return Some(false);
            }
            let r = eval_static_bool_in_env(right, schema, env);
            match (l, r) {
                (_, Some(false)) => Some(false),
                (Some(true), v) | (v, Some(true)) => v,
                _ => None,
            }
        }
        ExprKind::Or { left, right } => {
            let l = eval_static_bool_in_env(left, schema, env);
            if l == Some(true) {
                return Some(true);
            }
            let r = eval_static_bool_in_env(right, schema, env);
            match (l, r) {
                (_, Some(true)) => Some(true),
                (Some(false), v) | (v, Some(false)) => v,
                _ => None,
            }
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => match eval_static_bool_in_env(test_expr, schema, env) {
            Some(true) => eval_static_bool_in_env(then_expr, schema, env),
            Some(false) => eval_static_bool_in_env(else_expr, schema, env),
            None => None,
        },
        _ => None,
    }
}

fn is_hoisted_context_field(attr: &str, leaf_ids: &BTreeSet<&str>) -> bool {
    attr == "providers" || leaf_ids.contains(attr)
}

/// 判定表达式子树是否引用了 `context.providers`（含子属性）或任意时序提升槽 `context.<leaf_id>`。
pub(crate) fn contains_hoisted_context_path(expr: &Expr, leaf_ids: &BTreeSet<&str>) -> bool {
    expr.subexpressions().any(|sub| match sub.expr_kind() {
        ExprKind::GetAttr { expr: base, attr } | ExprKind::HasAttr { expr: base, attr } => {
            matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && is_hoisted_context_field(attr.as_str(), leaf_ids)
        }
        ExprKind::ExtHasAttr { expr: base, attrs } => {
            matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && is_hoisted_context_field(attrs.head.as_str(), leaf_ids)
        }
        _ => false,
    })
}

fn lookup_attr_type(schema: &ValidatorSchema, ty: &Type, attr: &str) -> Option<AttributeType> {
    match ty {
        Type::Record { attrs, .. } => attrs.get_attr(attr).cloned(),
        Type::Entity(ek) => ek.all_known_attrs(schema).get_attr(attr).cloned(),
        _ => None,
    }
}

pub(crate) fn single_entity_type(ty: &Type) -> Option<&EntityType> {
    match ty {
        Type::Entity(EntityKind::Entity(lub)) => lub.get_single_entity(),
        _ => None,
    }
}

fn extension_name(ty: &Type) -> Option<String> {
    match ty {
        Type::ExtensionType { name } => Some(name.to_string()),
        _ => None,
    }
}

fn types_eq_compatible(t1: &Type, t2: &Type) -> bool {
    match (t1, t2) {
        (Type::Bool(_), Type::Bool(_))
        | (Type::Long, Type::Long)
        | (Type::String, Type::String)
        | (Type::Set { .. }, Type::Set { .. })
        | (Type::Record { .. }, Type::Record { .. }) => true,
        (Type::ExtensionType { name: n1 }, Type::ExtensionType { name: n2 }) => n1 == n2,
        (Type::Entity(_), Type::Entity(_)) => {
            match (single_entity_type(t1), single_entity_type(t2)) {
                (Some(e1), Some(e2)) => e1 == e2,
                _ => true,
            }
        }
        _ => false,
    }
}

pub(crate) fn push_unique(guards: &mut Vec<String>, guard: String) {
    if !guards.contains(&guard) {
        guards.push(guard);
    }
}

/// 在 `env` 中推导 `expr` 类型并按依赖顺序收集满足 `ValidationMode::Strict` 所需的全部
/// `has` / `hasTag` 存在性守卫；表达式在 `env` 中非法或不可能成立时返回 `None`。
pub(crate) fn resolve_expr_and_guards(
    expr: &Expr,
    schema: &ValidatorSchema,
    env: &RequestEnv,
    guards: &mut Vec<String>,
) -> Option<Type> {
    match expr.expr_kind() {
        ExprKind::Lit(lit) => Some(match lit {
            Literal::Bool(_) => Type::primitive_boolean(),
            Literal::Long(_) => Type::Long,
            Literal::String(_) => Type::String,
            Literal::EntityUID(uid) => Type::Entity(EntityKind::Entity(EntityLUB::single_entity(
                uid.entity_type().clone(),
            ))),
        }),
        ExprKind::Var(var) => match var {
            Var::Principal => Some(Type::Entity(EntityKind::Entity(EntityLUB::single_entity(
                env.principal().as_ref().clone(),
            )))),
            Var::Resource => Some(Type::Entity(EntityKind::Entity(EntityLUB::single_entity(
                env.resource().as_ref().clone(),
            )))),
            Var::Action => Some(Type::Entity(EntityKind::Entity(EntityLUB::single_entity(
                env.action().as_ref().entity_type().clone(),
            )))),
            Var::Context => schema
                .get_action_id(env.action().as_ref())?
                .context_type()
                .cloned(),
        },
        ExprKind::GetAttr { expr: base, attr } => {
            let base_ty = resolve_expr_and_guards(base, schema, env, guards)?;
            let attr_ty = lookup_attr_type(schema, &base_ty, attr)?;
            if !attr_ty.is_required {
                push_unique(
                    guards,
                    Expr::has_attr(base.as_ref().clone(), attr.clone()).to_string(),
                );
            }
            Some(attr_ty.attr_type.as_ref().clone())
        }
        ExprKind::HasAttr { expr: base, .. } | ExprKind::ExtHasAttr { expr: base, .. } => {
            let base_ty = resolve_expr_and_guards(base, schema, env, guards)?;
            match base_ty {
                Type::Record { .. } | Type::Entity(_) => Some(Type::primitive_boolean()),
                _ => None,
            }
        }
        ExprKind::UnaryApp { op, arg } => {
            let arg_ty = resolve_expr_and_guards(arg, schema, env, guards)?;
            match op {
                UnaryOp::Not => matches!(arg_ty, Type::Bool(_)).then(Type::primitive_boolean),
                UnaryOp::Neg => matches!(arg_ty, Type::Long).then_some(Type::Long),
                UnaryOp::IsEmpty => {
                    matches!(arg_ty, Type::Set { .. }).then(Type::primitive_boolean)
                }
            }
        }
        ExprKind::BinaryApp { op, arg1, arg2 } => {
            let t1 = resolve_expr_and_guards(arg1, schema, env, guards)?;
            let t2 = resolve_expr_and_guards(arg2, schema, env, guards)?;
            match op {
                BinaryOp::Eq => types_eq_compatible(&t1, &t2).then(Type::primitive_boolean),
                BinaryOp::In => {
                    if !matches!(t1, Type::Entity(_)) {
                        return None;
                    }
                    match &t2 {
                        Type::Entity(_) => {
                            if let (Some(c), Some(p)) =
                                (single_entity_type(&t1), single_entity_type(&t2))
                                && !entity_type_can_be_in(schema, c, p)
                            {
                                return None;
                            }
                            Some(Type::primitive_boolean())
                        }
                        Type::Set { .. } => Some(Type::primitive_boolean()),
                        _ => None,
                    }
                }
                BinaryOp::Less | BinaryOp::LessEq => {
                    let ok = matches!((&t1, &t2), (Type::Long, Type::Long))
                        || matches!(
                            (
                                extension_name(&t1).as_deref(),
                                extension_name(&t2).as_deref()
                            ),
                            (Some("datetime"), Some("datetime"))
                                | (Some("duration"), Some("duration"))
                        );
                    ok.then(Type::primitive_boolean)
                }
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                    matches!((t1, t2), (Type::Long, Type::Long)).then_some(Type::Long)
                }
                BinaryOp::Contains => matches!(t1, Type::Set { .. }).then(Type::primitive_boolean),
                BinaryOp::ContainsAll | BinaryOp::ContainsAny => {
                    matches!((t1, t2), (Type::Set { .. }, Type::Set { .. }))
                        .then(Type::primitive_boolean)
                }
                BinaryOp::HasTag => matches!((t1, t2), (Type::Entity(_), Type::String))
                    .then(Type::primitive_boolean),
                BinaryOp::GetTag => {
                    if !matches!(t2, Type::String) {
                        return None;
                    }
                    let ety = single_entity_type(&t1)?;
                    let tag_ty = schema.get_entity_type(ety)?.tag_type()?.clone();
                    push_unique(
                        guards,
                        Expr::has_tag(arg1.as_ref().clone(), arg2.as_ref().clone()).to_string(),
                    );
                    Some(tag_ty)
                }
            }
        }
        ExprKind::Like { expr: base, .. } => {
            let base_ty = resolve_expr_and_guards(base, schema, env, guards)?;
            matches!(base_ty, Type::String).then(Type::primitive_boolean)
        }
        ExprKind::Is { expr: base, .. } => {
            let base_ty = resolve_expr_and_guards(base, schema, env, guards)?;
            matches!(base_ty, Type::Entity(_)).then(Type::primitive_boolean)
        }
        ExprKind::ExtensionFunctionApp { fn_name, args } => {
            let mut arg_tys = Vec::with_capacity(args.len());
            for arg in args.iter() {
                arg_tys.push(resolve_expr_and_guards(arg, schema, env, guards)?);
            }
            let name_str = fn_name.to_string();
            match name_str.as_str() {
                "isInRange" => {
                    let ok = arg_tys.len() >= 2
                        && arg_tys
                            .iter()
                            .all(|t| extension_name(t).as_deref() == Some("ipaddr"));
                    ok.then(Type::primitive_boolean)
                }
                "isIpv4" | "isIpv6" | "isLoopback" | "isMulticast" => {
                    let ok = arg_tys.len() == 1
                        && extension_name(&arg_tys[0]).as_deref() == Some("ipaddr");
                    ok.then(Type::primitive_boolean)
                }
                "lessThan" | "lessThanOrEqual" | "greaterThan" | "greaterThanOrEqual" => {
                    let ok = arg_tys.len() == 2
                        && extension_name(&arg_tys[0]).as_deref() == Some("decimal")
                        && extension_name(&arg_tys[1]).as_deref() == Some("decimal");
                    ok.then(Type::primitive_boolean)
                }
                "ip" => Some(Type::ExtensionType {
                    name: "ipaddr".parse().ok()?,
                }),
                "decimal" => Some(Type::ExtensionType {
                    name: "decimal".parse().ok()?,
                }),
                "datetime" | "offset" | "toDate" => Some(Type::ExtensionType {
                    name: "datetime".parse().ok()?,
                }),
                "duration" | "durationSince" | "toTime" => Some(Type::ExtensionType {
                    name: "duration".parse().ok()?,
                }),
                "toMilliseconds" | "toSeconds" | "toMinutes" | "toHours" | "toDays" => {
                    let ok = arg_tys.len() == 1
                        && extension_name(&arg_tys[0]).as_deref() == Some("duration");
                    ok.then(Type::primitive_long)
                }
                _ => Some(Type::primitive_boolean()),
            }
        }
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            let tl = resolve_expr_and_guards(left, schema, env, guards)?;
            let tr = resolve_expr_and_guards(right, schema, env, guards)?;
            matches!((tl, tr), (Type::Bool(_), Type::Bool(_))).then(Type::primitive_boolean)
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => match eval_static_bool_in_env(test_expr, schema, env) {
            Some(true) => resolve_expr_and_guards(then_expr, schema, env, guards),
            Some(false) => resolve_expr_and_guards(else_expr, schema, env, guards),
            None => {
                let tc = resolve_expr_and_guards(test_expr, schema, env, guards)?;
                if !matches!(tc, Type::Bool(_)) {
                    return None;
                }
                let t_then = resolve_expr_and_guards(then_expr, schema, env, guards)?;
                let _ = resolve_expr_and_guards(else_expr, schema, env, guards)?;
                Some(t_then)
            }
        },
        ExprKind::Set(elems) => {
            let mut elem_ty = None;
            for elem in elems.iter() {
                let t = resolve_expr_and_guards(elem, schema, env, guards)?;
                if elem_ty.is_none() {
                    elem_ty = Some(t);
                }
            }
            Some(Type::Set {
                element_type: elem_ty.map(Arc::new),
            })
        }
        ExprKind::Record(fields) => {
            let mut resolved = Vec::with_capacity(fields.len());
            for (name, val) in fields.iter() {
                let ty = resolve_expr_and_guards(val, schema, env, guards)?;
                resolved.push((name.clone(), Arc::new(ty)));
            }
            Some(Type::record_with_required_attributes(
                resolved,
                OpenTag::ClosedAttributes,
            ))
        }
        ExprKind::Slot(_) | ExprKind::Unknown(_) => None,
    }
}

/// 批量严格校验 `(RequestEnv, pred_expr)` 列表：将全部可解析候选合并进单个 [`PolicySet`]，
/// 仅调用一次 [`Validator::validate`]（`ValidationMode::Strict`）即可按 `PolicyId` 筛出全部合法项。
pub(crate) fn filter_strict_valid_env_predicates(
    validator: &Validator,
    candidates: &[(&RequestEnv, &str)],
) -> Vec<bool> {
    let mut valid = vec![false; candidates.len()];
    if candidates.is_empty() {
        return valid;
    }
    let mut batch = PolicySet::new();
    let mut parsed_ids: Vec<Option<PolicyId>> = Vec::with_capacity(candidates.len());
    for (idx, (env, pred_expr)) in candidates.iter().enumerate() {
        let p_ty = env.principal();
        let a_uid = env.action();
        let r_ty = env.resource();
        let src = format!(
            "permit(principal is {p_ty}, action == {a_uid}, resource is {r_ty}) when {{\n{pred_expr}\n}};"
        );
        let pid = PolicyId::new(format!("__dw_sa_pred_{idx}"));
        if let Ok(policy) = Policy::parse(Some(pid.clone()), &src)
            && batch.add(policy).is_ok()
        {
            parsed_ids.push(Some(pid));
        } else {
            parsed_ids.push(None);
        }
    }
    if batch.is_empty() {
        return valid;
    }
    let result = validator.validate(&batch, ValidationMode::Strict);
    if result.validation_passed() {
        for (slot, pid) in valid.iter_mut().zip(parsed_ids.iter()) {
            *slot = pid.is_some();
        }
        return valid;
    }
    let failed: HashSet<&PolicyId> = result
        .validation_errors()
        .map(|err| err.policy_id())
        .collect();
    for (slot, pid) in valid.iter_mut().zip(parsed_ids.iter()) {
        if let Some(id) = pid {
            *slot = !failed.contains(&id);
        }
    }
    valid
}

/// 严格校验安全网：确保进入格节点或公理列表的每条 Cedar 谓词均通过 `ValidationMode::Strict`。
pub(crate) fn is_strict_valid_predicate(
    validator: &Validator,
    env: &RequestEnv,
    pred_expr: &str,
) -> bool {
    let p_ty = env.principal();
    let a_uid = env.action();
    let r_ty = env.resource();
    let src = format!(
        "permit(principal is {p_ty}, action == {a_uid}, resource is {r_ty}) when {{\n{pred_expr}\n}};"
    );
    src.parse::<PolicySet>().is_ok_and(|pset| {
        validator
            .validate(&pset, ValidationMode::Strict)
            .validation_passed()
    })
}

pub(crate) fn wrap_with_guards(
    expr_str: &str,
    guards: &[String],
    needs_inner_parens: bool,
) -> String {
    if guards.is_empty() {
        expr_str.to_string()
    } else if needs_inner_parens {
        format!("({} && ({expr_str}))", guards.join(" && "))
    } else {
        format!("({} && {expr_str})", guards.join(" && "))
    }
}

pub(crate) fn negate_with_guards(
    expr_str: &str,
    guards: &[String],
    needs_inner_parens: bool,
) -> String {
    if guards.is_empty() {
        format!("!({expr_str})")
    } else if needs_inner_parens {
        format!("!({} && ({expr_str}))", guards.join(" && "))
    } else {
        format!("!({} && {expr_str})", guards.join(" && "))
    }
}

pub(crate) fn is_deterministic_path(expr: &Expr) -> bool {
    match expr.expr_kind() {
        ExprKind::Var(Var::Principal | Var::Resource) => true,
        ExprKind::GetAttr { expr: base, .. } => match base.expr_kind() {
            ExprKind::Var(Var::Context | Var::Principal | Var::Resource) => true,
            ExprKind::GetAttr { .. }
            | ExprKind::BinaryApp {
                op: BinaryOp::GetTag,
                ..
            } => is_deterministic_path(base),
            _ => false,
        },
        ExprKind::BinaryApp {
            op: BinaryOp::GetTag,
            arg1,
            arg2,
        } => {
            is_deterministic_path(arg1)
                && matches!(arg2.expr_kind(), ExprKind::Lit(Literal::String(_)))
        }
        _ => false,
    }
}

fn is_existence_guard(expr: &Expr) -> bool {
    matches!(
        expr.expr_kind(),
        ExprKind::HasAttr { .. }
            | ExprKind::ExtHasAttr { .. }
            | ExprKind::BinaryApp {
                op: BinaryOp::HasTag,
                ..
            }
    )
}

pub(crate) fn collect_lexical_guards(
    expr: &Expr,
    schema: &ValidatorSchema,
    env: &RequestEnv,
    leaf_ids: &BTreeSet<&str>,
    out: &mut Vec<String>,
) {
    if eval_static_bool_in_env(expr, schema, env).is_some() {
        return;
    }
    match expr.expr_kind() {
        ExprKind::And { left, right } => {
            collect_lexical_guards(left, schema, env, leaf_ids, out);
            collect_lexical_guards(right, schema, env, leaf_ids, out);
        }
        _ if is_existence_guard(expr) && !contains_hoisted_context_path(expr, leaf_ids) => {
            push_unique(out, expr.to_string());
        }
        _ => {}
    }
}

fn flatten_and<'e>(expr: &'e Expr, out: &mut Vec<&'e Expr>) {
    match expr.expr_kind() {
        ExprKind::And { left, right } => {
            flatten_and(left, out);
            flatten_and(right, out);
        }
        _ => out.push(expr),
    }
}

fn extract_long_const(expr: &Expr) -> Option<i64> {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::Long(n)) => Some(*n),
        ExprKind::UnaryApp {
            op: UnaryOp::Neg,
            arg,
        } => extract_long_const(arg)?.checked_neg(),
        _ => None,
    }
}

fn extract_scalar_const(expr: &Expr) -> Option<Literal> {
    match expr.expr_kind() {
        ExprKind::Lit(lit @ (Literal::String(_) | Literal::EntityUID(_))) => Some(lit.clone()),
        _ => extract_long_const(expr).map(Literal::Long),
    }
}

fn is_long_comparison_atom(expr: &Expr) -> bool {
    match expr.expr_kind() {
        ExprKind::BinaryApp {
            op: BinaryOp::Less | BinaryOp::LessEq,
            arg1,
            arg2,
        } => {
            (is_deterministic_path(arg1) && extract_long_const(arg2).is_some())
                || (is_deterministic_path(arg2) && extract_long_const(arg1).is_some())
        }
        _ => false,
    }
}

fn is_decomposable_bool_expr(expr: &Expr) -> bool {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::Bool(_))
        | ExprKind::And { .. }
        | ExprKind::Or { .. }
        | ExprKind::UnaryApp {
            op: UnaryOp::Not, ..
        }
        | ExprKind::If { .. } => true,
        ExprKind::Is { expr: inner, .. }
            if matches!(
                inner.expr_kind(),
                ExprKind::Var(Var::Principal | Var::Resource | Var::Action)
            ) =>
        {
            true
        }
        ExprKind::BinaryApp {
            op: BinaryOp::Eq,
            arg1,
            arg2,
        } => {
            matches!(arg1.expr_kind(), ExprKind::Lit(Literal::Bool(_)))
                || matches!(arg2.expr_kind(), ExprKind::Lit(Literal::Bool(_)))
                || (is_deterministic_path(arg1) && extract_scalar_const(arg2).is_some())
                || (is_deterministic_path(arg2) && extract_scalar_const(arg1).is_some())
        }
        ExprKind::BinaryApp {
            op: BinaryOp::Less | BinaryOp::LessEq,
            ..
        } => is_long_comparison_atom(expr),
        ExprKind::ExtensionFunctionApp { fn_name, args } => {
            fn_name.to_string() == "isInRange"
                && args.len() >= 2
                && is_deterministic_path(&args[0])
                && args[1..].iter().all(|a| extract_ip_literal(a).is_some())
        }
        ExprKind::BinaryApp {
            op: BinaryOp::In,
            arg1,
            arg2,
        } if is_deterministic_path(arg1) => {
            matches!(arg2.expr_kind(), ExprKind::Lit(Literal::EntityUID(_)))
                || matches!(arg2.expr_kind(), ExprKind::Set(elems) if !elems.is_empty()
                    && elems
                        .iter()
                        .all(|e| matches!(e.expr_kind(), ExprKind::Lit(Literal::EntityUID(_)))))
        }
        _ => false,
    }
}

/// 当 `!(arg)` 是引用可选属性或标签的不可分解否定布尔原子（如 `!(context.a <= datetime(...))`）时，
/// 返回非空守卫列表，使守卫保持在否定外侧：`(guard && !(arg))`。
fn guarded_negated_bool_atom_guards(
    arg: &Expr,
    schema: &ValidatorSchema,
    env: &RequestEnv,
) -> Option<Vec<String>> {
    if is_decomposable_bool_expr(arg) {
        return None;
    }
    let mut guards = Vec::new();
    let ty = resolve_expr_and_guards(arg, schema, env, &mut guards)?;
    (matches!(ty, Type::Bool(_)) && !guards.is_empty()).then_some(guards)
}

/// 收集在 `expr` 的每条正向求值路径上必然被消费的 `has` / `hasTag` 存在性守卫。
fn required_guards_of_expr(
    expr: &Expr,
    schema: &ValidatorSchema,
    env: &RequestEnv,
    leaf_ids: &BTreeSet<&str>,
    pol: Pol,
) -> HashSet<String> {
    if eval_static_bool_in_env(expr, schema, env).is_some() {
        return HashSet::new();
    }
    match expr.expr_kind() {
        ExprKind::And { left, right } => {
            let mut out = required_guards_of_expr(left, schema, env, leaf_ids, pol);
            out.extend(required_guards_of_expr(right, schema, env, leaf_ids, pol));
            out
        }
        ExprKind::Or { left, right } => {
            if eval_static_bool_in_env(left, schema, env) == Some(false) {
                return required_guards_of_expr(right, schema, env, leaf_ids, pol);
            }
            if eval_static_bool_in_env(right, schema, env) == Some(false) {
                return required_guards_of_expr(left, schema, env, leaf_ids, pol);
            }
            let l = required_guards_of_expr(left, schema, env, leaf_ids, pol);
            let r = required_guards_of_expr(right, schema, env, leaf_ids, pol);
            l.intersection(&r).cloned().collect()
        }
        ExprKind::UnaryApp {
            op: UnaryOp::Not,
            arg,
        } => {
            if contains_hoisted_context_path(arg, leaf_ids) {
                return HashSet::new();
            }
            // Cedar 将 `x >= n` / `x > n` 脱糖为 `!(x < n)` / `!(x <= n)`；
            // 正极性下区间树子节点自带存在性守卫并消费之，负极性保留守卫以区分缺值与被禁区间。
            if pol == Pol::Pos && is_long_comparison_atom(arg) {
                let mut guards = Vec::new();
                if resolve_expr_and_guards(arg, schema, env, &mut guards)
                    .is_some_and(|ty| matches!(ty, Type::Bool(_)))
                {
                    return guards.into_iter().collect();
                }
                return HashSet::new();
            }
            guarded_negated_bool_atom_guards(arg, schema, env)
                .map(|gs| gs.into_iter().collect())
                .unwrap_or_default()
        }
        ExprKind::BinaryApp {
            op: BinaryOp::Less | BinaryOp::LessEq,
            ..
        } if is_long_comparison_atom(expr) && pol == Pol::Neg => HashSet::new(),
        ExprKind::BinaryApp {
            op: BinaryOp::Eq,
            arg1,
            arg2,
        } if matches!(
            (arg1.expr_kind(), arg2.expr_kind()),
            (ExprKind::Lit(Literal::Bool(false)), _) | (_, ExprKind::Lit(Literal::Bool(false)))
        ) =>
        {
            HashSet::new()
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => match eval_static_bool_in_env(test_expr, schema, env) {
            Some(true) => required_guards_of_expr(then_expr, schema, env, leaf_ids, pol),
            Some(false) => required_guards_of_expr(else_expr, schema, env, leaf_ids, pol),
            None => {
                let mut out = required_guards_of_expr(test_expr, schema, env, leaf_ids, Pol::Neg);
                let t = required_guards_of_expr(then_expr, schema, env, leaf_ids, pol);
                let e = required_guards_of_expr(else_expr, schema, env, leaf_ids, pol);
                out.extend(t.intersection(&e).cloned());
                out
            }
        },
        _ => {
            if contains_hoisted_context_path(expr, leaf_ids) {
                return HashSet::new();
            }
            let mut guards = Vec::new();
            if resolve_expr_and_guards(expr, schema, env, &mut guards).is_some() {
                guards.into_iter().collect()
            } else {
                HashSet::new()
            }
        }
    }
}

fn var_axis_family(var: Var) -> AxisFamily {
    match var {
        Var::Principal => AxisFamily::Principal,
        Var::Action => AxisFamily::Action,
        Var::Resource => AxisFamily::Resource,
        Var::Context => AxisFamily::Context,
    }
}

fn head_axis_family(expr: &Expr) -> Option<AxisFamily> {
    match expr.expr_kind() {
        ExprKind::Var(v) => Some(var_axis_family(*v)),
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
        | ExprKind::Like { expr: base, .. }
        | ExprKind::Is { expr: base, .. }
        | ExprKind::UnaryApp { arg: base, .. } => head_axis_family(base),
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            head_axis_family(arg1).or_else(|| head_axis_family(arg2))
        }
        ExprKind::ExtensionFunctionApp { args, .. } | ExprKind::Set(args) => {
            args.iter().find_map(head_axis_family)
        }
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            head_axis_family(left).or_else(|| head_axis_family(right))
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => head_axis_family(test_expr)
            .or_else(|| head_axis_family(then_expr))
            .or_else(|| head_axis_family(else_expr)),
        ExprKind::Record(fields) => fields.values().find_map(head_axis_family),
        ExprKind::Lit(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => None,
    }
}

fn expr_axis_family(expr: &Expr) -> AxisFamily {
    head_axis_family(expr).unwrap_or(AxisFamily::Context)
}

// ---------------------------------------------------------------------------
// 极性感知静态格构造器（无 `other` 补集子节点）
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Pol {
    Pos,
    Neg,
}

impl Pol {
    fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum LongCmpKind {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, Copy)]
struct LongConstraint {
    kind: LongCmpKind,
    value: i64,
    pol: Pol,
}

fn eval_long_cmp(sample: i128, kind: LongCmpKind, rhs: i128) -> bool {
    match kind {
        LongCmpKind::Eq => sample == rhs,
        LongCmpKind::Lt => sample < rhs,
        LongCmpKind::Le => sample <= rhs,
        LongCmpKind::Gt => sample > rhs,
        LongCmpKind::Ge => sample >= rhs,
    }
}

#[derive(Debug)]
struct LongDimEntry {
    family: AxisFamily,
    guards: Vec<String>,
    eq_values: BTreeSet<i64>,
    has_ordering: bool,
    constraints: Vec<LongConstraint>,
}

#[derive(Debug)]
struct ScalarDimEntry {
    family: AxisFamily,
    guards: Vec<String>,
    constants: BTreeSet<String>,
}

#[derive(Debug)]
struct CidrDimEntry {
    family: AxisFamily,
    guards: Vec<String>,
    cidrs: BTreeSet<Cidr>,
}

#[derive(Debug)]
struct SingleParentDimEntry {
    family: AxisFamily,
    path_str: String,
    guards: Vec<String>,
    targets: BTreeSet<String>,
}

struct BoolAtomSpec {
    key: String,
    family: AxisFamily,
    raw_expr: String,
    pos_label: String,
    neg_label: String,
    guards: Vec<String>,
    needs_inner_parens: bool,
}

#[derive(Debug)]
struct BoolAtomEntry {
    family: AxisFamily,
    raw_expr: String,
    pos_label: String,
    neg_label: String,
    guards: Vec<String>,
    needs_inner_parens: bool,
    has_pos: bool,
    has_neg: bool,
}

struct CompiledChild {
    label: String,
    cedar_expr: String,
    term: Term,
    extra_enforce: Vec<Term>,
}

fn make_flat_static_lattice(
    key: String,
    family: AxisFamily,
    kind: TemporalLatticeKind,
    priority: DimPriority,
    children: Vec<CompiledChild>,
) -> Option<TemporalLattice> {
    if children.is_empty() {
        return None;
    }
    let child_ids: Vec<usize> = (1..=children.len()).collect();
    let mut nodes = Vec::with_capacity(children.len() + 1);
    let mut compiled_terms = Vec::with_capacity(children.len() + 1);
    nodes.push(LatticeNode {
        id: 0,
        label: TOP_LABEL.to_string(),
        cedar_expr: None,
        parent: None,
        children: child_ids,
    });
    compiled_terms.push(None);
    for (idx, child) in children.into_iter().enumerate() {
        let id = idx + 1;
        nodes.push(LatticeNode {
            id,
            label: child.label,
            cedar_expr: Some(child.cedar_expr),
            parent: Some(0),
            children: Vec::new(),
        });
        compiled_terms.push(Some(CompiledPredicateTerm::with_enforce(
            id,
            child.term,
            child.extra_enforce,
        )));
    }
    Some(TemporalLattice {
        key,
        family,
        kind,
        priority,
        nodes,
        compiled_terms,
    })
}

struct IntervalCandidate {
    label: String,
    raw_expr: String,
    pos_hits: usize,
    neg_hits: usize,
}

fn format_long_interval(key: &str, lo: Option<i128>, hi: Option<i128>) -> Option<(String, String)> {
    match (lo, hi) {
        (None, Some(h)) => {
            let h64 = i64::try_from(h).ok()?;
            Some((format!("< {h64}"), format!("{key} < {h64}")))
        }
        (Some(l), None) => {
            let l64 = i64::try_from(l).ok()?;
            Some((format!(">= {l64}"), format!("{key} >= {l64}")))
        }
        (Some(l), Some(h)) if l + 1 == h => {
            let l64 = i64::try_from(l).ok()?;
            Some((format!("== {l64}"), format!("{key} == {l64}")))
        }
        (Some(l), Some(h)) => {
            let l64 = i64::try_from(l).ok()?;
            let h64 = i64::try_from(h).ok()?;
            Some((
                format!("[{l64}, {h64})"),
                format!("{key} >= {l64} && {key} < {h64}"),
            ))
        }
        (None, None) => None,
    }
}

fn build_long_interval_lattice(
    key: String,
    entry: LongDimEntry,
    validator: &Validator,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> Option<TemporalLattice> {
    let mut cut_set = BTreeSet::new();
    for c in &entry.constraints {
        let v = i128::from(c.value);
        match c.kind {
            LongCmpKind::Lt | LongCmpKind::Ge => {
                cut_set.insert(v);
            }
            LongCmpKind::Le | LongCmpKind::Gt => {
                cut_set.insert(v + 1);
            }
            LongCmpKind::Eq => {
                cut_set.insert(v);
                cut_set.insert(v + 1);
            }
        }
    }
    let min_i64 = i128::from(i64::MIN);
    let max_i64 = i128::from(i64::MAX);
    let cuts: Vec<i128> = cut_set
        .into_iter()
        .filter(|&c| c > min_i64 && c <= max_i64)
        .collect();
    if cuts.is_empty() {
        return None;
    }

    let mut intervals = Vec::with_capacity(cuts.len() + 1);
    for idx in 0..=cuts.len() {
        let lo = if idx == 0 { None } else { Some(cuts[idx - 1]) };
        let hi = cuts.get(idx).copied();
        let sample = match (lo, hi) {
            (Some(l), _) => l,
            (None, Some(h)) => h - 1,
            (None, None) => continue,
        };
        let Some((label, raw_expr)) = format_long_interval(&key, lo, hi) else {
            continue;
        };
        let mut pos_hits = 0usize;
        let mut neg_hits = 0usize;
        for c in &entry.constraints {
            let holds = eval_long_cmp(sample, c.kind, i128::from(c.value));
            if (holds && c.pol == Pol::Pos) || (!holds && c.pol == Pol::Neg) {
                pos_hits += 1;
            } else {
                neg_hits += 1;
            }
        }
        intervals.push(IntervalCandidate {
            label,
            raw_expr,
            pos_hits,
            neg_hits,
        });
    }

    // 保留隐式 `ReducePred(TOP)` 残余：存在 `pos_hits == 0` 区间则全部省略，
    // 否则省略 `pos_hits - neg_hits` 最小的那 1 个区间。
    let has_zero_pos = intervals.iter().any(|iv| iv.pos_hits == 0);
    let drop_idx = if has_zero_pos {
        None
    } else {
        intervals
            .iter()
            .enumerate()
            .min_by_key(|(_, iv)| {
                i128::try_from(iv.pos_hits).unwrap_or(i128::MAX)
                    - i128::try_from(iv.neg_hits).unwrap_or(i128::MAX)
            })
            .map(|(i, _)| i)
    };

    let env = env_bundle.env();
    let mut children = Vec::new();
    for (idx, iv) in intervals.into_iter().enumerate() {
        if has_zero_pos && iv.pos_hits == 0 {
            continue;
        }
        if drop_idx == Some(idx) {
            continue;
        }
        let cedar_expr = wrap_with_guards(&iv.raw_expr, &entry.guards, false);
        if is_strict_valid_predicate(validator, env, &cedar_expr)
            && let Some((term, extra_enforce)) =
                compile_cedar_predicate_term(bundle, env_bundle, &cedar_expr)
        {
            children.push(CompiledChild {
                label: iv.label,
                cedar_expr,
                term,
                extra_enforce,
            });
        }
    }

    make_flat_static_lattice(
        key,
        entry.family,
        TemporalLatticeKind::IntegerIntervalTree,
        DimPriority::High,
        children,
    )
}

struct LatticeBuilder<'a> {
    vschema: &'a ValidatorSchema,
    env: &'a RequestEnv,
    single_parent_types: &'a [String],
    leaf_ids: &'a BTreeSet<&'a str>,
    scalars: BTreeMap<String, ScalarDimEntry>,
    long_dims: BTreeMap<String, LongDimEntry>,
    cidrs: BTreeMap<String, CidrDimEntry>,
    single_parents: BTreeMap<String, SingleParentDimEntry>,
    bool_atoms: BTreeMap<String, BoolAtomEntry>,
}

impl<'a> LatticeBuilder<'a> {
    fn new(
        vschema: &'a ValidatorSchema,
        env: &'a RequestEnv,
        single_parent_types: &'a [String],
        leaf_ids: &'a BTreeSet<&'a str>,
    ) -> Self {
        Self {
            vschema,
            env,
            single_parent_types,
            leaf_ids,
            scalars: BTreeMap::new(),
            long_dims: BTreeMap::new(),
            cidrs: BTreeMap::new(),
            single_parents: BTreeMap::new(),
            bool_atoms: BTreeMap::new(),
        }
    }

    fn record_scalar(&mut self, path: &Expr, lit: &Literal, pol: Pol) {
        if contains_hoisted_context_path(path, self.leaf_ids) {
            return;
        }
        let mut guards = Vec::new();
        let Some(path_ty) = resolve_expr_and_guards(path, self.vschema, self.env, &mut guards)
        else {
            return;
        };
        let key = path.to_string();
        let family = expr_axis_family(path);
        match lit {
            Literal::Long(n) if matches!(path_ty, Type::Long) => {
                let entry = self.long_dims.entry(key).or_insert_with(|| LongDimEntry {
                    family,
                    guards,
                    eq_values: BTreeSet::new(),
                    has_ordering: false,
                    constraints: Vec::new(),
                });
                entry.eq_values.insert(*n);
                entry.constraints.push(LongConstraint {
                    kind: LongCmpKind::Eq,
                    value: *n,
                    pol,
                });
            }
            Literal::String(_) if matches!(path_ty, Type::String) => {
                let entry = self.scalars.entry(key).or_insert_with(|| ScalarDimEntry {
                    family,
                    guards,
                    constants: BTreeSet::new(),
                });
                entry.constants.insert(lit.to_string());
            }
            Literal::EntityUID(uid)
                if single_entity_type(&path_ty).is_some_and(|ety| ety == uid.entity_type()) =>
            {
                let entry = self.scalars.entry(key).or_insert_with(|| ScalarDimEntry {
                    family,
                    guards,
                    constants: BTreeSet::new(),
                });
                entry.constants.insert(lit.to_string());
            }
            _ => {}
        }
    }

    fn record_long_cmp(&mut self, path: &Expr, kind: LongCmpKind, value: i64, pol: Pol) {
        if contains_hoisted_context_path(path, self.leaf_ids) {
            return;
        }
        let mut guards = Vec::new();
        let Some(path_ty) = resolve_expr_and_guards(path, self.vschema, self.env, &mut guards)
        else {
            return;
        };
        if !matches!(path_ty, Type::Long) {
            return;
        }
        let key = path.to_string();
        let family = expr_axis_family(path);
        let entry = self.long_dims.entry(key).or_insert_with(|| LongDimEntry {
            family,
            guards,
            eq_values: BTreeSet::new(),
            has_ordering: false,
            constraints: Vec::new(),
        });
        entry.has_ordering = true;
        entry.constraints.push(LongConstraint { kind, value, pol });
    }

    fn record_cidr(&mut self, path: &Expr, cidr: Cidr) {
        if contains_hoisted_context_path(path, self.leaf_ids) {
            return;
        }
        let mut guards = Vec::new();
        let Some(path_ty) = resolve_expr_and_guards(path, self.vschema, self.env, &mut guards)
        else {
            return;
        };
        if extension_name(&path_ty).as_deref() != Some("ipaddr") {
            return;
        }
        let key = path.to_string();
        let family = expr_axis_family(path);
        let entry = self.cidrs.entry(key).or_insert_with(|| CidrDimEntry {
            family,
            guards,
            cidrs: BTreeSet::new(),
        });
        entry.cidrs.insert(cidr);
    }

    fn record_in_entity(&mut self, path: &Expr, target: &EntityUID, pol: Pol) {
        if contains_hoisted_context_path(path, self.leaf_ids) {
            return;
        }
        let mut guards = Vec::new();
        let Some(path_ty) = resolve_expr_and_guards(path, self.vschema, self.env, &mut guards)
        else {
            return;
        };
        let child_ty = single_entity_type(&path_ty);
        if let Some(c) = child_ty
            && !entity_type_can_be_in(self.vschema, c, target.entity_type())
        {
            return;
        }
        let path_str = path.to_string();
        let family = expr_axis_family(path);
        if let Some(c) = child_ty
            && is_safe_single_parent_relation(
                self.vschema,
                c,
                target.entity_type(),
                self.single_parent_types,
            )
        {
            let parent_ty = target.entity_type().to_string();
            let key = format!("{path_str} in {parent_ty}");
            let entry = self
                .single_parents
                .entry(key)
                .or_insert_with(|| SingleParentDimEntry {
                    family,
                    path_str,
                    guards,
                    targets: BTreeSet::new(),
                });
            entry.targets.insert(target.to_string());
        } else {
            let raw = format!("{path_str} in {target}");
            self.record_bool_atom_raw(
                BoolAtomSpec {
                    key: raw.clone(),
                    family,
                    raw_expr: raw,
                    pos_label: format!("in {target}"),
                    neg_label: format!("not in {target}"),
                    guards,
                    needs_inner_parens: false,
                },
                pol,
            );
        }
    }

    fn record_bool_atom_expr(&mut self, expr: &Expr, pol: Pol) {
        if contains_hoisted_context_path(expr, self.leaf_ids) {
            return;
        }
        let mut guards = Vec::new();
        let Some(ty) = resolve_expr_and_guards(expr, self.vschema, self.env, &mut guards) else {
            return;
        };
        if !matches!(ty, Type::Bool(_)) {
            return;
        }
        let raw = expr.to_string();
        let needs_inner_parens = matches!(
            expr.expr_kind(),
            ExprKind::If { .. } | ExprKind::Or { .. } | ExprKind::And { .. }
        );
        let (pos_label, neg_label) = if is_deterministic_path(expr) {
            ("== true".to_string(), "== false".to_string())
        } else {
            (
                wrap_with_guards(&raw, &guards, needs_inner_parens),
                negate_with_guards(&raw, &guards, needs_inner_parens),
            )
        };
        self.record_bool_atom_raw(
            BoolAtomSpec {
                key: raw.clone(),
                family: expr_axis_family(expr),
                raw_expr: raw,
                pos_label,
                neg_label,
                guards,
                needs_inner_parens,
            },
            pol,
        );
    }

    fn record_bool_atom_raw(&mut self, spec: BoolAtomSpec, pol: Pol) {
        let entry = self
            .bool_atoms
            .entry(spec.key)
            .or_insert_with(|| BoolAtomEntry {
                family: spec.family,
                raw_expr: spec.raw_expr,
                pos_label: spec.pos_label,
                neg_label: spec.neg_label,
                guards: spec.guards,
                needs_inner_parens: spec.needs_inner_parens,
                has_pos: false,
                has_neg: false,
            });
        match pol {
            Pol::Pos => entry.has_pos = true,
            Pol::Neg => entry.has_neg = true,
        }
    }

    fn visit_scope_constraint(
        &mut self,
        var: Var,
        constraint: &PrincipalOrResourceConstraint,
        pol: Pol,
    ) {
        let path = Expr::var(var);
        match constraint {
            PrincipalOrResourceConstraint::Eq(EntityReference::EUID(uid)) => {
                self.record_scalar(&path, &Literal::EntityUID(uid.clone()), pol);
            }
            PrincipalOrResourceConstraint::In(EntityReference::EUID(uid))
            | PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(uid)) => {
                self.record_in_entity(&path, uid, pol);
            }
            _ => {}
        }
    }

    fn visit_policy(&mut self, policy: &CorePolicy) {
        let base_pol = match policy.effect() {
            CoreEffect::Permit => Pol::Pos,
            CoreEffect::Forbid => Pol::Neg,
        };
        self.visit_scope_constraint(
            Var::Principal,
            policy.principal_constraint().as_inner(),
            base_pol,
        );
        self.visit_scope_constraint(
            Var::Resource,
            policy.resource_constraint().as_inner(),
            base_pol,
        );
        if let Some(cond) = policy.non_scope_constraints() {
            self.visit_bool_expr(cond, base_pol);
        }
    }

    fn visit_bool_expr(&mut self, expr: &Expr, pol: Pol) {
        if eval_static_bool_in_env(expr, self.vschema, self.env).is_some() {
            return;
        }
        match expr.expr_kind() {
            ExprKind::Lit(Literal::Bool(_)) => {}
            ExprKind::And { .. } => {
                let mut conjuncts = Vec::new();
                flatten_and(expr, &mut conjuncts);
                let mut consumed_guards = HashSet::new();
                for c in &conjuncts {
                    if eval_static_bool_in_env(c, self.vschema, self.env) != Some(true) {
                        consumed_guards.extend(required_guards_of_expr(
                            c,
                            self.vschema,
                            self.env,
                            self.leaf_ids,
                            pol,
                        ));
                    }
                }
                for c in conjuncts {
                    if eval_static_bool_in_env(c, self.vschema, self.env) == Some(true) {
                        continue;
                    }
                    if is_existence_guard(c) && consumed_guards.contains(&c.to_string()) {
                        continue;
                    }
                    self.visit_bool_expr(c, pol);
                }
            }
            ExprKind::Or { left, right } => {
                if eval_static_bool_in_env(left, self.vschema, self.env) != Some(false) {
                    self.visit_bool_expr(left, pol);
                }
                if eval_static_bool_in_env(right, self.vschema, self.env) != Some(false) {
                    self.visit_bool_expr(right, pol);
                }
            }
            ExprKind::UnaryApp {
                op: UnaryOp::Not,
                arg,
            } => {
                if guarded_negated_bool_atom_guards(arg, self.vschema, self.env).is_some() {
                    self.record_bool_atom_expr(expr, pol);
                } else {
                    self.visit_bool_expr(arg, pol.flip());
                }
            }
            ExprKind::If {
                test_expr,
                then_expr,
                else_expr,
            } => match eval_static_bool_in_env(test_expr, self.vschema, self.env) {
                Some(true) => self.visit_bool_expr(then_expr, pol),
                Some(false) => self.visit_bool_expr(else_expr, pol),
                None => match (
                    eval_static_bool_in_env(then_expr, self.vschema, self.env),
                    eval_static_bool_in_env(else_expr, self.vschema, self.env),
                ) {
                    (Some(true), Some(true)) | (Some(false), Some(false)) => {}
                    (Some(true), Some(false)) => self.visit_bool_expr(test_expr, pol),
                    (Some(false), Some(true)) => self.visit_bool_expr(test_expr, pol.flip()),
                    (Some(false), None) => {
                        // `if c then false else e` == `!c && e`
                        self.visit_bool_expr(test_expr, pol.flip());
                        self.visit_bool_expr(else_expr, pol);
                    }
                    (None, Some(true)) => {
                        // `if c then e else true` == `!c || e`
                        self.visit_bool_expr(test_expr, pol.flip());
                        self.visit_bool_expr(then_expr, pol);
                    }
                    (Some(true), None) => {
                        // `if c then true else e` == `c || e`
                        self.visit_bool_expr(test_expr, pol);
                        self.visit_bool_expr(else_expr, pol);
                    }
                    (None, Some(false)) => {
                        // `if c then e else false` == `c && e`
                        self.visit_bool_expr(test_expr, pol);
                        self.visit_bool_expr(then_expr, pol);
                    }
                    (None, None) => {
                        self.visit_bool_expr(test_expr, Pol::Pos);
                        self.visit_bool_expr(test_expr, Pol::Neg);
                        self.visit_bool_expr(then_expr, pol);
                        self.visit_bool_expr(else_expr, pol);
                    }
                },
            },
            ExprKind::Is { expr: inner, .. }
                if matches!(
                    inner.expr_kind(),
                    ExprKind::Var(Var::Principal | Var::Resource | Var::Action)
                ) => {}
            ExprKind::BinaryApp {
                op: BinaryOp::Eq,
                arg1,
                arg2,
            } => {
                if let ExprKind::Lit(Literal::Bool(b)) = arg1.expr_kind() {
                    self.visit_bool_expr(arg2, if *b { pol } else { pol.flip() });
                    return;
                }
                if let ExprKind::Lit(Literal::Bool(b)) = arg2.expr_kind() {
                    self.visit_bool_expr(arg1, if *b { pol } else { pol.flip() });
                    return;
                }
                if is_deterministic_path(arg1)
                    && let Some(lit) = extract_scalar_const(arg2)
                {
                    self.record_scalar(arg1, &lit, pol);
                    return;
                }
                if is_deterministic_path(arg2)
                    && let Some(lit) = extract_scalar_const(arg1)
                {
                    self.record_scalar(arg2, &lit, pol);
                    return;
                }
                self.record_bool_atom_expr(expr, pol);
            }
            ExprKind::BinaryApp {
                op: op @ (BinaryOp::Less | BinaryOp::LessEq),
                arg1,
                arg2,
            } => {
                if is_deterministic_path(arg1)
                    && let Some(val) = extract_long_const(arg2)
                {
                    let kind = if *op == BinaryOp::Less {
                        LongCmpKind::Lt
                    } else {
                        LongCmpKind::Le
                    };
                    self.record_long_cmp(arg1, kind, val, pol);
                    return;
                }
                if is_deterministic_path(arg2)
                    && let Some(val) = extract_long_const(arg1)
                {
                    let kind = if *op == BinaryOp::Less {
                        LongCmpKind::Gt
                    } else {
                        LongCmpKind::Ge
                    };
                    self.record_long_cmp(arg2, kind, val, pol);
                    return;
                }
                self.record_bool_atom_expr(expr, pol);
            }
            ExprKind::ExtensionFunctionApp { fn_name, args }
                if fn_name.to_string() == "isInRange"
                    && args.len() >= 2
                    && is_deterministic_path(&args[0])
                    && args[1..].iter().all(|a| extract_ip_literal(a).is_some()) =>
            {
                for arg in &args[1..] {
                    if let Some(cidr) = extract_ip_literal(arg) {
                        self.record_cidr(&args[0], cidr);
                    }
                }
            }
            ExprKind::BinaryApp {
                op: BinaryOp::In,
                arg1,
                arg2,
            } => {
                if is_deterministic_path(arg1) {
                    if let ExprKind::Lit(Literal::EntityUID(uid)) = arg2.expr_kind() {
                        self.record_in_entity(arg1, uid, pol);
                        return;
                    }
                    if let ExprKind::Set(elems) = arg2.expr_kind()
                        && !elems.is_empty()
                        && elems
                            .iter()
                            .all(|e| matches!(e.expr_kind(), ExprKind::Lit(Literal::EntityUID(_))))
                    {
                        for elem in elems.iter() {
                            if let ExprKind::Lit(Literal::EntityUID(uid)) = elem.expr_kind() {
                                self.record_in_entity(arg1, uid, pol);
                            }
                        }
                        return;
                    }
                }
                self.record_bool_atom_expr(expr, pol);
            }
            _ => {
                self.record_bool_atom_expr(expr, pol);
            }
        }
    }

    fn finish(
        self,
        validator: &Validator,
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
    ) -> Vec<TemporalLattice> {
        let mut dims = Vec::new();

        // 1. 标量等值树（`principal`/`resource`/String/EntityUID，无 `other` 子节点）。
        for (key, entry) in self.scalars {
            let mut children = Vec::new();
            for lit in entry.constants {
                let cedar_expr = wrap_with_guards(&format!("{key} == {lit}"), &entry.guards, false);
                if is_strict_valid_predicate(validator, self.env, &cedar_expr)
                    && let Some((term, extra_enforce)) =
                        compile_cedar_predicate_term(bundle, env_bundle, &cedar_expr)
                {
                    children.push(CompiledChild {
                        label: format!("== {lit}"),
                        cedar_expr,
                        term,
                        extra_enforce,
                    });
                }
            }
            if let Some(lat) = make_flat_static_lattice(
                key,
                entry.family,
                TemporalLatticeKind::StaticTree,
                DimPriority::High,
                children,
            ) {
                dims.push(lat);
            }
        }

        // 1b & 2. `Long` 路径：纯 `==` 归入 `StaticTree`，含序比较归入 `IntegerIntervalTree`。
        for (key, entry) in self.long_dims {
            if entry.has_ordering {
                if let Some(lat) =
                    build_long_interval_lattice(key, entry, validator, bundle, env_bundle)
                {
                    dims.push(lat);
                }
            } else {
                let mut children = Vec::new();
                for n in entry.eq_values {
                    let cedar_expr =
                        wrap_with_guards(&format!("{key} == {n}"), &entry.guards, false);
                    if is_strict_valid_predicate(validator, self.env, &cedar_expr)
                        && let Some((term, extra_enforce)) =
                            compile_cedar_predicate_term(bundle, env_bundle, &cedar_expr)
                    {
                        children.push(CompiledChild {
                            label: format!("== {n}"),
                            cedar_expr,
                            term,
                            extra_enforce,
                        });
                    }
                }
                if let Some(lat) = make_flat_static_lattice(
                    key,
                    entry.family,
                    TemporalLatticeKind::StaticTree,
                    DimPriority::High,
                    children,
                ) {
                    dims.push(lat);
                }
            }
        }

        // 3. CIDR 前缀包含树（`CidrTree`, `High`）。
        for (key, entry) in self.cidrs {
            let valid_cidrs: Vec<Cidr> = entry
                .cidrs
                .into_iter()
                .filter(|c| {
                    let raw = format!("{key}.isInRange(ip(\"{}\"))", c.to_cedar_arg());
                    let expr = wrap_with_guards(&raw, &entry.guards, false);
                    is_strict_valid_predicate(validator, self.env, &expr)
                })
                .collect();
            if let Some(lat) = build_cidr_lattice(
                key.clone(),
                entry.family,
                &key,
                &entry.guards,
                &valid_cidrs,
                bundle,
                env_bundle,
            ) {
                dims.push(lat);
            }
        }

        // 4. 经核验单亲实体层级树（`SingleParentTree`, `High`，不含 `not in`）。
        for (key, entry) in self.single_parents {
            let mut children = Vec::new();
            for target in entry.targets {
                let cedar_expr = wrap_with_guards(
                    &format!("{} in {target}", entry.path_str),
                    &entry.guards,
                    false,
                );
                if is_strict_valid_predicate(validator, self.env, &cedar_expr)
                    && let Some((term, extra_enforce)) =
                        compile_cedar_predicate_term(bundle, env_bundle, &cedar_expr)
                {
                    children.push(CompiledChild {
                        label: format!("in {target}"),
                        cedar_expr,
                        term,
                        extra_enforce,
                    });
                }
            }
            if let Some(lat) = make_flat_static_lattice(
                key,
                entry.family,
                TemporalLatticeKind::SingleParentTree,
                DimPriority::High,
                children,
            ) {
                dims.push(lat);
            }
        }

        // 5. 极性感知单子节点布尔原子（`BooleanAtom`, `Normal`，Option A）。
        for (key, entry) in self.bool_atoms {
            let neg_only = !entry.has_pos && entry.has_neg;
            let (label, cedar_expr) = if neg_only {
                (
                    entry.neg_label,
                    negate_with_guards(&entry.raw_expr, &entry.guards, entry.needs_inner_parens),
                )
            } else {
                (
                    entry.pos_label,
                    wrap_with_guards(&entry.raw_expr, &entry.guards, entry.needs_inner_parens),
                )
            };
            if is_strict_valid_predicate(validator, self.env, &cedar_expr)
                && let Some((term, extra_enforce)) =
                    compile_cedar_predicate_term(bundle, env_bundle, &cedar_expr)
                && let Some(lat) = make_flat_static_lattice(
                    key,
                    entry.family,
                    TemporalLatticeKind::BooleanAtom,
                    DimPriority::Normal,
                    vec![CompiledChild {
                        label,
                        cedar_expr,
                        term,
                        extra_enforce,
                    }],
                )
            {
                dims.push(lat);
            }
        }

        dims.sort_by(|a, b| a.key.cmp(&b.key));
        dims
    }
}

/// 收集策略包中全部已提升时序叶字段名（供静态格构造与单亲公理收集复用）。
pub(crate) fn collect_bundle_leaf_ids(bundle: &CompiledDogwoodBundle) -> BTreeSet<&str> {
    let mut leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    leaf_ids.extend(bundle.lowered().temporal_fields().map(|f| f.id.as_str()));
    leaf_ids.extend(
        bundle
            .lowered()
            .nonrelativized_temporal_fields()
            .map(|f| f.id.as_str()),
    );
    leaf_ids
}

/// 构造指定 `RequestEnv` 的全部静态抽象维与预编译单亲互斥公理（不做 `focus_dims` / `max_dims` 截断）。
///
/// 返回 `(static_dims, axiom_strings, axiom_terms, axiom_enforce_terms)`。
#[cfg(test)]
pub(crate) fn build_static_env_lattices(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    single_parent_types: &[String],
) -> (Vec<TemporalLattice>, Vec<String>, Vec<Term>, Vec<Term>) {
    let validator = Validator::new(bundle.augmented_schema().clone());
    let leaf_ids = collect_bundle_leaf_ids(bundle);
    build_static_env_lattices_with_validator(
        bundle,
        env_bundle,
        &validator,
        &leaf_ids,
        single_parent_types,
        None,
    )
}

/// 复用全包共享的 [`Validator`]、时序叶集合与可选预校验单亲公理列表构造单环境静态格。
pub(crate) fn build_static_env_lattices_with_validator(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    validator: &Validator,
    leaf_ids: &BTreeSet<&str>,
    single_parent_types: &[String],
    precomputed_raw_axioms: Option<Vec<String>>,
) -> (Vec<TemporalLattice>, Vec<String>, Vec<Term>, Vec<Term>) {
    let schema = bundle.augmented_schema();
    let vschema: &ValidatorSchema = schema.as_ref();
    let env = env_bundle.env();
    let pset = bundle.lowered().as_cedar();

    let mut builder = LatticeBuilder::new(vschema, env, single_parent_types, leaf_ids);
    for policy in pset.policies() {
        let core_policy: &CorePolicy = policy.as_ref();
        if policy_matches_env(vschema, env, core_policy) {
            builder.visit_policy(core_policy);
        }
    }

    let static_dims = builder.finish(validator, bundle, env_bundle);

    let raw_axioms = precomputed_raw_axioms.unwrap_or_else(|| {
        collect_single_parent_axioms(
            vschema,
            validator,
            env,
            &[pset],
            single_parent_types,
            leaf_ids,
        )
    });
    let mut axiom_strings = Vec::with_capacity(raw_axioms.len());
    let mut axiom_terms = Vec::with_capacity(raw_axioms.len());
    let mut axiom_enforce_terms = Vec::new();
    let mut seen_enforce = BTreeSet::new();
    for axiom in raw_axioms {
        if let Some((term, extra_enforce)) =
            compile_cedar_predicate_term(bundle, env_bundle, &axiom)
        {
            axiom_strings.push(axiom);
            axiom_terms.push(term);
            for enforce_term in extra_enforce {
                if seen_enforce.insert(enforce_term.clone()) {
                    axiom_enforce_terms.push(enforce_term);
                }
            }
        }
    }

    (static_dims, axiom_strings, axiom_terms, axiom_enforce_terms)
}
