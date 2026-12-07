//! 标准 Cedar `permit` 红线策略导出（对齐 `cedar-owl::export_ceiling`）。

use std::collections::BTreeSet;
use std::str::FromStr;

use cedar_policy::{Policy, PolicySet, Schema};
use cedar_policy_core::ast::{
    BinaryOp, BorrowedRestrictedExpr, EntityType, EntityUID, Expr, ExprKind, Literal,
    Policy as CorePolicy, UnaryOp, Var,
};
use cedar_policy_core::evaluator::RestrictedEvaluator;
use cedar_policy_core::extensions::Extensions;
use cedar_policy_core::validator::ValidatorSchema;
use cedar_policy_core::validator::types::{EntityKind, EntityLUB, Type};
use dogwood_symcc::{DecisionMode, Error, RequestEnvSummary, Result};

use super::types::{AccessSummaryResult, TOP_LABEL};

const MAX_GUARD_NODES: usize = 4096;

/// 将无时序条件的访问摘要（`Sigma_zero`、`Sigma_may` 或纯 Cedar `Sigma_cond`）导出为标准 Cedar `permit` 红线策略文档。
///
/// 若任意立方体包含非空 `temporal_predicates`，返回 [`Error::InvalidArgs`]；
/// 若任意非 `"action"`、非 `TOP` 静态谓词键缺少有效的 `static_cedar_exprs` 映射，同样返回 [`Error::InvalidArgs`] 以防止静默丢弃约束。
/// 在 [`DecisionMode::HostStrict`]（或 `proof_scope` 为 `None` 的保守默认口径）下，未提供 schema 时不为任何 `GetAttr` 路径假设必选性，
/// 而是按 Cedar 短路语义为未受守卫的属性读取合成 `(base has attr)` 存在性守卫；无法通过 `has` 消除运行时错误的谓词合取项会被安全放宽（省略）并附带注释，
/// 保持 `Orig(r) == Allow => Ceiling(r) == Allow`。
/// 返回前通过 `PolicySet` 解析自校验，失败映射为 [`Error::DogwoodFrontend`]。
pub fn export_ceiling(results: &[AccessSummaryResult]) -> Result<String> {
    export_ceiling_impl(results, false, None)
}

/// 使用给定 Cedar [`Schema`] 导出无时序访问摘要的 `permit` 红线策略文档。
///
/// 在 [`DecisionMode::HostStrict`] 下，依据 `schema` 的精确 `is_required` 元数据省略可证明必选属性的冗余 `has` 守卫：
/// - 对于 `Record`（含 `context` 及嵌套记录），`is_required == true` 的字段省略 `has` 守卫；
/// - 对于 `Entity`，首次属性读取仍保留 `has` 守卫以防实体缺席 `Entities` 触发 `EntityDoesNotExist` 级联拒绝，
///   同一实体经 `has` / `hasTag` 证明存在后的其余必选属性省略 `has` 守卫；
/// - 所有可选属性始终保留显式短路 `has` 守卫。
pub fn export_ceiling_with_schema(
    results: &[AccessSummaryResult],
    schema: &Schema,
) -> Result<String> {
    export_ceiling_impl(results, false, Some(schema.as_ref()))
}

/// 将访问摘要导出为安全的静态过近似 Cedar `permit` 红线策略文档。
///
/// 对于携带 `temporal_predicates` 的立方体，丢弃时序合取项仅放宽 `permit` 覆盖面
/// （恒保持 `Allow(P) => Allow(ceiling)`），并在对应 `permit` 上方附带
/// `// temporal guard over-approximated: ...` 注释。返回前通过 [`PolicySet::from_str`] 自校验。
pub fn export_static_projection_ceiling(results: &[AccessSummaryResult]) -> Result<String> {
    export_ceiling_impl(results, true, None)
}

/// 使用给定 Cedar [`Schema`] 将访问摘要导出为安全的静态过近似 `permit` 红线策略文档。
///
/// 对于携带 `temporal_predicates` 的立方体，丢弃时序合取项仅放宽 `permit` 覆盖面
/// （恒保持 `Allow(P) => Allow(ceiling)`），并在对应 `permit` 上方附带
/// `// temporal guard over-approximated: ...` 注释；同时依据 `schema` 的精确 `is_required`
/// 元数据省略可证明必选属性的冗余 `has` 守卫。返回前通过 [`PolicySet::from_str`] 自校验。
pub fn export_static_projection_ceiling_with_schema(
    results: &[AccessSummaryResult],
    schema: &Schema,
) -> Result<String> {
    export_ceiling_impl(results, true, Some(schema.as_ref()))
}

#[derive(Debug, Clone, Default)]
struct GuardState {
    has_attrs: BTreeSet<(String, String)>,
    has_tags: BTreeSet<(String, String)>,
    existing_entities: BTreeSet<String>,
}

impl GuardState {
    fn insert_has_attr(&mut self, base: String, attr: String) {
        self.existing_entities.insert(base.clone());
        self.has_attrs.insert((base, attr));
    }

    fn insert_has_tag(&mut self, base: String, tag: String) {
        self.existing_entities.insert(base.clone());
        self.has_tags.insert((base, tag));
    }
}

struct SchemaEnv<'a> {
    schema: &'a ValidatorSchema,
    principal: Option<EntityType>,
    action: Option<EntityUID>,
    resource: Option<EntityType>,
}

impl<'a> SchemaEnv<'a> {
    fn from_summary(schema: &'a ValidatorSchema, env: &RequestEnvSummary) -> Self {
        Self {
            schema,
            principal: EntityType::from_str(&env.principal).ok(),
            action: EntityUID::from_str(&env.action).ok(),
            resource: EntityType::from_str(&env.resource).ok(),
        }
    }

    fn infer_type(&self, expr: &Expr) -> Option<Type> {
        match expr.expr_kind() {
            ExprKind::Var(Var::Principal) => self
                .principal
                .clone()
                .map(|ety| Type::Entity(EntityKind::Entity(EntityLUB::single_entity(ety)))),
            ExprKind::Var(Var::Resource) => self
                .resource
                .clone()
                .map(|ety| Type::Entity(EntityKind::Entity(EntityLUB::single_entity(ety)))),
            ExprKind::Var(Var::Action) => self.action.as_ref().map(|uid| {
                Type::Entity(EntityKind::Entity(EntityLUB::single_entity(
                    uid.entity_type().clone(),
                )))
            }),
            ExprKind::Var(Var::Context) => {
                let action = self.action.as_ref()?;
                self.schema.context_type(action).cloned()
            }
            ExprKind::Lit(Literal::EntityUID(uid)) => Some(Type::Entity(EntityKind::Entity(
                EntityLUB::single_entity(uid.entity_type().clone()),
            ))),
            ExprKind::GetAttr { expr: base, attr } => {
                if let ExprKind::Record(fields) = base.expr_kind() {
                    return fields.get(attr.as_str()).and_then(|v| self.infer_type(v));
                }
                let base_ty = self.infer_type(base)?;
                match base_ty {
                    Type::Record { attrs, .. } => {
                        Some(attrs.get_attr(attr.as_str())?.attr_type.as_ref().clone())
                    }
                    Type::Entity(EntityKind::Entity(lub)) => Some(
                        self.schema
                            .get_entity_type(lub.get_single_entity()?)?
                            .attr(attr.as_str())?
                            .attr_type
                            .as_ref()
                            .clone(),
                    ),
                    _ => None,
                }
            }
            ExprKind::BinaryApp {
                op: BinaryOp::GetTag,
                arg1,
                ..
            } => {
                let Type::Entity(EntityKind::Entity(lub)) = self.infer_type(arg1)? else {
                    return None;
                };
                let ety = lub.get_single_entity()?;
                self.schema.get_entity_type(ety)?.tag_type().cloned()
            }
            ExprKind::If {
                then_expr,
                else_expr,
                ..
            } => {
                let t1 = self.infer_type(then_expr)?;
                let t2 = self.infer_type(else_expr)?;
                (t1 == t2).then_some(t1)
            }
            _ => None,
        }
    }
}

struct ParsedConjunct<'a> {
    key: &'a str,
    expr_str: &'a str,
    parsed: Option<Expr>,
}

fn sanitize_comment(text: &str) -> String {
    text.replace(['\r', '\n'], " ")
}

fn parse_cedar_bool_expr(key: &str, expr_str: &str) -> Result<Option<Expr>> {
    let policy_src = format!("permit(principal, action, resource) when {{ {expr_str} }};");
    let policy = Policy::parse(None, &policy_src).map_err(|e| {
        Error::DogwoodFrontend(format!(
            "导出的 Cedar 红线谓词 `{key}` 解析失败: {e}\n{expr_str}"
        ))
    })?;
    let core: &CorePolicy = policy.as_ref();
    Ok(core.non_scope_constraints().cloned())
}

fn record_ext_has_attrs(
    base: &Expr,
    head: &str,
    tail: &[impl AsRef<str>],
    guards: &mut GuardState,
) {
    let mut cur = base.clone();
    guards.insert_has_attr(cur.to_string(), head.to_string());
    cur = Expr::get_attr(cur, head.into());
    for attr in tail {
        let attr_str = attr.as_ref();
        guards.insert_has_attr(cur.to_string(), attr_str.to_string());
        cur = Expr::get_attr(cur, attr_str.into());
    }
}

fn collect_positive_guards(expr: &Expr, guards: &mut GuardState) {
    match expr.expr_kind() {
        ExprKind::And { left, right } => {
            collect_positive_guards(left, guards);
            collect_positive_guards(right, guards);
        }
        ExprKind::HasAttr { expr: base, attr } => {
            guards.insert_has_attr(base.to_string(), attr.to_string());
        }
        ExprKind::ExtHasAttr { expr: base, attrs } => {
            record_ext_has_attrs(base.as_ref(), attrs.head.as_str(), &attrs.tail, guards);
        }
        ExprKind::BinaryApp {
            op: BinaryOp::HasTag,
            arg1,
            arg2,
        } => {
            guards.insert_has_tag(arg1.to_string(), arg2.to_string());
        }
        _ => {}
    }
}

fn is_pure_existence_guard(expr: &Expr) -> bool {
    match expr.expr_kind() {
        ExprKind::HasAttr { .. }
        | ExprKind::ExtHasAttr { .. }
        | ExprKind::BinaryApp {
            op: BinaryOp::HasTag,
            ..
        } => true,
        ExprKind::And { left, right } => {
            is_pure_existence_guard(left) && is_pure_existence_guard(right)
        }
        _ => false,
    }
}

fn max_attr_depth(expr: &Expr) -> usize {
    match expr.expr_kind() {
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. } => 1 + max_attr_depth(base),
        ExprKind::BinaryApp {
            op: BinaryOp::HasTag,
            arg1,
            arg2,
        } => 1 + max_attr_depth(arg1).max(max_attr_depth(arg2)),
        ExprKind::And { left, right } => max_attr_depth(left).max(max_attr_depth(right)),
        _ => 0,
    }
}

fn eval_const_long(expr: &Expr) -> Option<i64> {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::Long(n)) => Some(*n),
        ExprKind::UnaryApp {
            op: UnaryOp::Neg,
            arg,
        } => eval_const_long(arg)?.checked_neg(),
        ExprKind::BinaryApp {
            op: BinaryOp::Add,
            arg1,
            arg2,
        } => eval_const_long(arg1)?.checked_add(eval_const_long(arg2)?),
        ExprKind::BinaryApp {
            op: BinaryOp::Sub,
            arg1,
            arg2,
        } => eval_const_long(arg1)?.checked_sub(eval_const_long(arg2)?),
        ExprKind::BinaryApp {
            op: BinaryOp::Mul,
            arg1,
            arg2,
        } => eval_const_long(arg1)?.checked_mul(eval_const_long(arg2)?),
        _ => None,
    }
}

fn eval_restricted_literal_ok(expr: &Expr) -> bool {
    let Ok(restricted) = BorrowedRestrictedExpr::new(expr) else {
        return false;
    };
    RestrictedEvaluator::new(Extensions::all_available())
        .interpret(restricted)
        .is_ok()
}

fn extension_fn_is_safe(expr: &Expr, fn_name: &str, args: &[Expr]) -> bool {
    match fn_name {
        "ip" | "decimal" | "datetime" | "duration" => {
            args.len() == 1
                && matches!(args[0].expr_kind(), ExprKind::Lit(Literal::String(_)))
                && eval_restricted_literal_ok(expr)
        }
        "isInRange" | "isIpv4" | "isIpv6" | "isLoopback" | "isMulticast" | "lessThan"
        | "lessThanOrEqual" | "greaterThan" | "greaterThanOrEqual" | "toMilliseconds"
        | "toSeconds" | "toMinutes" | "toHours" | "toDays" | "toTime" => true,
        _ => false,
    }
}

fn is_attr_guaranteed(
    base: &Expr,
    attr: &str,
    guards: &GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
) -> bool {
    if let ExprKind::Record(fields) = base.expr_kind() {
        return fields.contains_key(attr);
    }
    let base_str = base.to_string();
    if guards
        .has_attrs
        .contains(&(base_str.clone(), attr.to_string()))
    {
        return true;
    }
    let Some(env) = schema_env else {
        return false;
    };
    let Some(base_ty) = env.infer_type(base) else {
        return false;
    };
    match base_ty {
        Type::Record { attrs, .. } => attrs.get_attr(attr).is_some_and(|a| a.is_required),
        Type::Entity(EntityKind::Entity(lub)) => {
            guards.existing_entities.contains(&base_str)
                && lub
                    .get_single_entity()
                    .and_then(|ety| env.schema.get_entity_type(ety))
                    .and_then(|et| et.attr(attr))
                    .is_some_and(|a| a.is_required)
        }
        _ => false,
    }
}

fn expr_may_error_under_host_strict(
    expr: &Expr,
    guards: &GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
) -> bool {
    match expr.expr_kind() {
        ExprKind::Lit(_) | ExprKind::Var(_) => false,
        ExprKind::Slot(_) | ExprKind::Unknown(_) => true,
        ExprKind::And { left, right } => {
            if expr_may_error_under_host_strict(left, guards, schema_env) {
                return true;
            }
            let mut right_guards = guards.clone();
            collect_positive_guards(left, &mut right_guards);
            expr_may_error_under_host_strict(right, &right_guards, schema_env)
        }
        ExprKind::Or { left, right } => {
            expr_may_error_under_host_strict(left, guards, schema_env)
                || expr_may_error_under_host_strict(right, guards, schema_env)
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            if expr_may_error_under_host_strict(test_expr, guards, schema_env) {
                return true;
            }
            let mut then_guards = guards.clone();
            collect_positive_guards(test_expr, &mut then_guards);
            expr_may_error_under_host_strict(then_expr, &then_guards, schema_env)
                || expr_may_error_under_host_strict(else_expr, guards, schema_env)
        }
        ExprKind::UnaryApp { op, arg } => match op {
            UnaryOp::Neg => eval_const_long(expr).is_none(),
            UnaryOp::Not | UnaryOp::IsEmpty => {
                expr_may_error_under_host_strict(arg, guards, schema_env)
            }
        },
        ExprKind::BinaryApp { op, arg1, arg2 } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => eval_const_long(expr).is_none(),
            BinaryOp::GetTag => {
                expr_may_error_under_host_strict(arg1, guards, schema_env)
                    || expr_may_error_under_host_strict(arg2, guards, schema_env)
                    || !guards
                        .has_tags
                        .contains(&(arg1.to_string(), arg2.to_string()))
            }
            BinaryOp::Eq
            | BinaryOp::In
            | BinaryOp::Less
            | BinaryOp::LessEq
            | BinaryOp::Contains
            | BinaryOp::ContainsAll
            | BinaryOp::ContainsAny
            | BinaryOp::HasTag => {
                expr_may_error_under_host_strict(arg1, guards, schema_env)
                    || expr_may_error_under_host_strict(arg2, guards, schema_env)
            }
        },
        ExprKind::GetAttr { expr: base, attr } => {
            expr_may_error_under_host_strict(base, guards, schema_env)
                || !is_attr_guaranteed(base, attr.as_str(), guards, schema_env)
        }
        ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
        | ExprKind::Like { expr: base, .. }
        | ExprKind::Is { expr: base, .. } => {
            expr_may_error_under_host_strict(base, guards, schema_env)
        }
        ExprKind::ExtensionFunctionApp { fn_name, args } => {
            args.iter()
                .any(|arg| expr_may_error_under_host_strict(arg, guards, schema_env))
                || !extension_fn_is_safe(expr, fn_name.to_string().as_str(), args.as_slice())
        }
        ExprKind::Set(elems) => elems
            .iter()
            .any(|elem| expr_may_error_under_host_strict(elem, guards, schema_env)),
        ExprKind::Record(fields) => fields
            .values()
            .any(|val| expr_may_error_under_host_strict(val, guards, schema_env)),
    }
}

fn has_short_circuit_op(expr: &Expr) -> bool {
    expr.subexpressions().any(|sub| {
        matches!(
            sub.expr_kind(),
            ExprKind::And { .. } | ExprKind::Or { .. } | ExprKind::If { .. }
        )
    })
}

fn consume_budget(budget: &mut usize) -> Option<()> {
    *budget = budget.checked_sub(1)?;
    Some(())
}

fn conjoin_exprs(exprs: Vec<Expr>) -> Option<Expr> {
    let mut iter = exprs.into_iter().rev();
    let last = iter.next()?;
    Some(iter.fold(last, |acc, expr| Expr::and(expr, acc)))
}

fn conjoin_or_true(exprs: Vec<Expr>) -> Expr {
    conjoin_exprs(exprs).unwrap_or_else(|| Expr::val(true))
}

fn prepend_guards(guards: Vec<Expr>, body: Expr) -> Expr {
    guards
        .into_iter()
        .rev()
        .fold(body, |acc, guard| Expr::and(guard, acc))
}

fn flatten_and<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr.expr_kind() {
        ExprKind::And { left, right } => {
            flatten_and(left, out);
            flatten_and(right, out);
        }
        _ => out.push(expr),
    }
}

fn flatten_or<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr.expr_kind() {
        ExprKind::Or { left, right } => {
            flatten_or(left, out);
            flatten_or(right, out);
        }
        _ => out.push(expr),
    }
}

fn guard_defined_prefix(
    expr: &Expr,
    guards: &GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
    budget: &mut usize,
) -> Option<(Vec<Expr>, GuardState)> {
    let mut next_guards = guards.clone();
    let mut prefix = Vec::new();
    collect_eval_guards(expr, &mut next_guards, schema_env, &mut prefix, budget)?;
    Some((prefix, next_guards))
}

fn collect_eval_guards(
    expr: &Expr,
    guards: &mut GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
    out: &mut Vec<Expr>,
    budget: &mut usize,
) -> Option<()> {
    consume_budget(budget)?;
    match expr.expr_kind() {
        ExprKind::Lit(_) | ExprKind::Var(_) => Some(()),
        ExprKind::Slot(_) | ExprKind::Unknown(_) => None,
        ExprKind::And { left, right } => {
            collect_eval_guards(left, guards, schema_env, out, budget)?;
            let left_g = guard_bool(left, false, guards, schema_env, budget)?;
            let mut right_guards = guards.clone();
            collect_positive_guards(&left_g, &mut right_guards);
            let mut right_out = Vec::new();
            collect_eval_guards(right, &mut right_guards, schema_env, &mut right_out, budget)?;
            if let Some(rg) = conjoin_exprs(right_out) {
                consume_budget(budget)?;
                out.push(Expr::ite(left_g, rg, Expr::val(true)));
            }
            Some(())
        }
        ExprKind::Or { left, right } => {
            collect_eval_guards(left, guards, schema_env, out, budget)?;
            let left_g = guard_bool(left, false, guards, schema_env, budget)?;
            let mut right_guards = guards.clone();
            let mut right_out = Vec::new();
            collect_eval_guards(right, &mut right_guards, schema_env, &mut right_out, budget)?;
            if let Some(rg) = conjoin_exprs(right_out) {
                consume_budget(budget)?;
                out.push(Expr::ite(left_g, Expr::val(true), rg));
            }
            Some(())
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            collect_eval_guards(test_expr, guards, schema_env, out, budget)?;
            let test_g = guard_bool(test_expr, false, guards, schema_env, budget)?;
            let mut then_guards = guards.clone();
            collect_positive_guards(&test_g, &mut then_guards);
            let mut then_out = Vec::new();
            collect_eval_guards(
                then_expr,
                &mut then_guards,
                schema_env,
                &mut then_out,
                budget,
            )?;
            let mut else_guards = guards.clone();
            let mut else_out = Vec::new();
            collect_eval_guards(
                else_expr,
                &mut else_guards,
                schema_env,
                &mut else_out,
                budget,
            )?;
            if !then_out.is_empty() || !else_out.is_empty() {
                consume_budget(budget)?;
                out.push(Expr::ite(
                    test_g,
                    conjoin_or_true(then_out),
                    conjoin_or_true(else_out),
                ));
            }
            Some(())
        }
        ExprKind::UnaryApp { op, arg } => match op {
            UnaryOp::Neg => {
                eval_const_long(expr)?;
                Some(())
            }
            UnaryOp::Not | UnaryOp::IsEmpty => {
                collect_eval_guards(arg, guards, schema_env, out, budget)
            }
        },
        ExprKind::BinaryApp { op, arg1, arg2 } => match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                eval_const_long(expr)?;
                Some(())
            }
            BinaryOp::GetTag => {
                collect_eval_guards(arg1, guards, schema_env, out, budget)?;
                collect_eval_guards(arg2, guards, schema_env, out, budget)?;
                guards
                    .has_tags
                    .contains(&(arg1.to_string(), arg2.to_string()))
                    .then_some(())
            }
            BinaryOp::Eq
            | BinaryOp::In
            | BinaryOp::Less
            | BinaryOp::LessEq
            | BinaryOp::Contains
            | BinaryOp::ContainsAll
            | BinaryOp::ContainsAny
            | BinaryOp::HasTag => {
                collect_eval_guards(arg1, guards, schema_env, out, budget)?;
                collect_eval_guards(arg2, guards, schema_env, out, budget)
            }
        },
        ExprKind::GetAttr { expr: base, attr } => {
            collect_eval_guards(base, guards, schema_env, out, budget)?;
            if !is_attr_guaranteed(base, attr.as_str(), guards, schema_env) {
                consume_budget(budget)?;
                out.push(Expr::has_attr(base.as_ref().clone(), attr.clone()));
                guards.insert_has_attr(base.to_string(), attr.to_string());
            }
            Some(())
        }
        ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
        | ExprKind::Like { expr: base, .. }
        | ExprKind::Is { expr: base, .. } => {
            collect_eval_guards(base, guards, schema_env, out, budget)
        }
        ExprKind::ExtensionFunctionApp { fn_name, args } => {
            for arg in args.iter() {
                collect_eval_guards(arg, guards, schema_env, out, budget)?;
            }
            extension_fn_is_safe(expr, fn_name.to_string().as_str(), args.as_slice()).then_some(())
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                collect_eval_guards(elem, guards, schema_env, out, budget)?;
            }
            Some(())
        }
        ExprKind::Record(fields) => {
            for val in fields.values() {
                collect_eval_guards(val, guards, schema_env, out, budget)?;
            }
            Some(())
        }
    }
}

fn guard_or_chain(
    parts: &[&Expr],
    guards: &GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
    budget: &mut usize,
) -> Option<Expr> {
    let (&first, rest) = parts.split_first()?;
    if rest.is_empty() {
        return guard_bool(first, false, guards, schema_env, budget);
    }
    let (first_prefix, after_first_guards) =
        guard_defined_prefix(first, guards, schema_env, budget)?;
    let first_g = guard_bool(first, false, &after_first_guards, schema_env, budget)?;
    let rest_g = guard_or_chain(rest, &after_first_guards, schema_env, budget)?;
    Some(prepend_guards(first_prefix, Expr::or(first_g, rest_g)))
}

fn guard_negated_and_chain(
    parts: &[&Expr],
    guards: &GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
    budget: &mut usize,
) -> Option<Expr> {
    let (&first, rest) = parts.split_first()?;
    if rest.is_empty() {
        return guard_bool(first, true, guards, schema_env, budget);
    }
    let (first_prefix, after_first_guards) =
        guard_defined_prefix(first, guards, schema_env, budget)?;
    let first_g = guard_bool(first, false, &after_first_guards, schema_env, budget)?;
    let mut then_guards = after_first_guards;
    collect_positive_guards(&first_g, &mut then_guards);
    let rest_neg = guard_negated_and_chain(rest, &then_guards, schema_env, budget)?;
    Some(prepend_guards(
        first_prefix,
        Expr::ite(first_g, rest_neg, Expr::val(true)),
    ))
}

fn guard_bool(
    expr: &Expr,
    negated: bool,
    guards: &GuardState,
    schema_env: Option<&SchemaEnv<'_>>,
    budget: &mut usize,
) -> Option<Expr> {
    consume_budget(budget)?;
    if !expr_may_error_under_host_strict(expr, guards, schema_env) {
        return Some(if negated {
            Expr::not(expr.clone())
        } else {
            expr.clone()
        });
    }
    match expr.expr_kind() {
        ExprKind::UnaryApp {
            op: UnaryOp::Not,
            arg,
        } => guard_bool(arg, !negated, guards, schema_env, budget),
        ExprKind::And { .. } => {
            let mut parts = Vec::new();
            flatten_and(expr, &mut parts);
            if !negated {
                let mut cur_guards = guards.clone();
                let mut guarded_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    let part_g = guard_bool(part, false, &cur_guards, schema_env, budget)?;
                    collect_positive_guards(&part_g, &mut cur_guards);
                    guarded_parts.push(part_g);
                }
                conjoin_exprs(guarded_parts)
            } else {
                guard_negated_and_chain(&parts, guards, schema_env, budget)
            }
        }
        ExprKind::Or { .. } => {
            let mut parts = Vec::new();
            flatten_or(expr, &mut parts);
            if !negated {
                guard_or_chain(&parts, guards, schema_env, budget)
            } else {
                let mut cur_guards = guards.clone();
                let mut guarded_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    let part_g = guard_bool(part, true, &cur_guards, schema_env, budget)?;
                    collect_positive_guards(&part_g, &mut cur_guards);
                    guarded_parts.push(part_g);
                }
                conjoin_exprs(guarded_parts)
            }
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            let (test_prefix, after_test_guards) =
                guard_defined_prefix(test_expr, guards, schema_env, budget)?;
            let test_g = guard_bool(test_expr, false, &after_test_guards, schema_env, budget)?;
            let mut then_guards = after_test_guards.clone();
            collect_positive_guards(&test_g, &mut then_guards);
            let then_g = guard_bool(then_expr, negated, &then_guards, schema_env, budget)?;
            let else_g = guard_bool(else_expr, negated, &after_test_guards, schema_env, budget)?;
            Some(prepend_guards(
                test_prefix,
                Expr::ite(test_g, then_g, else_g),
            ))
        }
        _ => {
            let (prefix, _) = guard_defined_prefix(expr, guards, schema_env, budget)?;
            let body = if negated {
                Expr::not(expr.clone())
            } else {
                expr.clone()
            };
            Some(prepend_guards(prefix, body))
        }
    }
}

fn export_ceiling_impl(
    results: &[AccessSummaryResult],
    allow_temporal_projection: bool,
    schema: Option<&ValidatorSchema>,
) -> Result<String> {
    let mut policies = Vec::new();

    for summary in results {
        let p_ty = &summary.env.principal;
        let a_uid = &summary.env.action;
        let r_ty = &summary.env.resource;
        let host_strict = summary
            .proof_scope
            .as_ref()
            .is_none_or(|scope| scope.decision_mode == DecisionMode::HostStrict);
        let schema_env = schema.map(|vschema| SchemaEnv::from_summary(vschema, &summary.env));

        let mut parsed_cubes: Vec<Vec<ParsedConjunct<'_>>> =
            Vec::with_capacity(summary.cubes.len());

        for (cube_idx, cube) in summary.cubes.iter().enumerate() {
            if !cube.temporal_predicates.is_empty() && !allow_temporal_projection {
                return Err(Error::InvalidArgs(format!(
                    "环境 {} 第 {} 条立方体包含 {} 项时序条件，无法直接导出为纯 Cedar 红线；请改用 export_static_projection_ceiling 或改用 Sigma_may / Sigma_zero 摘要",
                    summary.env,
                    cube_idx + 1,
                    cube.temporal_predicates.len(),
                )));
            }

            let missing_keys: Vec<&str> = cube
                .static_predicates
                .iter()
                .filter(|(k, v)| k.as_str() != "action" && v.trim() != TOP_LABEL)
                .filter(|(k, _)| {
                    cube.static_cedar_exprs
                        .get(k.as_str())
                        .is_none_or(|expr| expr.trim().is_empty() || expr.trim() == TOP_LABEL)
                })
                .map(|(k, _)| k.as_str())
                .collect();
            if !missing_keys.is_empty() {
                return Err(Error::InvalidArgs(format!(
                    "环境 {} 第 {} 条立方体包含缺少 static_cedar_exprs 映射的非 action 静态约束 [{}]，拒绝静默丢弃约束",
                    summary.env,
                    cube_idx + 1,
                    missing_keys.join(", "),
                )));
            }

            let mut items = Vec::with_capacity(cube.static_cedar_exprs.len());
            for (k, v) in &cube.static_cedar_exprs {
                if k.as_str() == "action" {
                    continue;
                }
                let trimmed = v.trim();
                if trimmed == TOP_LABEL {
                    continue;
                }
                if trimmed.is_empty() {
                    return Err(Error::InvalidArgs(format!(
                        "环境 {} 第 {} 条立方体的静态约束 `{k}` 对应的 static_cedar_exprs 为空，拒绝静默丢弃约束",
                        summary.env,
                        cube_idx + 1,
                    )));
                }
                let parsed = if host_strict {
                    parse_cedar_bool_expr(k, v)?
                } else {
                    None
                };
                items.push(ParsedConjunct {
                    key: k.as_str(),
                    expr_str: v.as_str(),
                    parsed,
                });
            }
            parsed_cubes.push(items);
        }

        for (cube, items) in summary.cubes.iter().zip(parsed_cubes) {
            let mut conds = Vec::with_capacity(items.len());
            let mut widened_host_strict = Vec::new();

            if host_strict {
                let mut guard_items = Vec::new();
                let mut other_items = Vec::new();
                for item in items {
                    if item.parsed.as_ref().is_some_and(is_pure_existence_guard) {
                        guard_items.push(item);
                    } else {
                        other_items.push(item);
                    }
                }
                guard_items.sort_by(|a, b| {
                    let da = a.parsed.as_ref().map_or(0, max_attr_depth);
                    let db = b.parsed.as_ref().map_or(0, max_attr_depth);
                    da.cmp(&db).then_with(|| a.key.cmp(b.key))
                });

                let mut cube_guards = GuardState::default();
                for item in guard_items.into_iter().chain(other_items) {
                    match &item.parsed {
                        Some(expr)
                            if !expr_may_error_under_host_strict(
                                expr,
                                &cube_guards,
                                schema_env.as_ref(),
                            ) =>
                        {
                            collect_positive_guards(expr, &mut cube_guards);
                            conds.push(format!("({})", item.expr_str));
                        }
                        Some(expr) if !has_short_circuit_op(expr) => {
                            let mut next_guards = cube_guards.clone();
                            let mut prefix = Vec::new();
                            let mut budget = MAX_GUARD_NODES;
                            if collect_eval_guards(
                                expr,
                                &mut next_guards,
                                schema_env.as_ref(),
                                &mut prefix,
                                &mut budget,
                            )
                            .is_some()
                            {
                                for guard in prefix {
                                    conds.push(format!("({guard})"));
                                }
                                cube_guards = next_guards;
                                collect_positive_guards(expr, &mut cube_guards);
                                conds.push(format!("({})", item.expr_str));
                            } else {
                                widened_host_strict.push(format!(
                                    "{} = {}",
                                    sanitize_comment(item.key),
                                    sanitize_comment(item.expr_str),
                                ));
                            }
                        }
                        Some(expr) => {
                            let mut budget = MAX_GUARD_NODES;
                            if let Some(rewritten) = guard_bool(
                                expr,
                                false,
                                &cube_guards,
                                schema_env.as_ref(),
                                &mut budget,
                            ) {
                                collect_positive_guards(&rewritten, &mut cube_guards);
                                conds.push(format!("({rewritten})"));
                            } else {
                                widened_host_strict.push(format!(
                                    "{} = {}",
                                    sanitize_comment(item.key),
                                    sanitize_comment(item.expr_str),
                                ));
                            }
                        }
                        None => {
                            conds.push(format!("({})", item.expr_str));
                        }
                    }
                }
            } else {
                for item in items {
                    conds.push(format!("({})", item.expr_str));
                }
            }

            let stmt = if conds.is_empty() {
                format!("permit(principal is {p_ty}, action == {a_uid}, resource is {r_ty});")
            } else {
                format!(
                    "permit(principal is {p_ty}, action == {a_uid}, resource is {r_ty})\nwhen {{ {} }};",
                    conds.join(" && ")
                )
            };

            let mut comments = Vec::new();
            if allow_temporal_projection && !cube.temporal_predicates.is_empty() {
                let guards: Vec<String> = cube
                    .temporal_predicates
                    .iter()
                    .map(|(k, v)| format!("{} = {}", sanitize_comment(k), sanitize_comment(v)))
                    .collect();
                comments.push(format!(
                    "// temporal guard over-approximated: {}",
                    guards.join(", ")
                ));
            }
            if !widened_host_strict.is_empty() {
                comments.push(format!(
                    "// HostStrict error-safety over-approximated: {}",
                    widened_host_strict.join(", ")
                ));
            }

            if comments.is_empty() {
                policies.push(stmt);
            } else {
                policies.push(format!("{}\n{stmt}", comments.join("\n")));
            }
        }
    }

    let output = if policies.is_empty() {
        "// No permitted access found (default deny).\n".to_string()
    } else {
        format!("{}\n", policies.join("\n\n"))
    };

    PolicySet::from_str(&output).map_err(|e| {
        Error::DogwoodFrontend(format!("导出的 Cedar 红线策略解析失败: {e}\n{output}"))
    })?;

    Ok(output)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use cedar_policy::{
        Authorizer, Context, Decision, Entities, EntityUid, Request, ValidationMode, Validator,
    };
    use dogwood_symcc::{AnalysisConfig, ProofScope, ProviderModelTier, TierLevel};

    use super::super::types::{CubeStatus, SigmaKind, SummaryCube};
    use super::*;

    fn sample_summary(
        decision_mode: Option<DecisionMode>,
        cubes: Vec<SummaryCube>,
    ) -> AccessSummaryResult {
        let proof_scope = decision_mode.map(|mode| {
            let cfg = AnalysisConfig {
                decision_mode: mode,
                ..AnalysisConfig::default()
            };
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
        });
        AccessSummaryResult {
            env: RequestEnvSummary {
                principal: "Demo::User".to_string(),
                action: r#"Demo::Action::"read""#.to_string(),
                resource: "Demo::Doc".to_string(),
            },
            sigma_kind: SigmaKind::May,
            dimensions: Vec::new(),
            cubes,
            queries_used: 0,
            truncated: false,
            global_minimality_certified: true,
            proof_scope,
            single_parent_axioms: Vec::new(),
            minimality_cert: None,
        }
    }

    fn cube_from(preds: &[(&str, &str)], exprs: &[(&str, &str)]) -> SummaryCube {
        let mut static_predicates = BTreeMap::new();
        static_predicates.insert("action".to_string(), r#"Demo::Action::"read""#.to_string());
        for (k, v) in preds {
            static_predicates.insert((*k).to_string(), (*v).to_string());
        }
        let mut static_cedar_exprs = BTreeMap::new();
        for (k, v) in exprs {
            static_cedar_exprs.insert((*k).to_string(), (*v).to_string());
        }
        SummaryCube {
            static_predicates,
            static_cedar_exprs,
            temporal_predicates: BTreeMap::new(),
            status: CubeStatus::VerifiedIrreducible,
            semantically_minimal: true,
            witnesses: Vec::new(),
            note: None,
        }
    }

    #[test]
    fn rejects_partial_missing_static_cedar_exprs() {
        let cube = cube_from(
            &[("principal", "alice"), ("context.src_vpc", "vpc-a")],
            &[("principal", r#"principal == Demo::User::"alice""#)],
        );
        let summary = sample_summary(Some(DecisionMode::HostStrict), vec![cube]);
        let err = export_ceiling(&[summary]).expect_err("partial missing mapping must fail closed");
        assert!(matches!(err, Error::InvalidArgs(_)));
        assert!(err.to_string().contains("context.src_vpc"));

        let top_mapped = cube_from(
            &[("principal", "alice"), ("context.src_vpc", "vpc-a")],
            &[
                ("principal", r#"principal == Demo::User::"alice""#),
                ("context.src_vpc", TOP_LABEL),
            ],
        );
        let summary_top = sample_summary(Some(DecisionMode::HostStrict), vec![top_mapped]);
        assert!(matches!(
            export_ceiling(&[summary_top]),
            Err(Error::InvalidArgs(_))
        ));
    }

    #[test]
    fn host_strict_widens_potentially_erroring_predicates_and_preserves_safe_ones() {
        let cubes = vec![
            cube_from(
                &[("context.z_flag", "false")],
                &[("context.z_flag", "!(context.z_flag)")],
            ),
            cube_from(
                &[("context.a_x + 1 == 10", "true")],
                &[("context.a_x + 1 == 10", "context.a_x + 1 == 10")],
            ),
            cube_from(
                &[
                    ("principal", "alice"),
                    ("tag_unguarded", "admin"),
                    ("ip_dyn", "dyn"),
                ],
                &[
                    ("principal", r#"principal == Demo::User::"alice""#),
                    ("tag_unguarded", r#"principal.getTag("role") == "admin""#),
                    ("ip_dyn", "ip(context.raw_ip).isIpv4()"),
                ],
            ),
            cube_from(
                &[("tag_guarded", "admin"), ("cidr", "10.0.0.0/8")],
                &[
                    (
                        "tag_guarded",
                        r#"principal.hasTag("role") && principal.getTag("role") == "admin""#,
                    ),
                    ("cidr", r#"context.src_ip.isInRange(ip("10.0.0.0/8"))"#),
                ],
            ),
        ];

        // Default (`proof_scope: None`) treats mode conservatively as HostStrict.
        let strict_out = export_ceiling(&[sample_summary(None, cubes.clone())])
            .expect("HostStrict ceiling export succeeds");
        assert!(strict_out.contains("HostStrict error-safety over-approximated:"));
        assert!(strict_out.contains("(!(context.z_flag))"));
        assert!(!strict_out.contains("when { (context.a_x + 1 == 10) }"));
        assert!(strict_out.contains(r#"(principal == Demo::User::"alice")"#));
        assert!(!strict_out.contains(r#"when { (principal.getTag("role")"#));
        assert!(!strict_out.contains("&& (ip(context.raw_ip).isIpv4())"));
        assert!(
            strict_out
                .contains(r#"(principal.hasTag("role") && principal.getTag("role") == "admin")"#)
        );
        assert!(strict_out.contains(r#"(context.src_ip.isInRange(ip("10.0.0.0/8")))"#));

        // CedarRaw keeps arithmetic predicates intact.
        let raw_out = export_ceiling(&[sample_summary(Some(DecisionMode::CedarRaw), cubes)])
            .expect("CedarRaw ceiling export succeeds");
        assert!(!raw_out.contains("HostStrict error-safety over-approximated:"));
        assert!(raw_out.contains("when { (context.a_x + 1 == 10) };"));
    }

    fn eval_host_strict(
        schema: &Schema,
        pset: &PolicySet,
        principal: &str,
        ctx_json: serde_json::Value,
        entities: &Entities,
    ) -> (Decision, Vec<String>) {
        let p_uid: EntityUid = principal.parse().expect("principal UID");
        let a_uid: EntityUid = r#"Demo::Action::"read""#.parse().expect("action UID");
        let r_uid: EntityUid = r#"Demo::Doc::"d1""#.parse().expect("resource UID");
        let ctx = Context::from_json_value(ctx_json, Some((schema, &a_uid))).expect("context");
        let req = Request::new(p_uid, a_uid, r_uid, ctx, Some(schema)).expect("request");
        let resp = Authorizer::new().is_authorized(&req, pset, entities);
        let errors: Vec<String> = resp
            .diagnostics()
            .errors()
            .map(ToString::to_string)
            .collect();
        let decision = if errors.is_empty() {
            resp.decision()
        } else {
            Decision::Deny
        };
        (decision, errors)
    }

    #[test]
    fn host_strict_orders_pure_has_guards_and_synthesizes_missing_optional_guards() {
        let guarded_cube = cube_from(
            &[("a_cmp", ">= 10"), ("z_has", "has opt")],
            &[("a_cmp", "context.opt >= 10"), ("z_has", "context has opt")],
        );
        let unguarded_cube = cube_from(&[("a_cmp", ">= 20")], &[("a_cmp", "context.opt >= 20")]);
        let summary = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![guarded_cube, unguarded_cube],
        );
        let out = export_ceiling(&[summary]).expect("export succeeds");
        assert!(out.contains("when { (context has opt) && (context.opt >= 10) };"));
        assert!(!out.contains("when { (context.opt >= 20) };"));
        assert!(out.contains("when { (context has opt) && (context.opt >= 20) };"));
    }

    #[test]
    fn host_strict_schemaless_guards_optional_attrs_without_cross_cube_denial() {
        let schema_src = r#"
            namespace Demo {
                entity User = {
                    org_id?: String,
                };
                entity Doc;
                action "read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: {
                        opt?: Long,
                        input?: {
                            dept?: String,
                        },
                        system?: {
                            region?: String,
                        },
                    },
                };
            }
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");
        let entities = Entities::from_json_value(
            serde_json::json!([
                { "uid": { "type": "Demo::User", "id": "alice" }, "attrs": {}, "parents": [] },
                { "uid": { "type": "Demo::User", "id": "bob" }, "attrs": {}, "parents": [] },
                { "uid": { "type": "Demo::Doc", "id": "d1" }, "attrs": {}, "parents": [] },
            ]),
            Some(&schema),
        )
        .expect("entities");

        // No `has` guard anywhere in summary: [cube(context.opt >= 20), cube(principal == alice)]
        let cross_cube = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![
                cube_from(&[("opt", ">= 20")], &[("opt", "context.opt >= 20")]),
                cube_from(
                    &[("input_dept", "fin")],
                    &[("input_dept", r#"context.input.dept == "fin""#)],
                ),
                cube_from(
                    &[("sys_region", "us")],
                    &[("sys_region", r#"context.system.region == "us""#)],
                ),
                cube_from(
                    &[("principal", "alice")],
                    &[("principal", r#"principal == Demo::User::"alice""#)],
                ),
            ],
        );
        let out = export_ceiling(&[cross_cube]).expect("export succeeds");
        let pset = PolicySet::from_str(&out).expect("parse exported ceiling");
        assert!(
            Validator::new(schema.clone())
                .validate(&pset, ValidationMode::Strict)
                .validation_passed(),
            "exported ceiling must pass strict validation:\n{out}"
        );

        let (d_alice, errs_alice) = eval_host_strict(
            &schema,
            &pset,
            r#"Demo::User::"alice""#,
            serde_json::json!({}),
            &entities,
        );
        assert_eq!(errs_alice, Vec::<String>::new());
        assert_eq!(d_alice, Decision::Allow);

        let (d_bob_empty, errs_bob_empty) = eval_host_strict(
            &schema,
            &pset,
            r#"Demo::User::"bob""#,
            serde_json::json!({}),
            &entities,
        );
        assert_eq!(errs_bob_empty, Vec::<String>::new());
        assert_eq!(d_bob_empty, Decision::Deny);

        let (d_bob_hit, errs_bob_hit) = eval_host_strict(
            &schema,
            &pset,
            r#"Demo::User::"bob""#,
            serde_json::json!({ "opt": 25 }),
            &entities,
        );
        assert_eq!(errs_bob_hit, Vec::<String>::new());
        assert_eq!(d_bob_hit, Decision::Allow);

        // Short-circuit `||`: `principal == alice || context.opt >= 20` on (alice, {}) -> Allow.
        let or_summary = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![cube_from(
                &[("p_or_opt", "true")],
                &[(
                    "p_or_opt",
                    r#"principal == Demo::User::"alice" || context.opt >= 20"#,
                )],
            )],
        );
        let or_out = export_ceiling(&[or_summary]).expect("export succeeds");
        let or_pset = PolicySet::from_str(&or_out).expect("parse or ceiling");
        assert!(
            Validator::new(schema.clone())
                .validate(&or_pset, ValidationMode::Strict)
                .validation_passed(),
            "short-circuit OR ceiling must pass strict validation:\n{or_out}"
        );
        let (d_or_alice, errs_or_alice) = eval_host_strict(
            &schema,
            &or_pset,
            r#"Demo::User::"alice""#,
            serde_json::json!({}),
            &entities,
        );
        assert_eq!(errs_or_alice, Vec::<String>::new());
        assert_eq!(d_or_alice, Decision::Allow);

        let (d_or_bob, errs_or_bob) = eval_host_strict(
            &schema,
            &or_pset,
            r#"Demo::User::"bob""#,
            serde_json::json!({}),
            &entities,
        );
        assert_eq!(errs_or_bob, Vec::<String>::new());
        assert_eq!(d_or_bob, Decision::Deny);

        // Negation: `!(context.opt == 1)` on (alice, {}) -> Deny without throwing.
        let not_summary = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![cube_from(
                &[("not_opt", "true")],
                &[("not_opt", "!(context.opt == 1)")],
            )],
        );
        let not_out = export_ceiling(&[not_summary]).expect("export succeeds");
        let not_pset = PolicySet::from_str(&not_out).expect("parse not ceiling");
        let (d_not_empty, errs_not_empty) = eval_host_strict(
            &schema,
            &not_pset,
            r#"Demo::User::"alice""#,
            serde_json::json!({}),
            &entities,
        );
        assert_eq!(errs_not_empty, Vec::<String>::new());
        assert_eq!(d_not_empty, Decision::Deny);

        let (d_not_two, errs_not_two) = eval_host_strict(
            &schema,
            &not_pset,
            r#"Demo::User::"alice""#,
            serde_json::json!({ "opt": 2 }),
            &entities,
        );
        assert_eq!(errs_not_two, Vec::<String>::new());
        assert_eq!(d_not_two, Decision::Allow);
    }

    #[test]
    fn host_strict_negated_conjunction_preserves_strict_validation_and_polarity() {
        let schema_src = r#"
            namespace Demo {
                entity User;
                entity Doc;
                action "read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: {
                        opt?: {
                            nested: Long,
                        },
                    },
                };
            }
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");
        let entities = Entities::empty();
        let summary = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![cube_from(
                &[("neg", "true")],
                &[("neg", "!(context has opt && context.opt.nested == 1)")],
            )],
        );

        let schemaless_out =
            export_ceiling(std::slice::from_ref(&summary)).expect("schemaless export");
        let schemaless_pset = PolicySet::from_str(&schemaless_out).expect("parse");
        assert!(
            Validator::new(schema.clone())
                .validate(&schemaless_pset, ValidationMode::Strict)
                .validation_passed(),
            "negated conjunction ceiling must pass strict validation:\n{schemaless_out}"
        );
        assert_eq!(
            eval_host_strict(
                &schema,
                &schemaless_pset,
                r#"Demo::User::"alice""#,
                serde_json::json!({}),
                &entities,
            ),
            (Decision::Allow, Vec::new())
        );
        assert_eq!(
            eval_host_strict(
                &schema,
                &schemaless_pset,
                r#"Demo::User::"alice""#,
                serde_json::json!({ "opt": { "nested": 1 } }),
                &entities,
            ),
            (Decision::Deny, Vec::new())
        );
        assert_eq!(
            eval_host_strict(
                &schema,
                &schemaless_pset,
                r#"Demo::User::"alice""#,
                serde_json::json!({ "opt": { "nested": 2 } }),
                &entities,
            ),
            (Decision::Allow, Vec::new())
        );

        let schema_out =
            export_ceiling_with_schema(&[summary], &schema).expect("schema-aware export");
        assert!(schema_out.contains("(!(context has opt && context.opt.nested == 1))"));
    }

    #[test]
    fn export_ceiling_with_schema_omits_required_record_and_verified_entity_guards() {
        let schema_src = r#"
            namespace Demo {
                entity User = {
                    org_id: String,
                    role: String,
                    badge?: String,
                };
                entity Doc;
                action "read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: {
                        req: Long,
                        opt?: Long,
                        input: {
                            level: Long,
                            dept?: String,
                        },
                    },
                };
            }
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");
        let summary = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![
                cube_from(
                    &[
                        ("a_req", ">= 10"),
                        ("b_opt", ">= 20"),
                        ("c_level", ">= 5"),
                        ("d_dept", "fin"),
                    ],
                    &[
                        ("a_req", "context.req >= 10"),
                        ("b_opt", "context.opt >= 20"),
                        ("c_level", "context.input.level >= 5"),
                        ("d_dept", r#"context.input.dept == "fin""#),
                    ],
                ),
                cube_from(
                    &[("a_org", "o-1"), ("b_role", "eng"), ("c_badge", "gold")],
                    &[
                        ("a_org", r#"principal.org_id == "o-1""#),
                        ("b_role", r#"principal.role == "eng""#),
                        ("c_badge", r#"principal.badge == "gold""#),
                    ],
                ),
                cube_from(
                    &[("principal", "ghost")],
                    &[("principal", r#"principal == Demo::User::"ghost""#)],
                ),
            ],
        );

        let out = export_ceiling_with_schema(&[summary], &schema).expect("schema export");
        assert!(!out.contains("context has req"));
        assert!(out.contains("(context has opt) && (context.opt >= 20)"));
        assert!(!out.contains("context has input"));
        assert!(!out.contains("context.input has level"));
        assert!(out.contains(r#"(context.input has dept) && (context.input.dept == "fin")"#));
        assert!(out.contains(r#"(principal has org_id) && (principal.org_id == "o-1")"#));
        assert!(!out.contains("principal has role"));
        assert!(out.contains(r#"(principal has badge) && (principal.badge == "gold")"#));

        let pset = PolicySet::from_str(&out).expect("parse schema ceiling");
        assert!(
            Validator::new(schema.clone())
                .validate(&pset, ValidationMode::Strict)
                .validation_passed(),
            "schema-aware ceiling must pass strict validation:\n{out}"
        );

        // Missing entity `ghost` in empty `Entities` must not cause cross-cube HostStrict denial.
        let (decision, errors) = eval_host_strict(
            &schema,
            &pset,
            r#"Demo::User::"ghost""#,
            serde_json::json!({ "req": 1, "input": { "level": 1 } }),
            &Entities::empty(),
        );
        assert_eq!(errors, Vec::<String>::new());
        assert_eq!(decision, Decision::Allow);
    }

    #[test]
    fn export_static_projection_ceiling_with_schema_omits_required_guards() {
        let schema_src = r#"
            namespace Demo {
                entity User;
                entity Doc;
                action "read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: {
                        req: Long,
                        opt?: Long
                    }
                };
            }
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");
        let mut cube = cube_from(
            &[("a_req", ">= 10"), ("b_opt", ">= 20")],
            &[
                ("a_req", "context.req >= 10"),
                ("b_opt", "context.opt >= 20"),
            ],
        );
        cube.temporal_predicates
            .insert("t0".to_string(), "formerly within 5m Approve".to_string());
        let summary = sample_summary(Some(DecisionMode::HostStrict), vec![cube]);

        let out = crate::export_static_projection_ceiling_with_schema(&[summary], &schema)
            .expect("schema static projection export");
        assert!(out.contains("temporal guard over-approximated:"));
        assert!(!out.contains("context has req"));
        assert!(out.contains("(context has opt) && (context.opt >= 20)"));
        let pset = PolicySet::from_str(&out).expect("parse projected ceiling");
        assert!(
            Validator::new(schema)
                .validate(&pset, ValidationMode::Strict)
                .validation_passed(),
            "schema-aware static projection ceiling must pass strict validation:\n{out}"
        );
    }
}
