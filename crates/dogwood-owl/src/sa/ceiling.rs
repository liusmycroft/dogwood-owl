//! 标准 Cedar `permit` 红线策略导出（对齐 `cedar-owl::export_ceiling`）。

use std::collections::BTreeSet;
use std::str::FromStr;

use cedar_policy::{Policy, PolicySet, RequestEnv, Schema};
use cedar_policy_core::ast::{
    BinaryOp, BorrowedRestrictedExpr, EntityType, EntityUID, Expr, ExprKind, Literal,
    Policy as CorePolicy, UnaryOp, Var,
};
use cedar_policy_core::evaluator::RestrictedEvaluator;
use cedar_policy_core::extensions::Extensions;
use cedar_policy_core::validator::ValidatorSchema;
use cedar_policy_core::validator::types::{EntityKind, EntityLUB, Type};
use dogwood_symcc::{DecisionMode, Error, RequestEnvSummary, Result};

use super::static_lattice::policy_matches_env;
use super::types::{AccessSummaryResult, CubeStatus, SigmaKind, TOP_LABEL};

const MAX_GUARD_NODES: usize = 4096;

/// 控制 Cedar `permit` 红线策略导出行为的显式选项。
///
/// 导出的全历史过近似保证 `Allow(P) => Allow(ceiling)` 建立在 `TypedImageDomain`
/// （实体存储满足 Schema 必填属性约束）之上；若策略对 Schema 必填实体属性执行 `has`
/// 存在性检查（记录于 `AccessSummaryResult::required_entity_attr_has_tests`），
/// 缺失或裸作用域实体存储（如 `Entities::empty()`）上的 `has` 返回 `false` 而不报错，
/// `TypedImageDomain` 下的 UNSAT 剪枝不覆盖此类分支。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CeilingExportOptions {
    /// 是否丢弃立方体中的 `temporal_predicates` 以导出静态过近似红线（默认 `false`）。
    pub project_temporal: bool,
    /// 是否允许导出依赖非空 `single_parent_axioms` 的摘要，并在文档头部追加显式 `// ASSUMPTION` 注释（默认 `false`）。
    pub allow_single_parent_axioms: bool,
    /// 是否要求导出结果对缺失/裸作用域部分实体存储（如 `Entities::empty()`）保持健全（默认 `false`）。
    ///
    /// 启用后，凡 `required_entity_attr_has_tests` 非空的摘要均返回 [`Error::InvalidArgs`]；
    /// 关闭时在文档头部写入 `// DOMAIN-NOTE (TypedImageDomain only)` 注释标明该前提。
    pub require_partial_store_soundness: bool,
}

/// 使用显式 [`CeilingExportOptions`] 与可选 [`Schema`] 将全历史访问摘要导出为标准 Cedar `permit` 红线策略文档。
///
/// 强制校验 `TypedImageDomain` 下的全历史过近似前置条件（`Allow(P) => Allow(ceiling)`）：
/// - 拒绝 `SigmaKind::Zero`（仅覆盖零长空历史）；
/// - 拒绝 `proof_scope` 为 `Some(scope)` 且 `!scope.is_unbounded_global_proof()` 的有界、缩域、物理历史受限或契约过近似摘要；
/// - 拒绝 `proof_scope` 为 `None` 的约束性或空摘要，仅放行截断后保留无约束 `BudgetCappedOverApprox` `TOP` 立方体的语法平凡过近似；
/// - 拒绝包含非空 `single_parent_axioms` 的摘要，除非 `options.allow_single_parent_axioms == true`
///   （启用后在文档头部显式写入 `// ASSUMPTION (single-parent): ...` 注释）；
/// - 对 `required_entity_attr_has_tests` 非空的摘要：当 `options.require_partial_store_soundness == true`
///   时返回 [`Error::InvalidArgs`]，否则在文档头部写入 `// DOMAIN-NOTE (TypedImageDomain only)` 注释，
///   提示 `TypedImageDomain` 的 UNSAT 剪枝不保证覆盖裸作用域或空实体存储（`Entities::empty()`）；
/// - 当 `options.project_temporal == false` 且任意立方体包含非空 `temporal_predicates` 时返回 [`Error::InvalidArgs`]；
/// - 若任意非 `"action"`、非 `TOP` 静态谓词键缺少有效的 `static_cedar_exprs` 映射，返回 [`Error::InvalidArgs`]。
///
/// 在 [`DecisionMode::HostStrict`]（或语法 `TOP` 摘要 `proof_scope` 为 `None` 的保守默认口径）下，
/// 对保留立方体按语法树布尔极性递归合成 `has` 存在性守卫：正极性原子生成 `(base has attr) && atom`，
/// 负极性原子将 `has` 置于否定内侧生成 `!((base has attr) && atom)`，避免保留立方体因缺失实体或可选属性报错；
/// 该重写仅作用于保留立方体，不恢复因策略对 Schema 必填实体属性执行 `has` 检查而在 `TypedImageDomain` 下已被 UNSAT 剪除的区域。
/// 返回前通过 [`PolicySet::from_str`] 自校验，失败映射为 [`Error::DogwoodFrontend`]。
pub fn export_ceiling_with_options(
    results: &[AccessSummaryResult],
    schema: Option<&Schema>,
    options: CeilingExportOptions,
) -> Result<String> {
    export_ceiling_impl(results, schema.map(|s| s.as_ref()), options)
}

/// 将无时序条件的全历史访问摘要（`Sigma_may` 或纯 Cedar `Sigma_cond`）导出为标准 Cedar `permit` 红线策略文档（`TypedImageDomain` 口径）。
///
/// 拒绝 `SigmaKind::Zero`、非无界全域 `proof_scope`、非语法 `TOP` 的缺失 `proof_scope`、非空 `single_parent_axioms` 以及含非空 `temporal_predicates` 的立方体；
/// 若策略对 Schema 必填实体属性执行 `has` 检查，默认写入 `// DOMAIN-NOTE (TypedImageDomain only)` 注释而不保证覆盖 `Entities::empty()`；
/// 若需显式放宽时序条件、携带单亲前提或启用 `require_partial_store_soundness`，请改用 [`export_static_projection_ceiling`] 或 [`export_ceiling_with_options`]。
/// 返回前通过 `PolicySet` 解析自校验，失败映射为 [`Error::DogwoodFrontend`]。
pub fn export_ceiling(results: &[AccessSummaryResult]) -> Result<String> {
    export_ceiling_with_options(results, None, CeilingExportOptions::default())
}

/// 使用给定 Cedar [`Schema`] 导出无时序全历史访问摘要（`Sigma_may` 或纯 Cedar `Sigma_cond`）的 `permit` 红线策略文档。
///
/// 在 [`DecisionMode::HostStrict`] 下，依据 `schema` 的精确 `is_required` 元数据省略可证明必选属性的冗余 `has` 守卫：
/// - 对于 `Record`（含 `context` 及嵌套记录），`is_required == true` 的字段省略 `has` 守卫；
/// - 对于 `Entity`，首次属性读取仍保留极性敏感 `has` 守卫以防实体缺席 `Entities` 触发 `EntityDoesNotExist` 级联拒绝，
///   同一实体经正极性 `has` / `hasTag` 证明存在后的其余必选属性省略 `has` 守卫；
/// - 所有可选属性始终保留显式短路 `has` 守卫。
///
/// 若原策略对 Schema 必填实体属性执行 `has` 检查，部分/空实体存储健全性仍受 `required_entity_attr_has_tests` 侧条件约束，
/// 默认在文档头部追加 `// DOMAIN-NOTE (TypedImageDomain only)` 注释。
pub fn export_ceiling_with_schema(
    results: &[AccessSummaryResult],
    schema: &Schema,
) -> Result<String> {
    export_ceiling_with_options(results, Some(schema), CeilingExportOptions::default())
}

/// 将全历史访问摘要（`Sigma_may` 或 `Sigma_cond`）导出为安全的静态过近似 Cedar `permit` 红线策略文档。
///
/// 拒绝 `SigmaKind::Zero`、非无界全域 `proof_scope`、非语法 `TOP` 的缺失 `proof_scope` 与未显式授权的 `single_parent_axioms`。
/// 对于携带 `temporal_predicates` 的立方体，丢弃时序合取项仅放宽 `permit` 覆盖面
/// （在 `TypedImageDomain` 下恒保持 `Allow(P) => Allow(ceiling)`；若含 `required_entity_attr_has_tests` 则附加 `DOMAIN-NOTE` 注释），
/// 并在对应 `permit` 上方附带 `// temporal guard over-approximated: ...` 注释。返回前通过 [`PolicySet::from_str`] 自校验。
pub fn export_static_projection_ceiling(results: &[AccessSummaryResult]) -> Result<String> {
    export_ceiling_with_options(
        results,
        None,
        CeilingExportOptions {
            project_temporal: true,
            allow_single_parent_axioms: false,
            require_partial_store_soundness: false,
        },
    )
}

/// 使用给定 Cedar [`Schema`] 将全历史访问摘要（`Sigma_may` 或 `Sigma_cond`）导出为安全的静态过近似 `permit` 红线策略文档。
///
/// 拒绝 `SigmaKind::Zero`、非无界全域 `proof_scope`、非语法 `TOP` 的缺失 `proof_scope` 与未显式授权的 `single_parent_axioms`。
/// 对于携带 `temporal_predicates` 的立方体，丢弃时序合取项仅放宽 `permit` 覆盖面
/// （在 `TypedImageDomain` 下恒保持 `Allow(P) => Allow(ceiling)`；若含 `required_entity_attr_has_tests` 则附加 `DOMAIN-NOTE` 注释），
/// 并在对应 `permit` 上方附带 `// temporal guard over-approximated: ...` 注释；同时依据 `schema` 的精确 `is_required`
/// 元数据省略保留立方体中可证明必选属性的冗余 `has` 守卫。返回前通过 [`PolicySet::from_str`] 自校验。
pub fn export_static_projection_ceiling_with_schema(
    results: &[AccessSummaryResult],
    schema: &Schema,
) -> Result<String> {
    export_ceiling_with_options(
        results,
        Some(schema),
        CeilingExportOptions {
            project_temporal: true,
            allow_single_parent_axioms: false,
            require_partial_store_soundness: false,
        },
    )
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

fn consume_budget(budget: &mut usize) -> Option<()> {
    *budget = budget.checked_sub(1)?;
    Some(())
}

fn conjoin_exprs(exprs: Vec<Expr>) -> Option<Expr> {
    let mut iter = exprs.into_iter().rev();
    let last = iter.next()?;
    Some(iter.fold(last, |acc, expr| Expr::and(expr, acc)))
}

fn disjoin_exprs(exprs: Vec<Expr>) -> Option<Expr> {
    let mut iter = exprs.into_iter().rev();
    let last = iter.next()?;
    Some(iter.fold(last, |acc, expr| Expr::or(expr, acc)))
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

/// `cedar-policy-core` parses `a >= b` as `!(a < b)` and `a > b` as `!(a <= b)`.
/// Distinguish those positive syntactic comparisons from explicit `!expr` negations
/// via the original source snippet so `context.opt >= 20` keeps positive polarity
/// (`(context has opt) && (context.opt >= 20)`) while `!(principal.level > 5)`
/// keeps negative polarity (`!((principal has level) && (principal.level > 5))`).
fn is_syntactic_desugared_order_relop(not_expr: &Expr, arg: &Expr) -> bool {
    matches!(
        arg.expr_kind(),
        ExprKind::BinaryApp {
            op: BinaryOp::Less | BinaryOp::LessEq,
            ..
        }
    ) && not_expr
        .source_loc()
        .and_then(|loc| loc.snippet())
        .is_some_and(|snippet| !snippet.trim_start().starts_with('!'))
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
        } if !is_syntactic_desugared_order_relop(expr, arg) => {
            guard_bool(arg, !negated, guards, schema_env, budget)
        }
        ExprKind::And { .. } => {
            let mut parts = Vec::new();
            flatten_and(expr, &mut parts);
            let mut cur_guards = guards.clone();
            let mut guarded_parts = Vec::with_capacity(parts.len());
            for part in parts {
                let part_g = guard_bool(part, false, &cur_guards, schema_env, budget)?;
                collect_positive_guards(&part_g, &mut cur_guards);
                guarded_parts.push(part_g);
            }
            let conj = conjoin_exprs(guarded_parts)?;
            Some(if negated { Expr::not(conj) } else { conj })
        }
        ExprKind::Or { .. } => {
            let mut parts = Vec::new();
            flatten_or(expr, &mut parts);
            if !negated {
                let mut guarded_parts = Vec::with_capacity(parts.len());
                for part in parts {
                    guarded_parts.push(guard_bool(part, false, guards, schema_env, budget)?);
                }
                disjoin_exprs(guarded_parts)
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
            let ite = Expr::ite(test_g, then_g, else_g);
            Some(if negated {
                match conjoin_exprs(test_prefix) {
                    Some(test_defined) => Expr::ite(test_defined, ite, Expr::val(true)),
                    None => ite,
                }
            } else {
                prepend_guards(test_prefix, ite)
            })
        }
        _ => {
            let (prefix, _) = guard_defined_prefix(expr, guards, schema_env, budget)?;
            let guarded = prepend_guards(prefix, expr.clone());
            Some(if negated { Expr::not(guarded) } else { guarded })
        }
    }
}

fn expr_stays_in_context_records(expr: &Expr, env: &SchemaEnv<'_>) -> bool {
    match expr.expr_kind() {
        ExprKind::Var(Var::Context) | ExprKind::Record(_) => true,
        ExprKind::GetAttr { expr: base, .. } => {
            matches!(env.infer_type(expr), Some(Type::Record { .. }))
                && expr_stays_in_context_records(base, env)
        }
        _ => false,
    }
}

fn record_required_entity_has(
    base: &Expr,
    attr: &str,
    schema: &ValidatorSchema,
    schema_env: Option<&SchemaEnv<'_>>,
    all_required_attrs: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    if matches!(
        base.expr_kind(),
        ExprKind::Var(Var::Context) | ExprKind::Record(_)
    ) {
        return;
    }
    let is_required_entity_attr = if let ExprKind::Lit(Literal::EntityUID(uid)) = base.expr_kind() {
        schema
            .get_entity_type(uid.entity_type())
            .and_then(|et| et.attr(attr))
            .is_some_and(|a| a.is_required)
    } else if let Some(env) = schema_env
        && let Some(base_ty) = env.infer_type(base)
    {
        match base_ty {
            Type::Record { .. } if expr_stays_in_context_records(base, env) => false,
            Type::Entity(EntityKind::Entity(lub)) => match lub.get_single_entity() {
                Some(ety) => schema
                    .get_entity_type(ety)
                    .and_then(|et| et.attr(attr))
                    .is_some_and(|a| a.is_required),
                None => all_required_attrs.contains(attr),
            },
            _ => all_required_attrs.contains(attr),
        }
    } else {
        all_required_attrs.contains(attr)
    };
    if is_required_entity_attr {
        out.insert(format!("{base} has {attr}"));
    }
}

fn walk_expr_for_required_entity_has(
    expr: &Expr,
    schema: &ValidatorSchema,
    schema_env: Option<&SchemaEnv<'_>>,
    all_required_attrs: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr.expr_kind() {
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            walk_expr_for_required_entity_has(
                test_expr,
                schema,
                schema_env,
                all_required_attrs,
                out,
            );
            walk_expr_for_required_entity_has(
                then_expr,
                schema,
                schema_env,
                all_required_attrs,
                out,
            );
            walk_expr_for_required_entity_has(
                else_expr,
                schema,
                schema_env,
                all_required_attrs,
                out,
            );
        }
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            walk_expr_for_required_entity_has(left, schema, schema_env, all_required_attrs, out);
            walk_expr_for_required_entity_has(right, schema, schema_env, all_required_attrs, out);
        }
        ExprKind::UnaryApp { arg, .. } => {
            walk_expr_for_required_entity_has(arg, schema, schema_env, all_required_attrs, out);
        }
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            walk_expr_for_required_entity_has(arg1, schema, schema_env, all_required_attrs, out);
            walk_expr_for_required_entity_has(arg2, schema, schema_env, all_required_attrs, out);
        }
        ExprKind::ExtensionFunctionApp { args, .. } => {
            for arg in args.iter() {
                walk_expr_for_required_entity_has(arg, schema, schema_env, all_required_attrs, out);
            }
        }
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::Like { expr: base, .. }
        | ExprKind::Is { expr: base, .. } => {
            walk_expr_for_required_entity_has(base, schema, schema_env, all_required_attrs, out);
        }
        ExprKind::HasAttr { expr: base, attr } => {
            walk_expr_for_required_entity_has(base, schema, schema_env, all_required_attrs, out);
            record_required_entity_has(
                base,
                attr.as_str(),
                schema,
                schema_env,
                all_required_attrs,
                out,
            );
        }
        ExprKind::ExtHasAttr { expr: base, attrs } => {
            walk_expr_for_required_entity_has(base, schema, schema_env, all_required_attrs, out);
            let mut cur = base.as_ref().clone();
            record_required_entity_has(
                &cur,
                attrs.head.as_str(),
                schema,
                schema_env,
                all_required_attrs,
                out,
            );
            cur = Expr::get_attr(cur, attrs.head.as_str().into());
            for next_attr in &attrs.tail {
                record_required_entity_has(
                    &cur,
                    next_attr.as_str(),
                    schema,
                    schema_env,
                    all_required_attrs,
                    out,
                );
                cur = Expr::get_attr(cur, next_attr.as_str().into());
            }
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                walk_expr_for_required_entity_has(
                    elem,
                    schema,
                    schema_env,
                    all_required_attrs,
                    out,
                );
            }
        }
        ExprKind::Record(fields) => {
            for val in fields.values() {
                walk_expr_for_required_entity_has(val, schema, schema_env, all_required_attrs, out);
            }
        }
    }
}

fn collect_required_entity_attr_has_tests_impl(
    policies: &PolicySet,
    schema: &ValidatorSchema,
    env: Option<&RequestEnv>,
) -> Vec<String> {
    let mut all_required_attrs: BTreeSet<String> = BTreeSet::new();
    for ety in schema.entity_types() {
        for (attr_name, attr_ty) in ety.attributes().iter() {
            if attr_ty.is_required {
                all_required_attrs.insert(attr_name.to_string());
            }
        }
    }
    if all_required_attrs.is_empty() {
        return Vec::new();
    }
    let schema_env = env.map(|req_env| {
        let summary = RequestEnvSummary::from(req_env);
        SchemaEnv::from_summary(schema, &summary)
    });
    let mut out = BTreeSet::new();
    for policy in policies.policies() {
        let core_policy: &CorePolicy = policy.as_ref();
        if let Some(req_env) = env
            && !policy_matches_env(schema, req_env, core_policy)
        {
            continue;
        }
        if let Some(cond) = core_policy.non_scope_constraints() {
            walk_expr_for_required_entity_has(
                cond,
                schema,
                schema_env.as_ref(),
                &all_required_attrs,
                &mut out,
            );
        }
    }
    out.into_iter().collect()
}

/// 收集策略集中对 Schema 必填实体属性执行 `has` / 嵌套 `has` 检查的去重排序表达式摘要（R2-07）。
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn collect_required_entity_attr_has_tests(
    policies: &PolicySet,
    schema: &ValidatorSchema,
) -> Vec<String> {
    collect_required_entity_attr_has_tests_impl(policies, schema, None)
}

/// 针对单个 [`RequestEnv`] 收集适用策略中对 Schema 必填实体属性执行 `has` 检查的去重排序表达式摘要（R2-07）。
pub(crate) fn collect_required_entity_attr_has_tests_for_env(
    policies: &PolicySet,
    schema: &ValidatorSchema,
    env: &RequestEnv,
) -> Vec<String> {
    collect_required_entity_attr_has_tests_impl(policies, schema, Some(env))
}

fn is_syntactic_top_over_approx(summary: &AccessSummaryResult) -> bool {
    summary.truncated
        && summary.cubes.iter().any(|cube| {
            cube.status == CubeStatus::BudgetCappedOverApprox
                && cube.static_cedar_exprs.is_empty()
                && cube.temporal_predicates.is_empty()
                && cube.static_predicates.keys().all(|k| k == "action")
        })
}

fn export_ceiling_impl(
    results: &[AccessSummaryResult],
    schema: Option<&ValidatorSchema>,
    options: CeilingExportOptions,
) -> Result<String> {
    let allow_temporal_projection = options.project_temporal;
    let mut header_comments = Vec::new();
    let mut policies = Vec::new();

    for summary in results {
        if summary.sigma_kind == SigmaKind::Zero {
            return Err(Error::InvalidArgs(format!(
                "环境 {} 的摘要口径为 Sigma_zero（仅覆盖零长空历史），违反全历史过近似契约 Allow(P) => Allow(ceiling)，拒绝导出 Cedar 红线；请改用 Sigma_may 或 Sigma_cond 摘要",
                summary.env,
            )));
        }
        match &summary.proof_scope {
            Some(scope) if !scope.is_unbounded_global_proof() => {
                return Err(Error::InvalidArgs(format!(
                    "环境 {} 的 proof_scope 非无界全域证明（tier={:?}, requested_domain={:?}, provider_tier={:?}, max_phys_history={:?}, bound_certificate={:?}），违反全历史过近似契约 Allow(P) => Allow(ceiling)，拒绝导出 Cedar 红线",
                    summary.env,
                    scope.tier_used,
                    scope.requested_domain,
                    scope.provider_tier,
                    scope.max_phys_history,
                    scope.bound_certificate,
                )));
            }
            None if !is_syntactic_top_over_approx(summary) => {
                return Err(Error::InvalidArgs(format!(
                    "环境 {} 缺少 proof_scope 且未保留无约束语法 TOP 过近似立方体（BudgetCappedOverApprox），无法验证全历史过近似契约 Allow(P) => Allow(ceiling)，拒绝导出 Cedar 红线",
                    summary.env,
                )));
            }
            None => {
                header_comments.push(format!(
                    "// NOTE (syntactic-top): summary for {} has proof_scope=None (zero-query budget cap) and retains an unrestricted TOP cube.",
                    sanitize_comment(&summary.env.to_string()),
                ));
            }
            Some(_) => {}
        }
        if !summary.single_parent_axioms.is_empty() {
            if !options.allow_single_parent_axioms {
                return Err(Error::InvalidArgs(format!(
                    "环境 {} 依赖 {} 条单亲层级互斥公理（single_parent_axioms），在未声明单亲前提的实体存储上不保证全历史过近似；请使用 export_ceiling_with_options 并显式设置 allow_single_parent_axioms = true",
                    summary.env,
                    summary.single_parent_axioms.len(),
                )));
            }
            let env_label = sanitize_comment(&summary.env.to_string());
            for axiom in &summary.single_parent_axioms {
                header_comments.push(format!(
                    "// ASSUMPTION (single-parent) [{env_label}]: {}",
                    sanitize_comment(axiom),
                ));
            }
        }
        if !summary.required_entity_attr_has_tests.is_empty() {
            let tests_joined = summary.required_entity_attr_has_tests.join(", ");
            if options.require_partial_store_soundness {
                return Err(Error::InvalidArgs(format!(
                    "环境 {} 的策略对 Schema 必填实体属性执行了 has 存在性检查（{}）；TypedImageDomain 下的 UNSAT 剪枝不覆盖裸作用域或空实体存储（Entities::empty()），拒绝按部分存储健全模式导出红线",
                    summary.env, tests_joined,
                )));
            }
            let env_label = sanitize_comment(&summary.env.to_string());
            let sanitized_tests = sanitize_comment(&tests_joined);
            header_comments.push(format!(
                "// DOMAIN-NOTE (TypedImageDomain only) [{env_label}]: policy tests schema-required entity attribute via `has` ({sanitized_tests}); not guaranteed to cover bare/empty entity stores.",
            ));
        }
        if summary.truncated {
            header_comments.push(format!(
                "// NOTE (truncated): summary for {} reached budget or dimension cap; residual cubes retained as sound over-approximation.",
                sanitize_comment(&summary.env.to_string()),
            ));
        }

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
                    "环境 {} 第 {} 条立方体包含 {} 项时序条件，无法直接导出为纯 Cedar 红线；请改用 export_static_projection_ceiling 或改用 Sigma_may 摘要",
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
                                let mut parts = Vec::new();
                                flatten_and(&rewritten, &mut parts);
                                if let Some((&last, guards_prefix)) = parts.split_last()
                                    && !guards_prefix.is_empty()
                                    && last == expr
                                {
                                    for guard in guards_prefix {
                                        conds.push(format!("({guard})"));
                                    }
                                    conds.push(format!("({})", item.expr_str));
                                } else {
                                    conds.push(format!("({rewritten})"));
                                }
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

    let body = if policies.is_empty() {
        "// No permitted access found (default deny).\n".to_string()
    } else {
        format!("{}\n", policies.join("\n\n"))
    };
    let output = if header_comments.is_empty() {
        body
    } else {
        format!("{}\n\n{body}", header_comments.join("\n"))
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
    use dogwood_language::{PolicySchema, ServiceSchema};
    use dogwood_symcc::{
        AnalysisConfig, BoundCertificate, CompiledDogwoodBundle, ProofScope, ProviderModelTier,
        QueryDomain, TierLevel,
    };

    use super::super::engine::summarize_access;
    use super::super::types::{AccessSummaryBudget, CubeStatus, SigmaKind, SummaryCube};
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
            required_entity_attr_has_tests: Vec::new(),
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

        // Explicit HostStrict unbounded scope synthesizes polarity-sensitive guards.
        let strict_out = export_ceiling(&[sample_summary(
            Some(DecisionMode::HostStrict),
            cubes.clone(),
        )])
        .expect("HostStrict ceiling export succeeds");
        assert!(strict_out.contains("HostStrict error-safety over-approximated:"));
        assert!(strict_out.contains("!((context has z_flag) && context.z_flag)"));
        assert!(!strict_out.contains("(context has z_flag) && (!(context.z_flag))"));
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

        // Negation: `!(context.opt == 1)` guards inside `!` so missing `opt` safely
        // over-approximates to Allow with zero runtime errors (P0-3).
        let not_summary = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![cube_from(
                &[("not_opt", "true")],
                &[("not_opt", "!(context.opt == 1)")],
            )],
        );
        let not_out = export_ceiling(&[not_summary]).expect("export succeeds");
        let not_pset = PolicySet::from_str(&not_out).expect("parse not ceiling");
        assert!(
            Validator::new(schema.clone())
                .validate(&not_pset, ValidationMode::Strict)
                .validation_passed(),
            "negated optional atom ceiling must pass strict validation:\n{not_out}"
        );
        let (d_not_empty, errs_not_empty) = eval_host_strict(
            &schema,
            &not_pset,
            r#"Demo::User::"alice""#,
            serde_json::json!({}),
            &entities,
        );
        assert_eq!(errs_not_empty, Vec::<String>::new());
        assert_eq!(d_not_empty, Decision::Allow);

        let (d_not_one, errs_not_one) = eval_host_strict(
            &schema,
            &not_pset,
            r#"Demo::User::"alice""#,
            serde_json::json!({ "opt": 1 }),
            &entities,
        );
        assert_eq!(errs_not_one, Vec::<String>::new());
        assert_eq!(d_not_one, Decision::Deny);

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

    #[test]
    fn p0_2_rejects_sigma_zero_non_global_scopes_and_unopted_single_parent_axioms() {
        let mut zero = sample_summary(Some(DecisionMode::HostStrict), Vec::new());
        zero.sigma_kind = SigmaKind::Zero;
        assert!(matches!(
            export_ceiling(std::slice::from_ref(&zero)),
            Err(Error::InvalidArgs(_))
        ));
        assert!(matches!(
            export_static_projection_ceiling(std::slice::from_ref(&zero)),
            Err(Error::InvalidArgs(_))
        ));
        assert!(matches!(
            export_ceiling_with_options(
                &[zero],
                None,
                CeilingExportOptions {
                    project_temporal: true,
                    allow_single_parent_axioms: true,
                    require_partial_store_soundness: false,
                },
            ),
            Err(Error::InvalidArgs(_))
        ));

        let cfg = AnalysisConfig::default();

        let mut bounded = sample_summary(None, Vec::new());
        bounded.proof_scope = Some(ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier3BoundedK(8),
        ));
        assert!(matches!(
            export_ceiling(&[bounded]),
            Err(Error::InvalidArgs(_))
        ));

        let mut fallback = sample_summary(None, Vec::new());
        fallback.proof_scope = Some(
            ProofScope::from_config(
                &cfg,
                ProviderModelTier::None,
                TierLevel::Tier2ExactDecidable,
            )
            .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 4 })),
        );
        assert!(matches!(
            export_ceiling(&[fallback]),
            Err(Error::InvalidArgs(_))
        ));

        let narrowed_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let mut narrowed = sample_summary(None, Vec::new());
        narrowed.proof_scope = Some(ProofScope::from_config(
            &narrowed_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        ));
        assert!(matches!(
            export_ceiling(&[narrowed]),
            Err(Error::InvalidArgs(_))
        ));

        let mut contract = sample_summary(None, Vec::new());
        contract.proof_scope = Some(ProofScope::from_config(
            &cfg,
            ProviderModelTier::ContractOverApprox,
            TierLevel::Tier2ExactDecidable,
        ));
        assert!(matches!(
            export_ceiling(&[contract]),
            Err(Error::InvalidArgs(_))
        ));

        let mut sp = sample_summary(
            Some(DecisionMode::HostStrict),
            vec![cube_from(
                &[("principal", "alice")],
                &[("principal", r#"principal == Demo::User::"alice""#)],
            )],
        );
        sp.single_parent_axioms =
            vec![r#"!((principal in Demo::Org::"o-1") && (principal in Demo::Org::"o-2"))"#.into()];
        assert!(matches!(
            export_ceiling(std::slice::from_ref(&sp)),
            Err(Error::InvalidArgs(_))
        ));
        assert!(matches!(
            export_static_projection_ceiling(std::slice::from_ref(&sp)),
            Err(Error::InvalidArgs(_))
        ));
        let sp_out = export_ceiling_with_options(
            &[sp],
            None,
            CeilingExportOptions {
                project_temporal: false,
                allow_single_parent_axioms: true,
                require_partial_store_soundness: false,
            },
        )
        .expect("explicit allow_single_parent_axioms succeeds");
        assert!(sp_out.contains("// ASSUMPTION (single-parent)"));
        assert!(sp_out.contains(r#"Demo::Org::"o-1""#));
        assert!(PolicySet::from_str(&sp_out).is_ok());

        let mut truncated =
            sample_summary(Some(DecisionMode::HostStrict), vec![cube_from(&[], &[])]);
        truncated.truncated = true;
        let trunc_out = export_ceiling(&[truncated]).expect("truncated summary remains exportable");
        assert!(trunc_out.contains("// NOTE (truncated):"));
    }

    #[test]
    fn r2_06_and_r2_04_proof_scope_gates_and_syntactic_top_over_approx() {
        // Restrictive `proof_scope: None` summaries (empty default-deny or constrained cube) fail closed.
        let empty_none = sample_summary(None, Vec::new());
        assert!(matches!(
            export_ceiling(&[empty_none]),
            Err(Error::InvalidArgs(_))
        ));

        let constrained_none = sample_summary(
            None,
            vec![cube_from(
                &[("principal", "alice")],
                &[("principal", r#"principal == Demo::User::"alice""#)],
            )],
        );
        assert!(matches!(
            export_ceiling(&[constrained_none]),
            Err(Error::InvalidArgs(_))
        ));

        // Non-truncated VerifiedIrreducible TOP without proof_scope is also rejected.
        let nontrunc_top = sample_summary(None, vec![cube_from(&[], &[])]);
        assert!(matches!(
            export_ceiling(&[nontrunc_top]),
            Err(Error::InvalidArgs(_))
        ));

        // Zero-query truncated syntactic TOP (`BudgetCappedOverApprox`) is accepted and emits unrestricted permit.
        let mut top_cube = cube_from(&[], &[]);
        top_cube.status = CubeStatus::BudgetCappedOverApprox;
        top_cube.semantically_minimal = false;
        let mut syntactic_top = sample_summary(None, vec![top_cube]);
        syntactic_top.truncated = true;
        syntactic_top.global_minimality_certified = false;
        let top_out =
            export_ceiling(&[syntactic_top]).expect("syntactic TOP over-approx must succeed");
        assert!(top_out.contains("// NOTE (syntactic-top):"));
        assert!(top_out.contains(
            r#"permit(principal is Demo::User, action == Demo::Action::"read", resource is Demo::Doc);"#
        ));
        assert!(PolicySet::from_str(&top_out).is_ok());

        // Lowered `max_phys_history = Some(0)` is rejected (R2-04).
        let mut low_phys_cfg = AnalysisConfig::default();
        low_phys_cfg.tier2.max_phys_history = 0;
        let mut low_phys = sample_summary(None, Vec::new());
        low_phys.proof_scope = Some(ProofScope::from_config(
            &low_phys_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        ));
        let err = export_ceiling(&[low_phys])
            .expect_err("lowered max_phys_history must be rejected (R2-04)");
        assert!(matches!(err, Error::InvalidArgs(_)));
        assert!(err.to_string().contains("max_phys_history=Some(0)"));
    }

    #[test]
    fn r2_07_required_entity_attr_has_tests_collection_and_export_gate() {
        let schema_src = r#"
            entity User = {
                level: Long,
                opt_nick?: String,
                flag: Bool,
            };
            entity Doc;
            action "Read" appliesTo {
                principal: [User],
                resource: [Doc],
                context: {
                    flag: Bool,
                    user?: User,
                },
            };
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");

        let req_pset = PolicySet::from_str(
            r#"permit(principal is User, action == Action::"Read", resource is Doc) when { !(principal has level) };"#,
        )
        .expect("req policy");
        let req_tests = collect_required_entity_attr_has_tests(&req_pset, schema.as_ref());
        assert_eq!(req_tests, vec!["principal has level".to_string()]);

        let opt_pset = PolicySet::from_str(
            r#"permit(principal is User, action == Action::"Read", resource is Doc) when { !(principal has opt_nick) };"#,
        )
        .expect("opt policy");
        assert!(collect_required_entity_attr_has_tests(&opt_pset, schema.as_ref()).is_empty());

        let ctx_pset = PolicySet::from_str(
            r#"permit(principal is User, action == Action::"Read", resource is Doc) when { context has flag };"#,
        )
        .expect("ctx policy");
        assert!(collect_required_entity_attr_has_tests(&ctx_pset, schema.as_ref()).is_empty());

        let ctx_entity_pset = PolicySet::from_str(
            r#"permit(principal is User, action == Action::"Read", resource is Doc) when { context has user && context.user has level };"#,
        )
        .expect("ctx entity policy");
        assert_eq!(
            collect_required_entity_attr_has_tests(&ctx_entity_pset, schema.as_ref()),
            vec!["context.user has level".to_string()]
        );

        let mut summary = sample_summary(Some(DecisionMode::HostStrict), Vec::new());
        summary.required_entity_attr_has_tests = req_tests;

        let err = export_ceiling_with_options(
            std::slice::from_ref(&summary),
            None,
            CeilingExportOptions {
                project_temporal: false,
                allow_single_parent_axioms: false,
                require_partial_store_soundness: true,
            },
        )
        .expect_err("require_partial_store_soundness must reject required entity has tests");
        assert!(matches!(err, Error::InvalidArgs(_)));
        assert!(err.to_string().contains("principal has level"));

        let out = export_ceiling_with_options(&[summary], None, CeilingExportOptions::default())
            .expect("default TypedImageDomain export succeeds with DOMAIN-NOTE");
        assert!(out.contains("DOMAIN-NOTE (TypedImageDomain only)"));
        assert!(out.contains("principal has level"));
        assert!(PolicySet::from_str(&out).is_ok());
    }

    #[tokio::test]
    async fn p0_3_missing_entity_differential_over_approx_on_negated_required_attrs() {
        let schema_src = r#"
            namespace Demo {
                entity User = {
                    is_banned: Bool,
                    level: Long,
                    role: String,
                };
                entity Doc;
                action "Read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                };
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Demo::Action::"Read", resource);
            forbid(principal, action == Demo::Action::"Read", resource)
            when { principal has is_banned && principal.is_banned };
        "#;
        let cfg = AnalysisConfig::default();
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("policy schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("bundle");
        let results = summarize_access(
            &bundle,
            SigmaKind::Cond,
            &AccessSummaryBudget::default(),
            &cfg,
        )
        .await
        .expect("summarize_access succeeds");

        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("cedar schema");
        let orig_pset = PolicySet::from_str(pol_src).expect("orig policy set");
        let schemaless_src = export_ceiling(&results).expect("schemaless ceiling");
        let schema_src_out = export_ceiling_with_schema(&results, &schema).expect("schema ceiling");
        let schemaless_pset = PolicySet::from_str(&schemaless_src).expect("parse schemaless");
        let schema_pset = PolicySet::from_str(&schema_src_out).expect("parse schema");

        for (label, src, pset) in [
            ("schemaless", &schemaless_src, &schemaless_pset),
            ("schema", &schema_src_out, &schema_pset),
        ] {
            assert!(
                Validator::new(schema.clone())
                    .validate(pset, ValidationMode::Strict)
                    .validation_passed(),
                "{label} ceiling must pass strict validation:\n{src}"
            );
            assert!(
                !src.contains("(principal has is_banned) && (!(principal.is_banned))"),
                "{label} ceiling must place has guard inside negation:\n{src}"
            );
        }

        let eval_read = |pset: &PolicySet, principal: &str, entities: &Entities| {
            let p_uid: EntityUid = principal.parse().expect("principal");
            let a_uid: EntityUid = r#"Demo::Action::"Read""#.parse().expect("action");
            let r_uid: EntityUid = r#"Demo::Doc::"d1""#.parse().expect("resource");
            let ctx = Context::from_json_value(serde_json::json!({}), Some((&schema, &a_uid)))
                .expect("ctx");
            let req = Request::new(p_uid, a_uid, r_uid, ctx, Some(&schema)).expect("req");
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
        };

        let empty = Entities::empty();
        assert_eq!(
            eval_read(&orig_pset, r#"Demo::User::"ghost""#, &empty),
            (Decision::Allow, Vec::new())
        );
        assert_eq!(
            eval_read(&schemaless_pset, r#"Demo::User::"ghost""#, &empty),
            (Decision::Allow, Vec::new())
        );
        assert_eq!(
            eval_read(&schema_pset, r#"Demo::User::"ghost""#, &empty),
            (Decision::Allow, Vec::new())
        );

        let present = Entities::from_json_value(
            serde_json::json!([
                {
                    "uid": { "type": "Demo::User", "id": "banned" },
                    "attrs": { "is_banned": true, "level": 10, "role": "banned" },
                    "parents": []
                },
                {
                    "uid": { "type": "Demo::User", "id": "clean" },
                    "attrs": { "is_banned": false, "level": 3, "role": "member" },
                    "parents": []
                },
                {
                    "uid": { "type": "Demo::Doc", "id": "d1" },
                    "attrs": {},
                    "parents": []
                },
            ]),
            Some(&schema),
        )
        .expect("present entities");
        for pset in [&orig_pset, &schemaless_pset, &schema_pset] {
            assert_eq!(
                eval_read(pset, r#"Demo::User::"banned""#, &present),
                (Decision::Deny, Vec::new())
            );
            assert_eq!(
                eval_read(pset, r#"Demo::User::"clean""#, &present),
                (Decision::Allow, Vec::new())
            );
        }

        // Negated comparison, inequality, double negation, De Morgan And/Or, and negated If.
        let cases = [
            (
                "neg_cmp",
                "!(principal.level > 5)",
                Decision::Allow,
                Decision::Deny,
                Decision::Allow,
            ),
            (
                "neq",
                r#"principal.role != "banned""#,
                Decision::Allow,
                Decision::Deny,
                Decision::Allow,
            ),
            (
                "double_neg",
                "!!(principal.is_banned)",
                Decision::Deny,
                Decision::Allow,
                Decision::Deny,
            ),
            (
                "neg_and",
                "!(principal.is_banned && principal.level > 5)",
                Decision::Allow,
                Decision::Deny,
                Decision::Allow,
            ),
            (
                "neg_or",
                "!(principal.is_banned || principal.level > 5)",
                Decision::Allow,
                Decision::Deny,
                Decision::Allow,
            ),
            (
                "neg_if",
                "!(if principal.is_banned then principal.level > 5 else false)",
                Decision::Allow,
                Decision::Deny,
                Decision::Allow,
            ),
        ];
        for (name, expr_str, want_ghost, want_banned, want_clean) in cases {
            let mut summary = sample_summary(
                Some(DecisionMode::HostStrict),
                vec![cube_from(&[(name, "cond")], &[(name, expr_str)])],
            );
            summary.env.action = r#"Demo::Action::"Read""#.to_string();
            for (mode_label, out) in [
                (
                    "schemaless",
                    export_ceiling(std::slice::from_ref(&summary)).expect("schemaless"),
                ),
                (
                    "schema",
                    export_ceiling_with_schema(&[summary], &schema).expect("schema"),
                ),
            ] {
                let pset = PolicySet::from_str(&out).expect("parse case ceiling");
                assert!(
                    Validator::new(schema.clone())
                        .validate(&pset, ValidationMode::Strict)
                        .validation_passed(),
                    "case `{name}` ({mode_label}) must pass strict validation:\n{out}"
                );
                assert_eq!(
                    eval_read(&pset, r#"Demo::User::"ghost""#, &empty),
                    (want_ghost, Vec::new()),
                    "case `{name}` ({mode_label}) ghost:\n{out}"
                );
                assert_eq!(
                    eval_read(&pset, r#"Demo::User::"banned""#, &present),
                    (want_banned, Vec::new()),
                    "case `{name}` ({mode_label}) banned:\n{out}"
                );
                assert_eq!(
                    eval_read(&pset, r#"Demo::User::"clean""#, &present),
                    (want_clean, Vec::new()),
                    "case `{name}` ({mode_label}) clean:\n{out}"
                );
            }
        }
    }
}
