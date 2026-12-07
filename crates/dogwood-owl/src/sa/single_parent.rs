use std::collections::{BTreeMap, BTreeSet, HashSet};

use cedar_policy::{PolicySet, RequestEnv, Validator};
use cedar_policy_core::ast::{
    BinaryOp, EntityReference, EntityType, EntityUID, Expr, ExprKind, Literal,
    Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_core::validator::ValidatorSchema;

use super::static_lattice::{
    collect_lexical_guards, contains_hoisted_context_path, eval_static_bool_in_env,
    is_deterministic_path, is_strict_valid_predicate, policy_matches_env, push_unique,
    resolve_expr_and_guards, single_entity_type, wrap_with_guards,
};

pub(crate) fn can_be_strict_descendant(
    schema: &ValidatorSchema,
    desc: &EntityType,
    anc: &EntityType,
) -> bool {
    schema
        .get_entity_type(anc)
        .is_some_and(|v| v.has_descendant_entity_type(desc))
}

pub(crate) fn entity_type_can_be_in(
    schema: &ValidatorSchema,
    child_ty: &EntityType,
    parent_ty: &EntityType,
) -> bool {
    child_ty == parent_ty || can_be_strict_descendant(schema, child_ty, parent_ty)
}

/// 核验 `child_ty -> target_ty` 是否为严格 1-hop、无自递归、零中间类型且显式声明于
/// `single_parent_types` 的安全单亲关系（对齐 `cedar-owl`）。
///
/// `ValidatorSchema` 仅保存传递闭包 `descendants` 而丢弃直接 `memberOfTypes` 边，
/// 任何满足 `child_ty ->+ M ->+ target_ty` 的中间类型 `M` 均无法与旁路直连边区分，
/// 因此要求 `V_{C,T} == {C, T}`、`C != T` 且 `C`、`T` 均无自递归。
pub(crate) fn is_safe_single_parent_relation(
    schema: &ValidatorSchema,
    child_ty: &EntityType,
    target_ty: &EntityType,
    single_parent_types: &[String],
) -> bool {
    let target_name = target_ty.to_string();
    if child_ty == target_ty
        || !single_parent_types.iter().any(|t| t == &target_name)
        || !can_be_strict_descendant(schema, child_ty, target_ty)
        || can_be_strict_descendant(schema, target_ty, target_ty)
        || can_be_strict_descendant(schema, child_ty, child_ty)
    {
        return false;
    }

    !schema.entity_types().any(|ety| {
        let mid = ety.name();
        mid != child_ty
            && mid != target_ty
            && can_be_strict_descendant(schema, child_ty, mid)
            && can_be_strict_descendant(schema, mid, target_ty)
    })
}

fn collect_target_euids<'e>(
    expr: &'e Expr,
    schema: &ValidatorSchema,
    env: &RequestEnv,
    out: &mut Vec<&'e EntityUID>,
) {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::EntityUID(uid)) => out.push(uid),
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                collect_target_euids(elem, schema, env, out);
            }
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => match eval_static_bool_in_env(test_expr, schema, env) {
            Some(true) => collect_target_euids(then_expr, schema, env, out),
            Some(false) => collect_target_euids(else_expr, schema, env, out),
            None => {
                collect_target_euids(then_expr, schema, env, out);
                collect_target_euids(else_expr, schema, env, out);
            }
        },
        _ => {}
    }
}

#[derive(Debug, Default)]
struct SingleParentAxiomEntry {
    path_str: String,
    child_ty: String,
    parent_ty: String,
    guards: Vec<String>,
    fallback_guards: Vec<String>,
    targets: BTreeSet<String>,
}

struct SingleParentCollector<'a> {
    vschema: &'a ValidatorSchema,
    env: &'a RequestEnv,
    single_parent_types: &'a [String],
    leaf_ids: &'a BTreeSet<&'a str>,
    entries: BTreeMap<String, SingleParentAxiomEntry>,
}

impl<'a> SingleParentCollector<'a> {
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
            entries: BTreeMap::new(),
        }
    }

    fn record_target(&mut self, path: &Expr, target: &EntityUID, lexical_guards: &[String]) {
        if contains_hoisted_context_path(path, self.leaf_ids) {
            return;
        }
        let mut guards = Vec::new();
        let Some(path_ty) = resolve_expr_and_guards(path, self.vschema, self.env, &mut guards)
        else {
            return;
        };
        let Some(child_ty) = single_entity_type(&path_ty) else {
            return;
        };
        if !is_safe_single_parent_relation(
            self.vschema,
            child_ty,
            target.entity_type(),
            self.single_parent_types,
        ) {
            return;
        }
        let path_str = path.to_string();
        let parent_ty = target.entity_type().to_string();
        let key = format!("{path_str} in {parent_ty}");
        let entry = self.entries.entry(key).or_default();
        if entry.path_str.is_empty() {
            entry.path_str = path_str;
            entry.child_ty = child_ty.to_string();
            entry.parent_ty = parent_ty;
            entry.guards = guards.clone();
            let mut fallback = guards;
            for g in lexical_guards {
                push_unique(&mut fallback, g.clone());
            }
            entry.fallback_guards = fallback;
        }
        entry.targets.insert(target.to_string());
    }

    fn visit_scope_constraint(&mut self, var: Var, constraint: &PrincipalOrResourceConstraint) {
        if let PrincipalOrResourceConstraint::In(EntityReference::EUID(uid))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(uid)) = constraint
        {
            self.record_target(&Expr::var(var), uid, &[]);
        }
    }

    fn visit_policy(&mut self, policy: &CorePolicy) {
        self.visit_scope_constraint(Var::Principal, policy.principal_constraint().as_inner());
        self.visit_scope_constraint(Var::Resource, policy.resource_constraint().as_inner());
        if let Some(cond) = policy.non_scope_constraints() {
            self.visit_expr(cond, &[]);
        }
    }

    fn visit_expr(&mut self, expr: &Expr, lexical_guards: &[String]) {
        if eval_static_bool_in_env(expr, self.vschema, self.env).is_some() {
            return;
        }
        match expr.expr_kind() {
            ExprKind::If {
                test_expr,
                then_expr,
                else_expr,
            } => match eval_static_bool_in_env(test_expr, self.vschema, self.env) {
                Some(true) => self.visit_expr(then_expr, lexical_guards),
                Some(false) => self.visit_expr(else_expr, lexical_guards),
                None => {
                    self.visit_expr(test_expr, lexical_guards);
                    self.visit_expr(then_expr, lexical_guards);
                    self.visit_expr(else_expr, lexical_guards);
                }
            },
            ExprKind::And { left, right } => {
                self.visit_expr(left, lexical_guards);
                let mut right_guards = lexical_guards.to_vec();
                collect_lexical_guards(
                    left,
                    self.vschema,
                    self.env,
                    self.leaf_ids,
                    &mut right_guards,
                );
                self.visit_expr(right, &right_guards);
            }
            ExprKind::Or { left, right } => {
                if eval_static_bool_in_env(left, self.vschema, self.env) != Some(false) {
                    self.visit_expr(left, lexical_guards);
                }
                if eval_static_bool_in_env(right, self.vschema, self.env) != Some(false) {
                    self.visit_expr(right, lexical_guards);
                }
            }
            ExprKind::BinaryApp {
                op: BinaryOp::In,
                arg1,
                arg2,
            } => {
                if is_deterministic_path(arg1)
                    && !contains_hoisted_context_path(arg1, self.leaf_ids)
                {
                    let mut targets = Vec::new();
                    collect_target_euids(arg2, self.vschema, self.env, &mut targets);
                    for uid in targets {
                        self.record_target(arg1, uid, lexical_guards);
                    }
                }
                self.visit_expr(arg1, lexical_guards);
                self.visit_expr(arg2, lexical_guards);
            }
            ExprKind::BinaryApp { arg1, arg2, .. } => {
                self.visit_expr(arg1, lexical_guards);
                self.visit_expr(arg2, lexical_guards);
            }
            ExprKind::UnaryApp { arg, .. } => self.visit_expr(arg, lexical_guards),
            ExprKind::GetAttr { expr: inner, .. }
            | ExprKind::HasAttr { expr: inner, .. }
            | ExprKind::ExtHasAttr { expr: inner, .. }
            | ExprKind::Like { expr: inner, .. }
            | ExprKind::Is { expr: inner, .. } => self.visit_expr(inner, lexical_guards),
            ExprKind::ExtensionFunctionApp { args, .. } | ExprKind::Set(args) => {
                for arg in args.iter() {
                    self.visit_expr(arg, lexical_guards);
                }
            }
            ExprKind::Record(fields) => {
                for val in fields.values() {
                    self.visit_expr(val, lexical_guards);
                }
            }
            ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
        }
    }

    fn finish_axioms(self, validator: &Validator) -> Vec<String> {
        struct ValidSingleParent {
            path_str: String,
            guards: Vec<String>,
            targets: Vec<(String, String)>,
        }

        let mut axioms = Vec::new();
        let mut seen = HashSet::new();
        let mut sp_by_relation: BTreeMap<(String, String), Vec<ValidSingleParent>> =
            BTreeMap::new();

        for entry in self.entries.into_values() {
            let mut active_guards = entry.guards;
            let mut valid_targets: Vec<(String, String)> = entry
                .targets
                .iter()
                .map(|t| {
                    let expr = wrap_with_guards(
                        &format!("{} in {t}", entry.path_str),
                        &active_guards,
                        false,
                    );
                    (t.clone(), expr)
                })
                .filter(|(_, expr)| is_strict_valid_predicate(validator, self.env, expr))
                .collect();

            if valid_targets.is_empty() && entry.fallback_guards.len() > active_guards.len() {
                active_guards = entry.fallback_guards;
                valid_targets = entry
                    .targets
                    .iter()
                    .map(|t| {
                        let expr = wrap_with_guards(
                            &format!("{} in {t}", entry.path_str),
                            &active_guards,
                            false,
                        );
                        (t.clone(), expr)
                    })
                    .filter(|(_, expr)| is_strict_valid_predicate(validator, self.env, expr))
                    .collect();
            }

            if valid_targets.is_empty() {
                continue;
            }

            // 同路径单亲互斥公理：`!((path in T_i) && (path in T_j))`。
            for i in 0..valid_targets.len() {
                for j in (i + 1)..valid_targets.len() {
                    let axiom = format!("!(({}) && ({}))", valid_targets[i].1, valid_targets[j].1);
                    if seen.insert(axiom.clone())
                        && is_strict_valid_predicate(validator, self.env, &axiom)
                    {
                        axioms.push(axiom);
                    }
                }
            }

            sp_by_relation
                .entry((entry.child_ty, entry.parent_ty))
                .or_default()
                .push(ValidSingleParent {
                    path_str: entry.path_str,
                    guards: active_guards,
                    targets: valid_targets,
                });
        }

        // 跨路径别名互斥公理：`!((path_a == path_b) && (path_a in T_i) && (path_b in T_j))`。
        for group in sp_by_relation.values() {
            for i in 0..group.len() {
                for j in (i + 1)..group.len() {
                    let a = &group[i];
                    let b = &group[j];
                    if a.path_str == b.path_str {
                        continue;
                    }
                    let mut combined_guards = a.guards.clone();
                    for g in &b.guards {
                        push_unique(&mut combined_guards, g.clone());
                    }
                    let eq_expr = wrap_with_guards(
                        &format!("{} == {}", a.path_str, b.path_str),
                        &combined_guards,
                        false,
                    );
                    for (t_a, expr_a) in &a.targets {
                        for (t_b, expr_b) in &b.targets {
                            if t_a != t_b {
                                let axiom = format!("!(({eq_expr}) && ({expr_a}) && ({expr_b}))");
                                if seen.insert(axiom.clone())
                                    && is_strict_valid_predicate(validator, self.env, &axiom)
                                {
                                    axioms.push(axiom);
                                }
                            }
                        }
                    }
                }
            }
        }

        axioms
    }
}

/// 收集当前 `RequestEnv` 下经严格核验的单亲互斥公理（跳过 `context.providers.*` 与 `context.<leaf_id>`）。
pub(crate) fn collect_single_parent_axioms(
    vschema: &ValidatorSchema,
    validator: &Validator,
    env: &RequestEnv,
    policies: &[&PolicySet],
    single_parent_types: &[String],
    leaf_ids: &BTreeSet<&str>,
) -> Vec<String> {
    if single_parent_types.is_empty() {
        return Vec::new();
    }
    let mut collector = SingleParentCollector::new(vschema, env, single_parent_types, leaf_ids);
    for pset in policies {
        for policy in pset.policies() {
            let core_policy: &CorePolicy = policy.as_ref();
            if policy_matches_env(vschema, env, core_policy) {
                collector.visit_policy(core_policy);
            }
        }
    }
    collector.finish_axioms(validator)
}
