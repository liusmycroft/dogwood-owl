use std::collections::{BTreeMap, BTreeSet, HashSet};

use cedar_policy::{PolicySet, RequestEnv, Validator};
use cedar_policy_core::ast::{
    BinaryOp, EntityReference, EntityType, EntityUID, Expr, ExprKind, Literal,
    Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_core::validator::ValidatorSchema;
use dogwood_symcc::{Error, Result};

use super::static_lattice::{
    collect_lexical_guards, contains_hoisted_context_path, eval_static_bool_in_env,
    filter_strict_valid_env_predicates, is_deterministic_path, policy_matches_env, push_unique,
    resolve_expr_and_guards, single_entity_type, wrap_with_guards,
};

/// 校验 `single_parent_types` 中的每个实体类型名均存在于 Schema 中（对齐 `cedar-owl::validate_config_against_schema`）。
///
/// 若条目未带命名空间前缀但匹配 Schema 中的全限定类型 `Ns::Ty`，在错误信息中提示可用的全限定名；
/// 已存在于 Schema 中的多跳或自递归类型由 [`is_safe_single_parent_relation`] 在格构造期保守拒绝升级为单亲树。
pub(crate) fn validate_single_parent_types(
    vschema: &ValidatorSchema,
    single_parent_types: &[String],
) -> Result<()> {
    if single_parent_types.is_empty() {
        return Ok(());
    }
    let known: BTreeSet<String> = vschema
        .entity_types()
        .map(|ety| ety.name().to_string())
        .collect();
    for ty in single_parent_types {
        if !known.contains(ty) {
            let suffix = format!("::{ty}");
            let qualified: Vec<&str> = known
                .iter()
                .filter(|k| k.ends_with(&suffix))
                .map(String::as_str)
                .collect();
            if !qualified.is_empty() {
                return Err(Error::InvalidArgs(format!(
                    "single_parent_types entry `{ty}` does not match any schema entity type; use a fully qualified name such as {}",
                    qualified.join(", ")
                )));
            }
            return Err(Error::InvalidArgs(format!(
                "single_parent_types entry `{ty}` does not exist in schema"
            )));
        }
    }
    Ok(())
}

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
}

fn build_cross_path_eq_expr(
    path_a: &str,
    guards_a: &[String],
    path_b: &str,
    guards_b: &[String],
) -> String {
    let mut combined_guards = guards_a.to_vec();
    for g in guards_b {
        push_unique(&mut combined_guards, g.clone());
    }
    wrap_with_guards(&format!("{path_a} == {path_b}"), &combined_guards, false)
}

/// 跨整包 `envs` 批量收集并严格核验单亲互斥公理（跳过 `context.providers.*` 与 `context.<leaf_id>`）。
///
/// 将全部环境的目标成员谓词（含主守卫与回退词法守卫）及主守卫跨路径相等谓词合并进单个
/// [`PolicySet`]，整包仅执行一次 `Validator::validate(Strict)`（仅当某条目触发回退词法守卫且
/// 存在跨路径别名对时补做一次批量回退校验），消除 $O(E \cdot (N_{\mathrm{nodes}} + \sum P^2 T^2))$
/// 重复严格校验开销。
pub(crate) fn collect_single_parent_axioms_for_envs(
    vschema: &ValidatorSchema,
    validator: &Validator,
    envs: &[&RequestEnv],
    policies: &[&PolicySet],
    single_parent_types: &[String],
    leaf_ids: &BTreeSet<&str>,
) -> Vec<Vec<String>> {
    if single_parent_types.is_empty() || envs.is_empty() {
        return vec![Vec::new(); envs.len()];
    }

    struct PreparedEntry {
        path_str: String,
        child_ty: String,
        parent_ty: String,
        guards: Vec<String>,
        fallback_guards: Vec<String>,
        primary_targets: Vec<(String, usize)>,
        fallback_targets: Vec<(String, usize)>,
    }

    struct ValidSingleParent {
        path_str: String,
        guards: Vec<String>,
        used_fallback: bool,
        targets: Vec<(String, String)>,
    }

    let mut batch_exprs: Vec<(usize, String)> = Vec::new();
    let mut env_entries: Vec<Vec<PreparedEntry>> = Vec::with_capacity(envs.len());
    let mut primary_eq_slot: BTreeMap<(usize, String, String, String, String), usize> =
        BTreeMap::new();

    for (env_idx, &env) in envs.iter().enumerate() {
        let mut collector = SingleParentCollector::new(vschema, env, single_parent_types, leaf_ids);
        for pset in policies {
            for policy in pset.policies() {
                let core_policy: &CorePolicy = policy.as_ref();
                if policy_matches_env(vschema, env, core_policy) {
                    collector.visit_policy(core_policy);
                }
            }
        }
        let mut prepared = Vec::with_capacity(collector.entries.len());
        let mut by_rel_indices: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
        for entry in collector.entries.into_values() {
            let mut primary_targets = Vec::with_capacity(entry.targets.len());
            for t in &entry.targets {
                let expr =
                    wrap_with_guards(&format!("{} in {t}", entry.path_str), &entry.guards, false);
                let slot = batch_exprs.len();
                batch_exprs.push((env_idx, expr));
                primary_targets.push((t.clone(), slot));
            }
            let mut fallback_targets = Vec::new();
            if entry.fallback_guards.len() > entry.guards.len() {
                fallback_targets.reserve(entry.targets.len());
                for t in &entry.targets {
                    let expr = wrap_with_guards(
                        &format!("{} in {t}", entry.path_str),
                        &entry.fallback_guards,
                        false,
                    );
                    let slot = batch_exprs.len();
                    batch_exprs.push((env_idx, expr));
                    fallback_targets.push((t.clone(), slot));
                }
            }
            let entry_idx = prepared.len();
            by_rel_indices
                .entry((entry.child_ty.clone(), entry.parent_ty.clone()))
                .or_default()
                .push(entry_idx);
            prepared.push(PreparedEntry {
                path_str: entry.path_str,
                child_ty: entry.child_ty,
                parent_ty: entry.parent_ty,
                guards: entry.guards,
                fallback_guards: entry.fallback_guards,
                primary_targets,
                fallback_targets,
            });
        }
        for ((child_ty, parent_ty), idxs) in by_rel_indices {
            for i in 0..idxs.len() {
                for j in (i + 1)..idxs.len() {
                    let a = &prepared[idxs[i]];
                    let b = &prepared[idxs[j]];
                    if a.path_str == b.path_str {
                        continue;
                    }
                    let eq_expr =
                        build_cross_path_eq_expr(&a.path_str, &a.guards, &b.path_str, &b.guards);
                    let slot = batch_exprs.len();
                    batch_exprs.push((env_idx, eq_expr));
                    primary_eq_slot.insert(
                        (
                            env_idx,
                            child_ty.clone(),
                            parent_ty.clone(),
                            a.path_str.clone(),
                            b.path_str.clone(),
                        ),
                        slot,
                    );
                }
            }
        }
        env_entries.push(prepared);
    }

    let batch_refs: Vec<(&RequestEnv, &str)> = batch_exprs
        .iter()
        .map(|(env_idx, expr)| (envs[*env_idx], expr.as_str()))
        .collect();
    let batch_valid = filter_strict_valid_env_predicates(validator, &batch_refs);

    let mut per_env_axioms: Vec<Vec<String>> = vec![Vec::new(); envs.len()];
    let mut per_env_seen: Vec<HashSet<String>> = (0..envs.len()).map(|_| HashSet::new()).collect();
    let mut fallback_eq_batch: Vec<(usize, String)> = Vec::new();
    struct PendingCrossPair {
        env_idx: usize,
        eq_expr: String,
        fallback_slot: Option<usize>,
        primary_slot: Option<usize>,
        a_targets: Vec<(String, String)>,
        b_targets: Vec<(String, String)>,
    }
    let mut pending_cross: Vec<PendingCrossPair> = Vec::new();

    for (env_idx, prepared) in env_entries.into_iter().enumerate() {
        let axioms = &mut per_env_axioms[env_idx];
        let seen = &mut per_env_seen[env_idx];
        let mut sp_by_relation: BTreeMap<(String, String), Vec<ValidSingleParent>> =
            BTreeMap::new();

        for entry in prepared {
            let mut active_guards = entry.guards;
            let mut used_fallback = false;
            let mut valid_targets: Vec<(String, String)> = entry
                .primary_targets
                .into_iter()
                .filter(|(_, slot)| batch_valid[*slot])
                .map(|(t, slot)| (t, batch_exprs[slot].1.clone()))
                .collect();

            if valid_targets.is_empty() && !entry.fallback_targets.is_empty() {
                active_guards = entry.fallback_guards;
                used_fallback = true;
                valid_targets = entry
                    .fallback_targets
                    .into_iter()
                    .filter(|(_, slot)| batch_valid[*slot])
                    .map(|(t, slot)| (t, batch_exprs[slot].1.clone()))
                    .collect();
            }

            if valid_targets.is_empty() {
                continue;
            }

            // 同路径单亲互斥公理：`!((path in T_i) && (path in T_j))`（左右均已通过 Strict 校验）。
            for i in 0..valid_targets.len() {
                for j in (i + 1)..valid_targets.len() {
                    let axiom = format!("!(({}) && ({}))", valid_targets[i].1, valid_targets[j].1);
                    if seen.insert(axiom.clone()) {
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
                    used_fallback,
                    targets: valid_targets,
                });
        }

        // 跨路径别名互斥公理：`!((path_a == path_b) && (path_a in T_i) && (path_b in T_j))`。
        for ((child_ty, parent_ty), group) in sp_by_relation {
            for i in 0..group.len() {
                for j in (i + 1)..group.len() {
                    let a = &group[i];
                    let b = &group[j];
                    if a.path_str == b.path_str {
                        continue;
                    }
                    if !a.used_fallback
                        && !b.used_fallback
                        && let Some(&slot) = primary_eq_slot.get(&(
                            env_idx,
                            child_ty.clone(),
                            parent_ty.clone(),
                            a.path_str.clone(),
                            b.path_str.clone(),
                        ))
                    {
                        pending_cross.push(PendingCrossPair {
                            env_idx,
                            eq_expr: batch_exprs[slot].1.clone(),
                            fallback_slot: None,
                            primary_slot: Some(slot),
                            a_targets: a.targets.clone(),
                            b_targets: b.targets.clone(),
                        });
                    } else {
                        let eq_expr = build_cross_path_eq_expr(
                            &a.path_str,
                            &a.guards,
                            &b.path_str,
                            &b.guards,
                        );
                        let slot = fallback_eq_batch.len();
                        fallback_eq_batch.push((env_idx, eq_expr.clone()));
                        pending_cross.push(PendingCrossPair {
                            env_idx,
                            eq_expr,
                            fallback_slot: Some(slot),
                            primary_slot: None,
                            a_targets: a.targets.clone(),
                            b_targets: b.targets.clone(),
                        });
                    }
                }
            }
        }
    }

    let fallback_valid = if fallback_eq_batch.is_empty() {
        Vec::new()
    } else {
        let fb_refs: Vec<(&RequestEnv, &str)> = fallback_eq_batch
            .iter()
            .map(|(env_idx, expr)| (envs[*env_idx], expr.as_str()))
            .collect();
        filter_strict_valid_env_predicates(validator, &fb_refs)
    };

    for pair in pending_cross {
        let eq_ok = match (pair.primary_slot, pair.fallback_slot) {
            (Some(slot), _) => batch_valid[slot],
            (_, Some(slot)) => fallback_valid[slot],
            (None, None) => false,
        };
        if !eq_ok {
            continue;
        }
        let axioms = &mut per_env_axioms[pair.env_idx];
        let seen = &mut per_env_seen[pair.env_idx];
        for (t_a, expr_a) in &pair.a_targets {
            for (t_b, expr_b) in &pair.b_targets {
                if t_a != t_b {
                    let axiom = format!("!(({}) && ({expr_a}) && ({expr_b}))", pair.eq_expr);
                    if seen.insert(axiom.clone()) {
                        axioms.push(axiom);
                    }
                }
            }
        }
    }

    per_env_axioms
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
    collect_single_parent_axioms_for_envs(
        vschema,
        validator,
        &[env],
        policies,
        single_parent_types,
        leaf_ids,
    )
    .into_iter()
    .next()
    .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use cedar_policy::Schema;

    use super::*;

    #[test]
    fn p1_2_validate_single_parent_types_checks_schema_and_suggests_qualified_names() {
        let schema_src = r#"
            namespace Demo {
                entity Org;
                entity User in [Org];
                entity Doc;
                action "Read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                };
            }
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");
        let vschema: &ValidatorSchema = schema.as_ref();

        assert!(validate_single_parent_types(vschema, &[]).is_ok());
        assert!(validate_single_parent_types(vschema, &["Demo::Org".to_string()]).is_ok());

        let unqual_err = validate_single_parent_types(vschema, &["Org".to_string()])
            .expect_err("unqualified entity type must be rejected");
        assert!(matches!(unqual_err, Error::InvalidArgs(_)));
        assert!(unqual_err.to_string().contains("Demo::Org"));

        let missing_err = validate_single_parent_types(vschema, &["Demo::Ghost".to_string()])
            .expect_err("unknown entity type must be rejected");
        assert!(matches!(missing_err, Error::InvalidArgs(_)));
        assert!(missing_err.to_string().contains("Demo::Ghost"));

        let empty_err = validate_single_parent_types(vschema, &[String::new()])
            .expect_err("empty entity type must be rejected");
        assert!(matches!(empty_err, Error::InvalidArgs(_)));
    }

    #[test]
    fn p2_5_batch_single_parent_axioms_match_per_env_collection() {
        let schema_src = r#"
            namespace Demo {
                entity Org;
                entity User in [Org] = {
                    delegate?: User,
                };
                entity Doc;
                action "Read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                };
                action "Write" appliesTo {
                    principal: [User],
                    resource: [Doc],
                };
            }
        "#;
        let pol_src = r#"
            permit(principal in Demo::Org::"o-1", action == Demo::Action::"Read", resource)
            when { principal has delegate && principal.delegate in Demo::Org::"o-2" };
            forbid(principal in Demo::Org::"o-2", action == Demo::Action::"Read", resource);
            permit(principal in Demo::Org::"o-3", action == Demo::Action::"Write", resource);
            forbid(principal in Demo::Org::"o-4", action == Demo::Action::"Write", resource);
        "#;
        let (schema, _) = Schema::from_cedarschema_str(schema_src).expect("valid schema");
        let pset: PolicySet = pol_src.parse().expect("valid policies");
        let vschema: &ValidatorSchema = schema.as_ref();
        let validator = Validator::new(schema.clone());
        let envs: Vec<RequestEnv> = schema.request_envs().collect();
        let env_refs: Vec<&RequestEnv> = envs.iter().collect();
        let sp = vec!["Demo::Org".to_string()];
        let leaf_ids = BTreeSet::new();

        let batched = collect_single_parent_axioms_for_envs(
            vschema,
            &validator,
            &env_refs,
            &[&pset],
            &sp,
            &leaf_ids,
        );
        assert_eq!(batched.len(), envs.len());
        for (env, batch_axioms) in envs.iter().zip(batched.iter()) {
            let single =
                collect_single_parent_axioms(vschema, &validator, env, &[&pset], &sp, &leaf_ids);
            assert_eq!(batch_axioms, &single);
            assert!(!batch_axioms.is_empty());
        }
    }
}
