use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use cedar_policy::{Effect, Policy, PolicySet, RequestEnv, Schema};
use cedar_policy_core::ast::{
    EntityReference, ExprKind, Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_symcc::{
    Asserts, CompiledPolicy, CompiledPolicySet, CompiledSchema, SymEnv, always_allows_asserts,
    always_denies_asserts, never_errors_asserts, never_matches_asserts,
    op::{Op, Uuf},
    term::{Term, TermPrim, TermVar},
    term_factory,
    term_type::TermType,
};
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, BinderSlot, CmpOp, Condition, ConditionKind, Term as TemporalTerm,
    Type as TemporalType, TypedBinder, WithinSpec,
};
use dogwood_language::{ActionRef, LoweredPolicySet, PolicySchema, ServiceSchema, Validator};
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;

use crate::config::{AnalysisConfig, DecisionMode, EngineMode, Error, RequestEnvSummary, Result};

/// 单条 Cedar 规则的符号编译产物与错误项（落实 M-1）。
#[derive(Debug, Clone)]
pub struct CompiledRule {
    pub policy_id: String,
    pub effect: Effect,
    pub compiled: CompiledPolicy,
    /// 该规则的错误项 $[t_r = \mathsf{Err}]$；永不报错时折叠为 `Term::from(false)`。
    pub error_term: Term,
    /// `error_term` 未静态折叠为 `false` 时为 `true`。
    pub can_error_statically: bool,
}

/// 单个 `RequestEnv` 下的预编译符号产物（落实 M-1、M-2）。
#[derive(Debug, Clone)]
pub struct CompiledEnvBundle {
    env: RequestEnv,
    env_summary: RequestEnvSummary,
    symenv: SymEnv,
    compiled_pset: CompiledPolicySet,
    compiled_rules: Vec<CompiledRule>,
    enforce_terms: Vec<Term>,
    cedar_raw_allow: Term,
    cedar_error_term: Term,
    host_strict_allow: Term,
}

impl CompiledEnvBundle {
    pub fn env(&self) -> &RequestEnv {
        &self.env
    }

    pub fn env_summary(&self) -> &RequestEnvSummary {
        &self.env_summary
    }

    /// 经由单点 `CompiledSchema::sym_env` 构造的共享 `SymEnv`。
    pub fn symenv(&self) -> &SymEnv {
        &self.symenv
    }

    pub fn compiled_pset(&self) -> &CompiledPolicySet {
        &self.compiled_pset
    }

    pub fn compiled_rules(&self) -> &[CompiledRule] {
        &self.compiled_rules
    }

    /// 未短路的实体层级无环与传递性前置约束集合（涵盖纯 `forbid` 集边界）。
    pub fn enforce_terms(&self) -> &[Term] {
        &self.enforce_terms
    }

    /// 原生 Cedar 跳过报错规则的布尔决策项 $C_v$。
    pub fn cedar_raw_allow(&self) -> &Term {
        &self.cedar_raw_allow
    }

    /// 逐规则合成的 Cedar 运行时错误析取项 $\mathrm{Err}_v^{\rm cedar} = \bigvee_r [t_r = \mathsf{Err}]$。
    pub fn cedar_error_term(&self) -> &Term {
        &self.cedar_error_term
    }

    /// 生产网关 fail-closed 决策项 $A_v^{\rm strict,cedar} = C_v \land \neg \mathrm{Err}_v^{\rm cedar}$。
    pub fn host_strict_allow(&self) -> &Term {
        &self.host_strict_allow
    }

    /// 按显式裁决口径返回对应的决策布尔项。
    pub fn decision_term(&self, mode: DecisionMode) -> &Term {
        match mode {
            DecisionMode::HostStrict => &self.host_strict_allow,
            DecisionMode::CedarRaw => &self.cedar_raw_allow,
        }
    }

    /// 组装包含完整 `enforce_terms` 前缀的原始 `Asserts`，供 `check_unsat_raw` 使用。
    pub fn build_query_asserts(&self, extra: impl IntoIterator<Item = Term>) -> Asserts {
        let mut terms = self.enforce_terms.clone();
        terms.extend(extra);
        Arc::new(terms)
    }

    /// 提取指定规则的匹配布尔项 $M_r = [t_r = \mathsf{True}]$（兼容 `permit` 与 `forbid`）。
    pub fn rule_match_term(&self, policy_id: &str) -> Option<Term> {
        let rule = self
            .compiled_rules
            .iter()
            .find(|r| r.policy_id == policy_id)?;
        Some(zero_entity_tags_term(
            &extract_rule_match_term(&rule.compiled),
            &self.symenv,
        ))
    }
}

/// 由源码编译时缓存的上下文，供静态诊断重跑 lowering（如 `ShadowedForbid`）复用。
#[derive(Debug, Clone)]
pub struct SourceCompileContext {
    pub source: String,
    pub service_schema: ServiceSchema,
    pub policy_schema: PolicySchema,
}

/// 时序叶所属规则在 `principal`/`resource` 实体类型轴上的作用域约束（映射 Dogwood `ScopeConstraint`）。
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum LeafScopeConstraint {
    /// 无显式类型收窄（裸 `principal` / `resource`）。
    Any,
    /// `is Ns::T` 或 `is Ns::T in G` 的类型收窄。
    IsType { entity_type: String },
    /// `== Ns::T::"x"`（`membership: false`）或 `in Ns::T::"x"`（`membership: true`）。
    Uid {
        entity_type: String,
        membership: bool,
    },
}

/// 经过 m-1 正窗口检验与时点去序规范化后的可执行时序叶（保留源 Span 与作用域约束 [M-2]）。
#[derive(Debug, Clone)]
pub struct ExecutableTemporalLeaf {
    pub id: String,
    pub content_hash: String,
    pub relativized: bool,
    /// 该 `temporal { ... }` 块主体在 `.dw` 源码中的字节范围，用于将内部节点 Span 变基回源码偏移。
    pub body_span: Range<usize>,
    pub principal: LeafScopeConstraint,
    pub resource: LeafScopeConstraint,
    pub target_actions: Vec<ActionRef>,
    pub condition: Condition,
    pub horizon_secs: u128,
}

/// Dogwood 策略集的统一符号编译与缓存底座（落实 M-1、M-2、m-1）。
#[derive(Debug, Clone)]
pub struct CompiledDogwoodBundle {
    lowered: LoweredPolicySet,
    compiled_schema: CompiledSchema,
    envs: Vec<CompiledEnvBundle>,
    executable_leaves: Vec<ExecutableTemporalLeaf>,
    validation_warnings: Vec<String>,
    engine_mode: EngineMode,
    source_context: Option<SourceCompileContext>,
}

impl CompiledDogwoodBundle {
    /// 解析、lower 并编译 Dogwood 源码为 `CompiledDogwoodBundle`。
    pub fn from_source(
        source: &str,
        service_schema: &ServiceSchema,
        policy_schema: &PolicySchema,
        config: &AnalysisConfig,
    ) -> Result<Self> {
        let lowered = LoweredPolicySet::from_str(source, service_schema, policy_schema)?;
        let mut bundle = Self::compile(lowered, config)?;
        bundle.source_context = Some(SourceCompileContext {
            source: source.to_string(),
            service_schema: service_schema.clone(),
            policy_schema: policy_schema.clone(),
        });
        Ok(bundle)
    }

    /// 从已 lower 的策略集构建符号编译底座。
    ///
    /// 入口强制执行 `Validator::validate` 与时序正窗口检查 [m-1]，单点构建并缓存
    /// `CompiledSchema` 与各环境 `SymEnv` [M-2]，并逐规则合成 `HostStrict` 错误项 [M-1]。
    pub fn compile(lowered: LoweredPolicySet, config: &AnalysisConfig) -> Result<Self> {
        config.validate()?;

        // m-1 门禁 1：强制通过 Dogwood 全量校验，拦截非法字段、类型不匹配、非正窗口与坏策略。
        let validation = Validator::new().validate(&lowered);
        if !validation.validation_passed() {
            let errors = validation
                .validation_errors()
                .map(ToString::to_string)
                .collect();
            return Err(Error::DogwoodValidation { errors });
        }
        let validation_warnings = validation
            .validation_warnings()
            .map(ToString::to_string)
            .collect();

        // m-1 门禁 2：显式核查全部相对化与非相对化时序叶窗口为正且无未展开参数。
        for field in lowered.temporal_fields() {
            validate_temporal_windows(&field.id, &field.condition.condition)?;
        }
        for field in lowered.nonrelativized_temporal_fields() {
            validate_temporal_windows(&field.id, &field.condition.condition)?;
        }

        // m-1 / M-2 规范化：对齐原生 Authorizer（authorize/mod.rs:710），
        // 仅当显式请求 Partitioned 且 partition_keys() 非空时走分区执行树；空键时自动回退 Global。
        let use_partitioned =
            config.engine_mode == EngineMode::Partitioned && !lowered.partition_keys().is_empty();
        let effective_engine_mode = if use_partitioned {
            EngineMode::Partitioned
        } else {
            EngineMode::Global
        };
        let cedar_pset = lowered.as_cedar();
        let executable_leaves = if use_partitioned {
            lowered
                .nonrelativized_temporal_fields()
                .map(|field| {
                    let condition = normalize_unorder_timepoints(&field.condition.condition);
                    let mut normalized_field = field.clone();
                    normalized_field.condition.condition = condition.clone();
                    let content_hash = normalized_field.content_hash();
                    let horizon_secs = compute_horizon_secs(&condition);
                    let (principal, resource) =
                        leaf_scope_constraints_from_cedar(cedar_pset, &field.id);
                    ExecutableTemporalLeaf {
                        id: field.id.clone(),
                        content_hash,
                        relativized: false,
                        body_span: field.condition.span.start..field.condition.span.end,
                        principal,
                        resource,
                        target_actions: field.target_actions.clone(),
                        condition,
                        horizon_secs,
                    }
                })
                .collect()
        } else {
            lowered
                .temporal_fields()
                .map(|field| {
                    let condition = field.condition.condition.clone();
                    let horizon_secs = compute_horizon_secs(&condition);
                    let (principal, resource) =
                        leaf_scope_constraints_from_cedar(cedar_pset, &field.id);
                    ExecutableTemporalLeaf {
                        id: field.id.clone(),
                        content_hash: field.content_hash(),
                        relativized: true,
                        body_span: field.condition.span.start..field.condition.span.end,
                        principal,
                        resource,
                        target_actions: field.target_actions.clone(),
                        condition,
                        horizon_secs,
                    }
                })
                .collect()
        };

        // M-2 单点编译并缓存 CompiledSchema，避免逐环境重复构建 SymEntities。
        let aug_schema = lowered.cedar_schema();
        let compiled_schema = CompiledSchema::new(aug_schema)?;

        let mut req_envs: Vec<RequestEnv> = aug_schema.request_envs().collect();
        req_envs.sort_by_key(|env| RequestEnvSummary::from(env));
        if req_envs.is_empty() {
            return Err(Error::EmptyRequestEnvs);
        }

        let mut sorted_policies: Vec<&Policy> = cedar_pset.policies().collect();
        sorted_policies
            .sort_by(|a, b| AsRef::<str>::as_ref(a.id()).cmp(AsRef::<str>::as_ref(b.id())));

        let mut envs = Vec::with_capacity(req_envs.len());
        for env in req_envs {
            let symenv = compiled_schema.sym_env(&env)?;
            let tag_key_uufs = collect_tag_key_uufs(&symenv);
            let mut tag_memo = BTreeMap::new();
            let compiled_pset = CompiledPolicySet::compile_with_custom_symenv(
                cedar_pset,
                &env,
                aug_schema,
                symenv.clone(),
            )?;

            let mut compiled_rules = Vec::with_capacity(sorted_policies.len());
            let mut cedar_error_term = Term::from(false);
            for policy in &sorted_policies {
                let cp = CompiledPolicy::compile_with_custom_symenv(
                    policy,
                    &env,
                    aug_schema,
                    symenv.clone(),
                )?;
                let raw_error_term = extract_rule_error_term(&cp);
                let error_term = if tag_key_uufs.is_empty() {
                    raw_error_term
                } else {
                    zero_entity_tags_inner(&raw_error_term, &tag_key_uufs, &mut tag_memo)
                };
                let can_error_statically = error_term != Term::from(false);
                cedar_error_term = term_factory::or(cedar_error_term, error_term.clone());
                compiled_rules.push(CompiledRule {
                    policy_id: policy.id().to_string(),
                    effect: policy.effect(),
                    compiled: cp,
                    error_term,
                    can_error_statically,
                });
            }

            let (mut enforce_terms, mut cedar_raw_allow) =
                extract_pset_enforce_and_raw_allow(&compiled_pset);
            if !tag_key_uufs.is_empty() {
                for t in &mut enforce_terms {
                    *t = zero_entity_tags_inner(t, &tag_key_uufs, &mut tag_memo);
                }
                cedar_raw_allow =
                    zero_entity_tags_inner(&cedar_raw_allow, &tag_key_uufs, &mut tag_memo);
            }
            let host_strict_allow = term_factory::and(
                cedar_raw_allow.clone(),
                term_factory::not(cedar_error_term.clone()),
            );

            envs.push(CompiledEnvBundle {
                env_summary: RequestEnvSummary::from(&env),
                env,
                symenv,
                compiled_pset,
                compiled_rules,
                enforce_terms,
                cedar_raw_allow,
                cedar_error_term,
                host_strict_allow,
            });
        }

        Ok(Self {
            lowered,
            compiled_schema,
            envs,
            executable_leaves,
            validation_warnings,
            engine_mode: effective_engine_mode,
            source_context: None,
        })
    }

    pub fn source_context(&self) -> Option<&SourceCompileContext> {
        self.source_context.as_ref()
    }

    /// 检查给定 `RequestEnv` 在事件签名表中是否存在可达决策事件。
    pub fn env_has_decision_sig(&self, env_bundle: &CompiledEnvBundle) -> bool {
        crate::encoder::EventUniverse::build(&[self], env_bundle.env()).has_decision_sig()
    }

    pub fn lowered(&self) -> &LoweredPolicySet {
        &self.lowered
    }

    pub fn augmented_schema(&self) -> &Schema {
        self.compiled_schema.schema()
    }

    pub fn compiled_schema(&self) -> &CompiledSchema {
        &self.compiled_schema
    }

    pub fn envs(&self) -> &[CompiledEnvBundle] {
        &self.envs
    }

    pub fn env_for(&self, env: &RequestEnv) -> Option<&CompiledEnvBundle> {
        self.envs.iter().find(|entry| &entry.env == env)
    }

    pub fn executable_leaves(&self) -> &[ExecutableTemporalLeaf] {
        &self.executable_leaves
    }

    pub fn validation_warnings(&self) -> &[String] {
        &self.validation_warnings
    }

    pub fn engine_mode(&self) -> EngineMode {
        self.engine_mode
    }

    /// 所有可执行时序叶的最大地平线（秒）。
    pub fn max_horizon_secs(&self) -> u128 {
        self.executable_leaves
            .iter()
            .map(|leaf| leaf.horizon_secs)
            .max()
            .unwrap_or(0)
    }

    /// 复用单点缓存的 `CompiledSchema` 获取指定环境的 `SymEnv`（落实 M-2）。
    pub fn sym_env(&self, env: &RequestEnv) -> Result<SymEnv> {
        Ok(self.compiled_schema.sym_env(env)?)
    }

    /// 使用缓存 `SymEnv` 编译任意辅助单规则（供 Phase 4 预编译格节点复用）。
    pub fn compile_policy_in_env(
        &self,
        policy: &Policy,
        env: &RequestEnv,
    ) -> Result<CompiledPolicy> {
        let symenv = self.sym_env(env)?;
        Ok(CompiledPolicy::compile_with_custom_symenv(
            policy,
            env,
            self.compiled_schema.schema(),
            symenv,
        )?)
    }

    /// 使用缓存 `SymEnv` 编译任意辅助策略集（供 Phase 3/4 复用）。
    pub fn compile_pset_in_env(
        &self,
        pset: &PolicySet,
        env: &RequestEnv,
    ) -> Result<CompiledPolicySet> {
        let symenv = self.sym_env(env)?;
        Ok(CompiledPolicySet::compile_with_custom_symenv(
            pset,
            env,
            self.compiled_schema.schema(),
            symenv,
        )?)
    }

    /// 编译辅助单规则并提取其匹配布尔项 $M_r$（供 Phase 4 预编译格节点与静态分解复用）。
    pub fn compile_policy_match_term(&self, policy: &Policy, env: &RequestEnv) -> Result<Term> {
        let symenv = self.sym_env(env)?;
        let cp = CompiledPolicy::compile_with_custom_symenv(
            policy,
            env,
            self.compiled_schema.schema(),
            symenv.clone(),
        )?;
        Ok(zero_entity_tags_term(
            &extract_rule_match_term(&cp),
            &symenv,
        ))
    }

    /// 编译辅助策略集并按指定 `DecisionMode` 提取布尔决策项（落实 M-1）。
    pub fn compile_pset_decision_term(
        &self,
        pset: &PolicySet,
        env: &RequestEnv,
        mode: DecisionMode,
    ) -> Result<Term> {
        let symenv = self.sym_env(env)?;
        let tag_key_uufs = collect_tag_key_uufs(&symenv);
        let mut tag_memo = BTreeMap::new();
        let cpset = CompiledPolicySet::compile_with_custom_symenv(
            pset,
            env,
            self.compiled_schema.schema(),
            symenv.clone(),
        )?;
        let (_, mut raw_allow) = extract_pset_enforce_and_raw_allow(&cpset);
        if !tag_key_uufs.is_empty() {
            raw_allow = zero_entity_tags_inner(&raw_allow, &tag_key_uufs, &mut tag_memo);
        }
        if mode == DecisionMode::CedarRaw {
            return Ok(raw_allow);
        }
        let mut err_term = Term::from(false);
        for policy in pset.policies() {
            let cp = CompiledPolicy::compile_with_custom_symenv(
                policy,
                env,
                self.compiled_schema.schema(),
                symenv.clone(),
            )?;
            let raw_rule_err = extract_rule_error_term(&cp);
            let rule_err = if tag_key_uufs.is_empty() {
                raw_rule_err
            } else {
                zero_entity_tags_inner(&raw_rule_err, &tag_key_uufs, &mut tag_memo)
            };
            err_term = term_factory::or(err_term, rule_err);
        }
        Ok(term_factory::and(raw_allow, term_factory::not(err_term)))
    }
}

/// 收集 `symenv` 中全部 Cedar v4 实体标签键集合 UUF（`tagKeys[Ety]`）。
///
/// 上游 `dogwood_language::EntityRecord` 不含 `tags` 字段，`build_entity` 始终构造零标签
/// `cedar_policy::Entity::new(uid, attrs, parents)`，因此运行时任何 `hasTag` 均恒为 `false`、
/// `getTag` 均恒触发缺标签错误。将 `tagKeys[Ety]` 折叠为空 `Set<String>` 可在全部 `QueryDomain`
/// 中无量词、无 `ReplayMismatch` 地精确匹配原生语义。
fn collect_tag_key_uufs(symenv: &SymEnv) -> BTreeSet<Arc<Uuf>> {
    let mut out = BTreeSet::new();
    for (ety, sym_data) in symenv.entities.iter() {
        let Some(tags) = &sym_data.tags else {
            continue;
        };
        let dummy_ent = Term::Var(TermVar {
            id: SmolStr::new_static("__dw_tag_keys_probe"),
            ty: TermType::Entity { ety: ety.clone() },
        });
        if let Term::App {
            op: Op::Uuf(uuf), ..
        } = term_factory::app(tags.keys.clone(), dummy_ent)
        {
            out.insert(uuf);
        }
    }
    out
}

fn zero_entity_tags_term(term: &Term, symenv: &SymEnv) -> Term {
    let tag_key_uufs = collect_tag_key_uufs(symenv);
    if tag_key_uufs.is_empty() {
        return term.clone();
    }
    let mut memo = BTreeMap::new();
    zero_entity_tags_inner(term, &tag_key_uufs, &mut memo)
}

fn zero_entity_tags_inner(
    term: &Term,
    tag_key_uufs: &BTreeSet<Arc<Uuf>>,
    memo: &mut BTreeMap<Term, Term>,
) -> Term {
    if let Some(hit) = memo.get(term) {
        return hit.clone();
    }
    let rewritten = match term {
        Term::Prim(_) | Term::Var(_) | Term::None(_) => term.clone(),
        Term::Some(inner) => {
            term_factory::some_of(zero_entity_tags_inner(inner, tag_key_uufs, memo))
        }
        Term::Set { elts, elts_ty } => term_factory::set_of(
            elts.iter()
                .map(|e| zero_entity_tags_inner(e, tag_key_uufs, memo)),
            elts_ty.clone(),
        ),
        Term::Record(rec) => Term::Record(Arc::new(
            rec.iter()
                .map(|(k, v)| (k.clone(), zero_entity_tags_inner(v, tag_key_uufs, memo)))
                .collect(),
        )),
        Term::App { op, args, ret_ty } => {
            if let Op::Uuf(uuf) = op
                && tag_key_uufs.contains(uuf)
            {
                term_factory::set_of(std::iter::empty(), TermType::String)
            } else {
                let new_args: Vec<Term> = args
                    .iter()
                    .map(|a| zero_entity_tags_inner(a, tag_key_uufs, memo))
                    .collect();
                match (op, new_args.as_slice()) {
                    (Op::SetMember, [k, s]) => term_factory::set_member(k.clone(), s.clone()),
                    (Op::SetSubset, [sub, sup]) => {
                        term_factory::set_subset(sub.clone(), sup.clone())
                    }
                    (Op::SetInter, [a, b]) => term_factory::set_inter(a.clone(), b.clone()),
                    (Op::Not, [a]) => term_factory::not(a.clone()),
                    (Op::And, [a, b]) => term_factory::and(a.clone(), b.clone()),
                    (Op::Or, [a, b]) => term_factory::or(a.clone(), b.clone()),
                    (Op::Ite, [c, t, e]) => term_factory::ite(c.clone(), t.clone(), e.clone()),
                    (Op::Eq, [a, b]) => term_factory::eq(a.clone(), b.clone()),
                    (Op::OptionGet, [a]) => term_factory::option_get(a.clone()),
                    (Op::RecordGet(attr), [a]) => term_factory::record_get(a.clone(), attr),
                    _ => Term::App {
                        op: op.clone(),
                        args: Arc::new(new_args),
                        ret_ty: ret_ty.clone(),
                    },
                }
            }
        }
    };
    memo.insert(term.clone(), rewritten.clone());
    rewritten
}

/// 从单条 `CompiledPolicy` 提取匹配项 $[t_r = \mathsf{True}]$（兼容 `permit` 与 `forbid`）。
pub(crate) fn extract_rule_match_term(cp: &CompiledPolicy) -> Term {
    let asserts = never_matches_asserts(cp);
    let slice = asserts.asserts().as_slice();
    if is_constant_false_asserts(slice) {
        Term::from(false)
    } else {
        slice.last().cloned().unwrap_or_else(|| Term::from(false))
    }
}

/// 从单条 `CompiledPolicy` 提取错误项 $[t_r = \mathsf{Err}]$（落实 M-1）。
fn extract_rule_error_term(cp: &CompiledPolicy) -> Term {
    let asserts = never_errors_asserts(cp);
    let slice = asserts.asserts().as_slice();
    if is_constant_false_asserts(slice) {
        Term::from(false)
    } else {
        slice.last().cloned().unwrap_or_else(|| Term::from(false))
    }
}

/// 从 `CompiledPolicySet` 提取完整未短路的 `enforce` 前缀与 `CedarRaw` 布尔项 $C_v$（落实 M-1）。
fn extract_pset_enforce_and_raw_allow(cpset: &CompiledPolicySet) -> (Vec<Term>, Term) {
    let denies = always_denies_asserts(cpset);
    let deny_slice = denies.asserts().as_slice();
    if is_constant_false_asserts(deny_slice) {
        // 纯 forbid 集或恒假集使 always_denies_asserts 折叠为 [Bool(false)] 并丢弃 enforce；
        // 此时 always_allows_asserts 末项为 not(false)=true，绝不短路，保留全集 enforce。
        let allows = always_allows_asserts(cpset);
        let allow_slice = allows.asserts().as_slice();
        let enforce = allow_slice[..allow_slice.len().saturating_sub(1)].to_vec();
        (enforce, Term::from(false))
    } else {
        let raw_allow = deny_slice
            .last()
            .cloned()
            .unwrap_or_else(|| Term::from(false));
        let enforce = deny_slice[..deny_slice.len().saturating_sub(1)].to_vec();
        (enforce, raw_allow)
    }
}

fn is_constant_false_asserts(slice: &[Term]) -> bool {
    slice.len() == 1 && matches!(slice[0], Term::Prim(TermPrim::Bool(false)))
}

/// 递归核查时序条件中的全部窗口为正且无溢出，同时拦截未展开宏节点（落实 m-1）。
pub fn validate_temporal_windows(leaf_id: &str, cond: &Condition) -> Result<()> {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            validate_temporal_windows(leaf_id, left)?;
            validate_temporal_windows(leaf_id, right)
        }
        ConditionKind::Not { inner } | ConditionKind::Exists { body: inner, .. } => {
            validate_temporal_windows(leaf_id, inner)
        }
        ConditionKind::Formerly { within, body } | ConditionKind::Previous { within, body } => {
            validate_within_spec(leaf_id, within)?;
            validate_temporal_windows(leaf_id, body)
        }
        ConditionKind::Since {
            left,
            within,
            right,
        } => {
            validate_within_spec(leaf_id, within)?;
            validate_temporal_windows(leaf_id, left)?;
            validate_temporal_windows(leaf_id, right)
        }
        ConditionKind::Comparison { left, right, .. } => {
            validate_term_windows(leaf_id, left)?;
            validate_term_windows(leaf_id, right)
        }
        ConditionKind::Predicate(pred) => {
            for arg in &pred.args {
                validate_term_windows(leaf_id, &arg.value)?;
            }
            Ok(())
        }
        ConditionKind::Tp { .. } => Ok(()),
        ConditionKind::Call(_) | ConditionKind::SigilRef { .. } | ConditionKind::Refine { .. } => {
            Err(Error::DogwoodFrontend(format!(
                "时序叶 `{leaf_id}` 含未展开的前端瞬态节点"
            )))
        }
    }
}

fn validate_within_spec(leaf_id: &str, within: &WithinSpec) -> Result<()> {
    match within {
        WithinSpec::ParamRef(p) => Err(Error::InvalidTemporalWindow {
            leaf_id: leaf_id.to_string(),
            detail: format!("窗口参数 ?{p} 未展开"),
        }),
        WithinSpec::Concrete(interval) => {
            if interval.amount <= 0 {
                return Err(Error::InvalidTemporalWindow {
                    leaf_id: leaf_id.to_string(),
                    detail: format!("窗口 `{}` 必须为正整数", interval.render()),
                });
            }
            if interval.checked_seconds().is_none() {
                return Err(Error::InvalidTemporalWindow {
                    leaf_id: leaf_id.to_string(),
                    detail: format!("窗口 `{}` 换算秒数溢出 i64", interval.render()),
                });
            }
            Ok(())
        }
    }
}

fn validate_term_windows(leaf_id: &str, term: &TemporalTerm) -> Result<()> {
    match term {
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                validate_temporal_windows(leaf_id, body)
            }
            AggExprKind::Call(_) => Err(Error::DogwoodFrontend(format!(
                "时序叶 `{leaf_id}` 的聚合表达式含未展开的 Call"
            ))),
        },
        TemporalTerm::Arith { left, right, .. } => {
            validate_term_windows(leaf_id, left)?;
            validate_term_windows(leaf_id, right)
        }
        TemporalTerm::Array(elems) => {
            for elem in elems {
                validate_term_windows(leaf_id, elem)?;
            }
            Ok(())
        }
        TemporalTerm::ParamRef(p) | TemporalTerm::BinderRef(p) => Err(Error::DogwoodFrontend(
            format!("时序叶 `{leaf_id}` 含未展开宏占位符 `{p}`"),
        )),
        _ => Ok(()),
    }
}

/// 等价复刻 Dogwood 内部 `unorder_timepoints` 规范化 pass（落实 m-1）。
///
/// 将涉及 `Timepoint` 绑定变量的序比较（`<`/`<=`/`>`/`>=`）或算术操作数替换为永假 `0 == 1`，
/// 保持 `==`/`!=` 等值比较与内层同名 `Long` 遮蔽行为不变。
pub fn normalize_unorder_timepoints(cond: &Condition) -> Condition {
    let mut scope = Vec::new();
    rewrite_unorder(cond, &mut scope)
}

type BinderScope = Vec<(String, bool)>;

fn binder_entry(binder: &TypedBinder) -> (String, bool) {
    let name = match &binder.slot {
        BinderSlot::Name(n) => n.clone(),
        _ => String::new(),
    };
    (name, binder.ty == TemporalType::Timepoint)
}

fn is_timepoint_in_scope(scope: &BinderScope, name: &str) -> bool {
    scope
        .iter()
        .rev()
        .find(|(n, _)| n == name)
        .is_some_and(|(_, is_tp)| *is_tp)
}

fn is_timepoint_var(term: &TemporalTerm, scope: &BinderScope) -> bool {
    matches!(term, TemporalTerm::Var(name) if is_timepoint_in_scope(scope, name))
}

fn computes_with_timepoint(term: &TemporalTerm, scope: &BinderScope) -> bool {
    match term {
        TemporalTerm::Arith { left, right, .. } => {
            is_timepoint_var(left, scope)
                || is_timepoint_var(right, scope)
                || computes_with_timepoint(left, scope)
                || computes_with_timepoint(right, scope)
        }
        _ => false,
    }
}

fn scope_from_core(c: &PrincipalOrResourceConstraint) -> LeafScopeConstraint {
    match c {
        PrincipalOrResourceConstraint::Any => LeafScopeConstraint::Any,
        PrincipalOrResourceConstraint::Is(ty) | PrincipalOrResourceConstraint::IsIn(ty, _) => {
            LeafScopeConstraint::IsType {
                entity_type: ty.to_string(),
            }
        }
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(uid)) => LeafScopeConstraint::Uid {
            entity_type: uid.entity_type().to_string(),
            membership: false,
        },
        PrincipalOrResourceConstraint::In(EntityReference::EUID(uid)) => LeafScopeConstraint::Uid {
            entity_type: uid.entity_type().to_string(),
            membership: true,
        },
        PrincipalOrResourceConstraint::Eq(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::In(EntityReference::Slot(_)) => LeafScopeConstraint::Any,
    }
}

fn leaf_scope_constraints_from_cedar(
    pset: &PolicySet,
    leaf_id: &str,
) -> (LeafScopeConstraint, LeafScopeConstraint) {
    for policy in pset.policies() {
        let core: &CorePolicy = policy.as_ref();
        let references_leaf = core.non_scope_constraints().is_some_and(|expr| {
            expr.subexpressions().any(|sub| {
                matches!(
                    sub.expr_kind(),
                    ExprKind::GetAttr { expr: base, attr }
                        if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                            && attr.as_str() == leaf_id
                )
            })
        });
        if references_leaf {
            return (
                scope_from_core(core.principal_constraint().as_inner()),
                scope_from_core(core.resource_constraint().as_inner()),
            );
        }
    }
    (LeafScopeConstraint::Any, LeafScopeConstraint::Any)
}

fn constant_false_condition(orig: &Condition) -> Condition {
    Condition {
        span: orig.span,
        kind: ConditionKind::Comparison {
            op: CmpOp::Eq,
            left: TemporalTerm::Integer(0),
            right: TemporalTerm::Integer(1),
        },
    }
}

fn rewrite_unorder(cond: &Condition, scope: &mut BinderScope) -> Condition {
    let kind = match &cond.kind {
        ConditionKind::And { left, right } => ConditionKind::And {
            left: Box::new(rewrite_unorder(left, scope)),
            right: Box::new(rewrite_unorder(right, scope)),
        },
        ConditionKind::Or { left, right } => ConditionKind::Or {
            left: Box::new(rewrite_unorder(left, scope)),
            right: Box::new(rewrite_unorder(right, scope)),
        },
        ConditionKind::Not { inner } => ConditionKind::Not {
            inner: Box::new(rewrite_unorder(inner, scope)),
        },
        ConditionKind::Formerly { within, body } => ConditionKind::Formerly {
            within: within.clone(),
            body: Box::new(rewrite_unorder(body, scope)),
        },
        ConditionKind::Previous { within, body } => ConditionKind::Previous {
            within: within.clone(),
            body: Box::new(rewrite_unorder(body, scope)),
        },
        ConditionKind::Since {
            left,
            within,
            right,
        } => ConditionKind::Since {
            left: Box::new(rewrite_unorder(left, scope)),
            within: within.clone(),
            right: Box::new(rewrite_unorder(right, scope)),
        },
        ConditionKind::Exists { var, body } => {
            scope.push(binder_entry(var));
            let body = Box::new(rewrite_unorder(body, scope));
            scope.pop();
            ConditionKind::Exists {
                var: var.clone(),
                body,
            }
        }
        ConditionKind::Comparison { op, left, right } => {
            let left = rewrite_unorder_term(left, scope);
            let right = rewrite_unorder_term(right, scope);
            let orders = matches!(op, CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge);
            let computes =
                computes_with_timepoint(&left, scope) || computes_with_timepoint(&right, scope);
            if computes
                || (orders && (is_timepoint_var(&left, scope) || is_timepoint_var(&right, scope)))
            {
                return constant_false_condition(cond);
            }
            ConditionKind::Comparison {
                op: *op,
                left,
                right,
            }
        }
        other => other.clone(),
    };
    Condition {
        span: cond.span,
        kind,
    }
}

fn rewrite_unorder_term(term: &TemporalTerm, scope: &mut BinderScope) -> TemporalTerm {
    match term {
        TemporalTerm::Agg(agg) => TemporalTerm::Agg(Box::new(rewrite_unorder_agg(agg, scope))),
        TemporalTerm::Arith { op, left, right } => TemporalTerm::Arith {
            op: *op,
            left: Box::new(rewrite_unorder_term(left, scope)),
            right: Box::new(rewrite_unorder_term(right, scope)),
        },
        other => other.clone(),
    }
}

fn rewrite_unorder_agg(agg: &AggExpr, scope: &mut BinderScope) -> AggExpr {
    let kind = match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            let depth = scope.len();
            scope.extend(for_vars.iter().map(binder_entry));
            let body = Box::new(rewrite_unorder(body, scope));
            scope.truncate(depth);
            AggExprKind::Count {
                for_vars: for_vars.clone(),
                body,
            }
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            let depth = scope.len();
            scope.extend(for_vars.iter().map(binder_entry));
            let body = Box::new(rewrite_unorder(body, scope));
            scope.truncate(depth);
            AggExprKind::Sum {
                bound_var: bound_var.clone(),
                for_vars: for_vars.clone(),
                body,
            }
        }
        AggExprKind::Call(call) => AggExprKind::Call(call.clone()),
    };
    AggExpr {
        span: agg.span,
        kind,
    }
}

/// 按数学规范 §2.2 计算执行树地平线 $h(\phi)$（精确 `u128` 数学整数秒数）。
pub fn compute_horizon_secs(cond: &Condition) -> u128 {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            compute_horizon_secs(left).max(compute_horizon_secs(right))
        }
        ConditionKind::Not { inner } | ConditionKind::Exists { body: inner, .. } => {
            compute_horizon_secs(inner)
        }
        ConditionKind::Formerly { within, body } | ConditionKind::Previous { within, body } => {
            within_secs(within).saturating_add(compute_horizon_secs(body))
        }
        ConditionKind::Since {
            left,
            within,
            right,
        } => within_secs(within)
            .saturating_add(compute_horizon_secs(left).max(compute_horizon_secs(right))),
        ConditionKind::Comparison { left, right, .. } => {
            term_horizon_secs(left).max(term_horizon_secs(right))
        }
        ConditionKind::Predicate(_)
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. }
        | ConditionKind::Refine { .. } => 0,
    }
}

fn within_secs(within: &WithinSpec) -> u128 {
    match within {
        WithinSpec::Concrete(interval) => {
            let secs = interval.seconds();
            if secs <= 0 {
                0
            } else if secs == i64::MAX {
                // 数学规范 §2.2：i64::MAX 窗口的正向有效覆盖 reach 为 2^64 - 1。
                u64::MAX as u128
            } else {
                secs as u128
            }
        }
        WithinSpec::ParamRef(_) => 0,
    }
}

fn term_horizon_secs(term: &TemporalTerm) -> u128 {
    match term {
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                compute_horizon_secs(body)
            }
            AggExprKind::Call(_) => 0,
        },
        TemporalTerm::Arith { left, right, .. } => {
            term_horizon_secs(left).max(term_horizon_secs(right))
        }
        TemporalTerm::Array(elems) => elems.iter().map(term_horizon_secs).max().unwrap_or(0),
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use cedar_policy_symcc::CedarSymCompiler;
    use dogwood_language::temporal_ast::{Interval, TimeUnit};

    use super::*;
    use crate::solver::{Cvc5ProcessConfig, resolve_cvc5_path};

    const DEMO_ACTION_SCHEMA: &str = r#"
        namespace Demo {
            entity Group;
            entity Agent in [Group] = {
                trust_level: Long,
            };
            entity Account;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: {
                    input: {
                        amount: Long,
                    },
                },
            };
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: {
                    input: {
                        amount: Long,
                    },
                },
            };
        }
    "#;

    fn demo_schemas() -> (ServiceSchema, PolicySchema) {
        let service = ServiceSchema::defaults();
        let policy = PolicySchema::from_cedarschema_str(DEMO_ACTION_SCHEMA)
            .expect("demo action schema 解析成功");
        (service, policy)
    }

    /// Foundation 测试 (a)：验证 dogwood-language 与 cedar-policy-symcc 0.8.0 同进程内存类型直连编译。
    #[test]
    fn foundation_in_process_zero_copy_compile_temporal_policy() {
        let (service, policy_schema) = demo_schemas();
        let src = r#"
            permit(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                context.input.amount <= 1000
                && temporal {
                    formerly within 10m Demo::Action::"Approve"::request{
                        input.amount: context.input.amount
                    }
                }
            };
        "#;

        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(src, &service, &policy_schema, &cfg)
            .expect("带时序子句的合法 Dogwood 策略应零拷贝编译成功");

        assert_eq!(
            bundle.envs().len(),
            2,
            "Demo schema 含 Approve 与 Transfer 两个 RequestEnv"
        );
        assert_eq!(bundle.executable_leaves().len(), 1);
        assert_eq!(bundle.max_horizon_secs(), 600);
        assert!(bundle.executable_leaves()[0].relativized);

        // 验证增强后的 Cedar Schema 中已提升时序布尔叶，并直接被 symcc 0.8.0 编译。
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("存在 Transfer RequestEnv");
        assert_eq!(transfer_env.compiled_rules().len(), 1);
        assert_eq!(
            transfer_env.cedar_error_term(),
            &Term::from(false),
            "无溢出策略的 Cedar 错误项应折叠为 false"
        );
        assert_eq!(
            transfer_env.host_strict_allow(),
            transfer_env.cedar_raw_allow(),
            "无错策略下 HostStrict 与 CedarRaw 决策项一致"
        );
    }

    /// Foundation 测试 (b)：验证 M-2 单点 CompiledSchema::sym_env 复用与 compile_with_custom_symenv。
    #[test]
    fn foundation_m2_compiled_schema_symenv_reuse_across_envs() {
        let (service, policy_schema) = demo_schemas();
        let src = r#"
            permit(
                principal is Demo::Agent,
                action in [Demo::Action::"Approve", Demo::Action::"Transfer"],
                resource is Demo::Account
            ) when {
                principal in Demo::Group::"ops"
                && context.input.amount > 0
            };
        "#;

        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(src, &service, &policy_schema, &cfg)
            .expect("多环境策略编译成功");

        assert_eq!(bundle.envs().len(), 2);

        for env_bundle in bundle.envs() {
            // 再次通过同一个缓存 CompiledSchema 生成 SymEnv，结果必须完全一致。
            let cached_symenv = bundle
                .sym_env(env_bundle.env())
                .expect("CompiledSchema::sym_env 应成功复用");
            assert_eq!(env_bundle.symenv(), &cached_symenv);

            // 验证 compile_with_custom_symenv 既可用于整集也可用于单规则。
            let recompiled_pset = bundle
                .compile_pset_in_env(bundle.lowered().as_cedar(), env_bundle.env())
                .expect("compile_pset_in_env 复用缓存编译成功");
            assert_eq!(
                always_denies_asserts(&recompiled_pset).asserts(),
                always_denies_asserts(env_bundle.compiled_pset()).asserts()
            );

            let first_policy = bundle
                .lowered()
                .as_cedar()
                .policies()
                .next()
                .expect("至少含一条策略");
            let recompiled_rule = bundle
                .compile_policy_in_env(first_policy, env_bundle.env())
                .expect("compile_policy_in_env 复用缓存编译成功");
            assert_eq!(
                never_errors_asserts(&recompiled_rule).asserts(),
                never_errors_asserts(&env_bundle.compiled_rules()[0].compiled).asserts()
            );
        }
    }

    /// Foundation 测试 (c)：验证 M-1 HostStrict 单规则错误项合成（无错规则 vs 溢出报错规则 + 纯 forbid 集边界）。
    #[tokio::test]
    async fn foundation_m1_host_strict_error_term_and_pure_forbid_boundary() {
        let (service, policy_schema) = demo_schemas();
        let cfg = AnalysisConfig::default();

        // 场景 1：包含可能算术溢出的 forbid 规则 + 常规 permit 规则。
        // 当 context.input.amount == i64::MAX 时，forbid 溢出报错：
        // CedarRaw 跳过报错的 forbid 判 Allow，HostStrict 因 Err_v == true 判 Deny。
        let overflow_src = r#"
            permit(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                context.input.amount > 0
            };
            forbid(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                context.input.amount + 1 > 100
            };
        "#;
        let overflow_bundle =
            CompiledDogwoodBundle::from_source(overflow_src, &service, &policy_schema, &cfg)
                .expect("含溢出规则的策略集编译成功");
        let transfer = overflow_bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("存在 Transfer 环境");

        assert_eq!(transfer.compiled_rules().len(), 2);
        let permit_rule = transfer
            .compiled_rules()
            .iter()
            .find(|r| r.effect == Effect::Permit)
            .expect("存在 permit 规则");
        let forbid_rule = transfer
            .compiled_rules()
            .iter()
            .find(|r| r.effect == Effect::Forbid)
            .expect("存在 forbid 规则");

        assert!(
            !permit_rule.can_error_statically,
            "简单比较 permit 规则不应静态报错"
        );
        assert!(
            forbid_rule.can_error_statically,
            "含 Long 加法的 forbid 规则必须提取出非假错误项"
        );
        assert_ne!(transfer.cedar_error_term(), &Term::from(false));
        assert_ne!(
            transfer.decision_term(DecisionMode::HostStrict),
            transfer.decision_term(DecisionMode::CedarRaw),
            "HostStrict 与 CedarRaw 决策项在含溢出规则时必须区分"
        );

        // 若本机已安装 cvc5，进一步用真实求解器证明 CedarRaw 与 HostStrict 在该策略上存在差异。
        if resolve_cvc5_path(None).is_ok() {
            let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&cfg).expect("解析 cvc5");
            let solver = proc_cfg.spawn_local_solver().expect("启动 cvc5");
            let mut compiler = CedarSymCompiler::new(solver).expect("初始化 CedarSymCompiler");

            // 检查 CedarRaw && !HostStrict 是否可满足（应 SAT，故 check_unsat_raw == false）。
            let divergence = term_factory::and(
                transfer.cedar_raw_allow().clone(),
                term_factory::not(transfer.host_strict_allow().clone()),
            );
            let asserts = transfer.build_query_asserts(std::iter::once(divergence));
            let is_unsat = compiler
                .check_unsat_raw(asserts, transfer.symenv())
                .await
                .expect("cvc5 求解成功");
            assert!(
                !is_unsat,
                "当 amount == i64::MAX 时 CedarRaw 允许而 HostStrict 拒绝，差异公式必须 SAT"
            );

            // 检查 HostStrict => CedarRaw 是否恒成立（HostStrict && !CedarRaw 必须 UNSAT）。
            let strict_implies_raw_violation = term_factory::and(
                transfer.host_strict_allow().clone(),
                term_factory::not(transfer.cedar_raw_allow().clone()),
            );
            let asserts2 =
                transfer.build_query_asserts(std::iter::once(strict_implies_raw_violation));
            let is_unsat2 = compiler
                .check_unsat_raw(asserts2, transfer.symenv())
                .await
                .expect("cvc5 求解成功");
            assert!(is_unsat2, "HostStrict 必须严格蕴含 CedarRaw");

            compiler
                .solver_mut()
                .clean_up()
                .await
                .expect("清理 cvc5 进程");
        }

        // 场景 2：纯 forbid 集边界（always_denies_asserts 会折叠为 [Bool(false)]）。
        let pure_forbid_src = r#"
            forbid(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                principal in Demo::Group::"blocked"
                && context.input.amount + 1 < 0
            };
        "#;
        let forbid_bundle =
            CompiledDogwoodBundle::from_source(pure_forbid_src, &service, &policy_schema, &cfg)
                .expect("纯 forbid 集编译成功");
        let forbid_env = forbid_bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("存在 Transfer 环境");

        // 确认底层 always_denies_asserts 确实触发了常量短路。
        assert!(is_constant_false_asserts(
            always_denies_asserts(forbid_env.compiled_pset())
                .asserts()
                .as_slice()
        ));
        // 但 CompiledEnvBundle 通过未短路的 always_allows_asserts 保留了非空 enforce 层级约束与错误项。
        assert_eq!(forbid_env.cedar_raw_allow(), &Term::from(false));
        assert!(
            !forbid_env.enforce_terms().is_empty(),
            "纯 forbid 集仍须完整保留实体无环与传递性 enforce 约束"
        );
        assert_ne!(
            forbid_env.cedar_error_term(),
            &Term::from(false),
            "纯 forbid 集中的算术溢出错误项不得丢失"
        );
    }

    /// Foundation 测试 (d)：验证 m-1 非法策略、负窗口拦截以及 Partitioned 模式时点去序规范化。
    #[test]
    fn foundation_m1_validation_negative_window_and_timepoint_unorder() {
        let (service, policy_schema) = demo_schemas();
        let cfg = AnalysisConfig::default();

        // 1. 负窗口策略在 Bundle 入口被准确拦截。
        let neg_window_src = r#"
            permit(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                temporal {
                    formerly within -5s Demo::Action::"Approve"::request{}
                }
            };
        "#;
        let err_neg =
            CompiledDogwoodBundle::from_source(neg_window_src, &service, &policy_schema, &cfg)
                .expect_err("负窗口策略必须在入口被拒绝");
        assert!(
            matches!(
                err_neg,
                Error::DogwoodValidation { .. }
                    | Error::InvalidTemporalWindow { .. }
                    | Error::DogwoodFrontend(_)
            ),
            "预期校验或窗口错误，实际得到: {err_neg:?}"
        );

        // 2. 零窗口策略在 Bundle 入口被准确拦截。
        let zero_window_src = r#"
            permit(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                temporal {
                    formerly within 0s Demo::Action::"Approve"::request{}
                }
            };
        "#;
        let err_zero =
            CompiledDogwoodBundle::from_source(zero_window_src, &service, &policy_schema, &cfg)
                .expect_err("零窗口策略必须在入口被拒绝");
        assert!(
            matches!(
                err_zero,
                Error::DogwoodValidation { .. } | Error::InvalidTemporalWindow { .. }
            ),
            "预期校验或窗口错误，实际得到: {err_zero:?}"
        );

        // 3. 引用不存在字段的非法策略在 Bundle 入口即返回 DogwoodValidation，绝不进入 symcc。
        let invalid_attr_src = r#"
            permit(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource is Demo::Account
            ) when {
                principal.nonexistent_attr == "bad"
            };
        "#;
        let err_attr =
            CompiledDogwoodBundle::from_source(invalid_attr_src, &service, &policy_schema, &cfg)
                .expect_err("引用未声明属性的策略必须在入口被拦截");
        assert!(
            matches!(err_attr, Error::DogwoodValidation { .. }),
            "预期 Error::DogwoodValidation，实际得到: {err_attr:?}"
        );

        // 4. 直接调用 validate_temporal_windows 拦截手工构造的负窗口 AST。
        let bad_ast = Condition {
            span: dogwood_language::dummy_span(),
            kind: ConditionKind::Formerly {
                within: WithinSpec::Concrete(Interval {
                    amount: -10,
                    unit: TimeUnit::Seconds,
                }),
                body: Box::new(Condition {
                    span: dogwood_language::dummy_span(),
                    kind: ConditionKind::Tp {
                        var: BinderSlot::Name("t".into()),
                    },
                }),
            },
        };
        let win_err = validate_temporal_windows("__temporal_0", &bad_ast)
            .expect_err("直接构造的负窗口 AST 必须返回 InvalidTemporalWindow");
        assert!(matches!(win_err, Error::InvalidTemporalWindow { .. }));

        // 5. 验证 normalize_unorder_timepoints 将 Timepoint 序比较重写为永假 0 == 1，同时保留等值比较。
        let ordering_ast = Condition {
            span: dogwood_language::dummy_span(),
            kind: ConditionKind::Exists {
                var: TypedBinder {
                    slot: BinderSlot::Name("t1".into()),
                    ty: TemporalType::Timepoint,
                },
                body: Box::new(Condition {
                    span: dogwood_language::dummy_span(),
                    kind: ConditionKind::Exists {
                        var: TypedBinder {
                            slot: BinderSlot::Name("t2".into()),
                            ty: TemporalType::Timepoint,
                        },
                        body: Box::new(Condition {
                            span: dogwood_language::dummy_span(),
                            kind: ConditionKind::And {
                                left: Box::new(Condition {
                                    span: dogwood_language::dummy_span(),
                                    kind: ConditionKind::Comparison {
                                        op: CmpOp::Lt,
                                        left: TemporalTerm::Var("t1".into()),
                                        right: TemporalTerm::Var("t2".into()),
                                    },
                                }),
                                right: Box::new(Condition {
                                    span: dogwood_language::dummy_span(),
                                    kind: ConditionKind::Comparison {
                                        op: CmpOp::Eq,
                                        left: TemporalTerm::Var("t1".into()),
                                        right: TemporalTerm::Var("t2".into()),
                                    },
                                }),
                            },
                        }),
                    },
                }),
            },
        };
        let normalized = normalize_unorder_timepoints(&ordering_ast);
        let ConditionKind::Exists { body: b1, .. } = &normalized.kind else {
            panic!("外层 Exists 应保留");
        };
        let ConditionKind::Exists { body: b2, .. } = &b1.kind else {
            panic!("内层 Exists 应保留");
        };
        let ConditionKind::And { left, right } = &b2.kind else {
            panic!("合取结构应保留");
        };
        assert_eq!(
            left.kind,
            ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: TemporalTerm::Integer(0),
                right: TemporalTerm::Integer(1),
            },
            "Timepoint 的序比较必须重写为永假 0 == 1"
        );
        assert_eq!(
            right.kind,
            ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: TemporalTerm::Var("t1".into()),
                right: TemporalTerm::Var("t2".into()),
            },
            "Timepoint 的等值比较必须保留"
        );
    }

    /// 回归测试 [M-2]：验证时点去序保留原始 Span、ExecutableTemporalLeaf 携带 body_span/principal/resource，
    /// 且空 partition_keys 时 Partitioned 自动回退 Global。
    #[test]
    fn regression_m2_preserves_spans_scope_and_empty_partition_fallback() {
        use dogwood_language::UNPINNED_EVENT_SCHEMA;
        use dogwood_language::temporal_ast::parse_condition;

        // 1. Span 保留：用原生解析器构造带真实非零偏移的 Condition（含 Timepoint 序比较与 Count 聚合）。
        let raw_cond = parse_condition(
            r#"(count for (s: Timepoint), (t: Timepoint). where (formerly within 1h (Demo::Action::"Approve"::request{} && tp(s)) && formerly within 1h (Demo::Action::"Transfer"::request{} && tp(t)) && s < t)) >= 1"#,
        )
        .expect("合法条件文本应解析成功");
        let orig_root_span = (raw_cond.span.start, raw_cond.span.end);
        assert!(orig_root_span.1 > orig_root_span.0, "原生解析根 Span 非空");

        let ConditionKind::Comparison {
            left: TemporalTerm::Agg(orig_agg),
            ..
        } = &raw_cond.kind
        else {
            panic!("预期顶层为聚合比较");
        };
        let orig_agg_span = (orig_agg.span.start, orig_agg.span.end);
        assert!(orig_agg_span.1 > orig_agg_span.0, "原生聚合 Span 非空");

        let AggExprKind::Count {
            body: orig_body, ..
        } = &orig_agg.kind
        else {
            panic!("预期 Count 聚合");
        };
        let ConditionKind::And {
            right: orig_lt_node,
            ..
        } = &orig_body.kind
        else {
            panic!("预期末尾合取项为 s < t");
        };
        let orig_lt_span = (orig_lt_node.span.start, orig_lt_node.span.end);
        assert!(orig_lt_span.0 > 0 && orig_lt_span.1 > orig_lt_span.0);

        let normalized = normalize_unorder_timepoints(&raw_cond);
        assert_eq!(
            (normalized.span.start, normalized.span.end),
            orig_root_span,
            "顶层 Condition Span 必须原样保留"
        );
        let ConditionKind::Comparison {
            left: TemporalTerm::Agg(norm_agg),
            ..
        } = &normalized.kind
        else {
            panic!("预期归一化后仍为聚合比较");
        };
        assert_eq!(
            (norm_agg.span.start, norm_agg.span.end),
            orig_agg_span,
            "聚合节点 AggExpr Span 必须原样保留"
        );
        let AggExprKind::Count {
            body: norm_body, ..
        } = &norm_agg.kind
        else {
            panic!("预期归一化后仍为 Count 聚合");
        };
        let ConditionKind::And {
            right: norm_lt_node,
            ..
        } = &norm_body.kind
        else {
            panic!("预期末尾合取项保留");
        };
        assert_eq!(
            (norm_lt_node.span.start, norm_lt_node.span.end),
            orig_lt_span,
            "被替换为 0 == 1 的比较节点必须保留原 Span"
        );
        assert_eq!(
            norm_lt_node.kind,
            ConditionKind::Comparison {
                op: CmpOp::Eq,
                left: TemporalTerm::Integer(0),
                right: TemporalTerm::Integer(1),
            }
        );

        // 2. 空 partition_keys 自动回退 Global + body_span / principal / resource 保留。
        let unpinned_service = ServiceSchema::builder()
            .event_schema_str(UNPINNED_EVENT_SCHEMA)
            .build()
            .expect("unpinned service schema 构建成功");
        let (_, policy_schema) = demo_schemas();
        let src = r#"
            permit(
                principal is Demo::Agent,
                action == Demo::Action::"Transfer",
                resource == Demo::Account::"acct-1"
            ) when {
                temporal {
                    formerly within 10m Demo::Action::"Approve"::request{}
                }
            };
        "#;
        let part_cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let unpinned_bundle =
            CompiledDogwoodBundle::from_source(src, &unpinned_service, &policy_schema, &part_cfg)
                .expect("unpinned schema 下 Partitioned 配置应编译成功并回退 Global");
        assert!(unpinned_bundle.lowered().partition_keys().is_empty());
        assert_eq!(
            unpinned_bundle.engine_mode(),
            EngineMode::Global,
            "partition_keys 为空时必须与原生 Authorizer 一致回退至 Global"
        );
        let leaf = &unpinned_bundle.executable_leaves()[0];
        assert!(leaf.relativized);
        assert!(leaf.body_span.start > 0 && leaf.body_span.end > leaf.body_span.start);
        assert_eq!(
            leaf.principal,
            LeafScopeConstraint::IsType {
                entity_type: "Demo::Agent".into(),
            }
        );
        assert_eq!(
            leaf.resource,
            LeafScopeConstraint::Uid {
                entity_type: "Demo::Account".into(),
                membership: false,
            }
        );

        // 3. 非空 partition_keys 下 Partitioned 走 nonrelativized 执行树并按规范化后树计算哈希。
        let (pinned_service, _) = demo_schemas();
        let pinned_bundle =
            CompiledDogwoodBundle::from_source(src, &pinned_service, &policy_schema, &part_cfg)
                .expect("pinned schema 下 Partitioned 编译成功");
        assert!(!pinned_bundle.lowered().partition_keys().is_empty());
        assert_eq!(pinned_bundle.engine_mode(), EngineMode::Partitioned);
        let part_leaf = &pinned_bundle.executable_leaves()[0];
        assert!(!part_leaf.relativized);
        let raw_nonrel = pinned_bundle
            .lowered()
            .nonrelativized_temporal_fields()
            .next()
            .expect("存在非相对化叶");
        let mut expected_field = raw_nonrel.clone();
        expected_field.condition.condition =
            normalize_unorder_timepoints(&raw_nonrel.condition.condition);
        assert_eq!(part_leaf.content_hash, expected_field.content_hash());
    }

    #[test]
    fn p0_10_cedar_v4_entity_tags_fold_to_empty_tag_set() {
        let schema_src = r#"
            namespace TagDemo {
                entity Trader tags String;
                entity Order;
                action "Trade" appliesTo {
                    principal: [Trader],
                    resource: [Order],
                };
            }
        "#;
        let pol_schema =
            PolicySchema::from_cedarschema_str(schema_src).expect("Cedar v4 tags schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();

        let b_has = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is TagDemo::Trader, action == TagDemo::Action::"Trade", resource is TagDemo::Order)
            when { principal.hasTag("vip") };
            "#,
            &svc,
            &pol_schema,
            &cfg,
        )
        .expect("hasTag bundle");
        let e_has = &b_has.envs()[0];
        assert_eq!(e_has.cedar_raw_allow(), &Term::from(false));
        assert_eq!(e_has.cedar_error_term(), &Term::from(false));
        assert_eq!(e_has.host_strict_allow(), &Term::from(false));

        let b_get = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is TagDemo::Trader, action == TagDemo::Action::"Trade", resource is TagDemo::Order)
            when { principal.hasTag("vip") && principal.getTag("vip") == "yes" };
            "#,
            &svc,
            &pol_schema,
            &cfg,
        )
        .expect("getTag bundle");
        let e_get = &b_get.envs()[0];
        assert_eq!(e_get.cedar_raw_allow(), &Term::from(false));
        assert_eq!(e_get.cedar_error_term(), &Term::from(false));
        assert_eq!(e_get.host_strict_allow(), &Term::from(false));

        let b_guarded = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is TagDemo::Trader, action == TagDemo::Action::"Trade", resource is TagDemo::Order)
            when { principal.hasTag("vip") && principal.getTag("vip") == "yes" };
            "#,
            &svc,
            &pol_schema,
            &cfg,
        )
        .expect("guarded getTag bundle");
        let e_guarded = &b_guarded.envs()[0];
        assert_eq!(e_guarded.cedar_raw_allow(), &Term::from(false));
        assert_eq!(e_guarded.cedar_error_term(), &Term::from(false));

        let b_neg = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is TagDemo::Trader, action == TagDemo::Action::"Trade", resource is TagDemo::Order)
            when { !principal.hasTag("banned") };
            "#,
            &svc,
            &pol_schema,
            &cfg,
        )
        .expect("negated hasTag bundle");
        let e_neg = &b_neg.envs()[0];
        assert_eq!(e_neg.cedar_raw_allow(), &Term::from(true));
        assert_eq!(e_neg.cedar_error_term(), &Term::from(false));
        assert_eq!(e_neg.host_strict_allow(), &Term::from(true));
    }
}
