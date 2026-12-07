use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::Arc;

use cedar_policy::{Effect, Policy, RequestEnv};
use cedar_policy_core::ast::{
    EntityReference, Expr, ExprKind, Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_core::validator::types::{Attributes, EntityKind, OpenTag, Type as ValType};
use cedar_policy_core::validator::{ValidatorEntityTypeKind, ValidatorSchema};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::{always_denies_asserts, term_factory};
use dogwood_language::{
    Arg as ProviderArg, EventFieldType, EventPin, EventPinRoot, Implementation, ProviderField,
    Value,
};
use smol_str::SmolStr;

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle};
use crate::classifier::{
    BoundCertificate, LeafPolarity, all_leaves_bipolar, effective_symbolic_domain,
    scan_bundle_leaf_polarities,
};
use crate::config::{
    AnalysisConfig, EngineMode, Error, MirrorMode, QueryDomain, RequestEnvSummary, Result,
    Tier2Config,
};
use crate::encoder::bapa_distinct::{
    BapaDistinctPlan, BapaEncodedMeta, analyze_bapa_distinct_leaves_with_mirror,
    encode_bapa_distinct,
};
use crate::encoder::clock_monitor::{
    CompiledClockMonitor, ExpandedPath, MonitorSearchConfig, MonitorSearchResult, MonitorZoneGraph,
    check_monitor_reachability, compile_conditions_to_monitor_with_partition_keys,
    expand_witness_path,
};
use crate::encoder::rhai_compiler::{
    PointwiseObservation, PointwiseProviderCache, PointwiseResult,
};
use crate::encoder::tier01::encode_tier1_over_approx_with_universe;
use crate::encoder::tier2::{
    Tier2EncodedMeta, Tier2SideCx, Tier2SlotVars, build_age_buckets, encode_tier2_flat_multiplicity,
};
use crate::encoder::tier3::{Tier3EncodedMeta, encode_tier3_bounded};
use crate::encoder::{
    CedarAnchorPlan, CedarBridge, EventSigInfo, EventUniverse, ProviderCallBinding, SmtEmitter,
    SymEventSlot, TemporalSort, assert_provider_bindings_no_error, build_cedar_anchor_plan,
    bundle_env_has_fallible_non_opt_provider, bundle_env_provider_tier, declare_event_slot,
    emit_dual_side_cedar_bridge, emit_provider_constraints, find_action_context_attrs,
    lookup_action_context_valtype, mirror_eq_expr, parse_decimal_scaled, same_partition_key,
    side_event_ok, smt_and_many, smt_or_many, smt_str, sym_dom_eq, sym_opt_dom_eq,
};
use crate::session::{
    CompiledBaseScript, CoreScopeKey, CoreValidity, EnvIncrementalSession, IncrementalCheckResult,
    ScopedCoreCache, SessionMetrics, StepPlatformVars, UnsatCoreStatus, compute_fingerprint,
    emit_platform_contract_axioms,
};
use crate::sexpr::{
    CedarScriptIndex, TopLevelItem, collect_literal_entities_from_items, entity_literal_smt,
    has_unsupported_smt_unicode, index_cedar_items_with_schema, rename_cedar_block,
};
use crate::solver::{
    Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, JoinedProxySolver, ProxyCheckResult, SmtFrame,
    capture_cedar_block,
};
use crate::tier::{
    CheckOutcome, ComparisonKind, ComparisonReport, CustomEnvQuery, DecidableFragment,
    EnvComparisonOutcome, EnvQueryMode, ProofScope, TierCertificate, TierLevel,
    classify_bundle_for_query, classify_bundles_pair_for_query, localized_monitor_leaves,
};
use crate::witness::{
    DecisionKind, DecodedCedarState, DeploymentSchedule, MaterializedTrace, ProviderArgPath,
    ProviderModelTier, ReplaySideSpec, ReplayVerifier, TraceWitness, decode_cedar_state,
    decode_smt_int, evaluate_bool_terms_on_concrete_env, extract_monitor_leaf_hints,
    is_hoisted_context_attr, is_provider_eval_error, lookup_entity_attr_path, lookup_nested_path,
    make_over_budget_witness, materialize_bapa_to_events, materialize_clock_monitor_to_events,
    materialize_pure_cedar_event, materialize_pure_cedar_event_with_slot,
    materialize_tier2_or_budget, materialize_tier3_trace,
    materialize_tier3_trace_with_isolated_hist_entities, normalize_provider_arg_path,
    terminal_letter_matches_cedar_with_mirror, verify_target_terms_on_concrete_env,
};

/// 单调时钟监视器 CEGAR 叶赋值枚举上限，防止病态 `2^q` 组合爆炸；超限时安全回退 Tier-3 有界展开。
const CLOCK_MONITOR_CEGAR_MAX_ITERS: usize = 256;

/// 平台契约公理中自动识别的请求键日志字段路径候选。
const CANDIDATE_REQ_KEY_PATHS: &[&[&str]] = &[
    &["requestId"],
    &["request_id"],
    &["callId"],
    &["call_id"],
    &["correlationId"],
    &["correlation_id"],
    &["id"],
    &["input", "requestId"],
    &["input", "request_id"],
    &["input", "callId"],
    &["input", "call_id"],
];

/// Returns `true` if `bundle` declares any external provider (`implementation: None`),
/// which `dogwood-language` evaluates unconditionally at every decision event via a host resolver.
pub(crate) fn bundle_has_external_provider(bundle: &CompiledDogwoodBundle) -> bool {
    bundle.lowered().provider_fields().any(|pf| {
        pf.declaration
            .as_ref()
            .is_some_and(|d| d.implementation.is_none())
    })
}

pub(crate) fn is_clock_discipline_mismatch(detail: &str) -> bool {
    detail.contains("时钟纪律")
}

pub(crate) fn external_provider_symbolic_sat(
    config: &AnalysisConfig,
    provider_tier: ProviderModelTier,
    tier_used: TierLevel,
    schedule: DeploymentSchedule,
    bound_cert: Option<BoundCertificate>,
    required_len: u128,
    detail: &str,
) -> CheckOutcome {
    CheckOutcome::SymbolicSat {
        scope: make_scope(config, provider_tier, tier_used, schedule, bound_cert),
        required_len,
        reason: format!(
            "ProviderModelTier::ContractOverApprox: 策略引用无本地实现的外部 Provider（implementation: None），ReplayVerifier（resolver = None）无法原生重放候选 SAT 模型: {detail}"
        ),
        witness: None,
    }
}

/// 判定单个环境是否涉及 Provider 提升槽及静态纯 Rhai 编译层级（决定 `ProviderModelTier`）。
pub(crate) fn env_provider_tier(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    config: &AnalysisConfig,
) -> ProviderModelTier {
    if bundle_has_external_provider(bundle) {
        return ProviderModelTier::ContractOverApprox;
    }
    bundle_env_provider_tier(bundle, env_bundle, config)
}

fn combine_provider_tiers(a: ProviderModelTier, b: ProviderModelTier) -> ProviderModelTier {
    match (a, b) {
        (ProviderModelTier::ContractOverApprox, _) | (_, ProviderModelTier::ContractOverApprox) => {
            ProviderModelTier::ContractOverApprox
        }
        (ProviderModelTier::UninterpretedCongruence, _)
        | (_, ProviderModelTier::UninterpretedCongruence) => {
            ProviderModelTier::UninterpretedCongruence
        }
        (ProviderModelTier::PointRefined, _) | (_, ProviderModelTier::PointRefined) => {
            ProviderModelTier::PointRefined
        }
        (ProviderModelTier::ExactKnown, _) | (_, ProviderModelTier::ExactKnown) => {
            ProviderModelTier::ExactKnown
        }
        (ProviderModelTier::None, ProviderModelTier::None) => ProviderModelTier::None,
    }
}

fn make_scope(
    config: &AnalysisConfig,
    provider_tier: ProviderModelTier,
    tier_used: TierLevel,
    schedule: DeploymentSchedule,
    bound_cert: Option<BoundCertificate>,
) -> ProofScope {
    ProofScope::from_config(config, provider_tier, tier_used)
        .with_schedule(schedule)
        .with_bound_certificate(bound_cert)
}

fn stamp_outcome_schedule(outcome: CheckOutcome, schedule: DeploymentSchedule) -> CheckOutcome {
    match outcome {
        CheckOutcome::Proved { scope } => CheckOutcome::Proved {
            scope: scope.with_schedule(schedule),
        },
        CheckOutcome::SymbolicSat {
            scope,
            required_len,
            reason,
            witness,
        } => CheckOutcome::SymbolicSat {
            scope: scope.with_schedule(schedule),
            required_len,
            reason,
            witness,
        },
        other => other,
    }
}

fn unavailable_core(reason: impl Into<String>) -> UnsatCoreStatus {
    UnsatCoreStatus::Unavailable {
        reason: reason.into(),
    }
}

#[derive(Debug, Clone)]
struct IndexedAssumption {
    caller_name: String,
    term_smt: String,
}

fn emit_assumption_activations(
    assumptions: &[IndexedAssumption],
    em: &mut SmtEmitter,
) -> (Vec<String>, BTreeMap<String, String>) {
    let mut act_lits = Vec::with_capacity(assumptions.len());
    let mut act_to_caller = BTreeMap::new();
    for (idx, a) in assumptions.iter().enumerate() {
        let act = em.declare_const(&format!("assump_act_{idx}"), "Bool");
        if a.term_smt != "true" {
            em.assert(format!("(=> {act} {})", a.term_smt));
        }
        act_to_caller.insert(act.clone(), a.caller_name.clone());
        act_lits.push(act);
    }
    (act_lits, act_to_caller)
}

fn map_core_status(
    raw: UnsatCoreStatus,
    act_to_caller: &BTreeMap<String, String>,
) -> UnsatCoreStatus {
    match raw {
        UnsatCoreStatus::ConfirmedEmpty => UnsatCoreStatus::ConfirmedEmpty,
        UnsatCoreStatus::Unavailable { reason } => UnsatCoreStatus::Unavailable { reason },
        UnsatCoreStatus::Assumptions(lits) => {
            let mut seen = BTreeSet::new();
            let mut mapped = Vec::with_capacity(lits.len());
            for lit in lits {
                let Some(name) = act_to_caller.get(&lit) else {
                    return unavailable_core(format!(
                        "unmapped unsat-core activation literal `{lit}`"
                    ));
                };
                if seen.insert(name.clone()) {
                    mapped.push(name.clone());
                }
            }
            UnsatCoreStatus::Assumptions(mapped)
        }
    }
}

fn provider_tier_is_exact(tier: ProviderModelTier) -> bool {
    matches!(
        tier,
        ProviderModelTier::None | ProviderModelTier::ExactKnown
    )
}

fn fnv1a_update(hash: &mut u64, bytes: &[u8]) {
    const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
    for &b in bytes {
        *hash ^= u64::from(b);
        *hash = hash.wrapping_mul(FNV_PRIME);
    }
    *hash ^= 0xff;
    *hash = hash.wrapping_mul(FNV_PRIME);
}

fn pointwise_cache_digest(
    cache: Option<&PointwiseProviderCache>,
    error_blocks: &[ProviderErrorBlock],
) -> u64 {
    let obs = cache
        .map(PointwiseProviderCache::observations)
        .unwrap_or(&[]);
    if obs.is_empty() && error_blocks.is_empty() {
        return 0;
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for o in obs {
        fnv1a_update(&mut h, b"obs");
        fnv1a_update(&mut h, o.impl_identity.as_bytes());
        fnv1a_update(&mut h, &(o.arg_smts.len() as u64).to_le_bytes());
        for arg in &o.arg_smts {
            fnv1a_update(&mut h, arg.as_bytes());
        }
        match &o.result {
            PointwiseResult::Value(v) => {
                fnv1a_update(&mut h, b"val");
                fnv1a_update(&mut h, v.as_bytes());
            }
            PointwiseResult::Error => {
                fnv1a_update(&mut h, b"err");
            }
        }
    }
    for block in error_blocks {
        fnv1a_update(&mut h, b"eblk");
        fnv1a_update(&mut h, &(block.len() as u64).to_le_bytes());
        for (pid, args) in block {
            fnv1a_update(&mut h, pid.as_bytes());
            fnv1a_update(&mut h, &(args.len() as u64).to_le_bytes());
            for a in args {
                fnv1a_update(&mut h, a.as_bytes());
            }
        }
    }
    h
}

fn should_guard_single_side_provider_errors(
    query: &CustomEnvQuery,
    allow_pre_cedar_fail_closed: bool,
) -> bool {
    !query.expect_error
        && (!allow_pre_cedar_fail_closed
            || query.expected_decision == Some(DecisionKind::Allow)
            || !query.expected_leaves.is_empty())
}

fn apply_single_side_provider_err_guards(
    bindings: &[ProviderCallBinding],
    query: &CustomEnvQuery,
    allow_pre_cedar_fail_closed: bool,
    em: &mut SmtEmitter,
) {
    // 非可选 Provider 在运行时出错时外层在进入时序叶与 Cedar 前 fail-closed 返回 Deny，
    // 不可能产出 Allow、观测到任何 `expected_leaves` 真值，或在 `!allow_pre_cedar_fail_closed`
    // 时进入 Cedar 具体复核 `target_terms`；
    // 绝不在 `expect_error == true` 或允许 pre-Cedar fail-closed 的 Deny 探针中屏蔽 Provider 报错。
    if should_guard_single_side_provider_errors(query, allow_pre_cedar_fail_closed) {
        assert_provider_bindings_no_error(bindings, em);
    }
}

fn provider_impl_same_eval(a: Option<&Implementation>, b: Option<&Implementation>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(ia @ Implementation::Rhai { .. }), Some(ib @ Implementation::Rhai { .. })) => {
            matches!(
                (ia.rhai_script(), ib.rhai_script()),
                (Some(sa), Some(sb)) if sa == sb
            )
        }
        _ => false,
    }
}

fn provider_fields_same_eval(a: &ProviderField, b: &ProviderField) -> bool {
    let decls_match = match (&a.declaration, &b.declaration) {
        (None, None) => true,
        (Some(da), Some(db)) => {
            da.argument_types == db.argument_types
                && da.output_type == db.output_type
                && provider_impl_same_eval(da.implementation.as_ref(), db.implementation.as_ref())
                && a.methods
                    .iter()
                    .all(|m| da.methods.get(&m.name) == db.methods.get(&m.name))
        }
        _ => false,
    };
    a.invocation.function == b.invocation.function
        && a.invocation.args == b.invocation.args
        && a.methods.len() == b.methods.len()
        && a.methods
            .iter()
            .zip(b.methods.iter())
            .all(|(ma, mb)| ma.name == mb.name && ma.args == mb.args)
        && decls_match
        && a.entity_types == b.entity_types
        && a.entity_type_names == b.entity_type_names
}

fn side_has_uncovered_uncompiled_provider(
    side: &CompiledDogwoodBundle,
    side_env: &CompiledEnvBundle,
    other: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> bool {
    let has_extra = side.lowered().provider_fields().any(|pf| {
        !other
            .lowered()
            .provider_fields()
            .any(|op| provider_fields_same_eval(op, pf))
    });
    if !has_extra {
        return false;
    }
    if !bundle_env_has_fallible_non_opt_provider(side, side_env, config) {
        return false;
    }
    env_provider_tier(side, side_env, config) != ProviderModelTier::ExactKnown
}

fn guard_dual_proved_provider_outcome(
    outcome: CheckOutcome,
    lhs: &CompiledDogwoodBundle,
    lhs_env: &CompiledEnvBundle,
    rhs: &CompiledDogwoodBundle,
    rhs_env: &CompiledEnvBundle,
    kind: ComparisonKind,
    config: &AnalysisConfig,
) -> CheckOutcome {
    if !matches!(outcome, CheckOutcome::Proved { .. }) {
        return outcome;
    }
    let lhs_can_allow = *lhs_env.decision_term(config.decision_mode) != Term::from(false);
    let rhs_can_allow = *rhs_env.decision_term(config.decision_mode) != Term::from(false);
    match kind {
        ComparisonKind::Disjoint => outcome,
        ComparisonKind::Implies => {
            if lhs_can_allow && side_has_uncovered_uncompiled_provider(rhs, rhs_env, lhs, config) {
                CheckOutcome::Unknown {
                    reason: "ProviderModelTier::UninterpretedCongruence 保守回退：右侧存在未在左侧同步求值且未静态编译的可失败非可选 Provider，无法排除仅右侧 fail-closed 的差异".into(),
                }
            } else {
                outcome
            }
        }
        ComparisonKind::Equivalent => {
            if (lhs_can_allow && side_has_uncovered_uncompiled_provider(rhs, rhs_env, lhs, config))
                || (rhs_can_allow
                    && side_has_uncovered_uncompiled_provider(lhs, lhs_env, rhs, config))
            {
                CheckOutcome::Unknown {
                    reason: "ProviderModelTier::UninterpretedCongruence 保守回退：单侧存在未在另一侧同步求值且未静态编译的可失败非可选 Provider，无法排除单侧 fail-closed 的差异".into(),
                }
            } else {
                outcome
            }
        }
    }
}

fn dual_effective_relation_assert(
    kind: ComparisonKind,
    lhs_dec_smt: &str,
    rhs_dec_smt: &str,
    bindings: &[ProviderCallBinding],
    terminal_event_ok: Option<(&str, &str)>,
) -> String {
    let side_err = |side: usize| -> String {
        let errs: Vec<&str> = bindings
            .iter()
            .filter(|b| b.side_idx == side && !b.out_is_optional)
            .filter_map(|b| b.out_err_smt.as_deref())
            .filter(|&e| e != "false")
            .collect();
        smt_or_many(&errs)
    };
    let lhs_err = side_err(0);
    let rhs_err = side_err(1);
    let mut lhs_parts = vec![lhs_dec_smt.to_string()];
    if lhs_err != "false" {
        lhs_parts.push(format!("(not {lhs_err})"));
    }
    if let Some((lhs_ok, _)) = terminal_event_ok
        && lhs_ok != "true"
    {
        lhs_parts.push(lhs_ok.to_string());
    }
    let mut rhs_parts = vec![rhs_dec_smt.to_string()];
    if rhs_err != "false" {
        rhs_parts.push(format!("(not {rhs_err})"));
    }
    if let Some((_, rhs_ok)) = terminal_event_ok
        && rhs_ok != "true"
    {
        rhs_parts.push(rhs_ok.to_string());
    }
    let lhs_refs: Vec<&str> = lhs_parts.iter().map(String::as_str).collect();
    let rhs_refs: Vec<&str> = rhs_parts.iter().map(String::as_str).collect();
    let eff_lhs = smt_and_many(&lhs_refs);
    let eff_rhs = smt_and_many(&rhs_refs);
    match kind {
        ComparisonKind::Implies => format!("(and {eff_lhs} (not {eff_rhs}))"),
        ComparisonKind::Equivalent => format!("(not (= {eff_lhs} {eff_rhs}))"),
        ComparisonKind::Disjoint => format!("(and {eff_lhs} {eff_rhs})"),
    }
}

fn pin_root_rank(root: EventPinRoot) -> u8 {
    match root {
        EventPinRoot::Scope => 0,
        EventPinRoot::Context => 1,
    }
}

fn temporal_sorts_equiv(a: &TemporalSort, b: &TemporalSort) -> bool {
    match (a, b) {
        (
            TemporalSort::Entity { allowed_types: ta },
            TemporalSort::Entity { allowed_types: tb },
        ) => {
            let sa: BTreeSet<&str> = ta.iter().map(String::as_str).collect();
            let sb: BTreeSet<&str> = tb.iter().map(String::as_str).collect();
            sa == sb
        }
        _ => a == b,
    }
}

fn normalize_side_enums(
    universe: &EventUniverse,
    side_idx: usize,
) -> BTreeMap<&str, BTreeSet<&str>> {
    universe
        .side_enum_entities
        .get(&side_idx)
        .into_iter()
        .flat_map(|m| m.iter())
        .map(|(k, v)| (k.as_str(), v.iter().map(String::as_str).collect()))
        .collect()
}

fn differing_enum_entity_types(universe: &EventUniverse) -> BTreeSet<String> {
    let e0 = normalize_side_enums(universe, 0);
    let e1 = normalize_side_enums(universe, 1);
    let mut keys: BTreeSet<&str> = BTreeSet::new();
    keys.extend(e0.keys().copied());
    keys.extend(e1.keys().copied());
    keys.into_iter()
        .filter(|k| e0.get(k) != e1.get(k))
        .map(ToString::to_string)
        .collect()
}

fn find_bundle_sig(
    bundle: &CompiledDogwoodBundle,
    ns: &[String],
    action: &str,
    kind: &str,
) -> Option<dogwood_language::EventSignature> {
    bundle
        .lowered()
        .event_signatures()
        .find(|s| s.namespace() == ns && s.action() == action && s.kind() == kind)
}

fn resolve_entity_type_in_schema(
    raw: &str,
    action_ns: &[String],
    vs: &ValidatorSchema,
) -> Option<String> {
    // Matches `dogwood_language::conformance::resolve_entity_type`:
    // check action home namespace first, then the raw name.
    let home = &action_ns[..action_ns.len().saturating_sub(1)];
    let qualified = if home.is_empty() {
        raw.to_string()
    } else {
        format!("{}::{raw}", home.join("::"))
    };
    [qualified, raw.to_string()].into_iter().find(|candidate| {
        vs.entity_types()
            .any(|e| e.name().to_string() == *candidate)
    })
}

fn attributes_equiv(aa: &Attributes, ab: &Attributes, skip_hoisted: bool) -> bool {
    let count_a = aa
        .iter()
        .filter(|(k, _)| !skip_hoisted || !is_hoisted_context_attr(k.as_str()))
        .count();
    let count_b = ab
        .iter()
        .filter(|(k, _)| !skip_hoisted || !is_hoisted_context_attr(k.as_str()))
        .count();
    count_a == count_b
        && aa
            .iter()
            .filter(|(k, _)| !skip_hoisted || !is_hoisted_context_attr(k.as_str()))
            .all(|(k, attr_a)| {
                ab.get_attr(k.as_str()).is_some_and(|attr_b| {
                    attr_a.is_required() == attr_b.is_required()
                        && valtypes_equiv(attr_a.attr_type.as_ref(), attr_b.attr_type.as_ref())
                })
            })
}

fn valtypes_equiv(a: &ValType, b: &ValType) -> bool {
    match (a, b) {
        (ValType::Never, ValType::Never)
        | (ValType::Bool(_), ValType::Bool(_))
        | (ValType::Long, ValType::Long)
        | (ValType::String, ValType::String) => true,
        (ValType::Set { element_type: ea }, ValType::Set { element_type: eb }) => match (ea, eb) {
            (Some(ia), Some(ib)) => valtypes_equiv(ia.as_ref(), ib.as_ref()),
            (None, None) => true,
            _ => false,
        },
        (ValType::Entity(EntityKind::AnyEntity), ValType::Entity(EntityKind::AnyEntity)) => true,
        (ValType::Entity(EntityKind::Entity(la)), ValType::Entity(EntityKind::Entity(lb))) => {
            match (la.get_single_entity(), lb.get_single_entity()) {
                (Some(ea), Some(eb)) => ea.to_string() == eb.to_string(),
                (None, None) => true,
                _ => false,
            }
        }
        (
            ValType::Record {
                attrs: aa,
                open_attributes: oa,
            },
            ValType::Record {
                attrs: ab,
                open_attributes: ob,
            },
        ) => {
            (*oa == OpenTag::OpenAttributes) == (*ob == OpenTag::OpenAttributes)
                && attributes_equiv(aa, ab, false)
        }
        (ValType::ExtensionType { name: na }, ValType::ExtensionType { name: nb }) => {
            na.basename() == nb.basename()
        }
        _ => false,
    }
}

fn valtype_mentions_any_entity(vt: &ValType, targets: &BTreeSet<String>) -> bool {
    match vt {
        ValType::Entity(EntityKind::AnyEntity) => !targets.is_empty(),
        ValType::Entity(EntityKind::Entity(lub)) => match lub.get_single_entity() {
            Some(ety) => targets.contains(&ety.to_string()),
            None => !targets.is_empty(),
        },
        ValType::Set {
            element_type: Some(inner),
        } => valtype_mentions_any_entity(inner.as_ref(), targets),
        ValType::Set { element_type: None } => !targets.is_empty(),
        ValType::Record { attrs, .. } => attrs
            .iter()
            .any(|(_, a)| valtype_mentions_any_entity(a.attr_type.as_ref(), targets)),
        _ => false,
    }
}

fn is_action_context_path_required(
    vs: &ValidatorSchema,
    ns: &[String],
    action: &str,
    path: &[String],
) -> bool {
    let Some(mut attrs) = find_action_context_attrs(vs, ns, action) else {
        return false;
    };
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

#[derive(Debug, Clone, PartialEq, Eq)]
enum ResolvedConformanceType {
    Bool,
    Long,
    String,
    Decimal,
    Extension(String),
    Set(Box<ResolvedConformanceType>),
    Record {
        attrs: BTreeMap<String, (ResolvedConformanceType, bool)>,
        open: bool,
    },
    Entity(BTreeSet<String>),
    AnyEntity,
    Any,
    Never,
}

impl ResolvedConformanceType {
    fn from_valtype(vt: &ValType) -> Self {
        match vt {
            ValType::Never => Self::Never,
            ValType::Bool(_) => Self::Bool,
            ValType::Long => Self::Long,
            ValType::String => Self::String,
            ValType::Set {
                element_type: Some(inner),
            } => Self::Set(Box::new(Self::from_valtype(inner.as_ref()))),
            ValType::Set { element_type: None } => Self::Set(Box::new(Self::Any)),
            ValType::Entity(EntityKind::AnyEntity) => Self::AnyEntity,
            ValType::Entity(EntityKind::Entity(lub)) => match lub.get_single_entity() {
                Some(ety) => Self::Entity(BTreeSet::from([ety.to_string()])),
                None => Self::AnyEntity,
            },
            ValType::Record {
                attrs,
                open_attributes,
            } => Self::Record {
                attrs: attrs
                    .iter()
                    .map(|(k, a)| {
                        (
                            k.to_string(),
                            (Self::from_valtype(a.attr_type.as_ref()), a.is_required()),
                        )
                    })
                    .collect(),
                open: *open_attributes == OpenTag::OpenAttributes,
            },
            ValType::ExtensionType { name } => match name.basename().as_ref() {
                "decimal" => Self::Decimal,
                other => Self::Extension(other.to_string()),
            },
        }
    }

    fn from_text(text: &str, ns: &[String], vs: &ValidatorSchema) -> Self {
        let t = text.trim();
        match t {
            "String" => Self::String,
            "Long" => Self::Long,
            "Bool" | "Boolean" => Self::Bool,
            "decimal" => Self::Decimal,
            "ipaddr" | "datetime" | "duration" => Self::Extension(t.to_string()),
            _ => {
                if let Some(inner) = t
                    .strip_prefix("Set")
                    .map(str::trim)
                    .and_then(|rest| rest.strip_prefix('<'))
                    .and_then(|rest| rest.strip_suffix('>'))
                {
                    return Self::Set(Box::new(Self::from_text(inner, ns, vs)));
                }
                match resolve_entity_type_in_schema(t, ns, vs) {
                    Some(name) => Self::Entity(BTreeSet::from([name])),
                    None => Self::Any,
                }
            }
        }
    }

    fn from_bundle_field(
        bundle: &CompiledDogwoodBundle,
        sig: &EventSigInfo,
        path: &[String],
    ) -> Option<(Self, bool)> {
        let bsig = find_bundle_sig(bundle, &sig.namespace, &sig.action, &sig.kind)?;
        let field = bsig.fields().find(|f| f.path() == path)?;
        let vs = bundle.augmented_schema().as_ref();
        let spliced = matches!(path.first().map(String::as_str), Some("input" | "output"));
        if spliced
            && let Some(vt) = lookup_action_context_valtype(vs, &sig.namespace, &sig.action, path)
        {
            let req = is_action_context_path_required(vs, &sig.namespace, &sig.action, path);
            return Some((Self::from_valtype(vt), req));
        }
        let ty = match field.field_type() {
            EventFieldType::Cedar(text) => Self::from_text(text, &sig.namespace, vs),
            EventFieldType::EntityTypes(names) => Self::Entity(
                names
                    .iter()
                    .filter_map(|n| resolve_entity_type_in_schema(n, &sig.namespace, vs))
                    .collect(),
            ),
        };
        Some((ty, false))
    }
}

fn enum_choices_disjoint_in_schemas(
    ety: &str,
    lhs_vs: &ValidatorSchema,
    rhs_vs: &ValidatorSchema,
) -> bool {
    let get_choices = |vs: &ValidatorSchema| -> Option<BTreeSet<String>> {
        let ve = vs.entity_types().find(|e| e.name().to_string() == ety)?;
        match &ve.kind {
            ValidatorEntityTypeKind::Enum(choices) => {
                let set: BTreeSet<String> = choices
                    .iter()
                    .map(|c| AsRef::<str>::as_ref(c).to_string())
                    .collect();
                (!set.is_empty()).then_some(set)
            }
            _ => None,
        }
    };
    let (Some(c0), Some(c1)) = (get_choices(lhs_vs), get_choices(rhs_vs)) else {
        return false;
    };
    c0.is_disjoint(&c1)
}

fn resolved_types_mutually_exclusive(
    a: &ResolvedConformanceType,
    b: &ResolvedConformanceType,
    lhs_vs: &ValidatorSchema,
    rhs_vs: &ValidatorSchema,
) -> bool {
    use ResolvedConformanceType as RCT;
    match (a, b) {
        (RCT::Any, _) | (_, RCT::Any) | (RCT::Never, _) | (_, RCT::Never) => false,
        (RCT::Bool, RCT::Bool)
        | (RCT::Long, RCT::Long)
        | (RCT::String, RCT::String)
        | (RCT::Decimal, RCT::Decimal)
        | (RCT::Set(_), RCT::Set(_))
        | (RCT::Record { .. }, RCT::Record { .. })
        | (RCT::AnyEntity, RCT::AnyEntity)
        | (RCT::AnyEntity, RCT::Entity(_))
        | (RCT::Entity(_), RCT::AnyEntity)
        | (RCT::Record { .. }, RCT::Extension(_))
        | (RCT::Extension(_), RCT::Record { .. }) => false,
        (RCT::Extension(ea), RCT::Extension(eb)) => ea != eb,
        (RCT::Entity(sa), RCT::Entity(sb)) => {
            if sa.is_empty() || sb.is_empty() {
                return false;
            }
            let common: Vec<&str> = sa.intersection(sb).map(String::as_str).collect();
            if common.is_empty() {
                return true;
            }
            common
                .iter()
                .all(|ety| enum_choices_disjoint_in_schemas(ety, lhs_vs, rhs_vs))
        }
        _ => true,
    }
}

fn shared_pins_for_dual_sig(sig: &EventSigInfo) -> Vec<&EventPin> {
    let v0 = sig.side_valid.first().copied().unwrap_or(false);
    let v1 = sig.side_valid.get(1).copied().unwrap_or(false);
    if !v0 || !v1 {
        return Vec::new();
    }
    let (Some(p0), Some(p1)) = (sig.side_pins.first(), sig.side_pins.get(1)) else {
        return Vec::new();
    };
    p0.iter()
        .filter(|a| {
            p1.iter().any(|b| {
                a.field_path() == b.field_path()
                    && a.root() == b.root()
                    && a.target_path() == b.target_path()
            })
        })
        .collect()
}

fn shared_context_pin_target_differs(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    sig: &EventSigInfo,
    pin: &EventPin,
) -> bool {
    if pin.root() != EventPinRoot::Context {
        return false;
    }
    let lvs = lhs.augmented_schema().as_ref();
    let rvs = rhs.augmented_schema().as_ref();
    let lvt = lookup_action_context_valtype(lvs, &sig.namespace, &sig.action, pin.target_path());
    let rvt = lookup_action_context_valtype(rvs, &sig.namespace, &sig.action, pin.target_path());
    match (lvt, rvt) {
        (Some(la), Some(rb)) => {
            !valtypes_equiv(la, rb)
                || is_action_context_path_required(
                    lvs,
                    &sig.namespace,
                    &sig.action,
                    pin.target_path(),
                ) != is_action_context_path_required(
                    rvs,
                    &sig.namespace,
                    &sig.action,
                    pin.target_path(),
                )
        }
        (None, None) => false,
        (Some(_), None) | (None, Some(_)) => true,
    }
}

fn dual_divergent_shared_pin_reason(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    mirror: MirrorMode,
) -> Option<String> {
    if mirror == MirrorMode::Unchecked {
        return None;
    }
    let diff_enums = differing_enum_entity_types(universe);
    let lvs = lhs.augmented_schema().as_ref();
    let rvs = rhs.augmented_schema().as_ref();
    for &sig_id in &universe.current_decision_sigs {
        let Some(sig) = universe.signatures.get(sig_id) else {
            continue;
        };
        for pin in shared_pins_for_dual_sig(sig) {
            if pin.root() != EventPinRoot::Context {
                continue;
            }
            if shared_context_pin_target_differs(lhs, rhs, sig, pin) {
                return Some(format!(
                    "共享对称 pin `{} = context.{}` 在双侧动作上下文 Schema 中存在缺失、必填性或类型差异",
                    pin.field_path().join("."),
                    pin.target_path().join("."),
                ));
            }
            if !diff_enums.is_empty()
                && (lookup_action_context_valtype(
                    lvs,
                    &sig.namespace,
                    &sig.action,
                    pin.target_path(),
                )
                .is_some_and(|vt| valtype_mentions_any_entity(vt, &diff_enums))
                    || lookup_action_context_valtype(
                        rvs,
                        &sig.namespace,
                        &sig.action,
                        pin.target_path(),
                    )
                    .is_some_and(|vt| valtype_mentions_any_entity(vt, &diff_enums)))
            {
                return Some(format!(
                    "共享对称 pin `{} = context.{}` 引用了双侧成员集合不同的枚举实体类型",
                    pin.field_path().join("."),
                    pin.target_path().join("."),
                ));
            }
        }
    }
    None
}

fn dynamic_field_differs_between_bundles(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    sig: &EventSigInfo,
    path: &[String],
    enums_differ: bool,
) -> bool {
    if enums_differ {
        return true;
    }
    let lvs = lhs.augmented_schema().as_ref();
    let rvs = rhs.augmented_schema().as_ref();
    if matches!(path.first().map(String::as_str), Some("input" | "output")) {
        let lvt = lookup_action_context_valtype(lvs, &sig.namespace, &sig.action, path);
        let rvt = lookup_action_context_valtype(rvs, &sig.namespace, &sig.action, path);
        match (lvt, rvt) {
            (Some(la), Some(rb)) => {
                return !valtypes_equiv(la, rb)
                    || is_action_context_path_required(lvs, &sig.namespace, &sig.action, path)
                        != is_action_context_path_required(rvs, &sig.namespace, &sig.action, path);
            }
            (Some(_), None) | (None, Some(_)) => return true,
            (None, None) => {}
        }
    }
    for pin in shared_pins_for_dual_sig(sig) {
        if pin.field_path() == path && shared_context_pin_target_differs(lhs, rhs, sig, pin) {
            return true;
        }
    }
    let lf = ResolvedConformanceType::from_bundle_field(lhs, sig, path);
    let rf = ResolvedConformanceType::from_bundle_field(rhs, sig, path);
    lf != rf
}

fn collect_cross_side_decision_diff_fields(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    out: &mut BTreeSet<Vec<String>>,
) {
    let diff_enums = differing_enum_entity_types(universe);
    let enums_differ = !diff_enums.is_empty();
    for &sig_id in &universe.current_decision_sigs {
        let Some(sig) = universe.signatures.get(sig_id) else {
            continue;
        };
        let r0 = sig.side_required_fields.get(&0);
        let r1 = sig.side_required_fields.get(&1);
        for p in r0.into_iter().flat_map(|s| s.iter()) {
            if !r1.is_some_and(|s| s.contains(p)) {
                out.insert(p.clone());
            }
        }
        for p in r1.into_iter().flat_map(|s| s.iter()) {
            if !r0.is_some_and(|s| s.contains(p)) {
                out.insert(p.clone());
            }
        }
        let s0 = sig.side_field_sorts.get(&0);
        let s1 = sig.side_field_sorts.get(&1);
        let mut all_paths: BTreeSet<&Vec<String>> = BTreeSet::new();
        all_paths.extend(s0.into_iter().flat_map(|m| m.keys()));
        all_paths.extend(s1.into_iter().flat_map(|m| m.keys()));
        for p in all_paths {
            let differs = match (s0.and_then(|m| m.get(p)), s1.and_then(|m| m.get(p))) {
                (Some(a), Some(b)) => !temporal_sorts_equiv(a, b),
                (None, None) => false,
                _ => true,
            };
            if differs
                || (matches!(p.first().map(String::as_str), Some("input" | "output"))
                    && dynamic_field_differs_between_bundles(lhs, rhs, sig, p, false))
            {
                out.insert(p.clone());
            }
        }
        for pin in shared_pins_for_dual_sig(sig) {
            if shared_context_pin_target_differs(lhs, rhs, sig, pin) {
                out.insert(pin.field_path().to_vec());
            }
        }
        for dyn_p in &sig.dynamic_any_fields {
            if dynamic_field_differs_between_bundles(lhs, rhs, sig, dyn_p, enums_differ) {
                out.insert(dyn_p.clone());
            }
        }
        if enums_differ {
            for (p, (sort, _)) in &sig.fields {
                if let TemporalSort::Entity { allowed_types } = sort
                    && (allowed_types.is_empty()
                        || allowed_types.iter().any(|t| diff_enums.contains(t)))
                {
                    out.insert(p.clone());
                }
            }
        }
    }
}

fn dual_decision_event_conformance_differs(
    lhs: Option<&CompiledDogwoodBundle>,
    rhs: Option<&CompiledDogwoodBundle>,
    universe: &EventUniverse,
) -> bool {
    let diff_enums = differing_enum_entity_types(universe);
    let enums_differ = !diff_enums.is_empty();
    for &sig_id in &universe.current_decision_sigs {
        let Some(sig) = universe.signatures.get(sig_id) else {
            continue;
        };
        let v0 = sig.side_valid.first().copied().unwrap_or(false);
        let v1 = sig.side_valid.get(1).copied().unwrap_or(false);
        if !v0 || !v1 {
            return true;
        }
        let r0: BTreeSet<&Vec<String>> = sig
            .side_required_fields
            .get(&0)
            .into_iter()
            .flat_map(|s| s.iter())
            .collect();
        let r1: BTreeSet<&Vec<String>> = sig
            .side_required_fields
            .get(&1)
            .into_iter()
            .flat_map(|s| s.iter())
            .collect();
        if r0 != r1 {
            return true;
        }
        let s0 = sig.side_field_sorts.get(&0);
        let s1 = sig.side_field_sorts.get(&1);
        let mut all_paths: BTreeSet<&Vec<String>> = BTreeSet::new();
        all_paths.extend(s0.into_iter().flat_map(|m| m.keys()));
        all_paths.extend(s1.into_iter().flat_map(|m| m.keys()));
        for p in all_paths {
            match (s0.and_then(|m| m.get(p)), s1.and_then(|m| m.get(p))) {
                (Some(a), Some(b)) if temporal_sorts_equiv(a, b) => {}
                (None, None) => {}
                _ => return true,
            }
            if matches!(p.first().map(String::as_str), Some("input" | "output"))
                && let (Some(lb), Some(rb)) = (lhs, rhs)
                && dynamic_field_differs_between_bundles(lb, rb, sig, p, false)
            {
                return true;
            }
        }
        let norm_pins = |idx: usize| -> BTreeSet<(&[String], u8, &[String])> {
            sig.side_pins
                .get(idx)
                .into_iter()
                .flat_map(|pins| pins.iter())
                .map(|p| (p.field_path(), pin_root_rank(p.root()), p.target_path()))
                .collect()
        };
        if norm_pins(0) != norm_pins(1) {
            return true;
        }
        let shared_ctx_pins: Vec<&EventPin> = shared_pins_for_dual_sig(sig)
            .into_iter()
            .filter(|p| p.root() == EventPinRoot::Context)
            .collect();
        if !shared_ctx_pins.is_empty() {
            match (lhs, rhs) {
                (Some(lb), Some(rb)) => {
                    if shared_ctx_pins
                        .iter()
                        .any(|pin| shared_context_pin_target_differs(lb, rb, sig, pin))
                    {
                        return true;
                    }
                }
                _ => return true,
            }
        }
        if !sig.dynamic_any_fields.is_empty() {
            match (lhs, rhs) {
                (Some(lb), Some(rb)) => {
                    if sig.dynamic_any_fields.iter().any(|p| {
                        dynamic_field_differs_between_bundles(lb, rb, sig, p, enums_differ)
                    }) {
                        return true;
                    }
                }
                _ => return true,
            }
        }
        if enums_differ {
            let hits_diff_enum = |sort: &TemporalSort| {
                matches!(
                    sort,
                    TemporalSort::Entity { allowed_types }
                        if allowed_types.is_empty()
                            || allowed_types.iter().any(|t| diff_enums.contains(t))
                )
            };
            if sig.fields.values().any(|(sort, _)| hits_diff_enum(sort))
                || sig
                    .side_field_sorts
                    .values()
                    .any(|m| m.values().any(hits_diff_enum))
            {
                return true;
            }
        }
    }
    false
}

fn entity_names_could_alias_in_ns(a0: &[String], a1: &[String], action_ns: &[String]) -> bool {
    let home = &action_ns[..action_ns.len().saturating_sub(1)];
    if home.is_empty() {
        return false;
    }
    let prefix = format!("{}::", home.join("::"));
    a0.iter().any(|x| {
        a1.iter().any(|y| {
            x.strip_prefix(&prefix).is_some_and(|rest| rest == y)
                || y.strip_prefix(&prefix).is_some_and(|rest| rest == x)
        })
    })
}

fn sorts_mutually_exclusive(
    s0: &TemporalSort,
    s1: &TemporalSort,
    action_ns: &[String],
    universe: &EventUniverse,
) -> bool {
    if std::mem::discriminant(s0) != std::mem::discriminant(s1) {
        return true;
    }
    if let (TemporalSort::Entity { allowed_types: a0 }, TemporalSort::Entity { allowed_types: a1 }) =
        (s0, s1)
        && !a0.is_empty()
        && !a1.is_empty()
    {
        let common: Vec<&str> = a0
            .iter()
            .map(String::as_str)
            .filter(|t| a1.iter().any(|u| u == t))
            .collect();
        if common.is_empty() {
            return !entity_names_could_alias_in_ns(a0, a1, action_ns);
        }
        let e0 = universe.side_enum_entities.get(&0);
        let e1 = universe.side_enum_entities.get(&1);
        return common.iter().all(|ety| {
            let Some(m0) = e0.and_then(|m| m.get(*ety)).filter(|v| !v.is_empty()) else {
                return false;
            };
            let Some(m1) = e1.and_then(|m| m.get(*ety)).filter(|v| !v.is_empty()) else {
                return false;
            };
            !m0.iter().any(|x| m1.contains(x))
        });
    }
    false
}

fn sig_pair_mutually_exclusive_on_required_fields(
    sig: &EventSigInfo,
    universe: &EventUniverse,
    mirror: MirrorMode,
    lhs: Option<&CompiledDogwoodBundle>,
    rhs: Option<&CompiledDogwoodBundle>,
) -> bool {
    let v0 = sig.side_valid.first().copied().unwrap_or(false);
    let v1 = sig.side_valid.get(1).copied().unwrap_or(false);
    if !v0 || !v1 {
        return true;
    }
    let req_paths = |side_idx: usize| -> BTreeSet<&[String]> {
        let mut set: BTreeSet<&[String]> = sig
            .side_required_fields
            .get(&side_idx)
            .into_iter()
            .flat_map(|s| s.iter().map(Vec::as_slice))
            .collect();
        if mirror != MirrorMode::Unchecked
            && let Some(pins) = sig.side_pins.get(side_idx)
        {
            for pin in pins {
                set.insert(pin.field_path());
            }
        }
        set
    };
    let req0 = req_paths(0);
    let req1 = req_paths(1);
    for path in req0 {
        if !req1.contains(&path) {
            continue;
        }
        if let (Some(lb), Some(rb)) = (lhs, rhs) {
            if let (Some((t0, _)), Some((t1, _))) = (
                ResolvedConformanceType::from_bundle_field(lb, sig, path),
                ResolvedConformanceType::from_bundle_field(rb, sig, path),
            ) && resolved_types_mutually_exclusive(
                &t0,
                &t1,
                lb.augmented_schema().as_ref(),
                rb.augmented_schema().as_ref(),
            ) {
                return true;
            }
            continue;
        }
        if sig.dynamic_any_fields.iter().any(|d| d.as_slice() == path) {
            continue;
        }
        let key = path.to_vec();
        if let (Some(s0), Some(s1)) = (
            sig.side_field_sorts.get(&0).and_then(|m| m.get(&key)),
            sig.side_field_sorts.get(&1).and_then(|m| m.get(&key)),
        ) && sorts_mutually_exclusive(s0, s1, &sig.namespace, universe)
        {
            return true;
        }
    }
    false
}

fn all_decision_sigs_mutually_exclusive(
    universe: &EventUniverse,
    mirror: MirrorMode,
    lhs: Option<&CompiledDogwoodBundle>,
    rhs: Option<&CompiledDogwoodBundle>,
) -> bool {
    universe.current_decision_sigs.iter().all(|&sig_id| {
        universe.signatures.get(sig_id).is_some_and(|sig| {
            sig_pair_mutually_exclusive_on_required_fields(sig, universe, mirror, lhs, rhs)
        })
    })
}

fn dual_sig_globally_mirrors_scope_field(sig: &EventSigInfo, field_path: &[String]) -> bool {
    let valid_sides: Vec<usize> = sig
        .side_valid
        .iter()
        .enumerate()
        .filter_map(|(i, &v)| v.then_some(i))
        .collect();
    !valid_sides.is_empty()
        && valid_sides.contains(&0)
        && valid_sides
            .iter()
            .all(|&s_idx| match sig.side_field_sorts.get(&s_idx) {
                Some(m) => m.contains_key(field_path),
                None => sig.fields.contains_key(field_path),
            })
        && !valid_sides.iter().any(|&s_idx| {
            sig.side_pins
                .get(s_idx)
                .is_some_and(|pins| pins.iter().any(|p| p.field_path() == field_path))
        })
}

fn declare_dual_terminal_slot(
    em: &mut SmtEmitter,
    ctx: &DualSideCtx<'_>,
    tag: &str,
    lhs_bridge: &CedarBridge,
    mirror: MirrorMode,
) -> (SymEventSlot, bool) {
    let per_side_mirrors = dual_divergent_shared_pin_reason(ctx.lhs, ctx.rhs, ctx.universe, mirror)
        .is_some()
        || (mirror != MirrorMode::Unchecked
            && !differing_enum_entity_types(ctx.universe).is_empty());
    let slot = declare_event_slot(
        em,
        ctx.universe,
        tag,
        Some(&ctx.universe.current_decision_sigs),
        !per_side_mirrors,
        lhs_bridge,
        mirror,
        "true",
    );
    (slot, per_side_mirrors)
}

#[allow(clippy::too_many_arguments)]
fn dual_terminal_event_ok(
    slot: &SymEventSlot,
    lhs_bridge: &CedarBridge,
    rhs_bridge: &CedarBridge,
    ctx: &DualSideCtx<'_>,
    mirror: MirrorMode,
    enforce_default_scope_mirrors: bool,
    em: &mut SmtEmitter,
) -> (String, String) {
    let universe = ctx.universe;
    let mut lhs_parts = vec![side_event_ok(
        slot,
        0,
        universe,
        mirror,
        Some(lhs_bridge),
        em,
    )];
    let mut rhs_parts = vec![side_event_ok(
        slot,
        1,
        universe,
        mirror,
        Some(rhs_bridge),
        em,
    )];
    if enforce_default_scope_mirrors && mirror != MirrorMode::Unchecked {
        for &sig_id in &universe.current_decision_sigs {
            let Some(sig) = universe.signatures.get(sig_id) else {
                continue;
            };
            let is_sig = slot.matches_sig(sig_id);
            if is_sig == "false" {
                continue;
            }
            for (field_name, l_scope, r_scope) in [
                (
                    "callerPrincipal",
                    &lhs_bridge.principal,
                    &rhs_bridge.principal,
                ),
                ("callerResource", &lhs_bridge.resource, &rhs_bridge.resource),
            ] {
                let field_path = vec![field_name.to_string()];
                if dual_sig_globally_mirrors_scope_field(sig, &field_path)
                    && let Some(fv) = slot.fields.get(&field_path)
                {
                    let fsv = fv.as_sym_val();
                    let l_eq = mirror_eq_expr(&fsv, l_scope, mirror);
                    let r_eq = mirror_eq_expr(&fsv, r_scope, mirror);
                    let guard = |eq: String| {
                        if eq == "true" || is_sig == "true" {
                            eq
                        } else {
                            format!("(=> {is_sig} {eq})")
                        }
                    };
                    let lg = guard(l_eq);
                    if lg != "true" {
                        lhs_parts.push(lg);
                    }
                    let rg = guard(r_eq);
                    if rg != "true" {
                        rhs_parts.push(rg);
                    }
                }
            }
        }
    }
    let lhs_refs: Vec<&str> = lhs_parts.iter().map(String::as_str).collect();
    let rhs_refs: Vec<&str> = rhs_parts.iter().map(String::as_str).collect();
    let lhs_ok = smt_and_many(&lhs_refs);
    let rhs_ok = smt_and_many(&rhs_refs);
    for &sig_id in &universe.current_decision_sigs {
        let Some(sig) = universe.signatures.get(sig_id) else {
            continue;
        };
        if sig_pair_mutually_exclusive_on_required_fields(
            sig,
            universe,
            mirror,
            Some(ctx.lhs),
            Some(ctx.rhs),
        ) {
            let is_sig = slot.matches_sig(sig_id);
            if is_sig != "false" {
                let both = smt_and_many(&[&lhs_ok, &rhs_ok]);
                if both != "false" {
                    emit_guarded_assert(em, &is_sig, &format!("(not {both})"));
                }
            }
        }
    }
    (lhs_ok, rhs_ok)
}

fn is_response_sig(sig: &EventSigInfo) -> bool {
    matches!(
        sig.kind.to_ascii_lowercase().as_str(),
        "response" | "result" | "return"
    )
}

fn is_error_sig(sig: &EventSigInfo) -> bool {
    matches!(
        sig.kind.to_ascii_lowercase().as_str(),
        "error" | "failure" | "err"
    )
}

fn is_request_sig(sig: &EventSigInfo) -> bool {
    matches!(sig.kind.to_ascii_lowercase().as_str(), "request" | "call")
        || (sig.is_decision && !is_response_sig(sig) && !is_error_sig(sig))
}

fn sig_matches_env_action(sig: &EventSigInfo, env_bundle: &CompiledEnvBundle) -> bool {
    let act = env_bundle.env().action();
    let ns_str = act.type_name().to_string();
    let mut parts = ns_str.split("::");
    let ns_match = sig
        .namespace
        .iter()
        .all(|s| parts.next() == Some(s.as_str()))
        && parts.next().is_none();
    ns_match && sig.action == AsRef::<str>::as_ref(act.id())
}

fn collect_contract_relevant_sigs(
    universe: &EventUniverse,
    contract: &crate::session::PlatformContractConfig,
) -> (Vec<usize>, Vec<usize>, Vec<usize>, Vec<usize>) {
    let req_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| is_request_sig(s))
        .map(|s| s.id)
        .collect();
    let resp_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| is_response_sig(s))
        .map(|s| s.id)
        .collect();
    let err_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| is_error_sig(s))
        .map(|s| s.id)
        .collect();

    let mut relevant = BTreeSet::new();
    if contract.require_unique_request_key || contract.require_response_after_allowed_request {
        relevant.extend(req_sigs.iter().copied());
    }
    if contract.require_response_after_allowed_request
        || contract.require_at_most_one_outcome_per_request
    {
        relevant.extend(resp_sigs.iter().copied());
        relevant.extend(err_sigs.iter().copied());
    }
    (
        req_sigs,
        resp_sigs,
        err_sigs,
        relevant.into_iter().collect(),
    )
}

fn path_has_consistent_scalar_sort(universe: &EventUniverse, path: &[String]) -> bool {
    let mut disc: Option<std::mem::Discriminant<TemporalSort>> = None;
    let mut found = false;
    for sig in &universe.signatures {
        if sig.dynamic_any_fields.contains(path) {
            return false;
        }
        if let Some((sort, _)) = sig.fields.get(path) {
            found = true;
            let d = std::mem::discriminant(sort);
            if let Some(prev) = disc
                && prev != d
            {
                return false;
            }
            disc = Some(d);
        }
        for side_map in sig.side_field_sorts.values() {
            if let Some(ss) = side_map.get(path) {
                let d = std::mem::discriminant(ss);
                if let Some(prev) = disc
                    && prev != d
                {
                    return false;
                }
                disc = Some(d);
            }
        }
    }
    found
}

fn build_universe_for_config(
    bundles: &[&CompiledDogwoodBundle],
    req_env: &RequestEnv,
    config: &AnalysisConfig,
) -> EventUniverse {
    let base = EventUniverse::build(bundles, req_env);
    let mut extra: BTreeSet<Vec<String>> = BTreeSet::new();
    if bundles.len() == 2 {
        collect_cross_side_decision_diff_fields(bundles[0], bundles[1], &base, &mut extra);
    }
    let contract = &config.tier2.platform_contract;
    if contract.is_any_enabled() {
        let (req_sigs, resp_sigs, _, relevant_sigs) =
            collect_contract_relevant_sigs(&base, contract);

        let pick_rk = |require_all: bool| -> Option<Vec<String>> {
            CANDIDATE_REQ_KEY_PATHS.iter().find_map(|raw| {
                let owned: Vec<String> = raw.iter().map(|s| (*s).to_string()).collect();
                if !path_has_consistent_scalar_sort(&base, &owned) {
                    return None;
                }
                if require_all {
                    let all_have = relevant_sigs
                        .iter()
                        .all(|&sid| base.signatures[sid].fields.contains_key(&owned));
                    all_have.then_some(owned)
                } else {
                    Some(owned)
                }
            })
        };
        if let Some(rk) = pick_rk(true).or_else(|| pick_rk(false)) {
            extra.insert(rk);
        }

        if contract.require_response_after_allowed_request {
            for &ra in &req_sigs {
                let sa = &base.signatures[ra];
                let has_resp = resp_sigs.iter().any(|&rb| {
                    let sb = &base.signatures[rb];
                    sa.namespace == sb.namespace && sa.action == sb.action
                });
                if !has_resp {
                    continue;
                }
                for path in sa.fields.keys() {
                    if path.first().map(String::as_str) == Some("input")
                        && path_has_consistent_scalar_sort(&base, path)
                    {
                        extra.insert(path.clone());
                    }
                }
            }
        }
    }

    if extra.is_empty() || extra.iter().all(|p| base.tracked_fields.contains_key(p)) {
        return base;
    }
    let extra_vec: Vec<Vec<String>> = extra.into_iter().collect();
    EventUniverse::build_with_extra_fields(bundles, req_env, &extra_vec)
}

fn find_tracked_req_key_field<'a>(
    universe: &'a EventUniverse,
    relevant_sigs: &[usize],
) -> Option<(Vec<String>, &'a TemporalSort)> {
    let all_relevant_declare = |path: &[String]| -> bool {
        relevant_sigs
            .iter()
            .all(|&sid| universe.signatures[sid].fields.contains_key(path))
    };
    if let Some(found) = CANDIDATE_REQ_KEY_PATHS.iter().find_map(|raw_path| {
        let owned: Vec<String> = raw_path.iter().map(|s| (*s).to_string()).collect();
        let sort = universe.tracked_fields.get(&owned)?;
        all_relevant_declare(&owned).then_some((owned, sort))
    }) {
        return Some(found);
    }
    CANDIDATE_REQ_KEY_PATHS.iter().find_map(|raw_path| {
        let owned: Vec<String> = raw_path.iter().map(|s| (*s).to_string()).collect();
        let sort = universe.tracked_fields.get(&owned)?;
        Some((owned, sort))
    })
}

fn emit_guarded_assert(em: &mut SmtEmitter, antecedent: &str, consequent: &str) {
    if antecedent == "false" || consequent == "true" {
        return;
    }
    if antecedent == "true" {
        em.assert(consequent);
    } else if consequent == "false" {
        em.assert(format!("(not {antecedent})"));
    } else {
        em.assert(format!("(=> {antecedent} {consequent})"));
    }
}

/// Emits Tier-3 platform event contract axioms into `em`, requiring policy-evaluated
/// `slot_allowed_smt` terms when `require_response_after_allowed_request` is active,
/// enforcing `same_action` on both `response` and `error` slots, and marking unsupported
/// whenever a required request-key field is missing or can be absent.
pub(crate) fn emit_tier3_platform_contract_axioms(
    meta: &Tier3EncodedMeta,
    universe: &EventUniverse,
    slot_allowed_smt: Option<&[String]>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) {
    let contract = &config.tier2.platform_contract;
    if !contract.is_any_enabled() || meta.slots.is_empty() {
        return;
    }

    let allowed_terms: Option<&[String]> = if contract.require_response_after_allowed_request {
        match slot_allowed_smt {
            Some(terms) if terms.len() == meta.slots.len() => Some(terms),
            _ => {
                em.note_unsupported(
                    "platform_contract: prior request policy decisions not encoded",
                );
                return;
            }
        }
    } else {
        None
    };

    let (req_sigs, resp_sigs, err_sigs, relevant_sigs) =
        collect_contract_relevant_sigs(universe, contract);

    let Some((rk_path, rk_sort)) = find_tracked_req_key_field(universe, &relevant_sigs) else {
        em.note_unsupported("platform_contract: no tracked request-key field in event universe");
        return;
    };
    if let TemporalSort::Entity { allowed_types } = rk_sort
        && allowed_types.len() != 1
    {
        em.note_unsupported(format!(
            "platform_contract: request-key field `{}` has ambiguous multi-type entity sort",
            rk_path.join(".")
        ));
        return;
    }
    let req_key_sort = match rk_sort {
        TemporalSort::Int | TemporalSort::Decimal => "Int",
        TemporalSort::Bool => "Bool",
        TemporalSort::String | TemporalSort::Entity { .. } => "String",
    };

    let rk_is_spliced_io = matches!(
        rk_path.first().map(String::as_str),
        Some("input" | "output")
    );
    for &sid in &relevant_sigs {
        let sig_reachable = meta
            .slots
            .iter()
            .any(|sv| sv.active_var != "false" && sv.event_slot.matches_sig(sid) != "false");
        if !sig_reachable {
            continue;
        }
        let sig = &universe.signatures[sid];
        match sig.fields.get(&rk_path) {
            None => {
                em.note_unsupported(format!(
                    "platform_contract: signature {}::{}::{} lacks request-key field `{}`",
                    sig.namespace.join("::"),
                    sig.action,
                    sig.kind,
                    rk_path.join(".")
                ));
                return;
            }
            Some((_, required)) if rk_is_spliced_io && !*required => {
                em.note_unsupported(format!(
                    "platform_contract: optional request-key field `{}` on {}::{}::{} can be absent",
                    rk_path.join("."),
                    sig.namespace.join("::"),
                    sig.action,
                    sig.kind
                ));
                return;
            }
            Some(_) => {}
        }
    }

    let input_paths: Vec<Vec<String>> = universe
        .tracked_fields
        .keys()
        .filter(|p| p.first().map(String::as_str) == Some("input"))
        .cloned()
        .collect();

    let mut step_vars = Vec::with_capacity(meta.slots.len());
    let mut err_same_action_by_slot: Vec<Vec<(usize, String)>> =
        Vec::with_capacity(meta.slots.len());

    for (j, sv) in meta.slots.iter().enumerate() {
        let disj_sigs = |ids: &[usize]| -> String {
            let parts: Vec<String> = ids
                .iter()
                .map(|&id| sv.event_slot.matches_sig(id))
                .collect();
            let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
            smt_or_many(&refs)
        };
        let is_request = disj_sigs(&req_sigs);
        let is_response = disj_sigs(&resp_sigs);
        let is_error = disj_sigs(&err_sigs);

        let mut role_parts: Vec<&str> = Vec::new();
        if contract.require_unique_request_key || contract.require_response_after_allowed_request {
            role_parts.push(&is_request);
        }
        if contract.require_response_after_allowed_request
            || contract.require_at_most_one_outcome_per_request
        {
            role_parts.push(&is_response);
            role_parts.push(&is_error);
        }
        let role_needs_key = smt_or_many(&role_parts);
        let active_role = smt_and_many(&[&sv.active_var, &role_needs_key]);

        let req_key = em.declare_const(&format!("plat_rk_{j}"), req_key_sort);
        if active_role != "false" {
            let Some(fv) = sv.event_slot.fields.get(&rk_path) else {
                em.note_unsupported(format!(
                    "platform_contract: slot {j} missing tracked request-key field `{}`",
                    rk_path.join(".")
                ));
                return;
            };
            if fv.pres_var == "false" {
                em.note_unsupported(format!(
                    "platform_contract: slot {j} request-key field `{}` is absent",
                    rk_path.join(".")
                ));
                return;
            }
            emit_guarded_assert(em, &active_role, &fv.pres_var);
            emit_guarded_assert(em, &fv.pres_var, &format!("(= {req_key} {})", fv.val_var));
        }

        let allowed = allowed_terms
            .map(|terms| terms[j].clone())
            .unwrap_or_else(|| "false".to_string());

        let is_outcome = smt_or_many(&[&is_response, &is_error]);
        let mut input_eq = Vec::new();
        let mut err_sa_pairs = Vec::new();
        if is_outcome != "false" {
            for (i, prev) in meta.slots.iter().enumerate().take(j) {
                let mut same_action_terms = Vec::new();
                let mut err_sa_terms = Vec::new();
                for &ra in &req_sigs {
                    let sa = &universe.signatures[ra];
                    for &rb in &resp_sigs {
                        let sb = &universe.signatures[rb];
                        if sa.namespace == sb.namespace && sa.action == sb.action {
                            let mi = prev.event_slot.matches_sig(ra);
                            let mj = sv.event_slot.matches_sig(rb);
                            let pair = smt_and_many(&[&mi, &mj]);
                            if pair != "false" {
                                same_action_terms.push(pair);
                            }
                        }
                    }
                    for &eb in &err_sigs {
                        let sb = &universe.signatures[eb];
                        if sa.namespace == sb.namespace && sa.action == sb.action {
                            let mi = prev.event_slot.matches_sig(ra);
                            let mj = sv.event_slot.matches_sig(eb);
                            let pair = smt_and_many(&[&mi, &mj]);
                            if pair != "false" {
                                same_action_terms.push(pair.clone());
                                err_sa_terms.push(pair);
                            }
                        }
                    }
                }
                let sa_refs: Vec<&str> = same_action_terms.iter().map(String::as_str).collect();
                let mut conjuncts = vec![smt_or_many(&sa_refs)];
                if is_error != "false" {
                    let esa_refs: Vec<&str> = err_sa_terms.iter().map(String::as_str).collect();
                    err_sa_pairs.push((i, smt_or_many(&esa_refs)));
                }

                for ip in &input_paths {
                    let (Some(fvi), Some(fvj)) =
                        (prev.event_slot.fields.get(ip), sv.event_slot.fields.get(ip))
                    else {
                        continue;
                    };
                    let decl_i_parts: Vec<String> = req_sigs
                        .iter()
                        .filter(|&&id| universe.signatures[id].fields.contains_key(ip))
                        .map(|&id| prev.event_slot.matches_sig(id))
                        .collect();
                    let decl_j_parts: Vec<String> = resp_sigs
                        .iter()
                        .filter(|&&id| universe.signatures[id].fields.contains_key(ip))
                        .map(|&id| sv.event_slot.matches_sig(id))
                        .collect();
                    let di_refs: Vec<&str> = decl_i_parts.iter().map(String::as_str).collect();
                    let dj_refs: Vec<&str> = decl_j_parts.iter().map(String::as_str).collect();
                    let both_decl = smt_and_many(&[&smt_or_many(&di_refs), &smt_or_many(&dj_refs)]);
                    if both_decl == "false" {
                        continue;
                    }
                    let eq = sym_opt_dom_eq(Some(&fvi.as_sym_val()), Some(&fvj.as_sym_val()));
                    if both_decl == "true" {
                        conjuncts.push(eq);
                    } else if eq != "true" {
                        conjuncts.push(format!("(=> {both_decl} {eq})"));
                    }
                }
                let c_refs: Vec<&str> = conjuncts.iter().map(String::as_str).collect();
                let combined = smt_and_many(&c_refs);
                if combined != "true" {
                    input_eq.push((i, combined));
                }
            }
        }

        err_same_action_by_slot.push(err_sa_pairs);
        step_vars.push(StepPlatformVars {
            active: sv.active_var.clone(),
            is_request,
            is_response,
            is_error,
            allowed,
            req_key,
            input_eq,
        });
    }

    emit_platform_contract_axioms(contract, &step_vars, em);

    // `session::emit_platform_contract_axioms` only joins `input_eq` on `is_response`;
    // also enforce `same_action` directly on `is_error` so an error for action B cannot match
    // a request for action A.
    if contract.require_response_after_allowed_request {
        for (j, sj) in step_vars.iter().enumerate() {
            let err_lhs = smt_and_many(&[&sj.active, &sj.is_error]);
            if err_lhs == "false" {
                continue;
            }
            let mut err_matches = Vec::with_capacity(j);
            for (i, si) in step_vars.iter().enumerate().take(j) {
                let key_eq = format!("(= {} {})", si.req_key, sj.req_key);
                let sa_expr = err_same_action_by_slot[j]
                    .iter()
                    .find(|(src, _)| *src == i)
                    .map(|(_, expr)| expr.as_str())
                    .unwrap_or("false");
                err_matches.push(smt_and_many(&[
                    si.active.as_str(),
                    si.is_request.as_str(),
                    key_eq.as_str(),
                    sa_expr,
                ]));
            }
            let refs: Vec<&str> = err_matches.iter().map(String::as_str).collect();
            emit_guarded_assert(em, &err_lhs, &smt_or_many(&refs));
        }
    }
}

fn find_sig_permit_envs<'a>(
    bundle: &'a CompiledDogwoodBundle,
    sig: &EventSigInfo,
    config: &AnalysisConfig,
) -> Vec<&'a CompiledEnvBundle> {
    if !sig.is_decision {
        return Vec::new();
    }
    let mut matched = Vec::new();
    for env_b in bundle.envs() {
        if !sig_matches_env_action(sig, env_b) {
            continue;
        }
        if *env_b.decision_term(config.decision_mode) == Term::from(false) {
            continue;
        }
        let has_permit = bundle.lowered().as_cedar().policies().any(|p| {
            p.effect() == Effect::Permit
                && env_b.rule_match_term(p.id().as_ref()) != Some(Term::from(false))
        });
        if has_permit {
            matched.push(env_b);
        }
    }
    matched
}

fn term_references_temporal_leaf(term: &Term, ctx_term: &Term, leaf_ids: &BTreeSet<&str>) -> bool {
    if term == ctx_term {
        return !leaf_ids.is_empty();
    }
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => {
            attr.starts_with("__temporal_") || leaf_ids.contains(attr.as_str())
        }
        Term::App { args, .. } => args
            .iter()
            .any(|a| term_references_temporal_leaf(a, ctx_term, leaf_ids)),
        Term::Some(inner) => term_references_temporal_leaf(inner, ctx_term, leaf_ids),
        Term::Set { elts, .. } => elts
            .iter()
            .any(|e| term_references_temporal_leaf(e, ctx_term, leaf_ids)),
        Term::Record(rec) => rec
            .values()
            .any(|v| term_references_temporal_leaf(v, ctx_term, leaf_ids)),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => false,
    }
}

enum CapturedReqEnvDecision<'a> {
    ShortCircuitedFalse,
    Block {
        env_bundle: &'a CompiledEnvBundle,
        plan: Box<CedarAnchorPlan>,
        index: Box<CedarScriptIndex>,
        dec_id: String,
    },
}

struct PreparedSlotBranchSym {
    slot_idx: usize,
    sig_id: usize,
    env_idx: usize,
    allow_sym: String,
}

struct PreparedSinglePlatformContract<'a> {
    combined_prefix: String,
    all_literals: BTreeSet<(String, String)>,
    per_slot_blocks: Vec<BTreeMap<usize, Vec<CapturedReqEnvDecision<'a>>>>,
    relaxed_req_sigs: BTreeSet<usize>,
    /// `true` when every response signature's request action is relaxed, so passing `None`
    /// triggers `note_unsupported` directly without unnecessary SMT encoding.
    all_responses_relaxed: bool,
    /// Set when any prior request block failed Cedar SMT capture due to unsupported Unicode (`> 0x2FFFF`).
    unsupported_reason: Option<String>,
}

async fn prepare_single_platform_contract_blocks<'a>(
    ctx: &SingleSideCtx<'a>,
    history_k: usize,
    config: &AnalysisConfig,
) -> Result<Option<PreparedSinglePlatformContract<'a>>> {
    if !config
        .tier2
        .platform_contract
        .require_response_after_allowed_request
    {
        return Ok(None);
    }

    let (req_sigs, resp_sigs, _, _) =
        collect_contract_relevant_sigs(ctx.universe, &config.tier2.platform_contract);
    let leaf_ids: BTreeSet<&str> = ctx
        .bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();

    let mut static_permit_envs: BTreeMap<usize, Vec<&'a CompiledEnvBundle>> = BTreeMap::new();
    let mut relaxed_req_sigs: BTreeSet<usize> = BTreeSet::new();

    for &sig_id in &req_sigs {
        let sig = &ctx.universe.signatures[sig_id];
        let has_matching_resp = resp_sigs.iter().any(|&rb| {
            let sb = &ctx.universe.signatures[rb];
            sig.namespace == sb.namespace && sig.action == sb.action
        });
        if !has_matching_resp {
            continue;
        }
        let permit_envs = find_sig_permit_envs(ctx.bundle, sig, config);
        if permit_envs.is_empty() {
            continue;
        }
        let all_static_exact = config.mirror == MirrorMode::Strict
            && permit_envs.iter().all(|env_b| {
                let dec_term = env_b.decision_term(config.decision_mode);
                let has_temp = term_references_temporal_leaf(
                    dec_term,
                    &env_b.symenv().request.context,
                    &leaf_ids,
                );
                let tier = env_provider_tier(ctx.bundle, env_b, config);
                !has_temp && provider_tier_is_exact(tier)
            });
        if !all_static_exact {
            relaxed_req_sigs.insert(sig_id);
            continue;
        }
        static_permit_envs.insert(sig_id, permit_envs);
    }

    let all_responses_relaxed = !resp_sigs.is_empty()
        && resp_sigs.iter().all(|&rb| {
            let sb = &ctx.universe.signatures[rb];
            let matching_reqs: Vec<usize> = req_sigs
                .iter()
                .copied()
                .filter(|&ra| {
                    let sa = &ctx.universe.signatures[ra];
                    sa.namespace == sb.namespace && sa.action == sb.action
                })
                .collect();
            !matching_reqs.is_empty()
                && matching_reqs
                    .iter()
                    .all(|ra| relaxed_req_sigs.contains(ra) && !static_permit_envs.contains_key(ra))
        });

    let mut combined_prefix = ctx.cedar_prefix.to_string();
    let mut all_literals = ctx.literal_entities.clone();
    let mut per_slot_blocks: Vec<BTreeMap<usize, Vec<CapturedReqEnvDecision<'a>>>> =
        (0..history_k).map(|_| BTreeMap::new()).collect();

    if history_k > 0 && !all_responses_relaxed && !static_permit_envs.is_empty() {
        struct PlatEnvTemplate<'b> {
            env_bundle: &'b CompiledEnvBundle,
            plan: CedarAnchorPlan,
            items: Vec<TopLevelItem>,
            dec_id: String,
        }

        let extra_ctx = collect_pin_context_paths(ctx.universe);
        let mut templates: BTreeMap<usize, Vec<Option<PlatEnvTemplate<'a>>>> = BTreeMap::new();
        for (&sig_id, envs) in &static_permit_envs {
            let mut tpl_entries = Vec::with_capacity(envs.len());
            for (env_idx, &req_env) in envs.iter().enumerate() {
                let dec_term = req_env.decision_term(config.decision_mode);
                if *dec_term == Term::from(false) {
                    tpl_entries.push(None);
                    continue;
                }
                let mut plan = build_cedar_anchor_plan(
                    ctx.bundle,
                    req_env,
                    &extra_ctx,
                    &BTreeSet::new(),
                    true,
                );
                let dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}platdec_{sig_id}_{env_idx}");
                plan.asserts.push(term_factory::eq(
                    Term::Var(TermVar {
                        id: SmolStr::new(&dec_id),
                        ty: TermType::Bool,
                    }),
                    dec_term.clone(),
                ));
                let cap = capture_cedar_block(
                    req_env.build_query_asserts(plan.asserts.clone()),
                    req_env.symenv(),
                )
                .await?;
                if let Some(reason) = cap.short_circuited_unsupported {
                    return Ok(Some(PreparedSinglePlatformContract {
                        combined_prefix,
                        all_literals,
                        per_slot_blocks,
                        relaxed_req_sigs,
                        all_responses_relaxed: true,
                        unsupported_reason: Some(reason),
                    }));
                }
                if cap.short_circuited_unsat {
                    tpl_entries.push(None);
                    continue;
                }
                tpl_entries.push(Some(PlatEnvTemplate {
                    env_bundle: req_env,
                    plan,
                    items: cap.items,
                    dec_id,
                }));
            }
            templates.insert(sig_id, tpl_entries);
        }

        let mut builtins = ctx.base_builtins.clone();
        let vs = ctx.bundle.augmented_schema().as_ref();
        for (slot_idx, slot_map) in per_slot_blocks.iter_mut().enumerate() {
            for (&sig_id, tpl_entries) in &templates {
                let mut entries = Vec::with_capacity(tpl_entries.len());
                for (env_idx, tpl_opt) in tpl_entries.iter().enumerate() {
                    let Some(tpl) = tpl_opt else {
                        entries.push(CapturedReqEnvDecision::ShortCircuitedFalse);
                        continue;
                    };
                    let prefix = format!("plat{slot_idx}_{sig_id}_{env_idx}_");
                    let items = rename_cedar_block(&tpl.items, &prefix, &mut builtins);
                    let idx = index_cedar_items_with_schema(&items, vs);
                    all_literals.extend(collect_literal_entities_from_items(&items, &idx));
                    combined_prefix.push_str(&render_items(&items));
                    entries.push(CapturedReqEnvDecision::Block {
                        env_bundle: tpl.env_bundle,
                        plan: Box::new(tpl.plan.clone()),
                        index: Box::new(idx),
                        dec_id: tpl.dec_id.clone(),
                    });
                }
                slot_map.insert(sig_id, entries);
            }
        }
    }

    Ok(Some(PreparedSinglePlatformContract {
        combined_prefix,
        all_literals,
        per_slot_blocks,
        relaxed_req_sigs,
        all_responses_relaxed,
        unsupported_reason: None,
    }))
}

fn build_single_slot_allowed_terms(
    ctx: &SingleSideCtx<'_>,
    meta: &Tier3EncodedMeta,
    prepared: &PreparedSinglePlatformContract<'_>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> (
    Option<Vec<String>>,
    BTreeSet<usize>,
    Vec<PreparedSlotBranchSym>,
) {
    if prepared.all_responses_relaxed {
        return (None, prepared.relaxed_req_sigs.clone(), Vec::new());
    }
    let cp_path = vec!["callerPrincipal".to_string()];
    let cr_path = vec!["callerResource".to_string()];
    let vs = ctx.bundle.augmented_schema().as_ref();
    let req_sigs: Vec<usize> = ctx
        .universe
        .signatures
        .iter()
        .filter(|s| is_request_sig(s))
        .map(|s| s.id)
        .collect();
    let mut extra_relaxed = prepared.relaxed_req_sigs.clone();
    let mut slot_terms = Vec::with_capacity(meta.slots.len());
    let mut branch_syms: Vec<PreparedSlotBranchSym> = Vec::new();

    for (j, sv) in meta.slots.iter().enumerate() {
        let Some(slot_map) = prepared.per_slot_blocks.get(j) else {
            // Terminal slot `k` has no subsequent step `j' > k`, so `allowed` is never queried.
            slot_terms.push("false".to_string());
            continue;
        };
        let slot = &sv.event_slot;
        let cp_fv = slot.fields.get(&cp_path);
        let cr_fv = slot.fields.get(&cr_path);
        let mut sig_disj: Vec<String> = Vec::new();

        for &sig_id in &req_sigs {
            let match_sig = slot.matches_sig(sig_id);
            if match_sig == "false" {
                continue;
            }
            if let Some(entries) = slot_map.get(&sig_id) {
                let sig = &ctx.universe.signatures[sig_id];
                let pins = sig.side_pins.first().map(Vec::as_slice).unwrap_or(&[]);
                let mut branch_allows = Vec::new();
                for (env_idx, entry) in entries.iter().enumerate() {
                    let CapturedReqEnvDecision::Block {
                        env_bundle: _,
                        plan,
                        index,
                        dec_id,
                    } = entry
                    else {
                        continue;
                    };
                    let Some((dec_smt, _)) = index.var_smt(dec_id) else {
                        extra_relaxed.insert(sig_id);
                        branch_allows.push("true".to_string());
                        continue;
                    };
                    add_root_value_queries(plan, index, &prepared.all_literals, em);
                    let req_bridge = CedarBridge::build(plan, index, em);
                    // Per `dogwood_language::api::decide_at`, each decision event supplies its own
                    // independent entity store (`event.data().entities`), so attributes and parent
                    // memberships may change across timepoints and must not be bridged globally.
                    let req_prov = emit_provider_constraints(
                        &[(ctx.bundle, &req_bridge, index)],
                        None,
                        config,
                        em,
                    );
                    if req_prov.iter().any(|b| !b.compiled && !b.out_is_optional) {
                        extra_relaxed.insert(sig_id);
                    }

                    // Strictly bridge only explicit symmetric `sig.side_pins` targets and default
                    // unpinned `callerPrincipal` / `callerResource` mirrors under `MirrorMode::Strict`.
                    // Asymmetric scope pins (e.g., `principal.delegate`) and unpinned `input.*` fields
                    // stay free over schema-valid values and are decoded for native replay.
                    let mut pinned_fields: BTreeSet<&[String]> = BTreeSet::new();
                    let mut conds: Vec<String> = Vec::new();
                    for pin in pins {
                        let fpath = pin.field_path();
                        pinned_fields.insert(fpath);
                        let Some(fv) = slot.fields.get(fpath) else {
                            continue;
                        };
                        conds.push(fv.pres_var.clone());
                        match (pin.root(), pin.target_path()) {
                            (EventPinRoot::Scope, [r]) if r == "principal" => {
                                if let Some(tv) = &fv.ty_var {
                                    conds.push(format!("(= {tv} {})", smt_str(&plan.principal_ty)));
                                }
                                conds.push(sym_dom_eq(&req_bridge.principal, &fv.as_sym_val()));
                            }
                            (EventPinRoot::Scope, [r]) if r == "resource" => {
                                if let Some(tv) = &fv.ty_var {
                                    conds.push(format!("(= {tv} {})", smt_str(&plan.resource_ty)));
                                }
                                conds.push(sym_dom_eq(&req_bridge.resource, &fv.as_sym_val()));
                            }
                            (EventPinRoot::Scope, _) => {}
                            (EventPinRoot::Context, tpath) => {
                                if plan.context_paths.contains_key(tpath) {
                                    let req_val = req_bridge.resolve_context_path(tpath);
                                    if req_val.unsupported_reason().is_none() {
                                        if let crate::encoder::SymPayload::Int { smt, .. } =
                                            &req_val.payload
                                        {
                                            em.prefer_int2bv_bridge(smt);
                                        }
                                        conds.push(sym_dom_eq(&req_val, &fv.as_sym_val()));
                                    }
                                } else if lookup_action_context_valtype(
                                    vs,
                                    &sig.namespace,
                                    &sig.action,
                                    tpath,
                                )
                                .is_none()
                                {
                                    conds.push("false".to_string());
                                }
                            }
                        }
                    }

                    for (scope_path, scope_fv, scope_ty, scope_val) in [
                        (&cp_path, cp_fv, &plan.principal_ty, &req_bridge.principal),
                        (&cr_path, cr_fv, &plan.resource_ty, &req_bridge.resource),
                    ] {
                        if sig.fields.contains_key(scope_path)
                            && !pinned_fields.contains(&scope_path.as_slice())
                        {
                            if let Some(fv) = scope_fv {
                                // Decision events returning `Allow` always carry a scope entity, so
                                // unpinned declared `callerPrincipal`/`callerResource` must be present
                                // under `MirrorMode::Strict` rather than wildcard-matching via `not pres`.
                                conds.push(fv.pres_var.clone());
                                if let Some(tv) = &fv.ty_var {
                                    conds.push(format!("(= {tv} {})", smt_str(scope_ty)));
                                }
                                conds.push(sym_dom_eq(scope_val, &fv.as_sym_val()));
                            } else {
                                extra_relaxed.insert(sig_id);
                            }
                        }
                    }

                    let errs: Vec<&str> = req_prov
                        .iter()
                        .filter(|b| !b.out_is_optional)
                        .filter_map(|b| b.out_err_smt.as_deref())
                        .filter(|&e| e != "false")
                        .collect();
                    let any_err = smt_or_many(&errs);
                    conds.push(dec_smt.to_string());
                    if any_err != "false" {
                        conds.push(format!("(not {any_err})"));
                    }
                    let cond_refs: Vec<&str> = conds.iter().map(String::as_str).collect();
                    let raw_allow = smt_and_many(&cond_refs);
                    let allow_sym = em.define_fun(
                        &format!("plat_allow_{j}_{sig_id}_{env_idx}"),
                        "Bool",
                        &raw_allow,
                    );
                    if allow_sym != "true" && allow_sym != "false" {
                        em.query_value(allow_sym.clone());
                    }
                    branch_syms.push(PreparedSlotBranchSym {
                        slot_idx: j,
                        sig_id,
                        env_idx,
                        allow_sym: allow_sym.clone(),
                    });
                    branch_allows.push(allow_sym);
                }
                let b_refs: Vec<&str> = branch_allows.iter().map(String::as_str).collect();
                let sig_allow = smt_or_many(&b_refs);
                if sig_allow != "false" {
                    sig_disj.push(smt_and_many(&[&match_sig, &sig_allow]));
                }
            } else if extra_relaxed.contains(&sig_id) {
                sig_disj.push(match_sig);
            }
        }
        let s_refs: Vec<&str> = sig_disj.iter().map(String::as_str).collect();
        slot_terms.push(smt_or_many(&s_refs));
    }

    (Some(slot_terms), extra_relaxed, branch_syms)
}

fn normalize_extracted_key(sort: &TemporalSort, raw: &str) -> String {
    let trimmed = raw.trim();
    match sort {
        TemporalSort::Int | TemporalSort::Decimal => decode_smt_int(trimmed)
            .map(|n| n.to_string())
            .unwrap_or_else(|| trimmed.to_string()),
        _ => trimmed.to_string(),
    }
}

fn verify_concrete_platform_contract_responses(
    meta: &Tier3EncodedMeta,
    extracted: &BTreeMap<String, String>,
    universe: &EventUniverse,
    relaxed_req_sigs: &BTreeSet<usize>,
    step_decisions: &[Option<DecisionKind>],
    config: &AnalysisConfig,
) -> bool {
    let contract = &config.tier2.platform_contract;
    if !contract.require_response_after_allowed_request {
        return true;
    }
    let (_, _, _, relevant_sigs) = collect_contract_relevant_sigs(universe, contract);
    let rk_info = find_tracked_req_key_field(universe, &relevant_sigs);
    let last_idx = meta.slots.len().saturating_sub(1);
    let mut active_slots: Vec<(&EventSigInfo, Option<String>, Option<DecisionKind>)> = Vec::new();
    let mut ev_idx = 0usize;

    for (idx, sv) in meta.slots.iter().enumerate() {
        let is_cur = idx == last_idx;
        if !is_cur {
            let active = extracted
                .get(&sv.active_var)
                .is_some_and(|s| s.trim() == "true");
            if !active {
                continue;
            }
        }
        let sig_id = match sv.event_slot.fixed_sig {
            Some(id) => id,
            None => extracted
                .get(&sv.event_slot.sig_var)
                .and_then(|s| decode_smt_int(s))
                .map(|v| v.max(0) as usize)
                .unwrap_or(0),
        };
        let Some(sig) = universe.signatures.get(sig_id) else {
            return false;
        };
        let rk_val = rk_info.as_ref().and_then(|(path, _)| {
            let fv = sv.event_slot.fields.get(path)?;
            let pres = extracted
                .get(&fv.pres_var)
                .is_some_and(|s| s.trim() == "true");
            if !pres {
                return None;
            }
            extracted
                .get(&fv.val_var)
                .map(|raw| normalize_extracted_key(&fv.sort, raw))
        });
        let dec = step_decisions.get(ev_idx).copied().flatten();
        ev_idx += 1;

        if is_response_sig(sig) {
            let any_relaxed = universe.signatures.iter().any(|rs| {
                is_request_sig(rs)
                    && rs.namespace == sig.namespace
                    && rs.action == sig.action
                    && relaxed_req_sigs.contains(&rs.id)
            });
            if any_relaxed {
                return false;
            }
            let Some(ref cur_rk) = rk_val else {
                return false;
            };
            let matched = active_slots.iter().any(|(prev_sig, prev_rk, prev_dec)| {
                is_request_sig(prev_sig)
                    && prev_sig.namespace == sig.namespace
                    && prev_sig.action == sig.action
                    && prev_rk.as_deref() == Some(cur_rk.as_str())
                    && *prev_dec == Some(DecisionKind::Allow)
            });
            if !matched {
                return false;
            }
        }
        active_slots.push((sig, rk_val, dec));
    }
    true
}

fn dual_platform_contract_slot_allowed(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    num_slots: usize,
    config: &AnalysisConfig,
) -> Option<Vec<String>> {
    let contract = &config.tier2.platform_contract;
    if !contract.require_response_after_allowed_request {
        return None;
    }
    let (req_sigs, resp_sigs, _, _) = collect_contract_relevant_sigs(universe, contract);
    for &ra in &req_sigs {
        let sa = &universe.signatures[ra];
        let has_resp = resp_sigs.iter().any(|&rb| {
            let sb = &universe.signatures[rb];
            sa.namespace == sb.namespace && sa.action == sb.action
        });
        if !has_resp {
            continue;
        }
        if !find_sig_permit_envs(lhs, sa, config).is_empty()
            || !find_sig_permit_envs(rhs, sa, config).is_empty()
        {
            return None;
        }
    }
    Some(vec!["false".to_string(); num_slots])
}

fn eval_provider_arg_concrete_smt(arg: &ProviderArg, cedar: &DecodedCedarState) -> Option<String> {
    match arg {
        ProviderArg::Bool(b) => Some(b.to_string()),
        ProviderArg::Integer(n) => Some(format!("(_ bv{} 64)", *n as u64)),
        ProviderArg::String(s) => (!has_unsupported_smt_unicode(s)).then(|| smt_str(s)),
        ProviderArg::Field(raw) => {
            let val = match normalize_provider_arg_path(raw) {
                ProviderArgPath::Principal(tail) => {
                    if tail.is_empty() {
                        return None;
                    }
                    lookup_entity_attr_path(cedar, &cedar.principal, &tail)?
                }
                ProviderArgPath::Resource(tail) => {
                    if tail.is_empty() {
                        return None;
                    }
                    lookup_entity_attr_path(cedar, &cedar.resource, &tail)?
                }
                ProviderArgPath::Context {
                    nested,
                    fallback_top_key,
                } => {
                    if let Some(v) = lookup_nested_path(&cedar.request_context, &nested) {
                        v.clone()
                    } else {
                        let k = fallback_top_key?;
                        lookup_nested_path(&cedar.request_context, &[k])?.clone()
                    }
                }
            };
            match val {
                Value::Bool(b) => Some(b.to_string()),
                Value::Int(n) => Some(format!("(_ bv{} 64)", n as u64)),
                Value::String(s) => (!has_unsupported_smt_unicode(&s)).then(|| smt_str(&s)),
                _ => None,
            }
        }
        ProviderArg::Decimal(_) | ProviderArg::Set(_) => None,
    }
}

fn json_decimal_to_scaled_i64(val: &serde_json::Value) -> Option<i64> {
    if let Some(obj) = val.as_object()
        && let Some(extn) = obj.get("__extn").and_then(serde_json::Value::as_object)
        && extn.get("fn").and_then(serde_json::Value::as_str) == Some("decimal")
        && let Some(arg) = extn.get("arg").and_then(serde_json::Value::as_str)
    {
        return parse_decimal_scaled(arg);
    }
    if let Some(s) = val.as_str() {
        if let Some(inner) = s
            .strip_prefix("decimal(\"")
            .and_then(|r| r.strip_suffix("\")"))
        {
            return parse_decimal_scaled(inner);
        }
        return parse_decimal_scaled(s);
    }
    None
}

fn json_provider_out_to_smt(val: &serde_json::Value, out_ty: &TermType) -> Option<String> {
    match out_ty {
        TermType::Bool => val.as_bool().map(|b| b.to_string()),
        TermType::String => val
            .as_str()
            .filter(|s| !has_unsupported_smt_unicode(s))
            .map(smt_str),
        TermType::Bitvec { n } if n.get() == 64 => {
            val.as_i64().map(|n| format!("(_ bv{} 64)", n as u64))
        }
        TermType::Ext {
            xty: cedar_policy_symcc::type_abbrevs::ExtType::Decimal,
        } => json_decimal_to_scaled_i64(val).map(|scaled| format!("(_ bv{} 64)", scaled as u64)),
        _ => None,
    }
}

/// Populates `pointwise_out_smt` as `(decimalVal <out>)` for `Decimal` provider outputs
/// when `emit_provider_constraints` leaves it `None`, emitting any cached pointwise axioms.
fn enrich_decimal_pointwise_bindings(
    bindings: &mut [ProviderCallBinding],
    bridges: &[&CedarBridge],
    pointwise_cache: Option<&PointwiseProviderCache>,
    em: &mut SmtEmitter,
) {
    for b in bindings.iter_mut() {
        if b.compiled || b.pointwise_out_smt.is_some() {
            continue;
        }
        if !matches!(
            b.out_ty,
            TermType::Ext {
                xty: cedar_policy_symcc::type_abbrevs::ExtType::Decimal,
            }
        ) {
            continue;
        }
        let Some(bridge) = bridges.get(b.side_idx) else {
            continue;
        };
        let Some((out_smt, _)) = bridge.provider_smt.get(&b.provider_id) else {
            continue;
        };
        let out_dom = format!("(decimalVal {out_smt})");
        if b.pointwise_args_supported
            && let Some(cache) = pointwise_cache
        {
            cache.emit_axioms(&b.identity, &b.pointwise_arg_smts, &out_dom, None, em);
        }
        b.pointwise_out_smt = Some(out_dom);
    }
}

/// A concrete deterministic-provider input tuple `(provider_id, arg_smts)` observed to fail closed
/// before entering Cedar during replay.
type ProviderErrorBlock = Vec<(String, Vec<String>)>;

fn format_provider_error_block_premise(
    block: &[(String, Vec<String>)],
    bindings: &[ProviderCallBinding],
) -> Option<String> {
    let mut eqs = Vec::new();
    for (pid, arg_vals) in block {
        let b = bindings
            .iter()
            .find(|cand| cand.provider_id == *pid && cand.pointwise_args_supported)?;
        if b.pointwise_arg_smts.len() != arg_vals.len() {
            return None;
        }
        for (call_a, lit_a) in b.pointwise_arg_smts.iter().zip(arg_vals.iter()) {
            if has_unsupported_smt_unicode(lit_a) {
                return None;
            }
            eqs.push(format!("(= {call_a} {lit_a})"));
        }
    }
    let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
    Some(smt_and_many(&refs))
}

fn emit_provider_error_blocks(
    bindings: &[ProviderCallBinding],
    error_blocks: &[ProviderErrorBlock],
    em: &mut SmtEmitter,
) {
    for block in error_blocks {
        let Some(prem) = format_provider_error_block_premise(block, bindings) else {
            continue;
        };
        if prem == "true" {
            em.assert("false");
        } else {
            em.assert(format!("(not {prem})"));
        }
    }
}

fn error_matches_provider_key(msg: &str, key: &str) -> bool {
    let check_after = |rest: &str| {
        rest.strip_prefix(key)
            .and_then(|after| after.strip_prefix('`'))
            .is_some_and(|tail| {
                tail.is_empty()
                    || tail.starts_with(':')
                    || tail.starts_with(' ')
                    || tail.starts_with('.')
                    || tail.starts_with('[')
            })
    };
    msg.strip_prefix("provider `").is_some_and(check_after)
        || msg
            .strip_prefix("nonconforming provider output: the output of `")
            .is_some_and(check_after)
        || msg
            .strip_prefix("nonconforming provider output: `")
            .is_some_and(check_after)
}

#[allow(clippy::too_many_arguments)]
fn record_pointwise_observations(
    bundle: &CompiledDogwoodBundle,
    bindings: &[ProviderCallBinding],
    cedar: &DecodedCedarState,
    prov_obs: &BTreeMap<String, serde_json::Value>,
    entered_cedar: bool,
    last_event_conformed: bool,
    last_response_errors: &[String],
    allow_error_blocking: bool,
    cache: &mut PointwiseProviderCache,
    error_blocks: &mut Vec<ProviderErrorBlock>,
) -> bool {
    let total_used = |c: &PointwiseProviderCache, eb: &[ProviderErrorBlock]| {
        c.rounds_used().saturating_add(eb.len())
    };
    let max_rounds = cache.max_rounds();
    let mut added = false;

    for b in bindings {
        if b.compiled || !b.pointwise_args_supported || b.pointwise_out_smt.is_none() {
            continue;
        }
        if total_used(cache, error_blocks) >= max_rounds {
            break;
        }
        let Some(pf) = bundle
            .lowered()
            .provider_fields()
            .find(|p| p.id == b.provider_id)
        else {
            continue;
        };
        let is_det_rhai = pf
            .declaration
            .as_ref()
            .and_then(|d| d.implementation.as_ref())
            .is_some_and(|imp| matches!(imp, Implementation::Rhai { .. }));
        if !is_det_rhai {
            continue;
        }
        let arg_smts_opt: Option<Vec<String>> = pf
            .invocation
            .args
            .iter()
            .chain(pf.methods.iter().flat_map(|m| m.args.iter()))
            .map(|a| eval_provider_arg_concrete_smt(a, cedar))
            .collect();
        let Some(arg_smts) = arg_smts_opt else {
            continue;
        };
        if arg_smts.len() != b.pointwise_arg_smts.len() {
            continue;
        }
        if let Some(json_val) = prov_obs.get(&pf.id)
            && let Some(val_smt) = json_provider_out_to_smt(json_val, &b.out_ty)
            && cache.record(PointwiseObservation {
                impl_identity: b.identity.clone(),
                arg_smts,
                result: PointwiseResult::Value(val_smt),
            })
        {
            added = true;
        }
    }

    // Only emit pointwise error-blocking lemmas when native replay failed before Cedar with an
    // explicit provider evaluation or provider output conformance diagnostic (never on
    // `build_entities`, `request_nonconformance`, `request_scope`, or temporal errors).
    let has_provider_error = last_response_errors
        .iter()
        .any(|msg| is_provider_eval_error(msg));
    if !added
        && !entered_cedar
        && last_event_conformed
        && has_provider_error
        && allow_error_blocking
        && total_used(cache, error_blocks) < max_rounds
    {
        let uncompiled_non_opt: Vec<&ProviderCallBinding> = bindings
            .iter()
            .filter(|b| !b.compiled && !b.out_is_optional)
            .collect();
        let matching_pfs: Vec<&ProviderField> = bundle
            .lowered()
            .provider_fields()
            .filter(|pf| {
                let key = pf.invocation.key();
                last_response_errors
                    .iter()
                    .any(|msg| error_matches_provider_key(msg, &key))
            })
            .collect();
        let all_matching_uncompiled = !matching_pfs.is_empty()
            && matching_pfs
                .iter()
                .all(|pf| uncompiled_non_opt.iter().any(|u| u.provider_id == pf.id));
        let targets: Vec<&ProviderCallBinding> = if all_matching_uncompiled {
            uncompiled_non_opt
                .into_iter()
                .filter(|b| matching_pfs.iter().any(|pf| pf.id == b.provider_id))
                .collect()
        } else {
            Vec::new()
        };
        if !targets.is_empty() {
            let mut tuple: ProviderErrorBlock = Vec::with_capacity(targets.len());
            let mut all_det_supported = true;
            for b in &targets {
                if !b.pointwise_args_supported {
                    all_det_supported = false;
                    break;
                }
                let Some(pf) = bundle
                    .lowered()
                    .provider_fields()
                    .find(|p| p.id == b.provider_id)
                else {
                    all_det_supported = false;
                    break;
                };
                let is_det_rhai = pf
                    .declaration
                    .as_ref()
                    .and_then(|d| d.implementation.as_ref())
                    .is_some_and(|imp| matches!(imp, Implementation::Rhai { .. }));
                if !is_det_rhai {
                    all_det_supported = false;
                    break;
                }
                let arg_smts_opt: Option<Vec<String>> = pf
                    .invocation
                    .args
                    .iter()
                    .chain(pf.methods.iter().flat_map(|m| m.args.iter()))
                    .map(|a| eval_provider_arg_concrete_smt(a, cedar))
                    .collect();
                let Some(arg_smts) = arg_smts_opt else {
                    all_det_supported = false;
                    break;
                };
                if arg_smts.len() != b.pointwise_arg_smts.len() {
                    all_det_supported = false;
                    break;
                }
                tuple.push((b.provider_id.clone(), arg_smts));
            }
            if all_det_supported {
                if targets.len() == 1 && targets[0].pointwise_out_smt.is_some() {
                    let b = targets[0];
                    if let Some((_, arg_smts)) = tuple.into_iter().next()
                        && cache.record(PointwiseObservation {
                            impl_identity: b.identity.clone(),
                            arg_smts,
                            result: PointwiseResult::Error,
                        })
                    {
                        added = true;
                    }
                } else if !error_blocks.contains(&tuple) {
                    error_blocks.push(tuple);
                    added = true;
                }
            }
        }
    }

    added
}

pub(crate) fn render_items(items: &[TopLevelItem]) -> String {
    let mut out = String::new();
    for item in items {
        if let Some(c) = &item.comment {
            out.push_str("; ");
            out.push_str(c);
            out.push('\n');
        }
        out.push_str(&item.expr.render());
        out.push('\n');
    }
    out
}

pub(crate) fn add_root_value_queries(
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    em: &mut SmtEmitter,
) {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut push = |expr: String| {
        if seen.insert(expr.clone()) {
            em.query_value(expr);
        }
    };
    for anchor in [&plan.principal_var, &plan.resource_var, &plan.context_var] {
        if let Some((smt, _)) = index.var_smt(anchor) {
            push(smt.to_string());
        }
    }
    // 同帧查询 principal、resource 与全部策略字面实体的 attrs / ancs，避免依赖模型默认分支解析。
    let mut entity_exprs: Vec<(String, String)> = Vec::new();
    if let Some((p_smt, _)) = index.var_smt(&plan.principal_var) {
        entity_exprs.push((plan.principal_ty.clone(), p_smt.to_string()));
    }
    if let Some((r_smt, _)) = index.var_smt(&plan.resource_var) {
        entity_exprs.push((plan.resource_ty.clone(), r_smt.to_string()));
    }
    for (ety, eid) in literal_entities {
        if let Some(lit) = entity_literal_smt(ety, eid, index) {
            entity_exprs.push((ety.clone(), lit));
        }
    }
    for (ety, ent_smt) in entity_exprs {
        let attrs_key = format!("attrs[{ety}]");
        if let Some(uuf) = index.uufs_by_id.get(&attrs_key) {
            push(format!("({} {ent_smt})", uuf.smt_name));
        }
        let anc_prefix = format!("ancs[{ety}, ");
        for (uuf_id, uuf) in &index.uufs_by_id {
            if uuf_id.starts_with(&anc_prefix) {
                push(format!("({} {ent_smt})", uuf.smt_name));
            }
        }
    }
}

pub(crate) fn values_to_map(pairs: &[(String, String)]) -> BTreeMap<String, String> {
    pairs.iter().cloned().collect()
}

/// 在单个 `RequestEnv` 上求解自定义 Cedar `Term` 断言（供高层 API 与 Phase 4 `DualOracle` 复用）。
pub async fn solve_env_custom_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    query: &CustomEnvQuery,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let polarities = all_leaves_bipolar(bundle.executable_leaves());
    let (outcome, _) =
        solve_env_custom_query_internal(bundle, env_bundle, query, &[], &polarities, false, config)
            .await?;
    Ok(outcome)
}

/// 在单个 `RequestEnv` 上求解带布尔假设项 `assumption_terms` 的自定义断言，
/// 返回 `(CheckOutcome, UnsatCoreStatus)`，供 SA 核制导 `Refine` 严格区分空核与解析失败。
pub async fn solve_env_custom_query_with_core(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    base_query: &CustomEnvQuery,
    assumption_terms: &[(String, Term)],
    config: &AnalysisConfig,
) -> Result<(CheckOutcome, crate::session::UnsatCoreStatus)> {
    if assumption_terms.is_empty() {
        let outcome = solve_env_custom_query(bundle, env_bundle, base_query, config).await?;
        return Ok((outcome, unavailable_core("no assumptions supplied")));
    }
    let polarities = all_leaves_bipolar(bundle.executable_leaves());
    solve_env_custom_query_internal(
        bundle,
        env_bundle,
        base_query,
        assumption_terms,
        &polarities,
        false,
        config,
    )
    .await
}

/// Output returned by [`solve_env_custom_query_with_session`].
#[derive(Debug, Clone)]
pub struct CustomQuerySessionOutput {
    pub outcome: CheckOutcome,
    pub core_status: UnsatCoreStatus,
    /// Model truth values for the session's pre-registered boolean `Term`s (aligned 1-to-1 with
    /// `registered_bool_terms` passed to [`EnvCustomQuerySession::new`]) when
    /// `probe_registered_bools` was `true` and the query returned `Counterexample`; empty
    /// otherwise.
    pub probed_bools: Vec<Option<bool>>,
}

#[derive(Debug, Clone)]
enum RegisteredBoolLit {
    Const(bool),
    Smt(String),
    Missing,
}

#[derive(Debug)]
struct ZeroHistoryBase {
    k0_lit: String,
    k0_meta: Tier3EncodedMeta,
    k0_value_queries: Vec<String>,
}

#[derive(Debug)]
struct ReadySessionBase {
    anchor_plan: CedarAnchorPlan,
    cedar_index: CedarScriptIndex,
    literal_entities: BTreeSet<(String, String)>,
    base_builtins: BTreeSet<String>,
    cedar_prefix: String,
    compiled_cedar_base: CompiledBaseScript,
    root_value_queries: Vec<String>,
    registered_value_queries: Vec<String>,
    base_prov_bindings: Vec<ProviderCallBinding>,
    prov_ok_lit: Option<String>,
    base_unsupported: Option<String>,
    zero_hist: Option<ZeroHistoryBase>,
    zero_hist_unsupported: Option<String>,
    inc_session: EnvIncrementalSession,
}

#[derive(Debug)]
enum SessionBaseState {
    NoDecisionSig,
    ShortCircuitedUnsat,
    ShortCircuitedUnsupported(String),
    Ready(Box<ReadySessionBase>),
}

/// Persistent per-`(bundle, env)` incremental solver session for repeated custom `Term` queries
/// (such as stratified abstraction cube probes and model-driven witness lifting).
///
/// Pre-compiles and loads the base Cedar SMT preamble, `CedarBridge`, provider constraints,
/// optional Tier-1 over-approximation, and an indexed table of boolean `Term` literals ONCE into a
/// persistent [`EnvIncrementalSession`], executing pure-static and Tier-1 probes inside
/// `(push 1) ... (check-sat-assuming (...)) ... (pop 1)` with shared [`ScopedCoreCache`] reuse and
/// automatic fallback to a non-incremental [`JoinedProxySolver`] on incremental `Unknown`.
#[derive(Debug)]
pub struct EnvCustomQuerySession {
    env_summary: RequestEnvSummary,
    universe: EventUniverse,
    tier_cert: TierCertificate,
    polarities: BTreeMap<String, LeafPolarity>,
    provider_tier: ProviderModelTier,
    has_leaves: bool,
    base_scope_key: CoreScopeKey,
    base_tier2: Tier2Config,
    base_max_history_k: usize,
    base_solver_timeout_ms: u64,
    base_cvc5_path: Option<PathBuf>,
    proc_cfg: Cvc5ProcessConfig,
    registered_terms: Vec<Term>,
    registered_lits: Vec<RegisteredBoolLit>,
    term_to_smt: BTreeMap<Term, String>,
    state: SessionBaseState,
    pw_cache: PointwiseProviderCache,
    error_blocks: Vec<ProviderErrorBlock>,
    core_cache: ScopedCoreCache,
    fallback_proxy: JoinedProxySolver,
    extra_user_probes: usize,
    extra_check_sat_calls: usize,
    extra_replays: usize,
    extra_process_spawns: usize,
    metrics: SessionMetrics,
    next_frame_id: u64,
}

impl EnvCustomQuerySession {
    /// Creates a persistent incremental query session for `(bundle, env_bundle)` with default
    /// bipolar leaf polarities and optional pre-registered boolean `Term`s for literal assumptions
    /// and same-model witness probing.
    pub async fn new(
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        registered_bool_terms: &[Term],
        config: &AnalysisConfig,
    ) -> Result<Self> {
        let polarities = all_leaves_bipolar(bundle.executable_leaves());
        Self::new_with_polarities(
            bundle,
            env_bundle,
            registered_bool_terms,
            polarities,
            config,
        )
        .await
    }

    /// Creates a persistent incremental query session with caller-supplied temporal leaf
    /// polarities (for example, from `scan_bundle_leaf_polarities`).
    pub async fn new_with_polarities(
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        registered_bool_terms: &[Term],
        polarities: BTreeMap<String, LeafPolarity>,
        config: &AnalysisConfig,
    ) -> Result<Self> {
        config.validate()?;
        for (idx, term) in registered_bool_terms.iter().enumerate() {
            if term.type_of() != TermType::Bool {
                return Err(Error::InvalidArgs(format!(
                    "registered_bool_terms[{idx}] 必须为 Bool 类型，实际为 {:?}",
                    term.type_of()
                )));
            }
        }

        let schedule = DeploymentSchedule::ColdStart;
        let provider_tier = env_provider_tier(bundle, env_bundle, config);
        let universe = build_universe_for_config(&[bundle], env_bundle.env(), config);
        let tier_cert = classify_bundle_for_query(bundle, Some(&universe), &polarities, config)?;
        let has_leaves = !bundle.executable_leaves().is_empty();
        let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
        let env_summary = env_bundle.env_summary().clone();
        let cache_cap = config
            .tier2
            .provider_cegar_max_rounds
            .saturating_mul(64)
            .max(config.tier2.provider_cegar_max_rounds);

        let mut base_scope_key = CoreScopeKey {
            policy_fingerprint: String::new(),
            env: env_summary.clone(),
            effective_domain: effective_symbolic_domain(config.domain),
            clock: config.clock,
            mirror: config.mirror,
            decision_mode: config.decision_mode,
            engine_mode: config.engine_mode,
            max_phys_history: config.tier2.max_phys_history,
            schedule,
            provider_tier,
            platform_contract: config.tier2.platform_contract.clone(),
            comparison_kind: None,
            pointwise_digest: 0,
            compile_pure_rhai: config.tier2.compile_pure_rhai,
        };

        let make_const_or_missing = |terms: &[Term]| -> Vec<RegisteredBoolLit> {
            terms
                .iter()
                .map(|t| {
                    if *t == Term::from(true) {
                        RegisteredBoolLit::Const(true)
                    } else if *t == Term::from(false) {
                        RegisteredBoolLit::Const(false)
                    } else {
                        RegisteredBoolLit::Missing
                    }
                })
                .collect()
        };

        if !universe.has_decision_sig() {
            return Ok(Self {
                env_summary,
                universe,
                tier_cert,
                polarities,
                provider_tier,
                has_leaves,
                base_scope_key,
                base_tier2: config.tier2.clone(),
                base_max_history_k: config.max_history_k,
                base_solver_timeout_ms: config.solver_timeout_ms,
                base_cvc5_path: config.cvc5_path.clone(),
                fallback_proxy: JoinedProxySolver::new(proc_cfg.clone()),
                proc_cfg,
                registered_lits: make_const_or_missing(registered_bool_terms),
                registered_terms: registered_bool_terms.to_vec(),
                term_to_smt: BTreeMap::new(),
                state: SessionBaseState::NoDecisionSig,
                pw_cache: PointwiseProviderCache::new(cache_cap),
                error_blocks: Vec::new(),
                core_cache: ScopedCoreCache::new(),
                extra_user_probes: 0,
                extra_check_sat_calls: 0,
                extra_replays: 0,
                extra_process_spawns: 0,
                metrics: SessionMetrics::default(),
                next_frame_id: 1,
            });
        }

        let pin_ctx_paths = collect_pin_context_paths(&universe);
        let anchor_plan =
            build_cedar_anchor_plan(bundle, env_bundle, &pin_ctx_paths, &BTreeSet::new(), false);

        let mut all_extra = anchor_plan.asserts.clone();
        let mut anchored_term_ids: BTreeMap<Term, String> = BTreeMap::new();
        let mut next_anchor_idx = 0usize;
        let mut ensure_anchor = |term: &Term| {
            if *term == Term::from(true) || *term == Term::from(false) {
                return;
            }
            if anchored_term_ids.contains_key(term) {
                return;
            }
            let anchor_id = format!("{DOGWOOD_ANCHOR_PREFIX}reg_{next_anchor_idx}");
            next_anchor_idx += 1;
            let var = Term::Var(TermVar {
                id: SmolStr::new(&anchor_id),
                ty: TermType::Bool,
            });
            all_extra.push(term_factory::eq(var, term.clone()));
            anchored_term_ids.insert(term.clone(), anchor_id);
        };

        ensure_anchor(env_bundle.host_strict_allow());
        ensure_anchor(env_bundle.cedar_raw_allow());
        ensure_anchor(env_bundle.cedar_error_term());
        for term in registered_bool_terms {
            ensure_anchor(term);
        }

        let captured = capture_cedar_block(
            env_bundle.build_query_asserts(all_extra),
            env_bundle.symenv(),
        )
        .await?;
        if let Some(reason) = captured.short_circuited_unsupported {
            return Ok(Self {
                env_summary,
                universe,
                tier_cert,
                polarities,
                provider_tier,
                has_leaves,
                base_scope_key,
                base_tier2: config.tier2.clone(),
                base_max_history_k: config.max_history_k,
                base_solver_timeout_ms: config.solver_timeout_ms,
                base_cvc5_path: config.cvc5_path.clone(),
                fallback_proxy: JoinedProxySolver::new(proc_cfg.clone()),
                proc_cfg,
                registered_lits: make_const_or_missing(registered_bool_terms),
                registered_terms: registered_bool_terms.to_vec(),
                term_to_smt: BTreeMap::new(),
                state: SessionBaseState::ShortCircuitedUnsupported(reason),
                pw_cache: PointwiseProviderCache::new(cache_cap),
                error_blocks: Vec::new(),
                core_cache: ScopedCoreCache::new(),
                extra_user_probes: 0,
                extra_check_sat_calls: 0,
                extra_replays: 0,
                extra_process_spawns: 0,
                metrics: SessionMetrics::default(),
                next_frame_id: 1,
            });
        }
        if captured.short_circuited_unsat {
            return Ok(Self {
                env_summary,
                universe,
                tier_cert,
                polarities,
                provider_tier,
                has_leaves,
                base_scope_key,
                base_tier2: config.tier2.clone(),
                base_max_history_k: config.max_history_k,
                base_solver_timeout_ms: config.solver_timeout_ms,
                base_cvc5_path: config.cvc5_path.clone(),
                fallback_proxy: JoinedProxySolver::new(proc_cfg.clone()),
                proc_cfg,
                registered_lits: make_const_or_missing(registered_bool_terms),
                registered_terms: registered_bool_terms.to_vec(),
                term_to_smt: BTreeMap::new(),
                state: SessionBaseState::ShortCircuitedUnsat,
                pw_cache: PointwiseProviderCache::new(cache_cap),
                error_blocks: Vec::new(),
                core_cache: ScopedCoreCache::new(),
                extra_user_probes: 0,
                extra_check_sat_calls: 0,
                extra_replays: 0,
                extra_process_spawns: 0,
                metrics: SessionMetrics::default(),
                next_frame_id: 1,
            });
        }

        let mut base_builtins = BTreeSet::new();
        let clean_items = rename_cedar_block(&captured.items, "", &mut base_builtins);
        let cedar_index =
            index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
        let literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
        let cedar_prefix = render_items(&clean_items);

        let mut term_to_smt: BTreeMap<Term, String> = BTreeMap::new();
        for (term, anchor_id) in &anchored_term_ids {
            if let Some((smt_name, _)) = cedar_index.var_smt(anchor_id) {
                term_to_smt.insert(term.clone(), smt_name.to_string());
            }
        }

        let mut seen_reg_queries = BTreeSet::new();
        let mut registered_value_queries = Vec::new();
        let mut registered_lits = Vec::with_capacity(registered_bool_terms.len());
        for term in registered_bool_terms {
            if *term == Term::from(true) {
                registered_lits.push(RegisteredBoolLit::Const(true));
            } else if *term == Term::from(false) {
                registered_lits.push(RegisteredBoolLit::Const(false));
            } else if let Some(smt) = term_to_smt.get(term) {
                if seen_reg_queries.insert(smt.clone()) {
                    registered_value_queries.push(smt.clone());
                }
                registered_lits.push(RegisteredBoolLit::Smt(smt.clone()));
            } else {
                registered_lits.push(RegisteredBoolLit::Missing);
            }
        }

        let mut base_em = SmtEmitter::new(0);
        add_root_value_queries(&anchor_plan, &cedar_index, &literal_entities, &mut base_em);
        let root_value_queries = std::mem::take(&mut base_em.value_queries);
        let bridge = CedarBridge::build(&anchor_plan, &cedar_index, &mut base_em);
        if let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() {
            for (leaf_id, leaf_smt) in &bridge.leaf_smt {
                if rty.contains_key(leaf_id.as_str()) {
                    let leaf_term = term_factory::record_get(
                        env_bundle.symenv().request.context.clone(),
                        &SmolStr::new(leaf_id),
                    );
                    term_to_smt
                        .entry(leaf_term)
                        .or_insert_with(|| leaf_smt.clone());
                }
            }
        }
        if has_leaves {
            encode_tier1_over_approx_with_universe(
                &[(bundle, &bridge)],
                Some(&universe),
                schedule,
                config,
                &mut base_em,
            );
        }
        let mut base_prov_bindings = emit_provider_constraints(
            &[(bundle, &bridge, &cedar_index)],
            None,
            config,
            &mut base_em,
        );
        enrich_decimal_pointwise_bindings(&mut base_prov_bindings, &[&bridge], None, &mut base_em);
        let non_opt_errs: Vec<&str> = base_prov_bindings
            .iter()
            .filter(|b| !b.out_is_optional)
            .filter_map(|b| b.out_err_smt.as_deref())
            .filter(|&e| e != "false")
            .collect();
        let prov_ok_lit = if !non_opt_errs.is_empty()
            || provider_tier == ProviderModelTier::UninterpretedCongruence
        {
            let ok_lit = base_em.declare_const("sess_prov_ok", "Bool");
            if !non_opt_errs.is_empty() {
                let any_err = smt_or_many(&non_opt_errs);
                // One-way implication: `sess_prov_ok` is only assumed positively when
                // `guard_prov_err == true`; bidirectional `=` would force `sess_prov_ok = true`
                // whenever compiled providers succeed, activating uncompiled error-block lemmas
                // during `expect_error: true` queries on the same session.
                base_em.assert(format!("(=> {ok_lit} (not {any_err}))"));
            }
            Some(ok_lit)
        } else {
            None
        };
        let base_unsupported = (!base_em.unsupported_reasons.is_empty()).then(|| {
            format!(
                "保守回退（存在暂不支持的符号类型或表达式）: {}",
                base_em.unsupported_reasons.join("; ")
            )
        });
        let (zero_hist, zero_hist_unsupported) =
            if has_leaves && !config.tier2.platform_contract.is_any_enabled() {
                let before_lines = base_em.lines.len();
                let before_vq = base_em.value_queries.len();
                let before_unsup = base_em.unsupported_reasons.len();
                let k0_lit = base_em.declare_const("sess_zero_hist", "Bool");
                let k0_assert_start = base_em.lines.len();
                let k0_meta = encode_tier3_bounded(
                    &[(bundle, &bridge)],
                    &universe,
                    0,
                    schedule,
                    config,
                    &mut base_em,
                );
                let k0_value_queries = base_em.value_queries.split_off(before_vq);
                if base_em.unsupported_reasons.len() > before_unsup {
                    let msg = format!(
                        "保守回退（存在暂不支持的符号类型或表达式）: {}",
                        base_em.unsupported_reasons[before_unsup..].join("; ")
                    );
                    base_em.unsupported_reasons.truncate(before_unsup);
                    base_em.lines.truncate(before_lines);
                    (None, Some(msg))
                } else {
                    for line in &mut base_em.lines[k0_assert_start..] {
                        if let Some(body) = line
                            .strip_prefix("(assert ")
                            .and_then(|s| s.strip_suffix(')'))
                        {
                            *line = format!("(assert (=> {k0_lit} {body}))");
                        }
                    }
                    (
                        Some(ZeroHistoryBase {
                            k0_lit,
                            k0_meta,
                            k0_value_queries,
                        }),
                        None,
                    )
                }
            } else {
                (None, None)
            };

        let compiled_cedar_base = CompiledBaseScript::compile(&cedar_prefix)?;
        let mut inc_base_script =
            String::with_capacity(cedar_prefix.len() + base_em.lines.len() * 64);
        inc_base_script.push_str(&cedar_prefix);
        for line in &base_em.lines {
            inc_base_script.push_str(line);
            inc_base_script.push('\n');
        }
        let compiled_base = Arc::new(CompiledBaseScript::compile(&inc_base_script)?);
        base_scope_key.policy_fingerprint = compiled_base.fingerprint().to_string();
        let inc_session = EnvIncrementalSession::from_compiled_base(
            proc_cfg.clone(),
            base_scope_key.clone(),
            compiled_base,
        );

        Ok(Self {
            env_summary,
            universe,
            tier_cert,
            polarities,
            provider_tier,
            has_leaves,
            base_scope_key,
            base_tier2: config.tier2.clone(),
            base_max_history_k: config.max_history_k,
            base_solver_timeout_ms: config.solver_timeout_ms,
            base_cvc5_path: config.cvc5_path.clone(),
            fallback_proxy: JoinedProxySolver::new(proc_cfg.clone()),
            proc_cfg,
            registered_terms: registered_bool_terms.to_vec(),
            registered_lits,
            term_to_smt,
            state: SessionBaseState::Ready(Box::new(ReadySessionBase {
                anchor_plan,
                cedar_index,
                literal_entities,
                base_builtins,
                cedar_prefix,
                compiled_cedar_base,
                root_value_queries,
                registered_value_queries,
                base_prov_bindings,
                prov_ok_lit,
                base_unsupported,
                zero_hist,
                zero_hist_unsupported,
                inc_session,
            })),
            pw_cache: PointwiseProviderCache::new(cache_cap),
            error_blocks: Vec::new(),
            core_cache: ScopedCoreCache::new(),
            extra_user_probes: 0,
            extra_check_sat_calls: 0,
            extra_replays: 0,
            extra_process_spawns: 0,
            metrics: SessionMetrics::default(),
            next_frame_id: 1,
        })
    }

    pub fn universe(&self) -> &EventUniverse {
        &self.universe
    }

    pub fn tier_certificate(&self) -> &TierCertificate {
        &self.tier_cert
    }

    pub fn metrics(&self) -> &SessionMetrics {
        &self.metrics
    }

    pub fn registered_len(&self) -> usize {
        self.registered_lits.len()
    }

    pub fn core_cache(&self) -> &ScopedCoreCache {
        &self.core_cache
    }

    /// Shuts down both the persistent incremental `cvc5` child process and the fallback proxy
    /// solver while retaining accumulated metrics and cached unsat cores.
    pub async fn shutdown(&mut self) {
        if let SessionBaseState::Ready(ready) = &mut self.state {
            ready.inc_session.close().await;
        }
        self.fallback_proxy.clean_up().await;
        self.sync_metrics();
    }

    fn matches_config(&self, config: &AnalysisConfig) -> bool {
        let k = &self.base_scope_key;
        k.effective_domain == effective_symbolic_domain(config.domain)
            && k.clock == config.clock
            && k.mirror == config.mirror
            && k.decision_mode == config.decision_mode
            && k.engine_mode == config.engine_mode
            && self.base_tier2 == config.tier2
            && self.base_max_history_k == config.max_history_k
            && self.base_solver_timeout_ms == config.solver_timeout_ms
            && self.base_cvc5_path == config.cvc5_path
    }

    fn sync_metrics(&mut self) {
        let inc = match &self.state {
            SessionBaseState::Ready(ready) => ready.inc_session.metrics().clone(),
            SessionBaseState::NoDecisionSig
            | SessionBaseState::ShortCircuitedUnsat
            | SessionBaseState::ShortCircuitedUnsupported(_) => SessionMetrics::default(),
        };
        self.metrics = SessionMetrics {
            user_probes: inc.user_probes.saturating_add(self.extra_user_probes),
            check_sat_calls: inc
                .check_sat_calls
                .saturating_add(self.extra_check_sat_calls),
            replays: inc.replays.saturating_add(self.extra_replays),
            process_spawns: inc
                .process_spawns
                .saturating_add(self.fallback_proxy.process_spawns())
                .saturating_add(self.extra_process_spawns),
            rebuilds_on_error: inc.rebuilds_on_error,
            core_cache_hits: inc.core_cache_hits,
            unknown_fallbacks: inc.unknown_fallbacks,
        };
    }
}

const SESSION_TERM_COMPILE_NODE_CAP: usize = 8_192;

fn negate_smt_lit(lit: &str) -> String {
    if let Some(inner) = lit.strip_prefix("(not ").and_then(|s| s.strip_suffix(')'))
        && !inner.contains('(')
        && !inner.contains(')')
    {
        inner.to_string()
    } else {
        format!("(not {lit})")
    }
}

fn try_flatten_bool_term_to_lits(
    term: &Term,
    negated: bool,
    term_to_smt: &BTreeMap<Term, String>,
    budget: &mut usize,
    out: &mut Vec<String>,
) -> Option<bool> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    if *term == Term::from(true) {
        return Some(!negated);
    }
    if *term == Term::from(false) {
        return Some(negated);
    }
    if let Some(sym) = term_to_smt.get(term) {
        out.push(if negated {
            negate_smt_lit(sym)
        } else {
            sym.clone()
        });
        return Some(true);
    }
    let Term::App { op, args, .. } = term else {
        return None;
    };
    match (op, args.as_slice()) {
        (Op::Not, [a]) => try_flatten_bool_term_to_lits(a, !negated, term_to_smt, budget, out),
        (Op::And, [a, b]) if !negated => {
            if !try_flatten_bool_term_to_lits(a, false, term_to_smt, budget, out)? {
                return Some(false);
            }
            try_flatten_bool_term_to_lits(b, false, term_to_smt, budget, out)
        }
        (Op::Or, [a, b]) if negated => {
            if !try_flatten_bool_term_to_lits(a, true, term_to_smt, budget, out)? {
                return Some(false);
            }
            try_flatten_bool_term_to_lits(b, true, term_to_smt, budget, out)
        }
        _ => None,
    }
}

fn try_compile_bool_term_to_smt(
    term: &Term,
    term_to_smt: &BTreeMap<Term, String>,
    budget: &mut usize,
) -> Option<String> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    if *term == Term::from(true) {
        return Some("true".to_string());
    }
    if *term == Term::from(false) {
        return Some("false".to_string());
    }
    if let Some(sym) = term_to_smt.get(term) {
        return Some(sym.clone());
    }
    let Term::App { op, args, .. } = term else {
        return None;
    };
    match (op, args.as_slice()) {
        (Op::Not, [a]) => {
            let sa = try_compile_bool_term_to_smt(a, term_to_smt, budget)?;
            Some(match sa.as_str() {
                "true" => "false".to_string(),
                "false" => "true".to_string(),
                _ => negate_smt_lit(&sa),
            })
        }
        (Op::And, [a, b]) => {
            let sa = try_compile_bool_term_to_smt(a, term_to_smt, budget)?;
            let sb = try_compile_bool_term_to_smt(b, term_to_smt, budget)?;
            Some(smt_and_many(&[&sa, &sb]))
        }
        (Op::Or, [a, b]) => {
            let sa = try_compile_bool_term_to_smt(a, term_to_smt, budget)?;
            let sb = try_compile_bool_term_to_smt(b, term_to_smt, budget)?;
            Some(smt_or_many(&[&sa, &sb]))
        }
        (Op::Ite, [c, t, e]) => {
            let sc = try_compile_bool_term_to_smt(c, term_to_smt, budget)?;
            let st = try_compile_bool_term_to_smt(t, term_to_smt, budget)?;
            let se = try_compile_bool_term_to_smt(e, term_to_smt, budget)?;
            Some(format!("(ite {sc} {st} {se})"))
        }
        (Op::Eq, [a, b]) if a.type_of() == TermType::Bool && b.type_of() == TermType::Bool => {
            let sa = try_compile_bool_term_to_smt(a, term_to_smt, budget)?;
            let sb = try_compile_bool_term_to_smt(b, term_to_smt, budget)?;
            Some(format!("(= {sa} {sb})"))
        }
        _ => None,
    }
}

enum CompiledIncrementalProbe {
    TargetAlwaysFalse,
    AssumptionAlwaysFalse(String),
    Ready {
        frame_assertions: Vec<String>,
        assumptions: Vec<String>,
        lit_to_caller: BTreeMap<String, Option<String>>,
        exact_target_exprs: Vec<String>,
        exact_assumptions: Vec<IndexedAssumption>,
    },
    NeedsFreshCapture,
}

fn compile_incremental_probe(
    target_terms: &[Term],
    assumption_terms: &[(String, Term)],
    prov_ok_lit: Option<&str>,
    term_to_smt: &BTreeMap<Term, String>,
    frame_id: u64,
) -> CompiledIncrementalProbe {
    if target_terms.iter().any(|t| *t == Term::from(false)) {
        return CompiledIncrementalProbe::TargetAlwaysFalse;
    }
    let mut frame_em = SmtEmitter::new(frame_id);
    let mut target_lits: Vec<String> = Vec::new();
    let mut target_lit_set: BTreeSet<String> = BTreeSet::new();
    let mut exact_target_exprs: Vec<String> = Vec::with_capacity(target_terms.len());

    for term in target_terms {
        let mut flat = Vec::new();
        let mut flat_budget = SESSION_TERM_COMPILE_NODE_CAP;
        match try_flatten_bool_term_to_lits(term, false, term_to_smt, &mut flat_budget, &mut flat) {
            Some(false) => return CompiledIncrementalProbe::TargetAlwaysFalse,
            Some(true) => {
                if !flat.is_empty() {
                    let refs: Vec<&str> = flat.iter().map(String::as_str).collect();
                    exact_target_exprs.push(smt_and_many(&refs));
                }
                for lit in flat {
                    if target_lit_set.contains(&negate_smt_lit(&lit)) {
                        return CompiledIncrementalProbe::TargetAlwaysFalse;
                    }
                    if target_lit_set.insert(lit.clone()) {
                        target_lits.push(lit);
                    }
                }
            }
            None => {
                let mut expr_budget = SESSION_TERM_COMPILE_NODE_CAP;
                let Some(expr) = try_compile_bool_term_to_smt(term, term_to_smt, &mut expr_budget)
                else {
                    return CompiledIncrementalProbe::NeedsFreshCapture;
                };
                if expr == "false" {
                    return CompiledIncrementalProbe::TargetAlwaysFalse;
                }
                if expr != "true" {
                    frame_em.assert(expr.clone());
                    exact_target_exprs.push(expr);
                }
            }
        }
    }

    if let Some(ok_lit) = prov_ok_lit
        && target_lit_set.insert(ok_lit.to_string())
    {
        target_lits.push(ok_lit.to_string());
    }

    let mut caller_lits: Vec<(String, String)> = Vec::new();
    let mut exact_assumptions: Vec<IndexedAssumption> = Vec::with_capacity(assumption_terms.len());
    for (idx, (caller_name, term)) in assumption_terms.iter().enumerate() {
        let mut flat = Vec::new();
        let mut flat_budget = SESSION_TERM_COMPILE_NODE_CAP;
        match try_flatten_bool_term_to_lits(term, false, term_to_smt, &mut flat_budget, &mut flat) {
            Some(false) => {
                return CompiledIncrementalProbe::AssumptionAlwaysFalse(caller_name.clone());
            }
            Some(true) => {
                let refs: Vec<&str> = flat.iter().map(String::as_str).collect();
                exact_assumptions.push(IndexedAssumption {
                    caller_name: caller_name.clone(),
                    term_smt: smt_and_many(&refs),
                });
                for lit in flat {
                    caller_lits.push((lit, caller_name.clone()));
                }
            }
            None => {
                let mut expr_budget = SESSION_TERM_COMPILE_NODE_CAP;
                let Some(expr) = try_compile_bool_term_to_smt(term, term_to_smt, &mut expr_budget)
                else {
                    return CompiledIncrementalProbe::NeedsFreshCapture;
                };
                if expr == "false" {
                    return CompiledIncrementalProbe::AssumptionAlwaysFalse(caller_name.clone());
                }
                exact_assumptions.push(IndexedAssumption {
                    caller_name: caller_name.clone(),
                    term_smt: expr.clone(),
                });
                if expr != "true" {
                    let act = frame_em.declare_const(&format!("sass_{idx}"), "Bool");
                    frame_em.assert(format!("(=> {act} {expr})"));
                    caller_lits.push((act, caller_name.clone()));
                }
            }
        }
    }

    let mut assumptions = Vec::with_capacity(target_lits.len() + caller_lits.len());
    let mut lit_to_caller: BTreeMap<String, Option<String>> = BTreeMap::new();
    for lit in target_lits {
        lit_to_caller.insert(lit.clone(), None);
        assumptions.push(lit);
    }
    for (lit, caller_name) in caller_lits {
        if let std::collections::btree_map::Entry::Vacant(e) = lit_to_caller.entry(lit.clone()) {
            e.insert(Some(caller_name));
            assumptions.push(lit);
        }
    }

    CompiledIncrementalProbe::Ready {
        frame_assertions: frame_em.lines,
        assumptions,
        lit_to_caller,
        exact_target_exprs,
        exact_assumptions,
    }
}

fn map_session_core_status(
    raw: UnsatCoreStatus,
    lit_to_caller: &BTreeMap<String, Option<String>>,
    has_caller_assumptions: bool,
) -> UnsatCoreStatus {
    if !has_caller_assumptions {
        return unavailable_core("no assumptions supplied");
    }
    match raw {
        UnsatCoreStatus::ConfirmedEmpty => UnsatCoreStatus::ConfirmedEmpty,
        UnsatCoreStatus::Unavailable { reason } => UnsatCoreStatus::Unavailable { reason },
        UnsatCoreStatus::Assumptions(lits) => {
            let mut seen = BTreeSet::new();
            let mut mapped = Vec::new();
            for lit in lits {
                let Some(entry) = lit_to_caller.get(&lit) else {
                    return unavailable_core(format!(
                        "unmapped unsat-core assumption literal `{lit}`"
                    ));
                };
                if let Some(caller_name) = entry
                    && seen.insert(caller_name.clone())
                {
                    mapped.push(caller_name.clone());
                }
            }
            if mapped.is_empty() {
                UnsatCoreStatus::ConfirmedEmpty
            } else {
                UnsatCoreStatus::Assumptions(mapped)
            }
        }
    }
}

fn extract_probed_bools(
    registered_lits: &[RegisteredBoolLit],
    map: &BTreeMap<String, String>,
) -> Vec<Option<bool>> {
    registered_lits
        .iter()
        .map(|lit| match lit {
            RegisteredBoolLit::Const(b) => Some(*b),
            RegisteredBoolLit::Smt(sym) => match map.get(sym).map(String::as_str).map(str::trim) {
                Some("true") => Some(true),
                Some("false") => Some(false),
                _ => None,
            },
            RegisteredBoolLit::Missing => None,
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn compute_probed_bools(
    provider_tier: ProviderModelTier,
    registered_terms: &[Term],
    registered_lits: &[RegisteredBoolLit],
    map: &BTreeMap<String, String>,
    concrete_env: Option<&(cedar_policy::Request, cedar_policy::Entities)>,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    _has_provider_observations: bool,
) -> Vec<Option<bool>> {
    let allow_map_fallback = provider_tier != ProviderModelTier::UninterpretedCongruence;
    match concrete_env {
        Some((req, ents)) => {
            let concrete = evaluate_bool_terms_on_concrete_env(
                env_bundle,
                bundle.augmented_schema(),
                req,
                ents,
                registered_terms,
            );
            if !allow_map_fallback {
                return concrete;
            }
            let smt = extract_probed_bools(registered_lits, map);
            let len = registered_lits.len().max(concrete.len());
            (0..len)
                .map(|i| {
                    concrete
                        .get(i)
                        .copied()
                        .flatten()
                        .or_else(|| smt.get(i).copied().flatten())
                })
                .collect()
        }
        None if !allow_map_fallback => vec![None; registered_lits.len()],
        None => extract_probed_bools(registered_lits, map),
    }
}

fn build_session_value_queries(
    root_queries: &[String],
    extra_queries: &[String],
    reg_queries: &[String],
    probe_registered_bools: bool,
) -> Vec<String> {
    if extra_queries.is_empty() && (!probe_registered_bools || reg_queries.is_empty()) {
        return root_queries.to_vec();
    }
    let reg_iter: &[String] = if probe_registered_bools {
        reg_queries
    } else {
        &[]
    };
    let mut out = Vec::with_capacity(root_queries.len() + extra_queries.len() + reg_iter.len());
    let mut seen = BTreeSet::new();
    for q in root_queries
        .iter()
        .chain(extra_queries.iter())
        .chain(reg_iter.iter())
    {
        if seen.insert(q.clone()) {
            out.push(q.clone());
        }
    }
    out
}

async fn push_new_pointwise_global_lemmas(
    ready: &mut ReadySessionBase,
    pw_cache: &PointwiseProviderCache,
    prev_obs_len: usize,
    error_blocks: &[ProviderErrorBlock],
    prev_eb_len: usize,
    base_provider_tier: ProviderModelTier,
) -> Result<()> {
    for obs in &pw_cache.observations()[prev_obs_len..] {
        if obs.arg_smts.iter().any(|s| has_unsupported_smt_unicode(s)) {
            continue;
        }
        for b in &ready.base_prov_bindings {
            if b.compiled
                || !b.pointwise_args_supported
                || b.identity != obs.impl_identity
                || b.pointwise_arg_smts.len() != obs.arg_smts.len()
            {
                continue;
            }
            let eqs: Vec<String> = b
                .pointwise_arg_smts
                .iter()
                .zip(obs.arg_smts.iter())
                .map(|(call_a, obs_a)| format!("(= {call_a} {obs_a})"))
                .collect();
            let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
            let prem = smt_and_many(&refs);
            match &obs.result {
                PointwiseResult::Value(v) => {
                    if has_unsupported_smt_unicode(v) {
                        continue;
                    }
                    let Some(out_dom) = b.pointwise_out_smt.as_deref() else {
                        continue;
                    };
                    let guard = match ready.prov_ok_lit.as_deref() {
                        Some(ok) => smt_and_many(&[ok, &prem]),
                        None => prem,
                    };
                    let concl = format!("(= {out_dom} {v})");
                    let lemma = if guard == "true" {
                        concl
                    } else {
                        format!("(=> {guard} {concl})")
                    };
                    ready.inc_session.add_global_lemma(lemma).await?;
                }
                PointwiseResult::Error => {
                    if let Some(ok) = ready.prov_ok_lit.as_deref() {
                        let lemma = if prem == "true" {
                            format!("(not {ok})")
                        } else {
                            format!("(=> {ok} (not {prem}))")
                        };
                        ready.inc_session.add_global_lemma(lemma).await?;
                    }
                }
            }
        }
    }

    if let Some(ok) = ready.prov_ok_lit.as_deref() {
        for block in &error_blocks[prev_eb_len..] {
            if let Some(prem) =
                format_provider_error_block_premise(block, &ready.base_prov_bindings)
            {
                let lemma = if prem == "true" {
                    format!("(not {ok})")
                } else {
                    format!("(=> {ok} (not {prem}))")
                };
                ready.inc_session.add_global_lemma(lemma).await?;
            }
        }
    }

    let total_rounds = pw_cache.rounds_used().saturating_add(error_blocks.len());
    let mut updated_key = ready.inc_session.scope_key().clone();
    updated_key.pointwise_digest = pointwise_cache_digest(Some(pw_cache), error_blocks);
    updated_key.provider_tier =
        effective_provider_tier_after_cache(base_provider_tier, total_rounds);
    ready.inc_session.set_scope_key(updated_key);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
async fn solve_env_custom_query_oneshot_with_proxy(
    proc_cfg: &Cvc5ProcessConfig,
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    base_query: &CustomEnvQuery,
    assumption_terms: &[(String, Term)],
    registered_terms: &[Term],
    probe_registered_bools: bool,
    polarities: &BTreeMap<String, LeafPolarity>,
    config: &AnalysisConfig,
) -> Result<(CustomQuerySessionOutput, bool)> {
    let schedule = DeploymentSchedule::ColdStart;
    let provider_tier = env_provider_tier(bundle, env_bundle, config);
    let universe = build_universe_for_config(&[bundle], env_bundle.env(), config);
    if !universe.has_decision_sig() {
        let core_status = if assumption_terms.is_empty() {
            unavailable_core("no assumptions supplied")
        } else {
            UnsatCoreStatus::ConfirmedEmpty
        };
        return Ok((
            CustomQuerySessionOutput {
                outcome: CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        provider_tier,
                        TierLevel::Tier0ZeroHistory,
                        schedule,
                        Some(BoundCertificate::ZeroHistory),
                    ),
                },
                core_status,
                probed_bools: Vec::new(),
            },
            false,
        ));
    }

    let pin_ctx_paths = collect_pin_context_paths(&universe);
    let anchor_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &pin_ctx_paths, &BTreeSet::new(), false);
    let mut all_extra = base_query.target_terms.clone();
    all_extra.extend(anchor_plan.asserts.clone());
    let mut anchor_ids: Vec<Option<String>> = Vec::with_capacity(assumption_terms.len());
    for (idx, (_, term)) in assumption_terms.iter().enumerate() {
        if *term == Term::from(true) || *term == Term::from(false) {
            anchor_ids.push(None);
            continue;
        }
        let anchor_id = format!("{DOGWOOD_ANCHOR_PREFIX}assump_{idx}");
        let var = Term::Var(TermVar {
            id: SmolStr::new(&anchor_id),
            ty: TermType::Bool,
        });
        all_extra.push(term_factory::eq(var, term.clone()));
        anchor_ids.push(Some(anchor_id));
    }

    let mut reg_anchor_ids: Vec<Option<String>> = Vec::new();
    if probe_registered_bools {
        reg_anchor_ids.reserve(registered_terms.len());
        for (idx, term) in registered_terms.iter().enumerate() {
            if *term == Term::from(true) || *term == Term::from(false) {
                reg_anchor_ids.push(None);
                continue;
            }
            let anchor_id = format!("{DOGWOOD_ANCHOR_PREFIX}probe_{idx}");
            let var = Term::Var(TermVar {
                id: SmolStr::new(&anchor_id),
                ty: TermType::Bool,
            });
            all_extra.push(term_factory::eq(var, term.clone()));
            reg_anchor_ids.push(Some(anchor_id));
        }
    }

    let captured = capture_cedar_block(
        env_bundle.build_query_asserts(all_extra),
        env_bundle.symenv(),
    )
    .await?;
    if let Some(reason) = captured.short_circuited_unsupported {
        return Ok((
            CustomQuerySessionOutput {
                outcome: CheckOutcome::Unknown { reason },
                core_status: unavailable_core("query was not proved unsat"),
                probed_bools: Vec::new(),
            },
            false,
        ));
    }
    if captured.short_circuited_unsat {
        let (tier, bcert) = match base_query.mode {
            EnvQueryMode::ZeroHistory | EnvQueryMode::ExactOrBounded => (
                TierLevel::Tier0ZeroHistory,
                Some(BoundCertificate::ZeroHistory),
            ),
            EnvQueryMode::OverApproxTier1 => (TierLevel::Tier1AbstractOver, None),
        };
        let core_status = if assumption_terms.is_empty() {
            unavailable_core("no assumptions supplied")
        } else {
            UnsatCoreStatus::ConfirmedEmpty
        };
        return Ok((
            CustomQuerySessionOutput {
                outcome: CheckOutcome::Proved {
                    scope: make_scope(config, provider_tier, tier, schedule, bcert),
                },
                core_status,
                probed_bools: Vec::new(),
            },
            false,
        ));
    }

    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index =
        index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
    let literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    let cedar_prefix = render_items(&clean_items);

    let mut indexed_assumptions = Vec::with_capacity(assumption_terms.len());
    for ((caller_name, term), anchor_opt) in assumption_terms.iter().zip(anchor_ids.iter()) {
        if *term == Term::from(true) {
            indexed_assumptions.push(IndexedAssumption {
                caller_name: caller_name.clone(),
                term_smt: "true".to_string(),
            });
        } else if *term == Term::from(false) {
            indexed_assumptions.push(IndexedAssumption {
                caller_name: caller_name.clone(),
                term_smt: "false".to_string(),
            });
        } else if let Some(anchor_id) = anchor_opt
            && let Some((smt_name, _)) = cedar_index.var_smt(anchor_id)
        {
            indexed_assumptions.push(IndexedAssumption {
                caller_name: caller_name.clone(),
                term_smt: smt_name.to_string(),
            });
        } else {
            let mut merged_query = base_query.clone();
            merged_query
                .target_terms
                .extend(assumption_terms.iter().map(|(_, t)| t.clone()));
            let (mut out, spawned_mon) = Box::pin(solve_env_custom_query_oneshot_with_proxy(
                proc_cfg,
                proxy,
                bundle,
                env_bundle,
                &merged_query,
                &[],
                registered_terms,
                probe_registered_bools,
                polarities,
                config,
            ))
            .await?;
            out.core_status = unavailable_core(format!(
                "missing SMT anchor symbol for assumption `{caller_name}`"
            ));
            return Ok((out, spawned_mon));
        }
    }

    let mut reg_lits = Vec::new();
    let mut reg_queries = Vec::new();
    if probe_registered_bools {
        for (term, anchor_opt) in registered_terms.iter().zip(reg_anchor_ids.iter()) {
            if *term == Term::from(true) {
                reg_lits.push(RegisteredBoolLit::Const(true));
            } else if *term == Term::from(false) {
                reg_lits.push(RegisteredBoolLit::Const(false));
            } else if let Some(anchor_id) = anchor_opt
                && let Some((smt_name, _)) = cedar_index.var_smt(anchor_id)
            {
                reg_queries.push(smt_name.to_string());
                reg_lits.push(RegisteredBoolLit::Smt(smt_name.to_string()));
            } else {
                reg_lits.push(RegisteredBoolLit::Missing);
            }
        }
    }

    let replay_query = if assumption_terms.is_empty() {
        base_query.clone()
    } else {
        let mut q = base_query.clone();
        q.target_terms
            .extend(assumption_terms.iter().map(|(_, t)| t.clone()));
        q
    };

    let compiled_base = CompiledBaseScript::compile(&cedar_prefix)?;
    let sctx = SingleSideCtx {
        bundle,
        env_bundle,
        universe: &universe,
        plan: &anchor_plan,
        index: &cedar_index,
        literal_entities: &literal_entities,
        base_builtins: &builtins,
        cedar_prefix: &cedar_prefix,
        compiled_base: &compiled_base,
        query: base_query,
        replay_query: &replay_query,
        assumptions: &indexed_assumptions,
        extra_target_asserts: &[],
        extra_value_queries: &reg_queries,
        allow_pre_cedar_fail_closed: false,
        provider_tier,
    };

    let cert_opt = if matches!(base_query.mode, EnvQueryMode::ExactOrBounded) {
        Some(classify_bundle_for_query(
            bundle,
            Some(&universe),
            polarities,
            config,
        )?)
    } else {
        None
    };
    let spawned_monitor = cert_opt.as_ref().is_some_and(|c| {
        matches!(
            c.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        )
    });
    let (outcome, core_status, sat_cap) =
        dispatch_single_side_ctx(proc_cfg, proxy, &sctx, cert_opt.as_ref(), false, config).await?;
    let probed_bools = if probe_registered_bools
        && matches!(outcome, CheckOutcome::Counterexample { .. })
        && let Some(cap) = sat_cap.as_ref()
    {
        compute_probed_bools(
            provider_tier,
            registered_terms,
            &reg_lits,
            &cap.extracted,
            cap.concrete_env.as_ref(),
            bundle,
            env_bundle,
            cap.has_provider_observations,
        )
    } else {
        Vec::new()
    };
    Ok((
        CustomQuerySessionOutput {
            outcome,
            core_status,
            probed_bools,
        },
        spawned_monitor,
    ))
}

/// Solves a custom `Term` query (with optional boolean assumptions and same-model boolean probes)
/// against a persistent [`EnvCustomQuerySession`].
///
/// Pure-static and Tier-1 over-approximation probes built from boolean combinations of registered
/// terms run inside `(push 1) ... (check-sat-assuming (...)) ... (pop 1)` on the session's single
/// persistent `cvc5` child process, sharing its [`ScopedCoreCache`] and automatically falling back
/// to a non-incremental [`JoinedProxySolver`] on incremental `Unknown`.
pub async fn solve_env_custom_query_with_session(
    session: &mut EnvCustomQuerySession,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    base_query: &CustomEnvQuery,
    assumption_terms: &[(String, Term)],
    probe_registered_bools: bool,
    config: &AnalysisConfig,
) -> Result<CustomQuerySessionOutput> {
    config.validate()?;
    if session.env_summary != *env_bundle.env_summary() {
        return Err(Error::InvalidArgs(format!(
            "EnvCustomQuerySession 环境不匹配：会话为 `{}`，调用方传入 `{}`",
            session.env_summary,
            env_bundle.env_summary()
        )));
    }
    for (name, term) in assumption_terms {
        if term.type_of() != TermType::Bool {
            return Err(Error::InvalidArgs(format!(
                "assumption `{name}` 必须为 Bool 类型，实际为 {:?}",
                term.type_of()
            )));
        }
    }

    let schedule = DeploymentSchedule::ColdStart;
    let has_caller_assumptions = !assumption_terms.is_empty();

    if !session.matches_config(config) {
        let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
        let proc_changed = session.base_solver_timeout_ms != config.solver_timeout_ms
            || session.base_cvc5_path != config.cvc5_path;
        let (out, spawned_mon, extra_spawns) = if proc_changed {
            let mut temp_proxy = JoinedProxySolver::new(proc_cfg.clone());
            let res = solve_env_custom_query_oneshot_with_proxy(
                &proc_cfg,
                &mut temp_proxy,
                bundle,
                env_bundle,
                base_query,
                assumption_terms,
                &session.registered_terms,
                probe_registered_bools,
                &session.polarities,
                config,
            )
            .await;
            let spawns = temp_proxy.process_spawns();
            temp_proxy.clean_up().await;
            let (out, spawned_mon) = res?;
            (out, spawned_mon, spawns)
        } else {
            let (out, spawned_mon) = solve_env_custom_query_oneshot_with_proxy(
                &proc_cfg,
                &mut session.fallback_proxy,
                bundle,
                env_bundle,
                base_query,
                assumption_terms,
                &session.registered_terms,
                probe_registered_bools,
                &session.polarities,
                config,
            )
            .await?;
            (out, spawned_mon, 0)
        };
        session.extra_user_probes += 1;
        session.extra_check_sat_calls += 1;
        session.extra_process_spawns = session.extra_process_spawns.saturating_add(extra_spawns);
        if matches!(out.outcome, CheckOutcome::Counterexample { .. }) {
            session.extra_replays += 1;
        }
        if spawned_mon {
            session.extra_process_spawns += 1;
        }
        session.sync_metrics();
        return Ok(out);
    }

    match &session.state {
        SessionBaseState::NoDecisionSig => {
            session.extra_user_probes += 1;
            session.sync_metrics();
            return Ok(CustomQuerySessionOutput {
                outcome: CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        session.provider_tier,
                        TierLevel::Tier0ZeroHistory,
                        schedule,
                        Some(BoundCertificate::ZeroHistory),
                    ),
                },
                core_status: if has_caller_assumptions {
                    UnsatCoreStatus::ConfirmedEmpty
                } else {
                    unavailable_core("no assumptions supplied")
                },
                probed_bools: Vec::new(),
            });
        }
        SessionBaseState::ShortCircuitedUnsat => {
            let (tier, bcert) = match base_query.mode {
                EnvQueryMode::ZeroHistory | EnvQueryMode::ExactOrBounded => (
                    TierLevel::Tier0ZeroHistory,
                    Some(BoundCertificate::ZeroHistory),
                ),
                EnvQueryMode::OverApproxTier1 => (TierLevel::Tier1AbstractOver, None),
            };
            session.extra_user_probes += 1;
            session.sync_metrics();
            return Ok(CustomQuerySessionOutput {
                outcome: CheckOutcome::Proved {
                    scope: make_scope(config, session.provider_tier, tier, schedule, bcert),
                },
                core_status: if has_caller_assumptions {
                    UnsatCoreStatus::ConfirmedEmpty
                } else {
                    unavailable_core("no assumptions supplied")
                },
                probed_bools: Vec::new(),
            });
        }
        SessionBaseState::ShortCircuitedUnsupported(reason) => {
            let reason = reason.clone();
            session.extra_user_probes += 1;
            session.sync_metrics();
            return Ok(CustomQuerySessionOutput {
                outcome: CheckOutcome::Unknown { reason },
                core_status: unavailable_core("query was not proved unsat"),
                probed_bools: Vec::new(),
            });
        }
        SessionBaseState::Ready(_) => {}
    }

    let allow_pre_cedar_fail_closed = false;
    let guard_prov_err =
        should_guard_single_side_provider_errors(base_query, allow_pre_cedar_fail_closed);
    let frame_id = session.next_frame_id;
    session.next_frame_id = session.next_frame_id.wrapping_add(1);

    let prov_ok_opt = match &session.state {
        SessionBaseState::Ready(ready) if guard_prov_err => ready.prov_ok_lit.clone(),
        _ => None,
    };

    let compiled_probe = compile_incremental_probe(
        &base_query.target_terms,
        assumption_terms,
        prov_ok_opt.as_deref(),
        &session.term_to_smt,
        frame_id,
    );

    let (
        frame_assertions,
        mut assumptions,
        mut lit_to_caller,
        exact_target_exprs,
        exact_assumptions,
    ) = match compiled_probe {
        CompiledIncrementalProbe::TargetAlwaysFalse => {
            let (tier, bcert) = match base_query.mode {
                EnvQueryMode::OverApproxTier1 if session.has_leaves => {
                    (TierLevel::Tier1AbstractOver, None)
                }
                _ => (
                    TierLevel::Tier0ZeroHistory,
                    Some(BoundCertificate::ZeroHistory),
                ),
            };
            session.extra_user_probes += 1;
            session.sync_metrics();
            return Ok(CustomQuerySessionOutput {
                outcome: CheckOutcome::Proved {
                    scope: make_scope(config, session.provider_tier, tier, schedule, bcert),
                },
                core_status: if has_caller_assumptions {
                    UnsatCoreStatus::ConfirmedEmpty
                } else {
                    unavailable_core("no assumptions supplied")
                },
                probed_bools: Vec::new(),
            });
        }
        CompiledIncrementalProbe::AssumptionAlwaysFalse(name) => {
            let (tier, bcert) = match base_query.mode {
                EnvQueryMode::OverApproxTier1 if session.has_leaves => {
                    (TierLevel::Tier1AbstractOver, None)
                }
                _ => (
                    TierLevel::Tier0ZeroHistory,
                    Some(BoundCertificate::ZeroHistory),
                ),
            };
            session.extra_user_probes += 1;
            session.sync_metrics();
            return Ok(CustomQuerySessionOutput {
                outcome: CheckOutcome::Proved {
                    scope: make_scope(config, session.provider_tier, tier, schedule, bcert),
                },
                core_status: UnsatCoreStatus::Assumptions(vec![name]),
                probed_bools: Vec::new(),
            });
        }
        CompiledIncrementalProbe::NeedsFreshCapture => {
            let (out, spawned_mon) = solve_env_custom_query_oneshot_with_proxy(
                &session.proc_cfg,
                &mut session.fallback_proxy,
                bundle,
                env_bundle,
                base_query,
                assumption_terms,
                &session.registered_terms,
                probe_registered_bools,
                &session.polarities,
                config,
            )
            .await?;
            session.extra_user_probes += 1;
            session.extra_check_sat_calls += 1;
            if matches!(out.outcome, CheckOutcome::Counterexample { .. }) {
                session.extra_replays += 1;
            }
            if spawned_mon {
                session.extra_process_spawns += 1;
            }
            session.sync_metrics();
            return Ok(out);
        }
        CompiledIncrementalProbe::Ready {
            frame_assertions,
            assumptions,
            lit_to_caller,
            exact_target_exprs,
            exact_assumptions,
        } => (
            frame_assertions,
            assumptions,
            lit_to_caller,
            exact_target_exprs,
            exact_assumptions,
        ),
    };

    let replay_query = if assumption_terms.is_empty() {
        base_query.clone()
    } else {
        let mut q = base_query.clone();
        q.target_terms
            .extend(assumption_terms.iter().map(|(_, t)| t.clone()));
        q
    };

    // Fast path 1: pure-static env (`!has_leaves`, validity `Unbounded`) and stateful
    // `EnvQueryMode::ZeroHistory` (`has_leaves == true`, validity `BoundedK(0)`, isolated from
    // `Unbounded` and `BoundedK(k >= 1)` via `CoreValidity::applies_to` and gated by `sess_zero_hist`)
    // run directly on the persistent incremental `cvc5` process with pointwise global lemmas and core caching.
    let use_inc_zero_hist = session.has_leaves
        && matches!(base_query.mode, EnvQueryMode::ZeroHistory)
        && matches!(
            &session.state,
            SessionBaseState::Ready(ready)
                if ready.zero_hist.is_some() || ready.zero_hist_unsupported.is_some()
        );
    if !session.has_leaves || use_inc_zero_hist {
        if use_inc_zero_hist {
            let SessionBaseState::Ready(ready) = &session.state else {
                return Err(Error::Serialization(
                    "session state unexpectedly empty".into(),
                ));
            };
            if let Some(reason) = ready.zero_hist_unsupported.clone() {
                session.sync_metrics();
                return Ok(CustomQuerySessionOutput {
                    outcome: CheckOutcome::Unknown { reason },
                    core_status: unavailable_core("query was not proved unsat"),
                    probed_bools: Vec::new(),
                });
            }
            if let Some(zh) = &ready.zero_hist
                && !lit_to_caller.contains_key(&zh.k0_lit)
            {
                lit_to_caller.insert(zh.k0_lit.clone(), None);
                assumptions.push(zh.k0_lit.clone());
            }
        }
        let validity = if use_inc_zero_hist {
            CoreValidity::BoundedK(0)
        } else {
            CoreValidity::Unbounded
        };
        let bcert = if use_inc_zero_hist {
            Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
        } else {
            Some(BoundCertificate::ZeroHistory)
        };
        let max_probe_rounds = config.tier2.provider_cegar_max_rounds;
        let mut probe_rounds_used = 0usize;
        let out = loop {
            let check_res = {
                let SessionBaseState::Ready(ready) = &mut session.state else {
                    return Err(Error::Serialization(
                        "session state unexpectedly empty".into(),
                    ));
                };
                if let Some(reason) = &ready.base_unsupported {
                    break CustomQuerySessionOutput {
                        outcome: CheckOutcome::Unknown {
                            reason: reason.clone(),
                        },
                        core_status: unavailable_core("query was not proved unsat"),
                        probed_bools: Vec::new(),
                    };
                }
                let k0_vq: &[String] = if use_inc_zero_hist {
                    ready
                        .zero_hist
                        .as_ref()
                        .map(|zh| zh.k0_value_queries.as_slice())
                        .unwrap_or(&[])
                } else {
                    &[]
                };
                let value_queries = build_session_value_queries(
                    &ready.root_value_queries,
                    k0_vq,
                    &ready.registered_value_queries,
                    probe_registered_bools,
                );
                let frame = SmtFrame {
                    frame_id,
                    fresh_anchors: Vec::new(),
                    extension_script: frame_assertions.clone(),
                    value_queries,
                    assumptions: assumptions.clone(),
                };
                ready
                    .inc_session
                    .check_scoped_frame_or_fallback(
                        &frame,
                        true,
                        validity,
                        Some(&mut session.core_cache),
                        &mut session.fallback_proxy,
                    )
                    .await?
            };

            match check_res {
                IncrementalCheckResult::Unsat { core } => {
                    let total_rounds = session
                        .pw_cache
                        .rounds_used()
                        .saturating_add(session.error_blocks.len());
                    let eff_tier =
                        effective_provider_tier_after_cache(session.provider_tier, total_rounds);
                    let mapped =
                        map_session_core_status(core, &lit_to_caller, has_caller_assumptions);
                    break CustomQuerySessionOutput {
                        outcome: CheckOutcome::Proved {
                            scope: make_scope(
                                config,
                                eff_tier,
                                TierLevel::Tier0ZeroHistory,
                                schedule,
                                bcert,
                            ),
                        },
                        core_status: mapped,
                        probed_bools: Vec::new(),
                    };
                }
                IncrementalCheckResult::Unknown { reason } => {
                    break CustomQuerySessionOutput {
                        outcome: CheckOutcome::Unknown { reason },
                        core_status: unavailable_core("query was not proved unsat"),
                        probed_bools: Vec::new(),
                    };
                }
                IncrementalCheckResult::Sat {
                    raw_model,
                    extracted_values,
                    ..
                } => {
                    let map = values_to_map(&extracted_values);
                    let cedar = {
                        let SessionBaseState::Ready(ready) = &session.state else {
                            return Err(Error::Serialization(
                                "session state unexpectedly empty".into(),
                            ));
                        };
                        decode_cedar_state(
                            &raw_model,
                            &map,
                            &ready.anchor_plan,
                            &ready.cedar_index,
                            &ready.literal_entities,
                            bundle,
                            env_bundle,
                        )?
                    };
                    let vs = bundle.augmented_schema().as_ref();
                    let events = if use_inc_zero_hist {
                        let SessionBaseState::Ready(ready) = &session.state else {
                            return Err(Error::Serialization(
                                "session state unexpectedly empty".into(),
                            ));
                        };
                        let Some(zh) = &ready.zero_hist else {
                            return Err(Error::Serialization(
                                "zero-history base unexpectedly absent".into(),
                            ));
                        };
                        materialize_tier3_trace(
                            &zh.k0_meta,
                            &map,
                            &cedar,
                            &session.universe,
                            vs,
                            config.mirror,
                        )?
                    } else {
                        materialize_pure_cedar_event(&cedar, &session.universe, vs, config.mirror)?
                    };
                    let replay = replay_single_side_capturing(
                        bundle,
                        env_bundle,
                        &replay_query,
                        allow_pre_cedar_fail_closed,
                        &events,
                        config,
                    );
                    if let SessionBaseState::Ready(ready) = &mut session.state {
                        ready.inc_session.record_replay();
                    }
                    match replay.result {
                        Ok(witness) => {
                            if session.provider_tier == ProviderModelTier::ContractOverApprox {
                                break CustomQuerySessionOutput {
                                    outcome: external_provider_symbolic_sat(
                                        config,
                                        session.provider_tier,
                                        TierLevel::Tier0ZeroHistory,
                                        schedule,
                                        Some(BoundCertificate::ZeroHistory),
                                        events.len() as u128,
                                        "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                                    ),
                                    core_status: unavailable_core("query was not proved unsat"),
                                    probed_bools: Vec::new(),
                                };
                            }
                            let probed_bools = if probe_registered_bools {
                                compute_probed_bools(
                                    session.provider_tier,
                                    &session.registered_terms,
                                    &session.registered_lits,
                                    &map,
                                    replay.last_cedar_env.as_ref(),
                                    bundle,
                                    env_bundle,
                                    !replay.prov_obs.is_empty(),
                                )
                            } else {
                                Vec::new()
                            };
                            break CustomQuerySessionOutput {
                                outcome: CheckOutcome::Counterexample { witness },
                                core_status: unavailable_core("query was not proved unsat"),
                                probed_bools,
                            };
                        }
                        Err(Error::ReplayMismatch { detail, .. })
                            if session.provider_tier == ProviderModelTier::ContractOverApprox
                                && !is_clock_discipline_mismatch(&detail) =>
                        {
                            break CustomQuerySessionOutput {
                                outcome: external_provider_symbolic_sat(
                                    config,
                                    session.provider_tier,
                                    TierLevel::Tier0ZeroHistory,
                                    schedule,
                                    Some(BoundCertificate::ZeroHistory),
                                    events.len() as u128,
                                    &detail,
                                ),
                                core_status: unavailable_core("query was not proved unsat"),
                                probed_bools: Vec::new(),
                            };
                        }
                        Err(Error::ReplayMismatch { detail, .. })
                            if session.provider_tier
                                == ProviderModelTier::UninterpretedCongruence =>
                        {
                            let last_conformed = events.last().is_some_and(|ev| {
                                bundle
                                    .lowered()
                                    .check_event_conformance(ev, config.mirror.as_mirror_rule())
                                    .is_ok()
                            });
                            let prev_obs_len = session.pw_cache.observations().len();
                            let prev_eb_len = session.error_blocks.len();
                            let learned = probe_rounds_used < max_probe_rounds && {
                                let SessionBaseState::Ready(ready) = &session.state else {
                                    return Err(Error::Serialization(
                                        "session state unexpectedly empty".into(),
                                    ));
                                };
                                record_pointwise_observations(
                                    bundle,
                                    &ready.base_prov_bindings,
                                    &cedar,
                                    &replay.prov_obs,
                                    replay.entered_cedar,
                                    last_conformed,
                                    &replay.last_response_errors,
                                    guard_prov_err,
                                    &mut session.pw_cache,
                                    &mut session.error_blocks,
                                )
                            };
                            if learned {
                                probe_rounds_used += 1;
                                if let SessionBaseState::Ready(ready) = &mut session.state {
                                    push_new_pointwise_global_lemmas(
                                        ready,
                                        &session.pw_cache,
                                        prev_obs_len,
                                        &session.error_blocks,
                                        prev_eb_len,
                                        session.provider_tier,
                                    )
                                    .await?;
                                }
                                continue;
                            }
                            break CustomQuerySessionOutput {
                                outcome: CheckOutcome::Unknown {
                                    reason: format!(
                                        "ProviderModelTier::UninterpretedCongruence 原生 Rhai 复核未复现候选模型（已精化 {probe_rounds_used} 轮）: {detail}"
                                    ),
                                },
                                core_status: unavailable_core("query was not proved unsat"),
                                probed_bools: Vec::new(),
                            };
                        }
                        Err(err) => {
                            session.sync_metrics();
                            return Err(err);
                        }
                    }
                }
            }
        };
        session.sync_metrics();
        return Ok(out);
    }

    // Fast path 2: stateful env (`has_leaves == true`) runs Tier-1 over-approx checks on the
    // persistent incremental `cvc5` process (`want_model = false`), with core caching.
    let run_tier1_inc = matches!(
        base_query.mode,
        EnvQueryMode::OverApproxTier1 | EnvQueryMode::ExactOrBounded
    );
    if run_tier1_inc {
        let t1_res = {
            let SessionBaseState::Ready(ready) = &mut session.state else {
                return Err(Error::Serialization(
                    "session state unexpectedly empty".into(),
                ));
            };
            if let Some(reason) = &ready.base_unsupported {
                IncrementalCheckResult::Unknown {
                    reason: reason.clone(),
                }
            } else {
                let frame = SmtFrame {
                    frame_id,
                    fresh_anchors: Vec::new(),
                    extension_script: frame_assertions,
                    value_queries: Vec::new(),
                    assumptions,
                };
                ready
                    .inc_session
                    .check_scoped_frame_or_fallback(
                        &frame,
                        false,
                        CoreValidity::Unbounded,
                        Some(&mut session.core_cache),
                        &mut session.fallback_proxy,
                    )
                    .await?
            }
        };

        match t1_res {
            IncrementalCheckResult::Unsat { core } => {
                let total_rounds = session
                    .pw_cache
                    .rounds_used()
                    .saturating_add(session.error_blocks.len());
                let eff_tier =
                    effective_provider_tier_after_cache(session.provider_tier, total_rounds);
                let mapped = map_session_core_status(core, &lit_to_caller, has_caller_assumptions);
                let bcert = if matches!(base_query.mode, EnvQueryMode::ExactOrBounded)
                    && session.tier_cert.tier == TierLevel::Tier2ExactDecidable
                {
                    session.tier_cert.bound_certificate.clone()
                } else {
                    None
                };
                session.sync_metrics();
                return Ok(CustomQuerySessionOutput {
                    outcome: CheckOutcome::Proved {
                        scope: make_scope(
                            config,
                            eff_tier,
                            TierLevel::Tier1AbstractOver,
                            schedule,
                            bcert,
                        ),
                    },
                    core_status: mapped,
                    probed_bools: Vec::new(),
                });
            }
            IncrementalCheckResult::Sat { .. }
                if matches!(base_query.mode, EnvQueryMode::OverApproxTier1) =>
            {
                session.sync_metrics();
                return Ok(CustomQuerySessionOutput {
                    outcome: CheckOutcome::Unknown {
                        reason: "Tier-1 过近似可满足，需转精确层或有界展开".into(),
                    },
                    core_status: unavailable_core("query was not proved unsat"),
                    probed_bools: Vec::new(),
                });
            }
            IncrementalCheckResult::Unknown { reason }
                if matches!(base_query.mode, EnvQueryMode::OverApproxTier1) =>
            {
                session.sync_metrics();
                return Ok(CustomQuerySessionOutput {
                    outcome: CheckOutcome::Unknown { reason },
                    core_status: unavailable_core("query was not proved unsat"),
                    probed_bools: Vec::new(),
                });
            }
            IncrementalCheckResult::Sat { .. } | IncrementalCheckResult::Unknown { .. } => {}
        }
    }

    // Exact / ZeroHistory delegation for stateful env: reuses pre-captured Cedar base,
    // `session.universe`, `session.tier_cert`, and `session.fallback_proxy` (skipping redundant
    // Tier-1 pre-check already completed above when `run_tier1_inc == true`).
    let (outcome, core_status, sat_map) = {
        let SessionBaseState::Ready(ready) = &session.state else {
            return Err(Error::Serialization(
                "session state unexpectedly empty".into(),
            ));
        };
        let extra_vq: &[String] = if probe_registered_bools {
            &ready.registered_value_queries
        } else {
            &[]
        };
        let sctx = SingleSideCtx {
            bundle,
            env_bundle,
            universe: &session.universe,
            plan: &ready.anchor_plan,
            index: &ready.cedar_index,
            literal_entities: &ready.literal_entities,
            base_builtins: &ready.base_builtins,
            cedar_prefix: &ready.cedar_prefix,
            compiled_base: &ready.compiled_cedar_base,
            query: base_query,
            replay_query: &replay_query,
            assumptions: &exact_assumptions,
            extra_target_asserts: &exact_target_exprs,
            extra_value_queries: extra_vq,
            allow_pre_cedar_fail_closed,
            provider_tier: session.provider_tier,
        };
        dispatch_single_side_ctx(
            &session.proc_cfg,
            &mut session.fallback_proxy,
            &sctx,
            Some(&session.tier_cert),
            run_tier1_inc,
            config,
        )
        .await?
    };

    if !run_tier1_inc {
        session.extra_user_probes += 1;
    }
    session.extra_check_sat_calls += 1;
    if matches!(outcome, CheckOutcome::Counterexample { .. }) {
        session.extra_replays += 1;
    }
    if matches!(base_query.mode, EnvQueryMode::ExactOrBounded)
        && matches!(
            session.tier_cert.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        )
    {
        session.extra_process_spawns += 1;
    }
    let probed_bools = if probe_registered_bools
        && matches!(outcome, CheckOutcome::Counterexample { .. })
        && let Some(cap) = sat_map.as_ref()
    {
        compute_probed_bools(
            session.provider_tier,
            &session.registered_terms,
            &session.registered_lits,
            &cap.extracted,
            cap.concrete_env.as_ref(),
            bundle,
            env_bundle,
            cap.has_provider_observations,
        )
    } else {
        Vec::new()
    };
    session.sync_metrics();
    Ok(CustomQuerySessionOutput {
        outcome,
        core_status,
        probed_bools,
    })
}

type ExtractedValueMap = BTreeMap<String, String>;

struct SatModelCapture {
    extracted: ExtractedValueMap,
    concrete_env: Option<(cedar_policy::Request, cedar_policy::Entities)>,
    has_provider_observations: bool,
    replayed_events: Vec<dogwood_language::Event>,
}

type SingleSolveOutput = (CheckOutcome, UnsatCoreStatus, Option<SatModelCapture>);

fn append_unique_value_queries(extra: &[String], em: &mut SmtEmitter) {
    if extra.is_empty() {
        return;
    }
    let mut seen: BTreeSet<String> = em.value_queries.iter().cloned().collect();
    for q in extra {
        if seen.insert(q.clone()) {
            em.query_value(q.clone());
        }
    }
}

fn emit_extra_target_asserts(extra_targets: &[String], em: &mut SmtEmitter) {
    for expr in extra_targets {
        if expr != "true" {
            em.assert(expr.clone());
        }
    }
}

struct SingleSideCtx<'a> {
    bundle: &'a CompiledDogwoodBundle,
    env_bundle: &'a CompiledEnvBundle,
    universe: &'a EventUniverse,
    plan: &'a CedarAnchorPlan,
    index: &'a CedarScriptIndex,
    literal_entities: &'a BTreeSet<(String, String)>,
    base_builtins: &'a BTreeSet<String>,
    cedar_prefix: &'a str,
    compiled_base: &'a CompiledBaseScript,
    query: &'a CustomEnvQuery,
    replay_query: &'a CustomEnvQuery,
    assumptions: &'a [IndexedAssumption],
    extra_target_asserts: &'a [String],
    extra_value_queries: &'a [String],
    allow_pre_cedar_fail_closed: bool,
    provider_tier: ProviderModelTier,
}

#[allow(clippy::too_many_arguments)]
async fn solve_env_custom_query_internal(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    base_query: &CustomEnvQuery,
    assumption_terms: &[(String, Term)],
    polarities: &BTreeMap<String, LeafPolarity>,
    allow_pre_cedar_fail_closed: bool,
    config: &AnalysisConfig,
) -> Result<(CheckOutcome, UnsatCoreStatus)> {
    let (outcome, core, _) = solve_env_custom_query_with_events(
        bundle,
        env_bundle,
        base_query,
        assumption_terms,
        polarities,
        allow_pre_cedar_fail_closed,
        config,
    )
    .await?;
    Ok((outcome, core))
}

#[allow(clippy::too_many_arguments)]
async fn solve_env_custom_query_with_events(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    base_query: &CustomEnvQuery,
    assumption_terms: &[(String, Term)],
    polarities: &BTreeMap<String, LeafPolarity>,
    allow_pre_cedar_fail_closed: bool,
    config: &AnalysisConfig,
) -> Result<(
    CheckOutcome,
    UnsatCoreStatus,
    Option<Vec<dogwood_language::Event>>,
)> {
    config.validate()?;
    for (name, term) in assumption_terms {
        if term.type_of() != TermType::Bool {
            return Err(Error::InvalidArgs(format!(
                "assumption `{name}` 必须为 Bool 类型，实际为 {:?}",
                term.type_of()
            )));
        }
    }

    let schedule = DeploymentSchedule::ColdStart;
    let provider_tier = env_provider_tier(bundle, env_bundle, config);
    let universe = build_universe_for_config(&[bundle], env_bundle.env(), config);
    if !universe.has_decision_sig() {
        let core = if assumption_terms.is_empty() {
            unavailable_core("no assumptions supplied")
        } else {
            UnsatCoreStatus::ConfirmedEmpty
        };
        return Ok((
            CheckOutcome::Proved {
                scope: make_scope(
                    config,
                    provider_tier,
                    TierLevel::Tier0ZeroHistory,
                    schedule,
                    Some(BoundCertificate::ZeroHistory),
                ),
            },
            core,
            None,
        ));
    }

    let pin_ctx_paths = collect_pin_context_paths(&universe);
    let anchor_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &pin_ctx_paths, &BTreeSet::new(), false);

    let mut all_extra = base_query.target_terms.clone();
    all_extra.extend(anchor_plan.asserts.clone());
    let mut anchor_ids: Vec<Option<String>> = Vec::with_capacity(assumption_terms.len());
    for (idx, (_, term)) in assumption_terms.iter().enumerate() {
        if *term == Term::from(true) || *term == Term::from(false) {
            anchor_ids.push(None);
            continue;
        }
        let anchor_id = format!("{DOGWOOD_ANCHOR_PREFIX}assump_{idx}");
        let var = Term::Var(TermVar {
            id: SmolStr::new(&anchor_id),
            ty: TermType::Bool,
        });
        all_extra.push(term_factory::eq(var, term.clone()));
        anchor_ids.push(Some(anchor_id));
    }
    let asserts = env_bundle.build_query_asserts(all_extra);

    let captured = capture_cedar_block(asserts, env_bundle.symenv()).await?;
    if let Some(reason) = captured.short_circuited_unsupported {
        return Ok((
            CheckOutcome::Unknown { reason },
            unavailable_core("query was not proved unsat"),
            None,
        ));
    }
    if captured.short_circuited_unsat {
        let (tier, bcert) = match base_query.mode {
            EnvQueryMode::ZeroHistory => (
                TierLevel::Tier0ZeroHistory,
                Some(BoundCertificate::ZeroHistory),
            ),
            EnvQueryMode::OverApproxTier1 => (TierLevel::Tier1AbstractOver, None),
            EnvQueryMode::ExactOrBounded => (
                TierLevel::Tier0ZeroHistory,
                Some(BoundCertificate::ZeroHistory),
            ),
        };
        // 所有附加等式均为 `fresh_var == term`（必可满足），短路 UNSAT 严格证明基础查询本身不可满足。
        let core = if assumption_terms.is_empty() {
            unavailable_core("no assumptions supplied")
        } else {
            UnsatCoreStatus::ConfirmedEmpty
        };
        return Ok((
            CheckOutcome::Proved {
                scope: make_scope(config, provider_tier, tier, schedule, bcert),
            },
            core,
            None,
        ));
    }

    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index =
        index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
    let literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    let cedar_prefix = render_items(&clean_items);

    let mut indexed_assumptions = Vec::with_capacity(assumption_terms.len());
    for ((caller_name, term), anchor_opt) in assumption_terms.iter().zip(anchor_ids.iter()) {
        if *term == Term::from(true) {
            indexed_assumptions.push(IndexedAssumption {
                caller_name: caller_name.clone(),
                term_smt: "true".to_string(),
            });
        } else if *term == Term::from(false) {
            indexed_assumptions.push(IndexedAssumption {
                caller_name: caller_name.clone(),
                term_smt: "false".to_string(),
            });
        } else if let Some(anchor_id) = anchor_opt
            && let Some((smt_name, _)) = cedar_index.var_smt(anchor_id)
        {
            indexed_assumptions.push(IndexedAssumption {
                caller_name: caller_name.clone(),
                term_smt: smt_name.to_string(),
            });
        } else {
            // 若 symcc 省略了某个锚符号，回退为将全部假设直接并入 target_terms，保证健全性并标 Unavailable。
            let mut merged_query = base_query.clone();
            merged_query
                .target_terms
                .extend(assumption_terms.iter().map(|(_, t)| t.clone()));
            let (outcome, _) = Box::pin(solve_env_custom_query_internal(
                bundle,
                env_bundle,
                &merged_query,
                &[],
                polarities,
                allow_pre_cedar_fail_closed,
                config,
            ))
            .await?;
            return Ok((
                outcome,
                unavailable_core(format!(
                    "missing SMT anchor symbol for assumption `{caller_name}`"
                )),
                None,
            ));
        }
    }

    let replay_query = if assumption_terms.is_empty() {
        base_query.clone()
    } else {
        let mut q = base_query.clone();
        q.target_terms
            .extend(assumption_terms.iter().map(|(_, t)| t.clone()));
        q
    };

    let compiled_base = CompiledBaseScript::compile(&cedar_prefix)?;
    let sctx = SingleSideCtx {
        bundle,
        env_bundle,
        universe: &universe,
        plan: &anchor_plan,
        index: &cedar_index,
        literal_entities: &literal_entities,
        base_builtins: &builtins,
        cedar_prefix: &cedar_prefix,
        compiled_base: &compiled_base,
        query: base_query,
        replay_query: &replay_query,
        assumptions: &indexed_assumptions,
        extra_target_asserts: &[],
        extra_value_queries: &[],
        allow_pre_cedar_fail_closed,
        provider_tier,
    };

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg.clone());
    let cert_opt = if matches!(base_query.mode, EnvQueryMode::ExactOrBounded) {
        Some(classify_bundle_for_query(
            bundle,
            Some(&universe),
            polarities,
            config,
        )?)
    } else {
        None
    };
    let (outcome, core, capture) = dispatch_single_side_ctx(
        &proc_cfg,
        &mut proxy,
        &sctx,
        cert_opt.as_ref(),
        false,
        config,
    )
    .await?;
    proxy.clean_up().await;
    Ok((outcome, core, capture.map(|c| c.replayed_events)))
}

async fn dispatch_single_side_ctx(
    proc_cfg: &Cvc5ProcessConfig,
    proxy: &mut JoinedProxySolver,
    sctx: &SingleSideCtx<'_>,
    precomputed_cert: Option<&TierCertificate>,
    skip_tier1_precheck: bool,
    config: &AnalysisConfig,
) -> Result<SingleSolveOutput> {
    let schedule = DeploymentSchedule::ColdStart;
    let has_leaves = !sctx.bundle.executable_leaves().is_empty();

    match sctx.query.mode {
        EnvQueryMode::ZeroHistory => {
            let bcert = if has_leaves {
                Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
            } else {
                Some(BoundCertificate::ZeroHistory)
            };
            solve_single_tier3_or_pure(
                proxy,
                sctx,
                if has_leaves { Some(0) } else { None },
                TierLevel::Tier0ZeroHistory,
                bcert,
                true,
                config,
            )
            .await
        }
        EnvQueryMode::OverApproxTier1 => {
            if !has_leaves {
                solve_single_tier3_or_pure(
                    proxy,
                    sctx,
                    None,
                    TierLevel::Tier0ZeroHistory,
                    Some(BoundCertificate::ZeroHistory),
                    true,
                    config,
                )
                .await
            } else {
                let (res, act_map) = run_single_tier1(proxy, sctx, config).await?;
                match res {
                    ProxyCheckResult::Unsat { core_status, .. } => {
                        let mapped = if sctx.assumptions.is_empty() {
                            unavailable_core("no assumptions supplied")
                        } else {
                            map_core_status(core_status, &act_map)
                        };
                        Ok((
                            CheckOutcome::Proved {
                                scope: make_scope(
                                    config,
                                    sctx.provider_tier,
                                    TierLevel::Tier1AbstractOver,
                                    schedule,
                                    None,
                                ),
                            },
                            mapped,
                            None,
                        ))
                    }
                    ProxyCheckResult::Sat { .. } => Ok((
                        CheckOutcome::Unknown {
                            reason: "Tier-1 过近似可满足，需转精确层或有界展开".into(),
                        },
                        unavailable_core("query was not proved unsat"),
                        None,
                    )),
                    ProxyCheckResult::Unknown { reason } => Ok((
                        CheckOutcome::Unknown { reason },
                        unavailable_core("query was not proved unsat"),
                        None,
                    )),
                }
            }
        }
        EnvQueryMode::ExactOrBounded => {
            let owned_cert;
            let cert = match precomputed_cert {
                Some(c) => c,
                None => {
                    let pols = all_leaves_bipolar(sctx.bundle.executable_leaves());
                    owned_cert =
                        classify_bundle_for_query(sctx.bundle, Some(sctx.universe), &pols, config)?;
                    &owned_cert
                }
            };
            match cert.tier {
                TierLevel::Tier0ZeroHistory => {
                    solve_single_tier3_or_pure(
                        proxy,
                        sctx,
                        None,
                        TierLevel::Tier0ZeroHistory,
                        cert.bound_certificate.clone(),
                        true,
                        config,
                    )
                    .await
                }
                TierLevel::Tier1AbstractOver => Err(Error::Serialization(
                    "classify_bundle_for_query 不应直接返回 Tier1AbstractOver".into(),
                )),
                TierLevel::Tier2ExactDecidable => {
                    if !skip_tier1_precheck {
                        // 先走 Tier-1 极速全域过近似预检（UNSAT 即全域无界证明且可提取健全假设核）。
                        let (t1_res, t1_map) = run_single_tier1(proxy, sctx, config).await?;
                        if let ProxyCheckResult::Unsat { core_status, .. } = t1_res {
                            let mapped = if sctx.assumptions.is_empty() {
                                unavailable_core("no assumptions supplied")
                            } else {
                                map_core_status(core_status, &t1_map)
                            };
                            return Ok((
                                CheckOutcome::Proved {
                                    scope: make_scope(
                                        config,
                                        sctx.provider_tier,
                                        TierLevel::Tier1AbstractOver,
                                        schedule,
                                        cert.bound_certificate.clone(),
                                    ),
                                },
                                mapped,
                                None,
                            ));
                        }
                    }
                    match cert.fragment {
                        Some(DecidableFragment::FlatMultiplicity) => {
                            let stages = cert
                                .slot_schedule
                                .as_ref()
                                .map(|s| s.stages.clone())
                                .unwrap_or_else(|| vec![1]);
                            solve_single_tier2_widening(
                                proxy,
                                sctx,
                                &stages,
                                cert.bound_certificate.clone(),
                                config,
                            )
                            .await
                        }
                        Some(DecidableFragment::BapaDistinct { .. }) => {
                            if let Some(plan) = analyze_bapa_distinct_leaves_with_mirror(
                                sctx.bundle.executable_leaves(),
                                sctx.universe,
                                config.clock,
                                config.mirror,
                            ) {
                                solve_single_bapa_distinct(
                                    proxy,
                                    sctx,
                                    &plan,
                                    cert.bound_certificate.clone(),
                                    config,
                                )
                                .await
                            } else {
                                let k = config.max_history_k;
                                solve_single_tier3_or_pure(
                                    proxy,
                                    sctx,
                                    Some(k),
                                    TierLevel::Tier3BoundedK(k),
                                    Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                                    false,
                                    config,
                                )
                                .await
                            }
                        }
                        Some(DecidableFragment::SmallTraceMem0 { complete_k, .. }) => {
                            solve_single_tier3_or_pure(
                                proxy,
                                sctx,
                                Some(complete_k),
                                TierLevel::Tier2ExactDecidable,
                                cert.bound_certificate.clone(),
                                true,
                                config,
                            )
                            .await
                        }
                        Some(DecidableFragment::PropositionalClockMonitor { .. }) => {
                            if let Some((outcome, vals)) = solve_single_clock_monitor(
                                proc_cfg,
                                sctx,
                                cert.bound_certificate.clone(),
                                config,
                            )
                            .await?
                            {
                                Ok((
                                    outcome,
                                    unavailable_core(
                                        "clock-monitor CEGAR proof does not expose assumption core",
                                    ),
                                    vals,
                                ))
                            } else {
                                let k = config.max_history_k;
                                solve_single_tier3_or_pure(
                                    proxy,
                                    sctx,
                                    Some(k),
                                    TierLevel::Tier3BoundedK(k),
                                    Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                                    false,
                                    config,
                                )
                                .await
                            }
                        }
                        Some(DecidableFragment::HorizonDensityBounded { complete_k }) => {
                            solve_single_tier3_or_pure(
                                proxy,
                                sctx,
                                Some(complete_k),
                                TierLevel::Tier2ExactDecidable,
                                cert.bound_certificate.clone(),
                                true,
                                config,
                            )
                            .await
                        }
                        _ => {
                            let k = config.max_history_k;
                            solve_single_tier3_or_pure(
                                proxy,
                                sctx,
                                Some(k),
                                TierLevel::Tier3BoundedK(k),
                                Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                                false,
                                config,
                            )
                            .await
                        }
                    }
                }
                TierLevel::Tier3BoundedK(k) => {
                    if !skip_tier1_precheck {
                        let (t1_res, t1_map) = run_single_tier1(proxy, sctx, config).await?;
                        if let ProxyCheckResult::Unsat { core_status, .. } = t1_res {
                            let mapped = if sctx.assumptions.is_empty() {
                                unavailable_core("no assumptions supplied")
                            } else {
                                map_core_status(core_status, &t1_map)
                            };
                            return Ok((
                                CheckOutcome::Proved {
                                    scope: make_scope(
                                        config,
                                        sctx.provider_tier,
                                        TierLevel::Tier1AbstractOver,
                                        schedule,
                                        None,
                                    ),
                                },
                                mapped,
                                None,
                            ));
                        }
                    }
                    solve_single_tier3_or_pure(
                        proxy,
                        sctx,
                        Some(k),
                        TierLevel::Tier3BoundedK(k),
                        cert.bound_certificate
                            .clone()
                            .or(Some(BoundCertificate::BoundedFallback { max_history_k: k })),
                        false,
                        config,
                    )
                    .await
                }
            }
        }
    }
}

pub(crate) fn collect_pin_context_paths(universe: &EventUniverse) -> BTreeSet<Vec<String>> {
    let mut paths = BTreeSet::new();
    for sig in &universe.signatures {
        for pins in &sig.side_pins {
            for pin in pins {
                if pin.root() == dogwood_language::EventPinRoot::Context {
                    paths.insert(pin.target_path().to_vec());
                }
            }
        }
    }
    paths
}

async fn run_single_tier1(
    proxy: &mut JoinedProxySolver,
    ctx: &SingleSideCtx<'_>,
    config: &AnalysisConfig,
) -> Result<(ProxyCheckResult, BTreeMap<String, String>)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    let bridge = CedarBridge::build(ctx.plan, ctx.index, &mut em);
    encode_tier1_over_approx_with_universe(
        &[(ctx.bundle, &bridge)],
        Some(ctx.universe),
        DeploymentSchedule::ColdStart,
        config,
        &mut em,
    );
    let bindings =
        emit_provider_constraints(&[(ctx.bundle, &bridge, ctx.index)], None, config, &mut em);
    apply_single_side_provider_err_guards(
        &bindings,
        ctx.query,
        ctx.allow_pre_cedar_fail_closed,
        &mut em,
    );
    emit_extra_target_asserts(ctx.extra_target_asserts, &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!(
                    "保守回退（存在暂不支持的符号类型或表达式）: {}",
                    em.unsupported_reasons.join("; ")
                ),
            },
            BTreeMap::new(),
        ));
    }
    let (act_lits, act_map) = emit_assumption_activations(ctx.assumptions, &mut em);
    frame.extension_script = em.lines;
    frame.value_queries = Vec::new();
    frame.assumptions = act_lits;
    let res = proxy
        .execute_compiled_frame_with_model_opt(ctx.compiled_base, &frame, false)
        .await?;
    Ok((res, act_map))
}

async fn solve_single_tier2_widening(
    proxy: &mut JoinedProxySolver,
    ctx: &SingleSideCtx<'_>,
    stages: &[usize],
    bound_cert: Option<BoundCertificate>,
    config: &AnalysisConfig,
) -> Result<SingleSolveOutput> {
    let schedule = DeploymentSchedule::ColdStart;
    let mut pw_cache = PointwiseProviderCache::new(config.tier2.provider_cegar_max_rounds);
    let mut error_blocks: Vec<ProviderErrorBlock> = Vec::new();
    let allow_error_blocking =
        should_guard_single_side_provider_errors(ctx.query, ctx.allow_pre_cedar_fail_closed);
    let mut final_core = unavailable_core("no assumptions supplied");

    for (stage_idx, &num_slots) in stages.iter().enumerate() {
        let is_final_stage = stage_idx + 1 == stages.len();
        loop {
            let cache_opt = (ctx.provider_tier == ProviderModelTier::UninterpretedCongruence
                && pw_cache.rounds_used() > 0)
                .then_some(&pw_cache);
            let (res, meta, bindings, act_map) = run_single_tier2_stage(
                proxy,
                ctx,
                num_slots,
                None,
                cache_opt,
                &error_blocks,
                config,
            )
            .await?;
            match res {
                ProxyCheckResult::Unsat { core_status, .. } => {
                    if is_final_stage && !ctx.assumptions.is_empty() {
                        final_core = map_core_status(core_status, &act_map);
                    }
                    break;
                }
                ProxyCheckResult::Unknown { reason } => {
                    return Ok((
                        CheckOutcome::Unknown { reason },
                        unavailable_core("query was not proved unsat"),
                        None,
                    ));
                }
                ProxyCheckResult::Sat {
                    extracted_values, ..
                } => {
                    let mut map = values_to_map(&extracted_values);
                    let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                    let mut used_meta = meta;
                    let mut used_bindings = bindings;

                    // 若总重数超过重放预算，先在预算内尝试一次更小重数模型；仍不可满足则确认超预算。
                    if tier2_total_history(&used_meta, &map)
                        > config.replay_budget.max_replay_events as u128
                    {
                        let cap = config.replay_budget.max_replay_events as u64;
                        let (small_res, small_meta, small_bindings, _) = run_single_tier2_stage(
                            proxy,
                            ctx,
                            num_slots,
                            Some(cap),
                            cache_opt,
                            &error_blocks,
                            config,
                        )
                        .await?;
                        if let ProxyCheckResult::Sat {
                            extracted_values: sv,
                            ..
                        } = small_res
                        {
                            map = values_to_map(&sv);
                            raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                            used_meta = small_meta;
                            used_bindings = small_bindings;
                        }
                    }

                    let cedar = decode_cedar_state(
                        &raw_model,
                        &map,
                        ctx.plan,
                        ctx.index,
                        ctx.literal_entities,
                        ctx.bundle,
                        ctx.env_bundle,
                    )?;
                    let vs = ctx.bundle.augmented_schema().as_ref();
                    match materialize_tier2_or_budget(
                        &used_meta,
                        &map,
                        &cedar,
                        ctx.universe,
                        vs,
                        schedule,
                        config,
                    )? {
                        MaterializedTrace::OverBudget {
                            required_len,
                            witness,
                        } => {
                            let total_rounds =
                                pw_cache.rounds_used().saturating_add(error_blocks.len());
                            let eff_tier = effective_provider_tier_after_cache(
                                ctx.provider_tier,
                                total_rounds,
                            );
                            if !provider_tier_is_exact(eff_tier) {
                                if eff_tier == ProviderModelTier::ContractOverApprox {
                                    return Ok((
                                        CheckOutcome::SymbolicSat {
                                            scope: make_scope(
                                                config,
                                                eff_tier,
                                                TierLevel::Tier2ExactDecidable,
                                                schedule,
                                                bound_cert.clone(),
                                            ),
                                            required_len,
                                            reason: format!(
                                                "ProviderModelTier::ContractOverApprox: 含无本地实现外部 Provider（implementation: None）的 Tier-2 模型总历史事件数 ({required_len}) 超过 replay_budget.max_replay_events={}",
                                                config.replay_budget.max_replay_events
                                            ),
                                            witness: Some(witness),
                                        },
                                        unavailable_core("query was not proved unsat"),
                                        None,
                                    ));
                                }
                                return Ok((
                                    CheckOutcome::Unknown {
                                        reason: format!(
                                            "ProviderModelTier::{eff_tier:?} Tier-2 模型总历史事件数 ({required_len}) 超过 replay_budget.max_replay_events={} 且未经原生 Rhai 复核，保守降级 Unknown",
                                            config.replay_budget.max_replay_events
                                        ),
                                    },
                                    unavailable_core("query was not proved unsat"),
                                    None,
                                ));
                            }
                            return Ok((
                                CheckOutcome::SymbolicSat {
                                    scope: make_scope(
                                        config,
                                        eff_tier,
                                        TierLevel::Tier2ExactDecidable,
                                        schedule,
                                        bound_cert,
                                    ),
                                    required_len,
                                    reason: format!(
                                        "Tier-2 精确重数模型总历史事件数超过 replay_budget.max_replay_events={}，按决策 2A 签发 SymbolicSatOverBudget",
                                        config.replay_budget.max_replay_events
                                    ),
                                    witness: Some(witness),
                                },
                                unavailable_core("query was not proved unsat"),
                                None,
                            ));
                        }
                        MaterializedTrace::Events(events) => {
                            let replay = replay_single_side_capturing(
                                ctx.bundle,
                                ctx.env_bundle,
                                ctx.replay_query,
                                ctx.allow_pre_cedar_fail_closed,
                                &events,
                                config,
                            );
                            match replay.result {
                                Ok(witness) => {
                                    if ctx.provider_tier == ProviderModelTier::ContractOverApprox {
                                        return Ok((
                                            external_provider_symbolic_sat(
                                                config,
                                                ctx.provider_tier,
                                                TierLevel::Tier2ExactDecidable,
                                                schedule,
                                                bound_cert.clone(),
                                                events.len() as u128,
                                                "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                                            ),
                                            unavailable_core("query was not proved unsat"),
                                            None,
                                        ));
                                    }
                                    return Ok((
                                        CheckOutcome::Counterexample { witness },
                                        unavailable_core("query was not proved unsat"),
                                        Some(SatModelCapture {
                                            extracted: map,
                                            concrete_env: replay.last_cedar_env,
                                            has_provider_observations: !replay.prov_obs.is_empty(),
                                            replayed_events: events,
                                        }),
                                    ));
                                }
                                Err(Error::ReplayMismatch { detail, .. })
                                    if ctx.provider_tier
                                        == ProviderModelTier::ContractOverApprox
                                        && !is_clock_discipline_mismatch(&detail) =>
                                {
                                    return Ok((
                                        external_provider_symbolic_sat(
                                            config,
                                            ctx.provider_tier,
                                            TierLevel::Tier2ExactDecidable,
                                            schedule,
                                            bound_cert.clone(),
                                            events.len() as u128,
                                            &detail,
                                        ),
                                        unavailable_core("query was not proved unsat"),
                                        None,
                                    ));
                                }
                                Err(Error::ReplayMismatch { detail, .. })
                                    if ctx.provider_tier
                                        == ProviderModelTier::UninterpretedCongruence =>
                                {
                                    let last_conformed = events.last().is_some_and(|ev| {
                                        ctx.bundle
                                            .lowered()
                                            .check_event_conformance(
                                                ev,
                                                config.mirror.as_mirror_rule(),
                                            )
                                            .is_ok()
                                    });
                                    if record_pointwise_observations(
                                        ctx.bundle,
                                        &used_bindings,
                                        &cedar,
                                        &replay.prov_obs,
                                        replay.entered_cedar,
                                        last_conformed,
                                        &replay.last_response_errors,
                                        allow_error_blocking,
                                        &mut pw_cache,
                                        &mut error_blocks,
                                    ) {
                                        continue;
                                    }
                                    return Ok((
                                        CheckOutcome::Unknown {
                                            reason: format!(
                                                "ProviderModelTier::UninterpretedCongruence 原生 Rhai 复核未复现候选模型（已精化 {} 轮）: {detail}",
                                                pw_cache
                                                    .rounds_used()
                                                    .saturating_add(error_blocks.len())
                                            ),
                                        },
                                        unavailable_core("query was not proved unsat"),
                                        None,
                                    ));
                                }
                                Err(err) => return Err(err),
                            }
                        }
                    }
                }
            }
        }
    }
    let eff_tier = effective_provider_tier_after_cache(
        ctx.provider_tier,
        pw_cache.rounds_used().saturating_add(error_blocks.len()),
    );
    Ok((
        CheckOutcome::Proved {
            scope: make_scope(
                config,
                eff_tier,
                TierLevel::Tier2ExactDecidable,
                schedule,
                bound_cert,
            ),
        },
        final_core,
        None,
    ))
}

async fn run_single_tier2_stage(
    proxy: &mut JoinedProxySolver,
    ctx: &SingleSideCtx<'_>,
    num_slots: usize,
    max_hist_override: Option<u64>,
    pointwise_cache: Option<&PointwiseProviderCache>,
    error_blocks: &[ProviderErrorBlock],
    config: &AnalysisConfig,
) -> Result<(
    ProxyCheckResult,
    Tier2EncodedMeta,
    Vec<ProviderCallBinding>,
    BTreeMap<String, String>,
)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(ctx.plan, ctx.index, ctx.literal_entities, &mut em);
    let bridge = CedarBridge::build(ctx.plan, ctx.index, &mut em);
    let meta = encode_tier2_flat_multiplicity(
        &[(ctx.bundle, &bridge)],
        ctx.universe,
        num_slots,
        max_hist_override,
        config,
        &mut em,
    );
    let mut bindings = emit_provider_constraints(
        &[(ctx.bundle, &bridge, ctx.index)],
        pointwise_cache,
        config,
        &mut em,
    );
    enrich_decimal_pointwise_bindings(&mut bindings, &[&bridge], pointwise_cache, &mut em);
    emit_provider_error_blocks(&bindings, error_blocks, &mut em);
    apply_single_side_provider_err_guards(
        &bindings,
        ctx.query,
        ctx.allow_pre_cedar_fail_closed,
        &mut em,
    );
    emit_extra_target_asserts(ctx.extra_target_asserts, &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!(
                    "保守回退（存在暂不支持的符号类型或表达式）: {}",
                    em.unsupported_reasons.join("; ")
                ),
            },
            meta,
            bindings,
            BTreeMap::new(),
        ));
    }
    let (act_lits, act_map) = emit_assumption_activations(ctx.assumptions, &mut em);
    append_unique_value_queries(ctx.extra_value_queries, &mut em);
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    frame.assumptions = act_lits;
    let res = proxy
        .execute_compiled_frame(ctx.compiled_base, &frame)
        .await?;
    Ok((res, meta, bindings, act_map))
}

async fn solve_single_bapa_distinct(
    proxy: &mut JoinedProxySolver,
    ctx: &SingleSideCtx<'_>,
    bapa_plan: &BapaDistinctPlan,
    bound_cert: Option<BoundCertificate>,
    config: &AnalysisConfig,
) -> Result<SingleSolveOutput> {
    let schedule = DeploymentSchedule::ColdStart;
    let mut pw_cache = PointwiseProviderCache::new(config.tier2.provider_cegar_max_rounds);
    let mut error_blocks: Vec<ProviderErrorBlock> = Vec::new();
    let allow_error_blocking =
        should_guard_single_side_provider_errors(ctx.query, ctx.allow_pre_cedar_fail_closed);

    loop {
        let cache_opt = (ctx.provider_tier == ProviderModelTier::UninterpretedCongruence
            && pw_cache.rounds_used() > 0)
            .then_some(&pw_cache);
        let (res, meta, bindings, act_map) = run_single_bapa_stage(
            proxy,
            ctx,
            bapa_plan,
            None,
            cache_opt,
            &error_blocks,
            config,
        )
        .await?;
        match res {
            ProxyCheckResult::Unsat { core_status, .. } => {
                let eff_tier = effective_provider_tier_after_cache(
                    ctx.provider_tier,
                    pw_cache.rounds_used().saturating_add(error_blocks.len()),
                );
                let mapped = if ctx.assumptions.is_empty() {
                    unavailable_core("no assumptions supplied")
                } else {
                    map_core_status(core_status, &act_map)
                };
                return Ok((
                    CheckOutcome::Proved {
                        scope: make_scope(
                            config,
                            eff_tier,
                            TierLevel::Tier2ExactDecidable,
                            schedule,
                            bound_cert,
                        ),
                    },
                    mapped,
                    None,
                ));
            }
            ProxyCheckResult::Unknown { reason } => {
                return Ok((
                    CheckOutcome::Unknown { reason },
                    unavailable_core("query was not proved unsat"),
                    None,
                ));
            }
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let mut map = values_to_map(&extracted_values);
                let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                let mut used_meta = meta;
                let mut used_bindings = bindings;

                let total_hist = map
                    .get(&used_meta.total_history_var)
                    .and_then(|s| decode_smt_int(s))
                    .map(|v| v.max(0) as u128)
                    .unwrap_or(0);
                if total_hist > config.replay_budget.max_replay_events as u128 {
                    let cap = config.replay_budget.max_replay_events as u64;
                    let (small_res, small_meta, small_bindings, _) = run_single_bapa_stage(
                        proxy,
                        ctx,
                        bapa_plan,
                        Some(cap),
                        cache_opt,
                        &error_blocks,
                        config,
                    )
                    .await?;
                    if let ProxyCheckResult::Sat {
                        extracted_values: sv,
                        ..
                    } = small_res
                    {
                        map = values_to_map(&sv);
                        raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                        used_meta = small_meta;
                        used_bindings = small_bindings;
                    }
                }

                let cedar = decode_cedar_state(
                    &raw_model,
                    &map,
                    ctx.plan,
                    ctx.index,
                    ctx.literal_entities,
                    ctx.bundle,
                    ctx.env_bundle,
                )?;
                let vs = ctx.bundle.augmented_schema().as_ref();
                match materialize_bapa_to_events(
                    &used_meta,
                    &map,
                    &cedar,
                    ctx.universe,
                    vs,
                    config,
                )? {
                    MaterializedTrace::OverBudget {
                        required_len,
                        witness,
                    } => {
                        let total_rounds =
                            pw_cache.rounds_used().saturating_add(error_blocks.len());
                        let eff_tier =
                            effective_provider_tier_after_cache(ctx.provider_tier, total_rounds);
                        if !provider_tier_is_exact(eff_tier) {
                            if eff_tier == ProviderModelTier::ContractOverApprox {
                                return Ok((
                                    CheckOutcome::SymbolicSat {
                                        scope: make_scope(
                                            config,
                                            eff_tier,
                                            TierLevel::Tier2ExactDecidable,
                                            schedule,
                                            bound_cert.clone(),
                                        ),
                                        required_len,
                                        reason: format!(
                                            "ProviderModelTier::ContractOverApprox: 含无本地实现外部 Provider（implementation: None）的 BAPA 模型总事件数 ({required_len}) 超过 replay_budget.max_replay_events={}",
                                            config.replay_budget.max_replay_events
                                        ),
                                        witness: Some(witness),
                                    },
                                    unavailable_core("query was not proved unsat"),
                                    None,
                                ));
                            }
                            return Ok((
                                CheckOutcome::Unknown {
                                    reason: format!(
                                        "ProviderModelTier::{eff_tier:?} BAPA 模型总事件数 ({required_len}) 超过 replay_budget.max_replay_events={} 且未经原生 Rhai 复核，保守降级 Unknown",
                                        config.replay_budget.max_replay_events
                                    ),
                                },
                                unavailable_core("query was not proved unsat"),
                                None,
                            ));
                        }
                        return Ok((
                            CheckOutcome::SymbolicSat {
                                scope: make_scope(
                                    config,
                                    eff_tier,
                                    TierLevel::Tier2ExactDecidable,
                                    schedule,
                                    bound_cert,
                                ),
                                required_len,
                                reason: format!(
                                    "BAPA count_distinct_within 精确模型总事件数超过 replay_budget.max_replay_events={}，签发 SymbolicSatOverBudget",
                                    config.replay_budget.max_replay_events
                                ),
                                witness: Some(witness),
                            },
                            unavailable_core("query was not proved unsat"),
                            None,
                        ));
                    }
                    MaterializedTrace::Events(events) => {
                        let replay = replay_single_side_capturing(
                            ctx.bundle,
                            ctx.env_bundle,
                            ctx.replay_query,
                            ctx.allow_pre_cedar_fail_closed,
                            &events,
                            config,
                        );
                        match replay.result {
                            Ok(witness) => {
                                if ctx.provider_tier == ProviderModelTier::ContractOverApprox {
                                    return Ok((
                                        external_provider_symbolic_sat(
                                            config,
                                            ctx.provider_tier,
                                            TierLevel::Tier2ExactDecidable,
                                            schedule,
                                            bound_cert.clone(),
                                            events.len() as u128,
                                            "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                                        ),
                                        unavailable_core("query was not proved unsat"),
                                        None,
                                    ));
                                }
                                return Ok((
                                    CheckOutcome::Counterexample { witness },
                                    unavailable_core("query was not proved unsat"),
                                    Some(SatModelCapture {
                                        extracted: map,
                                        concrete_env: replay.last_cedar_env,
                                        has_provider_observations: !replay.prov_obs.is_empty(),
                                        replayed_events: events,
                                    }),
                                ));
                            }
                            Err(Error::ReplayMismatch { detail, .. })
                                if ctx.provider_tier == ProviderModelTier::ContractOverApprox
                                    && !is_clock_discipline_mismatch(&detail) =>
                            {
                                return Ok((
                                    external_provider_symbolic_sat(
                                        config,
                                        ctx.provider_tier,
                                        TierLevel::Tier2ExactDecidable,
                                        schedule,
                                        bound_cert.clone(),
                                        events.len() as u128,
                                        &detail,
                                    ),
                                    unavailable_core("query was not proved unsat"),
                                    None,
                                ));
                            }
                            Err(Error::ReplayMismatch { detail, .. })
                                if ctx.provider_tier
                                    == ProviderModelTier::UninterpretedCongruence =>
                            {
                                let last_conformed = events.last().is_some_and(|ev| {
                                    ctx.bundle
                                        .lowered()
                                        .check_event_conformance(ev, config.mirror.as_mirror_rule())
                                        .is_ok()
                                });
                                if record_pointwise_observations(
                                    ctx.bundle,
                                    &used_bindings,
                                    &cedar,
                                    &replay.prov_obs,
                                    replay.entered_cedar,
                                    last_conformed,
                                    &replay.last_response_errors,
                                    allow_error_blocking,
                                    &mut pw_cache,
                                    &mut error_blocks,
                                ) {
                                    continue;
                                }
                                return Ok((
                                    CheckOutcome::Unknown {
                                        reason: format!(
                                            "ProviderModelTier::UninterpretedCongruence 原生 Rhai 复核未复现候选模型（已精化 {} 轮）: {detail}",
                                            pw_cache
                                                .rounds_used()
                                                .saturating_add(error_blocks.len())
                                        ),
                                    },
                                    unavailable_core("query was not proved unsat"),
                                    None,
                                ));
                            }
                            Err(err) => return Err(err),
                        }
                    }
                }
            }
        }
    }
}

async fn run_single_bapa_stage(
    proxy: &mut JoinedProxySolver,
    ctx: &SingleSideCtx<'_>,
    bapa_plan: &BapaDistinctPlan,
    max_hist_override: Option<u64>,
    pointwise_cache: Option<&PointwiseProviderCache>,
    error_blocks: &[ProviderErrorBlock],
    config: &AnalysisConfig,
) -> Result<(
    ProxyCheckResult,
    BapaEncodedMeta,
    Vec<ProviderCallBinding>,
    BTreeMap<String, String>,
)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(ctx.plan, ctx.index, ctx.literal_entities, &mut em);
    let bridge = CedarBridge::build(ctx.plan, ctx.index, &mut em);
    let meta = encode_bapa_distinct(
        &[(ctx.bundle, &bridge)],
        bapa_plan,
        ctx.universe,
        max_hist_override,
        config,
        &mut em,
    );
    let mut bindings = emit_provider_constraints(
        &[(ctx.bundle, &bridge, ctx.index)],
        pointwise_cache,
        config,
        &mut em,
    );
    enrich_decimal_pointwise_bindings(&mut bindings, &[&bridge], pointwise_cache, &mut em);
    emit_provider_error_blocks(&bindings, error_blocks, &mut em);
    apply_single_side_provider_err_guards(
        &bindings,
        ctx.query,
        ctx.allow_pre_cedar_fail_closed,
        &mut em,
    );
    emit_extra_target_asserts(ctx.extra_target_asserts, &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!(
                    "保守回退（存在暂不支持的符号类型或表达式）: {}",
                    em.unsupported_reasons.join("; ")
                ),
            },
            meta,
            bindings,
            BTreeMap::new(),
        ));
    }
    let (act_lits, act_map) = emit_assumption_activations(ctx.assumptions, &mut em);
    append_unique_value_queries(ctx.extra_value_queries, &mut em);
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    frame.assumptions = act_lits;
    let res = proxy
        .execute_compiled_frame(ctx.compiled_base, &frame)
        .await?;
    Ok((res, meta, bindings, act_map))
}

fn is_valid_terminal_letter(
    compiled: &CompiledClockMonitor,
    universe: &EventUniverse,
    num_streams: usize,
    letter_id: usize,
    vis_mask: u8,
) -> bool {
    let Some(letter) = compiled.alphabet.get(letter_id) else {
        return false;
    };
    let Some(sid) = letter.sig_id else {
        return false;
    };
    if !universe.current_decision_sigs.contains(&sid) {
        return false;
    }
    let Some(sig) = universe.signatures.get(sid) else {
        return false;
    };
    let mut expected_mask = 0u8;
    for s in 0..num_streams {
        if sig.side_valid.get(s).copied().unwrap_or(false) {
            expected_mask |= 1u8 << s;
        }
    }
    vis_mask == expected_mask
}

fn monitor_outputs_match(assign: &[(usize, bool)], outputs: &[bool]) -> bool {
    assign
        .iter()
        .all(|&(node_idx, expected)| outputs.get(node_idx).copied() == Some(expected))
}

fn run_monitor_terminal_check(
    zone_graph: Option<&MonitorZoneGraph>,
    compiled: &CompiledClockMonitor,
    is_terminal_bad: &dyn Fn(usize, u8, &[bool]) -> bool,
    search_cfg: &MonitorSearchConfig,
) -> MonitorSearchResult {
    match zone_graph {
        Some(graph) => graph.check_terminal(
            &compiled.program,
            &compiled.alphabet,
            is_terminal_bad,
            search_cfg.verify_unsat_invariant,
        ),
        None => check_monitor_reachability(
            &compiled.program,
            &compiled.alphabet,
            is_terminal_bad,
            search_cfg,
        ),
    }
}

fn bundle_monitor_has_pks(
    bundle: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    side: usize,
    config: &AnalysisConfig,
) -> bool {
    let localized_pks = !bundle.lowered().partition_keys().is_empty()
        && (bundle.engine_mode() == EngineMode::Partitioned
            || (config.mirror == MirrorMode::Strict
                && config.clock != crate::ClockDiscipline::Arrival));
    localized_pks
        || universe
            .side_partition_keys
            .get(side)
            .is_some_and(|p| !p.is_empty())
}

async fn solve_single_clock_monitor(
    proc_cfg: &Cvc5ProcessConfig,
    ctx: &SingleSideCtx<'_>,
    bound_cert: Option<BoundCertificate>,
    config: &AnalysisConfig,
) -> Result<Option<(CheckOutcome, Option<SatModelCapture>)>> {
    let schedule = DeploymentSchedule::ColdStart;
    let mon_leaves = localized_monitor_leaves(ctx.bundle, config);
    let has_pks = bundle_monitor_has_pks(ctx.bundle, ctx.universe, 0, config);
    let Ok(compiled) = compile_conditions_to_monitor_with_partition_keys(
        &[mon_leaves.as_slice()],
        ctx.universe,
        &[has_pks],
        config,
    ) else {
        return Ok(None);
    };

    let mut base_em = SmtEmitter::new(0);
    add_root_value_queries(ctx.plan, ctx.index, ctx.literal_entities, &mut base_em);
    let bridge = CedarBridge::build(ctx.plan, ctx.index, &mut base_em);
    encode_tier1_over_approx_with_universe(
        &[(ctx.bundle, &bridge)],
        Some(ctx.universe),
        schedule,
        config,
        &mut base_em,
    );
    let prov_bindings = emit_provider_constraints(
        &[(ctx.bundle, &bridge, ctx.index)],
        None,
        config,
        &mut base_em,
    );
    apply_single_side_provider_err_guards(
        &prov_bindings,
        ctx.query,
        ctx.allow_pre_cedar_fail_closed,
        &mut base_em,
    );
    emit_extra_target_asserts(ctx.extra_target_asserts, &mut base_em);
    for a in ctx.assumptions {
        base_em.assert(a.term_smt.clone());
    }
    if !base_em.unsupported_reasons.is_empty() {
        return Ok(Some((
            CheckOutcome::Unknown {
                reason: format!(
                    "保守回退（存在暂不支持的符号类型或表达式）: {}",
                    base_em.unsupported_reasons.join("; ")
                ),
            },
            None,
        )));
    }

    let mut seen_queries: BTreeSet<String> = base_em.value_queries.iter().cloned().collect();
    let mut leaf_bindings: Vec<(String, usize)> = Vec::new();
    if let Some(node_map) = compiled.leaf_node_map.first() {
        for (leaf_id, smt_name) in &bridge.leaf_smt {
            if let Some(&node_idx) = node_map.get(leaf_id) {
                leaf_bindings.push((smt_name.clone(), node_idx));
                if seen_queries.insert(smt_name.clone()) {
                    base_em.query_value(smt_name.clone());
                }
            }
        }
    }
    for q in ctx.extra_value_queries {
        if seen_queries.insert(q.clone()) {
            base_em.query_value(q.clone());
        }
    }

    let mut base_script = String::with_capacity(ctx.cedar_prefix.len() + base_em.lines.len() * 64);
    base_script.push_str(ctx.cedar_prefix);
    for line in &base_em.lines {
        base_script.push_str(line);
        base_script.push('\n');
    }

    let scope_key = CoreScopeKey {
        policy_fingerprint: compute_fingerprint(&[ctx.cedar_prefix]),
        env: ctx.env_bundle.env_summary().clone(),
        effective_domain: effective_symbolic_domain(config.domain),
        clock: config.clock,
        mirror: config.mirror,
        decision_mode: config.decision_mode,
        engine_mode: config.engine_mode,
        max_phys_history: config.tier2.max_phys_history,
        schedule,
        provider_tier: ctx.provider_tier,
        platform_contract: config.tier2.platform_contract.clone(),
        comparison_kind: None,
        pointwise_digest: 0,
        compile_pure_rhai: config.tier2.compile_pure_rhai,
    };

    let leaf_hints = extract_monitor_leaf_hints(&[mon_leaves.as_slice()], ctx.universe);
    let mut session = EnvIncrementalSession::new(proc_cfg.clone(), scope_key.clone(), base_script);
    let search_cfg = MonitorSearchConfig::default();
    let pref_search_cfg = MonitorSearchConfig {
        verify_unsat_invariant: false,
        ..search_cfg
    };
    let zone_graph =
        MonitorZoneGraph::build(&compiled.program, &compiled.alphabet, &search_cfg).ok();
    let value_queries = base_em.value_queries;
    let vs = ctx.bundle.augmented_schema().as_ref();

    for _ in 0..CLOCK_MONITOR_CEGAR_MAX_ITERS {
        let step_res = session
            .check_scoped(&[], &[], &value_queries, true, CoreValidity::Unbounded)
            .await?;
        match step_res {
            IncrementalCheckResult::Unsat { .. } => {
                session.close().await;
                return Ok(Some((
                    CheckOutcome::Proved {
                        scope: make_scope(
                            config,
                            ctx.provider_tier,
                            TierLevel::Tier2ExactDecidable,
                            schedule,
                            bound_cert,
                        ),
                    },
                    None,
                )));
            }
            IncrementalCheckResult::Unknown { reason } => {
                session.close().await;
                return Ok(Some((CheckOutcome::Unknown { reason }, None)));
            }
            IncrementalCheckResult::Sat {
                raw_model,
                extracted_values,
                ..
            } => {
                let map = values_to_map(&extracted_values);
                let mut cand_assign = Vec::with_capacity(leaf_bindings.len());
                let mut blocked_lits = Vec::with_capacity(leaf_bindings.len());
                let mut clause_lits = Vec::with_capacity(leaf_bindings.len());
                for (smt_name, node_idx) in &leaf_bindings {
                    let val = match map.get(smt_name).map(String::as_str).map(str::trim) {
                        Some("true") => true,
                        Some("false") => false,
                        _ => {
                            session.close().await;
                            return Ok(None);
                        }
                    };
                    cand_assign.push((*node_idx, val));
                    if val {
                        blocked_lits.push(smt_name.clone());
                        clause_lits.push(format!("(not {smt_name})"));
                    } else {
                        blocked_lits.push(format!("(not {smt_name})"));
                        clause_lits.push(smt_name.clone());
                    }
                }

                let active_set: BTreeSet<String> = blocked_lits.iter().cloned().collect();
                if session.core_cache().is_assignment_blocked(
                    &scope_key,
                    &active_set,
                    CoreValidity::Unbounded,
                ) {
                    session.close().await;
                    return Ok(None);
                }

                let cedar = decode_cedar_state(
                    &raw_model,
                    &map,
                    ctx.plan,
                    ctx.index,
                    ctx.literal_entities,
                    ctx.bundle,
                    ctx.env_bundle,
                )?;

                // 优先搜索末端字母与当前 `cedar` 镜像一致的见证；其 `Unreachable` 结论不入缓存，跳过不变式校验。
                // 若不可达，再执行带独立不变式校验的无限制搜索以确保 UNSAT 阻塞子句全域健全。
                let pref_res = run_monitor_terminal_check(
                    zone_graph.as_ref(),
                    &compiled,
                    &|letter_id, vis_mask, vals| {
                        is_valid_terminal_letter(&compiled, ctx.universe, 1, letter_id, vis_mask)
                            && monitor_outputs_match(&cand_assign, vals)
                            && compiled.alphabet.get(letter_id).is_some_and(|l| {
                                terminal_letter_matches_cedar_with_mirror(
                                    l,
                                    &compiled,
                                    &leaf_hints,
                                    &cedar,
                                    ctx.universe,
                                    vs,
                                    config.mirror,
                                )
                            })
                    },
                    &pref_search_cfg,
                );

                let (segments, total_events, terminal_matched_cedar) = match pref_res {
                    MonitorSearchResult::Reachable {
                        segments,
                        total_events,
                        ..
                    } => (segments, total_events, true),
                    _ => {
                        match run_monitor_terminal_check(
                            zone_graph.as_ref(),
                            &compiled,
                            &|letter_id, vis_mask, vals| {
                                is_valid_terminal_letter(
                                    &compiled,
                                    ctx.universe,
                                    1,
                                    letter_id,
                                    vis_mask,
                                ) && monitor_outputs_match(&cand_assign, vals)
                            },
                            &search_cfg,
                        ) {
                            MonitorSearchResult::Unreachable {
                                inductive_verified, ..
                            } => {
                                if !inductive_verified {
                                    session.close().await;
                                    return Ok(None);
                                }
                                session.core_cache_mut().insert_core(
                                    scope_key.clone(),
                                    blocked_lits,
                                    CoreValidity::Unbounded,
                                );
                                let refs: Vec<&str> =
                                    clause_lits.iter().map(String::as_str).collect();
                                let blocking_clause = smt_or_many(&refs);
                                session.add_global_lemma(blocking_clause).await?;
                                continue;
                            }
                            MonitorSearchResult::ResourceCapped { .. } => {
                                session.close().await;
                                return Ok(None);
                            }
                            MonitorSearchResult::Reachable {
                                segments,
                                total_events,
                                ..
                            } => (segments, total_events, false),
                        }
                    }
                };

                if total_events.saturating_sub(1) > u128::from(config.tier2.max_phys_history) {
                    session.close().await;
                    return Ok(None);
                }

                match expand_witness_path(&segments, config.replay_budget.max_replay_events) {
                    ExpandedPath::OverBudget {
                        total_events: req_len,
                        summary,
                    } => {
                        session.close().await;
                        if !terminal_matched_cedar {
                            return Ok(Some((
                                CheckOutcome::Unknown {
                                    reason: format!(
                                        "时钟监视器超预算候选路径来自无末端镜像约束的回退搜索，无法确认与当前 Cedar 请求一致，保守降级 Unknown: {summary}"
                                    ),
                                },
                                None,
                            )));
                        }
                        if !provider_tier_is_exact(ctx.provider_tier) {
                            if ctx.provider_tier == ProviderModelTier::ContractOverApprox {
                                return Ok(Some((
                                    CheckOutcome::SymbolicSat {
                                        scope: make_scope(
                                            config,
                                            ctx.provider_tier,
                                            TierLevel::Tier2ExactDecidable,
                                            schedule,
                                            bound_cert.clone(),
                                        ),
                                        required_len: req_len,
                                        reason: format!(
                                            "ProviderModelTier::ContractOverApprox: 含无本地实现外部 Provider（implementation: None）的时钟监视器候选路径超过重放预算: {summary}"
                                        ),
                                        witness: Some(make_over_budget_witness(
                                            req_len,
                                            config.replay_budget.max_replay_events,
                                            schedule,
                                            &cedar,
                                        )),
                                    },
                                    None,
                                )));
                            }
                            return Ok(Some((
                                CheckOutcome::Unknown {
                                    reason: format!(
                                        "ProviderModelTier::{:?} 时钟监视器候选路径超过重放预算且未经原生 Rhai 复核，保守降级 Unknown: {summary}",
                                        ctx.provider_tier
                                    ),
                                },
                                None,
                            )));
                        }
                        return Ok(Some((
                            CheckOutcome::SymbolicSat {
                                scope: make_scope(
                                    config,
                                    ctx.provider_tier,
                                    TierLevel::Tier2ExactDecidable,
                                    schedule,
                                    bound_cert,
                                ),
                                required_len: req_len,
                                reason: summary,
                                witness: Some(make_over_budget_witness(
                                    req_len,
                                    config.replay_budget.max_replay_events,
                                    schedule,
                                    &cedar,
                                )),
                            },
                            None,
                        )));
                    }
                    ExpandedPath::Exact(steps) => {
                        let Ok(events) = materialize_clock_monitor_to_events(
                            &compiled,
                            &leaf_hints,
                            &steps,
                            &cedar,
                            ctx.universe,
                            vs,
                            config,
                        ) else {
                            session.close().await;
                            return Ok(None);
                        };
                        session.record_replay();
                        let replay = replay_single_side_capturing(
                            ctx.bundle,
                            ctx.env_bundle,
                            ctx.replay_query,
                            ctx.allow_pre_cedar_fail_closed,
                            &events,
                            config,
                        );
                        session.close().await;
                        match replay.result {
                            Ok(witness) => {
                                if ctx.provider_tier == ProviderModelTier::ContractOverApprox {
                                    return Ok(Some((
                                        external_provider_symbolic_sat(
                                            config,
                                            ctx.provider_tier,
                                            TierLevel::Tier2ExactDecidable,
                                            schedule,
                                            bound_cert.clone(),
                                            events.len() as u128,
                                            "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                                        ),
                                        None,
                                    )));
                                }
                                return Ok(Some((
                                    CheckOutcome::Counterexample { witness },
                                    Some(SatModelCapture {
                                        extracted: map,
                                        concrete_env: replay.last_cedar_env,
                                        has_provider_observations: !replay.prov_obs.is_empty(),
                                        replayed_events: events,
                                    }),
                                )));
                            }
                            Err(Error::ReplayMismatch { detail, .. })
                                if ctx.provider_tier == ProviderModelTier::ContractOverApprox
                                    && !is_clock_discipline_mismatch(&detail) =>
                            {
                                return Ok(Some((
                                    external_provider_symbolic_sat(
                                        config,
                                        ctx.provider_tier,
                                        TierLevel::Tier2ExactDecidable,
                                        schedule,
                                        bound_cert.clone(),
                                        events.len() as u128,
                                        &detail,
                                    ),
                                    None,
                                )));
                            }
                            Err(Error::ReplayMismatch { detail, .. })
                                if ctx.provider_tier
                                    == ProviderModelTier::UninterpretedCongruence =>
                            {
                                return Ok(Some((
                                    CheckOutcome::Unknown {
                                        reason: format!(
                                            "ProviderModelTier::UninterpretedCongruence 原生 Rhai 复核未复现候选模型: {detail}"
                                        ),
                                    },
                                    None,
                                )));
                            }
                            Err(Error::ReplayMismatch { .. }) => {
                                // 若命题字母未捕获的细粒度 schema/镜像/属性约束导致重放失配，保守回退 Tier-3 有界检验。
                                return Ok(None);
                            }
                            Err(err) => return Err(err),
                        }
                    }
                }
            }
        }
    }

    session.close().await;
    Ok(None)
}

fn effective_provider_tier_after_cache(
    base: ProviderModelTier,
    rounds_used: usize,
) -> ProviderModelTier {
    if base == ProviderModelTier::UninterpretedCongruence && rounds_used > 0 {
        ProviderModelTier::PointRefined
    } else {
        base
    }
}

async fn solve_single_tier3_or_pure(
    proxy: &mut JoinedProxySolver,
    ctx: &SingleSideCtx<'_>,
    history_k: Option<usize>,
    tier_used: TierLevel,
    bound_cert: Option<BoundCertificate>,
    emit_core_on_unsat: bool,
    config: &AnalysisConfig,
) -> Result<SingleSolveOutput> {
    let schedule = DeploymentSchedule::ColdStart;
    let mut pw_cache = PointwiseProviderCache::new(config.tier2.provider_cegar_max_rounds);
    let mut error_blocks: Vec<ProviderErrorBlock> = Vec::new();
    let allow_error_blocking =
        should_guard_single_side_provider_errors(ctx.query, ctx.allow_pre_cedar_fail_closed);

    let prepared_contract = match history_k {
        Some(k) => prepare_single_platform_contract_blocks(ctx, k, config).await?,
        None => None,
    };
    if let Some(reason) = prepared_contract
        .as_ref()
        .and_then(|p| p.unsupported_reason.clone())
    {
        return Ok((
            CheckOutcome::Unknown { reason },
            unavailable_core("query was not proved unsat"),
            None,
        ));
    }
    let contract_compiled_base = match &prepared_contract {
        Some(p) => Some(CompiledBaseScript::compile(&p.combined_prefix)?),
        None => None,
    };
    let base_to_use = contract_compiled_base.as_ref().unwrap_or(ctx.compiled_base);
    let literals_to_use = prepared_contract
        .as_ref()
        .map(|p| &p.all_literals)
        .unwrap_or(ctx.literal_entities);
    const MAX_PLATFORM_CONTRACT_RETRIES: usize = 4;
    let mut contract_blocks: Vec<Vec<(usize, bool, Option<usize>)>> = Vec::new();

    loop {
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(ctx.plan, ctx.index, literals_to_use, &mut em);
        let bridge = CedarBridge::build(ctx.plan, ctx.index, &mut em);
        let tier3_meta: Option<Tier3EncodedMeta> = history_k.map(|k| {
            encode_tier3_bounded(
                &[(ctx.bundle, &bridge)],
                ctx.universe,
                k,
                schedule,
                config,
                &mut em,
            )
        });
        let mut relaxed_req_sigs = BTreeSet::new();
        let mut slot_branch_syms: Vec<PreparedSlotBranchSym> = Vec::new();
        if let Some(meta) = &tier3_meta {
            let slot_allowed = if let Some(prepared) = &prepared_contract {
                let (terms, relaxed, syms) =
                    build_single_slot_allowed_terms(ctx, meta, prepared, config, &mut em);
                relaxed_req_sigs = relaxed;
                slot_branch_syms = syms;
                terms
            } else {
                None
            };
            emit_tier3_platform_contract_axioms(
                meta,
                ctx.universe,
                slot_allowed.as_deref(),
                config,
                &mut em,
            );
            for pat in &contract_blocks {
                let mut lits = Vec::with_capacity(pat.len() * 2);
                for &(slot_idx, was_active, sig_opt) in pat {
                    if let Some(sv) = meta.slots.get(slot_idx) {
                        if was_active {
                            lits.push(sv.active_var.clone());
                            if let Some(sid) = sig_opt {
                                lits.push(sv.event_slot.matches_sig(sid));
                            }
                        } else {
                            lits.push(format!("(not {})", sv.active_var));
                        }
                    }
                }
                if !lits.is_empty() {
                    let refs: Vec<&str> = lits.iter().map(String::as_str).collect();
                    let conj = smt_and_many(&refs);
                    em.assert(format!("(not {conj})"));
                }
            }
        }
        let cache_opt = (ctx.provider_tier == ProviderModelTier::UninterpretedCongruence
            && pw_cache.rounds_used() > 0)
            .then_some(&pw_cache);
        let mut bindings = emit_provider_constraints(
            &[(ctx.bundle, &bridge, ctx.index)],
            cache_opt,
            config,
            &mut em,
        );
        enrich_decimal_pointwise_bindings(&mut bindings, &[&bridge], cache_opt, &mut em);
        emit_provider_error_blocks(&bindings, &error_blocks, &mut em);
        apply_single_side_provider_err_guards(
            &bindings,
            ctx.query,
            ctx.allow_pre_cedar_fail_closed,
            &mut em,
        );
        emit_extra_target_asserts(ctx.extra_target_asserts, &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok((
                CheckOutcome::Unknown {
                    reason: format!(
                        "保守回退（存在暂不支持的符号类型或表达式）: {}",
                        em.unsupported_reasons.join("; ")
                    ),
                },
                unavailable_core("query was not proved unsat"),
                None,
            ));
        }
        let (act_lits, act_map) = emit_assumption_activations(ctx.assumptions, &mut em);
        append_unique_value_queries(ctx.extra_value_queries, &mut em);
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        frame.assumptions = act_lits;

        match proxy.execute_compiled_frame(base_to_use, &frame).await? {
            ProxyCheckResult::Unsat { core_status, .. } => {
                if !contract_blocks.is_empty() {
                    return Ok((
                        CheckOutcome::Unknown {
                            reason: "platform_contract: candidate response step relies on an unencoded/temporal or denied prior request decision".into(),
                        },
                        unavailable_core("query was not proved unsat"),
                        None,
                    ));
                }
                let eff_tier = effective_provider_tier_after_cache(
                    ctx.provider_tier,
                    pw_cache.rounds_used().saturating_add(error_blocks.len()),
                );
                let mapped = if ctx.assumptions.is_empty() {
                    unavailable_core("no assumptions supplied")
                } else if emit_core_on_unsat {
                    map_core_status(core_status, &act_map)
                } else {
                    unavailable_core("bounded Tier-3 UNSAT does not establish an unbounded core")
                };
                return Ok((
                    CheckOutcome::Proved {
                        scope: make_scope(config, eff_tier, tier_used, schedule, bound_cert),
                    },
                    mapped,
                    None,
                ));
            }
            ProxyCheckResult::Unknown { reason } => {
                return Ok((
                    CheckOutcome::Unknown { reason },
                    unavailable_core("query was not proved unsat"),
                    None,
                ));
            }
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    ctx.plan,
                    ctx.index,
                    literals_to_use,
                    ctx.bundle,
                    ctx.env_bundle,
                )?;
                let mut hist_cedars: BTreeMap<usize, DecodedCedarState> = BTreeMap::new();
                if let (Some(meta), Some(prepared)) = (&tier3_meta, &prepared_contract) {
                    let last_idx = meta.slots.len().saturating_sub(1);
                    for (j, sv) in meta.slots.iter().enumerate().take(last_idx) {
                        let active = map.get(&sv.active_var).is_some_and(|s| s.trim() == "true");
                        if !active {
                            continue;
                        }
                        let sig_id = match sv.event_slot.fixed_sig {
                            Some(id) => id,
                            None => map
                                .get(&sv.event_slot.sig_var)
                                .and_then(|s| decode_smt_int(s))
                                .map(|v| v.max(0) as usize)
                                .unwrap_or(0),
                        };
                        let Some(entries) =
                            prepared.per_slot_blocks.get(j).and_then(|m| m.get(&sig_id))
                        else {
                            continue;
                        };
                        let winning_env_idx = slot_branch_syms
                            .iter()
                            .find(|bs| {
                                bs.slot_idx == j
                                    && bs.sig_id == sig_id
                                    && (bs.allow_sym == "true"
                                        || map
                                            .get(&bs.allow_sym)
                                            .is_some_and(|s| s.trim() == "true"))
                            })
                            .map(|bs| bs.env_idx);
                        let Some(env_idx) = winning_env_idx else {
                            continue;
                        };
                        let Some(CapturedReqEnvDecision::Block {
                            env_bundle: req_env,
                            plan,
                            index,
                            ..
                        }) = entries.get(env_idx)
                        else {
                            continue;
                        };
                        if let Ok(req_cedar) = decode_cedar_state(
                            raw_model,
                            &map,
                            plan,
                            index,
                            literals_to_use,
                            ctx.bundle,
                            req_env,
                        ) {
                            hist_cedars.insert(j, req_cedar);
                        }
                    }
                }
                let vs = ctx.bundle.augmented_schema().as_ref();
                let events = match &tier3_meta {
                    Some(meta) => materialize_tier3_trace_with_isolated_hist_entities(
                        meta,
                        &map,
                        &cedar,
                        &hist_cedars,
                        ctx.universe,
                        vs,
                        config.mirror,
                    )?,
                    None => materialize_pure_cedar_event(&cedar, ctx.universe, vs, config.mirror)?,
                };
                let replay = replay_single_side_capturing(
                    ctx.bundle,
                    ctx.env_bundle,
                    ctx.replay_query,
                    ctx.allow_pre_cedar_fail_closed,
                    &events,
                    config,
                );
                match replay.result {
                    Ok(witness) => {
                        if let Some(meta) = &tier3_meta
                            && !verify_concrete_platform_contract_responses(
                                meta,
                                &map,
                                ctx.universe,
                                &relaxed_req_sigs,
                                &replay.step_decisions,
                                config,
                            )
                        {
                            let last_idx = meta.slots.len().saturating_sub(1);
                            let pat: Vec<(usize, bool, Option<usize>)> = meta
                                .slots
                                .iter()
                                .enumerate()
                                .take(last_idx)
                                .map(|(j, sv)| {
                                    let active =
                                        map.get(&sv.active_var).is_some_and(|s| s.trim() == "true");
                                    let sig_opt = active.then(|| match sv.event_slot.fixed_sig {
                                        Some(id) => id,
                                        None => map
                                            .get(&sv.event_slot.sig_var)
                                            .and_then(|s| decode_smt_int(s))
                                            .map(|v| v.max(0) as usize)
                                            .unwrap_or(0),
                                    });
                                    (j, active, sig_opt)
                                })
                                .collect();
                            if contract_blocks.len() < MAX_PLATFORM_CONTRACT_RETRIES
                                && !pat.is_empty()
                                && !contract_blocks.contains(&pat)
                            {
                                contract_blocks.push(pat);
                                continue;
                            }
                            return Ok((
                                CheckOutcome::Unknown {
                                    reason: "platform_contract: candidate response step relies on an unencoded/temporal or denied prior request decision".into(),
                                },
                                unavailable_core("query was not proved unsat"),
                                None,
                            ));
                        }
                        if ctx.provider_tier == ProviderModelTier::ContractOverApprox {
                            return Ok((
                                external_provider_symbolic_sat(
                                    config,
                                    ctx.provider_tier,
                                    tier_used,
                                    schedule,
                                    bound_cert.clone(),
                                    events.len() as u128,
                                    "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                                ),
                                unavailable_core("query was not proved unsat"),
                                None,
                            ));
                        }
                        return Ok((
                            CheckOutcome::Counterexample { witness },
                            unavailable_core("query was not proved unsat"),
                            Some(SatModelCapture {
                                extracted: map,
                                concrete_env: replay.last_cedar_env,
                                has_provider_observations: !replay.prov_obs.is_empty(),
                                replayed_events: events,
                            }),
                        ));
                    }
                    Err(Error::ReplayMismatch { detail, .. })
                        if ctx.provider_tier == ProviderModelTier::ContractOverApprox
                            && !is_clock_discipline_mismatch(&detail) =>
                    {
                        return Ok((
                            external_provider_symbolic_sat(
                                config,
                                ctx.provider_tier,
                                tier_used,
                                schedule,
                                bound_cert.clone(),
                                events.len() as u128,
                                &detail,
                            ),
                            unavailable_core("query was not proved unsat"),
                            None,
                        ));
                    }
                    Err(Error::ReplayMismatch { detail, .. })
                        if ctx.provider_tier == ProviderModelTier::UninterpretedCongruence =>
                    {
                        let last_conformed = events.last().is_some_and(|ev| {
                            ctx.bundle
                                .lowered()
                                .check_event_conformance(ev, config.mirror.as_mirror_rule())
                                .is_ok()
                        });
                        if record_pointwise_observations(
                            ctx.bundle,
                            &bindings,
                            &cedar,
                            &replay.prov_obs,
                            replay.entered_cedar,
                            last_conformed,
                            &replay.last_response_errors,
                            allow_error_blocking,
                            &mut pw_cache,
                            &mut error_blocks,
                        ) {
                            continue;
                        }
                        return Ok((
                            CheckOutcome::Unknown {
                                reason: format!(
                                    "ProviderModelTier::UninterpretedCongruence 原生 Rhai 复核未复现候选模型（已精化 {} 轮）: {detail}",
                                    pw_cache.rounds_used().saturating_add(error_blocks.len())
                                ),
                            },
                            unavailable_core("query was not proved unsat"),
                            None,
                        ));
                    }
                    Err(err) => return Err(err),
                }
            }
        }
    }
}

struct SingleReplayCapture {
    result: Result<TraceWitness>,
    prov_obs: BTreeMap<String, serde_json::Value>,
    entered_cedar: bool,
    last_response_errors: Vec<String>,
    step_decisions: Vec<Option<DecisionKind>>,
    last_cedar_env: Option<(cedar_policy::Request, cedar_policy::Entities)>,
}

fn replay_single_side_capturing(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    query: &CustomEnvQuery,
    allow_pre_cedar_fail_closed: bool,
    events: &[dogwood_language::Event],
    config: &AnalysisConfig,
) -> SingleReplayCapture {
    let verifier = ReplayVerifier::new(config.clone());
    let spec = ReplaySideSpec {
        label: "policy",
        lowered: bundle.lowered(),
        engine_mode: bundle.engine_mode(),
        expected_decision: query.expected_decision,
        expect_error: query.expect_error,
        expected_leaves: &query.expected_leaves,
    };
    let attempt = verifier.verify_sides_capturing(&[spec], DeploymentSchedule::ColdStart, events);
    let entered_cedar = attempt.entered_cedar.first().copied().unwrap_or(false);
    let last_response_errors = attempt
        .last_response_errors
        .into_iter()
        .next()
        .unwrap_or_default();
    let prov_obs = attempt.provider_observations;
    let mut step_decisions = Vec::new();
    let mut last_cedar_env = None;
    let check_res = attempt.result.and_then(|run| {
        step_decisions = run.step_decisions.first().cloned().unwrap_or_default();
        let captured_last = run.last_cedar_envs.into_iter().next().flatten();
        if !query.target_terms.is_empty() {
            let step = events.len().saturating_sub(1);
            match captured_last.as_ref() {
                Some((concrete_req, concrete_ents)) => {
                    verify_target_terms_on_concrete_env(
                        env_bundle,
                        bundle.augmented_schema(),
                        concrete_req,
                        concrete_ents,
                        &query.target_terms,
                        step,
                    )?;
                }
                None if allow_pre_cedar_fail_closed
                    && run
                        .witness
                        .verdicts
                        .first()
                        .is_some_and(|v| !v.errors.is_empty()) =>
                {
                    // Provider 在进入 Cedar 前触发运行时错误并 fail-closed 返回 Deny，
                    // 已通过 `expected_decision` / `expect_error` 核验。
                }
                None => {
                    return Err(Error::ReplayMismatch {
                        step,
                        detail: "末端事件未进入 Cedar 策略引擎，无法具体复核 target_terms".into(),
                    });
                }
            }
        }
        last_cedar_env = captured_last;
        Ok(run.witness)
    });
    SingleReplayCapture {
        result: check_res,
        prov_obs,
        entered_cedar,
        last_response_errors,
        step_decisions,
        last_cedar_env,
    }
}

/// 单独核查静态编译的非可选纯 Rhai Provider 是否存在可触发 `err_smt`（溢出/除零/缺失字段）的输入，
/// 防止 `check_always_allows` 与 `check_never_errors` 漏掉在进入 Cedar 前 fail-closed 的运行时错误。
async fn check_provider_error_reachable(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    expected_decision: Option<DecisionKind>,
    expect_error: bool,
    config: &AnalysisConfig,
) -> Result<Option<CheckOutcome>> {
    let universe = EventUniverse::build(&[bundle], env_bundle.env());
    if !universe.has_decision_sig() {
        return Ok(None);
    }
    let pin_ctx_paths = collect_pin_context_paths(&universe);
    let anchor_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &pin_ctx_paths, &BTreeSet::new(), false);
    let asserts = env_bundle.build_query_asserts(anchor_plan.asserts.clone());
    let captured = capture_cedar_block(asserts, env_bundle.symenv()).await?;
    if let Some(reason) = captured.short_circuited_unsupported {
        return Ok(Some(CheckOutcome::Unknown { reason }));
    }
    if captured.short_circuited_unsat {
        return Ok(None);
    }

    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index =
        index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
    let literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    let cedar_prefix = render_items(&clean_items);

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(&anchor_plan, &cedar_index, &literal_entities, &mut em);
    let bridge = CedarBridge::build(&anchor_plan, &cedar_index, &mut em);
    let bindings =
        emit_provider_constraints(&[(bundle, &bridge, &cedar_index)], None, config, &mut em);
    if !em.unsupported_reasons.is_empty() {
        proxy.clean_up().await;
        return Ok(Some(CheckOutcome::Unknown {
            reason: format!(
                "保守回退（存在暂不支持的符号类型或表达式）: {}",
                em.unsupported_reasons.join("; ")
            ),
        }));
    }
    let compiled_or_opt_ids: BTreeSet<&str> = bindings
        .iter()
        .filter(|b| b.compiled || b.out_is_optional)
        .map(|b| b.provider_id.as_str())
        .collect();
    let has_uncompiled_non_opt = bindings.iter().any(|b| !b.compiled && !b.out_is_optional)
        || bundle
            .lowered()
            .provider_fields()
            .any(|pf| !compiled_or_opt_ids.contains(pf.id.as_str()));
    let uncompiled_unknown = || {
        CheckOutcome::Unknown {
        reason: "ProviderModelTier::UninterpretedCongruence 保守回退：存在未静态编译的非可选 Provider，无法排除进入 Cedar 前 fail-closed 的运行时错误".into(),
    }
    };
    let errs: Vec<&str> = bindings
        .iter()
        .filter(|b| !b.out_is_optional)
        .filter_map(|b| b.out_err_smt.as_deref())
        .filter(|&e| e != "false")
        .collect();
    if errs.is_empty() {
        proxy.clean_up().await;
        return Ok(has_uncompiled_non_opt.then(uncompiled_unknown));
    }
    em.assert(smt_or_many(&errs));
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;

    let compiled_base = CompiledBaseScript::compile(&cedar_prefix)?;
    let res = proxy.execute_compiled_frame(&compiled_base, &frame).await?;
    let outcome = match res {
        ProxyCheckResult::Unsat { .. } => has_uncompiled_non_opt.then(uncompiled_unknown),
        ProxyCheckResult::Unknown { reason } => Some(CheckOutcome::Unknown { reason }),
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let cedar = decode_cedar_state(
                raw_model,
                &map,
                &anchor_plan,
                &cedar_index,
                &literal_entities,
                bundle,
                env_bundle,
            )?;
            let vs = bundle.augmented_schema().as_ref();
            let events = materialize_pure_cedar_event(&cedar, &universe, vs, config.mirror)?;
            let err_query = CustomEnvQuery {
                target_terms: Vec::new(),
                mode: EnvQueryMode::ZeroHistory,
                expected_decision,
                expect_error,
                expected_leaves: BTreeMap::new(),
            };
            let replay =
                replay_single_side_capturing(bundle, env_bundle, &err_query, true, &events, config);
            match replay.result {
                Ok(witness) => {
                    if bundle_has_external_provider(bundle) {
                        Some(external_provider_symbolic_sat(
                            config,
                            ProviderModelTier::ContractOverApprox,
                            TierLevel::Tier0ZeroHistory,
                            DeploymentSchedule::ColdStart,
                            Some(BoundCertificate::ZeroHistory),
                            events.len() as u128,
                            "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的报错不可标为 VerifiedReplay",
                        ))
                    } else {
                        Some(CheckOutcome::Counterexample { witness })
                    }
                }
                Err(Error::ReplayMismatch { detail, .. }) => {
                    if bundle_has_external_provider(bundle)
                        && !is_clock_discipline_mismatch(&detail)
                    {
                        Some(external_provider_symbolic_sat(
                            config,
                            ProviderModelTier::ContractOverApprox,
                            TierLevel::Tier0ZeroHistory,
                            DeploymentSchedule::ColdStart,
                            Some(BoundCertificate::ZeroHistory),
                            events.len() as u128,
                            &detail,
                        ))
                    } else {
                        Some(CheckOutcome::Unknown {
                            reason: format!(
                                "ProviderModelTier::UninterpretedCongruence 保守回退：静态 Rhai 错误候选未在原生重放复现: {detail}"
                            ),
                        })
                    }
                }
                Err(err) => {
                    proxy.clean_up().await;
                    return Err(err);
                }
            }
        }
    };
    proxy.clean_up().await;
    Ok(outcome)
}

pub(crate) fn tier2_total_history(
    meta: &Tier2EncodedMeta,
    extracted: &BTreeMap<String, String>,
) -> u128 {
    meta.slots
        .iter()
        .map(|s| {
            extracted
                .get(&s.mult_var)
                .and_then(|raw| decode_smt_int(raw))
                .map(|v| v.max(0) as u128)
                .unwrap_or(0)
        })
        .fold(0u128, u128::saturating_add)
}

fn live_update_partition_keys_changed(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Option<String> {
    if !matches!(schedule, DeploymentSchedule::LiveUpdate { .. }) {
        return None;
    }
    let partition_requested = config.engine_mode == EngineMode::Partitioned
        || lhs.engine_mode() == EngineMode::Partitioned
        || rhs.engine_mode() == EngineMode::Partitioned;
    if !partition_requested {
        return None;
    }
    let old_keys = rhs.lowered().partition_keys();
    let new_keys = lhs.lowered().partition_keys();
    if old_keys == new_keys {
        return None;
    }
    let fmt_keys = |ks: &[dogwood_language::PartitionKey]| -> Vec<String> {
        ks.iter().map(|pk| pk.field_path.join(".")).collect()
    };
    Some(format!(
        "LiveUpdate rejected by Authorizer::update_policies (PartitionKeysChanged): pre-update rhs partition keys {:?} differ from post-update lhs partition keys {:?}",
        fmt_keys(old_keys),
        fmt_keys(new_keys),
    ))
}

/// 在两侧 `RequestEnv` 并集上执行双策略关系验证（`Implies` / `Equivalent` / `Disjoint`）。
pub async fn compare_bundles(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<ComparisonReport> {
    config.validate()?;
    let mut union_envs: BTreeSet<RequestEnvSummary> = BTreeSet::new();
    for e in lhs.envs() {
        union_envs.insert(e.env_summary().clone());
    }
    for e in rhs.envs() {
        union_envs.insert(e.env_summary().clone());
    }

    if let Some(reason) = live_update_partition_keys_changed(lhs, rhs, schedule, config) {
        let outcomes = union_envs
            .into_iter()
            .map(|env| EnvComparisonOutcome {
                env,
                outcome: CheckOutcome::Unknown {
                    reason: reason.clone(),
                },
            })
            .collect();
        return Ok(ComparisonReport::from_env_outcomes(kind, outcomes));
    }

    let mut outcomes = Vec::with_capacity(union_envs.len());
    for env_summary in union_envs {
        let lhs_env = lhs.envs().iter().find(|e| e.env_summary() == &env_summary);
        let rhs_env = rhs.envs().iter().find(|e| e.env_summary() == &env_summary);
        let outcome = match (lhs_env, rhs_env) {
            (Some(le), Some(re)) => {
                compare_shared_env(lhs, le, rhs, re, kind, schedule, config).await?
            }
            (Some(le), None) => match kind {
                ComparisonKind::Disjoint => CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        combine_provider_tiers(
                            env_provider_tier(lhs, le, config),
                            if bundle_has_external_provider(rhs) {
                                ProviderModelTier::ContractOverApprox
                            } else {
                                ProviderModelTier::None
                            },
                        ),
                        TierLevel::Tier0ZeroHistory,
                        schedule,
                        Some(BoundCertificate::ZeroHistory),
                    ),
                },
                ComparisonKind::Implies | ComparisonKind::Equivalent => {
                    if let DeploymentSchedule::LiveUpdate { switch_at } = schedule
                        && switch_at > 0
                    {
                        CheckOutcome::Unknown {
                            reason: format!(
                                "单侧 RequestEnv 暂不支持 LiveUpdate(switch_at={switch_at}) 日程编码，保守降级为 Unknown"
                            ),
                        }
                    } else {
                        let q = CustomEnvQuery {
                            target_terms: vec![le.decision_term(config.decision_mode).clone()],
                            mode: EnvQueryMode::ExactOrBounded,
                            expected_decision: Some(DecisionKind::Allow),
                            expect_error: false,
                            expected_leaves: BTreeMap::new(),
                        };
                        let pols = scan_bundle_leaf_polarities(lhs, false);
                        let (out, _, events_opt) = solve_env_custom_query_with_events(
                            lhs,
                            le,
                            &q,
                            &[],
                            &pols,
                            false,
                            config,
                        )
                        .await?;
                        let pt = combine_provider_tiers(
                            env_provider_tier(lhs, le, config),
                            if bundle_has_external_provider(rhs) {
                                ProviderModelTier::ContractOverApprox
                            } else {
                                ProviderModelTier::None
                            },
                        );
                        finalize_one_sided_outcome(
                            out,
                            events_opt.as_deref(),
                            lhs,
                            rhs,
                            kind,
                            schedule,
                            pt,
                            config,
                        )?
                    }
                }
            },
            (None, Some(re)) => match kind {
                ComparisonKind::Implies => CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        combine_provider_tiers(
                            if bundle_has_external_provider(lhs) {
                                ProviderModelTier::ContractOverApprox
                            } else {
                                ProviderModelTier::None
                            },
                            env_provider_tier(rhs, re, config),
                        ),
                        TierLevel::Tier0ZeroHistory,
                        schedule,
                        Some(BoundCertificate::ZeroHistory),
                    ),
                },
                ComparisonKind::Disjoint => {
                    if let DeploymentSchedule::LiveUpdate { switch_at } = schedule
                        && switch_at >= 1
                    {
                        check_preswitch_rhs_allow(lhs, rhs, re, switch_at, config).await?
                    } else {
                        CheckOutcome::Proved {
                            scope: make_scope(
                                config,
                                combine_provider_tiers(
                                    if bundle_has_external_provider(lhs) {
                                        ProviderModelTier::ContractOverApprox
                                    } else {
                                        ProviderModelTier::None
                                    },
                                    env_provider_tier(rhs, re, config),
                                ),
                                TierLevel::Tier0ZeroHistory,
                                schedule,
                                Some(BoundCertificate::ZeroHistory),
                            ),
                        }
                    }
                }
                ComparisonKind::Equivalent => {
                    if let DeploymentSchedule::LiveUpdate { switch_at } = schedule
                        && switch_at > 0
                    {
                        CheckOutcome::Unknown {
                            reason: format!(
                                "单侧 RequestEnv 暂不支持 LiveUpdate(switch_at={switch_at}) 日程编码，保守降级为 Unknown"
                            ),
                        }
                    } else {
                        let q = CustomEnvQuery {
                            target_terms: vec![re.decision_term(config.decision_mode).clone()],
                            mode: EnvQueryMode::ExactOrBounded,
                            expected_decision: Some(DecisionKind::Allow),
                            expect_error: false,
                            expected_leaves: BTreeMap::new(),
                        };
                        let pols = scan_bundle_leaf_polarities(rhs, false);
                        let (out, _, events_opt) = solve_env_custom_query_with_events(
                            rhs,
                            re,
                            &q,
                            &[],
                            &pols,
                            false,
                            config,
                        )
                        .await?;
                        let pt = combine_provider_tiers(
                            if bundle_has_external_provider(lhs) {
                                ProviderModelTier::ContractOverApprox
                            } else {
                                ProviderModelTier::None
                            },
                            env_provider_tier(rhs, re, config),
                        );
                        finalize_one_sided_outcome(
                            out,
                            events_opt.as_deref(),
                            lhs,
                            rhs,
                            kind,
                            schedule,
                            pt,
                            config,
                        )?
                    }
                }
            },
            (None, None) => unreachable!("来自两侧 RequestEnv 并集"),
        };
        outcomes.push(EnvComparisonOutcome {
            env: env_summary,
            outcome,
        });
    }
    Ok(ComparisonReport::from_env_outcomes(kind, outcomes))
}

struct DualSideCtx<'a> {
    lhs: &'a CompiledDogwoodBundle,
    lhs_env: &'a CompiledEnvBundle,
    rhs: &'a CompiledDogwoodBundle,
    rhs_env: &'a CompiledEnvBundle,
    universe: &'a EventUniverse,
    lhs_plan: &'a CedarAnchorPlan,
    lhs_index: &'a CedarScriptIndex,
    rhs_plan: &'a CedarAnchorPlan,
    rhs_index: &'a CedarScriptIndex,
    literal_entities: &'a BTreeSet<(String, String)>,
    combined_prefix: &'a str,
    compiled_base: &'a CompiledBaseScript,
    lhs_dec_smt: &'a str,
    rhs_dec_smt: &'a str,
    kind: ComparisonKind,
}

#[allow(clippy::too_many_arguments)]
fn finalize_one_sided_outcome(
    out: CheckOutcome,
    events_opt: Option<&[dogwood_language::Event]>,
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    if matches!(schedule, DeploymentSchedule::LiveUpdate { .. })
        && matches!(out, CheckOutcome::Counterexample { .. })
        && let Some(events) = events_opt
        && !events.is_empty()
    {
        return match replay_dual_side_with_scope(
            lhs,
            rhs,
            kind,
            schedule,
            provider_tier,
            TierLevel::Tier0ZeroHistory,
            None,
            events,
            config,
        ) {
            Ok(dual_out) => Ok(dual_out),
            Err(Error::ReplayMismatch { detail, .. })
                if detail.contains("末端事件未产出授权裁决") =>
            {
                Ok(CheckOutcome::Unknown {
                    reason: format!(
                        "保守降级为 Unknown: 单侧 RequestEnv 的 LiveUpdate 双流重放未在缺失侧产出授权裁决: {detail}"
                    ),
                })
            }
            Err(err) => Err(err),
        };
    }
    let stamped = stamp_outcome_schedule(out, schedule);
    Ok(match stamped {
        CheckOutcome::Proved { mut scope } => {
            scope.provider_tier = combine_provider_tiers(scope.provider_tier, provider_tier);
            CheckOutcome::Proved { scope }
        }
        CheckOutcome::SymbolicSat {
            mut scope,
            required_len,
            reason,
            witness,
        } => {
            scope.provider_tier = combine_provider_tiers(scope.provider_tier, provider_tier);
            CheckOutcome::SymbolicSat {
                scope,
                required_len,
                reason,
                witness,
            }
        }
        other => other,
    })
}

/// Checks pre-switch `Disjoint` satisfiability on step indices `0 <= m < switch_at`
/// (`history_k <= switch_at - 1`), where both the live-updated stream and the baseline stream
/// execute `rhs` (so `Allow_live(m) && Allow_old(m)` simplifies to `Allow_rhs(m)`).
async fn check_preswitch_rhs_allow(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    rhs_env: &CompiledEnvBundle,
    switch_at: usize,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let schedule = DeploymentSchedule::LiveUpdate { switch_at };
    let rhs_provider_tier = env_provider_tier(rhs, rhs_env, config);
    let combined_pt = combine_provider_tiers(
        if bundle_has_external_provider(lhs) {
            ProviderModelTier::ContractOverApprox
        } else {
            ProviderModelTier::None
        },
        rhs_provider_tier,
    );
    let pre_max_k = switch_at.saturating_sub(1);
    let universe = build_universe_for_config(&[rhs], rhs_env.env(), config);
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: make_scope(
                config,
                combined_pt,
                TierLevel::Tier0ZeroHistory,
                schedule,
                Some(BoundCertificate::ZeroHistory),
            ),
        });
    }
    let pin_ctx_paths = collect_pin_context_paths(&universe);
    let anchor_plan =
        build_cedar_anchor_plan(rhs, rhs_env, &pin_ctx_paths, &BTreeSet::new(), false);
    let dec_term = rhs_env.decision_term(config.decision_mode).clone();
    let mut all_extra = vec![dec_term.clone()];
    all_extra.extend(anchor_plan.asserts.clone());
    let asserts = rhs_env.build_query_asserts(all_extra);
    let captured = capture_cedar_block(asserts, rhs_env.symenv()).await?;
    if let Some(reason) = captured.short_circuited_unsupported {
        return Ok(CheckOutcome::Unknown { reason });
    }
    if captured.short_circuited_unsat {
        return Ok(CheckOutcome::Proved {
            scope: make_scope(
                config,
                combined_pt,
                TierLevel::Tier0ZeroHistory,
                schedule,
                Some(BoundCertificate::ZeroHistory),
            ),
        });
    }
    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index = index_cedar_items_with_schema(&clean_items, rhs.augmented_schema().as_ref());
    let literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    let cedar_prefix = render_items(&clean_items);
    let compiled_base = CompiledBaseScript::compile(&cedar_prefix)?;

    let q = CustomEnvQuery {
        target_terms: vec![dec_term],
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    let sctx = SingleSideCtx {
        bundle: rhs,
        env_bundle: rhs_env,
        universe: &universe,
        plan: &anchor_plan,
        index: &cedar_index,
        literal_entities: &literal_entities,
        base_builtins: &builtins,
        cedar_prefix: &cedar_prefix,
        compiled_base: &compiled_base,
        query: &q,
        replay_query: &q,
        assumptions: &[],
        extra_target_asserts: &[],
        extra_value_queries: &[],
        allow_pre_cedar_fail_closed: false,
        provider_tier: rhs_provider_tier,
    };
    let search_k = pre_max_k.min(config.max_history_k);
    let pre_complete = config.max_history_k >= pre_max_k;
    let (tier_used, bound_cert) = if !pre_complete {
        (
            TierLevel::Tier3BoundedK(search_k),
            Some(BoundCertificate::BoundedFallback {
                max_history_k: search_k,
            }),
        )
    } else if pre_max_k == 0 {
        (
            TierLevel::Tier0ZeroHistory,
            Some(BoundCertificate::ZeroHistory),
        )
    } else {
        (
            TierLevel::Tier2ExactDecidable,
            Some(BoundCertificate::SmallTraceMem0 {
                expanded_occurrences_m: 0,
                switch_offset_s: pre_max_k,
                complete_k: pre_max_k,
            }),
        )
    };
    let history_k_opt = if search_k == 0 && rhs.executable_leaves().is_empty() {
        None
    } else {
        Some(search_k)
    };
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let (raw_out, _, capture) = solve_single_tier3_or_pure(
        &mut proxy,
        &sctx,
        history_k_opt,
        tier_used,
        bound_cert.clone(),
        pre_complete,
        config,
    )
    .await?;
    proxy.clean_up().await;

    match raw_out {
        CheckOutcome::Counterexample { witness } => {
            if let Some(cap) = capture
                && !cap.replayed_events.is_empty()
            {
                replay_dual_side_with_scope(
                    lhs,
                    rhs,
                    ComparisonKind::Disjoint,
                    schedule,
                    combined_pt,
                    tier_used,
                    bound_cert,
                    &cap.replayed_events,
                    config,
                )
            } else {
                Ok(CheckOutcome::Counterexample { witness })
            }
        }
        CheckOutcome::Proved { mut scope } => {
            if !pre_complete {
                return Ok(CheckOutcome::Unknown {
                    reason: format!(
                        "LiveUpdate(switch_at={switch_at}) 切换前 Disjoint 检验要求 max_history_k >= {pre_max_k}（当前 {}），保守降级为 Unknown",
                        config.max_history_k
                    ),
                });
            }
            scope.provider_tier = combine_provider_tiers(scope.provider_tier, combined_pt);
            Ok(CheckOutcome::Proved {
                scope: scope.with_schedule(schedule),
            })
        }
        CheckOutcome::SymbolicSat {
            mut scope,
            required_len,
            reason,
            witness,
        } => {
            scope.provider_tier = combine_provider_tiers(scope.provider_tier, combined_pt);
            Ok(CheckOutcome::SymbolicSat {
                scope: scope.with_schedule(schedule),
                required_len,
                reason,
                witness,
            })
        }
        other @ CheckOutcome::Unknown { .. } => Ok(other),
    }
}

fn combine_live_disjoint_outcomes(
    pre_outcome: CheckOutcome,
    post_outcome: CheckOutcome,
) -> CheckOutcome {
    match (pre_outcome, post_outcome) {
        (c @ CheckOutcome::Counterexample { .. }, _)
        | (_, c @ CheckOutcome::Counterexample { .. }) => c,
        (CheckOutcome::Proved { scope: pre_scope }, CheckOutcome::Proved { scope: post_scope }) => {
            CheckOutcome::Proved {
                scope: merge_env_proved_scope(Some(pre_scope), post_scope),
            }
        }
        (s @ CheckOutcome::SymbolicSat { .. }, _) | (_, s @ CheckOutcome::SymbolicSat { .. }) => s,
        (u @ CheckOutcome::Unknown { .. }, _) | (_, u @ CheckOutcome::Unknown { .. }) => u,
    }
}

#[allow(clippy::too_many_arguments)]
async fn compare_shared_env(
    lhs: &CompiledDogwoodBundle,
    lhs_env: &CompiledEnvBundle,
    rhs: &CompiledDogwoodBundle,
    rhs_env: &CompiledEnvBundle,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    if kind == ComparisonKind::Disjoint
        && let DeploymentSchedule::LiveUpdate { switch_at } = schedule
        && switch_at >= 1
    {
        let pre_outcome = check_preswitch_rhs_allow(lhs, rhs, rhs_env, switch_at, config).await?;
        if matches!(pre_outcome, CheckOutcome::Counterexample { .. }) {
            return Ok(pre_outcome);
        }
        let post_outcome =
            compare_shared_env_post_switch(lhs, lhs_env, rhs, rhs_env, kind, schedule, config)
                .await?;
        return Ok(combine_live_disjoint_outcomes(pre_outcome, post_outcome));
    }
    compare_shared_env_post_switch(lhs, lhs_env, rhs, rhs_env, kind, schedule, config).await
}

#[allow(clippy::too_many_arguments)]
async fn compare_shared_env_post_switch(
    lhs: &CompiledDogwoodBundle,
    lhs_env: &CompiledEnvBundle,
    rhs: &CompiledDogwoodBundle,
    rhs_env: &CompiledEnvBundle,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let provider_tier = combine_provider_tiers(
        env_provider_tier(lhs, lhs_env, config),
        env_provider_tier(rhs, rhs_env, config),
    );

    let universe = build_universe_for_config(&[lhs, rhs], lhs_env.env(), config);
    if !universe.has_decision_sig()
        || (kind == ComparisonKind::Disjoint
            && all_decision_sigs_mutually_exclusive(&universe, config.mirror, Some(lhs), Some(rhs)))
    {
        return Ok(CheckOutcome::Proved {
            scope: make_scope(
                config,
                provider_tier,
                TierLevel::Tier0ZeroHistory,
                schedule,
                Some(BoundCertificate::ZeroHistory),
            ),
        });
    }
    let pin_ctx = collect_pin_context_paths(&universe);

    let mut lhs_plan = build_cedar_anchor_plan(lhs, lhs_env, &pin_ctx, &BTreeSet::new(), true);
    let mut rhs_plan = build_cedar_anchor_plan(rhs, rhs_env, &pin_ctx, &BTreeSet::new(), true);

    // 两侧注入决策布尔锚 `dw_anchor_dec_lhs` / `dw_anchor_dec_rhs`。
    let lhs_dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_lhs");
    let rhs_dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_rhs");
    lhs_plan.asserts.push(term_factory::eq(
        Term::Var(TermVar {
            id: SmolStr::new(&lhs_dec_id),
            ty: TermType::Bool,
        }),
        lhs_env.decision_term(config.decision_mode).clone(),
    ));
    rhs_plan.asserts.push(term_factory::eq(
        Term::Var(TermVar {
            id: SmolStr::new(&rhs_dec_id),
            ty: TermType::Bool,
        }),
        rhs_env.decision_term(config.decision_mode).clone(),
    ));

    let lhs_cap = capture_cedar_block(
        lhs_env.build_query_asserts(lhs_plan.asserts.clone()),
        lhs_env.symenv(),
    )
    .await?;
    let rhs_cap = capture_cedar_block(
        rhs_env.build_query_asserts(rhs_plan.asserts.clone()),
        rhs_env.symenv(),
    )
    .await?;

    if let Some(reason) = lhs_cap
        .short_circuited_unsupported
        .or(rhs_cap.short_circuited_unsupported)
    {
        return Ok(CheckOutcome::Unknown { reason });
    }
    if lhs_cap.short_circuited_unsat || rhs_cap.short_circuited_unsat {
        return Ok(CheckOutcome::Proved {
            scope: make_scope(
                config,
                provider_tier,
                TierLevel::Tier0ZeroHistory,
                schedule,
                Some(BoundCertificate::ZeroHistory),
            ),
        });
    }

    let mut builtins = BTreeSet::new();
    let lhs_items = rename_cedar_block(&lhs_cap.items, "", &mut builtins);
    let rhs_items = rename_cedar_block(&rhs_cap.items, "rhs_", &mut builtins);
    let lhs_index = index_cedar_items_with_schema(&lhs_items, lhs.augmented_schema().as_ref());
    let rhs_index = index_cedar_items_with_schema(&rhs_items, rhs.augmented_schema().as_ref());
    let mut literal_entities = collect_literal_entities_from_items(&lhs_items, &lhs_index);
    literal_entities.extend(collect_literal_entities_from_items(&rhs_items, &rhs_index));

    let combined_prefix = format!("{}{}", render_items(&lhs_items), render_items(&rhs_items));
    let compiled_base = CompiledBaseScript::compile(&combined_prefix)?;
    let lhs_dec_smt = lhs_index
        .var_smt(&lhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 lhs 决策锚".into()))?;
    let rhs_dec_smt = rhs_index
        .var_smt(&rhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 rhs 决策锚".into()))?;

    let dctx = DualSideCtx {
        lhs,
        lhs_env,
        rhs,
        rhs_env,
        universe: &universe,
        lhs_plan: &lhs_plan,
        lhs_index: &lhs_index,
        rhs_plan: &rhs_plan,
        rhs_index: &rhs_index,
        literal_entities: &literal_entities,
        combined_prefix: &combined_prefix,
        compiled_base: &compiled_base,
        lhs_dec_smt: &lhs_dec_smt,
        rhs_dec_smt: &rhs_dec_smt,
        kind,
    };

    let cert = classify_bundles_pair_for_query(lhs, rhs, Some(&universe), kind, schedule, config)?;
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg.clone());

    let live_switch_ge_1 = match schedule {
        DeploymentSchedule::LiveUpdate { switch_at } if switch_at >= 1 => Some(switch_at),
        _ => None,
    };
    let is_zero_switch_schedule = live_switch_ge_1.is_none();

    let outcome = match cert.tier {
        TierLevel::Tier0ZeroHistory => {
            if let Some(switch_at) = live_switch_ge_1 {
                if let ProxyCheckResult::Unsat { .. } =
                    run_dual_tier1(&mut proxy, &dctx, schedule, config).await?
                {
                    proxy.clean_up().await;
                    let proved = CheckOutcome::Proved {
                        scope: make_scope(
                            config,
                            provider_tier,
                            TierLevel::Tier1AbstractOver,
                            schedule,
                            None,
                        ),
                    };
                    return Ok(guard_dual_proved_provider_outcome(
                        proved, lhs, lhs_env, rhs, rhs_env, kind, config,
                    ));
                }
                let k = config.max_history_k;
                if k < switch_at {
                    CheckOutcome::Unknown {
                        reason: format!(
                            "LiveUpdate(switch_at={switch_at}) 要求 max_history_k >= {switch_at}（当前 {k}），无法构造到达切换点的事件迹，保守降级为 Unknown"
                        ),
                    }
                } else {
                    solve_dual_tier3_or_pure(
                        &mut proxy,
                        &dctx,
                        Some(k),
                        TierLevel::Tier3BoundedK(k),
                        Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
            } else {
                solve_dual_tier3_or_pure(
                    &mut proxy,
                    &dctx,
                    None,
                    TierLevel::Tier0ZeroHistory,
                    cert.bound_certificate.clone(),
                    schedule,
                    provider_tier,
                    config,
                )
                .await?
            }
        }
        TierLevel::Tier1AbstractOver => {
            proxy.clean_up().await;
            return Err(Error::Serialization(
                "classify_bundles_pair_for_query 不应直接返回 Tier1AbstractOver".into(),
            ));
        }
        TierLevel::Tier2ExactDecidable => {
            if let ProxyCheckResult::Unsat { .. } =
                run_dual_tier1(&mut proxy, &dctx, schedule, config).await?
            {
                proxy.clean_up().await;
                let proved = CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        provider_tier,
                        TierLevel::Tier1AbstractOver,
                        schedule,
                        cert.bound_certificate.clone(),
                    ),
                };
                return Ok(guard_dual_proved_provider_outcome(
                    proved, lhs, lhs_env, rhs, rhs_env, kind, config,
                ));
            }
            match cert.fragment {
                Some(DecidableFragment::FlatMultiplicity) if is_zero_switch_schedule => {
                    let stages = cert
                        .slot_schedule
                        .as_ref()
                        .map(|s| s.stages.clone())
                        .unwrap_or_else(|| vec![1]);
                    solve_dual_tier2_widening(
                        &mut proxy,
                        &dctx,
                        &stages,
                        cert.bound_certificate.clone(),
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
                Some(DecidableFragment::BapaDistinct { .. })
                    if is_zero_switch_schedule && !dual_request_schemas_differ(&dctx) =>
                {
                    let mut combined_leaves = Vec::with_capacity(
                        lhs.executable_leaves().len() + rhs.executable_leaves().len(),
                    );
                    combined_leaves.extend(lhs.executable_leaves().iter().cloned());
                    combined_leaves.extend(rhs.executable_leaves().iter().cloned());
                    if let Some(plan) = analyze_bapa_distinct_leaves_with_mirror(
                        &combined_leaves,
                        &universe,
                        config.clock,
                        config.mirror,
                    ) {
                        solve_dual_bapa_distinct(
                            &mut proxy,
                            &dctx,
                            &plan,
                            cert.bound_certificate.clone(),
                            schedule,
                            provider_tier,
                            config,
                        )
                        .await?
                    } else {
                        let k = config.max_history_k;
                        solve_dual_tier3_or_pure(
                            &mut proxy,
                            &dctx,
                            Some(k),
                            TierLevel::Tier3BoundedK(k),
                            Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                            schedule,
                            provider_tier,
                            config,
                        )
                        .await?
                    }
                }
                Some(DecidableFragment::SmallTraceMem0 { complete_k, .. }) => {
                    let eff_k = complete_k.max(live_switch_ge_1.unwrap_or(0));
                    solve_dual_tier3_or_pure(
                        &mut proxy,
                        &dctx,
                        Some(eff_k),
                        TierLevel::Tier2ExactDecidable,
                        cert.bound_certificate.clone(),
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
                Some(DecidableFragment::PropositionalClockMonitor { .. })
                    if is_zero_switch_schedule =>
                {
                    if let Some(outcome) = solve_dual_clock_monitor(
                        &proc_cfg,
                        &dctx,
                        cert.bound_certificate.clone(),
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                    {
                        outcome
                    } else {
                        let k = config.max_history_k;
                        solve_dual_tier3_or_pure(
                            &mut proxy,
                            &dctx,
                            Some(k),
                            TierLevel::Tier3BoundedK(k),
                            Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                            schedule,
                            provider_tier,
                            config,
                        )
                        .await?
                    }
                }
                Some(DecidableFragment::HorizonDensityBounded { complete_k }) => {
                    let eff_k = complete_k.max(live_switch_ge_1.unwrap_or(0));
                    solve_dual_tier3_or_pure(
                        &mut proxy,
                        &dctx,
                        Some(eff_k),
                        TierLevel::Tier2ExactDecidable,
                        cert.bound_certificate.clone(),
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
                _ => {
                    let k = config.max_history_k;
                    solve_dual_tier3_or_pure(
                        &mut proxy,
                        &dctx,
                        Some(k),
                        TierLevel::Tier3BoundedK(k),
                        Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
            }
        }
        TierLevel::Tier3BoundedK(k) => {
            if let ProxyCheckResult::Unsat { .. } =
                run_dual_tier1(&mut proxy, &dctx, schedule, config).await?
            {
                proxy.clean_up().await;
                let proved = CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        provider_tier,
                        TierLevel::Tier1AbstractOver,
                        schedule,
                        None,
                    ),
                };
                return Ok(guard_dual_proved_provider_outcome(
                    proved, lhs, lhs_env, rhs, rhs_env, kind, config,
                ));
            }
            solve_dual_tier3_or_pure(
                &mut proxy,
                &dctx,
                Some(k),
                TierLevel::Tier3BoundedK(k),
                cert.bound_certificate
                    .clone()
                    .or(Some(BoundCertificate::BoundedFallback { max_history_k: k })),
                schedule,
                provider_tier,
                config,
            )
            .await?
        }
    };

    proxy.clean_up().await;
    Ok(guard_dual_proved_provider_outcome(
        outcome, lhs, lhs_env, rhs, rhs_env, kind, config,
    ))
}

fn action_ns_and_name(env_bundle: &CompiledEnvBundle) -> (Vec<String>, String) {
    let act = env_bundle.env().action();
    let ns = act
        .type_name()
        .to_string()
        .split("::")
        .map(ToString::to_string)
        .collect();
    let name = AsRef::<str>::as_ref(act.id()).to_string();
    (ns, name)
}

fn entity_kind_equiv(a: &ValidatorEntityTypeKind, b: &ValidatorEntityTypeKind) -> bool {
    match (a, b) {
        (ValidatorEntityTypeKind::Enum(ca), ValidatorEntityTypeKind::Enum(cb)) => {
            let sa: BTreeSet<&str> = ca.iter().map(AsRef::<str>::as_ref).collect();
            let sb: BTreeSet<&str> = cb.iter().map(AsRef::<str>::as_ref).collect();
            sa == sb
        }
        (ValidatorEntityTypeKind::Standard(_), ValidatorEntityTypeKind::Standard(_))
        | (ValidatorEntityTypeKind::External, ValidatorEntityTypeKind::External) => true,
        _ => false,
    }
}

fn dual_request_schemas_differ(ctx: &DualSideCtx<'_>) -> bool {
    let lvs = ctx.lhs.augmented_schema().as_ref();
    let rvs = ctx.rhs.augmented_schema().as_ref();
    let (ns, act_name) = action_ns_and_name(ctx.lhs_env);
    let lattrs = find_action_context_attrs(lvs, &ns, &act_name);
    let rattrs = find_action_context_attrs(rvs, &ns, &act_name);
    match (lattrs, rattrs) {
        (Some(la), Some(rb)) => {
            if !attributes_equiv(la, rb, true) {
                return true;
            }
        }
        (None, None) => {}
        _ => return true,
    }
    let l_ents: BTreeMap<String, _> = lvs
        .entity_types()
        .map(|ve| (ve.name().to_string(), ve))
        .collect();
    let r_ents: BTreeMap<String, _> = rvs
        .entity_types()
        .map(|ve| (ve.name().to_string(), ve))
        .collect();
    if l_ents.len() != r_ents.len() {
        return true;
    }
    for (name, lve) in &l_ents {
        let Some(rve) = r_ents.get(name) else {
            return true;
        };
        if !entity_kind_equiv(&lve.kind, &rve.kind)
            || !attributes_equiv(lve.attributes(), rve.attributes(), false)
        {
            return true;
        }
        let ld: BTreeSet<String> = lve.descendants.iter().map(ToString::to_string).collect();
        let rd: BTreeSet<String> = rve.descendants.iter().map(ToString::to_string).collect();
        if ld != rd {
            return true;
        }
    }
    false
}

fn query_dual_evok_vars(
    terminal_ok: Option<&(String, String)>,
    em: &mut SmtEmitter,
) -> Option<(String, String)> {
    let (lhs_ok, rhs_ok) = terminal_ok?;
    let bind = |tag: &str, expr: &str, em: &mut SmtEmitter| -> String {
        if expr == "true" || expr == "false" {
            expr.to_string()
        } else {
            let v = em.declare_const(tag, "Bool");
            em.assert(format!("(= {v} {expr})"));
            em.query_value(v.clone());
            v
        }
    };
    let v0 = bind("evok_s0", lhs_ok, em);
    let v1 = bind("evok_s1", rhs_ok, em);
    Some((v0, v1))
}

fn eval_bool_sym(sym: &str, map: &BTreeMap<String, String>) -> Option<bool> {
    match sym.trim() {
        "true" => Some(true),
        "false" => Some(false),
        other => match map.get(other).map(|s| s.trim()) {
            Some("true") => Some(true),
            Some("false") => Some(false),
            _ => None,
        },
    }
}

fn should_prefer_rhs_witness(
    ctx: &DualSideCtx<'_>,
    evok_vars: Option<&(String, String)>,
    map: &BTreeMap<String, String>,
) -> bool {
    let (lhs_ok, rhs_ok) = match evok_vars {
        Some((l, r)) => (
            eval_bool_sym(l, map).unwrap_or(true),
            eval_bool_sym(r, map).unwrap_or(true),
        ),
        None => (true, true),
    };
    if !lhs_ok && rhs_ok {
        return true;
    }
    if lhs_ok && !rhs_ok {
        return false;
    }
    let lhs_dec = eval_bool_sym(ctx.lhs_dec_smt, map).unwrap_or(true);
    let rhs_dec = eval_bool_sym(ctx.rhs_dec_smt, map).unwrap_or(false);
    let lhs_eff = lhs_ok && lhs_dec;
    let rhs_eff = rhs_ok && rhs_dec;
    !lhs_eff && rhs_eff
}

fn decode_side_cedar_state<'a>(
    ctx: &DualSideCtx<'a>,
    use_rhs: bool,
    raw_model: &str,
    map: &BTreeMap<String, String>,
) -> Result<(DecodedCedarState, &'a ValidatorSchema)> {
    if use_rhs {
        let cedar = decode_cedar_state(
            raw_model,
            map,
            ctx.rhs_plan,
            ctx.rhs_index,
            ctx.literal_entities,
            ctx.rhs,
            ctx.rhs_env,
        )?;
        Ok((cedar, ctx.rhs.augmented_schema().as_ref()))
    } else {
        let cedar = decode_cedar_state(
            raw_model,
            map,
            ctx.lhs_plan,
            ctx.lhs_index,
            ctx.literal_entities,
            ctx.lhs,
            ctx.lhs_env,
        )?;
        Ok((cedar, ctx.lhs.augmented_schema().as_ref()))
    }
}

async fn run_dual_tier1(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<ProxyCheckResult> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    let lhs_bridge = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lhs_bridge,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rhs_bridge,
        ctx.literal_entities,
        &mut em,
    );
    encode_tier1_over_approx_with_universe(
        &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
        Some(ctx.universe),
        schedule,
        config,
        &mut em,
    );
    let bindings = emit_provider_constraints(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        None,
        config,
        &mut em,
    );
    let terminal_ok = if config.domain == QueryDomain::SubmitDomain
        || dual_decision_event_conformance_differs(Some(ctx.lhs), Some(ctx.rhs), ctx.universe)
    {
        let (term_slot, per_side_mirrors) =
            declare_dual_terminal_slot(&mut em, ctx, "t1_cur", &lhs_bridge, config.mirror);
        Some(dual_terminal_event_ok(
            &term_slot,
            &lhs_bridge,
            &rhs_bridge,
            ctx,
            config.mirror,
            per_side_mirrors,
            &mut em,
        ))
    } else {
        None
    };
    em.assert(dual_effective_relation_assert(
        ctx.kind,
        ctx.lhs_dec_smt,
        ctx.rhs_dec_smt,
        &bindings,
        terminal_ok.as_ref().map(|(l, r)| (l.as_str(), r.as_str())),
    ));
    if dual_request_schemas_differ(ctx) && em.unsupported_reasons.is_empty() {
        em.note_unsupported(
            "双侧策略 Cedar schema（实体层级/枚举/属性/上下文）存在差异，无法无损桥接全部实体存储",
        );
    }
    if !em.unsupported_reasons.is_empty() {
        return Ok(ProxyCheckResult::Unknown {
            reason: format!(
                "保守回退（存在暂不支持的符号类型或表达式）: {}",
                em.unsupported_reasons.join("; ")
            ),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = Vec::new();
    proxy
        .execute_compiled_frame_with_model_opt(ctx.compiled_base, &frame, false)
        .await
}

async fn solve_dual_clock_monitor(
    proc_cfg: &Cvc5ProcessConfig,
    ctx: &DualSideCtx<'_>,
    bound_cert: Option<BoundCertificate>,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<Option<CheckOutcome>> {
    if dual_decision_event_conformance_differs(Some(ctx.lhs), Some(ctx.rhs), ctx.universe) {
        return Ok(None);
    }
    let lhs_mon = localized_monitor_leaves(ctx.lhs, config);
    let rhs_mon = localized_monitor_leaves(ctx.rhs, config);
    let lhs_has_pks = bundle_monitor_has_pks(ctx.lhs, ctx.universe, 0, config);
    let rhs_has_pks = bundle_monitor_has_pks(ctx.rhs, ctx.universe, 1, config);
    let Ok(compiled) = compile_conditions_to_monitor_with_partition_keys(
        &[lhs_mon.as_slice(), rhs_mon.as_slice()],
        ctx.universe,
        &[lhs_has_pks, rhs_has_pks],
        config,
    ) else {
        return Ok(None);
    };

    let schemas_differ = dual_request_schemas_differ(ctx);
    let mut base_em = SmtEmitter::new(0);
    add_root_value_queries(
        ctx.lhs_plan,
        ctx.lhs_index,
        ctx.literal_entities,
        &mut base_em,
    );
    if schemas_differ {
        add_root_value_queries(
            ctx.rhs_plan,
            ctx.rhs_index,
            ctx.literal_entities,
            &mut base_em,
        );
    }
    let lhs_bridge = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut base_em);
    let rhs_bridge = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut base_em);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lhs_bridge,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rhs_bridge,
        ctx.literal_entities,
        &mut base_em,
    );
    encode_tier1_over_approx_with_universe(
        &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
        Some(ctx.universe),
        schedule,
        config,
        &mut base_em,
    );
    let bindings = emit_provider_constraints(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        None,
        config,
        &mut base_em,
    );
    base_em.assert(dual_effective_relation_assert(
        ctx.kind,
        ctx.lhs_dec_smt,
        ctx.rhs_dec_smt,
        &bindings,
        None,
    ));
    if schemas_differ && base_em.unsupported_reasons.is_empty() {
        base_em.note_unsupported(
            "双侧策略 Cedar schema（实体层级/枚举/属性/上下文）存在差异，无法无损桥接全部实体存储",
        );
    }
    if !base_em.unsupported_reasons.is_empty() {
        return Ok(Some(CheckOutcome::Unknown {
            reason: format!(
                "保守回退（存在暂不支持的符号类型或表达式）: {}",
                base_em.unsupported_reasons.join("; ")
            ),
        }));
    }

    let mut seen_queries: BTreeSet<String> = base_em.value_queries.iter().cloned().collect();
    let mut leaf_bindings: Vec<(String, usize)> = Vec::new();
    for (side_idx, bridge) in [&lhs_bridge, &rhs_bridge].into_iter().enumerate() {
        if let Some(node_map) = compiled.leaf_node_map.get(side_idx) {
            for (leaf_id, smt_name) in &bridge.leaf_smt {
                if let Some(&node_idx) = node_map.get(leaf_id) {
                    leaf_bindings.push((smt_name.clone(), node_idx));
                    if seen_queries.insert(smt_name.clone()) {
                        base_em.query_value(smt_name.clone());
                    }
                }
            }
        }
    }

    let mut base_script =
        String::with_capacity(ctx.combined_prefix.len() + base_em.lines.len() * 64);
    base_script.push_str(ctx.combined_prefix);
    for line in &base_em.lines {
        base_script.push_str(line);
        base_script.push('\n');
    }

    let scope_key = CoreScopeKey {
        policy_fingerprint: compute_fingerprint(&[ctx.combined_prefix]),
        env: ctx.lhs_env.env_summary().clone(),
        effective_domain: effective_symbolic_domain(config.domain),
        clock: config.clock,
        mirror: config.mirror,
        decision_mode: config.decision_mode,
        engine_mode: config.engine_mode,
        max_phys_history: config.tier2.max_phys_history,
        schedule,
        provider_tier,
        platform_contract: config.tier2.platform_contract.clone(),
        comparison_kind: Some(ctx.kind),
        pointwise_digest: 0,
        compile_pure_rhai: config.tier2.compile_pure_rhai,
    };

    let leaf_hints =
        extract_monitor_leaf_hints(&[lhs_mon.as_slice(), rhs_mon.as_slice()], ctx.universe);
    let mut session = EnvIncrementalSession::new(proc_cfg.clone(), scope_key.clone(), base_script);
    let search_cfg = MonitorSearchConfig::default();
    let pref_search_cfg = MonitorSearchConfig {
        verify_unsat_invariant: false,
        ..search_cfg
    };
    let zone_graph =
        MonitorZoneGraph::build(&compiled.program, &compiled.alphabet, &search_cfg).ok();
    let value_queries = base_em.value_queries;

    for _ in 0..CLOCK_MONITOR_CEGAR_MAX_ITERS {
        let step_res = session
            .check_scoped(&[], &[], &value_queries, true, CoreValidity::Unbounded)
            .await?;
        match step_res {
            IncrementalCheckResult::Unsat { .. } => {
                session.close().await;
                return Ok(Some(CheckOutcome::Proved {
                    scope: make_scope(
                        config,
                        provider_tier,
                        TierLevel::Tier2ExactDecidable,
                        schedule,
                        bound_cert,
                    ),
                }));
            }
            IncrementalCheckResult::Unknown { reason } => {
                session.close().await;
                return Ok(Some(CheckOutcome::Unknown { reason }));
            }
            IncrementalCheckResult::Sat {
                raw_model,
                extracted_values,
                ..
            } => {
                let map = values_to_map(&extracted_values);
                let mut cand_assign = Vec::with_capacity(leaf_bindings.len());
                let mut blocked_lits = Vec::with_capacity(leaf_bindings.len());
                let mut clause_lits = Vec::with_capacity(leaf_bindings.len());
                for (smt_name, node_idx) in &leaf_bindings {
                    let val = match map.get(smt_name).map(String::as_str).map(str::trim) {
                        Some("true") => true,
                        Some("false") => false,
                        _ => {
                            session.close().await;
                            return Ok(None);
                        }
                    };
                    cand_assign.push((*node_idx, val));
                    if val {
                        blocked_lits.push(smt_name.clone());
                        clause_lits.push(format!("(not {smt_name})"));
                    } else {
                        blocked_lits.push(format!("(not {smt_name})"));
                        clause_lits.push(smt_name.clone());
                    }
                }

                let active_set: BTreeSet<String> = blocked_lits.iter().cloned().collect();
                if session.core_cache().is_assignment_blocked(
                    &scope_key,
                    &active_set,
                    CoreValidity::Unbounded,
                ) {
                    session.close().await;
                    return Ok(None);
                }

                let (cedar, vs) = decode_side_cedar_state(ctx, false, &raw_model, &map)?;

                let pref_res = run_monitor_terminal_check(
                    zone_graph.as_ref(),
                    &compiled,
                    &|letter_id, vis_mask, vals| {
                        is_valid_terminal_letter(&compiled, ctx.universe, 2, letter_id, vis_mask)
                            && monitor_outputs_match(&cand_assign, vals)
                            && compiled.alphabet.get(letter_id).is_some_and(|l| {
                                terminal_letter_matches_cedar_with_mirror(
                                    l,
                                    &compiled,
                                    &leaf_hints,
                                    &cedar,
                                    ctx.universe,
                                    vs,
                                    config.mirror,
                                )
                            })
                    },
                    &pref_search_cfg,
                );

                let (segments, total_events, terminal_matched_cedar) = match pref_res {
                    MonitorSearchResult::Reachable {
                        segments,
                        total_events,
                        ..
                    } => (segments, total_events, true),
                    _ => {
                        match run_monitor_terminal_check(
                            zone_graph.as_ref(),
                            &compiled,
                            &|letter_id, vis_mask, vals| {
                                is_valid_terminal_letter(
                                    &compiled,
                                    ctx.universe,
                                    2,
                                    letter_id,
                                    vis_mask,
                                ) && monitor_outputs_match(&cand_assign, vals)
                            },
                            &search_cfg,
                        ) {
                            MonitorSearchResult::Unreachable {
                                inductive_verified, ..
                            } => {
                                if !inductive_verified {
                                    session.close().await;
                                    return Ok(None);
                                }
                                session.core_cache_mut().insert_core(
                                    scope_key.clone(),
                                    blocked_lits,
                                    CoreValidity::Unbounded,
                                );
                                let refs: Vec<&str> =
                                    clause_lits.iter().map(String::as_str).collect();
                                let blocking_clause = smt_or_many(&refs);
                                session.add_global_lemma(blocking_clause).await?;
                                continue;
                            }
                            MonitorSearchResult::ResourceCapped { .. } => {
                                session.close().await;
                                return Ok(None);
                            }
                            MonitorSearchResult::Reachable {
                                segments,
                                total_events,
                                ..
                            } => (segments, total_events, false),
                        }
                    }
                };

                if total_events.saturating_sub(1) > u128::from(config.tier2.max_phys_history) {
                    session.close().await;
                    return Ok(None);
                }

                match expand_witness_path(&segments, config.replay_budget.max_replay_events) {
                    ExpandedPath::OverBudget {
                        total_events: req_len,
                        summary,
                    } => {
                        session.close().await;
                        if !terminal_matched_cedar {
                            return Ok(Some(CheckOutcome::Unknown {
                                reason: format!(
                                    "时钟监视器超预算候选路径来自无末端镜像约束的回退搜索，无法确认与当前 Cedar 请求一致，保守降级 Unknown: {summary}"
                                ),
                            }));
                        }
                        if !provider_tier_is_exact(provider_tier) {
                            if provider_tier == ProviderModelTier::ContractOverApprox {
                                return Ok(Some(CheckOutcome::SymbolicSat {
                                    scope: make_scope(
                                        config,
                                        provider_tier,
                                        TierLevel::Tier2ExactDecidable,
                                        schedule,
                                        bound_cert.clone(),
                                    ),
                                    required_len: req_len,
                                    reason: format!(
                                        "ProviderModelTier::ContractOverApprox: 含无本地实现外部 Provider（implementation: None）的双侧时钟监视器候选路径超过重放预算: {summary}"
                                    ),
                                    witness: Some(make_over_budget_witness(
                                        req_len,
                                        config.replay_budget.max_replay_events,
                                        schedule,
                                        &cedar,
                                    )),
                                }));
                            }
                            return Ok(Some(CheckOutcome::Unknown {
                                reason: format!(
                                    "ProviderModelTier::{provider_tier:?} 时钟监视器候选路径超过重放预算且未经原生 Rhai 复核，保守降级 Unknown: {summary}"
                                ),
                            }));
                        }
                        return Ok(Some(CheckOutcome::SymbolicSat {
                            scope: make_scope(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
                                schedule,
                                bound_cert,
                            ),
                            required_len: req_len,
                            reason: summary,
                            witness: Some(make_over_budget_witness(
                                req_len,
                                config.replay_budget.max_replay_events,
                                schedule,
                                &cedar,
                            )),
                        }));
                    }
                    ExpandedPath::Exact(steps) => {
                        let Ok(events) = materialize_clock_monitor_to_events(
                            &compiled,
                            &leaf_hints,
                            &steps,
                            &cedar,
                            ctx.universe,
                            vs,
                            config,
                        ) else {
                            session.close().await;
                            return Ok(None);
                        };
                        session.record_replay();
                        let res = replay_dual_side_with_scope(
                            ctx.lhs,
                            ctx.rhs,
                            ctx.kind,
                            schedule,
                            provider_tier,
                            TierLevel::Tier2ExactDecidable,
                            bound_cert.clone(),
                            &events,
                            config,
                        );
                        session.close().await;
                        match res {
                            Ok(outcome) => return Ok(Some(outcome)),
                            Err(Error::ReplayMismatch { .. }) => return Ok(None),
                            Err(err) => return Err(err),
                        }
                    }
                }
            }
        }
    }

    session.close().await;
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
async fn solve_dual_bapa_distinct(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    bapa_plan: &BapaDistinctPlan,
    bound_cert: Option<BoundCertificate>,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let (res, meta) = run_dual_bapa_stage(proxy, ctx, bapa_plan, None, config).await?;
    match res {
        ProxyCheckResult::Unsat { .. } => Ok(CheckOutcome::Proved {
            scope: make_scope(
                config,
                provider_tier,
                TierLevel::Tier2ExactDecidable,
                schedule,
                bound_cert,
            ),
        }),
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown { reason }),
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => {
            let mut map = values_to_map(&extracted_values);
            let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
            let mut used_meta = meta;

            let total_hist = map
                .get(&used_meta.total_history_var)
                .and_then(|s| decode_smt_int(s))
                .map(|v| v.max(0) as u128)
                .unwrap_or(0);
            if total_hist > config.replay_budget.max_replay_events as u128 {
                let cap = config.replay_budget.max_replay_events as u64;
                let (small_res, small_meta) =
                    run_dual_bapa_stage(proxy, ctx, bapa_plan, Some(cap), config).await?;
                if let ProxyCheckResult::Sat {
                    extracted_values: sv,
                    ..
                } = small_res
                {
                    map = values_to_map(&sv);
                    raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                    used_meta = small_meta;
                }
            }

            let (cedar, vs) = decode_side_cedar_state(ctx, false, &raw_model, &map)?;
            match materialize_bapa_to_events(&used_meta, &map, &cedar, ctx.universe, vs, config)? {
                MaterializedTrace::OverBudget {
                    required_len,
                    mut witness,
                } => {
                    witness.schedule = schedule;
                    if !provider_tier_is_exact(provider_tier) {
                        if provider_tier == ProviderModelTier::ContractOverApprox {
                            return Ok(CheckOutcome::SymbolicSat {
                                scope: make_scope(
                                    config,
                                    provider_tier,
                                    TierLevel::Tier2ExactDecidable,
                                    schedule,
                                    bound_cert,
                                ),
                                required_len,
                                reason: format!(
                                    "ProviderModelTier::ContractOverApprox: 含无本地实现外部 Provider（implementation: None）的双侧 BAPA 模型总事件数 ({required_len}) 超过 replay_budget.max_replay_events={}",
                                    config.replay_budget.max_replay_events
                                ),
                                witness: Some(witness),
                            });
                        }
                        return Ok(CheckOutcome::Unknown {
                            reason: format!(
                                "ProviderModelTier::{provider_tier:?} 双侧 BAPA 模型总事件数 ({required_len}) 超过 replay_budget.max_replay_events={} 且未经原生 Rhai 复核，保守降级 Unknown",
                                config.replay_budget.max_replay_events
                            ),
                        });
                    }
                    Ok(CheckOutcome::SymbolicSat {
                        scope: make_scope(
                            config,
                            provider_tier,
                            TierLevel::Tier2ExactDecidable,
                            schedule,
                            bound_cert,
                        ),
                        required_len,
                        reason: format!(
                            "双侧 BAPA count_distinct_within 精确模型总事件数超过 replay_budget.max_replay_events={}，签发 SymbolicSatOverBudget",
                            config.replay_budget.max_replay_events
                        ),
                        witness: Some(witness),
                    })
                }
                MaterializedTrace::Events(events) => replay_dual_side_with_scope(
                    ctx.lhs,
                    ctx.rhs,
                    ctx.kind,
                    schedule,
                    provider_tier,
                    TierLevel::Tier2ExactDecidable,
                    bound_cert,
                    &events,
                    config,
                ),
            }
        }
    }
}

async fn run_dual_bapa_stage(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    bapa_plan: &BapaDistinctPlan,
    max_hist_override: Option<u64>,
    config: &AnalysisConfig,
) -> Result<(ProxyCheckResult, BapaEncodedMeta)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(ctx.lhs_plan, ctx.lhs_index, ctx.literal_entities, &mut em);
    let lhs_bridge = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lhs_bridge,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rhs_bridge,
        ctx.literal_entities,
        &mut em,
    );
    if let Some(reason) =
        dual_divergent_shared_pin_reason(ctx.lhs, ctx.rhs, ctx.universe, config.mirror)
    {
        em.note_unsupported(reason);
    }
    let meta = encode_bapa_distinct(
        &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
        bapa_plan,
        ctx.universe,
        max_hist_override,
        config,
        &mut em,
    );
    let bindings = emit_provider_constraints(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        None,
        config,
        &mut em,
    );
    let (lhs_evok, rhs_evok) = dual_terminal_event_ok(
        &meta.current_slot,
        &lhs_bridge,
        &rhs_bridge,
        ctx,
        config.mirror,
        false,
        &mut em,
    );
    em.assert(dual_effective_relation_assert(
        ctx.kind,
        ctx.lhs_dec_smt,
        ctx.rhs_dec_smt,
        &bindings,
        Some((lhs_evok.as_str(), rhs_evok.as_str())),
    ));
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!(
                    "保守回退（存在暂不支持的符号类型或表达式）: {}",
                    em.unsupported_reasons.join("; ")
                ),
            },
            meta,
        ));
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    let res = proxy
        .execute_compiled_frame(ctx.compiled_base, &frame)
        .await?;
    Ok((res, meta))
}

fn extract_simple_int_agg_cmp(
    cond: &dogwood_language::temporal_ast::Condition,
) -> Option<(
    &dogwood_language::temporal_ast::AggExpr,
    dogwood_language::temporal_ast::CmpOp,
    i64,
    bool,
)> {
    use dogwood_language::temporal_ast::{ConditionKind, Term as TTerm, Type as TType};
    match &cond.kind {
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TTerm::Agg(agg), TTerm::Integer(k)) => Some((agg, *op, *k, true)),
            (TTerm::Integer(k), TTerm::Agg(agg)) => Some((agg, *op, *k, false)),
            _ => None,
        },
        ConditionKind::Exists { var, body } if matches!(&var.ty, TType::Named(segs) if segs.len() == 1 && segs[0] == "Long") =>
        {
            let vname = crate::tier::binder_slot_name(&var.slot)?;
            let (bound_term, rest) = crate::tier::match_let_bind(vname, body)?;
            let TTerm::Agg(agg) = bound_term else {
                return None;
            };
            let [tail] = rest.as_slice() else {
                return None;
            };
            match &tail.kind {
                ConditionKind::Comparison { op, left, right } => match (left, right) {
                    (TTerm::Var(v), TTerm::Integer(k)) if v == vname => Some((agg, *op, *k, true)),
                    (TTerm::Integer(k), TTerm::Var(v)) if v == vname => Some((agg, *op, *k, false)),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// 1-slot additive equivalence induction for dual `FlatMultiplicity` queries (e.g., `Global`
/// with pinned isolation fields vs `Partitioned`).
///
/// For paired single-event additive `Count`/`Sum` leaves whose outer threshold comparison is
/// identical, verifies on one unconstrained symbolic terminal decision slot `cur` and one
/// unconstrained symbolic historical slot `(s0, b0)` that `c_cur_lhs == c_cur_rhs` and
/// `c_s0_lhs == c_s0_rhs` hold universally. By linearity (and identical final `clamp_i64` for
/// `Sum`), the aggregated sums coincide on every finite trace of arbitrary length, so the
/// leaf booleans are identically equal and a 0-slot Cedar equivalence check decides the query.
async fn try_prove_dual_tier2_single_slot_agg_equiv(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    bound_cert: Option<BoundCertificate>,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<Option<CheckOutcome>> {
    if !matches!(
        schedule,
        DeploymentSchedule::ColdStart | DeploymentSchedule::LiveUpdate { switch_at: 0 }
    ) {
        return Ok(None);
    }
    if ctx.universe.side_partition_keys.len() < 2
        || ctx.universe.side_unlogged_isolation.iter().any(|&u| u)
        || dual_decision_event_conformance_differs(Some(ctx.lhs), Some(ctx.rhs), ctx.universe)
        || dual_divergent_shared_pin_reason(ctx.lhs, ctx.rhs, ctx.universe, config.mirror).is_some()
    {
        return Ok(None);
    }
    let lhs_leaves = ctx.lhs.executable_leaves();
    let rhs_leaves = ctx.rhs.executable_leaves();
    if lhs_leaves.is_empty() || lhs_leaves.len() != rhs_leaves.len() {
        return Ok(None);
    }
    let mut pairs = Vec::with_capacity(lhs_leaves.len());
    for (ll, rl) in lhs_leaves.iter().zip(rhs_leaves.iter()) {
        let Some((la, lop, lk, lleft)) = extract_simple_int_agg_cmp(&ll.condition) else {
            return Ok(None);
        };
        let Some((ra, rop, rk, rleft)) = extract_simple_int_agg_cmp(&rl.condition) else {
            return Ok(None);
        };
        if (lop, lk, lleft) != (rop, rk, rleft) {
            return Ok(None);
        }
        pairs.push((ll.id.as_str(), rl.id.as_str(), la, ra));
    }

    // Step 1: 1-slot universal per-event contribution equality check.
    let mut windows = BTreeSet::new();
    for bundle in [ctx.lhs, ctx.rhs] {
        let mut stats = crate::tier::FlatFragmentStats::default();
        for leaf in bundle.executable_leaves() {
            let _ = crate::tier::analyze_flat_condition(&leaf.condition, &mut stats);
        }
        windows.extend(stats.windows);
    }
    let buckets = build_age_buckets(&windows, config.clock);

    let mut frame1 = proxy.begin_frame();
    let mut em1 = SmtEmitter::new(frame1.frame_id);
    let lb1 = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut em1);
    let rb1 = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut em1);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lb1,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rb1,
        ctx.literal_entities,
        &mut em1,
    );
    let cur_slot = declare_event_slot(
        &mut em1,
        ctx.universe,
        "t2i_cur",
        Some(&ctx.universe.current_decision_sigs),
        true,
        &lb1,
        config.mirror,
        "true",
    );
    let s0_slot = declare_event_slot(
        &mut em1,
        ctx.universe,
        "t2i_s0",
        None,
        false,
        &lb1,
        config.mirror,
        "true",
    );
    let b0 = em1.declare_const("t2i_b0", "Int");
    em1.assert(format!("(>= {b0} 0)"));
    em1.assert(format!("(< {b0} {})", buckets.len()));
    let slots = vec![Tier2SlotVars {
        mult_var: "1".to_string(),
        bucket_var: b0,
        event_slot: s0_slot,
    }];
    let cur_ok_l = side_event_ok(
        &cur_slot,
        0,
        ctx.universe,
        config.mirror,
        Some(&lb1),
        &mut em1,
    );
    let cur_ok_r = side_event_ok(
        &cur_slot,
        1,
        ctx.universe,
        config.mirror,
        Some(&rb1),
        &mut em1,
    );
    let s0_ok_l = side_event_ok(
        &slots[0].event_slot,
        0,
        ctx.universe,
        config.mirror,
        None,
        &mut em1,
    );
    let s0_ok_r = side_event_ok(
        &slots[0].event_slot,
        1,
        ctx.universe,
        config.mirror,
        None,
        &mut em1,
    );
    let same_l = same_partition_key(
        &slots[0].event_slot,
        &cur_slot,
        &ctx.universe.side_partition_keys[0],
    );
    let same_r = same_partition_key(
        &slots[0].event_slot,
        &cur_slot,
        &ctx.universe.side_partition_keys[1],
    );
    let vis_l = vec![em1.define_fun("t2i_vl", "Bool", &smt_and_many(&[&s0_ok_l, &same_l]))];
    let vis_r = vec![em1.define_fun("t2i_vr", "Bool", &smt_and_many(&[&s0_ok_r, &same_r]))];
    let mut mul_cache = BTreeMap::new();
    let mut diffs = Vec::new();
    for &(_, _, la, ra) in &pairs {
        let lhs_c = {
            let mut cx = Tier2SideCx {
                em: &mut em1,
                universe: ctx.universe,
                bridge: &lb1,
                buckets: &buckets,
                current_slot: &cur_slot,
                current_vis: &cur_ok_l,
                slots: &slots,
                slot_vis: &vis_l,
                mul_cache: &mut mul_cache,
                agg_cache: BTreeMap::new(),
            };
            cx.single_event_agg_contrib(la)
        };
        let rhs_c = {
            let mut cx = Tier2SideCx {
                em: &mut em1,
                universe: ctx.universe,
                bridge: &rb1,
                buckets: &buckets,
                current_slot: &cur_slot,
                current_vis: &cur_ok_r,
                slots: &slots,
                slot_vis: &vis_r,
                mul_cache: &mut mul_cache,
                agg_cache: BTreeMap::new(),
            };
            cx.single_event_agg_contrib(ra)
        };
        let (Some((_, c0_l, cs_l, cl_l)), Some((_, c0_r, cs_r, cl_r))) = (lhs_c, rhs_c) else {
            return Ok(None);
        };
        if cl_l != cl_r {
            return Ok(None);
        }
        diffs.push(format!("(not (= {c0_l} {c0_r}))"));
        diffs.push(format!("(not (= {cs_l} {cs_r}))"));
    }
    if !em1.unsupported_reasons.is_empty() || diffs.is_empty() {
        return Ok(None);
    }
    let diff_refs: Vec<&str> = diffs.iter().map(String::as_str).collect();
    em1.assert(smt_or_many(&diff_refs));
    frame1.extension_script = em1.lines;
    let res1 = proxy
        .execute_compiled_frame(ctx.compiled_base, &frame1)
        .await?;
    if !matches!(res1, ProxyCheckResult::Unsat { .. }) {
        return Ok(None);
    }

    // Step 2: 0-slot Cedar relation check under the inductively proved leaf equalities.
    let mut frame2 = proxy.begin_frame();
    let mut em2 = SmtEmitter::new(frame2.frame_id);
    let lb2 = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut em2);
    let rb2 = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut em2);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lb2,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rb2,
        ctx.literal_entities,
        &mut em2,
    );
    for &(lid, rid, _, _) in &pairs {
        if let (Some(ls), Some(rs)) = (lb2.leaf_smt.get(lid), rb2.leaf_smt.get(rid)) {
            em2.assert(format!("(= {ls} {rs})"));
        }
    }
    let bindings = emit_provider_constraints(
        &[
            (ctx.lhs, &lb2, ctx.lhs_index),
            (ctx.rhs, &rb2, ctx.rhs_index),
        ],
        None,
        config,
        &mut em2,
    );
    // Invariant: `!schemas_differ` (caller gate) and `!dual_decision_event_conformance_differs`
    // (entry gate above) ensure both sides share identical terminal `evok` guards, so omitting
    // `terminal_ok` (`None`) is a sound over-approximation for the `UNSAT` proof check below.
    em2.assert(dual_effective_relation_assert(
        ctx.kind,
        ctx.lhs_dec_smt,
        ctx.rhs_dec_smt,
        &bindings,
        None,
    ));
    if !em2.unsupported_reasons.is_empty() {
        return Ok(None);
    }
    frame2.extension_script = em2.lines;
    let res2 = proxy
        .execute_compiled_frame(ctx.compiled_base, &frame2)
        .await?;
    if matches!(res2, ProxyCheckResult::Unsat { .. }) {
        Ok(Some(CheckOutcome::Proved {
            scope: make_scope(
                config,
                provider_tier,
                TierLevel::Tier2ExactDecidable,
                schedule,
                bound_cert,
            ),
        }))
    } else {
        Ok(None)
    }
}

#[allow(clippy::too_many_arguments)]
async fn solve_dual_tier2_widening(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    stages: &[usize],
    bound_cert: Option<BoundCertificate>,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let schemas_differ = dual_request_schemas_differ(ctx);
    if !schemas_differ
        && stages.last().copied().unwrap_or(0) >= 8
        && let Some(proved) = try_prove_dual_tier2_single_slot_agg_equiv(
            proxy,
            ctx,
            bound_cert.clone(),
            schedule,
            provider_tier,
            config,
        )
        .await?
    {
        return Ok(proved);
    }
    for &num_slots in stages {
        let (res, meta) =
            run_dual_tier2_stage(proxy, ctx, num_slots, None, schemas_differ, config).await?;
        match res {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let mut map = values_to_map(&extracted_values);
                let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                let mut used_meta = meta;

                if tier2_total_history(&used_meta, &map)
                    > config.replay_budget.max_replay_events as u128
                {
                    let cap = config.replay_budget.max_replay_events as u64;
                    let (small_res, small_meta) = run_dual_tier2_stage(
                        proxy,
                        ctx,
                        num_slots,
                        Some(cap),
                        schemas_differ,
                        config,
                    )
                    .await?;
                    if let ProxyCheckResult::Sat {
                        extracted_values: sv,
                        ..
                    } = small_res
                    {
                        map = values_to_map(&sv);
                        raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                        used_meta = small_meta;
                    }
                }

                let (cedar, vs) = decode_side_cedar_state(ctx, false, &raw_model, &map)?;
                match materialize_tier2_or_budget(
                    &used_meta,
                    &map,
                    &cedar,
                    ctx.universe,
                    vs,
                    schedule,
                    config,
                )? {
                    MaterializedTrace::OverBudget {
                        required_len,
                        witness,
                    } => {
                        if !provider_tier_is_exact(provider_tier) {
                            if provider_tier == ProviderModelTier::ContractOverApprox {
                                return Ok(CheckOutcome::SymbolicSat {
                                    scope: make_scope(
                                        config,
                                        provider_tier,
                                        TierLevel::Tier2ExactDecidable,
                                        schedule,
                                        bound_cert,
                                    ),
                                    required_len,
                                    reason: format!(
                                        "ProviderModelTier::ContractOverApprox: 含无本地实现外部 Provider（implementation: None）的双侧 Tier-2 模型总历史事件数 ({required_len}) 超过 replay_budget.max_replay_events={}",
                                        config.replay_budget.max_replay_events
                                    ),
                                    witness: Some(witness),
                                });
                            }
                            return Ok(CheckOutcome::Unknown {
                                reason: format!(
                                    "ProviderModelTier::{provider_tier:?} 双侧 Tier-2 模型总历史事件数 ({required_len}) 超过 replay_budget.max_replay_events={} 且未经原生 Rhai 复核，保守降级 Unknown",
                                    config.replay_budget.max_replay_events
                                ),
                            });
                        }
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: make_scope(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
                                schedule,
                                bound_cert,
                            ),
                            required_len,
                            reason: format!(
                                "Tier-2 精确重数模型总历史事件数超过 replay_budget.max_replay_events={}，按决策 2A 签发 SymbolicSatOverBudget",
                                config.replay_budget.max_replay_events
                            ),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(events) => {
                        return replay_dual_side_with_scope(
                            ctx.lhs,
                            ctx.rhs,
                            ctx.kind,
                            schedule,
                            provider_tier,
                            TierLevel::Tier2ExactDecidable,
                            bound_cert,
                            &events,
                            config,
                        );
                    }
                }
            }
        }
    }
    Ok(CheckOutcome::Proved {
        scope: make_scope(
            config,
            provider_tier,
            TierLevel::Tier2ExactDecidable,
            schedule,
            bound_cert,
        ),
    })
}

async fn run_dual_tier2_stage(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    num_slots: usize,
    max_hist_override: Option<u64>,
    schemas_differ: bool,
    config: &AnalysisConfig,
) -> Result<(ProxyCheckResult, Tier2EncodedMeta)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(ctx.lhs_plan, ctx.lhs_index, ctx.literal_entities, &mut em);
    let lhs_bridge = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lhs_bridge,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rhs_bridge,
        ctx.literal_entities,
        &mut em,
    );
    if let Some(reason) =
        dual_divergent_shared_pin_reason(ctx.lhs, ctx.rhs, ctx.universe, config.mirror)
    {
        em.note_unsupported(reason);
    }
    let meta = encode_tier2_flat_multiplicity(
        &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
        ctx.universe,
        num_slots,
        max_hist_override,
        config,
        &mut em,
    );
    let bindings = emit_provider_constraints(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        None,
        config,
        &mut em,
    );
    let (lhs_evok, rhs_evok) = dual_terminal_event_ok(
        &meta.current_slot,
        &lhs_bridge,
        &rhs_bridge,
        ctx,
        config.mirror,
        false,
        &mut em,
    );
    em.assert(dual_effective_relation_assert(
        ctx.kind,
        ctx.lhs_dec_smt,
        ctx.rhs_dec_smt,
        &bindings,
        Some((lhs_evok.as_str(), rhs_evok.as_str())),
    ));
    if schemas_differ && em.unsupported_reasons.is_empty() {
        em.note_unsupported(
            "双侧策略 Cedar schema（实体层级/枚举/属性/上下文）存在差异，无法无损桥接全部实体存储",
        );
    }
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!(
                    "保守回退（存在暂不支持的符号类型或表达式）: {}",
                    em.unsupported_reasons.join("; ")
                ),
            },
            meta,
        ));
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    let res = proxy
        .execute_compiled_frame(ctx.compiled_base, &frame)
        .await?;
    Ok((res, meta))
}

#[allow(clippy::too_many_arguments)]
async fn solve_dual_tier3_or_pure(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    history_k: Option<usize>,
    tier_used: TierLevel,
    bound_cert: Option<BoundCertificate>,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    if let DeploymentSchedule::LiveUpdate { switch_at } = schedule
        && switch_at >= 1
    {
        match history_k {
            None => {
                return Ok(CheckOutcome::Unknown {
                    reason: format!(
                        "LiveUpdate(switch_at={switch_at}) 禁止零历史单步求解，要求 max_history_k >= {switch_at}，保守降级为 Unknown"
                    ),
                });
            }
            Some(k) if k < switch_at => {
                return Ok(CheckOutcome::Unknown {
                    reason: format!(
                        "LiveUpdate(switch_at={switch_at}) 要求 max_history_k >= {switch_at}（当前 {k}），无法构造到达切换点的事件迹，保守降级为 Unknown"
                    ),
                });
            }
            _ => {}
        }
    }
    let schemas_differ = dual_request_schemas_differ(ctx);
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(ctx.lhs_plan, ctx.lhs_index, ctx.literal_entities, &mut em);
    if schemas_differ {
        add_root_value_queries(ctx.rhs_plan, ctx.rhs_index, ctx.literal_entities, &mut em);
        em.query_value(ctx.lhs_dec_smt.to_string());
        em.query_value(ctx.rhs_dec_smt.to_string());
    }
    let lhs_bridge = CedarBridge::build(ctx.lhs_plan, ctx.lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(ctx.rhs_plan, ctx.rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        ctx.lhs_env,
        ctx.lhs_plan,
        ctx.lhs_index,
        &lhs_bridge,
        ctx.rhs_env,
        ctx.rhs_plan,
        ctx.rhs_index,
        &rhs_bridge,
        ctx.literal_entities,
        &mut em,
    );
    if schemas_differ && em.unsupported_reasons.is_empty() {
        em.note_unsupported(
            "双侧策略 Cedar schema（实体层级/枚举/属性/上下文）存在差异，无法无损桥接全部实体存储",
        );
    }
    if history_k.is_some()
        && let Some(reason) =
            dual_divergent_shared_pin_reason(ctx.lhs, ctx.rhs, ctx.universe, config.mirror)
    {
        em.note_unsupported(reason);
    }
    let meta = history_k.map(|k| {
        encode_tier3_bounded(
            &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
            ctx.universe,
            k,
            schedule,
            config,
            &mut em,
        )
    });
    if let Some(m) = &meta {
        let slot_allowed = dual_platform_contract_slot_allowed(
            ctx.lhs,
            ctx.rhs,
            ctx.universe,
            m.slots.len(),
            config,
        );
        emit_tier3_platform_contract_axioms(
            m,
            ctx.universe,
            slot_allowed.as_deref(),
            config,
            &mut em,
        );
    }
    let (pure_terminal_slot, per_side_mirrors) = if meta.is_none()
        && (config.domain == QueryDomain::SubmitDomain
            || dual_decision_event_conformance_differs(Some(ctx.lhs), Some(ctx.rhs), ctx.universe))
    {
        let (slot, per_side) =
            declare_dual_terminal_slot(&mut em, ctx, "t0_cur", &lhs_bridge, config.mirror);
        (Some(slot), per_side)
    } else {
        (None, false)
    };
    let terminal_ok = meta
        .as_ref()
        .and_then(|m| m.slots.last().map(|s| &s.event_slot))
        .or(pure_terminal_slot.as_ref())
        .map(|slot| {
            dual_terminal_event_ok(
                slot,
                &lhs_bridge,
                &rhs_bridge,
                ctx,
                config.mirror,
                meta.is_none() && per_side_mirrors,
                &mut em,
            )
        });
    let evok_vars = schemas_differ
        .then(|| query_dual_evok_vars(terminal_ok.as_ref(), &mut em))
        .flatten();
    let bindings = emit_provider_constraints(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        None,
        config,
        &mut em,
    );
    em.assert(dual_effective_relation_assert(
        ctx.kind,
        ctx.lhs_dec_smt,
        ctx.rhs_dec_smt,
        &bindings,
        terminal_ok.as_ref().map(|(l, r)| (l.as_str(), r.as_str())),
    ));
    let unsupported_reason = if em.unsupported_reasons.is_empty() {
        None
    } else {
        Some(format!(
            "保守回退（存在暂不支持的符号类型或表达式）: {}",
            em.unsupported_reasons.join("; ")
        ))
    };
    let has_unsupported_unicode = em
        .unsupported_reasons
        .iter()
        .any(|r| r.contains("0x2FFFF") || r.contains("Unicode"));
    if let Some(reason) = &unsupported_reason
        && (!schemas_differ || has_unsupported_unicode)
    {
        return Ok(CheckOutcome::Unknown {
            reason: reason.clone(),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;

    let check_res = match proxy
        .execute_compiled_frame(ctx.compiled_base, &frame)
        .await
    {
        Ok(res) => res,
        Err(err) => {
            if let Some(reason) = unsupported_reason {
                return Ok(CheckOutcome::Unknown { reason });
            }
            return Err(err);
        }
    };
    match check_res {
        ProxyCheckResult::Unsat { .. } => {
            if let Some(reason) = unsupported_reason {
                Ok(CheckOutcome::Unknown { reason })
            } else {
                Ok(CheckOutcome::Proved {
                    scope: make_scope(config, provider_tier, tier_used, schedule, bound_cert),
                })
            }
        }
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown {
            reason: unsupported_reason.unwrap_or(reason),
        }),
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let prefer_rhs =
                schemas_differ && should_prefer_rhs_witness(ctx, evok_vars.as_ref(), &map);
            let materialize_for_side = |use_rhs: bool| -> Result<Vec<dogwood_language::Event>> {
                let (cedar, vs) = decode_side_cedar_state(ctx, use_rhs, raw_model, &map)?;
                match &meta {
                    Some(m) => {
                        materialize_tier3_trace(m, &map, &cedar, ctx.universe, vs, config.mirror)
                    }
                    None => materialize_pure_cedar_event_with_slot(
                        pure_terminal_slot.as_ref().map(|slot| (slot, &map)),
                        &cedar,
                        ctx.universe,
                        vs,
                        config.mirror,
                    ),
                }
            };
            let primary = materialize_for_side(prefer_rhs).and_then(|events| {
                replay_dual_side_with_scope(
                    ctx.lhs,
                    ctx.rhs,
                    ctx.kind,
                    schedule,
                    provider_tier,
                    tier_used,
                    bound_cert.clone(),
                    &events,
                    config,
                )
            });
            let resolved = if let Err(Error::ReplayMismatch { .. }) = &primary
                && schemas_differ
                && let Ok(alt_events) = materialize_for_side(!prefer_rhs)
                && let Ok(outcome) = replay_dual_side_with_scope(
                    ctx.lhs,
                    ctx.rhs,
                    ctx.kind,
                    schedule,
                    provider_tier,
                    tier_used,
                    bound_cert.clone(),
                    &alt_events,
                    config,
                ) {
                Ok(outcome)
            } else {
                primary
            };
            if let Some(reason) = unsupported_reason {
                match resolved {
                    Ok(CheckOutcome::Counterexample { witness })
                        if witness.status == crate::WitnessStatus::VerifiedReplay =>
                    {
                        Ok(CheckOutcome::Counterexample { witness })
                    }
                    _ => Ok(CheckOutcome::Unknown { reason }),
                }
            } else {
                resolved
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn replay_dual_side_with_scope(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    tier_used: TierLevel,
    bound_cert: Option<BoundCertificate>,
    events: &[dogwood_language::Event],
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let verifier = ReplayVerifier::new(config.clone());
    let (exp_l, exp_r) = match kind {
        ComparisonKind::Implies => (Some(DecisionKind::Allow), Some(DecisionKind::Deny)),
        ComparisonKind::Disjoint => (Some(DecisionKind::Allow), Some(DecisionKind::Allow)),
        ComparisonKind::Equivalent => (None, None),
    };
    let empty_leaves = BTreeMap::new();
    let specs = [
        ReplaySideSpec {
            label: "lhs",
            lowered: lhs.lowered(),
            engine_mode: lhs.engine_mode(),
            expected_decision: exp_l,
            expect_error: false,
            expected_leaves: &empty_leaves,
        },
        ReplaySideSpec {
            label: "rhs",
            lowered: rhs.lowered(),
            engine_mode: rhs.engine_mode(),
            expected_decision: exp_r,
            expect_error: false,
            expected_leaves: &empty_leaves,
        },
    ];
    match verifier.verify_sides(&specs, schedule, events) {
        Ok(run) => {
            if kind == ComparisonKind::Equivalent
                && run.witness.verdicts[0].decision == run.witness.verdicts[1].decision
            {
                if provider_tier == ProviderModelTier::ContractOverApprox {
                    return Ok(external_provider_symbolic_sat(
                        config,
                        provider_tier,
                        tier_used,
                        schedule,
                        bound_cert,
                        events.len() as u128,
                        &format!(
                            "check_equivalent 双侧原生重放均返回 {}（errors_lhs={:?}, errors_rhs={:?}）",
                            run.witness.verdicts[0].decision,
                            run.witness.verdicts[0].errors,
                            run.witness.verdicts[1].errors
                        ),
                    ));
                }
                if provider_tier == ProviderModelTier::UninterpretedCongruence {
                    return Ok(CheckOutcome::Unknown {
                        reason: "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核两侧裁决一致，保守降级为 Unknown".into(),
                    });
                }
                return Err(Error::ReplayMismatch {
                    step: events.len().saturating_sub(1),
                    detail: format!(
                        "check_equivalent 期望两侧裁决不同，实际均为 {}",
                        run.witness.verdicts[0].decision
                    ),
                });
            }
            if provider_tier == ProviderModelTier::ContractOverApprox {
                return Ok(external_provider_symbolic_sat(
                    config,
                    provider_tier,
                    tier_used,
                    schedule,
                    bound_cert,
                    events.len() as u128,
                    "本地原生重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                ));
            }
            Ok(CheckOutcome::Counterexample {
                witness: run.witness,
            })
        }
        Err(Error::ReplayMismatch { detail, .. })
            if provider_tier == ProviderModelTier::ContractOverApprox
                && !is_clock_discipline_mismatch(&detail) =>
        {
            Ok(external_provider_symbolic_sat(
                config,
                provider_tier,
                tier_used,
                schedule,
                bound_cert,
                events.len() as u128,
                &detail,
            ))
        }
        Err(Error::ReplayMismatch { detail, .. })
            if provider_tier == ProviderModelTier::UninterpretedCongruence =>
        {
            Ok(CheckOutcome::Unknown {
                reason: format!(
                    "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核未复现候选模型: {detail}"
                ),
            })
        }
        Err(err) => Err(err),
    }
}

fn tier_level_rank(tier: TierLevel) -> u8 {
    match tier {
        TierLevel::Tier0ZeroHistory => 0,
        TierLevel::Tier1AbstractOver => 1,
        TierLevel::Tier2ExactDecidable => 2,
        TierLevel::Tier3BoundedK(_) => 3,
    }
}

/// 跨全部分支 `RequestEnv` 聚合单策略查询结果。
fn merge_env_proved_scope(current: Option<ProofScope>, next: ProofScope) -> ProofScope {
    match current {
        None => next,
        Some(mut prev) => {
            match (prev.tier_used, next.tier_used) {
                (TierLevel::Tier3BoundedK(k1), TierLevel::Tier3BoundedK(k2)) => {
                    let k = k1.min(k2);
                    prev.tier_used = TierLevel::Tier3BoundedK(k);
                    prev.history_bound = Some(k);
                    prev.max_phys_history = None;
                    if k2 < k1 || prev.bound_certificate.is_none() {
                        prev.bound_certificate = next.bound_certificate;
                    }
                }
                (pt, nt) if tier_level_rank(nt) > tier_level_rank(pt) => {
                    let prev_max_phys = prev.max_phys_history;
                    prev.tier_used = nt;
                    prev.history_bound = next.history_bound;
                    prev.max_phys_history = match nt {
                        TierLevel::Tier3BoundedK(_) | TierLevel::Tier0ZeroHistory => {
                            next.max_phys_history
                        }
                        TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable => {
                            match (prev_max_phys, next.max_phys_history) {
                                (Some(a), Some(b)) => Some(a.min(b)),
                                (a, b) => a.or(b),
                            }
                        }
                    };
                    prev.bound_certificate = next.bound_certificate;
                }
                (pt, nt) if tier_level_rank(nt) == tier_level_rank(pt) => {
                    prev.history_bound = match (prev.history_bound, next.history_bound) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (a, b) => a.or(b),
                    };
                    prev.max_phys_history = match (prev.max_phys_history, next.max_phys_history) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (a, b) => a.or(b),
                    };
                    if prev.bound_certificate.is_none() {
                        prev.bound_certificate = next.bound_certificate;
                    }
                }
                _ => {
                    if matches!(
                        prev.tier_used,
                        TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable
                    ) {
                        prev.max_phys_history = match (prev.max_phys_history, next.max_phys_history)
                        {
                            (Some(a), Some(b)) => Some(a.min(b)),
                            (a, b) => a.or(b),
                        };
                    }
                }
            }
            prev.requested_domain = prev.requested_domain.or(next.requested_domain);
            prev.provider_tier = combine_provider_tiers(prev.provider_tier, next.provider_tier);
            prev.platform_contract
                .require_response_after_allowed_request |= next
                .platform_contract
                .require_response_after_allowed_request;
            prev.platform_contract
                .require_at_most_one_outcome_per_request |= next
                .platform_contract
                .require_at_most_one_outcome_per_request;
            prev.platform_contract.require_unique_request_key |=
                next.platform_contract.require_unique_request_key;
            prev
        }
    }
}

pub async fn check_never_errors_impl(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let polarities = all_leaves_bipolar(bundle.executable_leaves());
    let mut best_scope = None;
    let mut fallback: Option<CheckOutcome> = None;
    for env_bundle in bundle.envs() {
        let q = CustomEnvQuery {
            target_terms: vec![env_bundle.cedar_error_term().clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: None,
            expect_error: true,
            expected_leaves: BTreeMap::new(),
        };
        let (outcome, _) =
            solve_env_custom_query_internal(bundle, env_bundle, &q, &[], &polarities, true, config)
                .await?;
        match outcome {
            CheckOutcome::Proved { scope } => {
                if bundle_env_has_fallible_non_opt_provider(bundle, env_bundle, config)
                    && let Some(err_out) =
                        check_provider_error_reachable(bundle, env_bundle, None, true, config)
                            .await?
                {
                    match err_out {
                        c @ CheckOutcome::Counterexample { .. } => return Ok(c),
                        other => {
                            if fallback.is_none() {
                                fallback = Some(other);
                            }
                            continue;
                        }
                    }
                }
                best_scope = Some(merge_env_proved_scope(best_scope, scope));
            }
            c @ CheckOutcome::Counterexample { .. } => return Ok(c),
            other => {
                if fallback.is_none() {
                    fallback = Some(other);
                }
            }
        }
    }
    if let Some(other) = fallback {
        return Ok(other);
    }
    Ok(CheckOutcome::Proved {
        scope: best_scope.unwrap_or_else(|| {
            make_scope(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
                DeploymentSchedule::ColdStart,
                Some(BoundCertificate::ZeroHistory),
            )
        }),
    })
}

pub async fn check_always_allows_impl(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let polarities = scan_bundle_leaf_polarities(bundle, true);
    let mut best_scope = None;
    let mut fallback: Option<CheckOutcome> = None;
    for env_bundle in bundle.envs() {
        let bad = term_factory::not(env_bundle.decision_term(config.decision_mode).clone());
        let q = CustomEnvQuery {
            target_terms: vec![bad],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Deny),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let (outcome, _) =
            solve_env_custom_query_internal(bundle, env_bundle, &q, &[], &polarities, true, config)
                .await?;
        match outcome {
            CheckOutcome::Proved { scope } => {
                if bundle_env_has_fallible_non_opt_provider(bundle, env_bundle, config)
                    && let Some(err_out) = check_provider_error_reachable(
                        bundle,
                        env_bundle,
                        Some(DecisionKind::Deny),
                        false,
                        config,
                    )
                    .await?
                {
                    match err_out {
                        c @ CheckOutcome::Counterexample { .. } => return Ok(c),
                        other => {
                            if fallback.is_none() {
                                fallback = Some(other);
                            }
                            continue;
                        }
                    }
                }
                best_scope = Some(merge_env_proved_scope(best_scope, scope));
            }
            c @ CheckOutcome::Counterexample { .. } => return Ok(c),
            other => {
                if fallback.is_none() {
                    fallback = Some(other);
                }
            }
        }
    }
    if let Some(other) = fallback {
        return Ok(other);
    }
    Ok(CheckOutcome::Proved {
        scope: best_scope.unwrap_or_else(|| {
            make_scope(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
                DeploymentSchedule::ColdStart,
                Some(BoundCertificate::ZeroHistory),
            )
        }),
    })
}

pub async fn check_always_denies_impl(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let polarities = scan_bundle_leaf_polarities(bundle, false);
    let mut best_scope = None;
    let mut fallback: Option<CheckOutcome> = None;
    for env_bundle in bundle.envs() {
        let bad = env_bundle.decision_term(config.decision_mode).clone();
        let q = CustomEnvQuery {
            target_terms: vec![bad],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let (outcome, _) = solve_env_custom_query_internal(
            bundle,
            env_bundle,
            &q,
            &[],
            &polarities,
            false,
            config,
        )
        .await?;
        match outcome {
            CheckOutcome::Proved { scope } => {
                best_scope = Some(merge_env_proved_scope(best_scope, scope));
            }
            c @ CheckOutcome::Counterexample { .. } => return Ok(c),
            other => {
                if fallback.is_none() {
                    fallback = Some(other);
                }
            }
        }
    }
    if let Some(other) = fallback {
        return Ok(other);
    }
    Ok(CheckOutcome::Proved {
        scope: best_scope.unwrap_or_else(|| {
            make_scope(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
                DeploymentSchedule::ColdStart,
                Some(BoundCertificate::ZeroHistory),
            )
        }),
    })
}

pub async fn check_temporal_satisfiable_impl(
    bundle: &CompiledDogwoodBundle,
    rule_id: &str,
    leaf_id: &str,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let target_policy = bundle
        .lowered()
        .as_cedar()
        .policies()
        .find(|p| AsRef::<str>::as_ref(p.id()) == rule_id)
        .ok_or_else(|| Error::InvalidArgs(format!("策略集中不存在规则 `{rule_id}`")))?;
    if !bundle.executable_leaves().iter().any(|l| l.id == leaf_id) {
        return Err(Error::InvalidArgs(format!(
            "策略集中不存在时序叶 `{leaf_id}`"
        )));
    }

    let scope_policy = synthesize_scope_only_policy(target_policy)?;
    let polarities = BTreeMap::from([(leaf_id.to_string(), LeafPolarity::pos())]);
    let mut best_scope = None;
    let mut fallback: Option<CheckOutcome> = None;

    for env_bundle in bundle.envs() {
        let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() else {
            continue;
        };
        if !rty.contains_key(leaf_id) {
            continue;
        }
        let scope_cp = bundle.compile_policy_in_env(&scope_policy, env_bundle.env())?;
        let scope_pset = scope_cp.into_compiled_policyset();
        let scope_asserts = always_denies_asserts(&scope_pset);
        let slice = scope_asserts.asserts().as_slice();
        if slice.len() == 1 && slice[0] == Term::from(false) {
            best_scope = Some(merge_env_proved_scope(
                best_scope,
                make_scope(
                    config,
                    env_provider_tier(bundle, env_bundle, config),
                    TierLevel::Tier0ZeroHistory,
                    DeploymentSchedule::ColdStart,
                    Some(BoundCertificate::ZeroHistory),
                ),
            ));
            continue;
        }
        let reach_term = slice.last().cloned().unwrap_or_else(|| Term::from(true));
        let leaf_term = term_factory::record_get(
            env_bundle.symenv().request.context.clone(),
            &SmolStr::new(leaf_id),
        );
        let q = CustomEnvQuery {
            target_terms: vec![reach_term, leaf_term],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: None,
            expect_error: false,
            expected_leaves: BTreeMap::from([(leaf_id.to_string(), true)]),
        };
        let (outcome, _) = solve_env_custom_query_internal(
            bundle,
            env_bundle,
            &q,
            &[],
            &polarities,
            false,
            config,
        )
        .await?;
        match outcome {
            CheckOutcome::Proved { scope } => {
                best_scope = Some(merge_env_proved_scope(best_scope, scope));
            }
            c @ CheckOutcome::Counterexample { .. } => return Ok(c),
            other => {
                if fallback.is_none() {
                    fallback = Some(other);
                }
            }
        }
    }

    if let Some(other) = fallback {
        return Ok(other);
    }
    Ok(CheckOutcome::Proved {
        scope: best_scope.unwrap_or_else(|| {
            make_scope(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
                DeploymentSchedule::ColdStart,
                Some(BoundCertificate::ZeroHistory),
            )
        }),
    })
}

/// 构造仅保留原规则 `principal`/`action`/`resource` 作用域的合成 `permit` 策略，
/// 借助 `cedar-policy-symcc` 精确编译 $\mathrm{Reach}_{r,\ell}$ 作用域条件。
fn synthesize_scope_only_policy(policy: &Policy) -> Result<Policy> {
    let core: &CorePolicy = policy.as_ref();
    let p_str = render_scope_constraint("principal", core.principal_constraint().as_inner());
    let a_str = core.action_constraint().to_string();
    let r_str = render_scope_constraint("resource", core.resource_constraint().as_inner());
    let src = format!("permit({p_str}, {a_str}, {r_str});");
    Policy::parse(None, src).map_err(|e| Error::DogwoodFrontend(format!("构造作用域策略失败: {e}")))
}

fn render_scope_constraint(var: &str, c: &PrincipalOrResourceConstraint) -> String {
    match c {
        PrincipalOrResourceConstraint::Any => var.to_string(),
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(u)) => format!("{var} == {u}"),
        PrincipalOrResourceConstraint::In(EntityReference::EUID(u)) => format!("{var} in {u}"),
        PrincipalOrResourceConstraint::Is(ty) => format!("{var} is {ty}"),
        PrincipalOrResourceConstraint::IsIn(ty, EntityReference::EUID(u)) => {
            format!("{var} is {ty} in {u}")
        }
        PrincipalOrResourceConstraint::Eq(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::In(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::Slot(_)) => var.to_string(),
    }
}

#[allow(dead_code)]
fn expr_references_leaf(expr: &Expr, leaf_id: &str) -> bool {
    expr.subexpressions().any(|sub| {
        matches!(
            sub.expr_kind(),
            ExprKind::GetAttr { expr: base, attr }
                if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                    && attr.as_str() == leaf_id
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoder::SymFieldVar;
    use crate::encoder::tier3::Tier3SlotVars;
    use crate::session::PlatformContractConfig;
    use crate::witness::WitnessStatus;
    use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};

    const TEST_SCHEMA: &str = r#"
        namespace Demo {
            entity Agent;
            entity Account;
            action "Call" appliesTo {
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

    fn make_sig(
        id: usize,
        action: &str,
        kind: &str,
        is_decision: bool,
        has_rk: bool,
    ) -> EventSigInfo {
        let mut fields = BTreeMap::new();
        if has_rk {
            fields.insert(vec!["requestId".to_string()], (TemporalSort::String, false));
        }
        fields.insert(vec!["allowed".to_string()], (TemporalSort::Bool, false));
        EventSigInfo {
            id,
            namespace: vec!["Demo".to_string(), "Action".to_string()],
            action: action.to_string(),
            kind: kind.to_string(),
            is_decision,
            fields,
            side_valid: vec![true],
            side_pins: vec![Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: BTreeMap::new(),
            side_field_sorts: BTreeMap::new(),
        }
    }

    #[tokio::test]
    async fn s10_denied_request_blocks_response_under_platform_contract() {
        let mut cfg = AnalysisConfig {
            max_history_k: 3,
            ..AnalysisConfig::default()
        };
        cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("schema parse");
        // `Call::request` has NO permit rules (always denied); `Transfer` only permits after `Call::response`.
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Call"::response{} } };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle compile");

        let outcome = check_always_denies_impl(&bundle, &cfg)
            .await
            .expect("check_always_denies");
        assert!(
            matches!(
                outcome,
                CheckOutcome::Proved {
                    scope: ProofScope {
                        tier_used: TierLevel::Tier3BoundedK(3),
                        ..
                    }
                }
            ),
            "denied Call::request must prevent Call::response under platform contract, got {outcome:?}"
        );
    }

    #[tokio::test]
    async fn s10_static_request_decision_enforces_input_predicate() {
        let mut cfg = AnalysisConfig {
            max_history_k: 3,
            ..AnalysisConfig::default()
        };
        cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
        let events_src = r#"
            decision event <A>::request {
                input: { pin amount: Long = context.input.amount },
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                requestId: String,
            }
            event <A>::response {
                input: { amount: Long },
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                requestId: String,
            }
        "#;
        let svc = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("pinned service schema");
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("schema parse");
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Call", resource is Demo::Account)
            when { context.input.amount <= 10 };
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Call"::response{ input.amount: 50 } } };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle compile");

        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let q = CustomEnvQuery {
            target_terms: vec![transfer_env.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let outcome = solve_env_custom_query(&bundle, transfer_env, &q, &cfg)
            .await
            .expect("solve");
        assert!(
            matches!(outcome, CheckOutcome::Proved { .. }),
            "Call::response(50) cannot follow Call::request permitted only for amount <= 10, got {outcome:?}"
        );
    }

    #[test]
    fn s10_emit_axioms_enforces_same_action_on_error_and_rejects_missing_allowed_or_key() {
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();

        let rk_path = vec!["requestId".to_string()];
        let allowed_path = vec!["allowed".to_string()];
        let mut tracked_fields = BTreeMap::new();
        tracked_fields.insert(rk_path.clone(), TemporalSort::String);
        tracked_fields.insert(allowed_path.clone(), TemporalSort::Bool);

        let universe = EventUniverse {
            signatures: vec![
                make_sig(0, "Read", "request", true, true),
                make_sig(1, "Delete", "error", false, true),
            ],
            tracked_fields,
            current_decision_sigs: vec![0],
            side_partition_keys: vec![Vec::new()],
            side_unlogged_isolation: vec![false],
            enum_entities: BTreeMap::new(),
            side_enum_entities: BTreeMap::new(),
        };

        let make_slot = |sig_id: usize, rk_pres: &str, rk_val: &str| {
            let mut fields = BTreeMap::new();
            fields.insert(
                rk_path.clone(),
                SymFieldVar {
                    sort: TemporalSort::String,
                    pres_var: rk_pres.to_string(),
                    val_var: rk_val.to_string(),
                    ty_var: None,
                },
            );
            fields.insert(
                allowed_path.clone(),
                SymFieldVar {
                    sort: TemporalSort::Bool,
                    pres_var: "true".to_string(),
                    val_var: "true".to_string(),
                    ty_var: None,
                },
            );
            Tier3SlotVars {
                active_var: "true".to_string(),
                ts_var: "0".to_string(),
                event_slot: SymEventSlot {
                    sig_var: format!("sig_{sig_id}"),
                    fixed_sig: Some(sig_id),
                    fields,
                },
            }
        };

        let meta = Tier3EncodedMeta {
            slots: vec![
                make_slot(0, "p0", "\"rk-1\""),
                make_slot(1, "p1", "\"rk-1\""),
            ],
        };

        // (a) `slot_allowed_smt == None` must note unsupported and ignore unrelated logged `allowed` field.
        let mut em_none = SmtEmitter::new(0);
        emit_tier3_platform_contract_axioms(&meta, &universe, None, &cfg, &mut em_none);
        assert!(
            em_none
                .unsupported_reasons
                .iter()
                .any(|r| r.contains("prior request policy decisions not encoded")),
            "expected unsupported note when slot_allowed_smt is None, got {:?}",
            em_none.unsupported_reasons
        );

        // (b) `Delete::error` cannot match `Read::request` even with equal `requestId`.
        let mut em_err = SmtEmitter::new(1);
        let allowed = vec!["false".to_string(), "false".to_string()];
        emit_tier3_platform_contract_axioms(&meta, &universe, Some(&allowed), &cfg, &mut em_err);
        assert!(em_err.unsupported_reasons.is_empty());
        assert!(
            em_err.lines.iter().any(|l| l == "(assert false)"),
            "expected same_action on is_error to refute Read::request -> Delete::error, lines={:?}",
            em_err.lines
        );

        // (c) Slot with absent request-key (`pres_var == "false"`) must note unsupported.
        let meta_absent_rk = Tier3EncodedMeta {
            slots: vec![
                make_slot(0, "false", "\"rk-1\""),
                make_slot(1, "p1", "\"rk-1\""),
            ],
        };
        let mut em_rk = SmtEmitter::new(2);
        emit_tier3_platform_contract_axioms(
            &meta_absent_rk,
            &universe,
            Some(&allowed),
            &cfg,
            &mut em_rk,
        );
        assert!(
            !em_rk.unsupported_reasons.is_empty(),
            "expected unsupported note when request-key pres_var is false"
        );
    }

    #[tokio::test]
    async fn s11_fallible_compiled_rhai_expected_decision_none_no_replay_mismatch() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                            y: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("policy schema");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Div(context.input.d) >= 1 && context.input.y == 1 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle compile");
        let env_b = &bundle.envs()[0];
        assert_eq!(
            env_provider_tier(&bundle, env_b, &cfg),
            ProviderModelTier::ExactKnown
        );

        let y_eq_1_pol = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.y == 1 };"#,
        )
        .expect("parse y==1");
        let y_eq_1 = bundle
            .compile_policy_match_term(&y_eq_1_pol, env_b.env())
            .expect("compile y==1");
        let q = CustomEnvQuery {
            target_terms: vec![y_eq_1],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: None,
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let outcome = solve_env_custom_query(&bundle, env_b, &q, &cfg)
            .await
            .expect("must not fail with ReplayMismatch on d == 0");
        assert!(
            matches!(outcome, CheckOutcome::Counterexample { .. }),
            "expected replayed Counterexample avoiding d == 0, got {outcome:?}"
        );
    }

    #[tokio::test]
    async fn s11_uncompiled_fallible_rhai_blocks_erroring_input_via_cegar() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("policy schema");
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.compile_pure_rhai = false;
        cfg.tier2.provider_cegar_max_rounds = 4;
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Div(context.input.d) >= 1 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle compile");
        let env_b = &bundle.envs()[0];
        let d_eq_0_pol = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.d == 0 };"#,
        )
        .expect("parse d==0");
        let d_eq_0 = bundle
            .compile_policy_match_term(&d_eq_0_pol, env_b.env())
            .expect("compile d==0");
        let q = CustomEnvQuery {
            target_terms: vec![env_b.decision_term(cfg.decision_mode).clone(), d_eq_0],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let outcome = solve_env_custom_query(&bundle, env_b, &q, &cfg)
            .await
            .expect("solve");
        assert!(
            matches!(
                outcome,
                CheckOutcome::Proved {
                    scope: ProofScope {
                        provider_tier: ProviderModelTier::PointRefined,
                        ..
                    }
                }
            ),
            "CEGAR must block failing input d == 0 and prove PointRefined UNSAT, got {outcome:?}"
        );
    }

    #[test]
    fn s15_provider_fields_same_eval_detects_enum_mismatch() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { tag: String } },
                };
            }
        "#;
        let make_decls = |members: &str| {
            ProviderDeclarations::from_json(&format!(
                r#"{{
                    "entityTypes": {{ "Guard::Level": {{ "enum": [{members}] }} }},
                    "availableProviders": {{
                        "Guard::Check": {{
                            "argumentTypes": [{{ "paramType": "string" }}],
                            "outputType": {{
                                "paramType": "record",
                                "fields": {{
                                    "ok": {{ "paramType": "bool" }},
                                    "level": {{ "paramType": "entity", "entityType": "Guard::Level" }}
                                }},
                                "required": ["ok", "level"]
                            }},
                            "implementation": {{ "kind": "rhai", "script": "fn evaluate(s) {{ #{{ ok: true, level: \"LOW\" }} }}" }}
                        }}
                    }}
                }}"#
            ))
            .expect("provider decls")
        };
        let cfg = AnalysisConfig::default();
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let policy_src = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Guard::Check(context.input.tag).ok };
        "#;
        let svc_wide = ServiceSchema::builder()
            .providers(make_decls("\"LOW\", \"HIGH\""))
            .build()
            .expect("wide svc");
        let svc_narrow = ServiceSchema::builder()
            .providers(make_decls("\"LOW\""))
            .build()
            .expect("narrow svc");
        let b_wide =
            CompiledDogwoodBundle::from_source(policy_src, &svc_wide, &pol, &cfg).expect("wide");
        let b_narrow = CompiledDogwoodBundle::from_source(policy_src, &svc_narrow, &pol, &cfg)
            .expect("narrow");
        let pf_wide = b_wide
            .lowered()
            .provider_fields()
            .next()
            .expect("wide provider");
        let pf_narrow = b_narrow
            .lowered()
            .provider_fields()
            .next()
            .expect("narrow provider");

        assert!(provider_fields_same_eval(pf_wide, pf_wide));
        assert!(
            !provider_fields_same_eval(pf_wide, pf_narrow),
            "narrowed enum entity_types must not compare equal"
        );

        let mut renamed = pf_wide.clone();
        renamed
            .entity_type_names
            .insert("Guard::Level".to_string(), "Other::Guard_Level".to_string());
        assert!(
            !provider_fields_same_eval(pf_wide, &renamed),
            "divergent entity_type_names must not compare equal"
        );
    }

    #[tokio::test]
    async fn s19_over_budget_downgrades_to_unknown_under_inexact_provider_tiers() {
        assert!(provider_tier_is_exact(ProviderModelTier::None));
        assert!(provider_tier_is_exact(ProviderModelTier::ExactKnown));
        assert!(!provider_tier_is_exact(
            ProviderModelTier::UninterpretedCongruence
        ));
        assert!(!provider_tier_is_exact(ProviderModelTier::PointRefined));
        assert!(!provider_tier_is_exact(
            ProviderModelTier::ContractOverApprox
        ));

        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Gate": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "bool" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(x) { false }" }
                    }
                }
            }"#,
        )
        .expect("decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("pol");
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.compile_pure_rhai = false;
        cfg.replay_budget.max_replay_events = 5;

        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when {
                Risk::Gate(context.input.amount)
                && temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 50 }
            };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");

        let outcome = check_always_denies_impl(&bundle, &cfg)
            .await
            .expect("check_always_denies");
        assert!(
            matches!(outcome, CheckOutcome::Unknown { .. }),
            "OverBudget under UninterpretedCongruence must downgrade to Unknown, got {outcome:?}"
        );
    }

    #[tokio::test]
    async fn s27_zero_history_with_leaves_returns_unavailable_core() {
        let cfg = AnalysisConfig::default();
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("pol");
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Call"::request{} } };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let amt_pol = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.amount >= 1 };"#,
        )
        .expect("parse");
        let amt_term = bundle
            .compile_policy_match_term(&amt_pol, transfer_env.env())
            .expect("compile");
        let q = CustomEnvQuery {
            target_terms: vec![transfer_env.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let (outcome, core) = solve_env_custom_query_with_core(
            &bundle,
            transfer_env,
            &q,
            &[("dim_amt".to_string(), amt_term)],
            &cfg,
        )
        .await
        .expect("solve");
        assert!(
            matches!(
                outcome,
                CheckOutcome::Proved {
                    scope: ProofScope {
                        tier_used: TierLevel::Tier0ZeroHistory,
                        bound_certificate: Some(BoundCertificate::BoundedFallback {
                            max_history_k: 0
                        }),
                        ..
                    }
                }
            ),
            "expected K=0 Proved with BoundedFallback(0), got {outcome:?}"
        );
        assert!(
            matches!(
                core,
                UnsatCoreStatus::ConfirmedEmpty | UnsatCoreStatus::Assumptions(_)
            ),
            "M4: explicit ZeroHistory query should return K=0 UNSAT core, got {core:?}"
        );
    }

    #[tokio::test]
    async fn p2_env_custom_query_session_reuses_single_process_and_probes_bools() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            x: Long,
                            y: Long,
                        },
                    },
                };
            }
        "#;
        let cfg = AnalysisConfig::default();
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("pol");
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { context.input.x >= 10 && context.input.y >= 10 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let env_b = &bundle.envs()[0];

        let compile_pred = |cond: &str| {
            let p = Policy::parse(
                None,
                format!(
                    r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when {{ {cond} }};"#
                ),
            )
            .expect("parse pred");
            bundle
                .compile_policy_match_term(&p, env_b.env())
                .expect("compile pred")
        };

        let x_ge_10 = compile_pred("context.input.x >= 10");
        let x_lt_10 = compile_pred("context.input.x < 10");
        let y_ge_10 = compile_pred("context.input.y >= 10");
        let y_lt_10 = compile_pred("context.input.y < 10");
        let x_eq_42 = compile_pred("context.input.x == 42");
        let registered = vec![
            x_ge_10,
            x_lt_10.clone(),
            y_ge_10.clone(),
            y_lt_10,
            x_eq_42.clone(),
        ];

        let mut session = EnvCustomQuerySession::new(&bundle, env_b, &registered, &cfg)
            .await
            .expect("session init");
        assert_eq!(session.registered_len(), 5);
        assert_eq!(session.tier_certificate().tier, TierLevel::Tier0ZeroHistory);

        let allow = env_b.decision_term(cfg.decision_mode).clone();
        let base_q = CustomEnvQuery {
            target_terms: vec![allow.clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };

        // Probe 1: UNSAT (`Allow && x < 10`), caches core `{allow, x_lt_10}`.
        let out1 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            env_b,
            &base_q,
            &[("dim_x".to_string(), x_lt_10.clone())],
            false,
            &cfg,
        )
        .await
        .expect("probe 1");
        assert!(matches!(out1.outcome, CheckOutcome::Proved { .. }));
        assert_eq!(
            out1.core_status,
            UnsatCoreStatus::Assumptions(vec!["dim_x".to_string()])
        );
        assert!(out1.probed_bools.is_empty());

        // Probe 2: subsumed UNSAT (`Allow && x < 10 && y >= 10`), served from ScopedCoreCache.
        let out2 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            env_b,
            &base_q,
            &[
                ("dim_x".to_string(), x_lt_10),
                ("dim_y".to_string(), y_ge_10.clone()),
            ],
            false,
            &cfg,
        )
        .await
        .expect("probe 2");
        assert!(matches!(out2.outcome, CheckOutcome::Proved { .. }));
        assert_eq!(
            out2.core_status,
            UnsatCoreStatus::Assumptions(vec!["dim_x".to_string()])
        );
        assert!(
            session.metrics().core_cache_hits >= 1,
            "expected zero-SMT core cache hit, metrics={:?}",
            session.metrics()
        );

        // Probe 3: SAT (`Allow && x == 42`) with `probe_registered_bools = true`.
        let sat_q = CustomEnvQuery {
            target_terms: vec![allow, x_eq_42],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out3 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            env_b,
            &sat_q,
            &[],
            true,
            &cfg,
        )
        .await
        .expect("probe 3");
        assert!(matches!(out3.outcome, CheckOutcome::Counterexample { .. }));
        assert_eq!(
            out3.probed_bools,
            vec![Some(true), Some(false), Some(true), Some(false), Some(true)]
        );

        // Probe 4: another SAT (`Allow && y >= 10`) reusing the exact same child process.
        let out4 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            env_b,
            &base_q,
            &[("dim_y".to_string(), y_ge_10)],
            true,
            &cfg,
        )
        .await
        .expect("probe 4");
        assert!(matches!(out4.outcome, CheckOutcome::Counterexample { .. }));
        assert_eq!(out4.probed_bools.first().copied(), Some(Some(true)));
        assert_eq!(out4.probed_bools.get(2).copied(), Some(Some(true)));

        assert_eq!(
            session.metrics().process_spawns,
            1,
            "expected single persistent cvc5 process spawn across all probes, metrics={:?}",
            session.metrics()
        );
        session.shutdown().await;
    }

    #[tokio::test]
    async fn m_new_1_session_mixed_compiled_and_uncompiled_expect_error_no_false_proved() {
        use cedar_policy::Policy;
        use dogwood_language::ProviderDeclarations;

        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            x: Long,
                            y: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(x) { 100 / x }" }
                    },
                    "Risk::Throw": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(y) { if y == 5 { throw \"boom\"; } else { 1 } }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("policy schema");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Div(context.input.x) >= 1 && Risk::Throw(context.input.y) >= 1 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle compile");
        let env_b = &bundle.envs()[0];
        assert_eq!(
            env_provider_tier(&bundle, env_b, &cfg),
            ProviderModelTier::UninterpretedCongruence
        );

        let x_eq_1_pol = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.x == 1 };"#,
        )
        .expect("parse x==1");
        let y_eq_5_pol = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.y == 5 };"#,
        )
        .expect("parse y==5");
        let x_eq_1 = bundle
            .compile_policy_match_term(&x_eq_1_pol, env_b.env())
            .expect("compile x==1");
        let y_eq_5 = bundle
            .compile_policy_match_term(&y_eq_5_pol, env_b.env())
            .expect("compile y==5");

        let mut session =
            EnvCustomQuerySession::new(&bundle, env_b, &[x_eq_1.clone(), y_eq_5.clone()], &cfg)
                .await
                .expect("session init");

        // Probe 1 (`expect_error: false`): learns global lemma `(=> sess_prov_ok (not (= y 5)))`
        // after replay throws on `(x = 1, y = 5)`.
        let no_err_q = CustomEnvQuery {
            target_terms: vec![x_eq_1.clone(), y_eq_5.clone()],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out1 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            env_b,
            &no_err_q,
            &[
                ("ax_x".to_string(), x_eq_1.clone()),
                ("ax_y".to_string(), y_eq_5.clone()),
            ],
            false,
            &cfg,
        )
        .await
        .expect("probe 1");
        assert!(
            matches!(out1.outcome, CheckOutcome::Proved { .. }),
            "probe 1 should refute Allow on throwing (x=1, y=5), got {:?}",
            out1.outcome
        );

        // Probe 2 (`expect_error: true`): omits `sess_prov_ok`; must NOT get false Proved
        // or hit a poisoned ScopedCoreCache entry on `(x = 1, y = 5)`.
        let err_q = CustomEnvQuery {
            target_terms: vec![x_eq_1.clone(), y_eq_5.clone()],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: None,
            expect_error: true,
            expected_leaves: BTreeMap::new(),
        };
        let out2 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            env_b,
            &err_q,
            &[("ax_x".to_string(), x_eq_1), ("ax_y".to_string(), y_eq_5)],
            false,
            &cfg,
        )
        .await
        .expect("probe 2");
        assert!(
            !matches!(out2.outcome, CheckOutcome::Proved { .. }),
            "probe 2 (`expect_error: true`) must NOT return false Proved on throwing (x=1, y=5), got {:?}",
            out2.outcome
        );
        session.shutdown().await;
    }

    #[tokio::test]
    async fn c1_terminal_side_event_ok_optional_vs_required_and_disjoint_sort_conflict() {
        let assert_eq = dual_effective_relation_assert(
            ComparisonKind::Implies,
            "l",
            "r",
            &[],
            Some(("ev0", "ev1")),
        );
        assert_eq!(assert_eq, "(and (and l ev0) (not (and r ev1)))");

        let svc = ServiceSchema::defaults();
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let lhs_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { note?: String } },
                };
            }
            "#,
        )
        .expect("lhs schema");
        let rhs_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { note: String } },
                };
            }
            "#,
        )
        .expect("rhs schema");
        let cfg = AnalysisConfig {
            domain: QueryDomain::SubmitDomain,
            ..AnalysisConfig::default()
        };
        let lhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &lhs_schema, &cfg)
            .expect("lhs compile");
        let rhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &rhs_schema, &cfg)
            .expect("rhs compile");
        let rep = compare_bundles(
            &lhs,
            &rhs,
            ComparisonKind::Equivalent,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("compare Equivalent");
        assert!(
            !rep.passed,
            "optional vs required note must not be proved equivalent"
        );
        match &rep.env_outcomes[0].outcome {
            CheckOutcome::Counterexample { witness } => {
                assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
                assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
                assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
            }
            other => panic!("expected VerifiedReplay (Allow, Deny) counterexample, got {other:?}"),
        }

        let long_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { x: Long } },
                };
            }
            "#,
        )
        .expect("long schema");
        let str_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { x: String } },
                };
            }
            "#,
        )
        .expect("str schema");
        let b_long = CompiledDogwoodBundle::from_source(pol_src, &svc, &long_schema, &cfg)
            .expect("long compile");
        let b_str = CompiledDogwoodBundle::from_source(pol_src, &svc, &str_schema, &cfg)
            .expect("str compile");
        let disj = compare_bundles(
            &b_long,
            &b_str,
            ComparisonKind::Disjoint,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("Disjoint must not raise ReplayMismatch");
        // Under P0-12, `SubmitDomain` is narrowed to `TypedImageDomain`, so `ComparisonReport`
        // reports `passed == false, inconclusive == true` even when the underlying `TypedImageDomain`
        // outcome is `Proved` (no `ReplayMismatch`).
        assert!(
            !disj.passed && disj.inconclusive,
            "SubmitDomain narrowing must mark report inconclusive: {disj:?}"
        );
        assert!(
            matches!(
                &disj.env_outcomes[0].outcome,
                CheckOutcome::Proved { scope } if scope.requested_domain == Some(QueryDomain::SubmitDomain)
            ),
            "incompatible required x: Long vs x: String must prove Disjoint in narrowed scope, got {:?}",
            disj.env_outcomes[0].outcome
        );
    }

    #[tokio::test]
    async fn c5_platform_contract_unpinned_input_and_asymmetric_scope_pin() {
        let mut cfg = AnalysisConfig {
            max_history_k: 3,
            ..AnalysisConfig::default()
        };
        cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("schema parse");
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Call", resource is Demo::Account)
            when { context.input.amount <= 10 };
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Call"::response{ input.amount: 50 } } };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle compile");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let q = CustomEnvQuery {
            target_terms: vec![transfer_env.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let outcome = solve_env_custom_query(&bundle, transfer_env, &q, &cfg)
            .await
            .expect("solve unpinned input");
        assert!(
            matches!(
                outcome,
                CheckOutcome::Counterexample { ref witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "unpinned input.amount under ServiceSchema::defaults() must yield VerifiedReplay counterexample, got {outcome:?}"
        );

        let asym_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity User = {
                    is_admin: Bool,
                    delegate: User,
                };
                entity Account;
                action "Call" appliesTo { principal: [User], resource: [Account] };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
            "#,
        )
        .expect("asym schema");
        let asym_events = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal.delegate,
                callerResource: resourceType(A),
                requestId: String,
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                requestId: String,
            }
        "#;
        let asym_svc = ServiceSchema::builder()
            .event_schema_str(asym_events)
            .build()
            .expect("asym svc");
        let mut asym_cfg = AnalysisConfig {
            max_history_k: 2,
            ..AnalysisConfig::default()
        };
        asym_cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
        let asym_bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::User, action == Demo::Action::"Call", resource is Demo::Account)
            when { principal.is_admin && principal != Demo::User::"intern1" };
            permit(principal is Demo::User, action == Demo::Action::"Transfer", resource is Demo::Account)
            when {
                temporal {
                    formerly within 10m Demo::Action::"Call"::response{}
                    && formerly within 10m Demo::Action::"Call"::request{ callerPrincipal: Demo::User::"intern1" }
                }
            };
            "#,
            &asym_svc,
            &asym_schema,
            &asym_cfg,
        )
        .expect("asym bundle");
        let asym_transfer = asym_bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let asym_q = CustomEnvQuery {
            target_terms: vec![asym_transfer.decision_term(asym_cfg.decision_mode).clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let asym_out = solve_env_custom_query(&asym_bundle, asym_transfer, &asym_q, &asym_cfg)
            .await
            .expect("solve asymmetric pin");
        assert!(
            matches!(
                asym_out,
                CheckOutcome::Counterexample { ref witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "asymmetric callerPrincipal = principal.delegate must not falsely prove unreachable, got {asym_out:?}"
        );
    }

    #[test]
    fn c6_pointwise_provider_cache_rejects_unicode_above_2ffff() {
        let cedar = DecodedCedarState {
            principal: ("Demo::Agent".to_string(), "a".to_string()),
            resource: ("Demo::Account".to_string(), "r".to_string()),
            request_context: BTreeMap::from([
                (
                    "bad".to_string(),
                    Value::String("prefix\u{30000}".to_string()),
                ),
                (
                    "ok".to_string(),
                    Value::String("plane2\u{2ffff}".to_string()),
                ),
            ]),
            entities: BTreeMap::new(),
        };
        assert_eq!(
            eval_provider_arg_concrete_smt(&ProviderArg::String("\u{30000}".to_string()), &cedar),
            None
        );
        assert!(
            eval_provider_arg_concrete_smt(&ProviderArg::String("\u{2ffff}".to_string()), &cedar)
                .is_some()
        );
        assert_eq!(
            eval_provider_arg_concrete_smt(
                &ProviderArg::Field(vec!["context".to_string(), "bad".to_string()]),
                &cedar,
            ),
            None
        );
        assert!(
            eval_provider_arg_concrete_smt(
                &ProviderArg::Field(vec!["context".to_string(), "ok".to_string()]),
                &cedar,
            )
            .is_some()
        );
        assert_eq!(
            json_provider_out_to_smt(&serde_json::json!("\u{30000}"), &TermType::String),
            None
        );
        assert!(json_provider_out_to_smt(&serde_json::json!("safe"), &TermType::String).is_some());
    }

    #[tokio::test]
    async fn c9_live_update_partition_keys_changed_returns_unknown_not_proved() {
        let pol_schema = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("schema");
        let old_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    pin actor: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("old svc");
        let new_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    pin actor: principalType(A) = principal,
                    pin target: resourceType(A) = resource,
                }
                "#,
            )
            .build()
            .expect("new svc");
        let cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let rhs_old =
            CompiledDogwoodBundle::from_source(pol_src, &old_svc, &pol_schema, &cfg).expect("old");
        let lhs_new =
            CompiledDogwoodBundle::from_source(pol_src, &new_svc, &pol_schema, &cfg).expect("new");
        let rep = compare_bundles(
            &lhs_new,
            &rhs_old,
            ComparisonKind::Equivalent,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &cfg,
        )
        .await
        .expect("compare LiveUpdate");
        assert!(!rep.passed, "PartitionKeysChanged must not pass as Proved");
        assert!(rep.env_outcomes.iter().all(|e| matches!(
            &e.outcome,
            CheckOutcome::Unknown { reason } if reason.contains("PartitionKeysChanged")
        )));
    }

    #[tokio::test]
    async fn m4_zero_history_session_reuses_incremental_process_and_isolates_k0_core() {
        let cfg = AnalysisConfig::default();
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("pol");
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Call"::request{} } };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let p_pos = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.amount >= 1 };"#,
        )
        .expect("p_pos");
        let p_big = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.amount >= 10 };"#,
        )
        .expect("p_big");
        let t_pos = bundle
            .compile_policy_match_term(&p_pos, transfer_env.env())
            .expect("t_pos");
        let t_big = bundle
            .compile_policy_match_term(&p_big, transfer_env.env())
            .expect("t_big");

        let mut session = EnvCustomQuerySession::new(
            &bundle,
            transfer_env,
            &[t_pos.clone(), t_big.clone()],
            &cfg,
        )
        .await
        .expect("session");
        let zero_q = CustomEnvQuery {
            target_terms: vec![transfer_env.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out1 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            transfer_env,
            &zero_q,
            &[("dim_pos".to_string(), t_pos.clone())],
            false,
            &cfg,
        )
        .await
        .expect("probe 1");
        assert!(matches!(
            out1.outcome,
            CheckOutcome::Proved {
                scope: ProofScope {
                    tier_used: TierLevel::Tier0ZeroHistory,
                    bound_certificate: Some(BoundCertificate::BoundedFallback { max_history_k: 0 }),
                    ..
                }
            }
        ));
        assert!(matches!(
            out1.core_status,
            UnsatCoreStatus::ConfirmedEmpty | UnsatCoreStatus::Assumptions(_)
        ));
        assert_eq!(session.metrics().process_spawns, 1);

        let out2 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            transfer_env,
            &zero_q,
            &[
                ("dim_pos".to_string(), t_pos.clone()),
                ("dim_big".to_string(), t_big),
            ],
            false,
            &cfg,
        )
        .await
        .expect("probe 2");
        assert!(matches!(out2.outcome, CheckOutcome::Proved { .. }));
        assert!(
            session.metrics().core_cache_hits >= 1,
            "second ZeroHistory probe should hit BoundedK(0) core cache"
        );
        assert_eq!(session.metrics().process_spawns, 1);

        // Isolation: OverApproxTier1 (`Unbounded`) on the SAME session must NOT reuse the K=0 core.
        let t1_q = CustomEnvQuery {
            target_terms: vec![transfer_env.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::OverApproxTier1,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out_t1 = solve_env_custom_query_with_session(
            &mut session,
            &bundle,
            transfer_env,
            &t1_q,
            &[("dim_pos".to_string(), t_pos)],
            false,
            &cfg,
        )
        .await
        .expect("tier1 probe");
        assert!(
            matches!(out_t1.outcome, CheckOutcome::Unknown { .. }),
            "BoundedK(0) core must never leak into OverApproxTier1, got {:?}",
            out_t1.outcome
        );
        session.shutdown().await;
    }

    #[tokio::test]
    async fn m9_session_matches_config_and_concrete_probed_bools() {
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Tag": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(x) { if x == 999999 { throw \"boom\"; } else { 42 } }" }
                    }
                }
            }"#,
        )
        .expect("decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("pol");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { context.input.amount == 1 && Risk::Tag(context.input.amount) >= 0 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let env_b = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let pf_id = bundle
            .lowered()
            .provider_fields()
            .next()
            .expect("provider field")
            .id
            .clone();
        let p42 = Policy::parse(
            None,
            format!(
                r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when {{ context.providers["{pf_id}"] == 42 }};"#
            ),
        )
        .expect("p42");
        let p99 = Policy::parse(
            None,
            format!(
                r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when {{ context.providers["{pf_id}"] == 99 }};"#
            ),
        )
        .expect("p99");
        let t42 = bundle
            .compile_policy_match_term(&p42, env_b.env())
            .expect("t42");
        let t99 = bundle
            .compile_policy_match_term(&p99, env_b.env())
            .expect("t99");

        let mut session = EnvCustomQuerySession::new(&bundle, env_b, &[t42, t99], &cfg)
            .await
            .expect("session");
        assert!(session.matches_config(&cfg));

        let mut diff_timeout = cfg.clone();
        diff_timeout.solver_timeout_ms += 1_000;
        assert!(!session.matches_config(&diff_timeout));

        let mut diff_path = cfg.clone();
        diff_path.cvc5_path = Some(PathBuf::from("/nonexistent/cvc5"));
        assert!(!session.matches_config(&diff_path));

        let mut diff_widen = cfg.clone();
        diff_widen.tier2.lazy_slot_widening = !cfg.tier2.lazy_slot_widening;
        assert!(!session.matches_config(&diff_widen));

        let mut diff_rounds = cfg.clone();
        diff_rounds.tier2.provider_cegar_max_rounds += 1;
        assert!(!session.matches_config(&diff_rounds));

        let mut diff_mon = cfg.clone();
        diff_mon.tier2.enable_clock_monitor = !cfg.tier2.enable_clock_monitor;
        assert!(!session.matches_config(&diff_mon));

        let q = CustomEnvQuery {
            target_terms: vec![env_b.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::ZeroHistory,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out =
            solve_env_custom_query_with_session(&mut session, &bundle, env_b, &q, &[], true, &cfg)
                .await
                .expect("probe");
        assert!(matches!(out.outcome, CheckOutcome::Counterexample { .. }));
        assert_eq!(out.probed_bools, vec![Some(true), Some(false)]);
        session.shutdown().await;
    }

    #[tokio::test]
    async fn r2_item1_common_type_alias_and_rhs_dual_witness_decoding() {
        let svc = ServiceSchema::defaults();
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let cfg = AnalysisConfig {
            domain: QueryDomain::SubmitDomain,
            ..AnalysisConfig::default()
        };

        // 1. Common-type alias `type Alias = Long` vs `type Alias = String` on `context.input.extra?: Alias`.
        let alias_long = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                type Alias = Long;
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { extra?: Alias } },
                };
            }
            "#,
        )
        .expect("alias long schema");
        let alias_str = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                type Alias = String;
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { extra?: Alias } },
                };
            }
            "#,
        )
        .expect("alias str schema");
        let b_al =
            CompiledDogwoodBundle::from_source(pol_src, &svc, &alias_long, &cfg).expect("al");
        let b_as = CompiledDogwoodBundle::from_source(pol_src, &svc, &alias_str, &cfg).expect("as");
        let alias_u = build_universe_for_config(&[&b_al, &b_as], b_al.envs()[0].env(), &cfg);
        let sig = &alias_u.signatures[alias_u.current_decision_sigs[0]];
        let extra_path = vec!["input".to_string(), "extra".to_string()];
        assert!(dynamic_field_differs_between_bundles(
            &b_al,
            &b_as,
            sig,
            &extra_path,
            false
        ));
        assert!(dual_decision_event_conformance_differs(
            Some(&b_al),
            Some(&b_as),
            &alias_u
        ));

        // 2. `lhs` requires `context.input.note: String` while `rhs` has closed `context.input: {}`.
        //    Decoding `rhs_plan` avoids inserting `lhs`-only `note` into a witness where `rhs` allows.
        let lhs_req = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { note: String } },
                };
            }
            "#,
        )
        .expect("lhs req schema");
        let rhs_empty = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: {} },
                };
            }
            "#,
        )
        .expect("rhs empty schema");
        let b_lhs = CompiledDogwoodBundle::from_source(pol_src, &svc, &lhs_req, &cfg).expect("lhs");
        let b_rhs =
            CompiledDogwoodBundle::from_source(pol_src, &svc, &rhs_empty, &cfg).expect("rhs");
        let rep = compare_bundles(
            &b_lhs,
            &b_rhs,
            ComparisonKind::Equivalent,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("dual comparison must not fail with ReplayMismatch");
        assert!(!rep.passed);
        if let CheckOutcome::Counterexample { witness } = &rep.env_outcomes[0].outcome {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_ne!(witness.verdicts[0].decision, witness.verdicts[1].decision);
        }
    }

    #[tokio::test]
    async fn r2_item2_namespace_entity_disjoint_and_one_sided_shared_pin() {
        // 1. Namespace-first entity lookup prevents unsound fast Disjoint when rhs adds `Sub::Role`
        //    alongside `Demo::Sub::Role` (matching `conformance::resolve_entity_type` order).
        let role_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                pin role: Sub::Role = context.role,
            }
        "#;
        let role_svc = ServiceSchema::builder()
            .event_schema_str(role_events)
            .build()
            .expect("role svc");
        let lhs_role = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo::Sub {
                entity Role;
            }
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { role: Demo::Sub::Role },
                };
            }
            "#,
        )
        .expect("lhs role schema");
        let rhs_role = PolicySchema::from_cedarschema_str(
            r#"
            namespace Sub {
                entity Role;
            }
            namespace Demo::Sub {
                entity Role;
            }
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { role: Demo::Sub::Role },
                };
            }
            "#,
        )
        .expect("rhs role schema");
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let cfg = AnalysisConfig::default();
        let bl = CompiledDogwoodBundle::from_source(pol_src, &role_svc, &lhs_role, &cfg)
            .expect("lhs role bundle");
        let br = CompiledDogwoodBundle::from_source(pol_src, &role_svc, &rhs_role, &cfg)
            .expect("rhs role bundle");
        let role_u = build_universe_for_config(&[&bl, &br], bl.envs()[0].env(), &cfg);
        assert!(
            !all_decision_sigs_mutually_exclusive(
                &role_u,
                MirrorMode::Strict,
                Some(&bl),
                Some(&br)
            ),
            "Demo::Role vs Demo::Role (+ unrelated root Role) must NOT be treated as disjoint"
        );

        // 2. Shared symmetric pin `pin x: Long = context.x` missing on lhs (`context: {}`) and present on rhs.
        let pin_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                pin x: Long = context.x,
            }
        "#;
        let pin_svc = ServiceSchema::builder()
            .event_schema_str(pin_events)
            .build()
            .expect("pin svc");
        let no_x = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {},
                };
            }
            "#,
        )
        .expect("no_x schema");
        let with_x = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { x: Long },
                };
            }
            "#,
        )
        .expect("with_x schema");
        for domain in [QueryDomain::TypedImageDomain, QueryDomain::SubmitDomain] {
            let dcfg = AnalysisConfig {
                domain,
                ..AnalysisConfig::default()
            };
            let b0 =
                CompiledDogwoodBundle::from_source(pol_src, &pin_svc, &no_x, &dcfg).expect("b0");
            let b1 =
                CompiledDogwoodBundle::from_source(pol_src, &pin_svc, &with_x, &dcfg).expect("b1");
            let u = build_universe_for_config(&[&b0, &b1], b0.envs()[0].env(), &dcfg);
            assert!(
                dual_decision_event_conformance_differs(Some(&b0), Some(&b1), &u),
                "one-sided shared pin target must trigger conformance diff under {domain:?}"
            );
            let rep = compare_bundles(
                &b0,
                &b1,
                ComparisonKind::Equivalent,
                DeploymentSchedule::ColdStart,
                &dcfg,
            )
            .await
            .expect("compare Equivalent must not error");
            assert!(
                !rep.passed,
                "one-sided shared pin target must not return false Proved under {domain:?}"
            );
        }
    }

    #[tokio::test]
    async fn r2_item6_cross_timepoint_mutable_entity_attr_under_platform_contract() {
        let mut cfg = AnalysisConfig {
            max_history_k: 3,
            ..AnalysisConfig::default()
        };
        cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
        let schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Demo {
                entity Agent = {
                    is_active: Bool,
                };
                entity Account;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                };
            }
            "#,
        )
        .expect("schema");
        let svc = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Call", resource is Demo::Account)
            when { principal == Demo::Agent::"alice" && principal.is_active };
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { principal == Demo::Agent::"alice" && !principal.is_active && temporal { formerly within 10m Demo::Action::"Call"::response{} } };
            "#,
            &svc,
            &schema,
            &cfg,
        )
        .expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let q = CustomEnvQuery {
            target_terms: vec![transfer_env.decision_term(cfg.decision_mode).clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out = solve_env_custom_query(&bundle, transfer_env, &q, &cfg)
            .await
            .expect("solve");
        assert!(
            matches!(
                out,
                CheckOutcome::Counterexample { ref witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "mutable principal.is_active flipping true -> false across timepoints must yield VerifiedReplay counterexample, got {out:?}"
        );
    }

    #[test]
    fn r2_item6_non_provider_pre_cedar_errors_do_not_poison_pointwise_cache() {
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Tag": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(x) { if x == 7 { throw \"boom\"; } else { x } }" }
                    }
                }
            }"#,
        )
        .expect("decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("pol");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Risk::Tag(context.input.amount) > 0 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let pf = bundle
            .lowered()
            .provider_fields()
            .next()
            .expect("provider field");
        let binding = ProviderCallBinding {
            side_idx: 0,
            provider_id: pf.id.clone(),
            identity: "Risk::Tag".to_string(),
            compiled: false,
            out_err_smt: None,
            out_is_optional: false,
            pointwise_args_supported: true,
            pointwise_arg_smts: vec!["arg0".to_string()],
            pointwise_out_smt: Some("out0".to_string()),
            out_ty: Term::from(0i64).type_of(),
        };
        let cedar = DecodedCedarState {
            principal: ("Demo::Agent".to_string(), "a".to_string()),
            resource: ("Demo::Account".to_string(), "r".to_string()),
            request_context: BTreeMap::from([(
                "input".to_string(),
                Value::Object(BTreeMap::from([("amount".to_string(), Value::Int(7))])),
            )]),
            entities: BTreeMap::new(),
        };
        let empty_obs = BTreeMap::new();
        let mut cache = PointwiseProviderCache::new(8);
        let mut error_blocks = Vec::new();

        for non_prov_err in [
            "entity conformance: cycle in entity hierarchy",
            "nonconforming request: missing required attribute",
            "decision event has no principal in scope",
            "temporal evaluation: engine error",
            "provider `Other::Unrelated(1)`: script error calling `evaluate`: oops",
        ] {
            let errs = vec![non_prov_err.to_string()];
            assert!(
                !record_pointwise_observations(
                    &bundle,
                    std::slice::from_ref(&binding),
                    &cedar,
                    &empty_obs,
                    false,
                    true,
                    &errs,
                    true,
                    &mut cache,
                    &mut error_blocks,
                ),
                "non-matching error `{non_prov_err}` must not poison pointwise cache"
            );
        }
        assert!(cache.observations().is_empty());
        assert!(error_blocks.is_empty());

        let key = pf.invocation.key();
        let real_err = vec![format!(
            "provider `{key}`: script error calling `evaluate`: boom"
        )];
        assert!(record_pointwise_observations(
            &bundle,
            std::slice::from_ref(&binding),
            &cedar,
            &empty_obs,
            false,
            true,
            &real_err,
            true,
            &mut cache,
            &mut error_blocks,
        ));
        assert_eq!(cache.observations().len(), 1);
        assert_eq!(cache.observations()[0].result, PointwiseResult::Error);
    }

    #[tokio::test]
    async fn r2_item8_live_update_lhs_partitioned_rhs_global_config_global() {
        let pol_schema = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("schema");
        let old_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("old svc");
        let new_svc = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    pin actor: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("new svc");
        let part_cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let pol_src = r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);"#;
        let rhs_old = CompiledDogwoodBundle::from_source(pol_src, &old_svc, &pol_schema, &part_cfg)
            .expect("rhs old");
        let lhs_new = CompiledDogwoodBundle::from_source(pol_src, &new_svc, &pol_schema, &part_cfg)
            .expect("lhs new");
        assert_eq!(rhs_old.engine_mode(), EngineMode::Global);
        assert_eq!(lhs_new.engine_mode(), EngineMode::Partitioned);

        let global_cfg = AnalysisConfig::default();
        let rep = compare_bundles(
            &lhs_new,
            &rhs_old,
            ComparisonKind::Equivalent,
            DeploymentSchedule::LiveUpdate { switch_at: 0 },
            &global_cfg,
        )
        .await
        .expect("compare LiveUpdate");
        assert!(!rep.passed);
        assert!(rep.env_outcomes.iter().all(|e| matches!(
            &e.outcome,
            CheckOutcome::Unknown { reason } if reason.contains("PartitionKeysChanged")
        )));
    }

    #[test]
    fn r2_item13_compute_probed_bools_prefers_concrete_env_under_tier_none() {
        let svc = ServiceSchema::defaults();
        let pol = PolicySchema::from_cedarschema_str(TEST_SCHEMA).expect("pol");
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { context.input.amount >= 0 };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("bundle");
        let env_b = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let p_gt10 = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.amount > 10 };"#,
        )
        .expect("p_gt10");
        let p_eq1 = Policy::parse(
            None,
            r#"permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account) when { context.input.amount == 1 };"#,
        )
        .expect("p_eq1");
        let t_gt10 = bundle
            .compile_policy_match_term(&p_gt10, env_b.env())
            .expect("t_gt10");
        let t_eq1 = bundle
            .compile_policy_match_term(&p_eq1, env_b.env())
            .expect("t_eq1");

        let ev = dogwood_language::Event::builder_for(&["Demo", "Action"], "Transfer", "request")
            .timestamp(0)
            .principal_for("Demo::Agent", "a")
            .resource_for("Demo::Account", "r")
            .request_context_field(
                "input",
                Value::Object(BTreeMap::from([("amount".to_string(), Value::Int(1))])),
            )
            .logged_field(
                "input",
                Value::Object(BTreeMap::from([("amount".to_string(), Value::Int(1))])),
            )
            .build();
        let empty = BTreeMap::new();
        let spec = ReplaySideSpec {
            label: "policy",
            lowered: bundle.lowered(),
            engine_mode: bundle.engine_mode(),
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: &empty,
        };
        let run = ReplayVerifier::new(cfg)
            .verify_sides(&[spec], DeploymentSchedule::ColdStart, &[ev])
            .expect("replay");
        let concrete_env = run
            .last_cedar_envs
            .into_iter()
            .next()
            .flatten()
            .expect("captured concrete env");

        // Stale SMT map disagrees with the replayed concrete_env (`amount == 1`).
        let stale_map = BTreeMap::from([
            ("p0".to_string(), "true".to_string()),
            ("p1".to_string(), "false".to_string()),
            ("p2".to_string(), "true".to_string()),
        ]);
        let lits = vec![
            RegisteredBoolLit::Smt("p0".to_string()),
            RegisteredBoolLit::Smt("p1".to_string()),
            RegisteredBoolLit::Smt("p2".to_string()),
        ];
        // Concrete env overrides p0 (false) and p1 (true); missing probe p2 falls back to SMT map (true).
        let probed = compute_probed_bools(
            ProviderModelTier::None,
            &[t_gt10, t_eq1],
            &lits,
            &stale_map,
            Some(&concrete_env),
            &bundle,
            env_b,
            false,
        );
        assert_eq!(probed, vec![Some(false), Some(true), Some(true)]);
    }

    #[tokio::test]
    async fn r3_finding1_entity_hierarchy_and_non_scope_enum_diff_no_false_proved_or_replay_mismatch()
     {
        let cfg = AnalysisConfig::default();
        let svc = ServiceSchema::defaults();
        let lhs_hier = PolicySchema::from_cedarschema_str(
            r#"
            namespace H {
                entity Group;
                entity User in [Group];
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc] };
            }
            "#,
        )
        .expect("lhs hier schema");
        let rhs_hier = PolicySchema::from_cedarschema_str(
            r#"
            namespace H {
                entity Group;
                entity User;
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc] };
            }
            "#,
        )
        .expect("rhs hier schema");
        let pol_in = r#"
            permit(principal, action == H::Action::"Read", resource)
            when { principal in H::Group::"g1" };
        "#;
        let pol_all = r#"permit(principal, action == H::Action::"Read", resource);"#;
        let b_lhs_in =
            CompiledDogwoodBundle::from_source(pol_in, &svc, &lhs_hier, &cfg).expect("lhs in");
        let b_rhs_all =
            CompiledDogwoodBundle::from_source(pol_all, &svc, &rhs_hier, &cfg).expect("rhs all");
        let disj = compare_bundles(
            &b_lhs_in,
            &b_rhs_all,
            ComparisonKind::Disjoint,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("Disjoint with differing entity hierarchy must not fail with ReplayMismatch");
        assert!(!disj.passed);
        assert!(matches!(
            disj.env_outcomes[0].outcome,
            CheckOutcome::Unknown { .. }
        ));

        let b_lhs_all =
            CompiledDogwoodBundle::from_source(pol_all, &svc, &lhs_hier, &cfg).expect("lhs all");
        let eq_hier = compare_bundles(
            &b_lhs_all,
            &b_rhs_all,
            ComparisonKind::Equivalent,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("Equivalent with differing entity hierarchy");
        assert!(
            !eq_hier.passed
                && !matches!(eq_hier.env_outcomes[0].outcome, CheckOutcome::Proved { .. }),
            "entity hierarchy diff must not yield false Proved: {:?}",
            eq_hier.env_outcomes[0].outcome
        );

        let lhs_enum = PolicySchema::from_cedarschema_str(
            r#"
            namespace E {
                entity Role enum ["admin", "ops"];
                entity User;
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc] };
            }
            "#,
        )
        .expect("lhs enum schema");
        let rhs_enum = PolicySchema::from_cedarschema_str(
            r#"
            namespace E {
                entity Role enum ["admin"];
                entity User;
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc] };
            }
            "#,
        )
        .expect("rhs enum schema");
        let pol_e = r#"permit(principal, action == E::Action::"Read", resource);"#;
        let b_el = CompiledDogwoodBundle::from_source(pol_e, &svc, &lhs_enum, &cfg).expect("el");
        let b_er = CompiledDogwoodBundle::from_source(pol_e, &svc, &rhs_enum, &cfg).expect("er");
        let eq_enum = compare_bundles(
            &b_el,
            &b_er,
            ComparisonKind::Equivalent,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("Equivalent with non-scope enum narrowing");
        assert!(
            !eq_enum.passed
                && !matches!(eq_enum.env_outcomes[0].outcome, CheckOutcome::Proved { .. }),
            "non-scope enum narrowing must not yield false Proved: {:?}",
            eq_enum.env_outcomes[0].outcome
        );
    }

    #[tokio::test]
    async fn p0_4_live_update_switch_at_1_single_action_go_no_1_step_false_refutation() {
        let pol_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace GoApp {
                entity Agent;
                entity Res;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Res],
                };
            }
            "#,
        )
        .expect("schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig {
            max_history_k: 4,
            ..AnalysisConfig::default()
        };
        let old_b = CompiledDogwoodBundle::from_source(
            r#"forbid(principal is GoApp::Agent, action == GoApp::Action::"Go", resource is GoApp::Res);"#,
            &svc,
            &pol_schema,
            &cfg,
        )
        .expect("old");
        let new_b = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is GoApp::Agent, action == GoApp::Action::"Go", resource is GoApp::Res)
            when { temporal { !(previous within 24h GoApp::Action::"Go"::request{}) } };
            "#,
            &svc,
            &pol_schema,
            &cfg,
        )
        .expect("new");

        let rep = compare_bundles(
            &new_b,
            &old_b,
            ComparisonKind::Implies,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &cfg,
        )
        .await
        .expect("compare LiveUpdate switch_at=1");
        let go_out = &rep.env_outcomes[0].outcome;
        if let CheckOutcome::Counterexample { witness } = go_out {
            assert!(
                witness.events.len() >= 2,
                "LiveUpdate(switch_at=1) must NEVER falsely refute with a 1-step trace [Go@0]: {witness:?}"
            );
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
        }

        // Under bounded Tier-3 when max_history_k < switch_at, must return Unknown instead of a
        // short-trace refutation (disable Tier-2 Mem0 / ClockMonitor auto-widening to force Tier-3).
        let mut short_cfg = AnalysisConfig {
            max_history_k: 0,
            ..AnalysisConfig::default()
        };
        short_cfg.tier2.mem0_complete_k_cap = 0;
        short_cfg.tier2.enable_clock_monitor = false;
        let rep_short = compare_bundles(
            &new_b,
            &old_b,
            ComparisonKind::Implies,
            DeploymentSchedule::LiveUpdate { switch_at: 1 },
            &short_cfg,
        )
        .await
        .expect("compare with max_history_k=0");
        assert!(
            matches!(
                &rep_short.env_outcomes[0].outcome,
                CheckOutcome::Unknown { .. }
            ),
            "expected Unknown when max_history_k < switch_at, got {:?}",
            rep_short.env_outcomes[0].outcome
        );
    }

    #[tokio::test]
    async fn p0_4_live_update_switch_at_1_preswitch_disjoint_detects_counterexample() {
        let full_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Disj {
                entity Agent;
                entity Res;
                action "A" appliesTo { principal: [Agent], resource: [Res] };
                action "B" appliesTo { principal: [Agent], resource: [Res] };
            }
            "#,
        )
        .expect("full schema");
        let narrow_schema = PolicySchema::from_cedarschema_str(
            r#"
            namespace Disj {
                entity Agent;
                entity Res;
                action "B" appliesTo { principal: [Agent], resource: [Res] };
            }
            "#,
        )
        .expect("narrow schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();

        let old_b = CompiledDogwoodBundle::from_source(
            r#"permit(principal is Disj::Agent, action == Disj::Action::"A", resource is Disj::Res);"#,
            &svc,
            &full_schema,
            &cfg,
        )
        .expect("old");
        let new_forbid = CompiledDogwoodBundle::from_source(
            r#"forbid(principal is Disj::Agent, action == Disj::Action::"A", resource is Disj::Res);"#,
            &svc,
            &full_schema,
            &cfg,
        )
        .expect("new forbid");
        let new_omit = CompiledDogwoodBundle::from_source(
            r#"forbid(principal is Disj::Agent, action == Disj::Action::"B", resource is Disj::Res);"#,
            &svc,
            &narrow_schema,
            &cfg,
        )
        .expect("new omit");

        for (label, new_b) in [
            ("shared_forbid", &new_forbid),
            ("one_sided_omit", &new_omit),
        ] {
            let rep = compare_bundles(
                new_b,
                &old_b,
                ComparisonKind::Disjoint,
                DeploymentSchedule::LiveUpdate { switch_at: 1 },
                &cfg,
            )
            .await
            .expect("check_disjoint LiveUpdate");
            assert!(
                !rep.passed,
                "{label}: pre-switch old Allow must refute Disjoint"
            );
            let a_out = rep
                .env_outcomes
                .iter()
                .find(|e| e.env.action.contains("\"A\""))
                .expect("Action::A env");
            match &a_out.outcome {
                CheckOutcome::Counterexample { witness } => {
                    assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
                    assert_eq!(witness.events.len(), 1);
                    assert_eq!(witness.verdicts.len(), 2);
                    assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
                    assert_eq!(witness.verdicts[1].decision, DecisionKind::Allow);
                }
                other => panic!("{label}: expected VerifiedReplay Counterexample, got {other:?}"),
            }
        }
    }

    #[test]
    fn p0_5_provider_fields_same_eval_ignores_script_file_and_uncalled_methods() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { tag: String } },
                };
            }
        "#;
        let decls_v1 = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Guard::Check": {
                        "argumentTypes": [{ "paramType": "string" }],
                        "outputType": { "paramType": "bool" },
                        "availableMethods": {
                            "used": { "argumentTypes": [], "outputType": { "paramType": "bool" } },
                            "unusedV1": { "argumentTypes": [], "outputType": { "paramType": "integer" } }
                        },
                        "implementation": {
                            "kind": "rhai",
                            "script": "fn evaluate(s) { true } fn used(v) { v }",
                            "scriptFile": "v1/guard.rhai"
                        }
                    }
                }
            }"#,
        )
        .expect("v1 decls");
        let decls_v2 = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Guard::Check": {
                        "argumentTypes": [{ "paramType": "string" }],
                        "outputType": { "paramType": "bool" },
                        "availableMethods": {
                            "used": { "argumentTypes": [], "outputType": { "paramType": "bool" } },
                            "unusedV2": { "argumentTypes": [{ "paramType": "string" }], "outputType": { "paramType": "string" } }
                        },
                        "implementation": {
                            "kind": "rhai",
                            "script": "fn evaluate(s) { true } fn used(v) { v }",
                            "scriptFile": "v2/guard.rhai"
                        }
                    }
                }
            }"#,
        )
        .expect("v2 decls");
        let decls_diff_script = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Guard::Check": {
                        "argumentTypes": [{ "paramType": "string" }],
                        "outputType": { "paramType": "bool" },
                        "availableMethods": {
                            "used": { "argumentTypes": [], "outputType": { "paramType": "bool" } }
                        },
                        "implementation": {
                            "kind": "rhai",
                            "script": "fn evaluate(s) { false } fn used(v) { v }",
                            "scriptFile": "v1/guard.rhai"
                        }
                    }
                }
            }"#,
        )
        .expect("diff script decls");

        let cfg = AnalysisConfig::default();
        let pol = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let policy_src = r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { Guard::Check(context.input.tag).used() };
        "#;
        let compile_with = |decls| {
            let svc = ServiceSchema::builder()
                .providers(decls)
                .build()
                .expect("svc");
            CompiledDogwoodBundle::from_source(policy_src, &svc, &pol, &cfg).expect("bundle")
        };
        let b1 = compile_with(decls_v1);
        let b2 = compile_with(decls_v2);
        let b3 = compile_with(decls_diff_script);
        let pf1 = b1.lowered().provider_fields().next().expect("pf1");
        let pf2 = b2.lowered().provider_fields().next().expect("pf2");
        let pf3 = b3.lowered().provider_fields().next().expect("pf3");

        assert!(
            provider_fields_same_eval(pf1, pf2),
            "identical Rhai script with different scriptFile and uncalled methods must match"
        );
        assert!(
            !provider_fields_same_eval(pf1, pf3),
            "different Rhai script body must not match"
        );
    }

    #[tokio::test]
    async fn p0_5_external_provider_yields_contract_over_approx_and_symbolic_sat() {
        let pol = PolicySchema::from_cedarschema_str(
            r#"
            namespace ExtDemo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { tag: String } },
                };
            }
            "#,
        )
        .expect("schema");
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Ext::Check": {
                        "argumentTypes": [{ "paramType": "string" }],
                        "outputType": { "paramType": "bool" }
                    }
                }
            }"#,
        )
        .expect("external decls");
        let svc = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("svc");
        let cfg = AnalysisConfig::default();

        let sat_b = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is ExtDemo::Agent, action == ExtDemo::Action::"Transfer", resource is ExtDemo::Account)
            when { Ext::Check(context.input.tag) };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("sat bundle");
        assert_eq!(
            env_provider_tier(&sat_b, &sat_b.envs()[0], &cfg),
            ProviderModelTier::ContractOverApprox
        );
        let sat_out = check_always_denies_impl(&sat_b, &cfg)
            .await
            .expect("external provider SAT must not fail with ReplayMismatch");
        assert!(
            matches!(
                &sat_out,
                CheckOutcome::SymbolicSat { scope, .. }
                    if scope.provider_tier == ProviderModelTier::ContractOverApprox
            ),
            "expected SymbolicSat(ContractOverApprox), got {sat_out:?}"
        );

        // Engineer sign-off regression: Deny-expected / error-expected single-side and dual-side
        // replays MUST NOT label missing-implementation fail-closed Deny as VerifiedReplay.
        let allow_out = check_always_allows_impl(&sat_b, &cfg)
            .await
            .expect("external provider check_always_allows");
        assert!(
            matches!(
                &allow_out,
                CheckOutcome::SymbolicSat { scope, .. }
                    if scope.provider_tier == ProviderModelTier::ContractOverApprox
            ),
            "check_always_allows with external provider must return SymbolicSat, got {allow_out:?}"
        );
        let ne_out = check_never_errors_impl(&sat_b, &cfg)
            .await
            .expect("external provider check_never_errors");
        assert!(
            matches!(
                &ne_out,
                CheckOutcome::SymbolicSat { scope, .. }
                    if scope.provider_tier == ProviderModelTier::ContractOverApprox
            ) || matches!(&ne_out, CheckOutcome::Unknown { .. }),
            "check_never_errors with external provider must return SymbolicSat or Unknown (never VerifiedReplay/Proved), got {ne_out:?}"
        );
        // Also check the single-side error-expected replay branch with an optional Cedar error
        // alongside an external provider (must still downgrade to SymbolicSat, never VerifiedReplay).
        let ne_div_pol = PolicySchema::from_cedarschema_str(
            r#"
            namespace ExtDemo {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { tag: String, n: Long } },
                };
            }
            "#,
        )
        .expect("ne_div_pol");
        let ne_div_b = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is ExtDemo::Agent, action == ExtDemo::Action::"Transfer", resource is ExtDemo::Account)
            when { Ext::Check(context.input.tag) && context.input.n + 1 > 0 };
            "#,
            &svc,
            &ne_div_pol,
            &cfg,
        )
        .expect("ne_div_b");
        let ne_div_out = check_never_errors_impl(&ne_div_b, &cfg)
            .await
            .expect("external provider check_never_errors with overflow");
        assert!(
            !matches!(
                &ne_div_out,
                CheckOutcome::Counterexample { .. } | CheckOutcome::Proved { .. }
            ),
            "check_never_errors with external provider must never yield VerifiedReplay or Proved, got {ne_div_out:?}"
        );
        let open_b = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is ExtDemo::Agent, action == ExtDemo::Action::"Transfer", resource is ExtDemo::Account);
            "#,
            &ServiceSchema::defaults(),
            &pol,
            &cfg,
        )
        .expect("open bundle");
        let imp_rep = compare_bundles(
            &open_b,
            &sat_b,
            ComparisonKind::Implies,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("dual implies with external rhs");
        assert!(!imp_rep.passed);
        assert!(
            matches!(
                &imp_rep.env_outcomes[0].outcome,
                CheckOutcome::SymbolicSat { scope, .. }
                    if scope.provider_tier == ProviderModelTier::ContractOverApprox
            ),
            "dual implies against external provider rhs must return SymbolicSat, got {:?}",
            imp_rep.env_outcomes[0].outcome
        );

        let unsat_b = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is ExtDemo::Agent, action == ExtDemo::Action::"Transfer", resource is ExtDemo::Account)
            when { Ext::Check(context.input.tag) && context.input.tag == "a" && context.input.tag == "b" };
            "#,
            &svc,
            &pol,
            &cfg,
        )
        .expect("unsat bundle");
        let unsat_out = check_always_denies_impl(&unsat_b, &cfg)
            .await
            .expect("external provider UNSAT");
        assert!(
            matches!(
                &unsat_out,
                CheckOutcome::Proved { scope }
                    if scope.provider_tier == ProviderModelTier::ContractOverApprox
            ),
            "expected Proved(ContractOverApprox), got {unsat_out:?}"
        );
    }

    #[tokio::test]
    async fn p0_10_unicode_above_2ffff_degrades_gracefully_to_unknown() {
        let pol = PolicySchema::from_cedarschema_str(
            r#"
            namespace Uni {
                entity Agent;
                entity Res;
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Res],
                    context: { input: { tag: String } },
                };
            }
            "#,
        )
        .expect("schema");
        let svc = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();

        // U+30000 and emoji tag character U+E0067 exceed SMT-LIB's 0x2FFFF ceiling.
        for lit in ["\u{30000}", "🏴\u{e0067}"] {
            let src = format!(
                r#"permit(principal is Uni::Agent, action == Uni::Action::"Go", resource is Uni::Res) when {{ context.input.tag == "{lit}" }};"#
            );
            let bundle =
                CompiledDogwoodBundle::from_source(&src, &svc, &pol, &cfg).expect("bundle");
            let out = check_always_denies_impl(&bundle, &cfg)
                .await
                .expect("codepoints > U+2FFFF must degrade to Unknown, not Err(Error::Symcc)");
            assert!(
                matches!(&out, CheckOutcome::Unknown { .. }) && out.is_conservative_unknown(),
                "expected conservative Unknown for literal {lit:?}, got {out:?}"
            );
        }

        // Standard SMP emoji U+1F600 (<= 0x2FFFF) succeeds without Err(Error::Symcc).
        let emoji_src = r#"permit(principal is Uni::Agent, action == Uni::Action::"Go", resource is Uni::Res) when { context.input.tag == "😀" };"#;
        let emoji_b =
            CompiledDogwoodBundle::from_source(emoji_src, &svc, &pol, &cfg).expect("emoji bundle");
        let emoji_out = check_always_denies_impl(&emoji_b, &cfg)
            .await
            .expect("emoji U+1F600 must not raise Err(Error::Symcc)");
        assert!(
            !matches!(emoji_out, CheckOutcome::Proved { .. }),
            "emoji permit must be satisfiable or Unknown, got {emoji_out:?}"
        );
    }

    #[test]
    fn p1_2_json_provider_out_to_smt_supports_decimal_scaled_bv64() {
        let dec_ty = TermType::Ext {
            xty: cedar_policy_symcc::type_abbrevs::ExtType::Decimal,
        };
        assert_eq!(
            json_provider_out_to_smt(
                &serde_json::json!({ "__extn": { "fn": "decimal", "arg": "12.34" } }),
                &dec_ty
            )
            .as_deref(),
            Some("(_ bv123400 64)")
        );
        assert_eq!(
            json_provider_out_to_smt(
                &serde_json::json!({ "__extn": { "fn": "decimal", "arg": "-0.5" } }),
                &dec_ty
            ),
            Some(format!("(_ bv{} 64)", (-5_000i64) as u64))
        );
        assert_eq!(
            json_provider_out_to_smt(&serde_json::json!("decimal(\"0.0001\")"), &dec_ty).as_deref(),
            Some("(_ bv1 64)")
        );
        assert_eq!(
            json_provider_out_to_smt(
                &serde_json::json!({ "__extn": { "fn": "decimal", "arg": "999999999999999999.0" } }),
                &dec_ty
            ),
            None
        );
    }

    #[tokio::test]
    async fn p1_2_dual_bapa_distinct_threshold_tightening_proved_unbounded() {
        let svc = ServiceSchema::builder()
            .event_schema_str("decision event <A>::request { ...inputs(A), }")
            .build()
            .expect("svc");
        let pol = PolicySchema::from_cedarschema_str(
            r#"
            namespace Owl {
                entity Gateway;
                entity Agent;
                action "Login" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: { user: String, region: String } },
                };
                action "Alert" appliesTo {
                    principal: [Agent],
                    resource: [Gateway],
                    context: { input: {} },
                };
            }
            "#,
        )
        .expect("schema");
        let cfg = AnalysisConfig::default();
        let tight_src = r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
            when temporal {
                exists (d: Long). (
                    (count_distinct_within(u, 1h, Owl::Action::"Login"::request{ input.user: u, input.region: "us" })) == d
                    && d >= 20
                )
            };
        "#;
        let loose_src = r#"
            permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
            when temporal {
                exists (d: Long). (
                    (count_distinct_within(u, 1h, Owl::Action::"Login"::request{ input.user: u })) == d
                    && d >= 10
                )
            };
        "#;
        let tight =
            CompiledDogwoodBundle::from_source(tight_src, &svc, &pol, &cfg).expect("tight bapa");
        let loose =
            CompiledDogwoodBundle::from_source(loose_src, &svc, &pol, &cfg).expect("loose bapa");

        let rep = compare_bundles(
            &tight,
            &loose,
            ComparisonKind::Implies,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .await
        .expect("dual BapaDistinct implies");
        assert!(
            rep.passed && !rep.inconclusive,
            "expected proved report: {rep:?}"
        );
        let alert_out = rep
            .env_outcomes
            .iter()
            .find(|e| e.env.action.contains("Alert"))
            .expect("Alert env");
        assert!(
            matches!(
                &alert_out.outcome,
                CheckOutcome::Proved { scope }
                    if scope.tier_used == TierLevel::Tier2ExactDecidable
                        && scope.is_unbounded_global_proof()
            ),
            "expected unbounded Tier2ExactDecidable Proved on Alert, got {:?}",
            alert_out.outcome
        );
    }
}
