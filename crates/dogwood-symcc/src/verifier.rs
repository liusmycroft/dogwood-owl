use std::collections::{BTreeMap, BTreeSet};

use cedar_policy::Policy;
use cedar_policy_core::ast::{
    EntityReference, Expr, ExprKind, Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::{always_denies_asserts, term_factory};
use smol_str::SmolStr;

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle};
use crate::config::{AnalysisConfig, Error, RequestEnvSummary, Result};
use crate::encoder::tier01::encode_tier1_over_approx;
use crate::encoder::tier2::{Tier2EncodedMeta, encode_tier2_flat_multiplicity};
use crate::encoder::tier3::{Tier3EncodedMeta, encode_tier3_bounded};
use crate::encoder::{
    CedarAnchorPlan, CedarBridge, EventUniverse, SmtEmitter, build_cedar_anchor_plan,
    emit_dual_side_cedar_bridge, emit_provider_euf_congruence,
};
use crate::sexpr::{
    CedarScriptIndex, TopLevelItem, collect_literal_entities_from_items, entity_literal_smt,
    index_cedar_items, rename_cedar_block,
};
use crate::solver::{
    Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, JoinedProxySolver, ProxyCheckResult,
    capture_cedar_block,
};
use crate::tier::{
    CheckOutcome, ComparisonKind, ComparisonReport, CustomEnvQuery, DecidableFragment,
    EnvComparisonOutcome, EnvQueryMode, ProofScope, TierLevel, classify_bundle,
    classify_bundles_pair,
};
use crate::witness::{
    DecisionKind, DeploymentSchedule, MaterializedTrace, ProviderModelTier, ReplaySideSpec,
    ReplayVerifier, decode_cedar_state, decode_smt_int, materialize_pure_cedar_event,
    materialize_tier2_or_budget, materialize_tier3_trace, verify_target_terms_on_concrete_env,
};

/// 判定单个环境是否涉及 Provider 提升槽（决定 `ProviderModelTier`）。
pub(crate) fn env_provider_tier(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> ProviderModelTier {
    if bundle.lowered().provider_fields().next().is_none() {
        return ProviderModelTier::None;
    }
    if let TermType::Record { rty } = env_bundle.symenv().request.context.type_of()
        && rty.contains_key("providers")
    {
        return ProviderModelTier::UninterpretedCongruence;
    }
    ProviderModelTier::None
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
    config.validate()?;
    let provider_tier = env_provider_tier(bundle, env_bundle);
    let universe = EventUniverse::build(&[bundle], env_bundle.env());
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let pin_ctx_paths = collect_pin_context_paths(&universe);
    let anchor_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &pin_ctx_paths, &BTreeSet::new(), false);

    let mut all_extra = query.target_terms.clone();
    all_extra.extend(anchor_plan.asserts.clone());
    let asserts = env_bundle.build_query_asserts(all_extra);

    let captured = capture_cedar_block(asserts, env_bundle.symenv()).await?;
    if captured.short_circuited_unsat {
        let tier = match query.mode {
            EnvQueryMode::ZeroHistory => TierLevel::Tier0ZeroHistory,
            EnvQueryMode::OverApproxTier1 => TierLevel::Tier1AbstractOver,
            EnvQueryMode::ExactOrBounded => TierLevel::Tier0ZeroHistory,
        };
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, tier),
        });
    }

    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index = index_cedar_items(&clean_items);
    let literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    let cedar_prefix = render_items(&clean_items);

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let has_leaves = !bundle.executable_leaves().is_empty();

    let outcome = match query.mode {
        EnvQueryMode::ZeroHistory => {
            solve_single_tier3_or_pure(
                &mut proxy,
                bundle,
                env_bundle,
                &universe,
                &anchor_plan,
                &cedar_index,
                &literal_entities,
                &cedar_prefix,
                if has_leaves { Some(0) } else { None },
                TierLevel::Tier0ZeroHistory,
                provider_tier,
                query,
                config,
            )
            .await?
        }
        EnvQueryMode::OverApproxTier1 => {
            if !has_leaves {
                solve_single_tier3_or_pure(
                    &mut proxy,
                    bundle,
                    env_bundle,
                    &universe,
                    &anchor_plan,
                    &cedar_index,
                    &literal_entities,
                    &cedar_prefix,
                    None,
                    TierLevel::Tier0ZeroHistory,
                    provider_tier,
                    query,
                    config,
                )
                .await?
            } else {
                match run_single_tier1(
                    &mut proxy,
                    bundle,
                    &anchor_plan,
                    &cedar_index,
                    &cedar_prefix,
                    config,
                )
                .await?
                {
                    ProxyCheckResult::Unsat { .. } => CheckOutcome::Proved {
                        scope: ProofScope::from_config(
                            config,
                            provider_tier,
                            TierLevel::Tier1AbstractOver,
                        ),
                    },
                    ProxyCheckResult::Sat { .. } => CheckOutcome::Unknown {
                        reason: "Tier-1 过近似可满足，需转精确层或有界展开".into(),
                    },
                    ProxyCheckResult::Unknown { reason } => CheckOutcome::Unknown { reason },
                }
            }
        }
        EnvQueryMode::ExactOrBounded => {
            let cert = classify_bundle(bundle, config)?;
            match cert.tier {
                TierLevel::Tier0ZeroHistory => {
                    solve_single_tier3_or_pure(
                        &mut proxy,
                        bundle,
                        env_bundle,
                        &universe,
                        &anchor_plan,
                        &cedar_index,
                        &literal_entities,
                        &cedar_prefix,
                        None,
                        TierLevel::Tier0ZeroHistory,
                        provider_tier,
                        query,
                        config,
                    )
                    .await?
                }
                TierLevel::Tier1AbstractOver => unreachable!("classify_bundle 不直接返回 Tier1"),
                TierLevel::Tier2ExactDecidable => {
                    // 先走 Tier-1 极速全域过近似预检。
                    if let ProxyCheckResult::Unsat { .. } = run_single_tier1(
                        &mut proxy,
                        bundle,
                        &anchor_plan,
                        &cedar_index,
                        &cedar_prefix,
                        config,
                    )
                    .await?
                    {
                        proxy.clean_up().await;
                        return Ok(CheckOutcome::Proved {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier1AbstractOver,
                            ),
                        });
                    }
                    match cert.fragment {
                        Some(DecidableFragment::FlatMultiplicity) => {
                            let stages = cert
                                .slot_schedule
                                .as_ref()
                                .map(|s| s.stages.clone())
                                .unwrap_or_else(|| vec![1]);
                            solve_single_tier2_widening(
                                &mut proxy,
                                bundle,
                                env_bundle,
                                &universe,
                                &anchor_plan,
                                &cedar_index,
                                &literal_entities,
                                &cedar_prefix,
                                &stages,
                                provider_tier,
                                query,
                                config,
                            )
                            .await?
                        }
                        Some(DecidableFragment::HorizonDensityBounded { complete_k }) => {
                            solve_single_tier3_or_pure(
                                &mut proxy,
                                bundle,
                                env_bundle,
                                &universe,
                                &anchor_plan,
                                &cedar_index,
                                &literal_entities,
                                &cedar_prefix,
                                Some(complete_k),
                                TierLevel::Tier2ExactDecidable,
                                provider_tier,
                                query,
                                config,
                            )
                            .await?
                        }
                        _ => {
                            solve_single_tier3_or_pure(
                                &mut proxy,
                                bundle,
                                env_bundle,
                                &universe,
                                &anchor_plan,
                                &cedar_index,
                                &literal_entities,
                                &cedar_prefix,
                                Some(config.max_history_k),
                                TierLevel::Tier3BoundedK(config.max_history_k),
                                provider_tier,
                                query,
                                config,
                            )
                            .await?
                        }
                    }
                }
                TierLevel::Tier3BoundedK(k) => {
                    if let ProxyCheckResult::Unsat { .. } = run_single_tier1(
                        &mut proxy,
                        bundle,
                        &anchor_plan,
                        &cedar_index,
                        &cedar_prefix,
                        config,
                    )
                    .await?
                    {
                        proxy.clean_up().await;
                        return Ok(CheckOutcome::Proved {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier1AbstractOver,
                            ),
                        });
                    }
                    solve_single_tier3_or_pure(
                        &mut proxy,
                        bundle,
                        env_bundle,
                        &universe,
                        &anchor_plan,
                        &cedar_index,
                        &literal_entities,
                        &cedar_prefix,
                        Some(k),
                        TierLevel::Tier3BoundedK(k),
                        provider_tier,
                        query,
                        config,
                    )
                    .await?
                }
            }
        }
    };

    proxy.clean_up().await;
    Ok(outcome)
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
    bundle: &CompiledDogwoodBundle,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    cedar_prefix: &str,
    config: &AnalysisConfig,
) -> Result<ProxyCheckResult> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    let bridge = CedarBridge::build(plan, index, &mut em);
    encode_tier1_over_approx(&[(bundle, &bridge)], DeploymentSchedule::ColdStart, config, &mut em);
    emit_provider_euf_congruence(&[(bundle, &bridge, index)], &mut em);
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    proxy.execute_raw_frame(cedar_prefix, &frame).await
}

#[allow(clippy::too_many_arguments)]
async fn solve_single_tier2_widening(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    cedar_prefix: &str,
    stages: &[usize],
    provider_tier: ProviderModelTier,
    query: &CustomEnvQuery,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    for &num_slots in stages {
        let (res, meta) = run_single_tier2_stage(
            proxy,
            bundle,
            universe,
            plan,
            index,
            literal_entities,
            cedar_prefix,
            num_slots,
            None,
            config,
        )
        .await?;
        match res {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat { extracted_values, .. } => {
                let mut map = values_to_map(&extracted_values);
                let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                let mut used_meta = meta;

                // 若总重数超过重放预算，先在预算内尝试一次更小重数模型；仍不可满足则确认超预算。
                if tier2_total_history(&used_meta, &map)
                    > config.replay_budget.max_replay_events as u128
                {
                    let cap = config.replay_budget.max_replay_events as u64;
                    let (small_res, small_meta) = run_single_tier2_stage(
                        proxy,
                        bundle,
                        universe,
                        plan,
                        index,
                        literal_entities,
                        cedar_prefix,
                        num_slots,
                        Some(cap),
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

                let cedar = decode_cedar_state(
                    &raw_model,
                    &map,
                    plan,
                    index,
                    literal_entities,
                    bundle,
                    env_bundle,
                )?;
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_or_budget(
                    &used_meta,
                    &map,
                    &cedar,
                    universe,
                    vs,
                    DeploymentSchedule::ColdStart,
                    config,
                )? {
                    MaterializedTrace::OverBudget {
                        required_len,
                        witness,
                    } => {
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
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
                        return replay_single_side(
                            bundle,
                            env_bundle,
                            query,
                            provider_tier,
                            &events,
                            config,
                        );
                    }
                }
            }
        }
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
    })
}

#[allow(clippy::too_many_arguments)]
async fn run_single_tier2_stage(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    cedar_prefix: &str,
    num_slots: usize,
    max_hist_override: Option<u64>,
    config: &AnalysisConfig,
) -> Result<(ProxyCheckResult, Tier2EncodedMeta)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(plan, index, literal_entities, &mut em);
    let bridge = CedarBridge::build(plan, index, &mut em);
    let meta = encode_tier2_flat_multiplicity(
        &[(bundle, &bridge)],
        universe,
        num_slots,
        max_hist_override,
        config,
        &mut em,
    );
    emit_provider_euf_congruence(&[(bundle, &bridge, index)], &mut em);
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
    let res = proxy.execute_raw_frame(cedar_prefix, &frame).await?;
    Ok((res, meta))
}

#[allow(clippy::too_many_arguments)]
async fn solve_single_tier3_or_pure(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    cedar_prefix: &str,
    history_k: Option<usize>,
    tier_used: TierLevel,
    provider_tier: ProviderModelTier,
    query: &CustomEnvQuery,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(plan, index, literal_entities, &mut em);
    let bridge = CedarBridge::build(plan, index, &mut em);
    let tier3_meta: Option<Tier3EncodedMeta> = history_k.map(|k| {
        encode_tier3_bounded(
            &[(bundle, &bridge)],
            universe,
            k,
            DeploymentSchedule::ColdStart,
            config,
            &mut em,
        )
    });
    emit_provider_euf_congruence(&[(bundle, &bridge, index)], &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok(CheckOutcome::Unknown {
            reason: format!(
                "保守回退（存在暂不支持的符号类型或表达式）: {}",
                em.unsupported_reasons.join("; ")
            ),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;

    match proxy.execute_raw_frame(cedar_prefix, &frame).await? {
        ProxyCheckResult::Unsat { .. } => Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, tier_used),
        }),
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown { reason }),
        ProxyCheckResult::Sat { extracted_values, .. } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let cedar = decode_cedar_state(
                raw_model,
                &map,
                plan,
                index,
                literal_entities,
                bundle,
                env_bundle,
            )?;
            let vs = bundle.augmented_schema().as_ref();
            let events = match &tier3_meta {
                Some(meta) => materialize_tier3_trace(meta, &map, &cedar, universe, vs, config.mirror)?,
                None => materialize_pure_cedar_event(&cedar, universe, vs, config.mirror)?,
            };
            replay_single_side(bundle, env_bundle, query, provider_tier, &events, config)
        }
    }
}

pub(crate) fn replay_single_side(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    query: &CustomEnvQuery,
    provider_tier: ProviderModelTier,
    events: &[dogwood_language::Event],
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let verifier = ReplayVerifier::new(config.clone());
    let spec = ReplaySideSpec {
        label: "policy",
        lowered: bundle.lowered(),
        engine_mode: bundle.engine_mode(),
        expected_decision: query.expected_decision,
        expect_error: query.expect_error,
        expected_leaves: &query.expected_leaves,
    };
    let check_res = verifier.verify_sides(&[spec], DeploymentSchedule::ColdStart, events).and_then(
        |run| {
            if !query.target_terms.is_empty() {
                let step = events.len().saturating_sub(1);
                let Some((concrete_req, concrete_ents)) =
                    run.last_cedar_envs.first().and_then(Option::as_ref)
                else {
                    return Err(Error::ReplayMismatch {
                        step,
                        detail: "末端事件未进入 Cedar 策略引擎，无法具体复核 target_terms".into(),
                    });
                };
                verify_target_terms_on_concrete_env(
                    env_bundle,
                    bundle.augmented_schema(),
                    concrete_req,
                    concrete_ents,
                    &query.target_terms,
                    step,
                )?;
            }
            Ok(run.witness)
        },
    );
    match check_res {
        Ok(witness) => Ok(CheckOutcome::Counterexample { witness }),
        Err(Error::ReplayMismatch { detail, .. })
            if provider_tier == ProviderModelTier::UninterpretedCongruence =>
        {
            // 决策 1A：外部 Rhai Provider 单次原生复核不符，保守降级为 Unknown（绝不做多轮 CEGAR 循环）。
            Ok(CheckOutcome::Unknown {
                reason: format!(
                    "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核未复现候选模型: {detail}"
                ),
            })
        }
        Err(err) => Err(err),
    }
}

pub(crate) fn tier2_total_history(meta: &Tier2EncodedMeta, extracted: &BTreeMap<String, String>) -> u128 {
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
                    scope: ProofScope::from_config(
                        config,
                        env_provider_tier(lhs, le),
                        TierLevel::Tier0ZeroHistory,
                    ),
                },
                ComparisonKind::Implies | ComparisonKind::Equivalent => {
                    let q = CustomEnvQuery {
                        target_terms: vec![le.decision_term(config.decision_mode).clone()],
                        mode: EnvQueryMode::ExactOrBounded,
                        expected_decision: Some(DecisionKind::Allow),
                        expect_error: false,
                        expected_leaves: BTreeMap::new(),
                    };
                    solve_env_custom_query(lhs, le, &q, config).await?
                }
            },
            (None, Some(re)) => match kind {
                ComparisonKind::Implies | ComparisonKind::Disjoint => CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        config,
                        env_provider_tier(rhs, re),
                        TierLevel::Tier0ZeroHistory,
                    ),
                },
                ComparisonKind::Equivalent => {
                    let q = CustomEnvQuery {
                        target_terms: vec![re.decision_term(config.decision_mode).clone()],
                        mode: EnvQueryMode::ExactOrBounded,
                        expected_decision: Some(DecisionKind::Allow),
                        expect_error: false,
                        expected_leaves: BTreeMap::new(),
                    };
                    solve_env_custom_query(rhs, re, &q, config).await?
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
    relation_assert: &'a str,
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
    let provider_tier = match (env_provider_tier(lhs, lhs_env), env_provider_tier(rhs, rhs_env)) {
        (ProviderModelTier::UninterpretedCongruence, _)
        | (_, ProviderModelTier::UninterpretedCongruence) => {
            ProviderModelTier::UninterpretedCongruence
        }
        _ => ProviderModelTier::None,
    };

    let universe = EventUniverse::build(&[lhs, rhs], lhs_env.env());
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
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

    if lhs_cap.short_circuited_unsat || rhs_cap.short_circuited_unsat {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let mut builtins = BTreeSet::new();
    let lhs_items = rename_cedar_block(&lhs_cap.items, "", &mut builtins);
    let rhs_items = rename_cedar_block(&rhs_cap.items, "rhs_", &mut builtins);
    let lhs_index = index_cedar_items(&lhs_items);
    let rhs_index = index_cedar_items(&rhs_items);
    let mut literal_entities = collect_literal_entities_from_items(&lhs_items, &lhs_index);
    literal_entities.extend(collect_literal_entities_from_items(&rhs_items, &rhs_index));

    let combined_prefix = format!("{}{}", render_items(&lhs_items), render_items(&rhs_items));
    let lhs_dec_smt = lhs_index
        .var_smt(&lhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 lhs 决策锚".into()))?;
    let rhs_dec_smt = rhs_index
        .var_smt(&rhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 rhs 决策锚".into()))?;

    let relation_assert = match kind {
        ComparisonKind::Implies => format!("(and {lhs_dec_smt} (not {rhs_dec_smt}))"),
        ComparisonKind::Equivalent => format!("(not (= {lhs_dec_smt} {rhs_dec_smt}))"),
        ComparisonKind::Disjoint => format!("(and {lhs_dec_smt} {rhs_dec_smt})"),
    };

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
        relation_assert: &relation_assert,
    };

    let cert = classify_bundles_pair(lhs, rhs, schedule, config)?;
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let outcome = match cert.tier {
        TierLevel::Tier0ZeroHistory => {
            solve_dual_tier3_or_pure(
                &mut proxy,
                &dctx,
                None,
                TierLevel::Tier0ZeroHistory,
                kind,
                schedule,
                provider_tier,
                config,
            )
            .await?
        }
        TierLevel::Tier1AbstractOver => unreachable!(),
        TierLevel::Tier2ExactDecidable => {
            if let ProxyCheckResult::Unsat { .. } =
                run_dual_tier1(&mut proxy, &dctx, schedule, config).await?
            {
                proxy.clean_up().await;
                return Ok(CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        config,
                        provider_tier,
                        TierLevel::Tier1AbstractOver,
                    ),
                });
            }
            match cert.fragment {
                Some(DecidableFragment::FlatMultiplicity) => {
                    let stages = cert
                        .slot_schedule
                        .as_ref()
                        .map(|s| s.stages.clone())
                        .unwrap_or_else(|| vec![1]);
                    solve_dual_tier2_widening(
                        &mut proxy,
                        &dctx,
                        &stages,
                        kind,
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
                Some(DecidableFragment::HorizonDensityBounded { complete_k }) => {
                    solve_dual_tier3_or_pure(
                        &mut proxy,
                        &dctx,
                        Some(complete_k),
                        TierLevel::Tier2ExactDecidable,
                        kind,
                        schedule,
                        provider_tier,
                        config,
                    )
                    .await?
                }
                _ => {
                    solve_dual_tier3_or_pure(
                        &mut proxy,
                        &dctx,
                        Some(config.max_history_k),
                        TierLevel::Tier3BoundedK(config.max_history_k),
                        kind,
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
                return Ok(CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        config,
                        provider_tier,
                        TierLevel::Tier1AbstractOver,
                    ),
                });
            }
            solve_dual_tier3_or_pure(
                &mut proxy,
                &dctx,
                Some(k),
                TierLevel::Tier3BoundedK(k),
                kind,
                schedule,
                provider_tier,
                config,
            )
            .await?
        }
    };

    proxy.clean_up().await;
    Ok(outcome)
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
    em.assert(ctx.relation_assert.to_string());
    encode_tier1_over_approx(
        &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
        schedule,
        config,
        &mut em,
    );
    emit_provider_euf_congruence(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        &mut em,
    );
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    proxy.execute_raw_frame(ctx.combined_prefix, &frame).await
}

#[allow(clippy::too_many_arguments)]
async fn solve_dual_tier2_widening(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    stages: &[usize],
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    for &num_slots in stages {
        let (res, meta) = run_dual_tier2_stage(proxy, ctx, num_slots, None, config).await?;
        match res {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat { extracted_values, .. } => {
                let mut map = values_to_map(&extracted_values);
                let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                let mut used_meta = meta;

                if tier2_total_history(&used_meta, &map)
                    > config.replay_budget.max_replay_events as u128
                {
                    let cap = config.replay_budget.max_replay_events as u64;
                    let (small_res, small_meta) =
                        run_dual_tier2_stage(proxy, ctx, num_slots, Some(cap), config).await?;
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

                let cedar = decode_cedar_state(
                    &raw_model,
                    &map,
                    ctx.lhs_plan,
                    ctx.lhs_index,
                    ctx.literal_entities,
                    ctx.lhs,
                    ctx.lhs_env,
                )?;
                let vs = ctx.lhs.augmented_schema().as_ref();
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
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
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
                        return replay_dual_side(
                            ctx.lhs,
                            ctx.rhs,
                            kind,
                            schedule,
                            provider_tier,
                            &events,
                            config,
                        );
                    }
                }
            }
        }
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
    })
}

async fn run_dual_tier2_stage(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    num_slots: usize,
    max_hist_override: Option<u64>,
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
    em.assert(ctx.relation_assert.to_string());
    let meta = encode_tier2_flat_multiplicity(
        &[(ctx.lhs, &lhs_bridge), (ctx.rhs, &rhs_bridge)],
        ctx.universe,
        num_slots,
        max_hist_override,
        config,
        &mut em,
    );
    emit_provider_euf_congruence(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        &mut em,
    );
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
    let res = proxy.execute_raw_frame(ctx.combined_prefix, &frame).await?;
    Ok((res, meta))
}

#[allow(clippy::too_many_arguments)]
async fn solve_dual_tier3_or_pure(
    proxy: &mut JoinedProxySolver,
    ctx: &DualSideCtx<'_>,
    history_k: Option<usize>,
    tier_used: TierLevel,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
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
    em.assert(ctx.relation_assert.to_string());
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
    emit_provider_euf_congruence(
        &[
            (ctx.lhs, &lhs_bridge, ctx.lhs_index),
            (ctx.rhs, &rhs_bridge, ctx.rhs_index),
        ],
        &mut em,
    );
    if !em.unsupported_reasons.is_empty() {
        return Ok(CheckOutcome::Unknown {
            reason: format!(
                "保守回退（存在暂不支持的符号类型或表达式）: {}",
                em.unsupported_reasons.join("; ")
            ),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;

    match proxy.execute_raw_frame(ctx.combined_prefix, &frame).await? {
        ProxyCheckResult::Unsat { .. } => Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, tier_used),
        }),
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown { reason }),
        ProxyCheckResult::Sat { extracted_values, .. } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let cedar = decode_cedar_state(
                raw_model,
                &map,
                ctx.lhs_plan,
                ctx.lhs_index,
                ctx.literal_entities,
                ctx.lhs,
                ctx.lhs_env,
            )?;
            let vs = ctx.lhs.augmented_schema().as_ref();
            let events = match &meta {
                Some(m) => {
                    materialize_tier3_trace(m, &map, &cedar, ctx.universe, vs, config.mirror)?
                }
                None => materialize_pure_cedar_event(&cedar, ctx.universe, vs, config.mirror)?,
            };
            replay_dual_side(
                ctx.lhs,
                ctx.rhs,
                kind,
                schedule,
                provider_tier,
                &events,
                config,
            )
        }
    }
}

fn replay_dual_side(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    kind: ComparisonKind,
    schedule: DeploymentSchedule,
    provider_tier: ProviderModelTier,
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
                if provider_tier == ProviderModelTier::UninterpretedCongruence {
                    return Ok(CheckOutcome::Unknown {
                        reason: "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核两侧裁决一致，保守降级为 Unknown".into(),
                    });
                }
                return Err(Error::ReplayMismatch {
                    step: events.len() - 1,
                    detail: format!(
                        "check_equivalent 期望两侧裁决不同，实际均为 {}",
                        run.witness.verdicts[0].decision
                    ),
                });
            }
            Ok(CheckOutcome::Counterexample {
                witness: run.witness,
            })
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

/// 跨全部分支 `RequestEnv` 聚合单策略查询结果。
fn merge_env_proved_scope(current: Option<ProofScope>, next: ProofScope) -> ProofScope {
    match current {
        None => next,
        Some(mut prev) => {
            if next.tier_used > prev.tier_used {
                prev.tier_used = next.tier_used;
                prev.history_bound = next.history_bound;
            }
            if next.provider_tier == ProviderModelTier::UninterpretedCongruence {
                prev.provider_tier = ProviderModelTier::UninterpretedCongruence;
            }
            prev
        }
    }
}

pub async fn check_never_errors_impl(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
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
        match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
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
            ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
        }),
    })
}

pub async fn check_always_allows_impl(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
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
        match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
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
            ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
        }),
    })
}

pub async fn check_always_denies_impl(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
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
        match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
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
            ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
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
        return Err(Error::InvalidArgs(format!("策略集中不存在时序叶 `{leaf_id}`")));
    }

    let scope_policy = synthesize_scope_only_policy(target_policy)?;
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
                ProofScope::from_config(
                    config,
                    env_provider_tier(bundle, env_bundle),
                    TierLevel::Tier0ZeroHistory,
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
        match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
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
            ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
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
