use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use cedar_policy::{Effect, EntityUid};
use cedar_policy_core::validator::ValidatorSchema;
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::{Authorizer, Event, EventPin, EventPinRoot, Value};
use smol_str::SmolStr;

use crate::bundle::{
    CompiledDogwoodBundle, CompiledEnvBundle, ExecutableTemporalLeaf, LeafScopeConstraint,
};
use crate::classifier::{BoundCertificate, all_leaves_bipolar, scan_bundle_leaf_polarities};
use crate::config::{
    AnalysisConfig, ClockDiscipline, DecisionMode, EngineMode, Error, MirrorMode, QueryDomain,
    Result,
};
use crate::encoder::tier2::{
    Tier2Bucket, Tier2EncodedMeta, Tier2SideCx, Tier2SlotVars, build_age_buckets,
    emit_bucket_capacity_constraints, emit_lia_mul_i64, encode_tier2_flat_multiplicity,
    encode_tier2_flat_multiplicity_with_windows,
};
use crate::encoder::tier3::{Tier3EncodedMeta, encode_tier3_bounded};
use crate::encoder::{
    CedarAnchorPlan, CedarBridge, EventSigInfo, EventUniverse, I64_MAX_STR, I64_MIN_STR,
    SmtEmitter, SymEventSlot, SymPayload, SymVal, TemporalSort, assert_provider_bindings_no_error,
    build_cedar_anchor_plan, declare_event_slot, emit_dual_side_cedar_bridge,
    emit_provider_constraints, emit_shared_entity_store_bridge, mirror_eq_expr, same_partition_key,
    side_event_ok, smt_and_many, smt_or_many, sym_dom_eq, sym_opt_dom_eq,
};
use crate::session::CompiledBaseScript;
use crate::sexpr::{
    CedarScriptIndex, SExpr, TopLevelItem, collect_literal_entities_from_items, encode_smt_string,
    entity_literal_smt, has_unsupported_smt_unicode, index_cedar_items_with_schema,
    parse_single_sexpr, rename_cedar_block,
};
use crate::solver::{
    Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, DOGWOOD_EXT_PREFIX, JoinedProxySolver,
    ProxyCheckResult, capture_cedar_block,
};
use crate::tier::{
    CheckOutcome, ComparisonKind, CustomEnvQuery, DecidableFragment, EnvQueryMode, ProofScope,
    TierLevel, classify_bundle_for_query, classify_bundles_pair_for_query,
    compute_extended_flat_schedule,
};
use crate::verifier::{
    add_root_value_queries, collect_pin_context_paths, env_provider_tier,
    external_provider_symbolic_sat, is_clock_discipline_mismatch, render_items,
    tier2_total_history, values_to_map,
};
use crate::witness::{
    DecisionKind, DecodedCedarState, DeploymentSchedule, MaterializedTrace, ProviderModelTier,
    ReplaySideSpec, ReplayVerifier, SideReplayVerdict, TraceWitness, WitnessStatus,
    apply_decision_mode, build_event_from_slot, decode_cedar_state, decode_smt_int,
    events_to_witness_events, extract_witness_entities, lookup_nested_path,
    materialize_tier2_or_budget, materialize_tier3_trace, verify_target_terms_on_concrete_env,
};

fn provider_tier_allows_symbolic_sat(provider_tier: ProviderModelTier) -> bool {
    !matches!(
        provider_tier,
        ProviderModelTier::UninterpretedCongruence
            | ProviderModelTier::PointRefined
            | ProviderModelTier::ContractOverApprox
    )
}

fn smt_sum_many(terms: &[String]) -> String {
    match terms {
        [] => "0".to_string(),
        [only] => only.clone(),
        many => format!("(+ {})", many.join(" ")),
    }
}

fn find_emitter_var_by_tag(value_queries: &[String], frame_id: u64, tag: &str) -> Option<String> {
    let prefix = format!("{DOGWOOD_EXT_PREFIX}{frame_id}_{tag}_");
    value_queries
        .iter()
        .find(|sym| {
            sym.strip_prefix(&prefix)
                .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
        })
        .cloned()
}

/// 判定事件签名是否匹配动作字符串（支持 `Ns::Action::"Act"` 与可选 `::kind` 后缀）。
pub fn sig_matches_action_spec(sig: &EventSigInfo, spec: &str) -> bool {
    let full_action = if sig.namespace.is_empty() {
        format!("\"{}\"", sig.action)
    } else {
        format!("{}::\"{}\"", sig.namespace.join("::"), sig.action)
    };
    let full_with_kind = format!("{full_action}::{}", sig.kind);
    spec == full_action || spec == full_with_kind || spec == sig.action
}

/// 在单条原始迹上以实际掩码与期望隔离掩码执行双掩码差分检查（缺陷 #3，落实 m-4）。
pub async fn solve_cross_partition_bleed(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    expected_keys: &[Vec<String>],
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let provider_tier = env_provider_tier(bundle, env_bundle, config);
    if expected_keys.is_empty() || bundle.executable_leaves().is_empty() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        });
    }

    let mut universe =
        EventUniverse::build_with_extra_fields(&[bundle, bundle], env_bundle.env(), expected_keys);
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let mut iso_pks = universe.side_partition_keys[0].clone();
    let mut has_unlogged_key = false;
    for key in expected_keys {
        if universe.tracked_fields.contains_key(key) {
            if !iso_pks.contains(key) {
                iso_pks.push(key.clone());
            }
        } else {
            has_unlogged_key = true;
        }
    }
    universe.side_partition_keys[1] = iso_pks;
    universe.side_unlogged_isolation[1] = has_unlogged_key;

    if !has_unlogged_key {
        let partitioned_isolated = config.engine_mode == EngineMode::Partitioned
            && bundle.engine_mode() == EngineMode::Partitioned
            && universe.side_partition_keys[0] == universe.side_partition_keys[1];
        let is_sym_pin = |pin: &EventPin| {
            pin.root() == EventPinRoot::Context
                || matches!(
                    (pin.root(), pin.target_path()),
                    (EventPinRoot::Scope, [s]) if s == "principal" || s == "resource"
                )
        };
        let global_relativized_isolated = config.engine_mode == EngineMode::Global
            && bundle.engine_mode() == EngineMode::Global
            && config.mirror == MirrorMode::Strict
            && config.clock != ClockDiscipline::Arrival
            && bundle.executable_leaves().iter().all(|l| l.relativized)
            && expected_keys.iter().all(|key| {
                bundle
                    .lowered()
                    .partition_keys()
                    .iter()
                    .any(|pk| pk.field_path == *key)
                    && universe.signatures.iter().all(|sig| {
                        !sig.side_valid.first().copied().unwrap_or(false)
                            || (sig.fields.contains_key(key)
                                && sig.side_pins.first().is_some_and(|pins| {
                                    pins.iter()
                                        .any(|p| p.field_path() == key.as_slice() && is_sym_pin(p))
                                }))
                    })
            });
        if partitioned_isolated || global_relativized_isolated {
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(
                    config,
                    provider_tier,
                    TierLevel::Tier2ExactDecidable,
                ),
            });
        }
    }

    let mut extra_ctx = collect_pin_context_paths(&universe);
    for key in expected_keys {
        extra_ctx.insert(key.clone());
    }
    let mut lhs_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), true);
    let mut rhs_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), true);

    let lhs_dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_actual");
    let rhs_dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_iso");
    lhs_plan.asserts.push(term_factory::eq(
        Term::Var(TermVar {
            id: SmolStr::new(&lhs_dec_id),
            ty: TermType::Bool,
        }),
        env_bundle.decision_term(config.decision_mode).clone(),
    ));
    rhs_plan.asserts.push(term_factory::eq(
        Term::Var(TermVar {
            id: SmolStr::new(&rhs_dec_id),
            ty: TermType::Bool,
        }),
        env_bundle.decision_term(config.decision_mode).clone(),
    ));

    let lhs_cap = capture_cedar_block(
        env_bundle.build_query_asserts(lhs_plan.asserts.clone()),
        env_bundle.symenv(),
    )
    .await?;
    let rhs_cap = capture_cedar_block(
        env_bundle.build_query_asserts(rhs_plan.asserts.clone()),
        env_bundle.symenv(),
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
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let mut builtins = BTreeSet::new();
    let lhs_items = rename_cedar_block(&lhs_cap.items, "", &mut builtins);
    let rhs_items = rename_cedar_block(&rhs_cap.items, "iso_", &mut builtins);
    let schema = bundle.augmented_schema().as_ref();
    let lhs_index = index_cedar_items_with_schema(&lhs_items, schema);
    let rhs_index = index_cedar_items_with_schema(&rhs_items, schema);
    let mut literal_entities = collect_literal_entities_from_items(&lhs_items, &lhs_index);
    literal_entities.extend(collect_literal_entities_from_items(&rhs_items, &rhs_index));

    let combined_prefix = format!("{}{}", render_items(&lhs_items), render_items(&rhs_items));
    let compiled_base = CompiledBaseScript::compile(&combined_prefix)?;
    let lhs_dec_smt = lhs_index
        .var_smt(&lhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 actual 决策锚".into()))?;
    let rhs_dec_smt = rhs_index
        .var_smt(&rhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 iso 决策锚".into()))?;
    let diff_assert = format!("(not (= {lhs_dec_smt} {rhs_dec_smt}))");

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let outcome = if let Some((schedule, bcert, _notes)) = compute_extended_flat_schedule(
        bundle.executable_leaves(),
        Some(&universe),
        2,
        &[],
        0,
        config,
    ) {
        solve_bleed_tier2(
            &mut proxy,
            bundle,
            env_bundle,
            &universe,
            &lhs_plan,
            &lhs_index,
            &rhs_plan,
            &rhs_index,
            &literal_entities,
            &compiled_base,
            &diff_assert,
            expected_keys,
            has_unlogged_key,
            &schedule.stages,
            Some(bcert),
            provider_tier,
            config,
        )
        .await
    } else {
        let cert = classify_bundles_pair_for_query(
            bundle,
            bundle,
            Some(&universe),
            ComparisonKind::Equivalent,
            DeploymentSchedule::ColdStart,
            config,
        )?;
        let (k, tier_used, bound_cert) = match cert.fragment {
            Some(DecidableFragment::SmallTraceMem0 { complete_k, .. })
            | Some(DecidableFragment::HorizonDensityBounded { complete_k }) => (
                complete_k,
                TierLevel::Tier2ExactDecidable,
                cert.bound_certificate.clone(),
            ),
            _ => (
                config.max_history_k,
                TierLevel::Tier3BoundedK(config.max_history_k),
                Some(BoundCertificate::BoundedFallback {
                    max_history_k: config.max_history_k,
                }),
            ),
        };
        solve_bleed_tier3(
            &mut proxy,
            bundle,
            env_bundle,
            &universe,
            &lhs_plan,
            &lhs_index,
            &rhs_plan,
            &rhs_index,
            &literal_entities,
            &compiled_base,
            &diff_assert,
            expected_keys,
            has_unlogged_key,
            k,
            tier_used,
            bound_cert,
            provider_tier,
            config,
        )
        .await
    };

    proxy.clean_up().await;
    outcome
}

#[allow(clippy::too_many_arguments)]
async fn solve_bleed_tier2(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    lhs_plan: &CedarAnchorPlan,
    lhs_index: &CedarScriptIndex,
    rhs_plan: &CedarAnchorPlan,
    rhs_index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    compiled_base: &CompiledBaseScript,
    diff_assert: &str,
    expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
    stages: &[usize],
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let logged_keys: Vec<Vec<String>> = expected_keys
        .iter()
        .filter(|k| universe.tracked_fields.contains_key(*k))
        .cloned()
        .collect();
    for &num_slots in stages {
        let (res, meta, keep_vars) = run_bleed_tier2_stage(
            proxy,
            bundle,
            env_bundle,
            universe,
            lhs_plan,
            lhs_index,
            rhs_plan,
            rhs_index,
            literal_entities,
            compiled_base,
            diff_assert,
            expected_keys,
            has_unlogged_key,
            num_slots,
            None,
            config,
        )
        .await?;
        match res {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let mut map = values_to_map(&extracted_values);
                let mut raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                let mut used_meta = meta;
                let mut used_keep_vars = keep_vars;
                if tier2_total_history(&used_meta, &map)
                    > config.replay_budget.max_replay_events as u128
                {
                    let cap = config.replay_budget.max_replay_events as u64;
                    let (sr, sm, skv) = run_bleed_tier2_stage(
                        proxy,
                        bundle,
                        env_bundle,
                        universe,
                        lhs_plan,
                        lhs_index,
                        rhs_plan,
                        rhs_index,
                        literal_entities,
                        compiled_base,
                        diff_assert,
                        expected_keys,
                        has_unlogged_key,
                        num_slots,
                        Some(cap),
                        config,
                    )
                    .await?;
                    if let ProxyCheckResult::Sat {
                        extracted_values: sv,
                        ..
                    } = sr
                    {
                        map = values_to_map(&sv);
                        raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                        used_meta = sm;
                        used_keep_vars = skv;
                    }
                }
                let cedar = decode_cedar_state(
                    &raw_model,
                    &map,
                    lhs_plan,
                    lhs_index,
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
                        if !provider_tier_allows_symbolic_sat(provider_tier) {
                            return Ok(CheckOutcome::Unknown {
                                reason: format!(
                                    "保守回退：{provider_tier:?} 下跨分区状态泄漏超重放预算模型（required_len={required_len}）无法复核外部 Provider 语义"
                                ),
                            });
                        }
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
                            )
                            .with_bound_certificate(bound_cert),
                            required_len,
                            reason: "跨分区状态泄漏重数模型超过重放预算".into(),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(events) => {
                        let keep_mask = has_unlogged_key.then(|| {
                            decode_tier2_unlogged_keep_mask(
                                &used_meta,
                                &used_keep_vars,
                                &map,
                                config,
                            )
                        });
                        return replay_bleed_trace(
                            bundle,
                            &events,
                            &logged_keys,
                            has_unlogged_key,
                            keep_mask.as_deref(),
                            provider_tier,
                            config,
                        );
                    }
                }
            }
        }
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable)
            .with_bound_certificate(bound_cert),
    })
}

#[allow(clippy::too_many_arguments)]
async fn run_bleed_tier2_stage(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    lhs_plan: &CedarAnchorPlan,
    lhs_index: &CedarScriptIndex,
    rhs_plan: &CedarAnchorPlan,
    rhs_index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    compiled_base: &CompiledBaseScript,
    diff_assert: &str,
    expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
    num_slots: usize,
    max_hist_override: Option<u64>,
    config: &AnalysisConfig,
) -> Result<(ProxyCheckResult, Tier2EncodedMeta, Vec<Option<String>>)> {
    proxy.reset_frame_state();
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(lhs_plan, lhs_index, literal_entities, &mut em);
    let lhs_bridge = CedarBridge::build(lhs_plan, lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(rhs_plan, rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        env_bundle,
        lhs_plan,
        lhs_index,
        &lhs_bridge,
        env_bundle,
        rhs_plan,
        rhs_index,
        &rhs_bridge,
        literal_entities,
        &mut em,
    );
    em.assert(diff_assert.to_string());
    let meta = encode_tier2_flat_multiplicity(
        &[(bundle, &lhs_bridge), (bundle, &rhs_bridge)],
        universe,
        num_slots,
        max_hist_override,
        config,
        &mut em,
    );
    let keep_vars = if has_unlogged_key {
        (0..meta.slots.len())
            .map(|l| {
                find_emitter_var_by_tag(
                    &em.value_queries,
                    frame.frame_id,
                    &format!("t2_ulk_s1_l{l}"),
                )
            })
            .collect()
    } else {
        Vec::new()
    };
    constrain_current_slot_context_keys(
        &meta.current_slot,
        &lhs_bridge,
        universe,
        expected_keys,
        config.mirror,
        &mut em,
    );
    let prov_bindings = emit_provider_constraints(
        &[
            (bundle, &lhs_bridge, lhs_index),
            (bundle, &rhs_bridge, rhs_index),
        ],
        None,
        config,
        &mut em,
    );
    assert_provider_bindings_no_error(&prov_bindings, &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            },
            meta,
            keep_vars,
        ));
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    let res = proxy.execute_compiled_frame(compiled_base, &frame).await?;
    Ok((res, meta, keep_vars))
}

#[allow(clippy::too_many_arguments)]
async fn solve_bleed_tier3(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    lhs_plan: &CedarAnchorPlan,
    lhs_index: &CedarScriptIndex,
    rhs_plan: &CedarAnchorPlan,
    rhs_index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    compiled_base: &CompiledBaseScript,
    diff_assert: &str,
    expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
    history_k: usize,
    tier_used: TierLevel,
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let logged_keys: Vec<Vec<String>> = expected_keys
        .iter()
        .filter(|k| universe.tracked_fields.contains_key(*k))
        .cloned()
        .collect();
    proxy.reset_frame_state();
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(lhs_plan, lhs_index, literal_entities, &mut em);
    let lhs_bridge = CedarBridge::build(lhs_plan, lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(rhs_plan, rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        env_bundle,
        lhs_plan,
        lhs_index,
        &lhs_bridge,
        env_bundle,
        rhs_plan,
        rhs_index,
        &rhs_bridge,
        literal_entities,
        &mut em,
    );
    em.assert(diff_assert.to_string());
    let meta: Tier3EncodedMeta = encode_tier3_bounded(
        &[(bundle, &lhs_bridge), (bundle, &rhs_bridge)],
        universe,
        history_k,
        DeploymentSchedule::ColdStart,
        config,
        &mut em,
    );
    let keep_vars: Vec<Option<String>> = if has_unlogged_key {
        let hist_len = meta.slots.len().saturating_sub(1);
        (0..hist_len)
            .map(|j| {
                find_emitter_var_by_tag(
                    &em.value_queries,
                    frame.frame_id,
                    &format!("t3_ulk_s1_{j}"),
                )
            })
            .collect()
    } else {
        Vec::new()
    };
    if let Some(last) = meta.slots.last() {
        constrain_current_slot_context_keys(
            &last.event_slot,
            &lhs_bridge,
            universe,
            expected_keys,
            config.mirror,
            &mut em,
        );
    }
    if config.tier2.platform_contract.is_any_enabled() {
        crate::verifier::emit_tier3_platform_contract_axioms(
            &meta, universe, None, config, &mut em,
        );
    }
    let prov_bindings = emit_provider_constraints(
        &[
            (bundle, &lhs_bridge, lhs_index),
            (bundle, &rhs_bridge, rhs_index),
        ],
        None,
        config,
        &mut em,
    );
    assert_provider_bindings_no_error(&prov_bindings, &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok(CheckOutcome::Unknown {
            reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    match proxy.execute_compiled_frame(compiled_base, &frame).await? {
        ProxyCheckResult::Unsat { .. } => Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, tier_used)
                .with_bound_certificate(bound_cert),
        }),
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown { reason }),
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let cedar = decode_cedar_state(
                raw_model,
                &map,
                lhs_plan,
                lhs_index,
                literal_entities,
                bundle,
                env_bundle,
            )?;
            let vs = bundle.augmented_schema().as_ref();
            let events = materialize_tier3_trace(&meta, &map, &cedar, universe, vs, config.mirror)?;
            let keep_mask =
                has_unlogged_key.then(|| decode_tier3_unlogged_keep_mask(&meta, &keep_vars, &map));
            replay_bleed_trace(
                bundle,
                &events,
                &logged_keys,
                has_unlogged_key,
                keep_mask.as_deref(),
                provider_tier,
                config,
            )
        }
    }
}

fn sig_declares_field_side0(sig: &EventSigInfo, path: &[String]) -> bool {
    sig.side_field_sorts
        .get(&0)
        .map_or_else(|| sig.fields.contains_key(path), |m| m.contains_key(path))
}

fn sig_context_pin_target<'a>(
    sig: &'a EventSigInfo,
    side_idx: usize,
    field: &[String],
) -> Option<&'a [String]> {
    sig.side_pins.get(side_idx).and_then(|pins| {
        pins.iter().find_map(|pin| {
            (pin.root() == EventPinRoot::Context && pin.field_path() == field)
                .then(|| pin.target_path())
        })
    })
}

fn prefer_int2bv_for_symval(val: &SymVal, em: &mut SmtEmitter) {
    match &val.payload {
        SymPayload::Int { smt, .. } | SymPayload::Decimal(smt) => {
            em.prefer_int2bv_bridge(smt);
        }
        _ => {}
    }
}

fn prefer_int2bv_for_bridge(plan: &CedarAnchorPlan, bridge: &CedarBridge, em: &mut SmtEmitter) {
    for path in plan.context_paths.keys() {
        prefer_int2bv_for_symval(&bridge.resolve_context_path(path), em);
    }
    for path in plan.scope_paths.keys() {
        prefer_int2bv_for_symval(&bridge.resolve_scope_path(path), em);
    }
}

fn is_symmetric_pin_local(pin: &EventPin) -> bool {
    match pin.root() {
        EventPinRoot::Context => true,
        EventPinRoot::Scope => matches!(
            pin.target_path(),
            [r] if r == "principal" || r == "resource"
        ),
    }
}

fn sig_shared_pin_for_field<'a>(
    sig: &'a EventSigInfo,
    valid_sides: &[usize],
    key: &[String],
) -> Option<&'a EventPin> {
    let [first, rest @ ..] = valid_sides else {
        return None;
    };
    let first_pins = sig.side_pins.get(*first)?;
    first_pins.iter().find(|pin| {
        pin.field_path() == key
            && rest.iter().all(|&other_idx| {
                sig.side_pins.get(other_idx).is_some_and(|other| {
                    other.iter().any(|q| {
                        q.field_path() == pin.field_path()
                            && q.root() == pin.root()
                            && q.target_path() == pin.target_path()
                    })
                })
            })
    })
}

fn is_implicit_scope_mirror_field(
    sig: &EventSigInfo,
    valid_sides: &[usize],
    key: &[String],
) -> bool {
    let is_scope_field = matches!(
        key,
        [name] if name == "callerPrincipal" || name == "callerResource"
    );
    if !is_scope_field || valid_sides.is_empty() {
        return false;
    }
    valid_sides.iter().all(|&s_idx| {
        let declared = sig
            .side_field_sorts
            .get(&s_idx)
            .map_or_else(|| sig.fields.contains_key(key), |m| m.contains_key(key));
        let has_any_pin = sig
            .side_pins
            .get(s_idx)
            .is_some_and(|pins| pins.iter().any(|p| p.field_path() == key));
        declared && !has_any_pin
    })
}

/// 若期望隔离键在当前决策事件的日志签名上存在对称 pin（或未 pin 的隐式 `callerPrincipal`/`callerResource` 镜像），
/// 则按 `mirror` 模式约束末端事件日志字段镜像请求；`MirrorMode::Unchecked` 下跳过全部镜像约束。
fn constrain_current_slot_context_keys(
    cur_slot: &SymEventSlot,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    expected_keys: &[Vec<String>],
    mirror: MirrorMode,
    em: &mut SmtEmitter,
) {
    if mirror == MirrorMode::Unchecked {
        return;
    }
    for key in expected_keys {
        let Some(fv) = cur_slot.fields.get(key) else {
            continue;
        };
        for &sig_id in &universe.current_decision_sigs {
            let Some(sig) = universe.signatures.get(sig_id) else {
                continue;
            };
            if !sig.fields.contains_key(key) {
                continue;
            }
            let valid_sides: Vec<usize> = sig
                .side_valid
                .iter()
                .enumerate()
                .filter_map(|(s_idx, &valid)| valid.then_some(s_idx))
                .collect();
            if valid_sides.is_empty() {
                continue;
            }
            let target = if let Some(pin) = sig_shared_pin_for_field(sig, &valid_sides, key) {
                if !is_symmetric_pin_local(pin) {
                    continue;
                }
                bridge.resolve_pin_target(pin)
            } else if is_implicit_scope_mirror_field(sig, &valid_sides, key) {
                if key.first().map(String::as_str) == Some("callerPrincipal") {
                    bridge.principal.clone()
                } else {
                    bridge.resource.clone()
                }
            } else {
                continue;
            };
            if target.is_statically_absent() || target.unsupported_reason().is_some() {
                continue;
            }
            prefer_int2bv_for_symval(&target, em);
            let is_sig = cur_slot.matches_sig(sig.id);
            let eq = mirror_eq_expr(&fv.as_sym_val(), &target, mirror);
            if eq == "true" {
                continue;
            }
            if is_sig == "true" {
                em.assert(eq);
            } else if is_sig != "false" {
                em.assert(format!("(=> {is_sig} {eq})"));
            }
        }
    }
}

fn decode_tier2_unlogged_keep_mask(
    meta: &Tier2EncodedMeta,
    keep_vars: &[Option<String>],
    extracted: &BTreeMap<String, String>,
    config: &AnalysisConfig,
) -> Vec<bool> {
    let current_ts = extracted
        .get(&meta.current_ts_var)
        .and_then(|s| decode_smt_int(s))
        .and_then(|v| i64::try_from(v).ok())
        .unwrap_or(0);
    let mut active_slots: Vec<(usize, u128, usize)> = Vec::new();
    let mut total_history: u128 = 0;
    for (idx, sv) in meta.slots.iter().enumerate() {
        let m = extracted
            .get(&sv.mult_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as u128)
            .unwrap_or(0);
        if m == 0 {
            continue;
        }
        let b = extracted
            .get(&sv.bucket_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as usize)
            .unwrap_or(0);
        total_history = total_history.saturating_add(m);
        active_slots.push((idx, m, b));
    }
    let mut tagged: Vec<(i64, usize, bool)> = Vec::with_capacity(total_history as usize);
    let mut strict_cursor_by_bucket: BTreeMap<usize, i128> = BTreeMap::new();
    for (slot_idx, m, b_idx) in active_slots {
        let Some(&bucket) = meta.buckets.get(b_idx) else {
            continue;
        };
        let keep = keep_vars
            .get(slot_idx)
            .and_then(Option::as_deref)
            .and_then(|var| extracted.get(var))
            .is_some_and(|s| s.trim() == "true");
        match config.clock {
            ClockDiscipline::StrictTicks => {
                let Tier2Bucket::AgeRange(r) = bucket else {
                    continue;
                };
                let max_valid_age = (current_ts as i128) - (i64::MIN as i128);
                let lo = (r.min_age as i128).max(1);
                let hi = (r.max_age as i128).min(max_valid_age);
                let cursor = strict_cursor_by_bucket.entry(b_idx).or_insert(lo);
                for _ in 0..m {
                    let age = (*cursor).min(hi);
                    *cursor += 1;
                    let ts = ((current_ts as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128)
                        as i64;
                    tagged.push((ts, slot_idx, keep));
                }
            }
            ClockDiscipline::Nondecreasing | ClockDiscipline::Arrival => {
                let ts = match bucket {
                    Tier2Bucket::AgeRange(r) => {
                        let max_valid = (current_ts as i128) - (i64::MIN as i128);
                        let age = (r.min_age as i128).min(max_valid);
                        ((current_ts as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128)
                            as i64
                    }
                    Tier2Bucket::FutureArrival => current_ts.saturating_add(1),
                };
                for _ in 0..m {
                    tagged.push((ts, slot_idx, keep));
                }
            }
        }
    }
    if config.clock != ClockDiscipline::Arrival {
        tagged.sort_by_key(|(ts, slot_idx, _)| (*ts, *slot_idx));
    }
    tagged.into_iter().map(|(_, _, k)| k).collect()
}

fn decode_tier3_unlogged_keep_mask(
    meta: &Tier3EncodedMeta,
    keep_vars: &[Option<String>],
    extracted: &BTreeMap<String, String>,
) -> Vec<bool> {
    let last_idx = meta.slots.len().saturating_sub(1);
    let mut out = Vec::with_capacity(last_idx);
    for (idx, sv) in meta.slots.iter().enumerate().take(last_idx) {
        let active = extracted
            .get(&sv.active_var)
            .is_some_and(|s| s.trim() == "true");
        if !active {
            continue;
        }
        let keep = keep_vars
            .get(idx)
            .and_then(Option::as_deref)
            .and_then(|var| extracted.get(var))
            .is_some_and(|s| s.trim() == "true");
        out.push(keep);
    }
    out
}

fn event_logged_field<'a>(ev: &'a Event, path: &[String]) -> Option<&'a Value> {
    for (p, v) in ev.logged_leaves() {
        if p == path && !v.is_null() {
            return Some(v);
        }
    }
    None
}

fn events_same_keys(a: &Event, b: &Event, keys: &[Vec<String>]) -> bool {
    for key in keys {
        match (event_logged_field(a, key), event_logged_field(b, key)) {
            (None, None) => {}
            (Some(va), Some(vb)) if va.dom_eq(vb) => {}
            _ => return false,
        }
    }
    true
}

fn replay_bleed_trace(
    bundle: &CompiledDogwoodBundle,
    events: &[Event],
    logged_expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
    unlogged_keep_mask: Option<&[bool]>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let Some(cur) = events.last() else {
        return Err(Error::ReplayMismatch {
            step: 0,
            detail: "跨分区泄漏候选迹为空".into(),
        });
    };
    let mut iso_events: Vec<Event> = Vec::with_capacity(events.len());
    for (i, ev) in events[..events.len() - 1].iter().enumerate() {
        let keep_unlogged = !has_unlogged_key
            || unlogged_keep_mask.is_some_and(|mask| mask.get(i).copied().unwrap_or(false));
        if keep_unlogged && events_same_keys(ev, cur, logged_expected_keys) {
            iso_events.push(ev.clone());
        }
    }
    iso_events.push(cur.clone());

    let verifier = ReplayVerifier::new(config.clone());
    let empty_leaves = BTreeMap::new();
    let spec_full = ReplaySideSpec {
        label: "actual_trace",
        lowered: bundle.lowered(),
        engine_mode: bundle.engine_mode(),
        expected_decision: None,
        expect_error: false,
        expected_leaves: &empty_leaves,
    };
    let spec_iso = ReplaySideSpec {
        label: "isolated_subtrace",
        lowered: bundle.lowered(),
        engine_mode: bundle.engine_mode(),
        expected_decision: None,
        expect_error: false,
        expected_leaves: &empty_leaves,
    };
    let run_full = verifier.verify_sides(&[spec_full], DeploymentSchedule::ColdStart, events)?;
    let run_iso = verifier.verify_sides(&[spec_iso], DeploymentSchedule::ColdStart, &iso_events)?;
    let d_full = run_full.witness.verdicts[0].decision;
    let d_iso = run_iso.witness.verdicts[0].decision;
    if provider_tier == ProviderModelTier::ContractOverApprox {
        return Ok(external_provider_symbolic_sat(
            config,
            provider_tier,
            TierLevel::Tier3BoundedK(events.len().saturating_sub(1)),
            DeploymentSchedule::ColdStart,
            None,
            events.len() as u128,
            &format!(
                "跨分区状态泄漏重放缺少外部 ProviderResolver（resolver = None，d_full={d_full}, d_iso={d_iso}），不可标为 VerifiedReplay"
            ),
        ));
    }
    if d_full == d_iso {
        if provider_tier == ProviderModelTier::UninterpretedCongruence {
            return Ok(CheckOutcome::Unknown {
                reason: "ProviderModelTier::UninterpretedCongruence 单次原生复核下实际迹与隔离迹裁决相同".into(),
            });
        }
        return Err(Error::ReplayMismatch {
            step: events.len() - 1,
            detail: format!("跨分区状态泄漏重放两侧裁决相同（均为 {d_full}）"),
        });
    }
    let mut witness = run_full.witness;
    witness.verdicts.push(run_iso.witness.verdicts[0].clone());
    Ok(CheckOutcome::Counterexample { witness })
}

/// 时序信息流周界查询规格（对应 $I_{\rm flow}$ 与可选身份委托时序检查）。
#[derive(Debug, Clone)]
pub struct FlowQuerySpec {
    pub untrusted_sources: Vec<String>,
    pub trusted_approvals: Vec<String>,
    pub critical_params: Vec<Vec<String>>,
    pub approval_lifetime_secs: Option<u64>,
    pub expected_isolation_keys: Vec<Vec<String>>,
    /// 可选附加 Cedar 目标合取项（默认自动包含当前环境的 `decision_term`）。
    pub extra_cedar_terms: Vec<Term>,
    /// 身份委托场景要求历史审批/委托事件的发起主体属于受信任组织集合（空则不限）。
    pub approval_trusted_orgs: Vec<String>,
    /// 配合 `approval_trusted_orgs` 的平台认证组织属性路径。
    pub approval_trusted_org_attr: Option<String>,
}

/// 单个历史审批/委托槽对应的静态决策 Cedar 块（用于核验决策类审批事件本身获得 `Allow`）。
struct CapturedApprovalCedarBlock<'a> {
    env_bundle: &'a CompiledEnvBundle,
    plan: CedarAnchorPlan,
    index: CedarScriptIndex,
    dec_id: String,
}

/// 单个审批 `RequestEnv` 的捕获结果：保留静态短路 UNSAT 标记以防缺失分支被误判为 `true`。
enum CapturedApprovalEnvBlock<'a> {
    ShortCircuitedUnsat,
    Captured(Box<CapturedApprovalCedarBlock<'a>>),
}

type SlotApprovalBlocks<'a> = BTreeMap<usize, Vec<CapturedApprovalEnvBlock<'a>>>;

struct ApprovalEnvTemplate<'a> {
    env_bundle: &'a CompiledEnvBundle,
    plan: CedarAnchorPlan,
    items: Vec<TopLevelItem>,
    dec_id: String,
}

enum ApprovalEnvTemplateEntry<'a> {
    ShortCircuitedUnsat,
    Captured(Box<ApprovalEnvTemplate<'a>>),
}

type ApprovalEnvTemplates<'a> = BTreeMap<usize, Vec<ApprovalEnvTemplateEntry<'a>>>;

struct ApprovalSlotCache<'a> {
    templates: Option<ApprovalEnvTemplates<'a>>,
    combined: String,
    builtins: BTreeSet<String>,
    all_literals: BTreeSet<(String, String)>,
    per_slot: Vec<SlotApprovalBlocks<'a>>,
    appended_any: bool,
    compiled: Option<CompiledBaseScript>,
    unsupported_reason: Option<String>,
}

struct SigApprovalMirrors {
    principal_fields: Vec<Vec<String>>,
    resource_fields: Vec<Vec<String>>,
    context_pins: Vec<(Vec<String>, Vec<String>)>,
}

enum ApprovalDenyBypassVar {
    ScopeMissing(String),
    PreCedarDeny(String),
}

struct SlotApprovalBridgeResult {
    dec_by_sig: BTreeMap<usize, String>,
    trusted_dec_by_sig: BTreeMap<usize, String>,
    env_sel_vars: BTreeMap<usize, String>,
    deny_bypass_vars: BTreeMap<usize, ApprovalDenyBypassVar>,
    has_uncomp_provider: bool,
}

enum DecodedApprovalSlotKind {
    Full(Box<DecodedCedarState>),
    ScopeOnly {
        principal_ty: String,
        resource_ty: String,
    },
    ClearScope,
    MalformedEntity,
}

struct DecodedApprovalSlot<'a> {
    sig_id: usize,
    slot: &'a SymEventSlot,
    is_denied: bool,
    kind: DecodedApprovalSlotKind,
}

/// 验证 $I_{\rm flow}$ 周界越界：检查是否存在放行迹满足不可信源未经有效绑定审批直达高敏汇。
pub async fn solve_flow_perimeter_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    spec: &FlowQuerySpec,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let provider_tier = env_provider_tier(bundle, env_bundle, config);
    let mut extra_fields: Vec<Vec<String>> = spec.expected_isolation_keys.clone();
    extra_fields.extend(spec.critical_params.iter().cloned());
    extra_fields.push(vec!["callerPrincipal".to_string()]);
    extra_fields.push(vec!["callerResource".to_string()]);
    let universe =
        EventUniverse::build_with_extra_fields(&[bundle], env_bundle.env(), &extra_fields);
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let source_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| {
            spec.untrusted_sources
                .iter()
                .any(|a| sig_matches_action_spec(s, a))
        })
        .map(|s| s.id)
        .collect();
    if !spec.untrusted_sources.is_empty() && source_sigs.is_empty() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
        });
    }
    let approval_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| {
            spec.trusted_approvals
                .iter()
                .any(|a| sig_matches_action_spec(s, a))
        })
        .map(|s| s.id)
        .collect();

    // 所有决策类审批/委托动作（`sig.is_decision`）均要求获准 `Allow`：即使零 `permit` 规则
    // （Cedar 默认拒绝）或全部环境折叠为 `false`，也必须标记 `requires_allow = true`（`ap_allow = false`）；
    // 仅非决策类审计/清洗事件要求合规入库。收集全部可能放行的 `RequestEnv`；
    // 若任一环境决策依赖时序叶，则保守标记 `approval_has_temporal_decision`。
    let temporal_leaf_ids = collect_bundle_temporal_leaf_ids(bundle);
    let mut approval_permit_envs: BTreeMap<usize, Vec<&CompiledEnvBundle>> = BTreeMap::new();
    let mut approval_has_temporal_decision = false;
    for &sig_id in &approval_sigs {
        let sig = &universe.signatures[sig_id];
        let (requires_allow, matching_envs) = find_approval_permit_envs(bundle, sig);
        if requires_allow {
            if matching_envs.iter().any(|ap_env| {
                term_references_temporal_leaf(
                    ap_env.decision_term(config.decision_mode),
                    &ap_env.symenv().request.context,
                    Some(&temporal_leaf_ids),
                )
            }) {
                approval_has_temporal_decision = true;
            }
            approval_permit_envs.insert(sig_id, matching_envs);
        }
    }

    let mut extra_ctx = collect_pin_context_paths(&universe);
    for p in &spec.critical_params {
        extra_ctx.insert(p.clone());
    }
    for k in &spec.expected_isolation_keys {
        extra_ctx.insert(k.clone());
    }
    let anchor_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), false);
    let mut target_terms = vec![env_bundle.decision_term(config.decision_mode).clone()];
    target_terms.extend(spec.extra_cedar_terms.iter().cloned());
    let mut all_extra = target_terms.clone();
    all_extra.extend(anchor_plan.asserts.clone());
    let asserts = env_bundle.build_query_asserts(all_extra);

    let captured = capture_cedar_block(asserts, env_bundle.symenv()).await?;
    if let Some(reason) = captured.short_circuited_unsupported {
        return Ok(CheckOutcome::Unknown { reason });
    }
    if captured.short_circuited_unsat {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index =
        index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
    let mut literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    for org in &spec.approval_trusted_orgs {
        if let Ok(uid) = EntityUid::from_str(org) {
            literal_entities.insert((
                uid.type_name().to_string(),
                uid.id().unescaped().to_string(),
            ));
        }
    }
    let cedar_prefix = render_items(&clean_items);
    let base_compiled = CompiledBaseScript::compile(&cedar_prefix)?;

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let extra_windows: Vec<u64> = spec.approval_lifetime_secs.into_iter().collect();
    let extra_features = 1 + usize::from(!spec.untrusted_sources.is_empty());

    let outcome = if let Some((schedule, bcert, _notes)) = compute_extended_flat_schedule(
        bundle.executable_leaves(),
        Some(&universe),
        1,
        &extra_windows,
        extra_features,
        config,
    ) {
        if spec.untrusted_sources.is_empty() {
            solve_flow_tier2(
                &mut proxy,
                bundle,
                env_bundle,
                &universe,
                &anchor_plan,
                &cedar_index,
                &literal_entities,
                &cedar_prefix,
                &base_compiled,
                &builtins,
                &target_terms,
                spec,
                &approval_sigs,
                &approval_permit_envs,
                approval_has_temporal_decision,
                &schedule.stages,
                Some(bcert),
                provider_tier,
                config,
            )
            .await
        } else {
            solve_flow_tier2_tainted(
                &mut proxy,
                bundle,
                env_bundle,
                &universe,
                &anchor_plan,
                &cedar_index,
                &literal_entities,
                &cedar_prefix,
                &base_compiled,
                &builtins,
                &target_terms,
                spec,
                &source_sigs,
                &approval_sigs,
                &approval_permit_envs,
                approval_has_temporal_decision,
                &schedule.stages,
                Some(bcert),
                provider_tier,
                config,
            )
            .await
        }
    } else {
        let pols = if spec.extra_cedar_terms.is_empty() {
            scan_bundle_leaf_polarities(bundle, false)
        } else {
            all_leaves_bipolar(bundle.executable_leaves())
        };
        let cert = classify_bundle_for_query(bundle, Some(&universe), &pols, config)?;
        let (k_max, tier_used, bound_cert) = match cert.fragment {
            Some(DecidableFragment::SmallTraceMem0 {
                expanded_occurrences_m,
                switch_offset_s,
                complete_k,
            }) if !approval_has_temporal_decision => {
                let extra_src = usize::from(!spec.untrusted_sources.is_empty());
                let eff_k = complete_k.saturating_add(extra_src);
                (
                    eff_k,
                    TierLevel::Tier2ExactDecidable,
                    Some(BoundCertificate::SmallTraceMem0 {
                        expanded_occurrences_m: expanded_occurrences_m.saturating_add(extra_src),
                        switch_offset_s,
                        complete_k: eff_k,
                    }),
                )
            }
            Some(DecidableFragment::HorizonDensityBounded { complete_k }) => {
                let covers_query = spec.untrusted_sources.is_empty()
                    && spec
                        .approval_lifetime_secs
                        .is_none_or(|w| u128::from(w) <= cert.horizon_secs.unwrap_or(0));
                if covers_query {
                    (
                        complete_k,
                        TierLevel::Tier2ExactDecidable,
                        cert.bound_certificate.clone(),
                    )
                } else {
                    (
                        complete_k,
                        TierLevel::Tier3BoundedK(complete_k),
                        Some(BoundCertificate::BoundedFallback {
                            max_history_k: complete_k,
                        }),
                    )
                }
            }
            _ => {
                let k = config.max_history_k.max(2);
                (
                    k,
                    TierLevel::Tier3BoundedK(k),
                    Some(BoundCertificate::BoundedFallback { max_history_k: k }),
                )
            }
        };
        solve_flow_tier3(
            &mut proxy,
            bundle,
            env_bundle,
            &universe,
            &anchor_plan,
            &cedar_index,
            &literal_entities,
            &cedar_prefix,
            &base_compiled,
            &builtins,
            &target_terms,
            spec,
            &source_sigs,
            &approval_sigs,
            &approval_permit_envs,
            approval_has_temporal_decision,
            k_max,
            tier_used,
            bound_cert,
            provider_tier,
            config,
        )
        .await
    };

    proxy.clean_up().await;
    outcome
}

fn slot_matches_any_sig(slot: &SymEventSlot, sigs: &[usize]) -> String {
    let parts: Vec<String> = sigs.iter().map(|&id| slot.matches_sig(id)).collect();
    let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
    smt_or_many(&refs)
}

fn find_approval_permit_envs<'a>(
    bundle: &'a CompiledDogwoodBundle,
    sig: &EventSigInfo,
) -> (bool, Vec<&'a CompiledEnvBundle>) {
    if !sig.is_decision {
        return (false, Vec::new());
    }
    let mut matched = Vec::new();
    for env_b in bundle.envs() {
        if !sig_matches_action_spec(sig, &env_b.env_summary().action) {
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
    (true, matched)
}

fn collect_bundle_temporal_leaf_ids(bundle: &CompiledDogwoodBundle) -> BTreeSet<&str> {
    bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .chain(bundle.lowered().temporal_fields().map(|f| f.id.as_str()))
        .chain(
            bundle
                .lowered()
                .nonrelativized_temporal_fields()
                .map(|f| f.id.as_str()),
        )
        .collect()
}

fn term_references_temporal_leaf(
    term: &Term,
    ctx_term: &Term,
    leaf_ids: Option<&BTreeSet<&str>>,
) -> bool {
    let mut visited = BTreeSet::new();
    term_references_temporal_leaf_rec(term, ctx_term, leaf_ids, &mut visited)
}

fn term_references_temporal_leaf_rec(
    term: &Term,
    ctx_term: &Term,
    leaf_ids: Option<&BTreeSet<&str>>,
    visited: &mut BTreeSet<usize>,
) -> bool {
    if !visited.insert(std::ptr::from_ref(term) as usize) {
        return false;
    }
    if term == ctx_term {
        return leaf_ids.is_none_or(|ids| !ids.is_empty());
    }
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => match leaf_ids {
            Some(ids) => ids.contains(attr.as_str()),
            None => attr.contains("__temporal_"),
        },
        Term::App { args, .. } => args
            .iter()
            .any(|a| term_references_temporal_leaf_rec(a, ctx_term, leaf_ids, visited)),
        Term::Some(inner) => term_references_temporal_leaf_rec(inner, ctx_term, leaf_ids, visited),
        Term::Set { elts, .. } => elts
            .iter()
            .any(|e| term_references_temporal_leaf_rec(e, ctx_term, leaf_ids, visited)),
        Term::Record(rec) => rec
            .values()
            .any(|v| term_references_temporal_leaf_rec(v, ctx_term, leaf_ids, visited)),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => false,
    }
}

impl<'a> ApprovalSlotCache<'a> {
    fn new(
        base_prefix: &str,
        base_builtins: &BTreeSet<String>,
        base_literals: &BTreeSet<(String, String)>,
    ) -> Self {
        Self {
            templates: None,
            combined: base_prefix.to_string(),
            builtins: base_builtins.clone(),
            all_literals: base_literals.clone(),
            per_slot: Vec::new(),
            appended_any: false,
            compiled: None,
            unsupported_reason: None,
        }
    }

    /// 按 `(sig_id, env_idx)` 仅执行一次 `CedarSymCompiler` 捕获，并跨扩槽阶段增量 `rename_cedar_block` 实例化。
    #[allow(clippy::too_many_arguments)]
    async fn ensure_slots(
        &mut self,
        bundle: &CompiledDogwoodBundle,
        universe: &EventUniverse,
        approval_permit_envs: &BTreeMap<usize, Vec<&'a CompiledEnvBundle>>,
        approval_has_temporal: bool,
        num_check_slots: usize,
        config: &AnalysisConfig,
    ) -> Result<()> {
        if self.per_slot.len() >= num_check_slots {
            return Ok(());
        }
        if approval_permit_envs.is_empty() || approval_has_temporal {
            self.per_slot.resize_with(num_check_slots, BTreeMap::new);
            return Ok(());
        }
        if self.templates.is_none() {
            let extra_ctx = collect_pin_context_paths(universe);
            let mut captured_map: ApprovalEnvTemplates<'a> = BTreeMap::new();
            for (&sig_id, ap_envs) in approval_permit_envs {
                let mut entries = Vec::with_capacity(ap_envs.len());
                for (env_idx, &ap_env) in ap_envs.iter().enumerate() {
                    let dec_term = ap_env.decision_term(config.decision_mode);
                    if *dec_term == Term::from(false) {
                        entries.push(ApprovalEnvTemplateEntry::ShortCircuitedUnsat);
                        continue;
                    }
                    let mut plan =
                        build_cedar_anchor_plan(bundle, ap_env, &extra_ctx, &BTreeSet::new(), true);
                    let dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}apdec_{sig_id}_{env_idx}");
                    plan.asserts.push(term_factory::eq(
                        Term::Var(TermVar {
                            id: SmolStr::new(&dec_id),
                            ty: TermType::Bool,
                        }),
                        dec_term.clone(),
                    ));
                    let cap = capture_cedar_block(
                        ap_env.build_query_asserts(plan.asserts.clone()),
                        ap_env.symenv(),
                    )
                    .await?;
                    if let Some(reason) = cap.short_circuited_unsupported {
                        self.unsupported_reason = Some(reason);
                        return Ok(());
                    }
                    if cap.short_circuited_unsat {
                        entries.push(ApprovalEnvTemplateEntry::ShortCircuitedUnsat);
                        continue;
                    }
                    entries.push(ApprovalEnvTemplateEntry::Captured(Box::new(
                        ApprovalEnvTemplate {
                            env_bundle: ap_env,
                            plan,
                            items: cap.items,
                            dec_id,
                        },
                    )));
                }
                captured_map.insert(sig_id, entries);
            }
            self.templates = Some(captured_map);
        }
        let Some(templates) = self.templates.as_ref() else {
            return Ok(());
        };
        let schema = bundle.augmented_schema().as_ref();
        let mut grew_script = false;
        for slot_pos in self.per_slot.len()..num_check_slots {
            let mut slot_map: SlotApprovalBlocks<'a> = BTreeMap::new();
            for (&sig_id, entries) in templates {
                let mut env_blocks = Vec::with_capacity(entries.len());
                for (env_idx, entry) in entries.iter().enumerate() {
                    match entry {
                        ApprovalEnvTemplateEntry::ShortCircuitedUnsat => {
                            env_blocks.push(CapturedApprovalEnvBlock::ShortCircuitedUnsat);
                        }
                        ApprovalEnvTemplateEntry::Captured(tpl) => {
                            let prefix = format!("ap{slot_pos}_{sig_id}_{env_idx}_");
                            let items = rename_cedar_block(&tpl.items, &prefix, &mut self.builtins);
                            let idx = index_cedar_items_with_schema(&items, schema);
                            let lits = collect_literal_entities_from_items(&items, &idx);
                            self.all_literals.extend(lits);
                            let rendered = render_items(&items);
                            if !rendered.is_empty() {
                                self.combined.push_str(&rendered);
                                self.appended_any = true;
                                grew_script = true;
                            }
                            env_blocks.push(CapturedApprovalEnvBlock::Captured(Box::new(
                                CapturedApprovalCedarBlock {
                                    env_bundle: tpl.env_bundle,
                                    plan: tpl.plan.clone(),
                                    index: idx,
                                    dec_id: tpl.dec_id.clone(),
                                },
                            )));
                        }
                    }
                }
                slot_map.insert(sig_id, env_blocks);
            }
            self.per_slot.push(slot_map);
        }
        if grew_script && self.appended_any {
            self.compiled = Some(CompiledBaseScript::compile(&self.combined)?);
        }
        Ok(())
    }
}

fn collect_approval_sig_mirrors(sig: &EventSigInfo, mirror: MirrorMode) -> SigApprovalMirrors {
    let mut out = SigApprovalMirrors {
        principal_fields: Vec::new(),
        resource_fields: Vec::new(),
        context_pins: Vec::new(),
    };
    if mirror == MirrorMode::Unchecked {
        return out;
    }
    let pins = sig.side_pins.first().map(Vec::as_slice).unwrap_or(&[]);
    for pin in pins {
        match pin.root() {
            EventPinRoot::Context => {
                out.context_pins
                    .push((pin.field_path().to_vec(), pin.target_path().to_vec()));
            }
            EventPinRoot::Scope => match pin.target_path() {
                [r] if r == "principal" => {
                    out.principal_fields.push(pin.field_path().to_vec());
                }
                [r] if r == "resource" => {
                    out.resource_fields.push(pin.field_path().to_vec());
                }
                // 非对称作用域 pin（如 `pin callerPrincipal = principal.delegate`）在
                // `dogwood-language` `conformance.rs::mirror_source` 中不参与请求镜像，
                // 且抑制同名 `callerPrincipal`/`callerResource` 的隐式默认镜像。
                _ => {}
            },
        }
    }
    let cp_path = vec!["callerPrincipal".to_string()];
    if sig_declares_field_side0(sig, &cp_path)
        && !pins.iter().any(|p| p.field_path() == cp_path.as_slice())
    {
        out.principal_fields.push(cp_path);
    }
    let cr_path = vec!["callerResource".to_string()];
    if sig_declares_field_side0(sig, &cr_path)
        && !pins.iter().any(|p| p.field_path() == cr_path.as_slice())
    {
        out.resource_fields.push(cr_path);
    }
    out
}

fn slot_entity_matches_type(slot_val: &SymVal, expected_ty: &str, em: &mut SmtEmitter) -> String {
    if has_unsupported_smt_unicode(expected_ty) {
        em.note_unsupported(format!(
            "实体类型 `{expected_ty}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的 Unicode 码点"
        ));
        return "false".to_string();
    }
    match &slot_val.payload {
        SymPayload::Entity { ty, .. } => {
            let expected_smt = format!("\"{}\"", encode_smt_string(expected_ty));
            let ty_eq = if ty == &expected_smt {
                "true".to_string()
            } else {
                format!("(= {ty} {expected_smt})")
            };
            smt_and_many(&[&slot_val.pres, &ty_eq])
        }
        _ => "false".to_string(),
    }
}

fn slot_matches_scope_mirrors(
    slot: &SymEventSlot,
    mirror_fields: &[Vec<String>],
    expected_ty: &str,
    em: &mut SmtEmitter,
) -> String {
    if mirror_fields.is_empty() {
        return "true".to_string();
    }
    let mut conds = Vec::with_capacity(mirror_fields.len());
    for path in mirror_fields {
        if slot.fields.contains_key(path) {
            conds.push(slot_entity_matches_type(
                &slot.field_val(path),
                expected_ty,
                em,
            ));
        }
    }
    if conds.is_empty() {
        "true".to_string()
    } else {
        let refs: Vec<&str> = conds.iter().map(String::as_str).collect();
        smt_and_many(&refs)
    }
}

#[allow(clippy::too_many_arguments)]
fn bridge_approval_blocks_for_slot(
    bundle: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    slot: &SymEventSlot,
    slot_blocks: &SlotApprovalBlocks<'_>,
    all_literals: &BTreeSet<(String, String)>,
    trusted_orgs: &[String],
    trusted_org_attr: Option<&str>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> SlotApprovalBridgeResult {
    let mut dec_by_sig = BTreeMap::new();
    let mut trusted_dec_by_sig = BTreeMap::new();
    let mut env_sel_vars = BTreeMap::new();
    let mut deny_bypass_vars = BTreeMap::new();
    let mut has_uncomp_provider = false;
    let trusted_orgs_unicode_ok =
        trusted_orgs.is_empty() || check_trusted_orgs_smt_unicode(trusted_orgs, em);
    let attr_candidates: Vec<&str> = match trusted_org_attr {
        Some(a) => vec![a],
        None => vec!["org", "organization", "tenant"],
    };
    for (&sig_id, env_blocks) in slot_blocks {
        let sig = &universe.signatures[sig_id];
        let mirrors = collect_approval_sig_mirrors(sig, config.mirror);
        let match_sig = slot.matches_sig(sig_id);
        let all_sig_envs: Vec<&CompiledEnvBundle> = bundle
            .envs()
            .iter()
            .filter(|e| sig_matches_action_spec(sig, &e.env_summary().action))
            .collect();
        let has_captured = env_blocks
            .iter()
            .any(|e| matches!(e, CapturedApprovalEnvBlock::Captured(_)));
        // `MirrorMode::Current`/`Unchecked` 下缺失 scope 的历史决策审批仍可通过 `pin_nonconformance`
        // 并写入时序历史后返回 `Deny`；非 `TypedImageDomain` 下历史决策审批亦可在入库后因
        // `request_nonconformance` / `build_entities` 失败而返回 `Deny`。
        // 仅 `MirrorMode::Strict` + `TypedImageDomain` 保持严格良构请求桥接。
        let deny_bypass_guard = if !has_captured {
            None
        } else if matches!(config.mirror, MirrorMode::Current | MirrorMode::Unchecked) {
            let v = em.declare_const(&format!("ap_scope_missing_{sig_id}"), "Bool");
            em.query_value(v.clone());
            deny_bypass_vars.insert(sig_id, ApprovalDenyBypassVar::ScopeMissing(v.clone()));
            Some(format!("(not {v})"))
        } else if config.domain != QueryDomain::TypedImageDomain {
            let v = em.declare_const(&format!("ap_pre_cedar_deny_{sig_id}"), "Bool");
            em.query_value(v.clone());
            deny_bypass_vars.insert(sig_id, ApprovalDenyBypassVar::PreCedarDeny(v.clone()));
            Some(format!("(not {v})"))
        } else {
            None
        };
        let need_env_sel = (mirrors.principal_fields.is_empty()
            || mirrors.resource_fields.is_empty())
            && all_sig_envs.len() > 1;
        let sel_var = if need_env_sel {
            let sel = em.declare_const(&format!("ap_sel_{sig_id}"), "Int");
            em.assert(format!("(>= {sel} 0)"));
            em.assert(format!("(< {sel} {})", all_sig_envs.len()));
            em.query_value(sel.clone());
            let mut cand_ok = Vec::with_capacity(all_sig_envs.len());
            let mut sel_ok = Vec::with_capacity(all_sig_envs.len());
            for (pos, &cand_env) in all_sig_envs.iter().enumerate() {
                let p_ty = cand_env.env().principal().to_string();
                let r_ty = cand_env.env().resource().to_string();
                let pm = slot_matches_scope_mirrors(slot, &mirrors.principal_fields, &p_ty, em);
                let rm = slot_matches_scope_mirrors(slot, &mirrors.resource_fields, &r_ty, em);
                let ok = smt_and_many(&[&pm, &rm]);
                let sel_eq = format!("(= {sel} {pos})");
                sel_ok.push(smt_and_many(&[&sel_eq, &ok]));
                cand_ok.push(ok);
            }
            let crefs: Vec<&str> = cand_ok.iter().map(String::as_str).collect();
            let srefs: Vec<&str> = sel_ok.iter().map(String::as_str).collect();
            let any_ok = smt_or_many(&crefs);
            let chosen_ok = smt_or_many(&srefs);
            if any_ok != "false" && chosen_ok != "true" {
                let prem = smt_and_many(&[&match_sig, &any_ok]);
                em.assert(format!("(=> {prem} {chosen_ok})"));
            }
            env_sel_vars.insert(sig_id, sel.clone());
            Some(sel)
        } else {
            None
        };

        let mut dec_branches: Vec<String> = Vec::with_capacity(env_blocks.len());
        let mut trusted_dec_branches: Vec<String> = Vec::with_capacity(env_blocks.len());
        for entry in env_blocks {
            let CapturedApprovalEnvBlock::Captured(blk) = entry else {
                continue;
            };
            let Some((dec_smt, _)) = blk.index.var_smt(&blk.dec_id) else {
                em.note_unsupported(format!("审批签名 {sig_id} 缺少决策锚 `{}`", blk.dec_id));
                continue;
            };
            em.query_value(dec_smt.to_string());
            add_root_value_queries(&blk.plan, &blk.index, all_literals, em);
            // `dogwood-language` `decide_at` 每次决策均基于当前事件自身 `event.data().entities`
            // 独立构造实体存储，不在历史审批与末端汇之间强制跨时间点实体存储一致。
            let ap_bridge = CedarBridge::build(&blk.plan, &blk.index, em);
            let p_ty_match = slot_matches_scope_mirrors(
                slot,
                &mirrors.principal_fields,
                &blk.plan.principal_ty,
                em,
            );
            let r_ty_match = slot_matches_scope_mirrors(
                slot,
                &mirrors.resource_fields,
                &blk.plan.resource_ty,
                em,
            );
            let sel_cond = sel_var.as_ref().map(|sel| {
                let pos = all_sig_envs
                    .iter()
                    .position(|&e| std::ptr::eq(e, blk.env_bundle))
                    .or_else(|| {
                        all_sig_envs.iter().position(|e| {
                            e.env().principal().to_string() == blk.plan.principal_ty
                                && e.env().resource().to_string() == blk.plan.resource_ty
                        })
                    });
                match pos {
                    Some(p) => format!("(= {sel} {p})"),
                    None => "false".to_string(),
                }
            });
            let mut guard_parts =
                vec![match_sig.as_str(), p_ty_match.as_str(), r_ty_match.as_str()];
            if let Some(sc) = sel_cond.as_deref() {
                guard_parts.push(sc);
            }
            if let Some(bg) = deny_bypass_guard.as_deref() {
                guard_parts.push(bg);
            }
            let bridge_guard = smt_and_many(&guard_parts);
            if config.mirror != MirrorMode::Unchecked && bridge_guard != "false" {
                let mut eqs = Vec::new();
                for p_path in &mirrors.principal_fields {
                    if slot.fields.contains_key(p_path) {
                        eqs.push(mirror_eq_expr(
                            &slot.field_val(p_path),
                            &ap_bridge.principal,
                            config.mirror,
                        ));
                    }
                }
                for r_path in &mirrors.resource_fields {
                    if slot.fields.contains_key(r_path) {
                        eqs.push(mirror_eq_expr(
                            &slot.field_val(r_path),
                            &ap_bridge.resource,
                            config.mirror,
                        ));
                    }
                }
                for (pin_path, ctx_path) in &mirrors.context_pins {
                    if slot.fields.contains_key(pin_path) {
                        let ap_val = ap_bridge.resolve_context_path(ctx_path);
                        prefer_int2bv_for_symval(&ap_val, em);
                        if let Some(reason) = ap_val.unsupported_reason() {
                            em.note_unsupported(reason.to_string());
                        } else {
                            eqs.push(mirror_eq_expr(
                                &slot.field_val(pin_path),
                                &ap_val,
                                config.mirror,
                            ));
                        }
                    }
                }
                if !eqs.is_empty() {
                    let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                    let conj = smt_and_many(&refs);
                    if conj != "true" {
                        em.assert(format!("(=> {bridge_guard} {conj})"));
                    }
                }
            }
            let ap_prov =
                emit_provider_constraints(&[(bundle, &ap_bridge, &blk.index)], None, config, em);
            let mut branch_conds = vec![p_ty_match, r_ty_match, dec_smt.to_string()];
            if let Some(sc) = sel_cond {
                branch_conds.push(sc);
            }
            if let Some(bg) = deny_bypass_guard.clone() {
                branch_conds.push(bg);
            }
            let mut branch_has_uncomp = false;
            for b in &ap_prov {
                if b.out_is_optional {
                    continue;
                }
                if !b.compiled {
                    branch_has_uncomp = true;
                } else if let Some(err) = &b.out_err_smt
                    && err != "false"
                {
                    branch_conds.push(format!("(not {err})"));
                }
            }
            if branch_has_uncomp {
                has_uncomp_provider = true;
                let uncomp_err = em.declare_const(&format!("ap_uncomp_prov_err_{sig_id}"), "Bool");
                branch_conds.push(format!("(not {uncomp_err})"));
            }
            let brefs: Vec<&str> = branch_conds.iter().map(String::as_str).collect();
            let branch_expr = smt_and_many(&brefs);
            dec_branches.push(branch_expr.clone());
            if !trusted_orgs.is_empty() && trusted_orgs_unicode_ok {
                let blk_org_ok = match &ap_bridge.principal.payload {
                    SymPayload::Entity { eid, .. } => {
                        let direct_ent = blk.index.var_smt(&blk.plan.principal_var).map(|(s, _)| s);
                        entity_in_trusted_orgs_smt(
                            &blk.plan.principal_ty,
                            eid,
                            direct_ent,
                            trusted_orgs,
                            &attr_candidates,
                            &[&blk.index],
                            Some(bundle.augmented_schema().as_ref()),
                            em,
                        )
                    }
                    _ => {
                        em.note_unsupported(format!(
                            "受信任组织核验无法在审批块中解析主体实体类型 `{}`",
                            blk.plan.principal_ty
                        ));
                        "false".to_string()
                    }
                };
                trusted_dec_branches.push(smt_and_many(&[&branch_expr, &blk_org_ok]));
            }
        }
        let drefs: Vec<&str> = dec_branches.iter().map(String::as_str).collect();
        let dec_raw = smt_or_many(&drefs);
        let dec_expr = em.define_fun(&format!("ap_allow_{sig_id}"), "Bool", &dec_raw);
        dec_by_sig.insert(sig_id, dec_expr);
        if !trusted_orgs.is_empty() {
            let trefs: Vec<&str> = trusted_dec_branches.iter().map(String::as_str).collect();
            let tdec_raw = smt_or_many(&trefs);
            let tdec_expr = em.define_fun(&format!("ap_allow_org_{sig_id}"), "Bool", &tdec_raw);
            trusted_dec_by_sig.insert(sig_id, tdec_expr);
        }
    }
    SlotApprovalBridgeResult {
        dec_by_sig,
        trusted_dec_by_sig,
        env_sel_vars,
        deny_bypass_vars,
        has_uncomp_provider,
    }
}

fn smt_slot_entity_expr(
    ety: &str,
    id_smt: &str,
    index: &CedarScriptIndex,
    em: &mut SmtEmitter,
) -> Option<String> {
    let sort = index.entity_sort_by_name.get(ety)?;
    let info = index.entity_types_by_sort.get(sort)?;
    if let Some(members) = &info.enum_members {
        if members.iter().any(|m| has_unsupported_smt_unicode(m)) {
            em.note_unsupported(format!(
                "枚举实体 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的成员 EID"
            ));
            return None;
        }
        let mut iter = members.iter().enumerate().rev();
        let (last_i, _) = iter.next()?;
        let mut expr = format!("{sort}_m{last_i}");
        for (i, m) in iter {
            expr = format!(
                "(ite (= {id_smt} \"{}\") {sort}_m{i} {expr})",
                encode_smt_string(m)
            );
        }
        Some(expr)
    } else {
        Some(format!("({sort} {id_smt})"))
    }
}

fn check_trusted_orgs_smt_unicode(trusted_orgs: &[String], em: &mut SmtEmitter) -> bool {
    for org in trusted_orgs {
        if has_unsupported_smt_unicode(org) {
            em.note_unsupported(format!(
                "受信任组织 `{org}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的 Unicode 码点"
            ));
            return false;
        }
        if let Ok(uid) = EntityUid::from_str(org) {
            let org_ety = uid.type_name().to_string();
            let org_eid = uid.id().unescaped();
            if has_unsupported_smt_unicode(&org_ety) || has_unsupported_smt_unicode(org_eid) {
                em.note_unsupported(format!(
                    "受信任组织实体 `{org}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的 Unicode 码点"
                ));
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn entity_in_trusted_orgs_smt(
    ety: &str,
    id_smt: &str,
    direct_ent_expr: Option<&str>,
    trusted_orgs: &[String],
    attr_candidates: &[&str],
    indices: &[&CedarScriptIndex],
    schema: Option<&ValidatorSchema>,
    em: &mut SmtEmitter,
) -> String {
    if has_unsupported_smt_unicode(ety) {
        em.note_unsupported(format!(
            "实体类型 `{ety}` 包含超出 SMT-LIB 2.6/2.7 范围 (> 0x2FFFF) 的 Unicode 码点"
        ));
        return "false".to_string();
    }
    let Some(resolved_idx) = indices
        .iter()
        .copied()
        .find(|idx| idx.entity_sort_by_name.contains_key(ety))
    else {
        em.note_unsupported(format!(
            "受信任组织核验无法在可用 Cedar 符号索引中解析主体实体类型 `{ety}`"
        ));
        return "false".to_string();
    };
    let ent_expr_owned: Option<String> = match direct_ent_expr {
        Some(expr) => Some(expr.to_string()),
        None => smt_slot_entity_expr(ety, id_smt, resolved_idx, em),
    };
    let schema_ety = ety.parse::<cedar_policy_core::ast::EntityType>().ok();
    let schema_ve = schema
        .zip(schema_ety.as_ref())
        .and_then(|(vs, et)| vs.get_entity_type(et));
    let mut org_branches = Vec::new();
    for org in trusted_orgs {
        let parsed_uid = EntityUid::from_str(org).ok();
        if let Some(uid) = parsed_uid.as_ref() {
            let org_ety = uid.type_name().to_string();
            let org_eid = uid.id().unescaped();
            if ety == org_ety {
                org_branches.push(format!("(= {id_smt} \"{}\")", encode_smt_string(org_eid)));
            }
            let anc_key = format!("ancs[{ety}, {org_ety}]");
            let schema_allows_anc = schema
                .zip(schema_ety.as_ref())
                .zip(
                    org_ety
                        .parse::<cedar_policy_core::ast::EntityType>()
                        .ok()
                        .as_ref(),
                )
                .is_some_and(|((vs, et), oet)| {
                    vs.get_entity_type(oet)
                        .is_some_and(|ove| ove.descendants.contains(et))
                });
            if let (Some(uuf), Some(ent_e), Some(org_lit)) = (
                resolved_idx.uufs_by_id.get(&anc_key),
                ent_expr_owned.as_deref(),
                entity_literal_smt(&org_ety, org_eid, resolved_idx),
            ) {
                org_branches.push(format!("(set.member {org_lit} ({} {ent_e}))", uuf.smt_name));
            } else if schema_allows_anc {
                em.note_unsupported(format!(
                    "受信任组织核验缺少祖先函数或实体字面量 `{anc_key}` / `{org}`"
                ));
            }
        }
        let attrs_key = format!("attrs[{ety}]");
        if let (Some(uuf), Some(ent_e)) = (
            resolved_idx.uufs_by_id.get(&attrs_key),
            ent_expr_owned.as_deref(),
        ) && let Some(rec_info) = resolved_idx.record_types_by_sort.get(&uuf.ret_sort)
        {
            let attrs_app = format!("({} {ent_e})", uuf.smt_name);
            for &cand in attr_candidates {
                if let Some((fidx, (_, fsort))) = rec_info
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, (fname, _))| fname.as_str() == cand)
                {
                    let acc = format!("({}_a{fidx} {attrs_app})", uuf.ret_sort);
                    if fsort == "String" {
                        org_branches.push(format!("(= {acc} \"{}\")", encode_smt_string(org)));
                    } else if fsort == "(Option String)" {
                        org_branches
                            .push(format!("(= {acc} (some \"{}\"))", encode_smt_string(org)));
                    } else if let Some(inner_sort) = fsort
                        .strip_prefix("(Option ")
                        .and_then(|s| s.strip_suffix(')'))
                    {
                        if let Some(ent_info) = resolved_idx.entity_types_by_sort.get(inner_sort)
                            && let Some(uid) = parsed_uid.as_ref()
                            && uid.type_name().to_string() == ent_info.cedar_type
                        {
                            if let Some(org_lit) = entity_literal_smt(
                                &ent_info.cedar_type,
                                uid.id().unescaped(),
                                resolved_idx,
                            ) {
                                org_branches.push(format!("(= {acc} (some {org_lit}))"));
                            } else {
                                em.note_unsupported(format!(
                                    "受信任组织核验缺少实体属性字面量 `{org}`（`{ety}.{cand}`）"
                                ));
                            }
                        }
                    } else if let Some(ent_info) =
                        resolved_idx.entity_types_by_sort.get(fsort.as_str())
                        && let Some(uid) = parsed_uid.as_ref()
                        && uid.type_name().to_string() == ent_info.cedar_type
                    {
                        if let Some(org_lit) = entity_literal_smt(
                            &ent_info.cedar_type,
                            uid.id().unescaped(),
                            resolved_idx,
                        ) {
                            org_branches.push(format!("(= {acc} {org_lit})"));
                        } else {
                            em.note_unsupported(format!(
                                "受信任组织核验缺少实体属性字面量 `{org}`（`{ety}.{cand}`）"
                            ));
                        }
                    }
                } else if schema_ve.is_some_and(|ve| ve.attributes().get_attr(cand).is_some()) {
                    em.note_unsupported(format!(
                        "受信任组织核验缺少实体属性字段 `{ety}.{cand}` 的符号投影"
                    ));
                }
            }
        } else if let Some(ve) = schema_ve
            && let Some(&cand) = attr_candidates
                .iter()
                .find(|&&c| ve.attributes().get_attr(c).is_some())
        {
            em.note_unsupported(format!(
                "受信任组织核验缺少实体属性函数 `{attrs_key}`（schema 声明了 `{ety}.{cand}`）"
            ));
        }
    }
    if org_branches.is_empty() {
        "false".to_string()
    } else {
        let orefs: Vec<&str> = org_branches.iter().map(String::as_str).collect();
        smt_or_many(&orefs)
    }
}

fn slot_caller_principal_in_trusted_orgs(
    slot: &SymEventSlot,
    sig: &EventSigInfo,
    trusted_orgs: &[String],
    trusted_org_attr: Option<&str>,
    indices: &[&CedarScriptIndex],
    schema: Option<&ValidatorSchema>,
    em: &mut SmtEmitter,
) -> String {
    if trusted_orgs.is_empty() || !check_trusted_orgs_smt_unicode(trusted_orgs, em) {
        return "false".to_string();
    }
    let Some((TemporalSort::Entity { allowed_types }, _)) =
        sig.fields.get(&vec!["callerPrincipal".to_string()])
    else {
        return "false".to_string();
    };
    let p_val = slot.field_val(&["callerPrincipal".to_string()]);
    let SymPayload::Entity {
        ty: ty_smt,
        eid: id_smt,
    } = &p_val.payload
    else {
        return "false".to_string();
    };
    let attr_candidates: Vec<&str> = match trusted_org_attr {
        Some(a) => vec![a],
        None => vec!["org", "organization", "tenant"],
    };
    let mut ty_branches = Vec::new();
    for ety in allowed_types {
        let om = entity_in_trusted_orgs_smt(
            ety,
            id_smt,
            None,
            trusted_orgs,
            &attr_candidates,
            indices,
            schema,
            em,
        );
        if om != "false" {
            if allowed_types.len() == 1 {
                ty_branches.push(om);
            } else {
                ty_branches.push(format!(
                    "(and (= {ty_smt} \"{}\") {om})",
                    encode_smt_string(ety)
                ));
            }
        }
    }
    if ty_branches.is_empty() {
        return "false".to_string();
    }
    let refs: Vec<&str> = ty_branches.iter().map(String::as_str).collect();
    smt_and_many(&[&p_val.pres, &smt_or_many(&refs)])
}

fn sig_has_compatible_resource(sig: &EventSigInfo, universe: &EventUniverse) -> bool {
    let key = vec!["callerResource".to_string()];
    let Some((
        TemporalSort::Entity {
            allowed_types: s_tys,
        },
        _,
    )) = sig.fields.get(&key)
    else {
        return false;
    };
    universe.current_decision_sigs.iter().any(|&cur_id| {
        matches!(
            universe.signatures[cur_id].fields.get(&key),
            Some((TemporalSort::Entity { allowed_types: c_tys }, _))
                if s_tys.iter().any(|t| c_tys.contains(t))
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn slot_is_bound_approval(
    slot: &SymEventSlot,
    cur_slot: &SymEventSlot,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    index: &CedarScriptIndex,
    schema: Option<&ValidatorSchema>,
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    approval_has_temporal: bool,
    ap_res: &SlotApprovalBridgeResult,
    spec: &FlowQuerySpec,
    em: &mut SmtEmitter,
) -> String {
    if approval_sigs.is_empty() {
        return "false".to_string();
    }
    for key in &spec.expected_isolation_keys {
        if !universe.tracked_fields.contains_key(key) {
            return "false".to_string();
        }
    }
    let cp_key = vec!["callerPrincipal".to_string()];
    let cr_key = vec!["callerResource".to_string()];
    let mut sig_branches = Vec::with_capacity(approval_sigs.len());
    for &sig_id in approval_sigs {
        let sig = &universe.signatures[sig_id];
        let mut conds = vec![slot.matches_sig(sig_id)];
        if !spec.expected_isolation_keys.is_empty() {
            conds.push(same_partition_key(
                slot,
                cur_slot,
                &spec.expected_isolation_keys,
            ));
        } else {
            // 未显式配置隔离键时默认绑定主体（非跨组织委托）与兼容资源（落实 C-2 规则 T2）。
            if spec.approval_trusted_orgs.is_empty() {
                if !universe.tracked_fields.contains_key(&cp_key) {
                    continue;
                }
                conds.push(same_partition_key(
                    slot,
                    cur_slot,
                    std::slice::from_ref(&cp_key),
                ));
            }
            if sig_has_compatible_resource(sig, universe)
                && universe.tracked_fields.contains_key(&cr_key)
            {
                conds.push(same_partition_key(
                    slot,
                    cur_slot,
                    std::slice::from_ref(&cr_key),
                ));
            } else if !universe.tracked_fields.contains_key(&cr_key) {
                em.note_unsupported(format!(
                    "默认审批资源绑定要求在事件 schema 中声明并追踪 `callerResource` 字段（审批签名 `{}::{}::{}` 未追踪）",
                    sig.namespace.join("::"),
                    sig.action,
                    sig.kind
                ));
            }
        }
        let has_trusted_orgs = !spec.approval_trusted_orgs.is_empty();
        let is_decision_approval = approval_permit_envs.contains_key(&sig_id);
        if has_trusted_orgs && is_decision_approval && !approval_has_temporal {
            if let Some(tdec_smt) = ap_res.trusted_dec_by_sig.get(&sig_id) {
                conds.push(tdec_smt.clone());
            } else {
                let _ = check_trusted_orgs_smt_unicode(&spec.approval_trusted_orgs, em);
                conds.push("false".to_string());
            }
        } else {
            if has_trusted_orgs {
                conds.push(slot_caller_principal_in_trusted_orgs(
                    slot,
                    sig,
                    &spec.approval_trusted_orgs,
                    spec.approval_trusted_org_attr.as_deref(),
                    &[index],
                    schema,
                    em,
                ));
            }
            if is_decision_approval {
                if let Some(dec_smt) = ap_res.dec_by_sig.get(&sig_id) {
                    conds.push(dec_smt.clone());
                } else if !approval_has_temporal {
                    conds.push("false".to_string());
                }
            }
        }
        for cp in &spec.critical_params {
            let hist_v = slot.field_val(cp);
            let cur_v = bridge.resolve_context_path(cp);
            conds.push(sym_dom_eq(&hist_v, &cur_v));
        }
        let refs: Vec<&str> = conds.iter().map(String::as_str).collect();
        sig_branches.push(smt_and_many(&refs));
    }
    let refs: Vec<&str> = sig_branches.iter().map(String::as_str).collect();
    smt_or_many(&refs)
}

fn decode_slot_entity_type_path(
    slot: &SymEventSlot,
    path: &[String],
    extracted: &BTreeMap<String, String>,
) -> Option<String> {
    let fv = slot.fields.get(path)?;
    let pres = fv.pres_var == "true"
        || extracted
            .get(&fv.pres_var)
            .is_some_and(|s| s.trim() == "true");
    if !pres {
        return None;
    }
    let ty_var = fv.ty_var.as_deref()?;
    let raw = extracted.get(ty_var)?;
    match parse_single_sexpr(raw).ok()? {
        SExpr::StringLit(s) if !s.is_empty() => Some(s),
        _ => None,
    }
}

fn default_eid_for_entity_local(
    ety: &str,
    vs: &cedar_policy_core::validator::ValidatorSchema,
) -> String {
    if let Some(ve) = vs.entity_types().find(|e| e.name().to_string() == ety)
        && let cedar_policy_core::validator::ValidatorEntityTypeKind::Enum(choices) = &ve.kind
    {
        return AsRef::<str>::as_ref(choices.first()).to_string();
    }
    "e0".to_string()
}

fn decode_slot_sig_id(slot: &SymEventSlot, extracted: &BTreeMap<String, String>) -> usize {
    match slot.fixed_sig {
        Some(id) => id,
        None => extracted
            .get(&slot.sig_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as usize)
            .unwrap_or(0),
    }
}

fn clear_event_scope_and_request(ev: &Event) -> Event {
    let ns_refs: Vec<&str> = ev.namespace().iter().map(String::as_str).collect();
    let mut b = Event::builder_for(&ns_refs, ev.action(), ev.kind()).timestamp(ev.timestamp());
    for (path, val) in ev.logged_leaves() {
        if let [top] = path.as_slice()
            && !val.is_null()
        {
            b = b.logged_field(top, val.clone());
        }
    }
    b.build()
}

fn fresh_invalid_entity_type(vs: &cedar_policy_core::validator::ValidatorSchema) -> String {
    let existing: BTreeSet<String> = vs.entity_types().map(|e| e.name().to_string()).collect();
    let mut n = 0usize;
    loop {
        let cand = format!("DwInvalidEntity{n}");
        if !existing.contains(&cand) {
            return cand;
        }
        n = n.saturating_add(1);
    }
}

#[allow(clippy::too_many_arguments)]
fn decode_and_merge_approval_states<'a>(
    raw_model: &str,
    extracted: &BTreeMap<String, String>,
    checked_slots: &[(&'a SymEventSlot, bool)],
    ap_blocks: &[SlotApprovalBlocks<'_>],
    slot_env_sels: &[BTreeMap<usize, String>],
    slot_deny_bypasses: &[BTreeMap<usize, ApprovalDenyBypassVar>],
    all_literals: &BTreeSet<(String, String)>,
    universe: &EventUniverse,
    bundle: &CompiledDogwoodBundle,
    mirror: MirrorMode,
) -> Vec<DecodedApprovalSlot<'a>> {
    let mut decoded_slots = Vec::new();
    for (slot_pos, (&(slot, is_active), slot_map)) in
        checked_slots.iter().zip(ap_blocks.iter()).enumerate()
    {
        if !is_active {
            continue;
        }
        let sig_id = decode_slot_sig_id(slot, extracted);
        let Some(env_blocks) = slot_map.get(&sig_id) else {
            continue;
        };
        if let Some(bypass) = slot_deny_bypasses
            .get(slot_pos)
            .and_then(|m| m.get(&sig_id))
        {
            let (var_name, kind) = match bypass {
                ApprovalDenyBypassVar::ScopeMissing(v) => (v, DecodedApprovalSlotKind::ClearScope),
                ApprovalDenyBypassVar::PreCedarDeny(v) => {
                    (v, DecodedApprovalSlotKind::MalformedEntity)
                }
            };
            if extracted
                .get(var_name)
                .is_some_and(|raw| raw.trim() == "true")
            {
                decoded_slots.push(DecodedApprovalSlot {
                    sig_id,
                    slot,
                    is_denied: true,
                    kind,
                });
                continue;
            }
        }
        let Some(sig) = universe.signatures.get(sig_id) else {
            continue;
        };
        let mirrors = collect_approval_sig_mirrors(sig, mirror);
        let all_sig_envs: Vec<&CompiledEnvBundle> = bundle
            .envs()
            .iter()
            .filter(|e| sig_matches_action_spec(sig, &e.env_summary().action))
            .collect();
        let scope_types_match = |p_ty: &str, r_ty: &str| -> bool {
            let p_ok = mirrors.principal_fields.iter().all(|p| {
                !slot.fields.contains_key(p)
                    || decode_slot_entity_type_path(slot, p, extracted).as_deref() == Some(p_ty)
            });
            let r_ok = mirrors.resource_fields.iter().all(|r| {
                !slot.fields.contains_key(r)
                    || decode_slot_entity_type_path(slot, r, extracted).as_deref() == Some(r_ty)
            });
            p_ok && r_ok
        };
        let chosen_env: Option<&CompiledEnvBundle> = slot_env_sels
            .get(slot_pos)
            .and_then(|m| m.get(&sig_id))
            .and_then(|sel_var| extracted.get(sel_var))
            .and_then(|raw| decode_smt_int(raw))
            .and_then(|idx| usize::try_from(idx).ok())
            .and_then(|idx| all_sig_envs.get(idx).copied())
            .filter(|target_env| {
                scope_types_match(
                    &target_env.env().principal().to_string(),
                    &target_env.env().resource().to_string(),
                )
            });

        let mut matched_captured = false;
        for entry in env_blocks {
            let CapturedApprovalEnvBlock::Captured(blk) = entry else {
                continue;
            };
            let p_r_ok = scope_types_match(&blk.plan.principal_ty, &blk.plan.resource_ty);
            let matches_env = if let Some(target_env) = chosen_env {
                p_r_ok
                    && (std::ptr::eq(target_env, blk.env_bundle)
                        || (target_env.env().principal().to_string() == blk.plan.principal_ty
                            && target_env.env().resource().to_string() == blk.plan.resource_ty))
            } else {
                p_r_ok
            };
            if !matches_env {
                continue;
            }
            matched_captured = true;
            let is_denied = blk
                .index
                .var_smt(&blk.dec_id)
                .and_then(|(s, _)| extracted.get(s))
                .is_some_and(|v| v.trim() == "false");
            if let Ok(ap_cedar) = decode_cedar_state(
                raw_model,
                extracted,
                &blk.plan,
                &blk.index,
                all_literals,
                bundle,
                blk.env_bundle,
            ) {
                decoded_slots.push(DecodedApprovalSlot {
                    sig_id,
                    slot,
                    is_denied,
                    kind: DecodedApprovalSlotKind::Full(Box::new(ap_cedar)),
                });
            }
        }
        if !matched_captured && let Some(target_env) = chosen_env {
            decoded_slots.push(DecodedApprovalSlot {
                sig_id,
                slot,
                is_denied: true,
                kind: DecodedApprovalSlotKind::ScopeOnly {
                    principal_ty: target_env.env().principal().to_string(),
                    resource_ty: target_env.env().resource().to_string(),
                },
            });
        }
    }
    decoded_slots.sort_by_key(|ov| !ov.is_denied);
    decoded_slots
}

#[allow(clippy::too_many_arguments)]
fn apply_approval_request_overrides(
    events: &mut [Event],
    overrides: &[DecodedApprovalSlot<'_>],
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    bundle: &CompiledDogwoodBundle,
    mirror: MirrorMode,
) -> Result<()> {
    if overrides.is_empty() || events.len() <= 1 {
        return Ok(());
    }
    let vs = bundle.augmented_schema().as_ref();
    let cp_key = vec!["callerPrincipal".to_string()];
    let cr_key = vec!["callerResource".to_string()];

    enum PreparedOverride {
        Full(Event),
        ScopeOnly {
            principal_ty: String,
            resource_ty: String,
            mirrors: SigApprovalMirrors,
        },
        ClearScope,
        MalformedEntity,
    }

    let mut prepared: Vec<(&EventSigInfo, &SymEventSlot, Event, PreparedOverride)> =
        Vec::with_capacity(overrides.len());
    for ov in overrides {
        let Some(sig) = universe.signatures.get(ov.sig_id) else {
            continue;
        };
        let baseline = build_event_from_slot(
            0,
            ov.slot,
            extracted,
            Some(cedar),
            universe,
            vs,
            mirror,
            false,
        )?;
        let action = match &ov.kind {
            DecodedApprovalSlotKind::Full(ap_cedar) => {
                // 仅挂载该历史审批槽自身解码出的 `ap_cedar.entities`，不与末端 `cedar.entities` 合并。
                let mut tpl = build_event_from_slot(
                    0,
                    ov.slot,
                    extracted,
                    Some(ap_cedar.as_ref()),
                    universe,
                    vs,
                    mirror,
                    true,
                )?;
                let strip_cp = event_logged_field(&baseline, &cp_key).is_none();
                let strip_cr = event_logged_field(&baseline, &cr_key).is_none();
                if strip_cp || strip_cr {
                    let mut b = tpl.into_builder();
                    if strip_cp {
                        b = b.logged_field("callerPrincipal", Value::Null);
                    }
                    if strip_cr {
                        b = b.logged_field("callerResource", Value::Null);
                    }
                    tpl = b.build().canonical();
                }
                PreparedOverride::Full(tpl)
            }
            DecodedApprovalSlotKind::ScopeOnly {
                principal_ty,
                resource_ty,
            } => PreparedOverride::ScopeOnly {
                principal_ty: principal_ty.clone(),
                resource_ty: resource_ty.clone(),
                mirrors: collect_approval_sig_mirrors(sig, mirror),
            },
            DecodedApprovalSlotKind::ClearScope => PreparedOverride::ClearScope,
            DecodedApprovalSlotKind::MalformedEntity => PreparedOverride::MalformedEntity,
        };
        prepared.push((sig, ov.slot, baseline, action));
    }

    let hist_len = events.len() - 1;
    let invalid_entity_ty = prepared
        .iter()
        .any(|(_, _, _, a)| matches!(a, PreparedOverride::MalformedEntity))
        .then(|| fresh_invalid_entity_type(vs));
    for ev in &mut events[..hist_len] {
        if bundle
            .lowered()
            .check_event_conformance(ev, mirror.as_mirror_rule())
            .is_err()
        {
            continue;
        }
        let matched = prepared.iter().find(|(sig, slot, baseline, _)| {
            ev.namespace() == sig.namespace.as_slice()
                && ev.action() == sig.action
                && ev.kind() == sig.kind
                && slot.fields.keys().all(|path| {
                    match (
                        event_logged_field(ev, path),
                        event_logged_field(baseline, path),
                    ) {
                        (None, None) => true,
                        (Some(a), Some(b)) => a.dom_eq(b),
                        _ => false,
                    }
                })
        });
        let Some((_, _, _, action)) = matched else {
            continue;
        };
        match action {
            PreparedOverride::Full(tpl) => {
                *ev = tpl.clone().into_builder().timestamp(ev.timestamp()).build();
            }
            PreparedOverride::ScopeOnly {
                principal_ty,
                resource_ty,
                mirrors,
            } => {
                let (p_ty, p_eid) = mirrors
                    .principal_fields
                    .iter()
                    .find_map(|p| event_logged_field(ev, p))
                    .and_then(|v| match v {
                        Value::Entity { ty, id } => Some((ty.clone(), id.clone())),
                        _ => None,
                    })
                    .unwrap_or_else(|| {
                        (
                            principal_ty.clone(),
                            default_eid_for_entity_local(principal_ty, vs),
                        )
                    });
                let (r_ty, r_eid) = mirrors
                    .resource_fields
                    .iter()
                    .find_map(|p| event_logged_field(ev, p))
                    .and_then(|v| match v {
                        Value::Entity { ty, id } => Some((ty.clone(), id.clone())),
                        _ => None,
                    })
                    .unwrap_or_else(|| {
                        (
                            resource_ty.clone(),
                            default_eid_for_entity_local(resource_ty, vs),
                        )
                    });
                let orig_cp = event_logged_field(ev, &cp_key).cloned();
                let orig_cr = event_logged_field(ev, &cr_key).cloned();
                let ns_refs: Vec<&str> = ev.namespace().iter().map(String::as_str).collect();
                let mut b = Event::builder_for(&ns_refs, ev.action(), ev.kind())
                    .timestamp(ev.timestamp())
                    .principal_for(&p_ty, &p_eid)
                    .resource_for(&r_ty, &r_eid);
                for (k, v) in ev.request_context_groups() {
                    b = b.request_context_field(k, v.clone());
                }
                for (path, val) in ev.logged_leaves() {
                    if let [top] = path.as_slice()
                        && !val.is_null()
                    {
                        b = b.logged_field(top, val.clone());
                    }
                }
                if orig_cp.is_none() {
                    b = b.logged_field("callerPrincipal", Value::Null);
                }
                if orig_cr.is_none() {
                    b = b.logged_field("callerResource", Value::Null);
                }
                let built = b.build();
                *ev = if orig_cp.is_none() || orig_cr.is_none() {
                    built.canonical()
                } else {
                    built
                };
            }
            PreparedOverride::ClearScope => {
                *ev = clear_event_scope_and_request(ev);
            }
            PreparedOverride::MalformedEntity => {
                if let Some(bad_ty) = invalid_entity_ty.as_deref() {
                    *ev = ev
                        .clone()
                        .into_builder()
                        .entity_for(bad_ty, "0", std::iter::empty::<(&str, Value)>())
                        .build();
                }
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
async fn solve_flow_tier2(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    cedar_prefix: &str,
    base_compiled: &CompiledBaseScript,
    base_builtins: &BTreeSet<String>,
    target_terms: &[Term],
    spec: &FlowQuerySpec,
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    approval_has_temporal: bool,
    stages: &[usize],
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let extra_wins: Vec<u64> = spec.approval_lifetime_secs.into_iter().collect();
    let replay_query = CustomEnvQuery {
        target_terms: target_terms.to_vec(),
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };

    let mut ap_cache = ApprovalSlotCache::new(cedar_prefix, base_builtins, literal_entities);
    for &num_slots in stages {
        ap_cache
            .ensure_slots(
                bundle,
                universe,
                approval_permit_envs,
                approval_has_temporal,
                num_slots,
                config,
            )
            .await?;
        if let Some(reason) = ap_cache.unsupported_reason.clone() {
            return Ok(CheckOutcome::Unknown { reason });
        }
        let active_base = ap_cache.compiled.as_ref().unwrap_or(base_compiled);
        let ap_blocks = &ap_cache.per_slot[..num_slots];
        let all_literals = &ap_cache.all_literals;
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(plan, index, all_literals, &mut em);
        let bridge = CedarBridge::build(plan, index, &mut em);
        prefer_int2bv_for_bridge(plan, &bridge, &mut em);
        let meta = encode_tier2_flat_multiplicity_with_windows(
            &[(bundle, &bridge)],
            universe,
            num_slots,
            None,
            &extra_wins,
            config,
            &mut em,
        );
        constrain_current_slot_context_keys(
            &meta.current_slot,
            &bridge,
            universe,
            &spec.expected_isolation_keys,
            config.mirror,
            &mut em,
        );
        let mut slot_env_sels: Vec<BTreeMap<usize, String>> = Vec::with_capacity(num_slots);
        let mut slot_deny_bypasses: Vec<BTreeMap<usize, ApprovalDenyBypassVar>> =
            Vec::with_capacity(num_slots);
        let mut has_uncomp_approval_provider = false;
        for (slot_idx, sv) in meta.slots.iter().enumerate() {
            let ap_res = bridge_approval_blocks_for_slot(
                bundle,
                universe,
                &sv.event_slot,
                &ap_blocks[slot_idx],
                all_literals,
                &spec.approval_trusted_orgs,
                spec.approval_trusted_org_attr.as_deref(),
                config,
                &mut em,
            );
            has_uncomp_approval_provider |= ap_res.has_uncomp_provider;
            let o_l = side_event_ok(&sv.event_slot, 0, universe, config.mirror, None, &mut em);
            let in_life =
                tier2_bucket_in_life(&sv.bucket_var, &meta.buckets, spec.approval_lifetime_secs);
            let bound = slot_is_bound_approval(
                &sv.event_slot,
                &meta.current_slot,
                &bridge,
                universe,
                index,
                Some(bundle.augmented_schema().as_ref()),
                approval_sigs,
                approval_permit_envs,
                approval_has_temporal,
                &ap_res,
                spec,
                &mut em,
            );
            slot_env_sels.push(ap_res.env_sel_vars);
            slot_deny_bypasses.push(ap_res.deny_bypass_vars);
            let active = format!("(> {} 0)", sv.mult_var);
            let prem = smt_and_many(&[&active, &o_l, &in_life]);
            em.assert(format!("(=> {prem} (not {bound}))"));
        }
        let prov_bindings =
            emit_provider_constraints(&[(bundle, &bridge, index)], None, config, &mut em);
        assert_provider_bindings_no_error(&prov_bindings, &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(CheckOutcome::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            });
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        match proxy.execute_compiled_frame(active_base, &frame).await? {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    plan,
                    index,
                    all_literals,
                    bundle,
                    env_bundle,
                )?;
                let checked_slots: Vec<(&SymEventSlot, bool)> = meta
                    .slots
                    .iter()
                    .map(|sv| {
                        let active = map
                            .get(&sv.mult_var)
                            .and_then(|s| decode_smt_int(s))
                            .is_some_and(|v| v > 0);
                        (&sv.event_slot, active)
                    })
                    .collect();
                let ap_overrides = decode_and_merge_approval_states(
                    raw_model,
                    &map,
                    &checked_slots,
                    ap_blocks,
                    &slot_env_sels,
                    &slot_deny_bypasses,
                    all_literals,
                    universe,
                    bundle,
                    config.mirror,
                );
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_or_budget(
                    &meta,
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
                        if !provider_tier_allows_symbolic_sat(provider_tier)
                            || has_uncomp_approval_provider
                        {
                            return Ok(CheckOutcome::Unknown {
                                reason: format!(
                                    "保守回退：{provider_tier:?} 下信息流周界超重放预算模型（required_len={required_len}）无法复核外部 Provider 语义"
                                ),
                            });
                        }
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
                            )
                            .with_bound_certificate(bound_cert),
                            required_len,
                            reason: "信息流周界越界重数模型超过重放预算".into(),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(mut events) => {
                        apply_approval_request_overrides(
                            &mut events,
                            &ap_overrides,
                            &map,
                            &cedar,
                            universe,
                            bundle,
                            config.mirror,
                        )?;
                        return replay_and_verify_flow(
                            bundle,
                            env_bundle,
                            &replay_query,
                            provider_tier,
                            has_uncomp_approval_provider,
                            &events,
                            universe,
                            approval_permit_envs,
                            spec,
                            config,
                        );
                    }
                }
            }
        }
    }
    if approval_has_temporal {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：审批/委托动作裁决含时序守卫，无法对历史审批获准性签发无界证明"
                .into(),
        });
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable)
            .with_bound_certificate(bound_cert),
    })
}

fn tier2_bucket_in_life(
    bucket_var: &str,
    buckets: &[Tier2Bucket],
    lifetime: Option<u64>,
) -> String {
    let eqs: Vec<String> = buckets
        .iter()
        .enumerate()
        .filter(|(_, b)| match lifetime {
            Some(w) => b.in_window(w),
            None => matches!(b, Tier2Bucket::AgeRange(_)),
        })
        .map(|(bi, _)| format!("(= {bucket_var} {bi})"))
        .collect();
    let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
    smt_or_many(&refs)
}

/// 非空 `untrusted_sources` 下的 Tier-2 双段重数编码（落实 M-2）：
/// 槽 0 锚定污染源，槽 `1..=S` 为源前重数段（不限历史审批），槽 `1+S..1+2S` 为源后重数段（禁用有效绑定审批）。
#[allow(clippy::too_many_arguments)]
async fn solve_flow_tier2_tainted(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    cedar_prefix: &str,
    base_compiled: &CompiledBaseScript,
    base_builtins: &BTreeSet<String>,
    target_terms: &[Term],
    spec: &FlowQuerySpec,
    source_sigs: &[usize],
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    approval_has_temporal: bool,
    stages: &[usize],
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let extra_wins: Vec<u64> = spec.approval_lifetime_secs.into_iter().collect();
    let replay_query = CustomEnvQuery {
        target_terms: target_terms.to_vec(),
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };

    let mut ap_cache = ApprovalSlotCache::new(cedar_prefix, base_builtins, literal_entities);
    for &num_slots in stages {
        let total_slots = 1 + 2 * num_slots;
        ap_cache
            .ensure_slots(
                bundle,
                universe,
                approval_permit_envs,
                approval_has_temporal,
                num_slots,
                config,
            )
            .await?;
        if let Some(reason) = ap_cache.unsupported_reason.clone() {
            return Ok(CheckOutcome::Unknown { reason });
        }
        let active_base = ap_cache.compiled.as_ref().unwrap_or(base_compiled);
        let ap_blocks = &ap_cache.per_slot[..num_slots];
        let all_literals = &ap_cache.all_literals;
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(plan, index, all_literals, &mut em);
        let bridge = CedarBridge::build(plan, index, &mut em);
        prefer_int2bv_for_bridge(plan, &bridge, &mut em);
        let meta = encode_tier2_flat_multiplicity_with_windows(
            &[(bundle, &bridge)],
            universe,
            total_slots,
            None,
            &extra_wins,
            config,
            &mut em,
        );
        constrain_current_slot_context_keys(
            &meta.current_slot,
            &bridge,
            universe,
            &spec.expected_isolation_keys,
            config.mirror,
            &mut em,
        );

        // 槽 0：污染源锚点（重数=1、合规入库、同隔离域）。
        let src_sv = &meta.slots[0];
        em.assert(format!("(= {} 1)", src_sv.mult_var));
        em.assert(slot_matches_any_sig(&src_sv.event_slot, source_sigs));
        let src_ok = side_event_ok(
            &src_sv.event_slot,
            0,
            universe,
            config.mirror,
            None,
            &mut em,
        );
        em.assert(src_ok);
        if !spec.expected_isolation_keys.is_empty() {
            em.assert(same_partition_key(
                &src_sv.event_slot,
                &meta.current_slot,
                &spec.expected_isolation_keys,
            ));
        }
        if config.clock != ClockDiscipline::Arrival {
            let src_non_future = tier2_bucket_in_life(&src_sv.bucket_var, &meta.buckets, None);
            em.assert(src_non_future);
            for pre_sv in &meta.slots[1..=num_slots] {
                em.assert(format!(
                    "(=> (> {} 0) (>= {} {}))",
                    pre_sv.mult_var, pre_sv.bucket_var, src_sv.bucket_var
                ));
            }
        }
        let mut slot_env_sels: Vec<BTreeMap<usize, String>> = Vec::with_capacity(num_slots);
        let mut slot_deny_bypasses: Vec<BTreeMap<usize, ApprovalDenyBypassVar>> =
            Vec::with_capacity(num_slots);
        let mut has_uncomp_approval_provider = false;
        for (post_idx, post_sv) in meta.slots[(1 + num_slots)..total_slots].iter().enumerate() {
            if config.clock != ClockDiscipline::Arrival {
                em.assert(format!(
                    "(=> (> {} 0) (<= {} {}))",
                    post_sv.mult_var, post_sv.bucket_var, src_sv.bucket_var
                ));
            }
            let ap_res = bridge_approval_blocks_for_slot(
                bundle,
                universe,
                &post_sv.event_slot,
                &ap_blocks[post_idx],
                all_literals,
                &spec.approval_trusted_orgs,
                spec.approval_trusted_org_attr.as_deref(),
                config,
                &mut em,
            );
            has_uncomp_approval_provider |= ap_res.has_uncomp_provider;
            let o_l = side_event_ok(
                &post_sv.event_slot,
                0,
                universe,
                config.mirror,
                None,
                &mut em,
            );
            let in_life = tier2_bucket_in_life(
                &post_sv.bucket_var,
                &meta.buckets,
                spec.approval_lifetime_secs,
            );
            let bound = slot_is_bound_approval(
                &post_sv.event_slot,
                &meta.current_slot,
                &bridge,
                universe,
                index,
                Some(bundle.augmented_schema().as_ref()),
                approval_sigs,
                approval_permit_envs,
                approval_has_temporal,
                &ap_res,
                spec,
                &mut em,
            );
            slot_env_sels.push(ap_res.env_sel_vars);
            slot_deny_bypasses.push(ap_res.deny_bypass_vars);
            let active = format!("(> {} 0)", post_sv.mult_var);
            let prem = smt_and_many(&[&active, &o_l, &in_life]);
            em.assert(format!("(=> {prem} (not {bound}))"));
        }

        let prov_bindings =
            emit_provider_constraints(&[(bundle, &bridge, index)], None, config, &mut em);
        assert_provider_bindings_no_error(&prov_bindings, &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(CheckOutcome::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            });
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        match proxy.execute_compiled_frame(active_base, &frame).await? {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    plan,
                    index,
                    all_literals,
                    bundle,
                    env_bundle,
                )?;
                let checked_slots: Vec<(&SymEventSlot, bool)> = meta.slots
                    [(1 + num_slots)..total_slots]
                    .iter()
                    .map(|sv| {
                        let active = map
                            .get(&sv.mult_var)
                            .and_then(|s| decode_smt_int(s))
                            .is_some_and(|v| v > 0);
                        (&sv.event_slot, active)
                    })
                    .collect();
                let ap_overrides = decode_and_merge_approval_states(
                    raw_model,
                    &map,
                    &checked_slots,
                    ap_blocks,
                    &slot_env_sels,
                    &slot_deny_bypasses,
                    all_literals,
                    universe,
                    bundle,
                    config.mirror,
                );
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_tainted_or_budget(
                    &meta, num_slots, &map, &cedar, universe, vs, config,
                )? {
                    MaterializedTrace::OverBudget {
                        required_len,
                        witness,
                    } => {
                        if !provider_tier_allows_symbolic_sat(provider_tier)
                            || has_uncomp_approval_provider
                        {
                            return Ok(CheckOutcome::Unknown {
                                reason: format!(
                                    "保守回退：{provider_tier:?} 下双段重数信息流超重放预算模型（required_len={required_len}）无法复核外部 Provider 语义"
                                ),
                            });
                        }
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
                            )
                            .with_bound_certificate(bound_cert),
                            required_len,
                            reason: "双段重数信息流越界模型超过重放预算".into(),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(mut events) => {
                        apply_approval_request_overrides(
                            &mut events,
                            &ap_overrides,
                            &map,
                            &cedar,
                            universe,
                            bundle,
                            config.mirror,
                        )?;
                        return replay_and_verify_flow(
                            bundle,
                            env_bundle,
                            &replay_query,
                            provider_tier,
                            has_uncomp_approval_provider,
                            &events,
                            universe,
                            approval_permit_envs,
                            spec,
                            config,
                        );
                    }
                }
            }
        }
    }
    if approval_has_temporal {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：审批/委托动作裁决含时序守卫，无法对历史审批获准性签发无界证明"
                .into(),
        });
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable)
            .with_bound_certificate(bound_cert),
    })
}

fn materialize_tier2_tainted_or_budget(
    meta: &Tier2EncodedMeta,
    num_slots: usize,
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &cedar_policy_core::validator::ValidatorSchema,
    config: &AnalysisConfig,
) -> Result<MaterializedTrace> {
    let current_ts = extracted
        .get(&meta.current_ts_var)
        .and_then(|s| decode_smt_int(s))
        .and_then(|v| i64::try_from(v).ok())
        .unwrap_or(0);
    // 相位：0 = pre（源前），1 = src（污染源锚点），2 = post（源后）。
    let mut active: Vec<(usize, u128, usize, u8)> = Vec::new();
    let mut total_history: u128 = 0;
    for (idx, sv) in meta.slots.iter().enumerate() {
        let m = extracted
            .get(&sv.mult_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as u128)
            .unwrap_or(0);
        if m == 0 {
            continue;
        }
        let b = extracted
            .get(&sv.bucket_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as usize)
            .unwrap_or(0);
        let phase = if idx == 0 {
            1u8
        } else if idx <= num_slots {
            0u8
        } else {
            2u8
        };
        total_history = total_history.saturating_add(m);
        active.push((idx, m, b, phase));
    }
    let max_replay = config.replay_budget.max_replay_events;
    if total_history > max_replay as u128 {
        return materialize_tier2_or_budget(
            meta,
            extracted,
            cedar,
            universe,
            vs,
            DeploymentSchedule::ColdStart,
            config,
        );
    }

    let mut ordered: Vec<Event> = Vec::with_capacity((total_history as usize) + 1);
    if config.clock == ClockDiscipline::StrictTicks {
        // 严格时钟按桶从旧到新分配递增整数戳；同桶内按 pre < src < post 顺序分配。
        for b_idx in (0..meta.buckets.len()).rev() {
            let Tier2Bucket::AgeRange(r) = meta.buckets[b_idx] else {
                continue;
            };
            let mut in_bucket: Vec<(usize, u128, u8)> = active
                .iter()
                .filter(|&&(_, _, bi, _)| bi == b_idx)
                .map(|&(idx, m, _, ph)| (idx, m, ph))
                .collect();
            if in_bucket.is_empty() {
                continue;
            }
            in_bucket.sort_by_key(|&(idx, _, ph)| (ph, idx));
            let total_b: i128 = in_bucket.iter().map(|(_, m, _)| *m as i128).sum();
            let min_age = (r.min_age as i128).max(1);
            let newest_ts = (current_ts as i128) - min_age;
            let mut cursor = (newest_ts - total_b + 1).max(i64::MIN as i128);
            for (slot_idx, m, _) in in_bucket {
                let base = build_event_from_slot(
                    current_ts,
                    &meta.slots[slot_idx].event_slot,
                    extracted,
                    Some(cedar),
                    universe,
                    vs,
                    config.mirror,
                    false,
                )?;
                for _ in 0..m {
                    let ts = cursor.clamp(i64::MIN as i128, i64::MAX as i128) as i64;
                    cursor += 1;
                    ordered.push(base.clone().into_builder().timestamp(ts).build());
                }
            }
        }
    } else {
        let rep_ts = |b: Tier2Bucket| -> i64 {
            match b {
                Tier2Bucket::AgeRange(r) => {
                    let max_valid = (current_ts as i128) - (i64::MIN as i128);
                    let age = (r.min_age as i128).min(max_valid);
                    ((current_ts as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128) as i64
                }
                Tier2Bucket::FutureArrival => current_ts.saturating_add(1),
            }
        };
        for phase in [0u8, 1u8, 2u8] {
            let mut seg: Vec<(i64, usize, Event)> = Vec::new();
            for &(slot_idx, m, b_idx, ph) in &active {
                if ph != phase {
                    continue;
                }
                let Some(&bucket) = meta.buckets.get(b_idx) else {
                    return Err(Error::Serialization(format!(
                        "双段重数模型桶下标越界: b_idx={b_idx}, buckets_len={}",
                        meta.buckets.len()
                    )));
                };
                let ts = rep_ts(bucket);
                let base = build_event_from_slot(
                    ts,
                    &meta.slots[slot_idx].event_slot,
                    extracted,
                    Some(cedar),
                    universe,
                    vs,
                    config.mirror,
                    false,
                )?;
                for _ in 0..m {
                    seg.push((ts, slot_idx, base.clone()));
                }
            }
            if config.clock != ClockDiscipline::Arrival {
                seg.sort_by_key(|(ts, idx, _)| (*ts, *idx));
            }
            ordered.extend(seg.into_iter().map(|(_, _, e)| e));
        }
    }
    let cur_ev = build_event_from_slot(
        current_ts,
        &meta.current_slot,
        extracted,
        Some(cedar),
        universe,
        vs,
        config.mirror,
        true,
    )?;
    ordered.push(cur_ev);
    Ok(MaterializedTrace::Events(ordered))
}

#[allow(clippy::too_many_arguments)]
async fn solve_flow_tier3(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    cedar_prefix: &str,
    base_compiled: &CompiledBaseScript,
    base_builtins: &BTreeSet<String>,
    target_terms: &[Term],
    spec: &FlowQuerySpec,
    source_sigs: &[usize],
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    approval_has_temporal: bool,
    k_max: usize,
    tier_used: TierLevel,
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let replay_query = CustomEnvQuery {
        target_terms: target_terms.to_vec(),
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    let k_stages: Vec<usize> = if k_max > 2 {
        vec![2, k_max]
    } else {
        vec![k_max]
    };
    let mut ap_cache = ApprovalSlotCache::new(cedar_prefix, base_builtins, literal_entities);
    for k in k_stages {
        ap_cache
            .ensure_slots(
                bundle,
                universe,
                approval_permit_envs,
                approval_has_temporal,
                k,
                config,
            )
            .await?;
        if let Some(reason) = ap_cache.unsupported_reason.clone() {
            return Ok(CheckOutcome::Unknown { reason });
        }
        let active_base = ap_cache.compiled.as_ref().unwrap_or(base_compiled);
        let ap_blocks = &ap_cache.per_slot[..k];
        let all_literals = &ap_cache.all_literals;
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(plan, index, all_literals, &mut em);
        let bridge = CedarBridge::build(plan, index, &mut em);
        prefer_int2bv_for_bridge(plan, &bridge, &mut em);
        let meta = encode_tier3_bounded(
            &[(bundle, &bridge)],
            universe,
            k,
            DeploymentSchedule::ColdStart,
            config,
            &mut em,
        );
        let n = k;
        constrain_current_slot_context_keys(
            &meta.slots[n].event_slot,
            &bridge,
            universe,
            &spec.expected_isolation_keys,
            config.mirror,
            &mut em,
        );
        let t3_ap = emit_flow_tier3_violation_assert(
            bundle,
            index,
            &meta,
            &bridge,
            universe,
            source_sigs,
            approval_sigs,
            approval_permit_envs,
            approval_has_temporal,
            ap_blocks,
            all_literals,
            spec,
            config,
            &mut em,
        );
        if config.tier2.platform_contract.is_any_enabled() {
            crate::verifier::emit_tier3_platform_contract_axioms(
                &meta, universe, None, config, &mut em,
            );
        }
        let prov_bindings =
            emit_provider_constraints(&[(bundle, &bridge, index)], None, config, &mut em);
        assert_provider_bindings_no_error(&prov_bindings, &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(CheckOutcome::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            });
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        match proxy.execute_compiled_frame(active_base, &frame).await? {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    plan,
                    index,
                    all_literals,
                    bundle,
                    env_bundle,
                )?;
                let checked_slots: Vec<(&SymEventSlot, bool)> = meta
                    .slots
                    .iter()
                    .take(k)
                    .map(|sv| {
                        let active = map.get(&sv.active_var).is_some_and(|s| s.trim() == "true");
                        (&sv.event_slot, active)
                    })
                    .collect();
                let ap_overrides = decode_and_merge_approval_states(
                    raw_model,
                    &map,
                    &checked_slots,
                    ap_blocks,
                    &t3_ap.env_sels,
                    &t3_ap.deny_bypasses,
                    all_literals,
                    universe,
                    bundle,
                    config.mirror,
                );
                let vs = bundle.augmented_schema().as_ref();
                let mut events =
                    materialize_tier3_trace(&meta, &map, &cedar, universe, vs, config.mirror)?;
                apply_approval_request_overrides(
                    &mut events,
                    &ap_overrides,
                    &map,
                    &cedar,
                    universe,
                    bundle,
                    config.mirror,
                )?;
                return replay_and_verify_flow(
                    bundle,
                    env_bundle,
                    &replay_query,
                    provider_tier,
                    t3_ap.has_uncomp_provider,
                    &events,
                    universe,
                    approval_permit_envs,
                    spec,
                    config,
                );
            }
        }
    }
    if approval_has_temporal {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：审批/委托动作裁决含时序守卫，无法签发有界证明".into(),
        });
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, tier_used)
            .with_bound_certificate(bound_cert),
    })
}

struct Tier3ApprovalSlotMeta {
    env_sels: Vec<BTreeMap<usize, String>>,
    deny_bypasses: Vec<BTreeMap<usize, ApprovalDenyBypassVar>>,
    has_uncomp_provider: bool,
}

#[allow(clippy::too_many_arguments)]
fn emit_flow_tier3_violation_assert(
    bundle: &CompiledDogwoodBundle,
    index: &CedarScriptIndex,
    meta: &Tier3EncodedMeta,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    source_sigs: &[usize],
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    approval_has_temporal: bool,
    ap_blocks: &[SlotApprovalBlocks<'_>],
    all_literals: &BTreeSet<(String, String)>,
    spec: &FlowQuerySpec,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> Tier3ApprovalSlotMeta {
    let n = meta.slots.len() - 1;
    let cur = &meta.slots[n];
    let mut o_flags = Vec::with_capacity(n);
    let mut approved_flags = Vec::with_capacity(n);
    let mut slot_env_sels = Vec::with_capacity(n);
    let mut slot_deny_bypasses = Vec::with_capacity(n);
    let mut has_uncomp_approval_provider = false;
    for (j, s) in meta.slots.iter().enumerate().take(n) {
        let ap_res = bridge_approval_blocks_for_slot(
            bundle,
            universe,
            &s.event_slot,
            &ap_blocks[j],
            all_literals,
            &spec.approval_trusted_orgs,
            spec.approval_trusted_org_attr.as_deref(),
            config,
            em,
        );
        has_uncomp_approval_provider |= ap_res.has_uncomp_provider;
        let o_j = side_event_ok(&s.event_slot, 0, universe, config.mirror, None, em);
        let active_ok = smt_and_many(&[&s.active_var, &o_j]);
        o_flags.push(active_ok.clone());

        let diff = format!("(- {} {})", cur.ts_var, s.ts_var);
        let in_life = match spec.approval_lifetime_secs {
            Some(w) => format!("(and (>= {diff} 0) (<= {diff} {w}))"),
            None => format!("(>= {diff} 0)"),
        };
        let bound = slot_is_bound_approval(
            &s.event_slot,
            &cur.event_slot,
            bridge,
            universe,
            index,
            Some(bundle.augmented_schema().as_ref()),
            approval_sigs,
            approval_permit_envs,
            approval_has_temporal,
            &ap_res,
            spec,
            em,
        );
        slot_env_sels.push(ap_res.env_sel_vars);
        slot_deny_bypasses.push(ap_res.deny_bypass_vars);
        let is_ap = smt_and_many(&[&active_ok, &in_life, &bound]);
        approved_flags.push(em.define_fun(&format!("fl_ap_{j}"), "Bool", &is_ap));
    }

    if spec.untrusted_sources.is_empty() {
        for ap in &approved_flags {
            em.assert(format!("(not {ap})"));
        }
        return Tier3ApprovalSlotMeta {
            env_sels: slot_env_sels,
            deny_bypasses: slot_deny_bypasses,
            has_uncomp_provider: has_uncomp_approval_provider,
        };
    }

    let mut branches = Vec::new();
    for u in 0..n {
        let is_src = slot_matches_any_sig(&meta.slots[u].event_slot, source_sigs);
        let same_k = if spec.expected_isolation_keys.is_empty() {
            "true".to_string()
        } else {
            same_partition_key(
                &meta.slots[u].event_slot,
                &cur.event_slot,
                &spec.expected_isolation_keys,
            )
        };
        let mut parts = vec![o_flags[u].clone(), is_src, same_k];
        for ap in &approved_flags[(u + 1)..n] {
            parts.push(format!("(not {ap})"));
        }
        let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
        branches.push(smt_and_many(&refs));
    }
    let refs: Vec<&str> = branches.iter().map(String::as_str).collect();
    em.assert(smt_or_many(&refs));
    Tier3ApprovalSlotMeta {
        env_sels: slot_env_sels,
        deny_bypasses: slot_deny_bypasses,
        has_uncomp_provider: has_uncomp_approval_provider,
    }
}

#[allow(clippy::too_many_arguments)]
fn replay_and_verify_flow(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    query: &CustomEnvQuery,
    provider_tier: ProviderModelTier,
    has_uncomp_approval_provider: bool,
    events: &[Event],
    universe: &EventUniverse,
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    spec: &FlowQuerySpec,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let verifier = ReplayVerifier::new(config.clone());
    let replay_spec = ReplaySideSpec {
        label: "policy",
        lowered: bundle.lowered(),
        engine_mode: bundle.engine_mode(),
        expected_decision: query.expected_decision,
        expect_error: query.expect_error,
        expected_leaves: &query.expected_leaves,
    };
    let res = verifier
        .verify_sides(&[replay_spec], DeploymentSchedule::ColdStart, events)
        .and_then(|run| {
            if !query.target_terms.is_empty() {
                let step = events.len().saturating_sub(1);
                let Some((concrete_req, concrete_ents)) =
                    run.last_cedar_envs.first().and_then(Option::as_ref)
                else {
                    return Err(Error::ReplayMismatch {
                        step,
                        detail: "末端事件未进入 Cedar 策略引擎，无法复核信息流目标".into(),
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
            let ingested = &run.witness.verdicts[0].ingested_mask;
            let step_decs = &run.step_decisions[0];
            verify_flow_violation_concrete(
                events,
                ingested,
                step_decs,
                universe,
                approval_permit_envs,
                spec,
            )?;
            Ok(run.witness)
        });
    match res {
        Ok(witness) => {
            if provider_tier == ProviderModelTier::ContractOverApprox {
                Ok(external_provider_symbolic_sat(
                    config,
                    provider_tier,
                    TierLevel::Tier3BoundedK(events.len().saturating_sub(1)),
                    DeploymentSchedule::ColdStart,
                    None,
                    events.len() as u128,
                    "流周界重放缺少外部 ProviderResolver（resolver = None），缺失实现触发的 fail-closed Deny/报错不可标为 VerifiedReplay",
                ))
            } else {
                Ok(CheckOutcome::Counterexample { witness })
            }
        }
        Err(Error::ReplayMismatch { detail, .. })
            if provider_tier == ProviderModelTier::ContractOverApprox
                && !is_clock_discipline_mismatch(&detail) =>
        {
            Ok(external_provider_symbolic_sat(
                config,
                provider_tier,
                TierLevel::Tier3BoundedK(events.len().saturating_sub(1)),
                DeploymentSchedule::ColdStart,
                None,
                events.len() as u128,
                &detail,
            ))
        }
        Err(Error::ReplayMismatch { detail, .. })
            if provider_tier == ProviderModelTier::UninterpretedCongruence
                || has_uncomp_approval_provider =>
        {
            Ok(CheckOutcome::Unknown {
                reason: format!(
                    "ProviderModelTier::UninterpretedCongruence 单次原生复核未复现信息流越界: {detail}"
                ),
            })
        }
        Err(err) => Err(err),
    }
}

fn event_action_matches(ev: &Event, spec: &str) -> bool {
    let full = if ev.namespace().is_empty() {
        format!("\"{}\"", ev.action())
    } else {
        format!("{}::\"{}\"", ev.namespace().join("::"), ev.action())
    };
    let with_kind = format!("{full}::{}", ev.kind());
    spec == full || spec == with_kind || spec == ev.action()
}

fn event_request_ctx_field(ev: &Event, path: &[String]) -> Option<Value> {
    let (head, tail) = path.split_first()?;
    for (k, v) in ev.request_context_groups() {
        if k == head {
            if tail.is_empty() {
                return (!v.is_null()).then(|| v.clone());
            }
            let Value::Object(map) = v else {
                return None;
            };
            return lookup_nested_path(map, tail).cloned();
        }
    }
    None
}

fn format_entity_uid_canonical(ty: &str, id: &str) -> String {
    format!("{ty}::\"{}\"", id.escape_debug())
}

fn uid_matches_trusted_org(uid_canonical: &str, trusted_orgs: &[String]) -> bool {
    trusted_orgs.iter().any(|org| {
        org == uid_canonical
            || EntityUid::from_str(org).is_ok_and(|parsed| {
                format_entity_uid_canonical(
                    &parsed.type_name().to_string(),
                    parsed.id().unescaped(),
                ) == uid_canonical
            })
    })
}

fn concrete_principal_in_trusted_orgs(
    ev: &Event,
    cur: Option<&Event>,
    trusted_orgs: &[String],
    trusted_org_attr: Option<&str>,
) -> bool {
    let principal_uid =
        ev.principal().or_else(
            || match event_logged_field(ev, &["callerPrincipal".to_string()]) {
                Some(Value::Entity { ty, id }) => Some(format_entity_uid_canonical(ty, id)),
                _ => None,
            },
        );
    let Some(p_uid) = principal_uid else {
        return false;
    };
    if uid_matches_trusted_org(&p_uid, trusted_orgs) {
        return true;
    }
    // 遍历实体父级图（决策类审批仅读自身实体存储，非决策类回退检查末端 `cur`）。
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = vec![p_uid.clone()];
    while let Some(node) = stack.pop() {
        if !visited.insert(node.clone()) {
            continue;
        }
        if uid_matches_trusted_org(&node, trusted_orgs) {
            return true;
        }
        for holder in [Some(ev), cur].into_iter().flatten() {
            for parent in holder.entity_parents(&node) {
                if let Value::Entity { ty, id } = parent {
                    stack.push(format_entity_uid_canonical(ty, id));
                }
            }
        }
    }
    let attr_candidates: Vec<&str> = match trusted_org_attr {
        Some(a) => vec![a],
        None => vec!["org", "organization", "tenant"],
    };
    for holder in [Some(ev), cur].into_iter().flatten() {
        for (k, v) in holder.entity_attributes(&p_uid) {
            if !attr_candidates.contains(&k) {
                continue;
            }
            let matched = match v {
                Value::String(s) => trusted_orgs.iter().any(|org| org == s),
                Value::Entity { ty, id } => {
                    uid_matches_trusted_org(&format_entity_uid_canonical(ty, id), trusted_orgs)
                }
                _ => false,
            };
            if matched {
                return true;
            }
        }
    }
    false
}

fn concrete_event_requires_allow(
    ev: &Event,
    universe: &EventUniverse,
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
) -> bool {
    approval_permit_envs.keys().any(|&sig_id| {
        let sig = &universe.signatures[sig_id];
        sig.namespace.as_slice() == ev.namespace()
            && sig.action == ev.action()
            && sig.kind == ev.kind()
    })
}

fn is_concrete_bound_approval(
    ev: &Event,
    step: usize,
    cur: &Event,
    step_decisions: &[Option<DecisionKind>],
    universe: &EventUniverse,
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    spec: &FlowQuerySpec,
) -> bool {
    if !spec
        .trusted_approvals
        .iter()
        .any(|a| event_action_matches(ev, a))
    {
        return false;
    }
    let requires_allow = concrete_event_requires_allow(ev, universe, approval_permit_envs);
    if requires_allow && step_decisions.get(step).copied().flatten() != Some(DecisionKind::Allow) {
        return false;
    }
    let diff = i128::from(cur.timestamp()) - i128::from(ev.timestamp());
    if diff < 0 {
        return false;
    }
    if let Some(w) = spec.approval_lifetime_secs
        && diff > i128::from(w)
    {
        return false;
    }
    if !spec.expected_isolation_keys.is_empty() {
        if !events_same_keys(ev, cur, &spec.expected_isolation_keys) {
            return false;
        }
    } else {
        let cp_key = vec!["callerPrincipal".to_string()];
        if spec.approval_trusted_orgs.is_empty()
            && (!universe.tracked_fields.contains_key(&cp_key)
                || !events_same_keys(ev, cur, std::slice::from_ref(&cp_key)))
        {
            return false;
        }
        let cr_key = vec!["callerResource".to_string()];
        let ev_sig = universe.signatures.iter().find(|s| {
            s.namespace.as_slice() == ev.namespace()
                && s.action == ev.action()
                && s.kind == ev.kind()
        });
        let check_logged_cr = ev_sig.is_some_and(|sig| {
            sig_has_compatible_resource(sig, universe)
                && universe.tracked_fields.contains_key(&cr_key)
        });
        if check_logged_cr {
            if !events_same_keys(ev, cur, std::slice::from_ref(&cr_key)) {
                return false;
            }
        } else if ev_sig.is_none() || !universe.tracked_fields.contains_key(&cr_key) {
            let ev_res = event_logged_field(ev, &cr_key)
                .and_then(|v| match v {
                    Value::Entity { ty, id } => Some(format_entity_uid_canonical(ty, id)),
                    _ => None,
                })
                .or_else(|| ev.resource());
            let cur_res = event_logged_field(cur, &cr_key)
                .and_then(|v| match v {
                    Value::Entity { ty, id } => Some(format_entity_uid_canonical(ty, id)),
                    _ => None,
                })
                .or_else(|| cur.resource());
            if let (Some(er), Some(cr)) = (ev_res, cur_res)
                && er != cr
            {
                return false;
            }
        }
    }
    let cur_entities = (!requires_allow).then_some(cur);
    if !spec.approval_trusted_orgs.is_empty()
        && !concrete_principal_in_trusted_orgs(
            ev,
            cur_entities,
            &spec.approval_trusted_orgs,
            spec.approval_trusted_org_attr.as_deref(),
        )
    {
        return false;
    }
    for cp in &spec.critical_params {
        let Some(hv) = event_logged_field(ev, cp) else {
            return false;
        };
        let Some(cv) = event_request_ctx_field(cur, cp) else {
            return false;
        };
        if hv != &cv {
            return false;
        }
    }
    true
}

fn verify_flow_violation_concrete(
    events: &[Event],
    ingested_mask: &[bool],
    step_decisions: &[Option<DecisionKind>],
    universe: &EventUniverse,
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    spec: &FlowQuerySpec,
) -> Result<()> {
    let Some(cur) = events.last() else {
        return Err(Error::ReplayMismatch {
            step: 0,
            detail: "信息流候选迹为空".into(),
        });
    };
    let prefix = &events[..events.len() - 1];
    let is_ingested = |i: usize| ingested_mask.get(i).copied().unwrap_or(false);
    let violated = if spec.untrusted_sources.is_empty() {
        !prefix.iter().enumerate().any(|(i, ev)| {
            is_ingested(i)
                && is_concrete_bound_approval(
                    ev,
                    i,
                    cur,
                    step_decisions,
                    universe,
                    approval_permit_envs,
                    spec,
                )
        })
    } else {
        let mut found = false;
        for (u, ev) in prefix.iter().enumerate() {
            if !is_ingested(u) {
                continue;
            }
            let is_src = spec
                .untrusted_sources
                .iter()
                .any(|a| event_action_matches(ev, a));
            let same_k = spec.expected_isolation_keys.is_empty()
                || events_same_keys(ev, cur, &spec.expected_isolation_keys);
            if is_src && same_k {
                let cleansed = prefix[(u + 1)..].iter().enumerate().any(|(off, ap)| {
                    let step = u + 1 + off;
                    is_ingested(step)
                        && is_concrete_bound_approval(
                            ap,
                            step,
                            cur,
                            step_decisions,
                            universe,
                            approval_permit_envs,
                            spec,
                        )
                });
                if !cleansed {
                    found = true;
                    break;
                }
            }
        }
        found
    };
    if !violated {
        return Err(Error::ReplayMismatch {
            step: events.len() - 1,
            detail: "具体物化轨迹未违反信息流周界 I_flow".into(),
        });
    }
    Ok(())
}

/// 完成事件驱动的配额竞态查询规格（缺陷 #6，落实 M-3）。
#[derive(Debug, Clone)]
pub struct QuotaRaceQuerySpec {
    pub completion_action: String,
    pub intended_limit: u64,
    pub window_secs: u64,
    pub weight_field: Option<Vec<String>>,
    pub isolation_keys: Vec<Vec<String>>,
}

const MAX_QUOTA_HYBRID_HIST_SLOTS: usize = 32;
const MAX_QUOTA_HETERO_PROOF_SLOTS: usize = 96;

struct PreparedQuotaHybridBlocks {
    use_closed: bool,
    input_mirror_paths: Vec<Vec<String>>,
    plans: Vec<CedarAnchorPlan>,
    indices: Vec<CedarScriptIndex>,
    dec_ids: Vec<String>,
    literal_entities: BTreeSet<(String, String)>,
    compiled_base: CompiledBaseScript,
    buckets: Vec<Tier2Bucket>,
}

enum QuotaHybridStep {
    Unsat,
    Found(Box<CheckOutcome>),
    Unknown(String),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QuotaStepKind {
    NonQuota,
    ClosedUnchecked,
    ClosedLast,
    InflightChecked,
    InflightIntermediate,
}

fn shared_current_decision_weight_context_target<'a>(
    universe: &'a EventUniverse,
    wf: &[String],
) -> Option<&'a [String]> {
    if universe.current_decision_sigs.is_empty() {
        return None;
    }
    let mut common: Option<&'a [String]> = None;
    for &sig_id in &universe.current_decision_sigs {
        let sig = universe.signatures.get(sig_id)?;
        if !sig.side_valid.first().copied().unwrap_or(false) {
            continue;
        }
        let target = sig_context_pin_target(sig, 0, wf)?;
        match common {
            None => common = Some(target),
            Some(prev) if prev == target => {}
            Some(_) => return None,
        }
    }
    common
}

fn all_current_decision_sigs_pin_weight(universe: &EventUniverse, wf: &[String]) -> bool {
    shared_current_decision_weight_context_target(universe, wf).is_some()
}

fn witness_last_logged_int_positive(witness: &TraceWitness, path: &[String]) -> bool {
    let Some(last) = witness.events.last() else {
        return false;
    };
    let mut cur = &last.logged;
    for seg in path {
        let Some(next) = cur.get(seg.as_str()) else {
            return false;
        };
        cur = next;
    }
    cur.as_i64().is_some_and(|n| n > 0)
}

fn has_other_permitted_action_env(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    config: &AnalysisConfig,
) -> bool {
    bundle.envs().iter().any(|other| {
        !std::ptr::eq(other, env_bundle)
            && universe.current_decision_sigs.iter().any(|&sid| {
                sig_matches_action_spec(&universe.signatures[sid], &other.env_summary().action)
            })
            && *other.decision_term(config.decision_mode) != Term::from(false)
    })
}

fn build_context_path_positive_term(symenv: &SymEnv, path: &[String]) -> Option<Term> {
    let mut cur = symenv.request.context.clone();
    let mut pres_cond: Option<Term> = None;
    for seg in path {
        if let TermType::Option { ty } = cur.type_of() {
            let is_s = term_factory::is_some(cur.clone());
            pres_cond = Some(match pres_cond {
                Some(p) => term_factory::and(p, is_s),
                None => is_s,
            });
            cur = term_factory::ite(
                term_factory::is_some(cur.clone()),
                term_factory::option_get(cur),
                ty.default_literal(symenv),
            );
        }
        let TermType::Record { rty } = cur.type_of() else {
            return None;
        };
        if !rty.contains_key(seg.as_str()) {
            return None;
        }
        cur = term_factory::record_get(cur, &SmolStr::new(seg));
    }
    if let TermType::Option { ty } = cur.type_of() {
        let is_s = term_factory::is_some(cur.clone());
        pres_cond = Some(match pres_cond {
            Some(p) => term_factory::and(p, is_s),
            None => is_s,
        });
        cur = term_factory::ite(
            term_factory::is_some(cur.clone()),
            term_factory::option_get(cur),
            ty.default_literal(symenv),
        );
    }
    match cur.type_of() {
        TermType::Bitvec { n } if n.get() == 64 => {
            let pos = term_factory::bvslt(Term::from(0i64), cur);
            Some(match pres_cond {
                Some(p) => term_factory::and(p, pos),
                None => pos,
            })
        }
        _ => None,
    }
}

fn assert_pinned_input_mirrors(
    slot: &SymEventSlot,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    input_mirror_paths: &[Vec<String>],
    mirror: MirrorMode,
    guard: &str,
    em: &mut SmtEmitter,
) {
    if mirror != MirrorMode::Strict || guard == "false" {
        return;
    }
    for &sig_id in &universe.current_decision_sigs {
        let Some(sig) = universe.signatures.get(sig_id) else {
            continue;
        };
        let is_sig = slot.matches_sig(sig_id);
        if is_sig == "false" {
            continue;
        }
        let prem = smt_and_many(&[guard, &is_sig]);
        for path in input_mirror_paths {
            let Some(target) = sig_context_pin_target(sig, 0, path) else {
                continue;
            };
            let Some(fv) = slot.fields.get(path) else {
                continue;
            };
            let cv = bridge.resolve_context_path(target);
            prefer_int2bv_for_symval(&cv, em);
            if !cv.is_statically_absent() && cv.unsupported_reason().is_none() {
                let eq = sym_opt_dom_eq(Some(&fv.as_sym_val()), Some(&cv));
                if eq == "true" {
                    continue;
                }
                if prem == "true" {
                    em.assert(eq);
                } else {
                    em.assert(format!("(=> {prem} {eq})"));
                }
            }
        }
    }
}

/// 以“Tier-2 闭合历史重数槽 + 末端并发在途请求槽”混合编码快速检索完成事件配额竞态反例；
/// 仅当无限制异构归纳过近似（所有前置槽主体/资源/上下文/nonce/权重完全独立）证明 UNSAT 时才签发 `Proved`。
pub async fn solve_quota_race_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    spec: &QuotaRaceQuerySpec,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    if config.tier2.platform_contract.is_any_enabled() {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：配额竞态查询暂不支持在启用 platform_contract 公理时求解".into(),
        });
    }
    let provider_tier = env_provider_tier(bundle, env_bundle, config);
    let mut extra_fields: Vec<Vec<String>> = spec.isolation_keys.clone();
    if let Some(wf) = &spec.weight_field {
        extra_fields.push(wf.clone());
    }
    let universe =
        EventUniverse::build_with_extra_fields(&[bundle], env_bundle.env(), &extra_fields);
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    if spec.intended_limit == 0 {
        let dec_term = env_bundle.decision_term(config.decision_mode);
        if *dec_term == Term::from(false) {
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory)
                    .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
            });
        }
        let mut target_terms = vec![dec_term.clone()];
        if let Some(wf) = &spec.weight_field {
            let pin_target = shared_current_decision_weight_context_target(&universe, wf);
            let Some(ctx_wf) = (config.mirror == MirrorMode::Strict)
                .then_some(pin_target)
                .flatten()
            else {
                let probe_wf = pin_target.unwrap_or(wf.as_slice());
                if let Some(pos_term) =
                    build_context_path_positive_term(env_bundle.symenv(), probe_wf)
                {
                    let q = CustomEnvQuery {
                        target_terms: vec![dec_term.clone(), pos_term],
                        mode: EnvQueryMode::ExactOrBounded,
                        expected_decision: Some(DecisionKind::Allow),
                        expect_error: false,
                        expected_leaves: BTreeMap::new(),
                    };
                    let out =
                        crate::verifier::solve_env_custom_query(bundle, env_bundle, &q, config)
                            .await?;
                    if matches!(
                        &out,
                        CheckOutcome::Counterexample { witness }
                            if witness_last_logged_int_positive(witness, wf)
                    ) {
                        return Ok(out);
                    }
                }
                return Ok(CheckOutcome::Unknown {
                    reason: format!(
                        "保守回退：intended_limit == 0 加权配额要求 MirrorMode::Strict 且全部目标决策签名将 `{}` 对称 pin 至同一 `context.<target>`（当前 mirror={:?}）",
                        wf.join("."),
                        config.mirror
                    ),
                });
            };
            let Some(pos_term) = build_context_path_positive_term(env_bundle.symenv(), ctx_wf)
            else {
                return Ok(CheckOutcome::Unknown {
                    reason: format!(
                        "保守回退：intended_limit == 0 下无法在当前请求上下文解析 64 位整数权重字段 `{}`",
                        ctx_wf.join(".")
                    ),
                });
            };
            target_terms.push(pos_term);
        }
        let q = CustomEnvQuery {
            target_terms,
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let out = crate::verifier::solve_env_custom_query(bundle, env_bundle, &q, config).await?;
        if spec.weight_field.is_some()
            && matches!(out, CheckOutcome::Proved { .. })
            && has_other_permitted_action_env(bundle, env_bundle, &universe, config)
        {
            return Ok(CheckOutcome::Unknown {
                reason: "保守回退：intended_limit == 0 存在其他可放行角色环境，非正权重末端请求无法独立排除跨角色前置超额".into(),
            });
        }
        return Ok(out);
    }

    let completion_resp_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| {
            sig_matches_action_spec(s, &spec.completion_action)
                && (!s.is_decision || spec.completion_action.contains(&format!("::{}", s.kind)))
        })
        .map(|s| s.id)
        .collect();
    let non_call_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| {
            !universe.current_decision_sigs.contains(&s.id)
                && !completion_resp_sigs.contains(&s.id)
                && bundle
                    .executable_leaves()
                    .iter()
                    .any(|leaf| condition_mentions_sig(&leaf.condition, s))
        })
        .map(|s| s.id)
        .collect();

    let extra_windows = [spec.window_secs];
    let extra_features = 1 + usize::from(spec.weight_field.is_some());
    let Some((schedule, bcert, _notes)) = compute_extended_flat_schedule(
        bundle.executable_leaves(),
        Some(&universe),
        1,
        &extra_windows,
        extra_features,
        config,
    ) else {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：配额规则含非扁平重数时序片段".into(),
        });
    };
    let bound_cert = Some(bcert);

    let hist_stages: Vec<usize> = if non_call_sigs.is_empty() {
        vec![0]
    } else {
        schedule.stages
    };

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let outcome = solve_quota_race_with_proxy(
        &mut proxy,
        bundle,
        env_bundle,
        &universe,
        spec,
        &completion_resp_sigs,
        &non_call_sigs,
        &hist_stages,
        bound_cert,
        provider_tier,
        config,
    )
    .await;
    proxy.clean_up().await;
    outcome
}

#[allow(clippy::too_many_arguments)]
async fn solve_quota_race_with_proxy(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    completion_resp_sigs: &[usize],
    non_call_sigs: &[usize],
    hist_stages: &[usize],
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let mut hybrid_unknown: Option<String> = None;
    let mut prep_open: Option<PreparedQuotaHybridBlocks> = None;
    let mut ran_open_first = false;

    // 1. 小配额计数规则优先尝试纯并发在途 burst（0 闭合 + C+1 并发在途，精确产出最短反例）。
    if spec.weight_field.is_none() && spec.intended_limit <= 3 {
        let prep =
            match prepare_quota_hybrid_blocks(bundle, env_bundle, universe, spec, false, config)
                .await?
            {
                PreparedQuotaHybrid::Ready(p) => *p,
                PreparedQuotaHybrid::ShortCircuitedUnsat => {
                    return Ok(CheckOutcome::Proved {
                        scope: ProofScope::from_config(
                            config,
                            provider_tier,
                            TierLevel::Tier0ZeroHistory,
                        ),
                    });
                }
                PreparedQuotaHybrid::Unsupported(reason) => {
                    return Ok(CheckOutcome::Unknown { reason });
                }
            };
        let first_hist = *hist_stages.first().unwrap_or(&0);
        if first_hist <= MAX_QUOTA_HYBRID_HIST_SLOTS {
            match run_quota_hybrid_tier2(
                proxy,
                bundle,
                env_bundle,
                universe,
                spec,
                &prep,
                completion_resp_sigs,
                non_call_sigs,
                first_hist,
                bound_cert.clone(),
                provider_tier,
                config,
            )
            .await?
            {
                QuotaHybridStep::Found(out) => return Ok(*out),
                QuotaHybridStep::Unknown(reason) => hybrid_unknown = Some(reason),
                QuotaHybridStep::Unsat => {}
            }
            ran_open_first = true;
        }
        prep_open = Some(prep);
    }

    // 2. 通用混合编码：任意前置历史重数槽 + 闭合 (Req, Resp) 重数槽 + 可变并发在途重数槽 m_inf >= 1。
    let want_closed = !completion_resp_sigs.is_empty();
    let prep_main = if !want_closed && let Some(existing) = prep_open.take() {
        existing
    } else {
        match prepare_quota_hybrid_blocks(bundle, env_bundle, universe, spec, want_closed, config)
            .await?
        {
            PreparedQuotaHybrid::Ready(p) => *p,
            PreparedQuotaHybrid::ShortCircuitedUnsat => {
                return Ok(CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        config,
                        provider_tier,
                        TierLevel::Tier0ZeroHistory,
                    ),
                });
            }
            PreparedQuotaHybrid::Unsupported(reason) => {
                return Ok(CheckOutcome::Unknown { reason });
            }
        }
    };

    for (stage_idx, &num_hist) in hist_stages.iter().enumerate() {
        if !want_closed && ran_open_first && stage_idx == 0 {
            continue;
        }
        if num_hist > MAX_QUOTA_HYBRID_HIST_SLOTS {
            if hybrid_unknown.is_none() {
                hybrid_unknown = Some(format!(
                    "前置历史重数槽 {num_hist} 超出混合模板上限 {MAX_QUOTA_HYBRID_HIST_SLOTS}"
                ));
            }
            break;
        }
        match run_quota_hybrid_tier2(
            proxy,
            bundle,
            env_bundle,
            universe,
            spec,
            &prep_main,
            completion_resp_sigs,
            non_call_sigs,
            num_hist,
            bound_cert.clone(),
            provider_tier,
            config,
        )
        .await?
        {
            QuotaHybridStep::Found(out) => return Ok(*out),
            QuotaHybridStep::Unknown(reason) => hybrid_unknown = Some(reason),
            QuotaHybridStep::Unsat => {}
        }
    }

    // 3. 严禁仅凭同构单形混合模板 UNSAT 签发 Proved；执行无限制异构归纳过近似证明。
    match try_prove_quota_race_free_heterogeneous(
        proxy,
        bundle,
        env_bundle,
        universe,
        spec,
        provider_tier,
        config,
    )
    .await?
    {
        Ok(proved) => Ok(proved),
        Err(hetero_reason) => {
            let reason = match hybrid_unknown {
                Some(hu) => format!(
                    "保守回退：同构混合模板未检出反例（{hu}）；异构归纳过近似未证无竞态（{hetero_reason}）"
                ),
                None => format!(
                    "保守回退：同构混合模板 UNSAT；异构归纳过近似未证无竞态（{hetero_reason}）"
                ),
            };
            Ok(CheckOutcome::Unknown { reason })
        }
    }
}

enum PreparedQuotaHybrid {
    Ready(Box<PreparedQuotaHybridBlocks>),
    ShortCircuitedUnsat,
    Unsupported(String),
}

async fn prepare_quota_hybrid_blocks(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    use_closed: bool,
    config: &AnalysisConfig,
) -> Result<PreparedQuotaHybrid> {
    let mut extra_ctx = collect_pin_context_paths(universe);
    let mut input_mirror_paths: Vec<Vec<String>> = Vec::new();
    for path in universe.tracked_fields.keys() {
        if path.first().map(String::as_str) == Some("input") {
            let mut pinned = false;
            for &sid in &universe.current_decision_sigs {
                if let Some(sig) = universe.signatures.get(sid)
                    && let Some(target) = sig_context_pin_target(sig, 0, path)
                {
                    extra_ctx.insert(target.to_vec());
                    pinned = true;
                }
            }
            if pinned {
                input_mirror_paths.push(path.clone());
            }
        }
    }
    if let Some(wf) = &spec.weight_field {
        let ctx_wf = shared_current_decision_weight_context_target(universe, wf)
            .map(<[String]>::to_vec)
            .unwrap_or_else(|| wf.clone());
        extra_ctx.insert(ctx_wf);
    }
    let num_blocks = if use_closed { 3usize } else { 2usize };
    let block_prefixes = ["", "inf_last_", "cl_req_"];
    let mut plans = Vec::with_capacity(num_blocks);
    let mut indices = Vec::with_capacity(num_blocks);
    let mut dec_ids = Vec::with_capacity(num_blocks);
    let mut builtins = BTreeSet::new();
    let mut literal_entities: BTreeSet<(String, String)> = BTreeSet::new();
    let mut combined_prefix = String::new();
    let schema = bundle.augmented_schema().as_ref();

    for (r, &block_prefix) in block_prefixes.iter().enumerate().take(num_blocks) {
        let mut plan =
            build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), true);
        let dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_qr{r}");
        plan.asserts.push(term_factory::eq(
            Term::Var(TermVar {
                id: SmolStr::new(&dec_id),
                ty: TermType::Bool,
            }),
            env_bundle.decision_term(config.decision_mode).clone(),
        ));
        let cap = capture_cedar_block(
            env_bundle.build_query_asserts(plan.asserts.clone()),
            env_bundle.symenv(),
        )
        .await?;
        if let Some(reason) = cap.short_circuited_unsupported {
            return Ok(PreparedQuotaHybrid::Unsupported(reason));
        }
        if cap.short_circuited_unsat {
            return Ok(PreparedQuotaHybrid::ShortCircuitedUnsat);
        }
        let items = rename_cedar_block(&cap.items, block_prefix, &mut builtins);
        let idx = index_cedar_items_with_schema(&items, schema);
        literal_entities.extend(collect_literal_entities_from_items(&items, &idx));
        combined_prefix.push_str(&render_items(&items));
        plans.push(plan);
        indices.push(idx);
        dec_ids.push(dec_id);
    }

    let mut windows = BTreeSet::from([spec.window_secs]);
    let mut stats = crate::tier::FlatFragmentStats::default();
    for leaf in bundle.executable_leaves() {
        let _ = crate::tier::analyze_flat_condition(&leaf.condition, &mut stats);
    }
    windows.extend(stats.windows);
    let buckets = build_age_buckets(&windows, config.clock);
    let compiled_base = CompiledBaseScript::compile(&combined_prefix)?;

    Ok(PreparedQuotaHybrid::Ready(Box::new(
        PreparedQuotaHybridBlocks {
            use_closed,
            input_mirror_paths,
            plans,
            indices,
            dec_ids,
            literal_entities,
            compiled_base,
            buckets,
        },
    )))
}

fn select_expr_by_bucket(
    bucket_var: &str,
    bucket_count: usize,
    mut expr_for_bucket: impl FnMut(usize) -> String,
) -> String {
    if bucket_count == 0 {
        return "0".to_string();
    }
    let mut acc = expr_for_bucket(bucket_count - 1);
    for bi in (0..(bucket_count - 1)).rev() {
        let e = expr_for_bucket(bi);
        acc = format!("(ite (= {bucket_var} {bi}) {e} {acc})");
    }
    acc
}

fn emit_non_strict_rep_ts(
    sn: &str,
    bucket_var: &str,
    buckets: &[Tier2Bucket],
    tag: &str,
    em: &mut SmtEmitter,
) -> String {
    let max_valid = em.define_fun(
        &format!("{tag}_mv"),
        "Int",
        &format!("(- {sn} {I64_MIN_STR})"),
    );
    let expr = select_expr_by_bucket(bucket_var, buckets.len(), |bi| match buckets[bi] {
        Tier2Bucket::AgeRange(r) => {
            if r.min_age == 0 {
                sn.to_string()
            } else {
                let min_a = r.min_age;
                format!("(- {sn} (ite (<= {min_a} {max_valid}) {min_a} {max_valid}))")
            }
        }
        Tier2Bucket::FutureArrival => {
            format!("(ite (< {sn} {I64_MAX_STR}) (+ {sn} 1) {I64_MAX_STR})")
        }
    });
    em.define_fun(tag, "Int", &expr)
}

fn emit_rel_bucket_var(
    tag: &str,
    rel_age_smt: &str,
    guard_smt: &str,
    buckets: &[Tier2Bucket],
    em: &mut SmtEmitter,
) -> String {
    let rel_b = em.declare_const(tag, "Int");
    em.assert(format!("(>= {rel_b} 0)"));
    em.assert(format!("(< {rel_b} {})", buckets.len()));
    for (bi, bucket) in buckets.iter().enumerate() {
        let in_b = match bucket {
            Tier2Bucket::AgeRange(r) if r.max_age == u64::MAX => {
                format!("(>= {rel_age_smt} {})", r.min_age)
            }
            Tier2Bucket::AgeRange(r) => {
                format!(
                    "(and (>= {rel_age_smt} {}) (<= {rel_age_smt} {}))",
                    r.min_age, r.max_age
                )
            }
            Tier2Bucket::FutureArrival => format!("(< {rel_age_smt} 0)"),
        };
        em.assert(format!("(=> {guard_smt} (= (= {rel_b} {bi}) {in_b}))"));
    }
    rel_b
}

/// 计算闭合末步 `t_closed`（`r == 2`）下各前置历史槽的相对年龄桶变量（对齐物化时间戳分配）。
#[allow(clippy::too_many_arguments)]
fn emit_quota_closed_hist_rel_buckets(
    sn: &str,
    m_var: &str,
    b_var: &str,
    m_inf_prev: &str,
    hist_slots: &[Tier2SlotVars],
    buckets: &[Tier2Bucket],
    clock: ClockDiscipline,
    em: &mut SmtEmitter,
) -> Vec<String> {
    if hist_slots.is_empty() {
        return Vec::new();
    }
    if clock != ClockDiscipline::StrictTicks {
        let t_cl = emit_non_strict_rep_ts(sn, b_var, buckets, "qr_tcl", em);
        return hist_slots
            .iter()
            .enumerate()
            .map(|(hi, hs)| {
                let t_h =
                    emit_non_strict_rep_ts(sn, &hs.bucket_var, buckets, &format!("qr_th_{hi}"), em);
                let rel_age = em.define_fun(
                    &format!("qr_hage_{hi}"),
                    "Int",
                    &format!("(- {t_cl} {t_h})"),
                );
                let guard = format!("(and (> {m_var} 0) (> {} 0))", hs.mult_var);
                emit_rel_bucket_var(&format!("qr_hbrel_{hi}"), &rel_age, &guard, buckets, em)
            })
            .collect();
    }

    let mut hist_all_by_b: Vec<String> = Vec::with_capacity(buckets.len());
    let mut cursor0_by_b: Vec<String> = Vec::with_capacity(buckets.len());
    for (bi, bucket) in buckets.iter().enumerate() {
        let h_terms: Vec<String> = hist_slots
            .iter()
            .map(|hs| format!("(ite (= {} {bi}) {} 0)", hs.bucket_var, hs.mult_var))
            .collect();
        let h_all = em.define_fun(&format!("qr_hall_{bi}"), "Int", &smt_sum_many(&h_terms));
        let cursor0 = match bucket {
            Tier2Bucket::AgeRange(r) => {
                let min_age = r.min_age.max(1);
                let closed_ev = format!("(ite (= {b_var} {bi}) (* 2 {m_var}) 0)");
                let mut tot_terms = vec![h_all.clone(), closed_ev];
                if bi == 0 {
                    tot_terms.push(m_inf_prev.to_string());
                }
                let tot = smt_sum_many(&tot_terms);
                let raw = em.define_fun(
                    &format!("qr_curraw_{bi}"),
                    "Int",
                    &format!("(+ (- (- {sn} {min_age}) {tot}) 1)"),
                );
                em.define_fun(
                    &format!("qr_cur0_{bi}"),
                    "Int",
                    &format!("(ite (< {raw} {I64_MIN_STR}) {I64_MIN_STR} {raw})"),
                )
            }
            Tier2Bucket::FutureArrival => sn.to_string(),
        };
        hist_all_by_b.push(h_all);
        cursor0_by_b.push(cursor0);
    }
    let cl_off = em.define_fun(
        "qr_cl_off",
        "Int",
        &format!("(* 2 (ite (> {m_var} 0) (- {m_var} 1) 0))"),
    );
    let t_cl_expr = select_expr_by_bucket(b_var, buckets.len(), |bi| {
        format!("(+ {} {} {cl_off})", cursor0_by_b[bi], hist_all_by_b[bi])
    });
    let t_cl = em.define_fun("qr_tcl_st", "Int", &t_cl_expr);

    hist_slots
        .iter()
        .enumerate()
        .map(|(hi, hs)| {
            let t_h_expr = select_expr_by_bucket(&hs.bucket_var, buckets.len(), |bi| {
                let before_terms: Vec<String> = hist_slots[..hi]
                    .iter()
                    .map(|prev| format!("(ite (= {} {bi}) {} 0)", prev.bucket_var, prev.mult_var))
                    .collect();
                if before_terms.is_empty() {
                    cursor0_by_b[bi].clone()
                } else {
                    format!("(+ {} {})", cursor0_by_b[bi], smt_sum_many(&before_terms))
                }
            });
            let t_h = em.define_fun(&format!("qr_th_st_{hi}"), "Int", &t_h_expr);
            let rel_age = em.define_fun(
                &format!("qr_hage_st_{hi}"),
                "Int",
                &format!("(- {t_cl} {t_h})"),
            );
            let guard = format!("(and (> {m_var} 0) (> {} 0))", hs.mult_var);
            emit_rel_bucket_var(&format!("qr_hbrel_{hi}"), &rel_age, &guard, buckets, em)
        })
        .collect()
}

fn build_synthetic_quota_leaves(
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
) -> Option<Vec<ExecutableTemporalLeaf>> {
    use dogwood_language::dummy_span;
    use dogwood_language::temporal_ast::{
        AggExpr, AggExprKind, BinderSlot, CmpOp, Condition, ConditionKind, Interval, NamedArg,
        Predicate, Term as TTerm, TimeUnit, Type as TType, TypedBinder, WithinSpec, field_path,
    };

    let w_i64 = i64::try_from(spec.window_secs).ok()?;
    let iso_term = |sig: &EventSigInfo, key: &[String], ki: usize| -> TTerm {
        let valid_sides: Vec<usize> = sig
            .side_valid
            .iter()
            .enumerate()
            .filter_map(|(s_idx, &valid)| valid.then_some(s_idx))
            .collect();
        if let Some(pin) = sig_shared_pin_for_field(sig, &valid_sides, key)
            && is_symmetric_pin_local(pin)
        {
            return match pin.root() {
                EventPinRoot::Scope => TTerm::ScopeField(pin.target_path().to_vec()),
                EventPinRoot::Context => TTerm::ContextField(pin.target_path().to_vec()),
            };
        }
        if is_implicit_scope_mirror_field(sig, &valid_sides, key) {
            return match key.first().map(String::as_str) {
                Some("callerPrincipal") => TTerm::ScopeField(vec!["principal".into()]),
                Some("callerResource") => TTerm::ScopeField(vec!["resource".into()]),
                _ => TTerm::ContextField(vec![format!("__dw_qiso_{ki}")]),
            };
        }
        TTerm::ContextField(vec![format!("__dw_qiso_{ki}")])
    };

    let mut leaves = Vec::new();
    for &sig_id in &universe.current_decision_sigs {
        let sig = universe.signatures.get(sig_id)?;
        let logged_iso_for_sig: Vec<&Vec<String>> = spec
            .isolation_keys
            .iter()
            .filter(|k| universe.tracked_fields.contains_key(*k) && sig.fields.contains_key(*k))
            .collect();
        let agg = match &spec.weight_field {
            None => {
                let args: Vec<NamedArg> = logged_iso_for_sig
                    .iter()
                    .enumerate()
                    .map(|(ki, key)| NamedArg {
                        name: field_path::join(key),
                        value: iso_term(sig, key, ki),
                    })
                    .collect();
                let pred = Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Predicate(Predicate {
                        span: dummy_span(),
                        namespace: sig.namespace.clone(),
                        action: sig.action.clone(),
                        kind: sig.kind.clone(),
                        args,
                    }),
                };
                let tp_cond = Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Tp {
                        var: BinderSlot::Name("__dw_qt".into()),
                    },
                };
                let body = Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Formerly {
                        within: WithinSpec::Concrete(Interval {
                            amount: w_i64,
                            unit: TimeUnit::Seconds,
                        }),
                        body: Box::new(Condition {
                            span: dummy_span(),
                            kind: ConditionKind::And {
                                left: Box::new(pred),
                                right: Box::new(tp_cond),
                            },
                        }),
                    },
                };
                AggExpr {
                    span: dummy_span(),
                    kind: AggExprKind::Count {
                        for_vars: vec![TypedBinder {
                            slot: BinderSlot::Name("__dw_qt".into()),
                            ty: TType::Timepoint,
                        }],
                        body: Box::new(body),
                    },
                }
            }
            Some(wf) => {
                if !sig.fields.contains_key(wf) {
                    continue;
                }
                let mut args = vec![NamedArg {
                    name: field_path::join(wf),
                    value: TTerm::Var("__dw_qa".into()),
                }];
                let mut extra_cmps = vec![Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Comparison {
                        op: CmpOp::Gt,
                        left: TTerm::Var("__dw_qa".into()),
                        right: TTerm::Integer(0),
                    },
                }];
                for (ki, key) in logged_iso_for_sig.iter().enumerate() {
                    let t = iso_term(sig, key, ki);
                    if *key == wf {
                        extra_cmps.push(Condition {
                            span: dummy_span(),
                            kind: ConditionKind::Comparison {
                                op: CmpOp::Eq,
                                left: TTerm::Var("__dw_qa".into()),
                                right: t,
                            },
                        });
                    } else {
                        args.push(NamedArg {
                            name: field_path::join(key),
                            value: t,
                        });
                    }
                }
                let mut inner = Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Predicate(Predicate {
                        span: dummy_span(),
                        namespace: sig.namespace.clone(),
                        action: sig.action.clone(),
                        kind: sig.kind.clone(),
                        args,
                    }),
                };
                for cmp in extra_cmps {
                    inner = Condition {
                        span: dummy_span(),
                        kind: ConditionKind::And {
                            left: Box::new(inner),
                            right: Box::new(cmp),
                        },
                    };
                }
                let tp_cond = Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Tp {
                        var: BinderSlot::Name("__dw_qt".into()),
                    },
                };
                let body = Condition {
                    span: dummy_span(),
                    kind: ConditionKind::Formerly {
                        within: WithinSpec::Concrete(Interval {
                            amount: w_i64,
                            unit: TimeUnit::Seconds,
                        }),
                        body: Box::new(Condition {
                            span: dummy_span(),
                            kind: ConditionKind::And {
                                left: Box::new(inner),
                                right: Box::new(tp_cond),
                            },
                        }),
                    },
                };
                AggExpr {
                    span: dummy_span(),
                    kind: AggExprKind::Sum {
                        bound_var: BinderSlot::Name("__dw_qa".into()),
                        for_vars: vec![
                            TypedBinder {
                                slot: BinderSlot::Name("__dw_qt".into()),
                                ty: TType::Timepoint,
                            },
                            TypedBinder {
                                slot: BinderSlot::Name("__dw_qa".into()),
                                ty: TType::Named(vec!["Long".into()]),
                            },
                        ],
                        body: Box::new(body),
                    },
                }
            }
        };
        let cond = Condition {
            span: dummy_span(),
            kind: ConditionKind::Comparison {
                op: CmpOp::Gt,
                left: TTerm::Agg(Box::new(agg)),
                right: TTerm::Integer(0),
            },
        };
        leaves.push(ExecutableTemporalLeaf {
            id: format!("__dw_quota_synth_{sig_id}"),
            content_hash: String::new(),
            relativized: false,
            body_span: 0..0,
            principal: LeafScopeConstraint::Any,
            resource: LeafScopeConstraint::Any,
            target_actions: Vec::new(),
            condition: cond,
            horizon_secs: u128::from(spec.window_secs),
        });
    }
    (!leaves.is_empty()).then_some(leaves)
}

/// 健全的无限制异构归纳过近似证明：
/// - 要求单调时钟（非 `Arrival`）、`MirrorMode::Strict` 且 `intended_limit < max_phys_history`；
/// - 所有前置重数槽的签名、主体、资源、上下文、nonce 与有符号 `i64` 权重均完全独立不受同构假设限制；
/// - 非加权检查 `Allow(cur) && 1 + count_prior_same_key_in_window > intended_limit`；
/// - 加权检查 `Allow(cur) && cur_w > 0 && cur_w + sum_prior_same_key_in_window(max(w, 0)) > intended_limit`
///   （使用共享线性松弛乘积 `p_l` 过近似 `m_l * w_l`，仅当完整健全槽界 `full_slots_j` 上返回 UNSAT 时签发 `Proved`）。
#[allow(clippy::too_many_arguments)]
async fn try_prove_quota_race_free_heterogeneous(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<std::result::Result<CheckOutcome, String>> {
    if config.mirror != MirrorMode::Strict {
        return Ok(Err(format!(
            "仅支持 MirrorMode::Strict，当前为 {:?}",
            config.mirror
        )));
    }
    if config.clock == ClockDiscipline::Arrival {
        return Ok(Err("Arrival 乱序时钟下过去窗归纳不变量不成立".into()));
    }
    if spec.intended_limit >= config.tier2.max_phys_history {
        return Ok(Err(format!(
            "期望上限 {} 达到或超出 max_phys_history={}",
            spec.intended_limit, config.tier2.max_phys_history
        )));
    }
    if let Some(wf) = &spec.weight_field {
        if universe.tracked_fields.get(wf) != Some(&TemporalSort::Int) {
            return Ok(Err(format!("配额权重字段 `{}` 非整数类型", wf.join("."))));
        }
        if !all_current_decision_sigs_pin_weight(universe, wf) {
            return Ok(Err(format!(
                "配额权重字段 `{}` 未在全部目标决策签名上对称 pin 至同一 `context.<target>`",
                wf.join("."),
            )));
        }
    }
    let Some(synth_leaves) = build_synthetic_quota_leaves(universe, spec) else {
        return Ok(Err("无法为目标决策签名构造异构配额归纳槽界".into()));
    };
    let mut leaves_with_quota = bundle.executable_leaves().to_vec();
    leaves_with_quota.extend(synth_leaves);
    let Some((hetero_schedule, hetero_bcert, _notes)) = compute_extended_flat_schedule(
        &leaves_with_quota,
        Some(universe),
        1,
        &[spec.window_secs],
        0,
        config,
    ) else {
        return Ok(Err("配额规则不在可判定扁平重数片段内".into()));
    };
    let full_slots_j = hetero_schedule.full_slots_j.max(1);

    let mut extra_ctx = collect_pin_context_paths(universe);
    for key in &spec.isolation_keys {
        extra_ctx.insert(key.clone());
    }
    if let Some(wf) = &spec.weight_field {
        let ctx_wf = shared_current_decision_weight_context_target(universe, wf)
            .map(<[String]>::to_vec)
            .unwrap_or_else(|| wf.clone());
        extra_ctx.insert(ctx_wf);
    }
    let anchor_plan =
        build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), false);
    let mut all_extra = vec![env_bundle.decision_term(config.decision_mode).clone()];
    all_extra.extend(anchor_plan.asserts.clone());
    let captured = capture_cedar_block(
        env_bundle.build_query_asserts(all_extra),
        env_bundle.symenv(),
    )
    .await?;
    if let Some(reason) = captured.short_circuited_unsupported {
        return Ok(Ok(CheckOutcome::Unknown { reason }));
    }
    if captured.short_circuited_unsat {
        return Ok(Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        }));
    }
    let mut builtins = BTreeSet::new();
    let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
    let cedar_index =
        index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
    let cedar_prefix = render_items(&clean_items);
    let compiled_base = CompiledBaseScript::compile(&cedar_prefix)?;

    let mut windows = BTreeSet::from([spec.window_secs]);
    let mut stats = crate::tier::FlatFragmentStats::default();
    for leaf in bundle.executable_leaves() {
        let _ = crate::tier::analyze_flat_condition(&leaf.condition, &mut stats);
    }
    windows.extend(stats.windows);
    let buckets = build_age_buckets(&windows, config.clock);

    let logged_iso_keys: Vec<Vec<String>> = spec
        .isolation_keys
        .iter()
        .filter(|k| universe.tracked_fields.contains_key(*k))
        .cloned()
        .collect();
    let pks = &universe.side_partition_keys[0];
    let empty_let = BTreeMap::new();

    // 快速单槽无界支配归纳证明：对任意长度异构历史 H，若单槽 s0 恒满足
    // (c(s0) >= 0) && (q_match(s0) => c(s0) >= w_Q(s0)) && (c(cur) >= cur_w)，
    // 且抽象聚合值 agg_raw >= cur_w + q_hist（含精确 i64 饱和截断）在 cur_w + q_hist > limit 时
    // 使 Allow(cur) UNSAT，则直接确立无界异构无竞态，避免大槽界下多 ite 对称性爆炸。
    if try_prove_quota_single_slot_dominance(
        proxy,
        bundle,
        universe,
        spec,
        &anchor_plan,
        &cedar_index,
        &compiled_base,
        &buckets,
        &logged_iso_keys,
        pks,
        config,
    )
    .await?
    {
        return Ok(Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable)
                .with_bound_certificate(Some(hetero_bcert)),
        }));
    }

    if full_slots_j > MAX_QUOTA_HETERO_PROOF_SLOTS {
        return Ok(Err(format!(
            "异构归纳完备槽界 {full_slots_j} 超出上限 {MAX_QUOTA_HETERO_PROOF_SLOTS}"
        )));
    }

    // 先以 2 槽快筛 SAT 情形（如 nonce 去重、跨主体共享租户、未守卫负权重），UNSAT 后再验证完备界 full_slots_j。
    let mut probe_stages = vec![2usize.min(full_slots_j)];
    if full_slots_j > 2 {
        probe_stages.push(full_slots_j);
    }

    for num_slots in probe_stages {
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        let bridge = CedarBridge::build(&anchor_plan, &cedar_index, &mut em);
        prefer_int2bv_for_bridge(&anchor_plan, &bridge, &mut em);

        let current_ts_var = em.declare_const("qh_sn", "Int");
        em.assert(format!("(>= {current_ts_var} {I64_MIN_STR})"));
        em.assert(format!("(<= {current_ts_var} {I64_MAX_STR})"));

        let current_slot = declare_event_slot(
            &mut em,
            universe,
            "qh_cur",
            Some(&universe.current_decision_sigs),
            true,
            &bridge,
            config.mirror,
            "true",
        );
        let cur_ok = side_event_ok(
            &current_slot,
            0,
            universe,
            config.mirror,
            Some(&bridge),
            &mut em,
        );
        em.assert(cur_ok.clone());
        constrain_current_slot_context_keys(
            &current_slot,
            &bridge,
            universe,
            &spec.isolation_keys,
            config.mirror,
            &mut em,
        );

        let mut slots = Vec::with_capacity(num_slots);
        let mut mult_vars = Vec::with_capacity(num_slots);
        let mut o_flags = Vec::with_capacity(num_slots);
        let mut slot_vis = Vec::with_capacity(num_slots);
        for l in 0..num_slots {
            let mult_var = em.declare_const(&format!("qh_m{l}"), "Int");
            em.assert(format!("(>= {mult_var} 0)"));
            let bucket_var = em.declare_const(&format!("qh_b{l}"), "Int");
            em.assert(format!("(>= {bucket_var} 0)"));
            em.assert(format!("(< {bucket_var} {})", buckets.len()));
            let active = format!("(> {mult_var} 0)");
            let event_slot = declare_event_slot(
                &mut em,
                universe,
                &format!("qh_s{l}"),
                None,
                false,
                &bridge,
                config.mirror,
                &active,
            );
            let o_l = side_event_ok(&event_slot, 0, universe, config.mirror, None, &mut em);
            let same_pk = same_partition_key(&event_slot, &current_slot, pks);
            let vis = em.define_fun(
                &format!("qh_v{l}"),
                "Bool",
                &smt_and_many(&[&active, &o_l, &same_pk]),
            );
            mult_vars.push(mult_var.clone());
            o_flags.push(o_l);
            slot_vis.push(vis);
            slots.push(Tier2SlotVars {
                mult_var,
                bucket_var,
                event_slot,
            });
        }
        em.assert(format!(
            "(<= {} {})",
            smt_sum_many(&mult_vars),
            config.tier2.max_phys_history
        ));
        emit_bucket_capacity_constraints(&current_ts_var, &buckets, &slots, config.clock, &mut em);

        // 对加权配额权重字段预注入共享线性松弛乘积 p_l（精确整数乘积 m_l * w_l 的严格过近似），
        // 避免大槽界下 64 位按位乘法爆炸同时保持 UNSAT 完备健全。
        let mut mul_cache: BTreeMap<(usize, String), String> = BTreeMap::new();
        if let Some(wf) = &spec.weight_field {
            for (l, sv) in slots.iter().enumerate() {
                if let SymPayload::Int { smt: w_l, .. } = &sv.event_slot.field_val(wf).payload {
                    let m_l = &sv.mult_var;
                    let p_l = em.declare_const(&format!("qh_prod_{l}"), "Int");
                    em.assert(format!("(=> (= {m_l} 0) (= {p_l} 0))"));
                    em.assert(format!("(=> (= {m_l} 1) (= {p_l} {w_l}))"));
                    em.assert(format!(
                        "(=> (and (> {m_l} 0) (> {w_l} 0)) (and (>= {p_l} {w_l}) (>= {p_l} {m_l})))"
                    ));
                    em.assert(format!("(=> (and (> {m_l} 0) (>= {w_l} 0)) (>= {p_l} 0))"));
                    em.assert(format!(
                        "(=> (and (> {m_l} 0) (< {w_l} 0)) (and (<= {p_l} {w_l}) (<= {p_l} (- {m_l}))))"
                    ));
                    em.assert(format!("(=> (and (> {m_l} 0) (<= {w_l} 0)) (<= {p_l} 0))"));
                    mul_cache.insert((l, w_l.clone()), p_l);
                }
            }
        }

        {
            let mut cx = Tier2SideCx {
                em: &mut em,
                universe,
                bridge: &bridge,
                buckets: &buckets,
                current_slot: &current_slot,
                current_vis: &cur_ok,
                slots: &slots,
                slot_vis: &slot_vis,
                mul_cache: &mut mul_cache,
                agg_cache: BTreeMap::new(),
            };
            for leaf in bundle.executable_leaves() {
                let Some(leaf_smt) = bridge.leaf_smt.get(&leaf.id) else {
                    continue;
                };
                let expr = cx.compile_cond(&leaf.condition, &empty_let);
                cx.em.assert(format!("(= {leaf_smt} {expr})"));
            }
        }

        match &spec.weight_field {
            None => {
                let mut cnt_terms = Vec::with_capacity(slots.len() + 1);
                cnt_terms.push("1".to_string());
                for (l, sv) in slots.iter().enumerate() {
                    let is_call =
                        slot_matches_any_sig(&sv.event_slot, &universe.current_decision_sigs);
                    let in_w =
                        tier2_bucket_in_life(&sv.bucket_var, &buckets, Some(spec.window_secs));
                    let same_iso =
                        same_partition_key(&sv.event_slot, &current_slot, &logged_iso_keys);
                    let mult_pos = format!("(> {} 0)", sv.mult_var);
                    let q_match =
                        smt_and_many(&[&mult_pos, &o_flags[l], &is_call, &in_w, &same_iso]);
                    cnt_terms.push(format!("(ite {q_match} {} 0)", sv.mult_var));
                }
                em.assert(format!(
                    "(> {} {})",
                    smt_sum_many(&cnt_terms),
                    spec.intended_limit
                ));
            }
            Some(wf) => {
                let cur_w = current_slot.field_val(wf);
                let SymPayload::Int { smt: cur_w_smt, .. } = &cur_w.payload else {
                    return Ok(Err(format!("当前槽权重字段 `{}` 非整数类型", wf.join("."))));
                };
                let cur_w_pos = em.define_fun(
                    "qh_cur_wpos",
                    "Int",
                    &format!("(ite (and {} (> {cur_w_smt} 0)) {cur_w_smt} 0)", cur_w.pres),
                );
                let mut w_terms = Vec::with_capacity(slots.len() + 1);
                w_terms.push(cur_w_pos);
                for (l, sv) in slots.iter().enumerate() {
                    let w_fv = sv.event_slot.field_val(wf);
                    let SymPayload::Int { smt: w_l, .. } = &w_fv.payload else {
                        continue;
                    };
                    let Some(p_l) = mul_cache.get(&(l, w_l.clone())).cloned() else {
                        continue;
                    };
                    let is_call =
                        slot_matches_any_sig(&sv.event_slot, &universe.current_decision_sigs);
                    let in_w =
                        tier2_bucket_in_life(&sv.bucket_var, &buckets, Some(spec.window_secs));
                    let same_iso =
                        same_partition_key(&sv.event_slot, &current_slot, &logged_iso_keys);
                    let mult_pos = format!("(> {} 0)", sv.mult_var);
                    let w_pos = format!("(> {w_l} 0)");
                    let q_match = smt_and_many(&[
                        &mult_pos,
                        &o_flags[l],
                        &is_call,
                        &in_w,
                        &same_iso,
                        &w_fv.pres,
                        &w_pos,
                    ]);
                    w_terms.push(format!("(ite {q_match} {p_l} 0)"));
                }
                em.assert(format!(
                    "(> {} {})",
                    smt_sum_many(&w_terms),
                    spec.intended_limit
                ));
            }
        }

        let prov_bindings =
            emit_provider_constraints(&[(bundle, &bridge, &cedar_index)], None, config, &mut em);
        assert_provider_bindings_no_error(&prov_bindings, &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(Err(em.unsupported_reasons.join("; ")));
        }

        frame.extension_script = em.lines;
        match proxy
            .execute_compiled_frame_with_model_opt(&compiled_base, &frame, false)
            .await?
        {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Sat { .. } => {
                return Ok(Err(format!(
                    "异构归纳检查在 {num_slots} 槽下可满足（可能存在跨主体/多 nonce/未守卫负权重竞态或需更强不变量）"
                )));
            }
            ProxyCheckResult::Unknown { reason } => return Ok(Err(reason)),
        }
    }

    Ok(Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable)
            .with_bound_certificate(Some(hetero_bcert)),
    }))
}

fn collect_closed_quota_aggs<'a>(
    cond: &'a dogwood_language::temporal_ast::Condition,
    want_sum: bool,
    bound: &BTreeSet<String>,
    out: &mut Vec<&'a dogwood_language::temporal_ast::AggExpr>,
) {
    use dogwood_language::temporal_ast::{AggExprKind, ConditionKind, Term as TTerm};

    fn term_has_free_var(t: &TTerm, bound: &BTreeSet<String>) -> bool {
        match t {
            TTerm::Var(v) => !bound.contains(v),
            TTerm::Arith { left, right, .. } => {
                term_has_free_var(left, bound) || term_has_free_var(right, bound)
            }
            TTerm::Array(items) => items.iter().any(|x| term_has_free_var(x, bound)),
            TTerm::Agg(agg) => agg_has_free_var(agg, bound),
            _ => false,
        }
    }

    fn cond_has_free_var(
        c: &dogwood_language::temporal_ast::Condition,
        bound: &BTreeSet<String>,
    ) -> bool {
        match &c.kind {
            ConditionKind::Predicate(p) => {
                p.args.iter().any(|a| term_has_free_var(&a.value, bound))
            }
            ConditionKind::Comparison { left, right, .. } => {
                term_has_free_var(left, bound) || term_has_free_var(right, bound)
            }
            ConditionKind::Not { inner }
            | ConditionKind::Formerly { body: inner, .. }
            | ConditionKind::Previous { body: inner, .. } => cond_has_free_var(inner, bound),
            ConditionKind::And { left, right }
            | ConditionKind::Or { left, right }
            | ConditionKind::Since { left, right, .. } => {
                cond_has_free_var(left, bound) || cond_has_free_var(right, bound)
            }
            ConditionKind::Exists { var, body } => {
                let mut next = bound.clone();
                if let Some(n) = crate::tier::binder_slot_name(&var.slot) {
                    next.insert(n.to_string());
                }
                cond_has_free_var(body, &next)
            }
            ConditionKind::Tp { var } => {
                crate::tier::binder_slot_name(var).is_none_or(|n| !bound.contains(n))
            }
            ConditionKind::Refine { base, fields, .. } => {
                cond_has_free_var(base, bound)
                    || fields.iter().any(|f| term_has_free_var(&f.value, bound))
            }
            ConditionKind::Call(_) | ConditionKind::SigilRef { .. } => true,
        }
    }

    fn agg_has_free_var(
        agg: &dogwood_language::temporal_ast::AggExpr,
        outer_bound: &BTreeSet<String>,
    ) -> bool {
        match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                let mut inner = outer_bound.clone();
                for v in for_vars {
                    if let Some(n) = crate::tier::binder_slot_name(&v.slot) {
                        inner.insert(n.to_string());
                    }
                }
                cond_has_free_var(body, &inner)
            }
            AggExprKind::Sum {
                bound_var,
                for_vars,
                body,
            } => {
                let mut inner = outer_bound.clone();
                for v in for_vars {
                    if let Some(n) = crate::tier::binder_slot_name(&v.slot) {
                        inner.insert(n.to_string());
                    }
                }
                if let Some(n) = crate::tier::binder_slot_name(bound_var) {
                    inner.insert(n.to_string());
                }
                cond_has_free_var(body, &inner)
            }
            AggExprKind::Call(_) => true,
        }
    }

    fn scan_term<'a>(
        t: &'a TTerm,
        want_sum: bool,
        out: &mut Vec<&'a dogwood_language::temporal_ast::AggExpr>,
    ) {
        match t {
            TTerm::Agg(agg) => {
                let kind_ok = if want_sum {
                    matches!(agg.kind, AggExprKind::Sum { .. })
                } else {
                    matches!(agg.kind, AggExprKind::Count { .. })
                };
                if kind_ok && !agg_has_free_var(agg, &BTreeSet::new()) {
                    out.push(agg);
                }
            }
            TTerm::Arith { left, right, .. } => {
                scan_term(left, want_sum, out);
                scan_term(right, want_sum, out);
            }
            TTerm::Array(items) => {
                for x in items {
                    scan_term(x, want_sum, out);
                }
            }
            _ => {}
        }
    }

    match &cond.kind {
        ConditionKind::Comparison { left, right, .. } => {
            scan_term(left, want_sum, out);
            scan_term(right, want_sum, out);
        }
        ConditionKind::Not { inner } => collect_closed_quota_aggs(inner, want_sum, bound, out),
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            collect_closed_quota_aggs(left, want_sum, bound, out);
            collect_closed_quota_aggs(right, want_sum, bound, out);
        }
        ConditionKind::Exists { var, body } => {
            let mut next = bound.clone();
            if let Some(n) = crate::tier::binder_slot_name(&var.slot) {
                next.insert(n.to_string());
            }
            collect_closed_quota_aggs(body, want_sum, &next, out);
        }
        _ => {}
    }
}

fn leaf_uses_only_cached_agg(
    cond: &dogwood_language::temporal_ast::Condition,
    cache_key: &str,
    bound_vars: &BTreeSet<String>,
) -> bool {
    use dogwood_language::temporal_ast::{ConditionKind, Term as TTerm};

    fn term_ok(t: &TTerm, cache_key: &str, bound_vars: &BTreeSet<String>) -> bool {
        match t {
            TTerm::Integer(_)
            | TTerm::Bool(_)
            | TTerm::String(_)
            | TTerm::Decimal(_)
            | TTerm::Entity { .. }
            | TTerm::ContextField(_)
            | TTerm::ScopeField(_) => true,
            TTerm::Var(v) => bound_vars.contains(v),
            TTerm::Agg(agg) => {
                crate::encoder::tier01::canonical_agg_key(agg, &BTreeMap::new(), &BTreeSet::new())
                    == cache_key
            }
            TTerm::Arith { left, right, .. } => {
                term_ok(left, cache_key, bound_vars) && term_ok(right, cache_key, bound_vars)
            }
            TTerm::Array(items) => items.iter().all(|x| term_ok(x, cache_key, bound_vars)),
            _ => false,
        }
    }

    match &cond.kind {
        ConditionKind::Comparison { left, right, .. } => {
            term_ok(left, cache_key, bound_vars) && term_ok(right, cache_key, bound_vars)
        }
        ConditionKind::Not { inner } => leaf_uses_only_cached_agg(inner, cache_key, bound_vars),
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            leaf_uses_only_cached_agg(left, cache_key, bound_vars)
                && leaf_uses_only_cached_agg(right, cache_key, bound_vars)
        }
        ConditionKind::Exists { var, body } => {
            if let Some(vname) = crate::tier::binder_slot_name(&var.slot)
                && let Some((bound_term, rest)) = crate::tier::match_let_bind(vname, body)
            {
                if !term_ok(bound_term, cache_key, bound_vars) {
                    return false;
                }
                let mut next = bound_vars.clone();
                next.insert(vname.to_string());
                rest.iter()
                    .all(|c| leaf_uses_only_cached_agg(c, cache_key, &next))
            } else {
                false
            }
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
async fn try_prove_quota_single_slot_dominance(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    anchor_plan: &CedarAnchorPlan,
    cedar_index: &CedarScriptIndex,
    compiled_base: &CompiledBaseScript,
    buckets: &[Tier2Bucket],
    logged_iso_keys: &[Vec<String>],
    pks: &[Vec<String>],
    config: &AnalysisConfig,
) -> Result<bool> {
    if config.mirror != MirrorMode::Strict {
        return Ok(false);
    }
    if let Some(wf) = &spec.weight_field
        && !all_current_decision_sigs_pin_weight(universe, wf)
    {
        return Ok(false);
    }
    let want_sum = spec.weight_field.is_some();
    let mut candidates = Vec::new();
    let empty_bound = BTreeSet::new();
    for leaf in bundle.executable_leaves() {
        collect_closed_quota_aggs(&leaf.condition, want_sum, &empty_bound, &mut candidates);
    }
    if candidates.is_empty() {
        return Ok(false);
    }
    let mut seen_keys = BTreeSet::new();
    let empty_let = BTreeMap::new();

    for agg in candidates {
        let cand_key = crate::encoder::tier01::canonical_agg_key(agg, &empty_let, &empty_bound);
        if !seen_keys.insert(cand_key.clone()) {
            continue;
        }
        if !bundle
            .executable_leaves()
            .iter()
            .any(|l| leaf_uses_only_cached_agg(&l.condition, &cand_key, &empty_bound))
        {
            continue;
        }

        // 查询 A：单槽全称支配检查（任意独立历史事件 s0）。
        proxy.reset_frame_state();
        let mut frame_a = proxy.begin_frame();
        let mut em_a = SmtEmitter::new(frame_a.frame_id);
        let bridge_a = CedarBridge::build(anchor_plan, cedar_index, &mut em_a);
        prefer_int2bv_for_bridge(anchor_plan, &bridge_a, &mut em_a);
        let cur_slot_a = declare_event_slot(
            &mut em_a,
            universe,
            "qd_cur",
            Some(&universe.current_decision_sigs),
            true,
            &bridge_a,
            config.mirror,
            "true",
        );
        let cur_ok_a = side_event_ok(
            &cur_slot_a,
            0,
            universe,
            config.mirror,
            Some(&bridge_a),
            &mut em_a,
        );
        em_a.assert(cur_ok_a.clone());
        constrain_current_slot_context_keys(
            &cur_slot_a,
            &bridge_a,
            universe,
            &spec.isolation_keys,
            config.mirror,
            &mut em_a,
        );

        let b0 = em_a.declare_const("qd_b0", "Int");
        em_a.assert(format!("(>= {b0} 0)"));
        em_a.assert(format!("(< {b0} {})", buckets.len()));
        let s0 = declare_event_slot(
            &mut em_a,
            universe,
            "qd_s0",
            None,
            false,
            &bridge_a,
            config.mirror,
            "true",
        );
        let s0_ok = side_event_ok(&s0, 0, universe, config.mirror, None, &mut em_a);
        em_a.assert(s0_ok.clone());
        let same_pk = same_partition_key(&s0, &cur_slot_a, pks);
        let vis0 = em_a.define_fun("qd_v0", "Bool", &smt_and_many(&[&s0_ok, &same_pk]));
        let slot_vars = vec![Tier2SlotVars {
            mult_var: "1".to_string(),
            bucket_var: b0.clone(),
            event_slot: s0,
        }];
        let slot_vis = vec![vis0];
        let mut mul_cache = BTreeMap::new();
        let contrib = {
            let mut cx = Tier2SideCx {
                em: &mut em_a,
                universe,
                bridge: &bridge_a,
                buckets,
                current_slot: &cur_slot_a,
                current_vis: &cur_ok_a,
                slots: &slot_vars,
                slot_vis: &slot_vis,
                mul_cache: &mut mul_cache,
                agg_cache: BTreeMap::new(),
            };
            cx.single_event_agg_contrib(agg)
        };
        let Some((cache_key, c_cur, c_s0, is_clamped)) = contrib else {
            continue;
        };
        let s0_ref = &slot_vars[0].event_slot;
        let is_call = slot_matches_any_sig(s0_ref, &universe.current_decision_sigs);
        let in_w = tier2_bucket_in_life(&b0, buckets, Some(spec.window_secs));
        let same_iso = same_partition_key(s0_ref, &cur_slot_a, logged_iso_keys);
        let bad_dom = match &spec.weight_field {
            None => {
                let q_match = smt_and_many(&[&s0_ok, &is_call, &in_w, &same_iso]);
                format!("(or (< {c_s0} 0) (and {q_match} (< {c_s0} 1)) (< {c_cur} 1))")
            }
            Some(wf) => {
                let cur_w = cur_slot_a.field_val(wf);
                let SymPayload::Int { smt: cur_w_smt, .. } = &cur_w.payload else {
                    continue;
                };
                let s0_w = s0_ref.field_val(wf);
                let SymPayload::Int { smt: s0_w_smt, .. } = &s0_w.payload else {
                    continue;
                };
                let cur_w_pos = em_a.define_fun(
                    "qd_cur_wpos",
                    "Int",
                    &format!("(ite (and {} (> {cur_w_smt} 0)) {cur_w_smt} 0)", cur_w.pres),
                );
                let w_pos = format!("(> {s0_w_smt} 0)");
                let q_match =
                    smt_and_many(&[&s0_ok, &is_call, &in_w, &same_iso, &s0_w.pres, &w_pos]);
                format!(
                    "(or (< {c_s0} 0) (and {q_match} (< {c_s0} {s0_w_smt})) (< {c_cur} {cur_w_pos}))"
                )
            }
        };
        em_a.assert(bad_dom);
        let prov_a =
            emit_provider_constraints(&[(bundle, &bridge_a, cedar_index)], None, config, &mut em_a);
        assert_provider_bindings_no_error(&prov_a, &mut em_a);
        if !em_a.unsupported_reasons.is_empty() {
            continue;
        }
        frame_a.extension_script = em_a.lines;
        if !matches!(
            proxy
                .execute_compiled_frame_with_model_opt(compiled_base, &frame_a, false)
                .await?,
            ProxyCheckResult::Unsat { .. }
        ) {
            continue;
        }

        // 查询 B：抽象聚合值下界 agg_raw >= cur_w + q_hist > limit 导出 Allow(cur) UNSAT。
        proxy.reset_frame_state();
        let mut frame_b = proxy.begin_frame();
        let mut em_b = SmtEmitter::new(frame_b.frame_id);
        let bridge_b = CedarBridge::build(anchor_plan, cedar_index, &mut em_b);
        prefer_int2bv_for_bridge(anchor_plan, &bridge_b, &mut em_b);
        let cur_slot_b = declare_event_slot(
            &mut em_b,
            universe,
            "qdb_cur",
            Some(&universe.current_decision_sigs),
            true,
            &bridge_b,
            config.mirror,
            "true",
        );
        let cur_ok_b = side_event_ok(
            &cur_slot_b,
            0,
            universe,
            config.mirror,
            Some(&bridge_b),
            &mut em_b,
        );
        em_b.assert(cur_ok_b.clone());
        constrain_current_slot_context_keys(
            &cur_slot_b,
            &bridge_b,
            universe,
            &spec.isolation_keys,
            config.mirror,
            &mut em_b,
        );
        let cur_w_term = match &spec.weight_field {
            None => "1".to_string(),
            Some(wf) => {
                let cur_w = cur_slot_b.field_val(wf);
                let SymPayload::Int { smt: cur_w_smt, .. } = &cur_w.payload else {
                    continue;
                };
                em_b.define_fun(
                    "qdb_cur_wpos",
                    "Int",
                    &format!("(ite (and {} (> {cur_w_smt} 0)) {cur_w_smt} 0)", cur_w.pres),
                )
            }
        };
        let q_hist = em_b.declare_const("qdb_qhist", "Int");
        em_b.assert(format!("(>= {q_hist} 0)"));
        em_b.assert(format!(
            "(> (+ {cur_w_term} {q_hist}) {})",
            spec.intended_limit
        ));
        let agg_raw = em_b.declare_const("qdb_aggraw", "Int");
        em_b.assert(format!("(>= {agg_raw} (+ {cur_w_term} {q_hist}))"));
        let agg_val = if is_clamped {
            em_b.define_fun("qdb_agg", "Int", &crate::encoder::clamp_i64_smt(&agg_raw))
        } else {
            agg_raw
        };
        let mut mul_b = BTreeMap::new();
        let mut agg_cache = BTreeMap::new();
        agg_cache.insert(cache_key.clone(), SymVal::present_int(agg_val));
        {
            let mut cx = Tier2SideCx {
                em: &mut em_b,
                universe,
                bridge: &bridge_b,
                buckets,
                current_slot: &cur_slot_b,
                current_vis: &cur_ok_b,
                slots: &[],
                slot_vis: &[],
                mul_cache: &mut mul_b,
                agg_cache,
            };
            for leaf in bundle.executable_leaves() {
                if !leaf_uses_only_cached_agg(&leaf.condition, &cache_key, &empty_bound) {
                    continue;
                }
                let Some(leaf_smt) = bridge_b.leaf_smt.get(&leaf.id) else {
                    continue;
                };
                let expr = cx.compile_cond(&leaf.condition, &empty_let);
                cx.em.assert(format!("(= {leaf_smt} {expr})"));
            }
        }
        let prov_b =
            emit_provider_constraints(&[(bundle, &bridge_b, cedar_index)], None, config, &mut em_b);
        assert_provider_bindings_no_error(&prov_b, &mut em_b);
        if !em_b.unsupported_reasons.is_empty() {
            continue;
        }
        frame_b.extension_script = em_b.lines;
        if matches!(
            proxy
                .execute_compiled_frame_with_model_opt(compiled_base, &frame_b, false)
                .await?,
            ProxyCheckResult::Unsat { .. }
        ) {
            return Ok(true);
        }
    }

    Ok(false)
}

#[allow(clippy::too_many_arguments)]
async fn run_quota_hybrid_tier2(
    proxy: &mut JoinedProxySolver,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    prep: &PreparedQuotaHybridBlocks,
    completion_resp_sigs: &[usize],
    non_call_sigs: &[usize],
    num_hist_slots: usize,
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<QuotaHybridStep> {
    let use_closed = prep.use_closed;
    let num_blocks = prep.plans.len();
    let buckets = &prep.buckets;

    proxy.reset_frame_state();
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(
        &prep.plans[0],
        &prep.indices[0],
        &prep.literal_entities,
        &mut em,
    );
    if use_closed {
        add_root_value_queries(
            &prep.plans[2],
            &prep.indices[2],
            &prep.literal_entities,
            &mut em,
        );
    }

    let mut bridges = Vec::with_capacity(num_blocks);
    for r in 0..num_blocks {
        let bridge = CedarBridge::build(&prep.plans[r], &prep.indices[r], &mut em);
        prefer_int2bv_for_bridge(&prep.plans[r], &bridge, &mut em);
        bridges.push(bridge);
    }
    // 首尾并发在途块共享完全相同的请求与实体状态。
    emit_dual_side_cedar_bridge(
        env_bundle,
        &prep.plans[0],
        &prep.indices[0],
        &bridges[0],
        env_bundle,
        &prep.plans[1],
        &prep.indices[1],
        &bridges[1],
        &prep.literal_entities,
        &mut em,
    );
    if use_closed {
        // 闭合 c_req 块共享主体、资源与实体存储，保留独立权重/上下文。
        emit_shared_entity_store_bridge(
            env_bundle,
            &prep.plans[0],
            &prep.indices[0],
            &bridges[0],
            env_bundle,
            &prep.plans[2],
            &prep.indices[2],
            &bridges[2],
            &prep.literal_entities,
            &mut em,
        );
        em.assert(sym_dom_eq(&bridges[2].principal, &bridges[0].principal));
        em.assert(sym_dom_eq(&bridges[2].resource, &bridges[0].resource));
    }

    let dec0_smt = prep.indices[0]
        .var_smt(&prep.dec_ids[0])
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少首笔在途步决策锚".into()))?;
    let dec1_smt = prep.indices[1]
        .var_smt(&prep.dec_ids[1])
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少末笔在途步决策锚".into()))?;
    let dec_cl_smt = if use_closed {
        Some(
            prep.indices[2]
                .var_smt(&prep.dec_ids[2])
                .map(|(s, _)| s.to_string())
                .ok_or_else(|| Error::Serialization("缺少闭合请求决策锚".into()))?,
        )
    } else {
        None
    };

    let half_cap = (config.tier2.max_phys_history / 2).max(1);
    let m_inf_var = em.declare_const("qr_minf", "Int");
    em.assert(format!("(>= {m_inf_var} 1)"));
    em.assert(format!("(<= {m_inf_var} {half_cap})"));
    em.query_value(m_inf_var.clone());

    em.assert(dec0_smt);
    em.assert(format!("(=> (>= {m_inf_var} 2) {dec1_smt})"));

    let current_ts_var = em.declare_const("qr_sn", "Int");
    em.assert(format!("(>= {current_ts_var} {I64_MIN_STR})"));
    em.assert(format!("(<= {current_ts_var} {I64_MAX_STR})"));
    em.query_value(current_ts_var.clone());

    let current_slot = declare_event_slot(
        &mut em,
        universe,
        "qr_cur",
        Some(&universe.current_decision_sigs),
        true,
        &bridges[0],
        config.mirror,
        "true",
    );
    let cur_ok = side_event_ok(
        &current_slot,
        0,
        universe,
        config.mirror,
        Some(&bridges[0]),
        &mut em,
    );
    em.assert(cur_ok.clone());
    constrain_current_slot_context_keys(
        &current_slot,
        &bridges[0],
        universe,
        &spec.isolation_keys,
        config.mirror,
        &mut em,
    );
    if use_closed {
        assert_pinned_input_mirrors(
            &current_slot,
            &bridges[0],
            universe,
            &prep.input_mirror_paths,
            config.mirror,
            "true",
            &mut em,
        );
    }

    // 声明任意前置非配额历史事件重数槽（支持 Approve/Login 等前置条件）。
    let mut hist_slots: Vec<Tier2SlotVars> = Vec::with_capacity(num_hist_slots);
    let hist_cap = (config.tier2.max_phys_history / 4).max(1);
    for h in 0..num_hist_slots {
        let mh = em.declare_const(&format!("qr_hm{h}"), "Int");
        em.assert(format!("(>= {mh} 0)"));
        em.assert(format!("(<= {mh} {hist_cap})"));
        em.query_value(mh.clone());
        let bh = em.declare_const(&format!("qr_hb{h}"), "Int");
        em.assert(format!("(>= {bh} 0)"));
        em.assert(format!("(< {bh} {})", buckets.len()));
        em.query_value(bh.clone());
        let h_pos = format!("(> {mh} 0)");
        let h_slot = declare_event_slot(
            &mut em,
            universe,
            &format!("qr_hs{h}"),
            Some(non_call_sigs),
            false,
            &bridges[0],
            config.mirror,
            &h_pos,
        );
        let h_ok = side_event_ok(&h_slot, 0, universe, config.mirror, None, &mut em);
        em.assert(format!("(=> {h_pos} {h_ok})"));
        hist_slots.push(Tier2SlotVars {
            mult_var: mh,
            bucket_var: bh,
            event_slot: h_slot,
        });
    }

    let m_inf_prev = em.define_fun("qr_minf_prev", "Int", &format!("(- {m_inf_var} 1)"));
    let mut cached_closed_prod: Option<(String, String)> = None;
    let cached_inf_prev_prod: Option<(String, String)>;
    let mut closed_info: Option<(String, String, SymEventSlot, SymEventSlot)> = None;
    if use_closed {
        let m_var = em.declare_const("qr_m", "Int");
        em.assert(format!("(>= {m_var} 0)"));
        em.assert(format!("(<= {m_var} {half_cap})"));
        em.query_value(m_var.clone());

        let b_var = em.declare_const("qr_cb", "Int");
        let valid_b: Vec<String> = buckets
            .iter()
            .enumerate()
            .filter(|(_, b)| b.in_window(spec.window_secs))
            .map(|(bi, _)| format!("(= {b_var} {bi})"))
            .collect();
        let vrefs: Vec<&str> = valid_b.iter().map(String::as_str).collect();
        em.assert(smt_or_many(&vrefs));
        em.query_value(b_var.clone());

        let m_pos = format!("(> {m_var} 0)");
        if config.clock != ClockDiscipline::Arrival {
            for hs in &hist_slots {
                em.assert(format!(
                    "(=> (and {m_pos} (> {} 0)) (>= {} {b_var}))",
                    hs.mult_var, hs.bucket_var
                ));
            }
        }
        let c_req = declare_event_slot(
            &mut em,
            universe,
            "qr_creq",
            Some(&universe.current_decision_sigs),
            false,
            &bridges[2],
            config.mirror,
            &m_pos,
        );
        let c_resp = declare_event_slot(
            &mut em,
            universe,
            "qr_cresp",
            Some(completion_resp_sigs),
            false,
            &bridges[0],
            config.mirror,
            &m_pos,
        );
        let req_ok = side_event_ok(
            &c_req,
            0,
            universe,
            config.mirror,
            Some(&bridges[2]),
            &mut em,
        );
        let resp_ok = side_event_ok(&c_resp, 0, universe, config.mirror, None, &mut em);
        em.assert(format!("(=> {m_pos} (and {req_ok} {resp_ok}))"));
        constrain_closed_pair_fields(&c_req, &c_resp, &current_slot, spec, &m_pos, &mut em);
        assert_pinned_input_mirrors(
            &c_req,
            &bridges[2],
            universe,
            &prep.input_mirror_paths,
            config.mirror,
            &m_pos,
            &mut em,
        );
        if let Some(ref dec_cl) = dec_cl_smt {
            em.assert(format!("(=> {m_pos} {dec_cl})"));
        }
        if config.clock == ClockDiscipline::StrictTicks {
            em.assert(format!(
                "(<= (+ (* 2 {m_var}) {m_inf_var}) (+ {} 1))",
                spec.window_secs
            ));
        }
        let prod_cache = emit_quota_overflow_constraint(
            Some(&m_var),
            &m_inf_var,
            &m_inf_prev,
            &c_req,
            &current_slot,
            &bridges[0],
            universe,
            spec,
            &mut em,
        );
        cached_closed_prod = prod_cache.closed_prod;
        cached_inf_prev_prod = prod_cache.inf_prev_prod;
        closed_info = Some((m_var, b_var, c_req, c_resp));
    } else {
        if config.clock == ClockDiscipline::StrictTicks {
            em.assert(format!("(<= {m_inf_var} (+ {} 1))", spec.window_secs));
        }
        let prod_cache = emit_quota_overflow_constraint(
            None,
            &m_inf_var,
            &m_inf_prev,
            &current_slot,
            &current_slot,
            &bridges[0],
            universe,
            spec,
            &mut em,
        );
        cached_inf_prev_prod = prod_cache.inf_prev_prod;
    }

    let pks = &universe.side_partition_keys[0];
    let empty_let = BTreeMap::new();
    let m_inf_ge2 = format!("(>= {m_inf_var} 2)");

    for (r, bridge) in bridges.iter().enumerate() {
        let mut mul_cache: BTreeMap<(usize, String), String> = BTreeMap::new();
        let mut step_slots: Vec<Tier2SlotVars> = Vec::new();
        let mut step_vis: Vec<String> = Vec::new();
        let step_cur = if r == 2 {
            closed_info
                .as_ref()
                .map(|(_, _, c_req, _)| c_req)
                .unwrap_or(&current_slot)
        } else {
            &current_slot
        };
        let step_cur_ok = if r == 2 {
            side_event_ok(step_cur, 0, universe, config.mirror, Some(bridge), &mut em)
        } else {
            cur_ok.clone()
        };
        let hist_rel_buckets: Option<Vec<String>> = if r == 2
            && let Some((ref m_var, ref b_var, _, _)) = closed_info
        {
            Some(emit_quota_closed_hist_rel_buckets(
                &current_ts_var,
                m_var,
                b_var,
                &m_inf_prev,
                &hist_slots,
                buckets,
                config.clock,
                &mut em,
            ))
        } else {
            None
        };
        for (hi, hs) in hist_slots.iter().enumerate() {
            let h_pos = format!("(> {} 0)", hs.mult_var);
            let sk_h = same_partition_key(&hs.event_slot, step_cur, pks);
            let bucket_use = hist_rel_buckets
                .as_ref()
                .and_then(|v| v.get(hi))
                .cloned()
                .unwrap_or_else(|| hs.bucket_var.clone());
            step_slots.push(Tier2SlotVars {
                mult_var: hs.mult_var.clone(),
                bucket_var: bucket_use,
                event_slot: hs.event_slot.clone(),
            });
            step_vis.push(em.define_fun(
                &format!("qr_vh_{r}_{hi}"),
                "Bool",
                &smt_and_many(&[&h_pos, &sk_h]),
            ));
        }
        if let Some((ref m_var, ref b_var, ref c_req, ref c_resp)) = closed_info {
            let (mult_use, b_req_use, b_resp_use, pos_use) = if r == 2 {
                let mp = em.define_fun(
                    "qr_mcl_prev",
                    "Int",
                    &format!("(ite (> {m_var} 1) (- {m_var} 1) 0)"),
                );
                let pos_cl = format!("(> {m_var} 1)");
                let (br, bp) = if config.clock == ClockDiscipline::StrictTicks {
                    let max_req_age =
                        em.define_fun("qr_cl_req_age", "Int", &format!("(* 2 (- {m_var} 1))"));
                    let max_resp_age = em.define_fun(
                        "qr_cl_resp_age",
                        "Int",
                        &format!("(- (* 2 (- {m_var} 1)) 1)"),
                    );
                    (
                        emit_rel_bucket_var(
                            "qr_creq_relb",
                            &max_req_age,
                            &pos_cl,
                            buckets,
                            &mut em,
                        ),
                        emit_rel_bucket_var(
                            "qr_cresp_relb",
                            &max_resp_age,
                            &pos_cl,
                            buckets,
                            &mut em,
                        ),
                    )
                } else {
                    ("0".to_string(), "0".to_string())
                };
                (mp, br, bp, pos_cl)
            } else {
                (
                    m_var.clone(),
                    b_var.clone(),
                    b_var.clone(),
                    format!("(> {m_var} 0)"),
                )
            };
            let sk_req = same_partition_key(c_req, step_cur, pks);
            let sk_resp = same_partition_key(c_resp, step_cur, pks);
            let creq_idx = step_slots.len();
            step_slots.push(Tier2SlotVars {
                mult_var: mult_use.clone(),
                bucket_var: b_req_use,
                event_slot: c_req.clone(),
            });
            step_vis.push(em.define_fun(
                &format!("qr_vreq_{r}"),
                "Bool",
                &smt_and_many(&[&pos_use, &sk_req]),
            ));
            let cresp_idx = step_slots.len();
            step_slots.push(Tier2SlotVars {
                mult_var: mult_use,
                bucket_var: b_resp_use,
                event_slot: c_resp.clone(),
            });
            step_vis.push(em.define_fun(
                &format!("qr_vresp_{r}"),
                "Bool",
                &smt_and_many(&[&pos_use, &sk_resp]),
            ));
            // 复用共享乘积项，使溢出断言与 sum(Call::request/response) 直接同项消解。
            if let Some((ref w_cl, ref cl_tot)) = cached_closed_prod {
                let prod_for_r = if r == 2 {
                    em.define_fun(
                        "qr_clprev_prod",
                        "Int",
                        &format!("(ite (> {m_var} 1) (- {cl_tot} {w_cl}) 0)"),
                    )
                } else {
                    cl_tot.clone()
                };
                mul_cache.insert((creq_idx, w_cl.clone()), prod_for_r.clone());
                if let Some(wf) = &spec.weight_field
                    && let SymPayload::Int { smt: w_resp, .. } = &c_resp.field_val(wf).payload
                {
                    mul_cache.insert((cresp_idx, w_resp.clone()), prod_for_r);
                }
            }
        }
        if r == 1 {
            let inf_idx = step_slots.len();
            step_slots.push(Tier2SlotVars {
                mult_var: m_inf_prev.clone(),
                bucket_var: "0".to_string(),
                event_slot: current_slot.clone(),
            });
            step_vis.push(m_inf_ge2.clone());
            if let Some((ref w_in, ref inf_prev_tot)) = cached_inf_prev_prod {
                mul_cache.insert((inf_idx, w_in.clone()), inf_prev_tot.clone());
            }
            emit_bucket_capacity_constraints(
                &current_ts_var,
                buckets,
                &step_slots,
                config.clock,
                &mut em,
            );
        }
        let mut cx = Tier2SideCx {
            em: &mut em,
            universe,
            bridge,
            buckets,
            current_slot: step_cur,
            current_vis: &step_cur_ok,
            slots: &step_slots,
            slot_vis: &step_vis,
            mul_cache: &mut mul_cache,
            agg_cache: BTreeMap::new(),
        };
        for leaf in bundle.executable_leaves() {
            let Some(leaf_smt) = bridge.leaf_smt.get(&leaf.id) else {
                continue;
            };
            let expr = cx.compile_cond(&leaf.condition, &empty_let);
            cx.em.assert(format!("(= {leaf_smt} {expr})"));
        }
    }

    let prov_sides: Vec<_> = (0..num_blocks)
        .map(|r| (bundle, &bridges[r], &prep.indices[r]))
        .collect();
    let prov_bindings = emit_provider_constraints(&prov_sides, None, config, &mut em);
    assert_provider_bindings_no_error(&prov_bindings, &mut em);
    if !em.unsupported_reasons.is_empty() {
        return Ok(QuotaHybridStep::Unknown(em.unsupported_reasons.join("; ")));
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;

    let res = proxy
        .execute_compiled_frame(&prep.compiled_base, &frame)
        .await?;
    let step = match res {
        ProxyCheckResult::Unsat { .. } => {
            if spec.intended_limit >= half_cap {
                QuotaHybridStep::Unknown(format!(
                    "期望上限 {} 超出重数变量上界 {half_cap}",
                    spec.intended_limit
                ))
            } else {
                QuotaHybridStep::Unsat
            }
        }
        ProxyCheckResult::Unknown { reason } => QuotaHybridStep::Unknown(reason),
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let mut cedar = decode_cedar_state(
                raw_model,
                &map,
                &prep.plans[0],
                &prep.indices[0],
                &prep.literal_entities,
                bundle,
                env_bundle,
            )?;
            let closed_active = closed_info
                .as_ref()
                .and_then(|(mv, _, _, _)| map.get(mv))
                .and_then(|s| decode_smt_int(s))
                .is_some_and(|v| v > 0);
            let cedar_closed = if use_closed && closed_active {
                let mut cc = decode_cedar_state(
                    raw_model,
                    &map,
                    &prep.plans[2],
                    &prep.indices[2],
                    &prep.literal_entities,
                    bundle,
                    env_bundle,
                )?;
                for (k, v) in &cc.entities {
                    cedar.entities.entry(k.clone()).or_insert_with(|| v.clone());
                }
                for (k, v) in &cedar.entities {
                    cc.entities.entry(k.clone()).or_insert_with(|| v.clone());
                }
                Some(cc)
            } else {
                None
            };
            match materialize_and_replay_quota_race(
                bundle,
                &cedar,
                cedar_closed.as_ref(),
                universe,
                buckets,
                &current_ts_var,
                &current_slot,
                &hist_slots,
                closed_info.as_ref(),
                &m_inf_var,
                spec,
                &map,
                bound_cert,
                provider_tier,
                config,
            )? {
                CheckOutcome::Unknown { reason } => QuotaHybridStep::Unknown(reason),
                other => QuotaHybridStep::Found(Box::new(other)),
            }
        }
    };
    Ok(step)
}

fn constrain_closed_pair_fields(
    c_req: &SymEventSlot,
    c_resp: &SymEventSlot,
    cur: &SymEventSlot,
    spec: &QuotaRaceQuerySpec,
    m_pos: &str,
    em: &mut SmtEmitter,
) {
    if !spec.isolation_keys.is_empty() {
        let sk1 = same_partition_key(c_req, cur, &spec.isolation_keys);
        let sk2 = same_partition_key(c_resp, cur, &spec.isolation_keys);
        em.assert(format!("(=> {m_pos} (and {sk1} {sk2}))"));
    }
    for (path, cur_fv) in &cur.fields {
        let is_weight = spec.weight_field.as_deref() == Some(path.as_slice());
        if let Some(req_fv) = c_req.fields.get(path)
            && !is_weight
        {
            let eq = crate::encoder::sym_opt_dom_eq(
                Some(&req_fv.as_sym_val()),
                Some(&cur_fv.as_sym_val()),
            );
            em.assert(format!("(=> {m_pos} {eq})"));
        }
        if let (Some(req_fv), Some(resp_fv)) = (c_req.fields.get(path), c_resp.fields.get(path)) {
            let eq = crate::encoder::sym_opt_dom_eq(
                Some(&resp_fv.as_sym_val()),
                Some(&req_fv.as_sym_val()),
            );
            em.assert(format!("(=> (and {m_pos} {}) {eq})", resp_fv.pres_var));
        }
    }
}

fn emit_lia_mul_bounded(m_var: &str, max_m: u64, x_smt: &str, em: &mut SmtEmitter) -> String {
    if max_m == 0 {
        return "0".to_string();
    }
    if max_m == 1 {
        return format!("(ite (= {m_var} 0) 0 {x_smt})");
    }
    if max_m > (1u64 << 20) {
        return emit_lia_mul_i64(m_var, x_smt, em);
    }
    let bits = (64 - max_m.leading_zeros()).max(1);
    let mut m_bits = Vec::with_capacity(bits as usize);
    let mut p_bits = Vec::with_capacity(bits as usize);
    for t in 0..bits {
        let d = em.declare_const(&format!("qbit{t}"), "Bool");
        let w = 1u64 << t;
        m_bits.push(format!("(ite {d} {w} 0)"));
        p_bits.push(format!("(ite {d} (* {w} {x_smt}) 0)"));
    }
    let m_sum = smt_sum_many(&m_bits);
    let p_sum = smt_sum_many(&p_bits);
    let guard = format!("(and (not (= {m_var} 0)) (not (= {m_var} 1)))");
    em.assert(format!("(=> {guard} (= {m_var} {m_sum}))"));
    em.define_fun(
        "qr_prod",
        "Int",
        &format!("(ite (= {m_var} 0) 0 (ite (= {m_var} 1) {x_smt} {p_sum}))"),
    )
}

fn term_mentions_sig(term: &dogwood_language::temporal_ast::Term, sig: &EventSigInfo) -> bool {
    use dogwood_language::temporal_ast::{AggExprKind, Term as TTerm};
    match term {
        TTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                condition_mentions_sig(body, sig)
            }
            AggExprKind::Call(_) => false,
        },
        TTerm::Arith { left, right, .. } => {
            term_mentions_sig(left, sig) || term_mentions_sig(right, sig)
        }
        TTerm::Array(items) => items.iter().any(|item| term_mentions_sig(item, sig)),
        TTerm::Entity { .. }
        | TTerm::Integer(_)
        | TTerm::Decimal(_)
        | TTerm::String(_)
        | TTerm::Bool(_)
        | TTerm::ContextField(_)
        | TTerm::ScopeField(_)
        | TTerm::Var(_)
        | TTerm::Wildcard
        | TTerm::ParamRef(_)
        | TTerm::BinderRef(_) => false,
    }
}

fn condition_mentions_sig(
    cond: &dogwood_language::temporal_ast::Condition,
    sig: &EventSigInfo,
) -> bool {
    use dogwood_language::temporal_ast::ConditionKind;
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            (p.namespace == sig.namespace && p.action == sig.action && p.kind == sig.kind)
                || p.args.iter().any(|a| term_mentions_sig(&a.value, sig))
        }
        ConditionKind::And { left, right }
        | ConditionKind::Or { left, right }
        | ConditionKind::Since { left, right, .. } => {
            condition_mentions_sig(left, sig) || condition_mentions_sig(right, sig)
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. }
        | ConditionKind::Exists { body: inner, .. } => condition_mentions_sig(inner, sig),
        ConditionKind::Comparison { left, right, .. } => {
            term_mentions_sig(left, sig) || term_mentions_sig(right, sig)
        }
        ConditionKind::Refine { base, fields, .. } => {
            condition_mentions_sig(base, sig)
                || fields.iter().any(|f| term_mentions_sig(&f.value, sig))
        }
        ConditionKind::Tp { .. } | ConditionKind::Call(_) | ConditionKind::SigilRef { .. } => false,
    }
}

fn condition_requires_positive_non_call_predicate(
    cond: &dogwood_language::temporal_ast::Condition,
    call_sigs: &[&EventSigInfo],
) -> bool {
    use dogwood_language::temporal_ast::ConditionKind;
    match &cond.kind {
        ConditionKind::Predicate(p) => !call_sigs.iter().any(|sig| {
            p.namespace == sig.namespace && p.action == sig.action && p.kind == sig.kind
        }),
        ConditionKind::Refine { base, .. } | ConditionKind::Exists { body: base, .. } => {
            condition_requires_positive_non_call_predicate(base, call_sigs)
        }
        ConditionKind::And { left, right } => {
            condition_requires_positive_non_call_predicate(left, call_sigs)
                || condition_requires_positive_non_call_predicate(right, call_sigs)
        }
        ConditionKind::Or { left, right } => {
            condition_requires_positive_non_call_predicate(left, call_sigs)
                && condition_requires_positive_non_call_predicate(right, call_sigs)
        }
        ConditionKind::Not { .. }
        | ConditionKind::Formerly { .. }
        | ConditionKind::Previous { .. }
        | ConditionKind::Since { .. }
        | ConditionKind::Comparison { .. }
        | ConditionKind::Tp { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. } => false,
    }
}

fn term_may_depend_on_call(
    term: &dogwood_language::temporal_ast::Term,
    call_sigs: &[&EventSigInfo],
) -> bool {
    use dogwood_language::temporal_ast::{AggExprKind, Term as TTerm};
    match term {
        TTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                condition_may_depend_on_call(body, call_sigs, false)
            }
            AggExprKind::Call(_) => true,
        },
        TTerm::Arith { left, right, .. } => {
            term_may_depend_on_call(left, call_sigs) || term_may_depend_on_call(right, call_sigs)
        }
        TTerm::Array(items) => items
            .iter()
            .any(|item| term_may_depend_on_call(item, call_sigs)),
        TTerm::Entity { .. }
        | TTerm::Integer(_)
        | TTerm::Decimal(_)
        | TTerm::String(_)
        | TTerm::Bool(_)
        | TTerm::ContextField(_)
        | TTerm::ScopeField(_)
        | TTerm::Var(_)
        | TTerm::Wildcard
        | TTerm::ParamRef(_)
        | TTerm::BinderRef(_) => false,
    }
}

fn condition_may_depend_on_call(
    cond: &dogwood_language::temporal_ast::Condition,
    call_sigs: &[&EventSigInfo],
    guarded_by_non_call: bool,
) -> bool {
    use dogwood_language::temporal_ast::ConditionKind;
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            call_sigs.iter().any(|sig| {
                p.namespace == sig.namespace && p.action == sig.action && p.kind == sig.kind
            }) || p
                .args
                .iter()
                .any(|a| term_may_depend_on_call(&a.value, call_sigs))
        }
        ConditionKind::And { left, right } => {
            let guarded = guarded_by_non_call
                || condition_requires_positive_non_call_predicate(left, call_sigs)
                || condition_requires_positive_non_call_predicate(right, call_sigs);
            condition_may_depend_on_call(left, call_sigs, guarded)
                || condition_may_depend_on_call(right, call_sigs, guarded)
        }
        ConditionKind::Or { left, right } => {
            condition_may_depend_on_call(left, call_sigs, guarded_by_non_call)
                || condition_may_depend_on_call(right, call_sigs, guarded_by_non_call)
        }
        ConditionKind::Formerly { body, .. } => {
            let inner_guarded = condition_requires_positive_non_call_predicate(body, call_sigs);
            !inner_guarded || condition_may_depend_on_call(body, call_sigs, inner_guarded)
        }
        ConditionKind::Exists { body, .. } => {
            let inner_guarded = guarded_by_non_call
                || condition_requires_positive_non_call_predicate(body, call_sigs);
            condition_may_depend_on_call(body, call_sigs, inner_guarded)
        }
        ConditionKind::Refine { base, fields, .. } => {
            let guarded = guarded_by_non_call
                || condition_requires_positive_non_call_predicate(base, call_sigs);
            condition_may_depend_on_call(base, call_sigs, guarded)
                || fields
                    .iter()
                    .any(|f| term_may_depend_on_call(&f.value, call_sigs))
        }
        ConditionKind::Comparison { left, right, .. } => {
            term_may_depend_on_call(left, call_sigs) || term_may_depend_on_call(right, call_sigs)
        }
        ConditionKind::Tp { .. } => !guarded_by_non_call,
        ConditionKind::Not { .. }
        | ConditionKind::Previous { .. }
        | ConditionKind::Since { .. }
        | ConditionKind::Call(_)
        | ConditionKind::SigilRef { .. } => true,
    }
}

fn leaves_depend_on_call(leaves: &[ExecutableTemporalLeaf], universe: &EventUniverse) -> bool {
    let call_sigs: Vec<&EventSigInfo> = universe
        .current_decision_sigs
        .iter()
        .filter_map(|&sid| universe.signatures.get(sid))
        .collect();
    leaves
        .iter()
        .any(|leaf| condition_may_depend_on_call(&leaf.condition, &call_sigs, false))
}

#[derive(Default)]
struct QuotaProductCache {
    closed_prod: Option<(String, String)>,
    inf_prev_prod: Option<(String, String)>,
}

#[allow(clippy::too_many_arguments)]
fn emit_quota_overflow_constraint(
    m_closed_var: Option<&str>,
    m_inf_var: &str,
    m_inf_prev_var: &str,
    c_req: &SymEventSlot,
    cur: &SymEventSlot,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    em: &mut SmtEmitter,
) -> QuotaProductCache {
    let limit = spec.intended_limit;
    match &spec.weight_field {
        None => {
            match m_closed_var {
                None => {
                    em.assert(format!("(= {m_inf_var} {})", limit.saturating_add(1)));
                }
                Some(m_var) => {
                    em.assert(format!("(<= {m_var} {limit})"));
                    em.assert(format!("(<= {m_inf_var} {})", limit.saturating_add(1)));
                    em.assert(format!("(> (+ {m_var} {m_inf_var}) {limit})"));
                }
            }
            QuotaProductCache::default()
        }
        Some(wf) => {
            let cur_w = cur.field_val(wf);
            let ctx_wf = shared_current_decision_weight_context_target(universe, wf)
                .unwrap_or(wf.as_slice());
            let ctx_w = bridge.resolve_context_path(ctx_wf);
            prefer_int2bv_for_symval(&ctx_w, em);
            if !ctx_w.is_statically_absent() {
                em.assert(sym_dom_eq(&cur_w, &ctx_w));
            }
            let SymPayload::Int { smt: w_in, .. } = &cur_w.payload else {
                em.note_unsupported(format!("配额权重字段 `{}` 并非整数类型", wf.join(".")));
                return QuotaProductCache::default();
            };
            em.assert(cur_w.pres.clone());
            em.assert(format!("(> {w_in} 0)"));
            em.assert(format!("(<= {m_inf_var} {})", limit.saturating_add(1)));
            // 用 (m_inf - 1) * w_in + w_in 表示在途总权重，与 step_last 的求积项完全同构。
            let inf_prev_total = emit_lia_mul_bounded(m_inf_prev_var, limit, w_in, em);
            let inf_total = format!("(+ {inf_prev_total} {w_in})");
            let inf_prev_prod = Some((w_in.clone(), inf_prev_total));
            let Some(m_var) = m_closed_var else {
                em.assert(format!("(> {inf_total} {limit})"));
                return QuotaProductCache {
                    closed_prod: None,
                    inf_prev_prod,
                };
            };
            let c_w = c_req.field_val(wf);
            let SymPayload::Int { smt: w_cl, .. } = &c_w.payload else {
                em.note_unsupported(format!("闭合配额权重字段 `{}` 并非整数类型", wf.join(".")));
                return QuotaProductCache {
                    closed_prod: None,
                    inf_prev_prod,
                };
            };
            em.assert(format!("(<= {m_var} {limit})"));
            em.assert(format!(
                "(=> (> {m_var} 0) (and {} (> {w_cl} 0)))",
                c_w.pres
            ));
            let closed_total = emit_lia_mul_bounded(m_var, limit, w_cl, em);
            em.assert(format!("(<= {closed_total} {limit})"));
            em.assert(format!("(> (+ {closed_total} {inf_total}) {limit})"));
            QuotaProductCache {
                closed_prod: Some((w_cl.clone(), closed_total)),
                inf_prev_prod,
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn materialize_and_replay_quota_race(
    bundle: &CompiledDogwoodBundle,
    cedar: &DecodedCedarState,
    cedar_closed: Option<&DecodedCedarState>,
    universe: &EventUniverse,
    buckets: &[Tier2Bucket],
    current_ts_var: &str,
    current_slot: &SymEventSlot,
    hist_slots: &[Tier2SlotVars],
    closed_info: Option<&(String, String, SymEventSlot, SymEventSlot)>,
    m_inf_var: &str,
    spec: &QuotaRaceQuerySpec,
    extracted: &BTreeMap<String, String>,
    bound_cert: Option<BoundCertificate>,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let vs = bundle.augmented_schema().as_ref();
    let s_n = extracted
        .get(current_ts_var)
        .and_then(|s| decode_smt_int(s))
        .and_then(|v| i64::try_from(v).ok())
        .unwrap_or(0);
    let m_inf: u128 = extracted
        .get(m_inf_var)
        .and_then(|s| decode_smt_int(s))
        .map(|v| v.max(1) as u128)
        .unwrap_or(1);
    let m_closed: u128 = closed_info
        .and_then(|(mv, _, _, _)| extracted.get(mv))
        .and_then(|s| decode_smt_int(s))
        .map(|v| v.max(0) as u128)
        .unwrap_or(0);
    let closed_bucket: usize = closed_info
        .and_then(|(_, bv, _, _)| extracted.get(bv))
        .and_then(|s| decode_smt_int(s))
        .map(|v| v.max(0) as usize)
        .unwrap_or(0);
    let mut active_hist: Vec<(usize, u128, usize)> = Vec::new();
    let mut hist_total: u128 = 0;
    for (hi, hs) in hist_slots.iter().enumerate() {
        let mh = extracted
            .get(&hs.mult_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as u128)
            .unwrap_or(0);
        if mh == 0 {
            continue;
        }
        let bh = extracted
            .get(&hs.bucket_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as usize)
            .unwrap_or(0);
        hist_total = hist_total.saturating_add(mh);
        active_hist.push((hi, mh, bh));
    }

    let required_len = hist_total
        .saturating_add(m_closed.saturating_mul(2))
        .saturating_add(m_inf);
    let max_replay = config.replay_budget.max_replay_events;
    let in_ev = build_event_from_slot(
        s_n,
        current_slot,
        extracted,
        Some(cedar),
        universe,
        vs,
        config.mirror,
        true,
    )?;

    if required_len > max_replay as u128 {
        if !provider_tier_allows_symbolic_sat(provider_tier) {
            return Ok(CheckOutcome::Unknown {
                reason: format!(
                    "保守回退：{provider_tier:?} 下配额竞态超重放预算模型（required_len={required_len}）无法复核外部 Provider 语义"
                ),
            });
        }
        let leaves_depend_on_call = leaves_depend_on_call(bundle.executable_leaves(), universe);
        let has_unverified_inflight = m_inf >= 3
            && (leaves_depend_on_call
                || (config.clock == ClockDiscipline::StrictTicks
                    && (hist_total > 0 || m_closed > 0)));
        let has_unverified_closed = m_closed >= 2
            || (m_closed >= 1
                && config.clock == ClockDiscipline::StrictTicks
                && active_hist.iter().any(|&(_, mh, _)| mh >= 2));
        if has_unverified_inflight || has_unverified_closed {
            return Ok(CheckOutcome::Unknown {
                reason: format!(
                    "保守回退：配额竞态超重放预算模型（required_len={required_len}, m_inf={m_inf}, m_closed={m_closed}）含未验证中间步，无法在不重放的前提下签发 SymbolicSat"
                ),
            });
        }
        let mut rep = Vec::new();
        for &(hi, _, _) in &active_hist {
            rep.push(build_event_from_slot(
                s_n,
                &hist_slots[hi].event_slot,
                extracted,
                Some(cedar),
                universe,
                vs,
                config.mirror,
                false,
            )?);
        }
        if let Some((_, _, c_req, c_resp)) = closed_info
            && m_closed > 0
        {
            rep.push(build_event_from_slot(
                s_n,
                c_req,
                extracted,
                Some(cedar_closed.unwrap_or(cedar)),
                universe,
                vs,
                config.mirror,
                true,
            )?);
            rep.push(build_event_from_slot(
                s_n,
                c_resp,
                extracted,
                None,
                universe,
                vs,
                config.mirror,
                false,
            )?);
        }
        rep.push(in_ev);
        let witness = TraceWitness {
            status: WitnessStatus::SymbolicSatOverBudget {
                required_len,
                max_replay,
            },
            schedule: DeploymentSchedule::ColdStart,
            events: events_to_witness_events(&rep),
            entities: rep.last().map(extract_witness_entities).unwrap_or_default(),
            provider_observations: BTreeMap::new(),
            verdicts: Vec::new(),
        };
        return Ok(CheckOutcome::SymbolicSat {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable)
                .with_bound_certificate(bound_cert),
            required_len,
            reason: format!("配额竞态反例总事件数 {required_len} 超出 replay_budget={max_replay}"),
            witness: Some(witness),
        });
    }

    let build_closed_pair = |ts: i64| -> Result<Option<(Event, Event)>> {
        let Some((_, _, c_req, c_resp)) = closed_info else {
            return Ok(None);
        };
        if m_closed == 0 {
            return Ok(None);
        }
        let base_req = build_event_from_slot(
            ts,
            c_req,
            extracted,
            Some(cedar_closed.unwrap_or(cedar)),
            universe,
            vs,
            config.mirror,
            true,
        )?;
        let base_resp = build_event_from_slot(
            ts,
            c_resp,
            extracted,
            None,
            universe,
            vs,
            config.mirror,
            false,
        )?;
        Ok(Some((base_req, base_resp)))
    };

    // (event, step_kind)：仅配额目标请求步（闭合 c_req 与并发在途 in_ev）计入窗内放行总量。
    let mut seq: Vec<(Event, QuotaStepKind)> = Vec::with_capacity(required_len as usize);
    if config.clock == ClockDiscipline::StrictTicks {
        let closed_pair = build_closed_pair(s_n)?;
        for b_idx in (0..buckets.len()).rev() {
            let Tier2Bucket::AgeRange(r) = buckets[b_idx] else {
                continue;
            };
            let hist_in_b: Vec<(usize, u128)> = active_hist
                .iter()
                .filter(|&&(_, _, bi)| bi == b_idx)
                .map(|&(hi, mh, _)| (hi, mh))
                .collect();
            let closed_in_b = if m_closed > 0 && closed_bucket == b_idx {
                m_closed
            } else {
                0
            };
            let prior_inf_in_b = if b_idx == 0 { m_inf - 1 } else { 0 };
            let total_b: i128 = hist_in_b.iter().map(|(_, m)| *m as i128).sum::<i128>()
                + (closed_in_b as i128) * 2
                + (prior_inf_in_b as i128);
            if total_b == 0 {
                continue;
            }
            let min_age = (r.min_age as i128).max(1);
            let newest_ts = (s_n as i128) - min_age;
            let mut cursor = (newest_ts - total_b + 1).max(i64::MIN as i128);
            let mut take_ts = || -> i64 {
                let t = cursor.clamp(i64::MIN as i128, i64::MAX as i128) as i64;
                cursor += 1;
                t
            };
            for (hi, mh) in hist_in_b {
                let base_h = build_event_from_slot(
                    s_n,
                    &hist_slots[hi].event_slot,
                    extracted,
                    Some(cedar),
                    universe,
                    vs,
                    config.mirror,
                    false,
                )?;
                for _ in 0..mh {
                    seq.push((
                        base_h.clone().into_builder().timestamp(take_ts()).build(),
                        QuotaStepKind::NonQuota,
                    ));
                }
            }
            if let Some((ref br, ref bp)) = closed_pair
                && closed_in_b > 0
            {
                for ci in 0..closed_in_b {
                    let kind = if ci + 1 == closed_in_b {
                        QuotaStepKind::ClosedLast
                    } else {
                        QuotaStepKind::ClosedUnchecked
                    };
                    seq.push((br.clone().into_builder().timestamp(take_ts()).build(), kind));
                    seq.push((
                        bp.clone().into_builder().timestamp(take_ts()).build(),
                        QuotaStepKind::NonQuota,
                    ));
                }
            }
            for ii in 0..prior_inf_in_b {
                let kind = if ii == 0 {
                    QuotaStepKind::InflightChecked
                } else {
                    QuotaStepKind::InflightIntermediate
                };
                seq.push((
                    in_ev.clone().into_builder().timestamp(take_ts()).build(),
                    kind,
                ));
            }
        }
        seq.push((
            in_ev.clone().into_builder().timestamp(s_n).build(),
            QuotaStepKind::InflightChecked,
        ));
    } else {
        let rep_ts = |b_idx: usize| -> i64 {
            match buckets.get(b_idx).copied() {
                Some(Tier2Bucket::AgeRange(r)) => {
                    let max_valid = (s_n as i128) - (i64::MIN as i128);
                    let age = (r.min_age as i128).min(max_valid);
                    ((s_n as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128) as i64
                }
                Some(Tier2Bucket::FutureArrival) => s_n.saturating_add(1),
                None => s_n,
            }
        };
        let mut hist_evs: Vec<(i64, usize, Event)> = Vec::new();
        for &(hi, mh, bh) in &active_hist {
            let ts = rep_ts(bh);
            let base_h = build_event_from_slot(
                ts,
                &hist_slots[hi].event_slot,
                extracted,
                Some(cedar),
                universe,
                vs,
                config.mirror,
                false,
            )?;
            for _ in 0..mh {
                hist_evs.push((ts, hi, base_h.clone()));
            }
        }
        if config.clock != ClockDiscipline::Arrival {
            hist_evs.sort_by_key(|(ts, hi, _)| (*ts, *hi));
        }
        seq.extend(
            hist_evs
                .into_iter()
                .map(|(_, _, e)| (e, QuotaStepKind::NonQuota)),
        );
        let ts_cl = rep_ts(closed_bucket);
        if let Some((br, bp)) = build_closed_pair(ts_cl)? {
            for ci in 0..m_closed {
                let kind = if ci + 1 == m_closed {
                    QuotaStepKind::ClosedLast
                } else {
                    QuotaStepKind::ClosedUnchecked
                };
                seq.push((br.clone(), kind));
                seq.push((bp.clone(), QuotaStepKind::NonQuota));
            }
        }
        for ii in 0..m_inf {
            let kind = if ii == 0 || ii + 1 == m_inf {
                QuotaStepKind::InflightChecked
            } else {
                QuotaStepKind::InflightIntermediate
            };
            seq.push((in_ev.clone(), kind));
        }
    }

    let events: Vec<Event> = seq.iter().map(|(e, _)| e.clone()).collect();
    let step_kinds: Vec<QuotaStepKind> = seq.iter().map(|(_, k)| *k).collect();

    // 逐步重放并核验全部闭合请求与并发在途请求均获得 Allow，且仅统计 [s_n - window_secs, s_n] 窗内放行总量。
    let mut builder =
        Authorizer::builder(bundle.lowered().clone()).mirror_rule(config.mirror.as_mirror_rule());
    if bundle.engine_mode() == crate::config::EngineMode::Partitioned {
        builder = builder.partition_temporal();
    }
    let mut authorizer = builder.build()?;
    let mut ingested_mask = Vec::with_capacity(events.len());
    let mut admitted_total: i128 = 0;
    let mut last_verdict = DecisionKind::Deny;
    let mut last_rules = Vec::new();
    let mut last_errors = Vec::new();

    for (idx, ev) in events.iter().enumerate() {
        match authorizer.submit(ev) {
            Ok(None) => ingested_mask.push(true),
            Err(_) => ingested_mask.push(false),
            Ok(Some(resp)) => {
                let conformed = bundle
                    .lowered()
                    .check_event_conformance(ev, config.mirror.as_mirror_rule())
                    .is_ok();
                ingested_mask.push(conformed);
                let (dec, errs) = apply_decision_mode(&resp, config.decision_mode);
                let sk = step_kinds[idx];
                if sk != QuotaStepKind::NonQuota {
                    if dec != DecisionKind::Allow {
                        if provider_tier == ProviderModelTier::ContractOverApprox {
                            return Ok(external_provider_symbolic_sat(
                                config,
                                provider_tier,
                                TierLevel::Tier2ExactDecidable,
                                DeploymentSchedule::ColdStart,
                                None,
                                events.len() as u128,
                                &format!("配额竞态第 {idx} 步请求期望 Allow，实际为 {dec}"),
                            ));
                        }
                        if provider_tier == ProviderModelTier::UninterpretedCongruence {
                            return Ok(CheckOutcome::Unknown {
                                reason: "ProviderModelTier::UninterpretedCongruence 单次复核配额请求被拒".into(),
                            });
                        }
                        if matches!(
                            sk,
                            QuotaStepKind::InflightIntermediate | QuotaStepKind::ClosedUnchecked
                        ) {
                            return Ok(CheckOutcome::Unknown {
                                reason: format!(
                                    "保守回退：混合模板第 {idx} 步未约束中间配额请求复核为 {dec}（非单调规则）"
                                ),
                            });
                        }
                        if sk == QuotaStepKind::ClosedLast
                            && config.clock == ClockDiscipline::StrictTicks
                            && (m_closed >= 2 || active_hist.iter().any(|&(_, mh, _)| mh >= 2))
                        {
                            return Ok(CheckOutcome::Unknown {
                                reason: format!(
                                    "保守回退：StrictTicks 单槽相对年龄桶近似下闭合末步 {idx} 复核为 {dec}"
                                ),
                            });
                        }
                        return Err(Error::ReplayMismatch {
                            step: idx,
                            detail: format!("配额竞态第 {idx} 步请求期望 Allow，实际为 {dec}"),
                        });
                    }
                    let age = i128::from(s_n) - i128::from(ev.timestamp());
                    if age >= 0 && age <= i128::from(spec.window_secs) {
                        let w: i128 = match &spec.weight_field {
                            None => 1,
                            Some(wf) => match event_logged_field(ev, wf) {
                                Some(Value::Int(n)) => i128::from(*n),
                                _ => 0,
                            },
                        };
                        admitted_total = admitted_total.saturating_add(w);
                    }
                }
                last_verdict = dec;
                last_rules = if config.decision_mode == DecisionMode::HostStrict && !errs.is_empty()
                {
                    Vec::new()
                } else {
                    resp.diagnostics()
                        .reason()
                        .map(|r| r.cedar_policy_id.clone())
                        .collect()
                };
                last_errors = errs;
            }
        }
    }

    if provider_tier == ProviderModelTier::ContractOverApprox {
        return Ok(external_provider_symbolic_sat(
            config,
            provider_tier,
            TierLevel::Tier2ExactDecidable,
            DeploymentSchedule::ColdStart,
            None,
            events.len() as u128,
            &format!(
                "配额竞态重放缺少外部 ProviderResolver（resolver = None，admitted_total={admitted_total}, limit={}），不可标为 VerifiedReplay",
                spec.intended_limit
            ),
        ));
    }
    if admitted_total <= i128::from(spec.intended_limit) {
        return Err(Error::ReplayMismatch {
            step: events.len().saturating_sub(1),
            detail: format!(
                "配额竞态原生重放窗内总放行量 {admitted_total} 未超过期望上限 {}",
                spec.intended_limit
            ),
        });
    }

    let witness = TraceWitness {
        status: WitnessStatus::VerifiedReplay,
        schedule: DeploymentSchedule::ColdStart,
        events: events_to_witness_events(&events),
        entities: events
            .last()
            .map(extract_witness_entities)
            .unwrap_or_default(),
        provider_observations: BTreeMap::new(),
        verdicts: vec![SideReplayVerdict {
            label: "quota_race".into(),
            ingested_mask,
            decision: last_verdict,
            determining_rules: last_rules,
            errors: last_errors,
        }],
    };
    Ok(CheckOutcome::Counterexample { witness })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema, dummy_span};

    fn compile_with(
        policy_src: &str,
        schema_src: &str,
        events_src: &str,
        cfg: &AnalysisConfig,
    ) -> CompiledDogwoodBundle {
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema parse");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("event schema build");
        CompiledDogwoodBundle::from_source(policy_src, &ss, &ps, cfg).expect("bundle compile")
    }

    fn find_env<'a>(
        bundle: &'a CompiledDogwoodBundle,
        action_substr: &str,
    ) -> &'a CompiledEnvBundle {
        bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains(action_substr))
            .expect("matching env")
    }

    fn has_unary_or_empty_plus(expr: &SExpr) -> bool {
        match expr {
            SExpr::List(items) => {
                if matches!(items.first(), Some(SExpr::Symbol(s)) if s == "+") && items.len() < 3 {
                    return true;
                }
                items.iter().any(has_unary_or_empty_plus)
            }
            _ => false,
        }
    }

    #[tokio::test]
    async fn s4_flow_perimeter_multi_env_guest_denied_and_intern_conditional() {
        let cfg = AnalysisConfig::default();
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;

        // 1. Admin (permitted) + Guest (denied under Observe-Before-Decide) -> Counterexample with Guest.
        let schema_guest = r#"
            namespace S4 {
                entity Admin;
                entity Guest;
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Admin, Guest], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let pol_guest = r#"
            permit(principal is S4::Admin, action == S4::Action::"Approve", resource is S4::Account);
            permit(principal is S4::Agent, action == S4::Action::"Transfer", resource is S4::Account)
            when {
                temporal {
                    formerly within 1h S4::Action::"Approve"::request{
                        callerPrincipal: S4::Guest::"g1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_guest = compile_with(pol_guest, schema_guest, events_src, &cfg);
        let spec_guest = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["S4::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        let out_guest =
            solve_flow_perimeter_query(&b_guest, find_env(&b_guest, "Transfer"), &spec_guest, &cfg)
                .await
                .expect("s4 guest query");
        match out_guest {
            CheckOutcome::Counterexample { witness } => {
                assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
                assert!(
                    witness.events.iter().any(|ev| {
                        ev.action.contains("Approve")
                            && ev
                                .principal
                                .as_deref()
                                .is_some_and(|p| p.starts_with("S4::Guest::"))
                    }),
                    "expected denied S4::Guest approval in witness: {:?}",
                    witness.events
                );
            }
            other => panic!("expected Counterexample for denied Guest approval, got {other:?}"),
        }

        // 2a. Admin (permitted) + Intern (conditionally permitted) -> Counterexample with uncertified Intern.
        let schema_intern = r#"
            namespace S4b {
                entity Admin;
                entity Intern = { certified: Bool };
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Admin, Intern], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let pol_intern_cond = r#"
            permit(principal is S4b::Admin, action == S4b::Action::"Approve", resource is S4b::Account);
            permit(principal is S4b::Intern, action == S4b::Action::"Approve", resource is S4b::Account)
            when { principal.certified == true };
            permit(principal is S4b::Agent, action == S4b::Action::"Transfer", resource is S4b::Account)
            when {
                temporal {
                    formerly within 1h S4b::Action::"Approve"::request{
                        callerPrincipal: S4b::Intern::"i1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let spec_intern = FlowQuerySpec {
            trusted_approvals: vec!["S4b::Action::\"Approve\"".into()],
            ..spec_guest
        };
        let b_cond = compile_with(pol_intern_cond, schema_intern, events_src, &cfg);
        let out_cond =
            solve_flow_perimeter_query(&b_cond, find_env(&b_cond, "Transfer"), &spec_intern, &cfg)
                .await
                .expect("s4 intern conditional query");
        match out_cond {
            CheckOutcome::Counterexample { witness } => {
                assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
                assert!(
                    witness.events.iter().any(|ev| {
                        ev.action.contains("Approve")
                            && ev
                                .principal
                                .as_deref()
                                .is_some_and(|p| p.starts_with("S4b::Intern::"))
                    }),
                    "expected denied S4b::Intern approval in witness: {:?}",
                    witness.events
                );
            }
            other => panic!("expected Counterexample for uncertified Intern, got {other:?}"),
        }

        // 2b. Admin + Intern both unconditionally permitted -> Proved (verifies second env is retained).
        let pol_intern_all = r#"
            permit(principal is S4b::Admin, action == S4b::Action::"Approve", resource is S4b::Account);
            permit(principal is S4b::Intern, action == S4b::Action::"Approve", resource is S4b::Account);
            permit(principal is S4b::Agent, action == S4b::Action::"Transfer", resource is S4b::Account)
            when {
                temporal {
                    formerly within 1h S4b::Action::"Approve"::request{
                        callerPrincipal: S4b::Intern::"i1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_all = compile_with(pol_intern_all, schema_intern, events_src, &cfg);
        let out_all =
            solve_flow_perimeter_query(&b_all, find_env(&b_all, "Transfer"), &spec_intern, &cfg)
                .await
                .expect("s4 intern both permitted query");
        assert!(
            matches!(out_all, CheckOutcome::Proved { .. }),
            "expected Proved when both Admin and Intern are permitted, got {out_all:?}"
        );
    }

    #[tokio::test]
    async fn s5_short_circuited_unsat_approval_yields_counterexample_not_proved() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace S5 {
                entity Admin;
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Admin], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_shadowed = r#"
            permit(principal is S5::Admin, action == S5::Action::"Approve", resource is S5::Account);
            forbid(principal is S5::Admin, action == S5::Action::"Approve", resource is S5::Account);
            permit(principal is S5::Agent, action == S5::Action::"Transfer", resource is S5::Account)
            when {
                temporal {
                    formerly within 1h S5::Action::"Approve"::request{ callerResource: resource }
                }
            };
        "#;
        let bundle = compile_with(pol_shadowed, schema_src, events_src, &cfg);
        let transfer_env = find_env(&bundle, "Transfer");
        let spec = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["S5::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };

        // Direct unit check on ShortCircuitedUnsat marker -> explicit "false" decision term.
        let universe = EventUniverse::build_with_extra_fields(
            &[&bundle],
            transfer_env.env(),
            &[
                vec!["callerPrincipal".into()],
                vec!["callerResource".into()],
            ],
        );
        let ap_sig = universe
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.is_decision)
            .expect("Approve sig")
            .id;
        let mut slot_blocks: SlotApprovalBlocks<'_> = BTreeMap::new();
        slot_blocks.insert(ap_sig, vec![CapturedApprovalEnvBlock::ShortCircuitedUnsat]);
        let plan = build_cedar_anchor_plan(
            &bundle,
            transfer_env,
            &BTreeSet::new(),
            &BTreeSet::new(),
            false,
        );
        let idx = CedarScriptIndex::default();
        let mut em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(&plan, &idx, &mut em);
        let slot = declare_event_slot(
            &mut em,
            &universe,
            "s5_slot",
            Some(&[ap_sig]),
            false,
            &bridge,
            cfg.mirror,
            "true",
        );
        let cur_slot = declare_event_slot(
            &mut em,
            &universe,
            "s5_cur",
            Some(&universe.current_decision_sigs),
            true,
            &bridge,
            cfg.mirror,
            "true",
        );
        let decs = bridge_approval_blocks_for_slot(
            &bundle,
            &universe,
            &slot,
            &slot_blocks,
            &BTreeSet::new(),
            &spec.approval_trusted_orgs,
            spec.approval_trusted_org_attr.as_deref(),
            &cfg,
            &mut em,
        );
        assert_eq!(
            decs.dec_by_sig.get(&ap_sig).map(String::as_str),
            Some("false")
        );
        let mut ap_envs: BTreeMap<usize, Vec<&CompiledEnvBundle>> = BTreeMap::new();
        ap_envs.insert(ap_sig, Vec::new());
        let bound = slot_is_bound_approval(
            &slot,
            &cur_slot,
            &bridge,
            &universe,
            &idx,
            Some(bundle.augmented_schema().as_ref()),
            &[ap_sig],
            &ap_envs,
            false,
            &decs,
            &spec,
            &mut em,
        );
        assert_eq!(bound, "false");

        // End-to-end shadowed permit and `when { false }` permit both yield Counterexample.
        let out_shadowed = solve_flow_perimeter_query(&bundle, transfer_env, &spec, &cfg)
            .await
            .expect("s5 shadowed query");
        assert!(
            matches!(
                &out_shadowed,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "expected Counterexample for shadowed approval, got {out_shadowed:?}"
        );

        let schema_unsat_cond = r#"
            namespace S5 {
                entity Admin = { level: Long };
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Admin], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let pol_false = r#"
            permit(principal is S5::Admin, action == S5::Action::"Approve", resource is S5::Account)
            when { principal.level == 1 && principal.level == 2 };
            permit(principal is S5::Agent, action == S5::Action::"Transfer", resource is S5::Account)
            when {
                temporal {
                    formerly within 1h S5::Action::"Approve"::request{ callerResource: resource }
                }
            };
        "#;
        let b_false = compile_with(pol_false, schema_unsat_cond, events_src, &cfg);
        let out_false =
            solve_flow_perimeter_query(&b_false, find_env(&b_false, "Transfer"), &spec, &cfg)
                .await
                .expect("s5 when-false query");
        assert!(
            matches!(
                &out_false,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "expected Counterexample for when-false approval, got {out_false:?}"
        );
    }

    #[tokio::test]
    async fn s6_quota_race_soundness_and_heterogeneous_proof() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace S6 {
                entity Agent;
                entity Tool;
                action "Approve" appliesTo { principal: [Agent], resource: [Tool] };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long, nonce: String, tenant: String } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::response {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;

        // (a) Nonce deduplication + response sum -> NOT Proved (two distinct nonces race to 120 > 100).
        let nonce_src = r#"
            permit(principal, action == S6::Action::"Call", resource)
            when {
                context.input.amount <= 60
                && temporal {
                    exists (s: Long). (
                        (sum a for (t: Timepoint), (a: Long). where (
                            formerly within 1h (S6::Action::"Call"::response{ input.amount: a } && tp(t))
                        )) == s && s <= 40
                    )
                    && (count for (t: Timepoint). where (
                        formerly within 1h (S6::Action::"Call"::request{ input.nonce: context.input.nonce } && tp(t))
                    )) <= 1
                }
            };
        "#;
        let b_nonce = compile_with(nonce_src, schema_src, events_src, &cfg);
        let out_nonce = solve_quota_race_query(
            &b_nonce,
            find_env(&b_nonce, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "S6::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["input".into(), "amount".into()]),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("s6a nonce query");
        assert!(
            !matches!(out_nonce, CheckOutcome::Proved { .. }),
            "nonce-dedup response-sum policy must NOT be Proved: {out_nonce:?}"
        );

        // (b) Prerequisite nested in Arith (`count(Approve::request{}) + 1 >= 2`) + Array AST check.
        let arith_src = r#"
            permit(principal, action == S6::Action::"Call", resource)
            when {
                temporal {
                    exists (c: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (S6::Action::"Approve"::request{} && tp(t))
                        )) == c && c >= 1
                    )
                    && (count for (t: Timepoint). where (
                        formerly within 1h (S6::Action::"Call"::response{} && tp(t))
                    )) < 2
                }
            };
        "#;
        let b_arith = compile_with(arith_src, schema_src, events_src, &cfg);
        let call_env_arith = find_env(&b_arith, "Call");
        let univ_arith = EventUniverse::build(&[&b_arith], call_env_arith.env());
        let approve_sig = univ_arith
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.kind == "request")
            .expect("Approve::request sig");
        {
            use dogwood_language::temporal_ast::{
                AggExpr, AggExprKind, ArithOp, BinderSlot, CmpOp, Condition, ConditionKind,
                Predicate, Term as TTerm, Type as TType, TypedBinder,
            };
            let mk_approve_count = || {
                TTerm::Agg(Box::new(AggExpr {
                    span: dummy_span(),
                    kind: AggExprKind::Count {
                        for_vars: vec![TypedBinder {
                            slot: BinderSlot::Name("t".into()),
                            ty: TType::Timepoint,
                        }],
                        body: Box::new(Condition {
                            span: dummy_span(),
                            kind: ConditionKind::Predicate(Predicate {
                                span: dummy_span(),
                                namespace: vec!["S6".into(), "Action".into()],
                                action: "Approve".into(),
                                kind: "request".into(),
                                args: Vec::new(),
                            }),
                        }),
                    },
                }))
            };
            let arith_cond = Condition {
                span: dummy_span(),
                kind: ConditionKind::Comparison {
                    op: CmpOp::Ge,
                    left: TTerm::Arith {
                        op: ArithOp::Add,
                        left: Box::new(mk_approve_count()),
                        right: Box::new(TTerm::Integer(1)),
                    },
                    right: TTerm::Integer(2),
                },
            };
            assert!(
                condition_mentions_sig(&arith_cond, approve_sig),
                "condition_mentions_sig must descend into Term::Arith"
            );
            let arr_cond = Condition {
                span: dummy_span(),
                kind: ConditionKind::Comparison {
                    op: CmpOp::Eq,
                    left: TTerm::Array(vec![mk_approve_count()]),
                    right: TTerm::Array(Vec::new()),
                },
            };
            assert!(
                condition_mentions_sig(&arr_cond, approve_sig),
                "condition_mentions_sig must descend into Term::Array"
            );
        }
        let out_arith = solve_quota_race_query(
            &b_arith,
            call_env_arith,
            &QuotaRaceQuerySpec {
                completion_action: "S6::Action::\"Call\"::response".into(),
                intended_limit: 2,
                window_secs: 3600,
                weight_field: None,
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("s6b arith prereq query");
        assert!(
            matches!(
                &out_arith,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "expected Counterexample when Approve prerequisite is inside Arith, got {out_arith:?}"
        );

        // (c) Shared-tenant multi-principal race -> NOT Proved.
        let tenant_src = r#"
            permit(principal, action == S6::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (S6::Action::"Call"::request{} && tp(t))
                    )) <= 1
                }
            };
        "#;
        let b_tenant = compile_with(tenant_src, schema_src, events_src, &cfg);
        let out_tenant = solve_quota_race_query(
            &b_tenant,
            find_env(&b_tenant, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "S6::Action::\"Call\"::response".into(),
                intended_limit: 1,
                window_secs: 3600,
                weight_field: None,
                isolation_keys: vec![vec!["input".into(), "tenant".into()]],
            },
            &cfg,
        )
        .await
        .expect("s6c shared tenant query");
        assert!(
            !matches!(out_tenant, CheckOutcome::Proved { .. }),
            "per-principal limit must NOT prove shared-tenant quota: {out_tenant:?}"
        );

        // (d) Unweighted `count(Call::request) <= 2` matching isolation key -> genuinely Proved.
        let cnt_ok_src = r#"
            permit(principal, action == S6::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (S6::Action::"Call"::request{} && tp(t))
                    )) <= 2
                }
            };
        "#;
        let b_cnt_ok = compile_with(cnt_ok_src, schema_src, events_src, &cfg);
        let out_cnt_ok = solve_quota_race_query(
            &b_cnt_ok,
            find_env(&b_cnt_ok, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "S6::Action::\"Call\"::response".into(),
                intended_limit: 2,
                window_secs: 3600,
                weight_field: None,
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("s6d unweighted proved query");
        assert!(
            matches!(out_cnt_ok, CheckOutcome::Proved { .. }),
            "unweighted count(Call::request) <= 2 must be genuinely Proved: {out_cnt_ok:?}"
        );

        // (e) Weighted: unguarded allows negative-weight offset (Unknown); `a > 0` guard -> Proved.
        let w_spec = QuotaRaceQuerySpec {
            completion_action: "S6::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some(vec!["input".into(), "amount".into()]),
            isolation_keys: vec![vec!["callerPrincipal".into()]],
        };
        let w_unguarded_src = r#"
            permit(principal, action == S6::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h (S6::Action::"Call"::request{ input.amount: a } && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_w_unguarded = compile_with(w_unguarded_src, schema_src, events_src, &cfg);
        let out_w_unguarded = solve_quota_race_query(
            &b_w_unguarded,
            find_env(&b_w_unguarded, "Call"),
            &w_spec,
            &cfg,
        )
        .await
        .expect("s6e unguarded weighted query");
        assert!(
            matches!(out_w_unguarded, CheckOutcome::Unknown { .. }),
            "unguarded weighted sum (vulnerable to negative amount) must be Unknown: {out_w_unguarded:?}"
        );

        // Unpinned `...inputs(A)` positive-guarded weighted sum must NOT be falsely Proved (C4).
        let w_guarded_src = r#"
            permit(principal, action == S6::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((S6::Action::"Call"::request{ input.amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_w_guarded = compile_with(w_guarded_src, schema_src, events_src, &cfg);
        let out_w_guarded =
            solve_quota_race_query(&b_w_guarded, find_env(&b_w_guarded, "Call"), &w_spec, &cfg)
                .await
                .expect("s6e unpinned guarded weighted query");
        assert!(
            !matches!(out_w_guarded, CheckOutcome::Proved { .. }),
            "unpinned weighted sum under ...inputs(A) must NOT be falsely Proved: {out_w_guarded:?}"
        );

        // Symmetrically pinned `pin amount: Long = context.amount` with matching isolation keys -> fast Proved.
        let pinned_schema_src = r#"
            namespace S6p {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { amount: Long }
                };
            }
        "#;
        let pinned_events_src = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                pin amount: Long = context.amount,
            }
            event <A>::response {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let w_pinned_src = r#"
            permit(principal, action == S6p::Action::"Call", resource)
            when {
                context.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((S6p::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_w_pinned = compile_with(w_pinned_src, pinned_schema_src, pinned_events_src, &cfg);
        let w_pinned_spec = QuotaRaceQuerySpec {
            completion_action: "S6p::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some(vec!["amount".into()]),
            isolation_keys: vec![vec!["callerPrincipal".into()], vec!["amount".into()]],
        };
        let out_w_pinned = solve_quota_race_query(
            &b_w_pinned,
            find_env(&b_w_pinned, "Call"),
            &w_pinned_spec,
            &cfg,
        )
        .await
        .expect("s6e pinned guarded weighted query");
        assert!(
            matches!(out_w_pinned, CheckOutcome::Proved { .. }),
            "symmetrically pinned positive-guarded weighted sum <= 100 must be Proved: {out_w_pinned:?}"
        );
    }

    #[test]
    fn s9_emit_lia_mul_bounded_emits_no_unary_plus() {
        for max_m in [0u64, 1, 2] {
            let mut em = SmtEmitter::new(max_m);
            let res = emit_lia_mul_bounded("m", max_m, "x", &mut em);
            if max_m == 0 {
                assert_eq!(res, "0");
            } else if max_m == 1 {
                assert_eq!(res, "(ite (= m 0) 0 x)");
            }
            let parsed_res = parse_single_sexpr(&res).expect("valid return sexpr");
            assert!(
                !has_unary_or_empty_plus(&parsed_res),
                "unary (+) in return expr for max_m={max_m}: {res}"
            );
            for line in &em.lines {
                let parsed = parse_single_sexpr(line).expect("valid line sexpr");
                assert!(
                    !has_unary_or_empty_plus(&parsed),
                    "unary (+) in emitted line for max_m={max_m}: {line}"
                );
            }
        }
    }

    #[tokio::test]
    async fn s10_quota_race_with_platform_contract_returns_unknown() {
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.platform_contract = crate::session::PlatformContractConfig::all_enabled();
        let schema_src = r#"
            namespace S10 {
                entity Agent;
                entity Tool;
                action "Call" appliesTo { principal: [Agent], resource: [Tool] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal, action == S10::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (S10::Action::"Call"::request{} && tp(t))
                    )) <= 2
                }
            };
        "#;
        let bundle = compile_with(pol_src, schema_src, events_src, &cfg);
        let out = solve_quota_race_query(
            &bundle,
            find_env(&bundle, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "S10::Action::\"Call\"::response".into(),
                intended_limit: 2,
                window_secs: 3600,
                weight_field: None,
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("s10 quota query");
        assert!(
            matches!(out, CheckOutcome::Unknown { .. }),
            "expected Unknown when platform_contract is enabled, got {out:?}"
        );
    }

    #[tokio::test]
    async fn s20_unchecked_mirror_and_unlogged_key_bleed_keep_mask() {
        let schema_src = r#"
            namespace S20 {
                entity Agent;
                entity Target;
                action "Ping" appliesTo { principal: [Agent], resource: [Target] };
                action "Go" appliesTo {
                    principal: [Agent],
                    resource: [Target],
                    context: { input: { tenant: String, tag: String } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                callerPrincipal: principalType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal is S20::Agent, action == S20::Action::"Go", resource is S20::Target)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (S20::Action::"Ping"::notice{} && tp(t))
                    )) == 1
                }
            };
        "#;
        let cfg = AnalysisConfig::default();
        let bundle = compile_with(pol_src, schema_src, events_src, &cfg);
        let go_env = find_env(&bundle, "Go");

        // (a) MirrorMode::Unchecked emits zero mirror assertions; unpinned field under Strict also skipped.
        let keys = vec![
            vec!["callerPrincipal".into()],
            vec!["input".into(), "tenant".into()],
        ];
        let universe = EventUniverse::build_with_extra_fields(&[&bundle], go_env.env(), &keys);
        let extra_ctx: BTreeSet<Vec<String>> = keys.iter().cloned().collect();
        let plan = build_cedar_anchor_plan(&bundle, go_env, &extra_ctx, &BTreeSet::new(), true);
        let cap = capture_cedar_block(
            go_env.build_query_asserts(plan.asserts.clone()),
            go_env.symenv(),
        )
        .await
        .expect("capture s20");
        let mut builtins = BTreeSet::new();
        let items = rename_cedar_block(&cap.items, "", &mut builtins);
        let idx = index_cedar_items_with_schema(&items, bundle.augmented_schema().as_ref());
        let mut setup_em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(&plan, &idx, &mut setup_em);
        let cur_slot = declare_event_slot(
            &mut setup_em,
            &universe,
            "s20_cur",
            Some(&universe.current_decision_sigs),
            true,
            &bridge,
            MirrorMode::Unchecked,
            "true",
        );

        let mut unchecked_em = SmtEmitter::new(1);
        constrain_current_slot_context_keys(
            &cur_slot,
            &bridge,
            &universe,
            &keys,
            MirrorMode::Unchecked,
            &mut unchecked_em,
        );
        assert!(
            unchecked_em.lines.is_empty(),
            "MirrorMode::Unchecked must emit zero assertions: {:?}",
            unchecked_em.lines
        );

        let mut unpinned_em = SmtEmitter::new(2);
        constrain_current_slot_context_keys(
            &cur_slot,
            &bridge,
            &universe,
            &[vec!["input".into(), "tenant".into()]],
            MirrorMode::Strict,
            &mut unpinned_em,
        );
        assert!(
            unpinned_em.lines.is_empty(),
            "unpinned context key must not be mirrored: {:?}",
            unpinned_em.lines
        );

        // (b) Unlogged-key bleed trace with `count(Ping{}) == 1`: keeping 1 of 2 Pings yields iso_events.len() == 2.
        let alice = Value::Entity {
            ty: "S20::Agent".into(),
            id: "alice".into(),
        };
        let target = Value::Entity {
            ty: "S20::Target".into(),
            id: "t1".into(),
        };
        let ping1 = Event::builder_for(&["S20", "Action"], "Ping", "notice")
            .timestamp(1)
            .principal_for("S20::Agent", "alice")
            .build();
        let ping2 = Event::builder_for(&["S20", "Action"], "Ping", "notice")
            .timestamp(2)
            .principal_for("S20::Agent", "alice")
            .build();
        let mut inp = BTreeMap::new();
        inp.insert("tenant".to_string(), Value::String("t".into()));
        inp.insert("tag".to_string(), Value::String("x".into()));
        let go_ev = Event::builder_for(&["S20", "Action"], "Go", "request")
            .timestamp(3)
            .principal_for("S20::Agent", "alice")
            .resource_for("S20::Target", "t1")
            .request_context_field("input", Value::Object(inp.clone()))
            .logged_field("input", Value::Object(inp))
            .logged_field("callerPrincipal", alice)
            .logged_field("callerResource", target)
            .build();
        let replay_out = replay_bleed_trace(
            &bundle,
            &[ping1, ping2, go_ev],
            &[],
            true,
            Some(&[true, false]),
            ProviderModelTier::None,
            &cfg,
        )
        .expect("s20 keep-mask replay must succeed without ReplayMismatch");
        match replay_out {
            CheckOutcome::Counterexample { witness } => {
                assert_eq!(witness.verdicts.len(), 2);
                assert_eq!(witness.verdicts[0].decision, DecisionKind::Deny);
                assert_eq!(witness.verdicts[1].decision, DecisionKind::Allow);
                assert_eq!(
                    witness.verdicts[1].ingested_mask.len(),
                    2,
                    "expected iso_events.len() == 2 (1 kept Ping + Go)"
                );
            }
            other => panic!("expected Counterexample from replay_bleed_trace, got {other:?}"),
        }

        // End-to-end solve_cross_partition_bleed with unlogged key succeeds without ReplayMismatch.
        let mut no_lazy_cfg = cfg.clone();
        no_lazy_cfg.tier2.lazy_slot_widening = false;
        let e2e = solve_cross_partition_bleed(
            &bundle,
            go_env,
            &[vec!["unloggedSession".into()]],
            &no_lazy_cfg,
        )
        .await
        .expect("s20 e2e bleed query");
        assert!(
            matches!(e2e, CheckOutcome::Counterexample { .. }),
            "expected Counterexample for unlogged-key bleed, got {e2e:?}"
        );
    }

    #[tokio::test]
    async fn ap_d_c2_approval_pin_mirroring_and_uncompiled_provider() {
        let cfg = AnalysisConfig::default();

        // (a) ServiceSchema::defaults() unpinned `input.ok`: Approve denied with request ok=false while logged ok=true.
        let schema_unpinned = r#"
            namespace C2u {
                entity User;
                entity Account;
                action "Approve" appliesTo {
                    principal: [User],
                    resource: [Account],
                    context: { input: { ok: Bool } }
                };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let pol_unpinned = r#"
            permit(principal is C2u::User, action == C2u::Action::"Approve", resource is C2u::Account)
            when { context.input.ok == true };
            permit(principal is C2u::User, action == C2u::Action::"Transfer", resource is C2u::Account)
            when {
                temporal {
                    formerly within 1h C2u::Action::"Approve"::request{
                        callerPrincipal: C2u::User::"a1",
                        callerResource: resource,
                        input.ok: true
                    }
                }
            };
        "#;
        let ps_u = PolicySchema::from_cedarschema_str(schema_unpinned).expect("c2u schema");
        let ss_u = ServiceSchema::defaults();
        let b_u =
            CompiledDogwoodBundle::from_source(pol_unpinned, &ss_u, &ps_u, &cfg).expect("c2u b");
        let spec_u = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["C2u::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        let out_u = solve_flow_perimeter_query(&b_u, find_env(&b_u, "Transfer"), &spec_u, &cfg)
            .await
            .expect("c2u query");
        assert!(
            matches!(
                &out_u,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "unpinned approval input.ok must yield VerifiedReplay Counterexample, got {out_u:?}"
        );

        // (b) Pinned `pin ok: Bool = context.ok`: Proved under Strict, Counterexample under Unchecked.
        let schema_pinned = r#"
            namespace C2p {
                entity Admin;
                entity Agent;
                entity Account;
                action "Approve" appliesTo {
                    principal: [Admin],
                    resource: [Account],
                    context: { ok: Bool }
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { ok: Bool }
                };
            }
        "#;
        let events_pinned = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                pin ok: Bool = context.ok,
            }
        "#;
        let pol_pinned = r#"
            permit(principal is C2p::Admin, action == C2p::Action::"Approve", resource is C2p::Account)
            when { context.ok == true };
            permit(principal is C2p::Agent, action == C2p::Action::"Transfer", resource is C2p::Account)
            when {
                context.ok == true
                && temporal {
                    formerly within 1h C2p::Action::"Approve"::request{
                        callerPrincipal: C2p::Admin::"a1",
                        callerResource: resource,
                        ok: true
                    }
                }
            };
        "#;
        let b_p = compile_with(pol_pinned, schema_pinned, events_pinned, &cfg);
        let spec_p = FlowQuerySpec {
            trusted_approvals: vec!["C2p::Action::\"Approve\"".into()],
            ..spec_u.clone()
        };
        let out_strict =
            solve_flow_perimeter_query(&b_p, find_env(&b_p, "Transfer"), &spec_p, &cfg)
                .await
                .expect("c2p strict query");
        assert!(
            matches!(out_strict, CheckOutcome::Proved { .. }),
            "pinned approval under Strict must be Proved, got {out_strict:?}"
        );
        let mut unchecked_cfg = cfg.clone();
        unchecked_cfg.mirror = MirrorMode::Unchecked;
        let out_unchecked =
            solve_flow_perimeter_query(&b_p, find_env(&b_p, "Transfer"), &spec_p, &unchecked_cfg)
                .await
                .expect("c2p unchecked query");
        assert!(
            matches!(
                &out_unchecked,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "MirrorMode::Unchecked must not bridge approval fields, got {out_unchecked:?}"
        );

        // (c) Asymmetric `pin callerPrincipal = principal.delegate` must not equate principal == logged.callerPrincipal.
        let schema_asym = r#"
            namespace C2a {
                entity User = { delegate: User };
                entity Account;
                action "Approve" appliesTo { principal: [User], resource: [Account] };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let events_asym = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal.delegate,
                callerResource: resourceType(A),
            }
        "#;
        let pol_asym = r#"
            permit(principal == C2a::User::"admin", action == C2a::Action::"Approve", resource is C2a::Account);
            permit(principal is C2a::User, action == C2a::Action::"Transfer", resource is C2a::Account)
            when {
                temporal {
                    formerly within 1h C2a::Action::"Approve"::request{
                        callerPrincipal: C2a::User::"admin",
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_a = compile_with(pol_asym, schema_asym, events_asym, &cfg);
        let spec_a = FlowQuerySpec {
            trusted_approvals: vec!["C2a::Action::\"Approve\"".into()],
            ..spec_u.clone()
        };
        let out_a = solve_flow_perimeter_query(&b_a, find_env(&b_a, "Transfer"), &spec_a, &cfg)
            .await
            .expect("c2a asym query");
        assert!(
            matches!(
                &out_a,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "asymmetric callerPrincipal pin must not falsely prove approval, got {out_a:?}"
        );

        // (d) Uncompiled non-optional Rhai provider can fail closed pre-Cedar on Approve -> NOT Proved.
        let schema_prov = r#"
            namespace C2prov {
                entity Admin;
                entity Agent;
                entity Account;
                action "Approve" appliesTo {
                    principal: [Admin],
                    resource: [Account],
                    context: { input: { x: Long } }
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { x: Long } }
                };
            }
        "#;
        let prov = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Check": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": {
                            "kind": "rhai",
                            "script": "fn evaluate(x) { let i = 0; while i < 1 { i = i + 1; } 10 / x }"
                        }
                    }
                }
            }"#,
        )
        .expect("c2prov decl");
        let ss_prov = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    ...inputs(A),
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }
                "#,
            )
            .providers(prov)
            .build()
            .expect("c2prov svc");
        let ps_prov = PolicySchema::from_cedarschema_str(schema_prov).expect("c2prov schema");
        let pol_prov = r#"
            permit(principal is C2prov::Admin, action == C2prov::Action::"Approve", resource is C2prov::Account)
            when { Risk::Check(context.input.x) == 0 || true };
            permit(principal is C2prov::Agent, action == C2prov::Action::"Transfer", resource is C2prov::Account)
            when {
                temporal {
                    formerly within 1h C2prov::Action::"Approve"::request{
                        callerPrincipal: C2prov::Admin::"a1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_prov = CompiledDogwoodBundle::from_source(pol_prov, &ss_prov, &ps_prov, &cfg)
            .expect("c2prov bundle");
        let spec_prov = FlowQuerySpec {
            trusted_approvals: vec!["C2prov::Action::\"Approve\"".into()],
            ..spec_u
        };
        let out_prov =
            solve_flow_perimeter_query(&b_prov, find_env(&b_prov, "Transfer"), &spec_prov, &cfg)
                .await
                .expect("c2prov query");
        assert!(
            !matches!(out_prov, CheckOutcome::Proved { .. }),
            "uncompiled non-optional provider on approval must NOT be falsely Proved, got {out_prov:?}"
        );
    }

    #[tokio::test]
    async fn ap_d_c3_temporal_leaf_detection_matches_hoisted_id() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace C3 {
                entity User;
                entity Account;
                action "Revoke" appliesTo { principal: [User], resource: [Account] };
                action "Approve" appliesTo {
                    principal: [User],
                    resource: [Account],
                    context: { input: { reason: String } }
                };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let pol_src = r#"
            permit(principal is C3::User, action == C3::Action::"Approve", resource is C3::Account)
            when {
                temporal { !(formerly within 1h C3::Action::"Revoke"::response{}) }
            };
            permit(principal is C3::User, action == C3::Action::"Transfer", resource is C3::Account)
            when {
                temporal {
                    formerly within 10m C3::Action::"Approve"::request{ callerResource: resource }
                    && !(formerly within 1h C3::Action::"Revoke"::response{})
                }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("c3 schema");
        let ss = ServiceSchema::defaults();
        let bundle =
            CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("c3 bundle");
        let leaf_ids = collect_bundle_temporal_leaf_ids(&bundle);
        assert!(
            leaf_ids.iter().any(|id| id.contains("__temporal_")),
            "expected hoisted policy_*__temporal_* leaf id, got {leaf_ids:?}"
        );

        let ap_env = find_env(&bundle, "Approve");
        assert!(
            term_references_temporal_leaf(
                ap_env.decision_term(cfg.decision_mode),
                &ap_env.symenv().request.context,
                Some(&leaf_ids),
            ),
            "must detect hoisted temporal leaf in Approve decision term"
        );
        let synthetic_ctx = Term::Var(TermVar {
            id: SmolStr::new_static("ctx"),
            ty: TermType::Record {
                rty: std::sync::Arc::new(BTreeMap::from([
                    (SmolStr::new_static("policy_0__temporal_0"), TermType::Bool),
                    (SmolStr::new_static("plain_flag"), TermType::Bool),
                ])),
            },
        });
        let hoisted_get = term_factory::record_get(
            synthetic_ctx.clone(),
            &SmolStr::new_static("policy_0__temporal_0"),
        );
        let plain_get =
            term_factory::record_get(synthetic_ctx.clone(), &SmolStr::new_static("plain_flag"));
        let exact_set = BTreeSet::from(["policy_0__temporal_0"]);
        assert!(term_references_temporal_leaf(
            &hoisted_get,
            &synthetic_ctx,
            Some(&exact_set)
        ));
        assert!(term_references_temporal_leaf(
            &hoisted_get,
            &synthetic_ctx,
            None
        ));
        assert!(!term_references_temporal_leaf(
            &plain_get,
            &synthetic_ctx,
            Some(&exact_set)
        ));
        assert!(!term_references_temporal_leaf(
            &plain_get,
            &synthetic_ctx,
            None
        ));

        let spec = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["C3::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        let out = solve_flow_perimeter_query(&bundle, find_env(&bundle, "Transfer"), &spec, &cfg)
            .await
            .expect("c3 flow query must not ReplayMismatch");
        assert!(
            matches!(out, CheckOutcome::Unknown { .. }),
            "temporal-guarded approval must conservatively return Unknown, got {out:?}"
        );
    }

    #[tokio::test]
    async fn ap_d_c4_cross_role_zero_weight_not_falsely_proved() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace C4 {
                entity Admin;
                entity User;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Admin, User],
                    resource: [Tool],
                    context: { amount: Long }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                pin amount: Long = context.amount,
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal is C4::Admin, action == C4::Action::"Call", resource is C4::Tool);
            permit(principal is C4::User, action == C4::Action::"Call", resource is C4::Tool)
            when { context.amount == 0 };
            permit(principal is C4::User, action == C4::Action::"Call", resource is C4::Tool)
            when {
                context.amount > 0
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((C4::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let bundle = compile_with(pol_src, schema_src, events_src, &cfg);
        let user_env = bundle
            .envs()
            .iter()
            .find(|e| {
                e.env_summary().principal.contains("User")
                    && e.env_summary().action.contains("Call")
            })
            .expect("user env");
        let admin_env = bundle
            .envs()
            .iter()
            .find(|e| {
                e.env_summary().principal.contains("Admin")
                    && e.env_summary().action.contains("Call")
            })
            .expect("admin env");
        let spec = QuotaRaceQuerySpec {
            completion_action: "C4::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some(vec!["amount".into()]),
            isolation_keys: vec![vec!["callerResource".into()]],
        };
        let out_user = solve_quota_race_query(&bundle, user_env, &spec, &cfg)
            .await
            .expect("c4 user query");
        assert!(
            !matches!(out_user, CheckOutcome::Proved { .. }),
            "zero-weight terminal user_env with exempt Admin must NOT be falsely Proved, got {out_user:?}"
        );
        let out_admin = solve_quota_race_query(&bundle, admin_env, &spec, &cfg)
            .await
            .expect("c4 admin query");
        assert!(
            matches!(out_admin, CheckOutcome::Counterexample { .. }),
            "exempt Admin env must yield Counterexample, got {out_admin:?}"
        );
    }

    #[tokio::test]
    async fn ap_d_c6_trusted_org_unicode_above_2ffff_notes_unsupported() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace C6 {
                entity Org;
                entity Admin in [Org] = { org: String };
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Admin], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal is C6::Admin, action == C6::Action::"Approve", resource is C6::Account);
            permit(principal is C6::Agent, action == C6::Action::"Transfer", resource is C6::Account)
            when {
                temporal {
                    formerly within 1h C6::Action::"Approve"::request{
                        callerPrincipal: C6::Admin::"a1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let bundle = compile_with(pol_src, schema_src, events_src, &cfg);
        let transfer_env = find_env(&bundle, "Transfer");
        let universe = EventUniverse::build_with_extra_fields(
            &[&bundle],
            transfer_env.env(),
            &[
                vec!["callerPrincipal".into()],
                vec!["callerResource".into()],
            ],
        );
        let ap_sig = universe
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.is_decision)
            .expect("Approve sig")
            .id;
        let plan = build_cedar_anchor_plan(
            &bundle,
            transfer_env,
            &BTreeSet::new(),
            &BTreeSet::new(),
            false,
        );
        let idx = CedarScriptIndex::default();
        let mut em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(&plan, &idx, &mut em);
        let slot = declare_event_slot(
            &mut em,
            &universe,
            "c6_slot",
            Some(&[ap_sig]),
            false,
            &bridge,
            cfg.mirror,
            "true",
        );

        let raw_res = slot_caller_principal_in_trusted_orgs(
            &slot,
            &universe.signatures[ap_sig],
            &["\u{30000}".to_string()],
            None,
            &[&idx],
            Some(bundle.augmented_schema().as_ref()),
            &mut em,
        );
        assert_eq!(raw_res, "false");
        assert!(
            !em.unsupported_reasons.is_empty(),
            "expected note_unsupported for > 0x2FFFF trusted org"
        );

        let mut em_esc = SmtEmitter::new(1);
        let norm_escaped_uid = r#"C6::Org::"\u{e0000}""#;
        assert!(
            EntityUid::from_str(norm_escaped_uid).is_ok(),
            "expected RFC-9 normalized Cedar-escaped > 0x2FFFF entity UID to parse"
        );
        let esc_res = slot_caller_principal_in_trusted_orgs(
            &slot,
            &universe.signatures[ap_sig],
            &[norm_escaped_uid.to_string()],
            None,
            &[&idx],
            Some(bundle.augmented_schema().as_ref()),
            &mut em_esc,
        );
        assert_eq!(esc_res, "false");
        assert!(
            !em_esc.unsupported_reasons.is_empty(),
            "expected note_unsupported for Cedar-escaped > 0x2FFFF entity UID"
        );
        let mut em_lit = SmtEmitter::new(2);
        let lit_res = slot_caller_principal_in_trusted_orgs(
            &slot,
            &universe.signatures[ap_sig],
            &[format!("C6::Org::\"{}\"", '\u{30000}')],
            None,
            &[&idx],
            Some(bundle.augmented_schema().as_ref()),
            &mut em_lit,
        );
        assert_eq!(lit_res, "false");
        assert!(
            !em_lit.unsupported_reasons.is_empty(),
            "expected note_unsupported for literal > 0x2FFFF entity UID"
        );

        let spec = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["C6::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: vec!["\u{30000}".into()],
            approval_trusted_org_attr: Some("org".into()),
        };
        let out = solve_flow_perimeter_query(&bundle, transfer_env, &spec, &cfg)
            .await
            .expect("c6 flow query");
        assert!(
            matches!(out, CheckOutcome::Unknown { .. }),
            "expected conservative Unknown for > 0x2FFFF trusted org, got {out:?}"
        );
    }

    #[tokio::test]
    async fn ap_d_m3_zero_limit_unpinned_l4_over_budget_and_closed_pair() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace M3 {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long, user: String } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;

        // (a) intended_limit == 0 weighted rule allowing only amount <= 0:
        // unpinned `...inputs(A)` MUST NOT be Proved (logged.input.amount can be forged > 0),
        // whereas symmetrically pinned `pin amount: Long = context.amount` under Strict IS Proved.
        let zero_nonpos_src = r#"
            permit(principal, action == M3::Action::"Call", resource)
            when { context.input.amount <= 0 };
        "#;
        let b_zero = compile_with(zero_nonpos_src, schema_src, events_src, &cfg);
        let zero_spec = QuotaRaceQuerySpec {
            completion_action: "M3::Action::\"Call\"::response".into(),
            intended_limit: 0,
            window_secs: 3600,
            weight_field: Some(vec!["input".into(), "amount".into()]),
            isolation_keys: vec![vec!["callerPrincipal".into()]],
        };
        let out_zero = solve_quota_race_query(&b_zero, find_env(&b_zero, "Call"), &zero_spec, &cfg)
            .await
            .expect("m3 zero unpinned nonpos query");
        assert!(
            !matches!(out_zero, CheckOutcome::Proved { .. }),
            "intended_limit == 0 with unpinned ...inputs(A) must NOT be Proved, got {out_zero:?}"
        );

        let pinned_zero_schema = r#"
            namespace M3p {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { amount: Long }
                };
            }
        "#;
        let pinned_zero_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                pin amount: Long = context.amount,
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pinned_zero_src = r#"
            permit(principal, action == M3p::Action::"Call", resource)
            when { context.amount <= 0 };
        "#;
        let b_zero_pinned = compile_with(
            pinned_zero_src,
            pinned_zero_schema,
            pinned_zero_events,
            &cfg,
        );
        let pinned_zero_spec = QuotaRaceQuerySpec {
            completion_action: "M3p::Action::\"Call\"::response".into(),
            intended_limit: 0,
            window_secs: 3600,
            weight_field: Some(vec!["amount".into()]),
            isolation_keys: vec![vec!["callerPrincipal".into()]],
        };
        let out_zero_pinned = solve_quota_race_query(
            &b_zero_pinned,
            find_env(&b_zero_pinned, "Call"),
            &pinned_zero_spec,
            &cfg,
        )
        .await
        .expect("m3 zero pinned nonpos query");
        assert!(
            matches!(out_zero_pinned, CheckOutcome::Proved { .. }),
            "intended_limit == 0 with pinned amount <= 0 under Strict must be Proved, got {out_zero_pinned:?}"
        );
        let mut current_cfg = cfg.clone();
        current_cfg.mirror = MirrorMode::Current;
        let out_zero_current = solve_quota_race_query(
            &b_zero_pinned,
            find_env(&b_zero_pinned, "Call"),
            &pinned_zero_spec,
            &current_cfg,
        )
        .await
        .expect("m3 zero pinned nonpos Current mirror query");
        assert!(
            !matches!(out_zero_current, CheckOutcome::Proved { .. }),
            "intended_limit == 0 under MirrorMode::Current must NOT be Proved, got {out_zero_current:?}"
        );

        let zero_pos_src = r#"
            permit(principal, action == M3::Action::"Call", resource)
            when { context.input.amount <= 10 };
        "#;
        let b_zero_pos = compile_with(zero_pos_src, schema_src, events_src, &cfg);
        let out_zero_pos =
            solve_quota_race_query(&b_zero_pos, find_env(&b_zero_pos, "Call"), &zero_spec, &cfg)
                .await
                .expect("m3 zero pos query");
        assert!(
            matches!(
                &out_zero_pos,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "intended_limit == 0 with amount > 0 allowed must yield Counterexample, got {out_zero_pos:?}"
        );

        // (b) L = 4 (> 3, so use_closed = true) with unpinned input.user must still find Counterexample.
        let l4_src = r#"
            permit(principal, action == M3::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (M3::Action::"Call"::request{ input.user: context.input.user } && tp(t))
                    )) <= 4
                }
            };
        "#;
        let b_l4 = compile_with(l4_src, schema_src, events_src, &cfg);
        let out_l4 = solve_quota_race_query(
            &b_l4,
            find_env(&b_l4, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "M3::Action::\"Call\"::response".into(),
                intended_limit: 4,
                window_secs: 3600,
                weight_field: None,
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("m3 l4 query");
        assert!(
            matches!(
                &out_l4,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "unpinned input.user at L=4 must yield Counterexample, got {out_l4:?}"
        );

        // (c) Over-budget non-monotone policy `count == 1 || count == 12` must return Unknown, not SymbolicSat.
        let nonmono_src = r#"
            permit(principal, action == M3::Action::"Call", resource)
            when {
                temporal {
                    !(!((count for (t: Timepoint). where (
                        formerly within 1h (M3::Action::"Call"::request{} && tp(t))
                    )) == 1)
                    && !((count for (t: Timepoint). where (
                        formerly within 1h (M3::Action::"Call"::request{} && tp(t))
                    )) == 12))
                }
            };
        "#;
        let mut small_budget_cfg = cfg.clone();
        small_budget_cfg.replay_budget.max_replay_events = 5;
        let b_nonmono = compile_with(nonmono_src, schema_src, events_src, &small_budget_cfg);
        let out_nonmono = solve_quota_race_query(
            &b_nonmono,
            find_env(&b_nonmono, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "M3::Action::\"Call\"::response".into(),
                intended_limit: 11,
                window_secs: 3600,
                weight_field: None,
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &small_budget_cfg,
        )
        .await
        .expect("m3 over-budget non-monotone query");
        assert!(
            matches!(out_nonmono, CheckOutcome::Unknown { .. }),
            "over-budget non-monotone quota query must return Unknown (not SymbolicSat), got {out_nonmono:?}"
        );

        // (d) build_closed_pair with top-level pinned `amount` and distinct non-`input` `phase` context.
        let closed_schema_src = r#"
            namespace M3c {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { amount: Long, phase: String }
                };
            }
        "#;
        let closed_events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
                pin amount: Long = context.amount,
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let closed_src = r#"
            permit(principal, action == M3c::Action::"Call", resource)
            when {
                (context.phase == "init"
                    && context.amount == 60
                    && temporal {
                        (count for (t: Timepoint). where (
                            formerly within 1h (M3c::Action::"Call"::request{} && tp(t))
                        )) == 1
                        && (count for (t: Timepoint). where (
                            formerly within 1h (M3c::Action::"Call"::response{} && tp(t))
                        )) == 0
                    })
                || (context.phase == "burst"
                    && context.amount == 25
                    && temporal {
                        (count for (t: Timepoint). where (
                            formerly within 1h (M3c::Action::"Call"::response{} && tp(t))
                        )) == 1
                    })
            };
        "#;
        let b_closed = compile_with(closed_src, closed_schema_src, closed_events_src, &cfg);
        let out_closed = solve_quota_race_query(
            &b_closed,
            find_env(&b_closed, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "M3c::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["amount".into()]),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("m3c closed pair query must not ReplayMismatch");
        assert!(
            matches!(
                &out_closed,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "top-level pinned amount + distinct phase context must yield VerifiedReplay Counterexample, got {out_closed:?}"
        );
    }

    #[tokio::test]
    async fn r2d_item4_current_mirror_scopeless_zero_permit_apsel_and_resource_binding() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace R2C {
                entity Admin;
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Admin], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal == R2C::Admin::"a1", action == R2C::Action::"Approve", resource is R2C::Account);
            permit(principal is R2C::Agent, action == R2C::Action::"Transfer", resource is R2C::Account)
            when {
                temporal {
                    formerly within 1h R2C::Action::"Approve"::request{
                        callerPrincipal: R2C::Admin::"a1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let bundle = compile_with(pol_src, schema_src, events_src, &cfg);
        let spec = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["R2C::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };

        // (a) Strict + TypedImageDomain stays exact -> Proved.
        let out_strict =
            solve_flow_perimeter_query(&bundle, find_env(&bundle, "Transfer"), &spec, &cfg)
                .await
                .expect("r2c strict flow");
        assert!(
            matches!(out_strict, CheckOutcome::Proved { .. }),
            "pinned approval under Strict + TypedImageDomain must be Proved, got {out_strict:?}"
        );

        // (b) MirrorMode::Current allows scope-less denied Approve::request to enter history -> VerifiedReplay Counterexample.
        let mut cur_cfg = cfg.clone();
        cur_cfg.mirror = MirrorMode::Current;
        let out_cur =
            solve_flow_perimeter_query(&bundle, find_env(&bundle, "Transfer"), &spec, &cur_cfg)
                .await
                .expect("r2c current mirror flow");
        match out_cur {
            CheckOutcome::Counterexample { witness } => {
                assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
                assert!(
                    witness.events.iter().any(|ev| {
                        ev.action.contains("Approve")
                            && ev.principal.is_none()
                            && ev.resource.is_none()
                    }),
                    "expected scope-less denied Approve in witness: {:?}",
                    witness.events
                );
            }
            other => panic!(
                "MirrorMode::Current must yield VerifiedReplay Counterexample, got {other:?}"
            ),
        }

        // (c) SubmitDomain allows pre-Cedar entity-conformance deny after ingestion -> VerifiedReplay Counterexample.
        let mut submit_cfg = cfg.clone();
        submit_cfg.domain = QueryDomain::SubmitDomain;
        let out_submit =
            solve_flow_perimeter_query(&bundle, find_env(&bundle, "Transfer"), &spec, &submit_cfg)
                .await
                .expect("r2c submit domain flow");
        assert!(
            matches!(
                &out_submit,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "SubmitDomain must yield VerifiedReplay Counterexample, got {out_submit:?}"
        );

        // (d) Zero-permit decision approval defaults to Deny -> requires_allow == true and Counterexample.
        let zero_permit_src = r#"
            permit(principal is R2C::Agent, action == R2C::Action::"Transfer", resource is R2C::Account)
            when {
                temporal {
                    formerly within 1h R2C::Action::"Approve"::request{
                        callerPrincipal: R2C::Admin::"a1",
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_zero = compile_with(zero_permit_src, schema_src, events_src, &cfg);
        let t_env = find_env(&b_zero, "Transfer");
        let uni = EventUniverse::build_with_extra_fields(
            &[&b_zero],
            t_env.env(),
            &[
                vec!["callerPrincipal".into()],
                vec!["callerResource".into()],
            ],
        );
        let ap_sig = uni
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.is_decision)
            .expect("Approve decision sig");
        let (requires_allow, matched_envs) = find_approval_permit_envs(&b_zero, ap_sig);
        assert!(
            requires_allow && matched_envs.is_empty(),
            "zero-permit decision approval must report requires_allow=true with empty envs"
        );
        let out_zero = solve_flow_perimeter_query(&b_zero, t_env, &spec, &cfg)
            .await
            .expect("r2c zero-permit flow");
        assert!(
            matches!(
                &out_zero,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "zero-permit decision approval must yield VerifiedReplay Counterexample, got {out_zero:?}"
        );

        // (e) Multi-env ap_sel with absent optional callerResource must NOT trigger ReplayMismatch.
        let apsel_schema = r#"
            namespace R2S {
                entity Admin;
                entity Guest;
                entity Agent;
                entity Account enum ["only"];
                action "Approve" appliesTo { principal: [Admin, Guest], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let apsel_events = r#"
            decision event <A>::request {
                callerResource: resourceType(A),
            }
        "#;
        let apsel_pol = r#"
            permit(principal is R2S::Admin, action == R2S::Action::"Approve", resource is R2S::Account);
            permit(principal is R2S::Guest, action == R2S::Action::"Approve", resource is R2S::Account);
            permit(principal is R2S::Agent, action == R2S::Action::"Transfer", resource is R2S::Account)
            when {
                temporal {
                    formerly within 1h R2S::Action::"Approve"::request{}
                }
            };
        "#;
        let b_apsel = compile_with(apsel_pol, apsel_schema, apsel_events, &cfg);
        let apsel_spec = FlowQuerySpec {
            trusted_approvals: vec!["R2S::Action::\"Approve\"".into()],
            ..spec.clone()
        };
        let out_apsel =
            solve_flow_perimeter_query(&b_apsel, find_env(&b_apsel, "Transfer"), &apsel_spec, &cfg)
                .await
                .expect("r2s ap_sel absent optional scope must not ReplayMismatch");
        assert!(
            matches!(
                &out_apsel,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "absent optional callerResource with ap_sel must yield VerifiedReplay Counterexample, got {out_apsel:?}"
        );

        // (f) Concrete default resource binding aligns with symbolic: checks logged callerResource
        // on Approve::response (where ev.resource() is None) and rejects entity type mismatches.
        let rb_schema = r#"
            namespace R2B {
                entity User;
                entity Account;
                entity Bucket;
                action "Approve" appliesTo { principal: [User], resource: [Account, Bucket] };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let rb_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let rb_pol = r#"
            permit(principal is R2B::User, action == R2B::Action::"Approve", resource is R2B::Account);
            permit(principal is R2B::User, action == R2B::Action::"Transfer", resource is R2B::Account);
        "#;
        let b_rb = compile_with(rb_pol, rb_schema, rb_events, &cfg);
        let rb_env = find_env(&b_rb, "Transfer");
        let rb_uni = EventUniverse::build_with_extra_fields(
            &[&b_rb],
            rb_env.env(),
            &[
                vec!["callerPrincipal".into()],
                vec!["callerResource".into()],
            ],
        );
        let rb_spec = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["R2B::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: Vec::new(),
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        let cur_ev = Event::builder_for(&["R2B", "Action"], "Transfer", "request")
            .timestamp(10)
            .principal_for("R2B::User", "u1")
            .resource_for("R2B::Account", "a1")
            .build();
        let resp_mismatch = Event::builder_for(&["R2B", "Action"], "Approve", "response")
            .timestamp(5)
            .logged_field(
                "callerPrincipal",
                Value::Entity {
                    ty: "R2B::User".into(),
                    id: "u1".into(),
                },
            )
            .logged_field(
                "callerResource",
                Value::Entity {
                    ty: "R2B::Account".into(),
                    id: "other".into(),
                },
            )
            .build();
        let type_mismatch = Event::builder_for(&["R2B", "Action"], "Approve", "request")
            .timestamp(5)
            .principal_for("R2B::User", "u1")
            .resource_for("R2B::Bucket", "a1")
            .build();
        let matched_req = Event::builder_for(&["R2B", "Action"], "Approve", "request")
            .timestamp(5)
            .principal_for("R2B::User", "u1")
            .resource_for("R2B::Account", "a1")
            .build();
        let decs = vec![Some(DecisionKind::Allow)];
        let empty_ap = BTreeMap::new();
        assert!(
            !is_concrete_bound_approval(
                &resp_mismatch,
                0,
                &cur_ev,
                &decs,
                &rb_uni,
                &empty_ap,
                &rb_spec
            ),
            "Approve::response with mismatched logged.callerResource must not be bound"
        );
        assert!(
            !is_concrete_bound_approval(
                &type_mismatch,
                0,
                &cur_ev,
                &decs,
                &rb_uni,
                &empty_ap,
                &rb_spec
            ),
            "Bucket::\"a1\" vs Account::\"a1\" entity type mismatch must not be bound"
        );
        assert!(
            is_concrete_bound_approval(
                &matched_req,
                0,
                &cur_ev,
                &decs,
                &rb_uni,
                &empty_ap,
                &rb_spec
            ),
            "identical principal and Account::\"a1\" resource must be bound"
        );
    }

    #[tokio::test]
    async fn r2d_item6_approval_entity_store_independent_across_timepoints() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace R6 {
                entity User = { can_approve: Bool };
                entity Account;
                action "Approve" appliesTo { principal: [User], resource: [Account] };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        // Both require can_approve == true: previously falsely Proved because
        // emit_shared_entity_store_bridge forced Approve and Transfer to share attributes.
        let pol_same = r#"
            permit(principal is R6::User, action == R6::Action::"Approve", resource is R6::Account)
            when { principal.can_approve == true };
            permit(principal is R6::User, action == R6::Action::"Transfer", resource is R6::Account)
            when {
                principal.can_approve == true
                && temporal {
                    formerly within 1h R6::Action::"Approve"::request{
                        callerPrincipal: principal,
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_same = compile_with(pol_same, schema_src, events_src, &cfg);
        let spec = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["R6::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: vec![vec!["callerResource".into()]],
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        let out_same =
            solve_flow_perimeter_query(&b_same, find_env(&b_same, "Transfer"), &spec, &cfg)
                .await
                .expect("r6 cross-timepoint entity store query");
        assert!(
            matches!(
                &out_same,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "can_approve false at Approve and true at Transfer must yield VerifiedReplay Counterexample, got {out_same:?}"
        );

        // Approve requires can_approve == true while Transfer requires can_approve == false.
        let pol_flip = r#"
            permit(principal is R6::User, action == R6::Action::"Approve", resource is R6::Account)
            when { principal.can_approve == true };
            permit(principal is R6::User, action == R6::Action::"Transfer", resource is R6::Account)
            when {
                principal.can_approve == false
                && temporal {
                    formerly within 1h R6::Action::"Approve"::request{
                        callerPrincipal: principal,
                        callerResource: resource
                    }
                }
            };
        "#;
        let b_flip = compile_with(pol_flip, schema_src, events_src, &cfg);
        let out_flip =
            solve_flow_perimeter_query(&b_flip, find_env(&b_flip, "Transfer"), &spec, &cfg)
                .await
                .expect("r6 flipped entity store query");
        assert!(
            matches!(
                &out_flip,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "can_approve flipped across Approve and Transfer must yield VerifiedReplay Counterexample, got {out_flip:?}"
        );
    }

    #[tokio::test]
    async fn r2d_item5_aliasing_weight_pin_and_leaves_depend_on_call() {
        let cfg = AnalysisConfig::default();
        let alias_schema = r#"
            namespace R5a {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let alias_events = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                pin amount: Long = context.input.amount,
            }
            event <A>::response {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let zero_alias_src = r#"
            permit(principal, action == R5a::Action::"Call", resource)
            when { context.input.amount <= 0 };
        "#;
        let b_zero = compile_with(zero_alias_src, alias_schema, alias_events, &cfg);
        let call_env = find_env(&b_zero, "Call");
        let uni = EventUniverse::build_with_extra_fields(
            &[&b_zero],
            call_env.env(),
            &[vec!["amount".into()]],
        );
        let wf = vec!["amount".to_string()];
        assert_eq!(
            shared_current_decision_weight_context_target(&uni, &wf),
            Some(&["input".to_string(), "amount".to_string()][..])
        );
        assert!(all_current_decision_sigs_pin_weight(&uni, &wf));
        let out_zero = solve_quota_race_query(
            &b_zero,
            call_env,
            &QuotaRaceQuerySpec {
                completion_action: "R5a::Action::\"Call\"::response".into(),
                intended_limit: 0,
                window_secs: 3600,
                weight_field: Some(wf.clone()),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("r5a zero aliasing pin query");
        assert!(
            matches!(out_zero, CheckOutcome::Proved { .. }),
            "aliasing pin `pin amount = context.input.amount` at intended_limit == 0 must be Proved, got {out_zero:?}"
        );

        let pos_alias_src = r#"
            permit(principal, action == R5a::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((R5a::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_pos = compile_with(pos_alias_src, alias_schema, alias_events, &cfg);
        let out_pos = solve_quota_race_query(
            &b_pos,
            find_env(&b_pos, "Call"),
            &QuotaRaceQuerySpec {
                completion_action: "R5a::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(wf),
                isolation_keys: vec![vec!["callerPrincipal".into()], vec!["amount".into()]],
            },
            &cfg,
        )
        .await
        .expect("r5a weighted aliasing pin query");
        assert!(
            matches!(out_pos, CheckOutcome::Proved { .. }),
            "aliasing pin positive-guarded weighted sum <= 100 must be Proved, got {out_pos:?}"
        );

        // `leaves_depend_on_call` checks for pure-tp(t), negated predicate, and positive non-call predicate.
        let dep_schema = r#"
            namespace R5t {
                entity Agent;
                entity Tool;
                action "Call" appliesTo { principal: [Agent], resource: [Tool] };
                action "Other" appliesTo { principal: [Agent], resource: [Tool] };
            }
        "#;
        let dep_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pure_tp_src = r#"
            permit(principal, action == R5t::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (0 == 0 && tp(t))
                    )) == 1
                }
                || temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (0 == 0 && tp(t))
                    )) == 12
                }
            };
        "#;
        let neg_pred_src = r#"
            permit(principal, action == R5t::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (!(R5t::Action::"Other"::response{}) && tp(t))
                    )) == 1
                }
                || temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (!(R5t::Action::"Other"::response{}) && tp(t))
                    )) == 12
                }
            };
        "#;
        let resp_only_src = r#"
            permit(principal, action == R5t::Action::"Call", resource)
            when {
                temporal {
                    (count for (t: Timepoint). where (
                        formerly within 1h (R5t::Action::"Call"::response{} && tp(t))
                    )) <= 11
                }
            };
        "#;
        let mut small_cfg = cfg.clone();
        small_cfg.replay_budget.max_replay_events = 5;
        let b_tp = compile_with(pure_tp_src, dep_schema, dep_events, &small_cfg);
        let u_tp =
            EventUniverse::build_with_extra_fields(&[&b_tp], find_env(&b_tp, "Call").env(), &[]);
        assert!(
            leaves_depend_on_call(b_tp.executable_leaves(), &u_tp),
            "pure tp(t) count must conservatively mark leaves_depend_on_call = true"
        );
        let b_neg = compile_with(neg_pred_src, dep_schema, dep_events, &small_cfg);
        let u_neg =
            EventUniverse::build_with_extra_fields(&[&b_neg], find_env(&b_neg, "Call").env(), &[]);
        assert!(
            leaves_depend_on_call(b_neg.executable_leaves(), &u_neg),
            "negated predicate count must conservatively mark leaves_depend_on_call = true"
        );
        let b_resp = compile_with(resp_only_src, dep_schema, dep_events, &small_cfg);
        let u_resp = EventUniverse::build_with_extra_fields(
            &[&b_resp],
            find_env(&b_resp, "Call").env(),
            &[],
        );
        assert!(
            !leaves_depend_on_call(b_resp.executable_leaves(), &u_resp),
            "positive non-call Call::response count should keep leaves_depend_on_call = false"
        );

        let dep_spec = QuotaRaceQuerySpec {
            completion_action: "R5t::Action::\"Call\"::response".into(),
            intended_limit: 11,
            window_secs: 3600,
            weight_field: None,
            isolation_keys: vec![vec!["callerPrincipal".into()]],
        };
        let out_tp = solve_quota_race_query(&b_tp, find_env(&b_tp, "Call"), &dep_spec, &small_cfg)
            .await
            .expect("r5t pure tp over-budget query");
        assert!(
            matches!(out_tp, CheckOutcome::Unknown { .. }),
            "over-budget pure-tp(t) non-monotone policy must return Unknown (not SymbolicSat), got {out_tp:?}"
        );
        let out_neg =
            solve_quota_race_query(&b_neg, find_env(&b_neg, "Call"), &dep_spec, &small_cfg)
                .await
                .expect("r5t negated pred over-budget query");
        assert!(
            matches!(out_neg, CheckOutcome::Unknown { .. }),
            "over-budget negated-predicate non-monotone policy must return Unknown (not SymbolicSat), got {out_neg:?}"
        );
    }

    #[tokio::test]
    async fn r2d_item7_trusted_orgs_entity_attr_approval_only_type_and_eid_escaping() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace R7 {
                entity Org;
                entity SecurityApprover in [Org] = { org: Org, opt_org?: Org };
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [SecurityApprover], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal is R7::SecurityApprover, action == R7::Action::"Approve", resource is R7::Account)
            when { principal.org == R7::Org::"acme" };
            permit(principal is R7::Agent, action == R7::Action::"Transfer", resource is R7::Account)
            when {
                temporal {
                    formerly within 1h R7::Action::"Approve"::response{
                        callerResource: resource
                    }
                }
            };
        "#;
        let bundle = compile_with(pol_src, schema_src, events_src, &cfg);
        let transfer_env = find_env(&bundle, "Transfer");
        let universe = EventUniverse::build_with_extra_fields(
            &[&bundle],
            transfer_env.env(),
            &[
                vec!["callerPrincipal".into()],
                vec!["callerResource".into()],
            ],
        );
        let ap_sig = universe
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && !s.is_decision)
            .expect("Approve response sig")
            .id;
        let plan = build_cedar_anchor_plan(
            &bundle,
            transfer_env,
            &BTreeSet::new(),
            &BTreeSet::new(),
            false,
        );
        let sink_idx = CedarScriptIndex::default();
        let mut ap_idx = CedarScriptIndex::default();
        ap_idx
            .entity_sort_by_name
            .insert("R7::SecurityApprover".into(), "E0".into());
        ap_idx.entity_types_by_sort.insert(
            "E0".into(),
            crate::sexpr::EntityTypeDeclInfo {
                cedar_type: "R7::SecurityApprover".into(),
                smt_sort: "E0".into(),
                enum_members: None,
            },
        );
        ap_idx
            .entity_sort_by_name
            .insert("R7::Org".into(), "E1".into());
        ap_idx.entity_types_by_sort.insert(
            "E1".into(),
            crate::sexpr::EntityTypeDeclInfo {
                cedar_type: "R7::Org".into(),
                smt_sort: "E1".into(),
                enum_members: None,
            },
        );
        ap_idx.record_types_by_sort.insert(
            "R0".into(),
            crate::sexpr::RecordTypeDeclInfo {
                smt_sort: "R0".into(),
                fields: vec![
                    ("org".into(), "E1".into()),
                    ("opt_org".into(), "(Option E1)".into()),
                ],
            },
        );
        ap_idx.uufs_by_id.insert(
            "attrs[R7::SecurityApprover]".into(),
            crate::sexpr::UufDeclInfo {
                cedar_id: "attrs[R7::SecurityApprover]".into(),
                smt_name: "f0".into(),
                arg_sort: "E0".into(),
                ret_sort: "R0".into(),
            },
        );

        let mut em_missing = SmtEmitter::new(0);
        let bridge_m = CedarBridge::build(&plan, &sink_idx, &mut em_missing);
        let slot_m = declare_event_slot(
            &mut em_missing,
            &universe,
            "r7_m",
            Some(&[ap_sig]),
            false,
            &bridge_m,
            cfg.mirror,
            "true",
        );
        let missing_res = slot_caller_principal_in_trusted_orgs(
            &slot_m,
            &universe.signatures[ap_sig],
            &["R7::Org::\"acme\"".to_string()],
            Some("org"),
            &[&sink_idx],
            None,
            &mut em_missing,
        );
        assert_eq!(missing_res, "false");
        assert!(
            !em_missing.unsupported_reasons.is_empty(),
            "missing approval-only entity type must call note_unsupported"
        );

        let mut em_ok = SmtEmitter::new(1);
        let bridge_ok = CedarBridge::build(&plan, &sink_idx, &mut em_ok);
        let slot_ok = declare_event_slot(
            &mut em_ok,
            &universe,
            "r7_ok",
            Some(&[ap_sig]),
            false,
            &bridge_ok,
            cfg.mirror,
            "true",
        );
        let req_expr = slot_caller_principal_in_trusted_orgs(
            &slot_ok,
            &universe.signatures[ap_sig],
            &["R7::Org::\"acme\"".to_string()],
            Some("org"),
            &[&sink_idx, &ap_idx],
            None,
            &mut em_ok,
        );
        assert!(
            req_expr.contains("(E1 \"acme\")") && req_expr.contains("R0_a0"),
            "expected entity-typed org equality in SMT expr, got {req_expr}"
        );
        let opt_expr = slot_caller_principal_in_trusted_orgs(
            &slot_ok,
            &universe.signatures[ap_sig],
            &["R7::Org::\"acme\"".to_string()],
            Some("opt_org"),
            &[&sink_idx, &ap_idx],
            None,
            &mut em_ok,
        );
        assert!(
            opt_expr.contains("(some (E1 \"acme\"))") && opt_expr.contains("R0_a1"),
            "expected optional entity-typed org equality in SMT expr, got {opt_expr}"
        );
        assert!(
            em_ok.unsupported_reasons.is_empty(),
            "resolved approval-only entity type should have no unsupported reasons: {:?}",
            em_ok.unsupported_reasons
        );

        // End-to-end non-decision approval with approval-only principal type absent from sink index -> Unknown.
        let out_unk = solve_flow_perimeter_query(
            &bundle,
            transfer_env,
            &FlowQuerySpec {
                untrusted_sources: Vec::new(),
                trusted_approvals: vec!["R7::Action::\"Approve\"::response".into()],
                critical_params: Vec::new(),
                approval_lifetime_secs: Some(3600),
                expected_isolation_keys: vec![vec!["callerResource".into()]],
                extra_cedar_terms: Vec::new(),
                approval_trusted_orgs: vec!["R7::Org::\"acme\"".into()],
                approval_trusted_org_attr: Some("org".into()),
            },
            &cfg,
        )
        .await
        .expect("r7 non-decision approval query");
        assert!(
            matches!(out_unk, CheckOutcome::Unknown { .. }),
            "unresolvable approval-only principal type must return Unknown, got {out_unk:?}"
        );

        // Concrete EID escaping for callerPrincipal, parent Org, and entity-typed org attribute.
        let ev_escaped = Event::builder_for(&["R7", "Action"], "Approve", "response")
            .logged_field(
                "callerPrincipal",
                Value::Entity {
                    ty: "R7::SecurityApprover".into(),
                    id: "a\"b\\c".into(),
                },
            )
            .entity_for(
                "R7::SecurityApprover",
                "a\"b\\c",
                [(
                    "org",
                    Value::Entity {
                        ty: "R7::Org".into(),
                        id: "o\"1\\2".into(),
                    },
                )],
            )
            .parents_for("R7::SecurityApprover", "a\"b\\c", [("R7::Org", "p\"x\\y")])
            .build();
        assert!(concrete_principal_in_trusted_orgs(
            &ev_escaped,
            None,
            &[r#"R7::SecurityApprover::"a\"b\\c""#.to_string()],
            None,
        ));
        assert!(concrete_principal_in_trusted_orgs(
            &ev_escaped,
            None,
            &[r#"R7::Org::"p\"x\\y""#.to_string()],
            None,
        ));
        assert!(concrete_principal_in_trusted_orgs(
            &ev_escaped,
            None,
            &[r#"R7::Org::"o\"1\\2""#.to_string()],
            Some("org"),
        ));
        assert!(!concrete_principal_in_trusted_orgs(
            &ev_escaped,
            None,
            &[r#"R7::Org::"other""#.to_string()],
            Some("org"),
        ));
    }

    #[test]
    fn r2d_item9_term_references_temporal_leaf_shared_dag_linear() {
        let synthetic_ctx = Term::Var(TermVar {
            id: SmolStr::new_static("ctx"),
            ty: TermType::Record {
                rty: std::sync::Arc::new(BTreeMap::from([
                    (SmolStr::new_static("policy_0__temporal_0"), TermType::Bool),
                    (SmolStr::new_static("plain_flag"), TermType::Bool),
                ])),
            },
        });
        let plain_get =
            term_factory::record_get(synthetic_ctx.clone(), &SmolStr::new_static("plain_flag"));
        let hoisted_get = term_factory::record_get(
            synthetic_ctx.clone(),
            &SmolStr::new_static("policy_0__temporal_0"),
        );
        let mut dag_plain = plain_get;
        for _ in 0..60 {
            dag_plain = Term::Record(std::sync::Arc::new(BTreeMap::from([
                (SmolStr::new_static("l"), dag_plain.clone()),
                (SmolStr::new_static("r"), dag_plain),
            ])));
        }
        let exact_set = BTreeSet::from(["policy_0__temporal_0"]);
        assert!(!term_references_temporal_leaf(
            &dag_plain,
            &synthetic_ctx,
            Some(&exact_set),
        ));
        let dag_with_leaf = Term::Record(std::sync::Arc::new(BTreeMap::from([
            (SmolStr::new_static("l"), dag_plain),
            (SmolStr::new_static("r"), hoisted_get),
        ])));
        assert!(term_references_temporal_leaf(
            &dag_with_leaf,
            &synthetic_ctx,
            Some(&exact_set),
        ));
    }

    #[tokio::test]
    async fn r3_finding2_and_5_undeclared_caller_resource_and_missing_attrs_uuf_note_unsupported() {
        let cfg = AnalysisConfig::default();
        // Finding 2: undeclared `callerResource` with empty `expected_isolation_keys` must NOT return false Proved.
        let schema_f2 = r#"
            namespace F2 {
                entity User;
                entity Account;
                action "Approve" appliesTo { principal: [User], resource: [Account] };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let events_f2 = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let pol_f2 = r#"
            permit(principal is F2::User, action == F2::Action::"Approve", resource is F2::Account);
            permit(principal is F2::User, action == F2::Action::"Transfer", resource is F2::Account)
            when { temporal { formerly within 1h F2::Action::"Approve"::request{} } };
        "#;
        let b_f2 = compile_with(pol_f2, schema_f2, events_f2, &cfg);
        let spec_f2 = FlowQuerySpec {
            untrusted_sources: Vec::new(),
            trusted_approvals: vec!["F2::Action::\"Approve\"".into()],
            critical_params: Vec::new(),
            approval_lifetime_secs: Some(3600),
            expected_isolation_keys: Vec::new(),
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        let out_f2 = solve_flow_perimeter_query(&b_f2, find_env(&b_f2, "Transfer"), &spec_f2, &cfg)
            .await
            .expect("f2 query");
        assert!(
            !matches!(out_f2, CheckOutcome::Proved { .. }),
            "undeclared callerResource with default resource binding must not return false Proved: {out_f2:?}"
        );

        // Non-decision `Approve::response` omitting `callerResource` (with `pin target = resource`) must also NOT yield false Proved.
        let events_f2_resp = r#"
            event <A>::response {
                pin callerPrincipal: principalType(A) = principal,
                pin target: resourceType(A) = resource,
            }
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let pol_f2_resp = r#"
            permit(principal is F2::User, action == F2::Action::"Transfer", resource is F2::Account)
            when { temporal { formerly within 1h F2::Action::"Approve"::response{} } };
        "#;
        let b_f2_resp = compile_with(pol_f2_resp, schema_f2, events_f2_resp, &cfg);
        let spec_f2_resp = FlowQuerySpec {
            trusted_approvals: vec!["F2::Action::\"Approve\"::response".into()],
            ..spec_f2.clone()
        };
        let out_f2_resp = solve_flow_perimeter_query(
            &b_f2_resp,
            find_env(&b_f2_resp, "Transfer"),
            &spec_f2_resp,
            &cfg,
        )
        .await
        .expect("f2 resp query");
        assert!(
            !matches!(out_f2_resp, CheckOutcome::Proved { .. }),
            "non-decision approval omitting callerResource must not return false Proved: {out_f2_resp:?}"
        );

        // Finding 5: `Approver` entity sort is indexed in `sink_idx` without `attrs[Approver]` UUF -> `note_unsupported`.
        let schema_f5 = r#"
            namespace F5 {
                entity Org enum ["acme"];
                entity Approver = { org: Org };
                entity User;
                entity Account = { designated_approver: Approver };
                action "Approve" appliesTo { principal: [Approver], resource: [Account] };
                action "Transfer" appliesTo { principal: [User], resource: [Account] };
            }
        "#;
        let events_f5 = r#"
            event <A>::notice {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let pol_f5 = r#"
            permit(principal is F5::User, action == F5::Action::"Transfer", resource is F5::Account)
            when {
                temporal {
                    formerly within 1h F5::Action::"Approve"::notice{ callerResource: resource }
                }
            };
        "#;
        let b_f5 = compile_with(pol_f5, schema_f5, events_f5, &cfg);
        let t_env = find_env(&b_f5, "Transfer");
        let univ_f5 = EventUniverse::build_with_extra_fields(
            &[&b_f5],
            t_env.env(),
            &[
                vec!["callerPrincipal".into()],
                vec!["callerResource".into()],
            ],
        );
        let ap_sig = univ_f5
            .signatures
            .iter()
            .find(|s| s.action == "Approve" && s.kind == "notice")
            .expect("Approve::notice")
            .id;
        let plan = build_cedar_anchor_plan(&b_f5, t_env, &BTreeSet::new(), &BTreeSet::new(), false);
        let mut sink_idx = CedarScriptIndex::default();
        sink_idx
            .entity_sort_by_name
            .insert("F5::Approver".into(), "E_approver".into());
        sink_idx.entity_types_by_sort.insert(
            "E_approver".into(),
            crate::sexpr::EntityTypeDeclInfo {
                cedar_type: "F5::Approver".into(),
                smt_sort: "E_approver".into(),
                enum_members: None,
            },
        );
        let mut em = SmtEmitter::new(0);
        let bridge = CedarBridge::build(&plan, &sink_idx, &mut em);
        let slot = declare_event_slot(
            &mut em,
            &univ_f5,
            "f5_slot",
            Some(&[ap_sig]),
            false,
            &bridge,
            cfg.mirror,
            "true",
        );
        let expr = slot_caller_principal_in_trusted_orgs(
            &slot,
            &univ_f5.signatures[ap_sig],
            &["F5::Org::\"acme\"".to_string()],
            Some("org"),
            &[&sink_idx],
            Some(b_f5.augmented_schema().as_ref()),
            &mut em,
        );
        assert_eq!(expr, "false");
        assert!(
            !em.unsupported_reasons.is_empty(),
            "missing attrs[F5::Approver] UUF when schema declares org must call note_unsupported"
        );
    }
}
