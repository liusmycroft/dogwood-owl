use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use cedar_policy::{Effect, EntityUid};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_factory;
use cedar_policy_symcc::term_type::TermType;
use dogwood_language::{Authorizer, Event, EventPin, EventPinRoot, Value};
use smol_str::SmolStr;

use crate::bundle::{
    CompiledDogwoodBundle, CompiledEnvBundle, ExecutableTemporalLeaf, LeafScopeConstraint,
};
use crate::classifier::{BoundCertificate, all_leaves_bipolar, scan_bundle_leaf_polarities};
use crate::config::{AnalysisConfig, ClockDiscipline, EngineMode, Error, MirrorMode, Result};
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
    CedarScriptIndex, SExpr, collect_literal_entities_from_items, encode_smt_string,
    entity_literal_smt, index_cedar_items_with_schema, parse_single_sexpr, rename_cedar_block,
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
    add_root_value_queries, collect_pin_context_paths, env_provider_tier, render_items,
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

    // 识别存在 permit 规则（含显式瞄准该动作但条件折叠为 false 的规则）的决策类审批/委托动作
    // （无 permit 规则的审计/清洗流仅要求合规入库）。收集全部匹配的 `RequestEnv` 而非仅保留首个；
    // 若任一环境决策依赖时序叶，则保守标记 `approval_has_temporal_decision`。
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

fn policy_targets_approval_env(
    schema: &cedar_policy_core::validator::ValidatorSchema,
    policy: &cedar_policy::Policy,
    env_b: &CompiledEnvBundle,
) -> bool {
    use cedar_policy_core::ast::ActionConstraint;
    let core: &cedar_policy_core::ast::Policy = policy.as_ref();
    let a_uid = env_b.env().action().as_ref();
    match core.action_constraint() {
        ActionConstraint::Any => false,
        ActionConstraint::Eq(u) => u.as_ref() == a_uid,
        ActionConstraint::In(uids) => uids.iter().any(|u| {
            u.as_ref() == a_uid
                || schema
                    .get_action_id(u.as_ref())
                    .is_some_and(|act| act.descendants().any(|d| d == a_uid))
        }),
    }
}

fn find_approval_permit_envs<'a>(
    bundle: &'a CompiledDogwoodBundle,
    sig: &EventSigInfo,
) -> (bool, Vec<&'a CompiledEnvBundle>) {
    if !sig.is_decision {
        return (false, Vec::new());
    }
    let schema = bundle.augmented_schema().as_ref();
    let mut requires_allow = false;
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
            requires_allow = true;
            matched.push(env_b);
        } else if bundle
            .lowered()
            .as_cedar()
            .policies()
            .any(|p| p.effect() == Effect::Permit && policy_targets_approval_env(schema, p, env_b))
        {
            requires_allow = true;
        }
    }
    (requires_allow, matched)
}

fn term_references_temporal_leaf(term: &Term, ctx_term: &Term) -> bool {
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term && attr.starts_with("__temporal_") => true,
        Term::App { args, .. } => args
            .iter()
            .any(|a| term_references_temporal_leaf(a, ctx_term)),
        Term::Some(inner) => term_references_temporal_leaf(inner, ctx_term),
        Term::Set { elts, .. } => elts
            .iter()
            .any(|e| term_references_temporal_leaf(e, ctx_term)),
        Term::Record(rec) => rec
            .values()
            .any(|v| term_references_temporal_leaf(v, ctx_term)),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => false,
    }
}

#[allow(clippy::too_many_arguments)]
async fn capture_slot_approval_blocks<'a>(
    bundle: &'a CompiledDogwoodBundle,
    universe: &EventUniverse,
    approval_permit_envs: &BTreeMap<usize, Vec<&'a CompiledEnvBundle>>,
    approval_has_temporal: bool,
    num_check_slots: usize,
    base_prefix: &str,
    base_builtins: &BTreeSet<String>,
    base_literals: &BTreeSet<(String, String)>,
    config: &AnalysisConfig,
) -> Result<(
    Option<CompiledBaseScript>,
    Vec<SlotApprovalBlocks<'a>>,
    BTreeSet<(String, String)>,
)> {
    let mut combined = base_prefix.to_string();
    let mut builtins = base_builtins.clone();
    let mut all_literals = base_literals.clone();
    let mut per_slot: Vec<SlotApprovalBlocks<'a>> =
        (0..num_check_slots).map(|_| BTreeMap::new()).collect();
    if approval_permit_envs.is_empty() || approval_has_temporal {
        return Ok((None, per_slot, all_literals));
    }
    let schema = bundle.augmented_schema().as_ref();
    let extra_ctx = collect_pin_context_paths(universe);
    let mut appended_any = false;
    for (slot_pos, slot_map) in per_slot.iter_mut().enumerate() {
        for (&sig_id, ap_envs) in approval_permit_envs {
            let mut env_blocks = Vec::with_capacity(ap_envs.len());
            for (env_idx, &ap_env) in ap_envs.iter().enumerate() {
                let dec_term = ap_env.decision_term(config.decision_mode);
                if *dec_term == Term::from(false) {
                    env_blocks.push(CapturedApprovalEnvBlock::ShortCircuitedUnsat);
                    continue;
                }
                let mut plan =
                    build_cedar_anchor_plan(bundle, ap_env, &extra_ctx, &BTreeSet::new(), true);
                let dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}apdec_{slot_pos}_{sig_id}_{env_idx}");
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
                if cap.short_circuited_unsat {
                    env_blocks.push(CapturedApprovalEnvBlock::ShortCircuitedUnsat);
                    continue;
                }
                let prefix = format!("ap{slot_pos}_{sig_id}_{env_idx}_");
                let items = rename_cedar_block(&cap.items, &prefix, &mut builtins);
                let idx = index_cedar_items_with_schema(&items, schema);
                let lits = collect_literal_entities_from_items(&items, &idx);
                all_literals.extend(lits.iter().cloned());
                let rendered = render_items(&items);
                if !rendered.is_empty() {
                    combined.push_str(&rendered);
                    appended_any = true;
                }
                env_blocks.push(CapturedApprovalEnvBlock::Captured(Box::new(
                    CapturedApprovalCedarBlock {
                        env_bundle: ap_env,
                        plan,
                        index: idx,
                        dec_id,
                    },
                )));
            }
            slot_map.insert(sig_id, env_blocks);
        }
    }
    let compiled = if appended_any {
        Some(CompiledBaseScript::compile(&combined)?)
    } else {
        None
    };
    Ok((compiled, per_slot, all_literals))
}

fn slot_entity_matches_type(slot_val: &SymVal, expected_ty: &str) -> String {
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

#[allow(clippy::too_many_arguments)]
fn bridge_approval_blocks_for_slot(
    bundle: &CompiledDogwoodBundle,
    cur_env: &CompiledEnvBundle,
    cur_plan: &CedarAnchorPlan,
    cur_index: &CedarScriptIndex,
    cur_bridge: &CedarBridge,
    slot: &SymEventSlot,
    slot_blocks: &SlotApprovalBlocks<'_>,
    all_literals: &BTreeSet<(String, String)>,
    config: &AnalysisConfig,
    em: &mut SmtEmitter,
) -> BTreeMap<usize, String> {
    let mut dec_by_sig = BTreeMap::new();
    let slot_p = slot.field_val(&["callerPrincipal".to_string()]);
    let slot_r = slot.field_val(&["callerResource".to_string()]);
    for (&sig_id, env_blocks) in slot_blocks {
        let match_sig = slot.matches_sig(sig_id);
        let mut dec_branches: Vec<String> = Vec::with_capacity(env_blocks.len());
        for entry in env_blocks {
            let CapturedApprovalEnvBlock::Captured(blk) = entry else {
                continue;
            };
            let Some((dec_smt, _)) = blk.index.var_smt(&blk.dec_id) else {
                em.note_unsupported(format!("审批签名 {sig_id} 缺少决策锚 `{}`", blk.dec_id));
                continue;
            };
            add_root_value_queries(&blk.plan, &blk.index, all_literals, em);
            let ap_bridge = CedarBridge::build(&blk.plan, &blk.index, em);
            emit_shared_entity_store_bridge(
                cur_env,
                cur_plan,
                cur_index,
                cur_bridge,
                blk.env_bundle,
                &blk.plan,
                &blk.index,
                &ap_bridge,
                all_literals,
                em,
            );
            let p_ty_match = slot_entity_matches_type(&slot_p, &blk.plan.principal_ty);
            let r_ty_match = slot_entity_matches_type(&slot_r, &blk.plan.resource_ty);
            let bridge_guard = smt_and_many(&[&match_sig, &p_ty_match, &r_ty_match]);
            if bridge_guard != "false" {
                let mut eqs = vec![
                    sym_dom_eq(&ap_bridge.principal, &slot_p),
                    sym_dom_eq(&ap_bridge.resource, &slot_r),
                ];
                for path in blk.plan.context_paths.keys() {
                    if slot.fields.contains_key(path) {
                        eqs.push(sym_opt_dom_eq(
                            Some(&ap_bridge.resolve_context_path(path)),
                            Some(&slot.field_val(path)),
                        ));
                    }
                }
                let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
                em.assert(format!("(=> {bridge_guard} {})", smt_and_many(&refs)));
            }
            let ap_prov =
                emit_provider_constraints(&[(bundle, &ap_bridge, &blk.index)], None, config, em);
            let mut branch_conds = vec![p_ty_match, r_ty_match, dec_smt.to_string()];
            for b in &ap_prov {
                if !b.out_is_optional
                    && let Some(err) = &b.out_err_smt
                    && err != "false"
                {
                    branch_conds.push(format!("(not {err})"));
                }
            }
            let brefs: Vec<&str> = branch_conds.iter().map(String::as_str).collect();
            dec_branches.push(smt_and_many(&brefs));
        }
        let drefs: Vec<&str> = dec_branches.iter().map(String::as_str).collect();
        let dec_raw = smt_or_many(&drefs);
        let dec_expr = em.define_fun(&format!("ap_allow_{sig_id}"), "Bool", &dec_raw);
        dec_by_sig.insert(sig_id, dec_expr);
    }
    dec_by_sig
}

fn smt_slot_entity_expr(ety: &str, id_smt: &str, index: &CedarScriptIndex) -> Option<String> {
    let sort = index.entity_sort_by_name.get(ety)?;
    let info = index.entity_types_by_sort.get(sort)?;
    if let Some(members) = &info.enum_members {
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

fn slot_caller_principal_in_trusted_orgs(
    slot: &SymEventSlot,
    sig: &EventSigInfo,
    trusted_orgs: &[String],
    trusted_org_attr: Option<&str>,
    index: &CedarScriptIndex,
) -> String {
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
        let mut org_branches = Vec::new();
        let ent_expr = smt_slot_entity_expr(ety, id_smt, index);
        for org in trusted_orgs {
            if let Ok(uid) = EntityUid::from_str(org) {
                let org_ety = uid.type_name().to_string();
                let org_eid = uid.id().unescaped().to_string();
                if *ety == org_ety {
                    org_branches.push(format!("(= {id_smt} \"{}\")", encode_smt_string(&org_eid)));
                }
                let anc_key = format!("ancs[{ety}, {org_ety}]");
                if let (Some(uuf), Some(ent_e), Some(org_lit)) = (
                    index.uufs_by_id.get(&anc_key),
                    ent_expr.as_deref(),
                    entity_literal_smt(&org_ety, &org_eid, index),
                ) {
                    org_branches.push(format!("(set.member {org_lit} ({} {ent_e}))", uuf.smt_name));
                }
            }
            let attrs_key = format!("attrs[{ety}]");
            if let (Some(uuf), Some(ent_e)) =
                (index.uufs_by_id.get(&attrs_key), ent_expr.as_deref())
                && let Some(rec_info) = index.record_types_by_sort.get(&uuf.ret_sort)
            {
                let attrs_app = format!("({} {ent_e})", uuf.smt_name);
                for cand in &attr_candidates {
                    if let Some((fidx, (_, fsort))) = rec_info
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, (fname, _))| fname == cand)
                    {
                        let acc = format!("({}_a{fidx} {attrs_app})", uuf.ret_sort);
                        if fsort == "String" {
                            org_branches.push(format!("(= {acc} \"{}\")", encode_smt_string(org)));
                        } else if fsort == "(Option String)" {
                            org_branches
                                .push(format!("(= {acc} (some \"{}\"))", encode_smt_string(org)));
                        }
                    }
                }
            }
        }
        if !org_branches.is_empty() {
            let orefs: Vec<&str> = org_branches.iter().map(String::as_str).collect();
            let om = smt_or_many(&orefs);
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
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, Vec<&CompiledEnvBundle>>,
    approval_has_temporal: bool,
    ap_dec_by_sig: &BTreeMap<usize, String>,
    spec: &FlowQuerySpec,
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
            }
        }
        if !spec.approval_trusted_orgs.is_empty() {
            conds.push(slot_caller_principal_in_trusted_orgs(
                slot,
                sig,
                &spec.approval_trusted_orgs,
                spec.approval_trusted_org_attr.as_deref(),
                index,
            ));
        }
        if approval_permit_envs.contains_key(&sig_id) {
            if let Some(dec_smt) = ap_dec_by_sig.get(&sig_id) {
                conds.push(dec_smt.clone());
            } else if !approval_has_temporal {
                conds.push("false".to_string());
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

fn decode_slot_entity_type(
    slot: &SymEventSlot,
    field: &str,
    extracted: &BTreeMap<String, String>,
) -> Option<String> {
    let fv = slot.fields.get(&vec![field.to_string()])?;
    let pres = extracted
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

fn merge_approval_decoded_entities(
    cedar: &mut DecodedCedarState,
    raw_model: &str,
    extracted: &BTreeMap<String, String>,
    checked_slots: &[(&SymEventSlot, bool)],
    ap_blocks: &[SlotApprovalBlocks<'_>],
    all_literals: &BTreeSet<(String, String)>,
    bundle: &CompiledDogwoodBundle,
) {
    for (&(slot, is_active), slot_map) in checked_slots.iter().zip(ap_blocks.iter()) {
        if !is_active {
            continue;
        }
        let sig_id = decode_slot_sig_id(slot, extracted);
        let Some(env_blocks) = slot_map.get(&sig_id) else {
            continue;
        };
        let slot_p_ty = decode_slot_entity_type(slot, "callerPrincipal", extracted);
        let slot_r_ty = decode_slot_entity_type(slot, "callerResource", extracted);
        for entry in env_blocks {
            let CapturedApprovalEnvBlock::Captured(blk) = entry else {
                continue;
            };
            if slot_p_ty.as_deref() != Some(blk.plan.principal_ty.as_str())
                || slot_r_ty.as_deref() != Some(blk.plan.resource_ty.as_str())
            {
                continue;
            }
            if let Ok(ap_cedar) = decode_cedar_state(
                raw_model,
                extracted,
                &blk.plan,
                &blk.index,
                all_literals,
                bundle,
                blk.env_bundle,
            ) {
                for (k, v) in ap_cedar.entities {
                    cedar.entities.entry(k).or_insert(v);
                }
            }
        }
    }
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

    for &num_slots in stages {
        let (compiled_override, ap_blocks, all_literals) = capture_slot_approval_blocks(
            bundle,
            universe,
            approval_permit_envs,
            approval_has_temporal,
            num_slots,
            cedar_prefix,
            base_builtins,
            literal_entities,
            config,
        )
        .await?;
        let active_base = compiled_override.as_ref().unwrap_or(base_compiled);
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(plan, index, &all_literals, &mut em);
        let bridge = CedarBridge::build(plan, index, &mut em);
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
        for (slot_idx, sv) in meta.slots.iter().enumerate() {
            let ap_decs = bridge_approval_blocks_for_slot(
                bundle,
                env_bundle,
                plan,
                index,
                &bridge,
                &sv.event_slot,
                &ap_blocks[slot_idx],
                &all_literals,
                config,
                &mut em,
            );
            let o_l = side_event_ok(&sv.event_slot, 0, universe, config.mirror, None, &mut em);
            let in_life =
                tier2_bucket_in_life(&sv.bucket_var, &meta.buckets, spec.approval_lifetime_secs);
            let bound = slot_is_bound_approval(
                &sv.event_slot,
                &meta.current_slot,
                &bridge,
                universe,
                index,
                approval_sigs,
                approval_permit_envs,
                approval_has_temporal,
                &ap_decs,
                spec,
            );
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
                let mut cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    plan,
                    index,
                    &all_literals,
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
                merge_approval_decoded_entities(
                    &mut cedar,
                    raw_model,
                    &map,
                    &checked_slots,
                    &ap_blocks,
                    &all_literals,
                    bundle,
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
                        if !provider_tier_allows_symbolic_sat(provider_tier) {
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
                    MaterializedTrace::Events(events) => {
                        return replay_and_verify_flow(
                            bundle,
                            env_bundle,
                            &replay_query,
                            provider_tier,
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

    for &num_slots in stages {
        let total_slots = 1 + 2 * num_slots;
        let (compiled_override, ap_blocks, all_literals) = capture_slot_approval_blocks(
            bundle,
            universe,
            approval_permit_envs,
            approval_has_temporal,
            num_slots,
            cedar_prefix,
            base_builtins,
            literal_entities,
            config,
        )
        .await?;
        let active_base = compiled_override.as_ref().unwrap_or(base_compiled);
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(plan, index, &all_literals, &mut em);
        let bridge = CedarBridge::build(plan, index, &mut em);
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
        for (post_idx, post_sv) in meta.slots[(1 + num_slots)..total_slots].iter().enumerate() {
            if config.clock != ClockDiscipline::Arrival {
                em.assert(format!(
                    "(=> (> {} 0) (<= {} {}))",
                    post_sv.mult_var, post_sv.bucket_var, src_sv.bucket_var
                ));
            }
            let ap_decs = bridge_approval_blocks_for_slot(
                bundle,
                env_bundle,
                plan,
                index,
                &bridge,
                &post_sv.event_slot,
                &ap_blocks[post_idx],
                &all_literals,
                config,
                &mut em,
            );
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
                approval_sigs,
                approval_permit_envs,
                approval_has_temporal,
                &ap_decs,
                spec,
            );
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
                let mut cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    plan,
                    index,
                    &all_literals,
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
                merge_approval_decoded_entities(
                    &mut cedar,
                    raw_model,
                    &map,
                    &checked_slots,
                    &ap_blocks,
                    &all_literals,
                    bundle,
                );
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_tainted_or_budget(
                    &meta, num_slots, &map, &cedar, universe, vs, config,
                )? {
                    MaterializedTrace::OverBudget {
                        required_len,
                        witness,
                    } => {
                        if !provider_tier_allows_symbolic_sat(provider_tier) {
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
                    MaterializedTrace::Events(events) => {
                        return replay_and_verify_flow(
                            bundle,
                            env_bundle,
                            &replay_query,
                            provider_tier,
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
                let ts = rep_ts(meta.buckets[b_idx]);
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
    for k in k_stages {
        let (compiled_override, ap_blocks, all_literals) = capture_slot_approval_blocks(
            bundle,
            universe,
            approval_permit_envs,
            approval_has_temporal,
            k,
            cedar_prefix,
            base_builtins,
            literal_entities,
            config,
        )
        .await?;
        let active_base = compiled_override.as_ref().unwrap_or(base_compiled);
        proxy.reset_frame_state();
        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        add_root_value_queries(plan, index, &all_literals, &mut em);
        let bridge = CedarBridge::build(plan, index, &mut em);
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
        emit_flow_tier3_violation_assert(
            bundle,
            env_bundle,
            plan,
            index,
            &meta,
            &bridge,
            universe,
            source_sigs,
            approval_sigs,
            approval_permit_envs,
            approval_has_temporal,
            &ap_blocks,
            &all_literals,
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
                let mut cedar = decode_cedar_state(
                    raw_model,
                    &map,
                    plan,
                    index,
                    &all_literals,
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
                merge_approval_decoded_entities(
                    &mut cedar,
                    raw_model,
                    &map,
                    &checked_slots,
                    &ap_blocks,
                    &all_literals,
                    bundle,
                );
                let vs = bundle.augmented_schema().as_ref();
                let events =
                    materialize_tier3_trace(&meta, &map, &cedar, universe, vs, config.mirror)?;
                return replay_and_verify_flow(
                    bundle,
                    env_bundle,
                    &replay_query,
                    provider_tier,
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

#[allow(clippy::too_many_arguments)]
fn emit_flow_tier3_violation_assert(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    plan: &CedarAnchorPlan,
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
) {
    let n = meta.slots.len() - 1;
    let cur = &meta.slots[n];
    let mut o_flags = Vec::with_capacity(n);
    let mut approved_flags = Vec::with_capacity(n);
    for (j, s) in meta.slots.iter().enumerate().take(n) {
        let ap_decs = bridge_approval_blocks_for_slot(
            bundle,
            env_bundle,
            plan,
            index,
            bridge,
            &s.event_slot,
            &ap_blocks[j],
            all_literals,
            config,
            em,
        );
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
            approval_sigs,
            approval_permit_envs,
            approval_has_temporal,
            &ap_decs,
            spec,
        );
        let is_ap = smt_and_many(&[&active_ok, &in_life, &bound]);
        approved_flags.push(em.define_fun(&format!("fl_ap_{j}"), "Bool", &is_ap));
    }

    if spec.untrusted_sources.is_empty() {
        for ap in &approved_flags {
            em.assert(format!("(not {ap})"));
        }
        return;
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
}

#[allow(clippy::too_many_arguments)]
fn replay_and_verify_flow(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    query: &CustomEnvQuery,
    provider_tier: ProviderModelTier,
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
        Ok(witness) => Ok(CheckOutcome::Counterexample { witness }),
        Err(Error::ReplayMismatch { detail, .. })
            if provider_tier == ProviderModelTier::UninterpretedCongruence =>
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

fn uid_entity_type(uid_str: &str) -> Option<&str> {
    uid_str.rsplit_once("::").map(|(ty, _)| ty)
}

fn concrete_principal_in_trusted_orgs(
    ev: &Event,
    cur: &Event,
    trusted_orgs: &[String],
    trusted_org_attr: Option<&str>,
) -> bool {
    let principal_uid =
        ev.principal().or_else(
            || match event_logged_field(ev, &["callerPrincipal".to_string()]) {
                Some(Value::Entity { ty, id }) => Some(format!("{ty}::\"{id}\"")),
                _ => None,
            },
        );
    let Some(p_uid) = principal_uid else {
        return false;
    };
    if trusted_orgs.iter().any(|org| org == &p_uid) {
        return true;
    }
    // 遍历实体父级图（同时检查 ev 与 cur 携带的共享实体存储）。
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = vec![p_uid.clone()];
    while let Some(node) = stack.pop() {
        if !visited.insert(node.clone()) {
            continue;
        }
        if trusted_orgs.iter().any(|org| org == &node) {
            return true;
        }
        for holder in [ev, cur] {
            for parent in holder.entity_parents(&node) {
                if let Value::Entity { ty, id } = parent {
                    stack.push(format!("{ty}::\"{id}\""));
                }
            }
        }
    }
    let attr_candidates: Vec<&str> = match trusted_org_attr {
        Some(a) => vec![a],
        None => vec!["org", "organization", "tenant"],
    };
    for holder in [ev, cur] {
        for (k, v) in holder.entity_attributes(&p_uid) {
            if !attr_candidates.contains(&k) {
                continue;
            }
            let matched = match v {
                Value::String(s) => trusted_orgs.iter().any(|org| org == s),
                Value::Entity { ty, id } => {
                    let s = format!("{ty}::\"{id}\"");
                    trusted_orgs.iter().any(|org| org == &s)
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
    if concrete_event_requires_allow(ev, universe, approval_permit_envs)
        && step_decisions.get(step).copied().flatten() != Some(DecisionKind::Allow)
    {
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
        if spec.approval_trusted_orgs.is_empty()
            && !events_same_keys(ev, cur, &[vec!["callerPrincipal".to_string()]])
        {
            return false;
        }
        if let (Some(er), Some(cr)) = (ev.resource(), cur.resource())
            && uid_entity_type(&er) == uid_entity_type(&cr)
            && er != cr
        {
            return false;
        }
    }
    if !spec.approval_trusted_orgs.is_empty()
        && !concrete_principal_in_trusted_orgs(
            ev,
            cur,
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
        let q = CustomEnvQuery {
            target_terms: vec![env_bundle.decision_term(config.decision_mode).clone()],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        return crate::verifier::solve_env_custom_query(bundle, env_bundle, &q, config).await;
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
        let Some(prep) =
            prepare_quota_hybrid_blocks(bundle, env_bundle, universe, spec, false, config).await?
        else {
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
            });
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
        let Some(prep) =
            prepare_quota_hybrid_blocks(bundle, env_bundle, universe, spec, want_closed, config)
                .await?
        else {
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
            });
        };
        prep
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

async fn prepare_quota_hybrid_blocks(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    use_closed: bool,
    config: &AnalysisConfig,
) -> Result<Option<PreparedQuotaHybridBlocks>> {
    let mut extra_ctx = collect_pin_context_paths(universe);
    let mut input_mirror_paths: Vec<Vec<String>> = Vec::new();
    for path in universe.tracked_fields.keys() {
        if path.first().map(String::as_str) == Some("input") {
            extra_ctx.insert(path.clone());
            input_mirror_paths.push(path.clone());
        }
    }
    if let Some(wf) = &spec.weight_field {
        extra_ctx.insert(wf.clone());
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
        if cap.short_circuited_unsat {
            return Ok(None);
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

    Ok(Some(PreparedQuotaHybridBlocks {
        use_closed,
        input_mirror_paths,
        plans,
        indices,
        dec_ids,
        literal_entities,
        compiled_base,
        buckets,
    }))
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
    if let Some(wf) = &spec.weight_field
        && universe.tracked_fields.get(wf) != Some(&TemporalSort::Int)
    {
        return Ok(Err(format!("配额权重字段 `{}` 非整数类型", wf.join("."))));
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
    if full_slots_j > MAX_QUOTA_HETERO_PROOF_SLOTS {
        return Ok(Err(format!(
            "异构归纳完备槽界 {full_slots_j} 超出上限 {MAX_QUOTA_HETERO_PROOF_SLOTS}"
        )));
    }

    let mut extra_ctx = collect_pin_context_paths(universe);
    for key in &spec.isolation_keys {
        extra_ctx.insert(key.clone());
    }
    if let Some(wf) = &spec.weight_field {
        extra_ctx.insert(wf.clone());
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
                em.assert(cur_w.pres.clone());
                em.assert(format!("(> {cur_w_smt} 0)"));
                let mut w_terms = Vec::with_capacity(slots.len() + 1);
                w_terms.push(cur_w_smt.clone());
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
                em_a.assert(cur_w.pres.clone());
                em_a.assert(format!("(> {cur_w_smt} 0)"));
                let w_pos = format!("(> {s0_w_smt} 0)");
                let q_match =
                    smt_and_many(&[&s0_ok, &is_call, &in_w, &same_iso, &s0_w.pres, &w_pos]);
                format!(
                    "(or (< {c_s0} 0) (and {q_match} (< {c_s0} {s0_w_smt})) (< {c_cur} {cur_w_smt}))"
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
                em_b.assert(cur_w.pres.clone());
                em_b.assert(format!("(> {cur_w_smt} 0)"));
                cur_w_smt.clone()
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

    let mut bridges = Vec::with_capacity(num_blocks);
    for r in 0..num_blocks {
        bridges.push(CedarBridge::build(
            &prep.plans[r],
            &prep.indices[r],
            &mut em,
        ));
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
        // 混合反例模板中 `build_closed_pair` 复用 `plans[0]` 的非权重上下文，故同步同构输入字段以确保重放一致。
        for path in &prep.input_mirror_paths {
            let Some(fv) = current_slot.fields.get(path) else {
                continue;
            };
            let cv = bridges[0].resolve_context_path(path);
            if !cv.is_statically_absent() && cv.unsupported_reason().is_none() {
                em.assert(sym_opt_dom_eq(Some(&fv.as_sym_val()), Some(&cv)));
            }
        }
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
        for path in &prep.input_mirror_paths {
            let cv = bridges[2].resolve_context_path(path);
            if !cv.is_statically_absent() && cv.unsupported_reason().is_none() {
                let eq = sym_opt_dom_eq(Some(&c_req.field_val(path)), Some(&cv));
                em.assert(format!("(=> {m_pos} {eq})"));
            }
        }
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
            let cedar = decode_cedar_state(
                raw_model,
                &map,
                &prep.plans[0],
                &prep.indices[0],
                &prep.literal_entities,
                bundle,
                env_bundle,
            )?;
            match materialize_and_replay_quota_race(
                bundle,
                &cedar,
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
            let ctx_w = bridge.resolve_context_path(wf);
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
                Some(cedar),
                universe,
                vs,
                config.mirror,
                false,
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
            Some(cedar),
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
        let base_req = if let Some(wf) = &spec.weight_field
            && let Some(wv) = event_logged_field(&base_req, wf).cloned()
            && wf.len() == 2
            && wf[0] == "input"
        {
            let mut inp = match event_request_ctx_field(&base_req, &["input".to_string()]) {
                Some(Value::Object(m)) => m,
                _ => BTreeMap::new(),
            };
            inp.insert(wf[1].clone(), wv);
            base_req
                .into_builder()
                .request_context_field("input", Value::Object(inp))
                .build()
        } else {
            base_req
        };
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
                last_rules = resp
                    .diagnostics()
                    .reason()
                    .map(|r| r.cedar_policy_id.clone())
                    .collect();
                last_errors = errs;
            }
        }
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
    use dogwood_language::{PolicySchema, ServiceSchema, dummy_span};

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
            transfer_env,
            &plan,
            &idx,
            &bridge,
            &slot,
            &slot_blocks,
            &BTreeSet::new(),
            &cfg,
            &mut em,
        );
        assert_eq!(decs.get(&ap_sig).map(String::as_str), Some("false"));
        let mut ap_envs: BTreeMap<usize, Vec<&CompiledEnvBundle>> = BTreeMap::new();
        ap_envs.insert(ap_sig, Vec::new());
        let bound = slot_is_bound_approval(
            &slot,
            &cur_slot,
            &bridge,
            &universe,
            &idx,
            &[ap_sig],
            &ap_envs,
            false,
            &decs,
            &spec,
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
                .expect("s6e guarded weighted query");
        assert!(
            matches!(out_w_guarded, CheckOutcome::Proved { .. }),
            "positive-guarded weighted sum <= 100 must be genuinely Proved: {out_w_guarded:?}"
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
}
