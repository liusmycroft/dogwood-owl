use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use cedar_policy::{Effect, EntityUid};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::term_factory;
use dogwood_language::{Authorizer, Event, Value};
use smol_str::SmolStr;

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle};
use crate::config::{AnalysisConfig, ClockDiscipline, Error, MirrorMode, Result};
use crate::encoder::tier2::{
    Tier2Bucket, Tier2EncodedMeta, Tier2SideCx, Tier2SlotVars, build_age_buckets,
    emit_bucket_capacity_constraints, emit_lia_mul_i64, encode_tier2_flat_multiplicity,
    encode_tier2_flat_multiplicity_with_windows,
};
use crate::encoder::tier3::{Tier3EncodedMeta, encode_tier3_bounded};
use crate::encoder::{
    CedarAnchorPlan, CedarBridge, EventSigInfo, EventUniverse, I64_MAX_STR, I64_MIN_STR,
    SmtEmitter, SymEventSlot, SymPayload, TemporalSort, build_cedar_anchor_plan,
    declare_event_slot, emit_dual_side_cedar_bridge, emit_provider_euf_congruence,
    emit_shared_entity_store_bridge, mirror_eq_expr, same_partition_key, side_event_ok,
    smt_and_many, smt_or_many, sym_dom_eq,
};
use crate::sexpr::{
    CedarScriptIndex, collect_literal_entities_from_items, encode_smt_string, entity_literal_smt,
    index_cedar_items, rename_cedar_block,
};
use crate::solver::{
    Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, JoinedProxySolver, ProxyCheckResult,
    capture_cedar_block,
};
use crate::tier::{
    CheckOutcome, CustomEnvQuery, DecidableFragment, EnvQueryMode, ProofScope, TierLevel,
    classify_bundle,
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
    let provider_tier = env_provider_tier(bundle, env_bundle);
    if expected_keys.is_empty() || bundle.executable_leaves().is_empty() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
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

    let mut extra_ctx = collect_pin_context_paths(&universe);
    for key in expected_keys {
        extra_ctx.insert(key.clone());
    }
    let mut lhs_plan = build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), true);
    let mut rhs_plan = build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), true);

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
    let lhs_index = index_cedar_items(&lhs_items);
    let rhs_index = index_cedar_items(&rhs_items);
    let mut literal_entities = collect_literal_entities_from_items(&lhs_items, &lhs_index);
    literal_entities.extend(collect_literal_entities_from_items(&rhs_items, &rhs_index));

    let combined_prefix = format!("{}{}", render_items(&lhs_items), render_items(&rhs_items));
    let lhs_dec_smt = lhs_index
        .var_smt(&lhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 actual 决策锚".into()))?;
    let rhs_dec_smt = rhs_index
        .var_smt(&rhs_dec_id)
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少 iso 决策锚".into()))?;
    let diff_assert = format!("(not (= {lhs_dec_smt} {rhs_dec_smt}))");

    let cert = classify_bundle(bundle, config)?;
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let outcome = match cert.tier {
        TierLevel::Tier2ExactDecidable
            if cert.fragment == Some(DecidableFragment::FlatMultiplicity) =>
        {
            let stages = cert
                .slot_schedule
                .as_ref()
                .map(|s| s.stages.clone())
                .unwrap_or_else(|| vec![1]);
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
                &combined_prefix,
                &diff_assert,
                expected_keys,
                has_unlogged_key,
                &stages,
                provider_tier,
                config,
            )
            .await?
        }
        _ => {
            let (k, tier_used) = match cert.fragment {
                Some(DecidableFragment::HorizonDensityBounded { complete_k }) => {
                    (complete_k, TierLevel::Tier2ExactDecidable)
                }
                _ => (config.max_history_k, TierLevel::Tier3BoundedK(config.max_history_k)),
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
                &combined_prefix,
                &diff_assert,
                expected_keys,
                has_unlogged_key,
                k,
                tier_used,
                provider_tier,
                config,
            )
            .await?
        }
    };

    proxy.clean_up().await;
    Ok(outcome)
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
    combined_prefix: &str,
    diff_assert: &str,
    expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
    stages: &[usize],
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    for &num_slots in stages {
        let (res, meta) = run_bleed_tier2_stage(
            proxy, bundle, env_bundle, universe, lhs_plan, lhs_index, rhs_plan, rhs_index,
            literal_entities, combined_prefix, diff_assert, expected_keys, num_slots, None, config,
        )
        .await?;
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
                    let (sr, sm) = run_bleed_tier2_stage(
                        proxy, bundle, env_bundle, universe, lhs_plan, lhs_index, rhs_plan,
                        rhs_index, literal_entities, combined_prefix, diff_assert, expected_keys,
                        num_slots, Some(cap), config,
                    )
                    .await?;
                    if let ProxyCheckResult::Sat { extracted_values: sv, .. } = sr {
                        map = values_to_map(&sv);
                        raw_model = proxy.last_raw_model().unwrap_or("").to_string();
                        used_meta = sm;
                    }
                }
                let cedar = decode_cedar_state(
                    &raw_model, &map, lhs_plan, lhs_index, literal_entities, bundle, env_bundle,
                )?;
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_or_budget(
                    &used_meta, &map, &cedar, universe, vs, DeploymentSchedule::ColdStart, config,
                )? {
                    MaterializedTrace::OverBudget { required_len, witness } => {
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config, provider_tier, TierLevel::Tier2ExactDecidable,
                            ),
                            required_len,
                            reason: "跨分区状态泄漏重数模型超过重放预算".into(),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(events) => {
                        return replay_bleed_trace(
                            bundle, &events, expected_keys, has_unlogged_key, provider_tier, config,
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
    combined_prefix: &str,
    diff_assert: &str,
    expected_keys: &[Vec<String>],
    num_slots: usize,
    max_hist_override: Option<u64>,
    config: &AnalysisConfig,
) -> Result<(ProxyCheckResult, Tier2EncodedMeta)> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(lhs_plan, lhs_index, literal_entities, &mut em);
    let lhs_bridge = CedarBridge::build(lhs_plan, lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(rhs_plan, rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        env_bundle, lhs_plan, lhs_index, &lhs_bridge, env_bundle, rhs_plan, rhs_index, &rhs_bridge,
        literal_entities, &mut em,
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
    constrain_current_slot_context_keys(&meta.current_slot, &lhs_bridge, universe, expected_keys, &mut em);
    emit_provider_euf_congruence(
        &[(bundle, &lhs_bridge, lhs_index), (bundle, &rhs_bridge, rhs_index)],
        &mut em,
    );
    if !em.unsupported_reasons.is_empty() {
        return Ok((
            ProxyCheckResult::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            },
            meta,
        ));
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    let res = proxy.execute_raw_frame(combined_prefix, &frame).await?;
    Ok((res, meta))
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
    combined_prefix: &str,
    diff_assert: &str,
    expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
    history_k: usize,
    tier_used: TierLevel,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(lhs_plan, lhs_index, literal_entities, &mut em);
    let lhs_bridge = CedarBridge::build(lhs_plan, lhs_index, &mut em);
    let rhs_bridge = CedarBridge::build(rhs_plan, rhs_index, &mut em);
    emit_dual_side_cedar_bridge(
        env_bundle, lhs_plan, lhs_index, &lhs_bridge, env_bundle, rhs_plan, rhs_index, &rhs_bridge,
        literal_entities, &mut em,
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
    if let Some(last) = meta.slots.last() {
        constrain_current_slot_context_keys(
            &last.event_slot, &lhs_bridge, universe, expected_keys, &mut em,
        );
    }
    emit_provider_euf_congruence(
        &[(bundle, &lhs_bridge, lhs_index), (bundle, &rhs_bridge, rhs_index)],
        &mut em,
    );
    if !em.unsupported_reasons.is_empty() {
        return Ok(CheckOutcome::Unknown {
            reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;
    match proxy.execute_raw_frame(combined_prefix, &frame).await? {
        ProxyCheckResult::Unsat { .. } => Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, tier_used),
        }),
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown { reason }),
        ProxyCheckResult::Sat { extracted_values, .. } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let cedar = decode_cedar_state(
                raw_model, &map, lhs_plan, lhs_index, literal_entities, bundle, env_bundle,
            )?;
            let vs = bundle.augmented_schema().as_ref();
            let events = materialize_tier3_trace(&meta, &map, &cedar, universe, vs, config.mirror)?;
            replay_bleed_trace(
                bundle, &events, expected_keys, has_unlogged_key, provider_tier, config,
            )
        }
    }
}

/// 若期望隔离键在当前决策事件的日志签名与请求上下文中均存在，则约束末端事件日志字段镜像上下文。
fn constrain_current_slot_context_keys(
    cur_slot: &SymEventSlot,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    expected_keys: &[Vec<String>],
    em: &mut SmtEmitter,
) {
    for key in expected_keys {
        let Some(fv) = cur_slot.fields.get(key) else {
            continue;
        };
        let ctx_v = bridge.resolve_context_path(key);
        if ctx_v.is_statically_absent() || ctx_v.unsupported_reason().is_some() {
            continue;
        }
        for &sig_id in &universe.current_decision_sigs {
            let Some(sig) = universe.signatures.get(sig_id) else {
                continue;
            };
            if !sig.fields.contains_key(key) {
                continue;
            }
            let is_sig = cur_slot.matches_sig(sig.id);
            let eq = mirror_eq_expr(&fv.as_sym_val(), &ctx_v, MirrorMode::Strict);
            if is_sig == "true" {
                em.assert(eq);
            } else if is_sig != "false" {
                em.assert(format!("(=> {is_sig} {eq})"));
            }
        }
    }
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
            (Some(va), Some(vb)) if va == vb => {}
            _ => return false,
        }
    }
    true
}

fn replay_bleed_trace(
    bundle: &CompiledDogwoodBundle,
    events: &[Event],
    expected_keys: &[Vec<String>],
    has_unlogged_key: bool,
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
    if !has_unlogged_key {
        for ev in &events[..events.len() - 1] {
            if events_same_keys(ev, cur, expected_keys) {
                iso_events.push(ev.clone());
            }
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
    let run_iso =
        verifier.verify_sides(&[spec_iso], DeploymentSchedule::ColdStart, &iso_events)?;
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

/// 验证 $I_{\rm flow}$ 周界越界：检查是否存在放行迹满足不可信源未经有效绑定审批直达高敏汇。
pub async fn solve_flow_perimeter_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    spec: &FlowQuerySpec,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let provider_tier = env_provider_tier(bundle, env_bundle);
    let mut extra_fields: Vec<Vec<String>> = spec.expected_isolation_keys.clone();
    extra_fields.extend(spec.critical_params.iter().cloned());
    extra_fields.push(vec!["callerPrincipal".to_string()]);
    extra_fields.push(vec!["callerResource".to_string()]);
    let universe = EventUniverse::build_with_extra_fields(&[bundle], env_bundle.env(), &extra_fields);
    if !universe.has_decision_sig() {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier0ZeroHistory),
        });
    }

    let source_sigs: Vec<usize> = universe
        .signatures
        .iter()
        .filter(|s| spec.untrusted_sources.iter().any(|a| sig_matches_action_spec(s, a)))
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
        .filter(|s| spec.trusted_approvals.iter().any(|a| sig_matches_action_spec(s, a)))
        .map(|s| s.id)
        .collect();

    // 识别存在 permit 规则的决策类审批/委托动作（无 permit 规则的审计/清洗流仅要求合规入库）。
    let mut approval_permit_envs: BTreeMap<usize, &CompiledEnvBundle> = BTreeMap::new();
    let mut approval_has_temporal_decision = false;
    for &sig_id in &approval_sigs {
        let sig = &universe.signatures[sig_id];
        if let Some(ap_env) = find_approval_permit_env(bundle, sig) {
            if term_references_temporal_leaf(
                ap_env.decision_term(config.decision_mode),
                &ap_env.symenv().request.context,
            ) {
                approval_has_temporal_decision = true;
            }
            approval_permit_envs.insert(sig_id, ap_env);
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
    let cedar_index = index_cedar_items(&clean_items);
    let mut literal_entities = collect_literal_entities_from_items(&clean_items, &cedar_index);
    for org in &spec.approval_trusted_orgs {
        if let Ok(uid) = EntityUid::from_str(org) {
            literal_entities.insert((uid.type_name().to_string(), uid.id().unescaped().to_string()));
        }
    }
    let cedar_prefix = render_items(&clean_items);

    let cert = classify_bundle(bundle, config)?;
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let supports_flat = matches!(
        cert.tier,
        TierLevel::Tier0ZeroHistory | TierLevel::Tier2ExactDecidable
    ) && (cert.tier == TierLevel::Tier0ZeroHistory
        || cert.fragment == Some(DecidableFragment::FlatMultiplicity));

    let outcome = if supports_flat {
        let stages = cert
            .slot_schedule
            .as_ref()
            .map(|s| s.stages.clone())
            .unwrap_or_else(|| vec![1]);
        if spec.untrusted_sources.is_empty() {
            solve_flow_tier2(
                &mut proxy, bundle, env_bundle, &universe, &anchor_plan, &cedar_index,
                &literal_entities, &cedar_prefix, &builtins, &target_terms, spec, &approval_sigs,
                &approval_permit_envs, approval_has_temporal_decision, &stages, provider_tier,
                config,
            )
            .await?
        } else {
            solve_flow_tier2_tainted(
                &mut proxy, bundle, env_bundle, &universe, &anchor_plan, &cedar_index,
                &literal_entities, &cedar_prefix, &builtins, &target_terms, spec, &source_sigs,
                &approval_sigs, &approval_permit_envs, approval_has_temporal_decision, &stages,
                provider_tier, config,
            )
            .await?
        }
    } else {
        let k_max = match cert.fragment {
            Some(DecidableFragment::HorizonDensityBounded { complete_k }) => complete_k,
            _ => config.max_history_k.max(2),
        };
        solve_flow_tier3(
            &mut proxy, bundle, env_bundle, &universe, &anchor_plan, &cedar_index,
            &literal_entities, &cedar_prefix, &builtins, &target_terms, spec, &source_sigs,
            &approval_sigs, &approval_permit_envs, approval_has_temporal_decision, k_max,
            provider_tier, config,
        )
        .await?
    };

    proxy.clean_up().await;
    Ok(outcome)
}

fn slot_matches_any_sig(slot: &SymEventSlot, sigs: &[usize]) -> String {
    let parts: Vec<String> = sigs.iter().map(|&id| slot.matches_sig(id)).collect();
    let refs: Vec<&str> = parts.iter().map(String::as_str).collect();
    smt_or_many(&refs)
}

fn find_approval_permit_env<'a>(
    bundle: &'a CompiledDogwoodBundle,
    sig: &EventSigInfo,
) -> Option<&'a CompiledEnvBundle> {
    if !sig.is_decision {
        return None;
    }
    for env_b in bundle.envs() {
        if !sig_matches_action_spec(sig, &env_b.env_summary().action) {
            continue;
        }
        let has_permit = bundle.lowered().as_cedar().policies().any(|p| {
            p.effect() == Effect::Permit
                && env_b.rule_match_term(p.id().as_ref()) != Some(Term::from(false))
        });
        if has_permit {
            return Some(env_b);
        }
    }
    None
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
    approval_permit_envs: &BTreeMap<usize, &'a CompiledEnvBundle>,
    approval_has_temporal: bool,
    num_check_slots: usize,
    base_prefix: &str,
    base_builtins: &BTreeSet<String>,
    base_literals: &BTreeSet<(String, String)>,
    config: &AnalysisConfig,
) -> Result<(
    String,
    Vec<BTreeMap<usize, CapturedApprovalCedarBlock<'a>>>,
    BTreeSet<(String, String)>,
)> {
    let mut combined = base_prefix.to_string();
    let mut builtins = base_builtins.clone();
    let mut all_literals = base_literals.clone();
    let mut per_slot: Vec<BTreeMap<usize, CapturedApprovalCedarBlock<'a>>> =
        (0..num_check_slots).map(|_| BTreeMap::new()).collect();
    if approval_permit_envs.is_empty() || approval_has_temporal {
        return Ok((combined, per_slot, all_literals));
    }
    let extra_ctx = collect_pin_context_paths(universe);
    for (slot_pos, slot_map) in per_slot.iter_mut().enumerate() {
        for (&sig_id, &ap_env) in approval_permit_envs {
            let mut plan =
                build_cedar_anchor_plan(bundle, ap_env, &extra_ctx, &BTreeSet::new(), true);
            let dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}apdec_{slot_pos}_{sig_id}");
            plan.asserts.push(term_factory::eq(
                Term::Var(TermVar {
                    id: SmolStr::new(&dec_id),
                    ty: TermType::Bool,
                }),
                ap_env.decision_term(config.decision_mode).clone(),
            ));
            let cap = capture_cedar_block(
                ap_env.build_query_asserts(plan.asserts.clone()),
                ap_env.symenv(),
            )
            .await?;
            if cap.short_circuited_unsat {
                continue;
            }
            let prefix = format!("ap{slot_pos}_{sig_id}_");
            let items = rename_cedar_block(&cap.items, &prefix, &mut builtins);
            let idx = index_cedar_items(&items);
            let lits = collect_literal_entities_from_items(&items, &idx);
            all_literals.extend(lits.iter().cloned());
            let rendered = render_items(&items);
            combined.push_str(&rendered);
            slot_map.insert(
                sig_id,
                CapturedApprovalCedarBlock {
                    env_bundle: ap_env,
                    plan,
                    index: idx,
                    dec_id,
                },
            );
        }
    }
    Ok((combined, per_slot, all_literals))
}

#[allow(clippy::too_many_arguments)]
fn bridge_approval_blocks_for_slot(
    cur_env: &CompiledEnvBundle,
    cur_plan: &CedarAnchorPlan,
    cur_index: &CedarScriptIndex,
    cur_bridge: &CedarBridge,
    slot: &SymEventSlot,
    slot_blocks: &BTreeMap<usize, CapturedApprovalCedarBlock<'_>>,
    all_literals: &BTreeSet<(String, String)>,
    em: &mut SmtEmitter,
) -> BTreeMap<usize, String> {
    let mut dec_by_sig = BTreeMap::new();
    for (&sig_id, blk) in slot_blocks {
        let Some((dec_smt, _)) = blk.index.var_smt(&blk.dec_id) else {
            continue;
        };
        add_root_value_queries(&blk.plan, &blk.index, all_literals, em);
        let ap_bridge = CedarBridge::build(&blk.plan, &blk.index, em);
        emit_shared_entity_store_bridge(
            cur_env, cur_plan, cur_index, cur_bridge, blk.env_bundle, &blk.plan, &blk.index,
            &ap_bridge, all_literals, em,
        );
        let match_sig = slot.matches_sig(sig_id);
        let mut eqs = vec![
            sym_dom_eq(&ap_bridge.principal, &slot.field_val(&["callerPrincipal".to_string()])),
            sym_dom_eq(&ap_bridge.resource, &slot.field_val(&["callerResource".to_string()])),
        ];
        for path in blk.plan.context_paths.keys() {
            if slot.fields.contains_key(path) {
                eqs.push(sym_dom_eq(
                    &ap_bridge.resolve_context_path(path),
                    &slot.field_val(path),
                ));
            }
        }
        let refs: Vec<&str> = eqs.iter().map(String::as_str).collect();
        em.assert(format!("(=> {match_sig} {})", smt_and_many(&refs)));
        dec_by_sig.insert(sig_id, dec_smt.to_string());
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
    let SymPayload::Entity { ty: ty_smt, eid: id_smt } = &p_val.payload else {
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
            if let (Some(uuf), Some(ent_e)) = (index.uufs_by_id.get(&attrs_key), ent_expr.as_deref())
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
                            org_branches
                                .push(format!("(= {acc} \"{}\")", encode_smt_string(org)));
                        } else if fsort == "(Option String)" {
                            org_branches.push(format!(
                                "(= {acc} (some \"{}\"))",
                                encode_smt_string(org)
                            ));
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
    let Some((TemporalSort::Entity { allowed_types: s_tys }, _)) = sig.fields.get(&key) else {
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
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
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
            conds.push(same_partition_key(slot, cur_slot, &spec.expected_isolation_keys));
        } else {
            // 未显式配置隔离键时默认绑定主体（非跨组织委托）与兼容资源（落实 C-2 规则 T2）。
            if spec.approval_trusted_orgs.is_empty() {
                if !universe.tracked_fields.contains_key(&cp_key) {
                    continue;
                }
                conds.push(same_partition_key(slot, cur_slot, std::slice::from_ref(&cp_key)));
            }
            if sig_has_compatible_resource(sig, universe)
                && universe.tracked_fields.contains_key(&cr_key)
            {
                conds.push(same_partition_key(slot, cur_slot, std::slice::from_ref(&cr_key)));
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
        if approval_permit_envs.contains_key(&sig_id)
            && let Some(dec_smt) = ap_dec_by_sig.get(&sig_id)
        {
            conds.push(dec_smt.clone());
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

fn merge_approval_decoded_entities(
    cedar: &mut DecodedCedarState,
    raw_model: &str,
    extracted: &BTreeMap<String, String>,
    ap_blocks: &[BTreeMap<usize, CapturedApprovalCedarBlock<'_>>],
    all_literals: &BTreeSet<(String, String)>,
    bundle: &CompiledDogwoodBundle,
) {
    for slot_map in ap_blocks {
        for blk in slot_map.values() {
            if let Ok(ap_cedar) = decode_cedar_state(
                raw_model, extracted, &blk.plan, &blk.index, all_literals, bundle, blk.env_bundle,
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
    base_builtins: &BTreeSet<String>,
    target_terms: &[Term],
    spec: &FlowQuerySpec,
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
    approval_has_temporal: bool,
    stages: &[usize],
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
        let (combined_prefix, ap_blocks, all_literals) = capture_slot_approval_blocks(
            bundle, universe, approval_permit_envs, approval_has_temporal, num_slots,
            cedar_prefix, base_builtins, literal_entities, config,
        )
        .await?;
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
            &meta.current_slot, &bridge, universe, &spec.expected_isolation_keys, &mut em,
        );
        for (slot_idx, sv) in meta.slots.iter().enumerate() {
            let ap_decs = bridge_approval_blocks_for_slot(
                env_bundle, plan, index, &bridge, &sv.event_slot, &ap_blocks[slot_idx],
                &all_literals, &mut em,
            );
            let o_l = side_event_ok(&sv.event_slot, 0, universe, config.mirror, None, &mut em);
            let in_life = tier2_bucket_in_life(&sv.bucket_var, &meta.buckets, spec.approval_lifetime_secs);
            let bound = slot_is_bound_approval(
                &sv.event_slot, &meta.current_slot, &bridge, universe, index, approval_sigs,
                approval_permit_envs, &ap_decs, spec,
            );
            let active = format!("(> {} 0)", sv.mult_var);
            let prem = smt_and_many(&[&active, &o_l, &in_life]);
            em.assert(format!("(=> {prem} (not {bound}))"));
        }
        emit_provider_euf_congruence(&[(bundle, &bridge, index)], &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(CheckOutcome::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            });
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        match proxy.execute_raw_frame(&combined_prefix, &frame).await? {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat { extracted_values, .. } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let mut cedar = decode_cedar_state(
                    raw_model, &map, plan, index, &all_literals, bundle, env_bundle,
                )?;
                merge_approval_decoded_entities(
                    &mut cedar, raw_model, &map, &ap_blocks, &all_literals, bundle,
                );
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_or_budget(
                    &meta, &map, &cedar, universe, vs, DeploymentSchedule::ColdStart, config,
                )? {
                    MaterializedTrace::OverBudget { required_len, witness } => {
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config, provider_tier, TierLevel::Tier2ExactDecidable,
                            ),
                            required_len,
                            reason: "信息流周界越界重数模型超过重放预算".into(),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(events) => {
                        return replay_and_verify_flow(
                            bundle, env_bundle, &replay_query, provider_tier, &events,
                            universe, approval_permit_envs, spec, config,
                        );
                    }
                }
            }
        }
    }
    if approval_has_temporal {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：审批/委托动作裁决含时序守卫，无法对历史审批获准性签发无界证明".into(),
        });
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
    })
}

fn tier2_bucket_in_life(bucket_var: &str, buckets: &[Tier2Bucket], lifetime: Option<u64>) -> String {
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
    base_builtins: &BTreeSet<String>,
    target_terms: &[Term],
    spec: &FlowQuerySpec,
    source_sigs: &[usize],
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
    approval_has_temporal: bool,
    stages: &[usize],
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
        let (combined_prefix, ap_blocks, all_literals) = capture_slot_approval_blocks(
            bundle, universe, approval_permit_envs, approval_has_temporal, num_slots,
            cedar_prefix, base_builtins, literal_entities, config,
        )
        .await?;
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
            &meta.current_slot, &bridge, universe, &spec.expected_isolation_keys, &mut em,
        );

        // 槽 0：污染源锚点（重数=1、合规入库、同隔离域）。
        let src_sv = &meta.slots[0];
        em.assert(format!("(= {} 1)", src_sv.mult_var));
        em.assert(slot_matches_any_sig(&src_sv.event_slot, source_sigs));
        let src_ok = side_event_ok(&src_sv.event_slot, 0, universe, config.mirror, None, &mut em);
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
                env_bundle, plan, index, &bridge, &post_sv.event_slot, &ap_blocks[post_idx],
                &all_literals, &mut em,
            );
            let o_l = side_event_ok(&post_sv.event_slot, 0, universe, config.mirror, None, &mut em);
            let in_life =
                tier2_bucket_in_life(&post_sv.bucket_var, &meta.buckets, spec.approval_lifetime_secs);
            let bound = slot_is_bound_approval(
                &post_sv.event_slot, &meta.current_slot, &bridge, universe, index, approval_sigs,
                approval_permit_envs, &ap_decs, spec,
            );
            let active = format!("(> {} 0)", post_sv.mult_var);
            let prem = smt_and_many(&[&active, &o_l, &in_life]);
            em.assert(format!("(=> {prem} (not {bound}))"));
        }

        emit_provider_euf_congruence(&[(bundle, &bridge, index)], &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(CheckOutcome::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            });
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        match proxy.execute_raw_frame(&combined_prefix, &frame).await? {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat { extracted_values, .. } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let mut cedar = decode_cedar_state(
                    raw_model, &map, plan, index, &all_literals, bundle, env_bundle,
                )?;
                merge_approval_decoded_entities(
                    &mut cedar, raw_model, &map, &ap_blocks, &all_literals, bundle,
                );
                let vs = bundle.augmented_schema().as_ref();
                match materialize_tier2_tainted_or_budget(
                    &meta, num_slots, &map, &cedar, universe, vs, config,
                )? {
                    MaterializedTrace::OverBudget { required_len, witness } => {
                        return Ok(CheckOutcome::SymbolicSat {
                            scope: ProofScope::from_config(
                                config, provider_tier, TierLevel::Tier2ExactDecidable,
                            ),
                            required_len,
                            reason: "双段重数信息流越界模型超过重放预算".into(),
                            witness: Some(witness),
                        });
                    }
                    MaterializedTrace::Events(events) => {
                        return replay_and_verify_flow(
                            bundle, env_bundle, &replay_query, provider_tier, &events,
                            universe, approval_permit_envs, spec, config,
                        );
                    }
                }
            }
        }
    }
    if approval_has_temporal {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：审批/委托动作裁决含时序守卫，无法对历史审批获准性签发无界证明".into(),
        });
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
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
            meta, extracted, cedar, universe, vs, DeploymentSchedule::ColdStart, config,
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
                    current_ts, &meta.slots[slot_idx].event_slot, extracted, Some(cedar), universe,
                    vs, config.mirror, false,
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
                    ts, &meta.slots[slot_idx].event_slot, extracted, Some(cedar), universe, vs,
                    config.mirror, false,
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
        current_ts, &meta.current_slot, extracted, Some(cedar), universe, vs, config.mirror, true,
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
    base_builtins: &BTreeSet<String>,
    target_terms: &[Term],
    spec: &FlowQuerySpec,
    source_sigs: &[usize],
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
    approval_has_temporal: bool,
    k_max: usize,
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
    let k_stages: Vec<usize> = if k_max > 2 { vec![2, k_max] } else { vec![k_max] };
    for k in k_stages {
        let (combined_prefix, ap_blocks, all_literals) = capture_slot_approval_blocks(
            bundle, universe, approval_permit_envs, approval_has_temporal, k,
            cedar_prefix, base_builtins, literal_entities, config,
        )
        .await?;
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
            &meta.slots[n].event_slot, &bridge, universe, &spec.expected_isolation_keys, &mut em,
        );
        emit_flow_tier3_violation_assert(
            env_bundle, plan, index, &meta, &bridge, universe, source_sigs, approval_sigs,
            approval_permit_envs, &ap_blocks, &all_literals, spec, config.mirror, &mut em,
        );
        emit_provider_euf_congruence(&[(bundle, &bridge, index)], &mut em);
        if !em.unsupported_reasons.is_empty() {
            return Ok(CheckOutcome::Unknown {
                reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
            });
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        match proxy.execute_raw_frame(&combined_prefix, &frame).await? {
            ProxyCheckResult::Unsat { .. } => continue,
            ProxyCheckResult::Unknown { reason } => return Ok(CheckOutcome::Unknown { reason }),
            ProxyCheckResult::Sat { extracted_values, .. } => {
                let map = values_to_map(&extracted_values);
                let raw_model = proxy.last_raw_model().unwrap_or("");
                let mut cedar = decode_cedar_state(
                    raw_model, &map, plan, index, &all_literals, bundle, env_bundle,
                )?;
                merge_approval_decoded_entities(
                    &mut cedar, raw_model, &map, &ap_blocks, &all_literals, bundle,
                );
                let vs = bundle.augmented_schema().as_ref();
                let events = materialize_tier3_trace(&meta, &map, &cedar, universe, vs, config.mirror)?;
                return replay_and_verify_flow(
                    bundle, env_bundle, &replay_query, provider_tier, &events,
                    universe, approval_permit_envs, spec, config,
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
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier3BoundedK(k_max)),
    })
}

#[allow(clippy::too_many_arguments)]
fn emit_flow_tier3_violation_assert(
    env_bundle: &CompiledEnvBundle,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    meta: &Tier3EncodedMeta,
    bridge: &CedarBridge,
    universe: &EventUniverse,
    source_sigs: &[usize],
    approval_sigs: &[usize],
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
    ap_blocks: &[BTreeMap<usize, CapturedApprovalCedarBlock<'_>>],
    all_literals: &BTreeSet<(String, String)>,
    spec: &FlowQuerySpec,
    mirror: MirrorMode,
    em: &mut SmtEmitter,
) {
    let n = meta.slots.len() - 1;
    let cur = &meta.slots[n];
    let mut o_flags = Vec::with_capacity(n);
    let mut approved_flags = Vec::with_capacity(n);
    for (j, s) in meta.slots.iter().enumerate().take(n) {
        let ap_decs = bridge_approval_blocks_for_slot(
            env_bundle, plan, index, bridge, &s.event_slot, &ap_blocks[j], all_literals, em,
        );
        let o_j = side_event_ok(&s.event_slot, 0, universe, mirror, None, em);
        let active_ok = smt_and_many(&[&s.active_var, &o_j]);
        o_flags.push(active_ok.clone());

        let diff = format!("(- {} {})", cur.ts_var, s.ts_var);
        let in_life = match spec.approval_lifetime_secs {
            Some(w) => format!("(and (>= {diff} 0) (<= {diff} {w}))"),
            None => format!("(>= {diff} 0)"),
        };
        let bound = slot_is_bound_approval(
            &s.event_slot, &cur.event_slot, bridge, universe, index, approval_sigs,
            approval_permit_envs, &ap_decs, spec,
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
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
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
                events, ingested, step_decs, universe, approval_permit_envs, spec,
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
    let principal_uid = ev.principal().or_else(|| {
        match event_logged_field(ev, &["callerPrincipal".to_string()]) {
            Some(Value::Entity { ty, id }) => Some(format!("{ty}::\"{id}\"")),
            _ => None,
        }
    });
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
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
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
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
    spec: &FlowQuerySpec,
) -> bool {
    if !spec.trusted_approvals.iter().any(|a| event_action_matches(ev, a)) {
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
    approval_permit_envs: &BTreeMap<usize, &CompiledEnvBundle>,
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
                    ev, i, cur, step_decisions, universe, approval_permit_envs, spec,
                )
        })
    } else {
        let mut found = false;
        for (u, ev) in prefix.iter().enumerate() {
            if !is_ingested(u) {
                continue;
            }
            let is_src = spec.untrusted_sources.iter().any(|a| event_action_matches(ev, a));
            let same_k = spec.expected_isolation_keys.is_empty()
                || events_same_keys(ev, cur, &spec.expected_isolation_keys);
            if is_src && same_k {
                let cleansed = prefix[(u + 1)..].iter().enumerate().any(|(off, ap)| {
                    let step = u + 1 + off;
                    is_ingested(step)
                        && is_concrete_bound_approval(
                            ap, step, cur, step_decisions, universe, approval_permit_envs, spec,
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

/// 以“Tier-2 闭合历史重数槽 + 末端并发在途请求槽”混合编码检查完成事件配额竞态（缺陷 #6，落实 M-3）。
pub async fn solve_quota_race_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    spec: &QuotaRaceQuerySpec,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    config.validate()?;
    let provider_tier = env_provider_tier(bundle, env_bundle);
    let mut extra_fields: Vec<Vec<String>> = spec.isolation_keys.clone();
    if let Some(wf) = &spec.weight_field {
        extra_fields.push(wf.clone());
    }
    let universe = EventUniverse::build_with_extra_fields(&[bundle], env_bundle.env(), &extra_fields);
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
                && bundle.executable_leaves().iter().any(|leaf| {
                    condition_mentions_sig(&leaf.condition, s)
                })
        })
        .map(|s| s.id)
        .collect();

    let cert = classify_bundle(bundle, config)?;
    let supports_flat = cert.tier == TierLevel::Tier0ZeroHistory
        || (cert.tier == TierLevel::Tier2ExactDecidable
            && cert.fragment == Some(DecidableFragment::FlatMultiplicity));
    if !supports_flat {
        return Ok(CheckOutcome::Unknown {
            reason: "保守回退：配额规则含非扁平重数时序片段".into(),
        });
    }

    let hist_stages: Vec<usize> = if non_call_sigs.is_empty() {
        vec![0]
    } else {
        cert.slot_schedule
            .as_ref()
            .map(|s| s.stages.clone())
            .unwrap_or_else(|| vec![1])
    };

    // 1. 小配额计数规则优先尝试纯并发在途 burst（0 闭合 + C+1 并发在途，精确产出最短反例）。
    if spec.weight_field.is_none() && spec.intended_limit <= 3 {
        let res = run_quota_hybrid_tier2(
            bundle, env_bundle, &universe, spec, false, &completion_resp_sigs, &non_call_sigs,
            *hist_stages.first().unwrap_or(&0), provider_tier, config,
        )
        .await?;
        if !matches!(res, CheckOutcome::Proved { .. }) {
            return Ok(res);
        }
    }

    // 2. 通用混合编码：任意前置历史重数槽 + 闭合 (Req, Resp) 重数槽 + 可变并发在途重数槽 m_inf >= 1。
    for &num_hist in &hist_stages {
        let res = run_quota_hybrid_tier2(
            bundle, env_bundle, &universe, spec, true, &completion_resp_sigs, &non_call_sigs,
            num_hist, provider_tier, config,
        )
        .await?;
        if !matches!(res, CheckOutcome::Proved { .. }) {
            return Ok(res);
        }
    }
    Ok(CheckOutcome::Proved {
        scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
    })
}

#[allow(clippy::too_many_arguments)]
async fn run_quota_hybrid_tier2(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    universe: &EventUniverse,
    spec: &QuotaRaceQuerySpec,
    allow_closed: bool,
    completion_resp_sigs: &[usize],
    non_call_sigs: &[usize],
    num_hist_slots: usize,
    provider_tier: ProviderModelTier,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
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
    let use_closed = allow_closed && !completion_resp_sigs.is_empty();
    let num_blocks = if use_closed { 3usize } else { 2usize };
    let block_prefixes = ["", "inf_last_", "cl_req_"];
    let mut plans = Vec::with_capacity(num_blocks);
    let mut indices = Vec::with_capacity(num_blocks);
    let mut dec_ids = Vec::with_capacity(num_blocks);
    let mut builtins = BTreeSet::new();
    let mut literal_entities: BTreeSet<(String, String)> = BTreeSet::new();
    let mut combined_prefix = String::new();

    for (r, &block_prefix) in block_prefixes.iter().enumerate().take(num_blocks) {
        let mut plan = build_cedar_anchor_plan(bundle, env_bundle, &extra_ctx, &BTreeSet::new(), true);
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
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
            });
        }
        let items = rename_cedar_block(&cap.items, block_prefix, &mut builtins);
        let idx = index_cedar_items(&items);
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

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frame = proxy.begin_frame();
    let mut em = SmtEmitter::new(frame.frame_id);
    add_root_value_queries(&plans[0], &indices[0], &literal_entities, &mut em);

    let mut bridges = Vec::with_capacity(num_blocks);
    for r in 0..num_blocks {
        bridges.push(CedarBridge::build(&plans[r], &indices[r], &mut em));
    }
    // 首尾并发在途块共享完全相同的请求与实体状态。
    emit_dual_side_cedar_bridge(
        env_bundle, &plans[0], &indices[0], &bridges[0], env_bundle, &plans[1], &indices[1],
        &bridges[1], &literal_entities, &mut em,
    );
    if use_closed {
        // 闭合 c_req 块共享主体、资源与实体存储，保留独立权重/上下文。
        emit_shared_entity_store_bridge(
            env_bundle, &plans[0], &indices[0], &bridges[0], env_bundle, &plans[2], &indices[2],
            &bridges[2], &literal_entities, &mut em,
        );
        em.assert(sym_dom_eq(&bridges[2].principal, &bridges[0].principal));
        em.assert(sym_dom_eq(&bridges[2].resource, &bridges[0].resource));
    }

    let dec0_smt = indices[0]
        .var_smt(&dec_ids[0])
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少首笔在途步决策锚".into()))?;
    let dec1_smt = indices[1]
        .var_smt(&dec_ids[1])
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("缺少末笔在途步决策锚".into()))?;
    let dec_cl_smt = if use_closed {
        Some(
            indices[2]
                .var_smt(&dec_ids[2])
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
        &mut em, universe, "qr_cur", Some(&universe.current_decision_sigs), true, &bridges[0],
        config.mirror, "true",
    );
    let cur_ok = side_event_ok(
        &current_slot, 0, universe, config.mirror, Some(&bridges[0]), &mut em,
    );
    em.assert(cur_ok.clone());
    constrain_current_slot_context_keys(
        &current_slot, &bridges[0], universe, &input_mirror_paths, &mut em,
    );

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
            &mut em, universe, &format!("qr_hs{h}"), Some(non_call_sigs), false, &bridges[0],
            config.mirror, &h_pos,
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
            &mut em, universe, "qr_creq", Some(&universe.current_decision_sigs), false,
            &bridges[2], config.mirror, &m_pos,
        );
        let c_resp = declare_event_slot(
            &mut em, universe, "qr_cresp", Some(completion_resp_sigs), false, &bridges[0],
            config.mirror, &m_pos,
        );
        let req_ok = side_event_ok(&c_req, 0, universe, config.mirror, Some(&bridges[2]), &mut em);
        let resp_ok = side_event_ok(&c_resp, 0, universe, config.mirror, None, &mut em);
        em.assert(format!("(=> {m_pos} (and {req_ok} {resp_ok}))"));
        constrain_closed_pair_fields(&c_req, &c_resp, &current_slot, spec, &m_pos, &mut em);
        for path in &input_mirror_paths {
            let cv = bridges[2].resolve_context_path(path);
            if !cv.is_statically_absent() {
                let eq = sym_dom_eq(&c_req.field_val(path), &cv);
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
            Some(&m_var), &m_inf_var, &m_inf_prev, &c_req, &current_slot, &bridges[0], spec,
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
            None, &m_inf_var, &m_inf_prev, &current_slot, &current_slot, &bridges[0], spec,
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
        for (hi, hs) in hist_slots.iter().enumerate() {
            let h_pos = format!("(> {} 0)", hs.mult_var);
            let sk_h = same_partition_key(&hs.event_slot, step_cur, pks);
            step_slots.push(hs.clone());
            step_vis.push(em.define_fun(
                &format!("qr_vh_{r}_{hi}"),
                "Bool",
                &smt_and_many(&[&h_pos, &sk_h]),
            ));
        }
        if let Some((ref m_var, ref b_var, ref c_req, ref c_resp)) = closed_info {
            let (mult_use, b_use, pos_use) = if r == 2 {
                let mp = em.define_fun(
                    "qr_mcl_prev",
                    "Int",
                    &format!("(ite (> {m_var} 1) (- {m_var} 1) 0)"),
                );
                (mp, "0".to_string(), format!("(> {m_var} 1)"))
            } else {
                (m_var.clone(), b_var.clone(), format!("(> {m_var} 0)"))
            };
            let sk_req = same_partition_key(c_req, step_cur, pks);
            let sk_resp = same_partition_key(c_resp, step_cur, pks);
            let creq_idx = step_slots.len();
            step_slots.push(Tier2SlotVars {
                mult_var: mult_use.clone(),
                bucket_var: b_use.clone(),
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
                bucket_var: b_use,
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
                &current_ts_var, &buckets, &step_slots, config.clock, &mut em,
            );
        }
        let mut cx = Tier2SideCx {
            em: &mut em,
            universe,
            bridge,
            buckets: &buckets,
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
        .map(|r| (bundle, &bridges[r], &indices[r]))
        .collect();
    emit_provider_euf_congruence(&prov_sides, &mut em);
    if !em.unsupported_reasons.is_empty() {
        proxy.clean_up().await;
        return Ok(CheckOutcome::Unknown {
            reason: format!("保守回退: {}", em.unsupported_reasons.join("; ")),
        });
    }
    frame.extension_script = em.lines;
    frame.value_queries = em.value_queries;

    let res = proxy.execute_raw_frame(&combined_prefix, &frame).await?;
    let outcome = match res {
        ProxyCheckResult::Unsat { .. } => {
            if spec.intended_limit >= half_cap {
                CheckOutcome::Unknown {
                    reason: format!(
                        "保守回退：期望上限 {} 超出重数变量上界 {half_cap}",
                        spec.intended_limit
                    ),
                }
            } else {
                CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        config, provider_tier, TierLevel::Tier2ExactDecidable,
                    ),
                }
            }
        }
        ProxyCheckResult::Unknown { reason } => CheckOutcome::Unknown { reason },
        ProxyCheckResult::Sat { extracted_values, .. } => {
            let map = values_to_map(&extracted_values);
            let raw_model = proxy.last_raw_model().unwrap_or("");
            let cedar = decode_cedar_state(
                raw_model, &map, &plans[0], &indices[0], &literal_entities, bundle, env_bundle,
            )?;
            materialize_and_replay_quota_race(
                bundle, &cedar, universe, &buckets, &current_ts_var, &current_slot, &hist_slots,
                closed_info.as_ref(), &m_inf_var, spec, &map, provider_tier, config,
            )?
        }
    };
    proxy.clean_up().await;
    Ok(outcome)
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
            let eq = crate::encoder::sym_opt_dom_eq(Some(&req_fv.as_sym_val()), Some(&cur_fv.as_sym_val()));
            em.assert(format!("(=> {m_pos} {eq})"));
        }
        if let (Some(req_fv), Some(resp_fv)) = (c_req.fields.get(path), c_resp.fields.get(path)) {
            let eq = crate::encoder::sym_opt_dom_eq(Some(&resp_fv.as_sym_val()), Some(&req_fv.as_sym_val()));
            em.assert(format!("(=> (and {m_pos} {}) {eq})", resp_fv.pres_var));
        }
    }
}

fn emit_lia_mul_bounded(m_var: &str, max_m: u64, x_smt: &str, em: &mut SmtEmitter) -> String {
    if max_m == 0 {
        return "0".to_string();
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
    let guard = format!("(and (not (= {m_var} 0)) (not (= {m_var} 1)))");
    em.assert(format!("(=> {guard} (= {m_var} (+ {})))", m_bits.join(" ")));
    em.define_fun(
        "qr_prod",
        "Int",
        &format!(
            "(ite (= {m_var} 0) 0 (ite (= {m_var} 1) {x_smt} (+ {})))",
            p_bits.join(" ")
        ),
    )
}

fn condition_mentions_sig(
    cond: &dogwood_language::temporal_ast::Condition,
    sig: &EventSigInfo,
) -> bool {
    use dogwood_language::temporal_ast::{AggExprKind, ConditionKind, Term as TTerm};
    match &cond.kind {
        ConditionKind::Predicate(p) => {
            p.namespace == sig.namespace && p.action == sig.action && p.kind == sig.kind
        }
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            condition_mentions_sig(left, sig) || condition_mentions_sig(right, sig)
        }
        ConditionKind::Not { inner }
        | ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. }
        | ConditionKind::Exists { body: inner, .. } => condition_mentions_sig(inner, sig),
        ConditionKind::Since { left, right, .. } => {
            condition_mentions_sig(left, sig) || condition_mentions_sig(right, sig)
        }
        ConditionKind::Comparison { left, right, .. } => {
            let term_has = |t: &TTerm| -> bool {
                match t {
                    TTerm::Agg(agg) => match &agg.kind {
                        AggExprKind::Count { body, .. } | AggExprKind::Sum { body, .. } => {
                            condition_mentions_sig(body, sig)
                        }
                        AggExprKind::Call(_) => false,
                    },
                    _ => false,
                }
            };
            term_has(left) || term_has(right)
        }
        _ => false,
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
            em.assert(format!("(=> (> {m_var} 0) (and {} (> {w_cl} 0)))", c_w.pres));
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
        s_n, current_slot, extracted, Some(cedar), universe, vs, config.mirror, true,
    )?;

    if required_len > max_replay as u128 {
        let mut rep = Vec::new();
        for &(hi, _, _) in &active_hist {
            rep.push(build_event_from_slot(
                s_n, &hist_slots[hi].event_slot, extracted, Some(cedar), universe, vs,
                config.mirror, false,
            )?);
        }
        if let Some((_, _, c_req, c_resp)) = closed_info
            && m_closed > 0
        {
            rep.push(build_event_from_slot(
                s_n, c_req, extracted, Some(cedar), universe, vs, config.mirror, false,
            )?);
            rep.push(build_event_from_slot(
                s_n, c_resp, extracted, None, universe, vs, config.mirror, false,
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
            entities: extract_witness_entities(rep.last().expect("非空")),
            provider_observations: BTreeMap::new(),
            verdicts: Vec::new(),
        };
        return Ok(CheckOutcome::SymbolicSat {
            scope: ProofScope::from_config(config, provider_tier, TierLevel::Tier2ExactDecidable),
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
            ts, c_req, extracted, Some(cedar), universe, vs, config.mirror, true,
        )?;
        let base_resp = build_event_from_slot(
            ts, c_resp, extracted, None, universe, vs, config.mirror, false,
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

    // (event, is_quota_request)：仅配额目标请求步（闭合 c_req 与并发在途 in_ev）计入窗内放行总量。
    let mut seq: Vec<(Event, bool)> = Vec::with_capacity(required_len as usize);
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
                    s_n, &hist_slots[hi].event_slot, extracted, Some(cedar), universe, vs,
                    config.mirror, false,
                )?;
                for _ in 0..mh {
                    seq.push((base_h.clone().into_builder().timestamp(take_ts()).build(), false));
                }
            }
            if let Some((ref br, ref bp)) = closed_pair
                && closed_in_b > 0
            {
                for _ in 0..closed_in_b {
                    seq.push((br.clone().into_builder().timestamp(take_ts()).build(), true));
                    seq.push((bp.clone().into_builder().timestamp(take_ts()).build(), false));
                }
            }
            for _ in 0..prior_inf_in_b {
                seq.push((in_ev.clone().into_builder().timestamp(take_ts()).build(), true));
            }
        }
        seq.push((in_ev.clone().into_builder().timestamp(s_n).build(), true));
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
                ts, &hist_slots[hi].event_slot, extracted, Some(cedar), universe, vs,
                config.mirror, false,
            )?;
            for _ in 0..mh {
                hist_evs.push((ts, hi, base_h.clone()));
            }
        }
        if config.clock != ClockDiscipline::Arrival {
            hist_evs.sort_by_key(|(ts, hi, _)| (*ts, *hi));
        }
        seq.extend(hist_evs.into_iter().map(|(_, _, e)| (e, false)));
        let ts_cl = rep_ts(closed_bucket);
        if let Some((br, bp)) = build_closed_pair(ts_cl)? {
            for _ in 0..m_closed {
                seq.push((br.clone(), true));
                seq.push((bp.clone(), false));
            }
        }
        for _ in 0..m_inf {
            seq.push((in_ev.clone(), true));
        }
    }

    let events: Vec<Event> = seq.iter().map(|(e, _)| e.clone()).collect();
    let is_quota_req: Vec<bool> = seq.iter().map(|(_, q)| *q).collect();

    // 逐步重放并核验全部闭合请求与并发在途请求均获得 Allow，且仅统计 [s_n - window_secs, s_n] 窗内放行总量。
    let mut builder = Authorizer::builder(bundle.lowered().clone())
        .mirror_rule(config.mirror.as_mirror_rule());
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
                if is_quota_req[idx] {
                    if dec != DecisionKind::Allow {
                        if provider_tier == ProviderModelTier::UninterpretedCongruence {
                            return Ok(CheckOutcome::Unknown {
                                reason: "ProviderModelTier::UninterpretedCongruence 单次复核配额请求被拒".into(),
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
        entities: extract_witness_entities(events.last().expect("非空")),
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
