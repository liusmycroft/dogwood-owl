//! Adversarial & end-to-end acceptance suite for the upgraded `dogwood-owl` temporal analyzer.
//!
//! Covers all 10 mandatory acceptance areas across P0–P5 and Professor Committee Round 2
//! soundness counterexamples:
//! 1. `p0_binary_carry_61_power_never_falsely_proved_and_i64_min_delta`
//! 2. `p0_honest_proof_scope_domain_max_phys_and_schedule`
//! 3. `p1_mem0_end_to_end_unbounded_approval_and_adversarial_counterexamples`
//! 4. `p3_clock_monitor_24h_unbounded_and_86401_forced_chain_e2e`
//! 5. `p4_bapa_distinct_end_to_end_and_ab_capacity_counterexample`
//! 6. `p4_pure_rhai_static_smt_compiler_differential_and_cegar`
//! 7. `p5_parikh_terminal_signed_sum_with_eulerian_trail_and_cvc5`
//! 8. `p2_incremental_session_permutation_invariance_core_isolation_and_rebuild`
//! 9. `p1_sa_core_guided_refine_dual_mode_m2_and_zero_query_may_projection`
//! 10. `p2_platform_contract_axioms_block_orphan_response`

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use cedar_policy::Policy;
use cedar_policy_symcc::never_matches_asserts;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, BinderSlot, CmpOp, Condition, ConditionKind, Interval, NamedArg,
    Predicate, Term as TemporalTerm, TimeUnit, Type as TemporalType, TypedBinder, WithinSpec,
};
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema, dummy_span};
use dogwood_owl::sa::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, CompiledPredicateTerm, CubeStatus,
    DimPriority, DualOracle, LatticeNode, MinimalityCertificate, MinimalityDeletionGuarantee,
    MinimalityIrredundancyCert, MinimalityMode, SigmaKind, SummaryCube, TOP_LABEL, TemporalLattice,
    TemporalLatticeKind, m2_serial_prune_with_mode, project_cond_to_may, summarize_access,
    summarize_all_tiers,
};
use dogwood_symcc::classifier::{
    BoundCertificate, ConvexBoxAnalysis, GreenlightVerdict, I64_MIN_ABS_U64, MAX_CONVEX_BOX_Q_CELL,
    Mem0RejectReason, QueryContributionSpec, SumFieldKey, all_leaves_bipolar, classify_mem0_pair,
    classify_mem0_single, compute_integer_cone_j, compute_sound_flat_bound,
    derive_proven_sum_field_bounds, detect_policy_spelling_sensitivity, domain_was_narrowed,
    effective_symbolic_domain, map_to_greenlight_verdict, mem0_ast_occurrence_count,
    mem0_condition_cost, scan_comparison_leaf_polarities,
};
use dogwood_symcc::encoder::bapa_distinct::{BapaKeySort, analyze_bapa_distinct_leaves};
use dogwood_symcc::encoder::clock_monitor::{
    ClockMonitorBuilder, ClockMonitorProgram, ClockMonitorReject, ConcreteTimedStep, ExpandedPath,
    MonitorSearchConfig, MonitorSearchResult, TargetEvalMode, ThresholdOp, check_monitor_target,
    compile_conditions_to_monitor, eval_monitor_on_concrete_trace, expand_witness_path,
    frobenius_contiguous_threshold, is_valid_delay_set_convex,
};
use dogwood_symcc::encoder::parikh::{
    ParikhAutomaton, ParikhEdge, ParikhTrailResult, compute_trail_weights, encode_parikh_image,
    reconstruct_eulerian_trail, stratify_by_buckets,
};
use dogwood_symcc::encoder::rhai_compiler::{
    PointwiseObservation, PointwiseProviderCache, PointwiseResult, RhaiCompileOutcome,
    RhaiConcreteVal, RhaiSmtArg, RhaiTy, compile_rhai_fn, emit_rhai_fn_smt, eval_rhai_ir_concrete,
};
use dogwood_symcc::encoder::{
    EventSigInfo, EventUniverse, I64_MAX_STR, I64_MIN_STR, SmtEmitter, TemporalSort, smt_int,
};
use dogwood_symcc::session::{
    CoreScopeKey, CoreValidity, EnvIncrementalSession, IncrementalCheckResult,
    PlatformContractConfig, ScopedCoreCache, StepPlatformVars, UnsatCoreStatus,
    compute_fingerprint, emit_platform_contract_axioms, parse_unsat_assumptions_strict,
};
use dogwood_symcc::verifier::compare_bundles;
use dogwood_symcc::{
    AnalysisConfig, BucketAgeRange, CheckOutcome, ClockDiscipline, ComparisonKind,
    CompiledDogwoodBundle, Cvc5ProcessConfig, DecidableFragment, DecisionKind, DeploymentSchedule,
    EngineMode, ExecutableTemporalLeaf, LeafScopeConstraint, ProofScope, ProviderModelTier,
    QueryDomain, RequestEnvSummary, TierLevel, WitnessEvent, WitnessStatus, check_always_allows,
    check_always_denies, check_implies, check_never_errors, classify_bundle,
    classify_bundle_for_query, classify_bundles_pair_for_query,
};

// ---------------------------------------------------------------------------
// Shared test helpers
// ---------------------------------------------------------------------------

const UNPINNED_REQUEST_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
}
"#;

const PINNED_REQUEST_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}
"#;

const APPROVAL_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;

    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: {
            input: {
                tag: String,
            },
        },
    };

    action "Revoke" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: {
            input: {
                tag: String,
            },
        },
    };

    action "Transfer" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: {
            input: {
                amount: Long,
                tag: String,
            },
        },
    };
}
"#;

fn fixture_dir(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures")
        .join(rel)
}

fn load_fixture_bundle(rel: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
    let dir = fixture_dir(rel);
    let schema_src = fs::read_to_string(dir.join("actions.cedarschema"))
        .unwrap_or_else(|e| panic!("failed reading schema for {rel}: {e}"));
    let events_src = fs::read_to_string(dir.join("events.dwschema"))
        .unwrap_or_else(|e| panic!("failed reading events schema for {rel}: {e}"));
    let policy_src = fs::read_to_string(dir.join("policies.dw"))
        .unwrap_or_else(|e| panic!("failed reading policies for {rel}: {e}"));
    compile_bundle(&schema_src, &events_src, &policy_src, cfg)
}

fn compile_bundle(
    schema_src: &str,
    events_src: &str,
    policy_src: &str,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let policy_schema = PolicySchema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("failed parsing Cedar schema: {e}"));
    let service_schema = ServiceSchema::builder()
        .event_schema_str(events_src)
        .build()
        .unwrap_or_else(|e| panic!("failed building ServiceSchema: {e}"));
    CompiledDogwoodBundle::from_source(policy_src, &service_schema, &policy_schema, cfg)
        .unwrap_or_else(|e| panic!("failed compiling Dogwood bundle: {e}"))
}

fn compile_bundle_with_providers(
    schema_src: &str,
    events_src: &str,
    providers_json: &str,
    policy_src: &str,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let policy_schema = PolicySchema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("failed parsing Cedar schema: {e}"));
    let providers = ProviderDeclarations::from_json(providers_json)
        .unwrap_or_else(|e| panic!("failed parsing ProviderDeclarations JSON: {e}"));
    let service_schema = ServiceSchema::builder()
        .event_schema_str(events_src)
        .providers(providers)
        .build()
        .unwrap_or_else(|e| panic!("failed building ServiceSchema with providers: {e}"));
    CompiledDogwoodBundle::from_source(policy_src, &service_schema, &policy_schema, cfg)
        .unwrap_or_else(|e| panic!("failed compiling Dogwood bundle with providers: {e}"))
}

fn sample_core_scope(tag: &str, cfg: &AnalysisConfig) -> CoreScopeKey {
    CoreScopeKey {
        policy_fingerprint: compute_fingerprint(&["acceptance", tag]),
        env: RequestEnvSummary {
            principal: "Owl::Agent".to_string(),
            action: r#"Owl::Action::"Transfer""#.to_string(),
            resource: "Owl::Gateway".to_string(),
        },
        effective_domain: effective_symbolic_domain(cfg.domain),
        clock: cfg.clock,
        mirror: cfg.mirror,
        decision_mode: cfg.decision_mode,
        engine_mode: cfg.engine_mode,
        max_phys_history: cfg.tier2.max_phys_history,
        schedule: DeploymentSchedule::ColdStart,
        provider_tier: ProviderModelTier::None,
        platform_contract: cfg.tier2.platform_contract.clone(),
        comparison_kind: None,
        pointwise_digest: 0,
        compile_pure_rhai: cfg.tier2.compile_pure_rhai,
    }
}

fn open_cvc5_session(tag: &str, base_script: &str, cfg: &AnalysisConfig) -> EnvIncrementalSession {
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(cfg)
        .expect("cvc5 executable must be discoverable via AnalysisConfig::default / CVC5 env var");
    EnvIncrementalSession::new(
        proc_cfg,
        sample_core_scope(tag, cfg),
        base_script.to_string(),
    )
}

fn parse_smt_int(raw: &str) -> i128 {
    let s = raw.trim();
    if let Some(inner) = s.strip_prefix("(-").and_then(|rest| rest.strip_suffix(')')) {
        let mag: i128 = inner
            .trim()
            .parse()
            .unwrap_or_else(|e| panic!("invalid negative SMT integer `{raw}`: {e}"));
        -mag
    } else {
        s.parse()
            .unwrap_or_else(|e| panic!("invalid SMT integer `{raw}`: {e}"))
    }
}

fn parse_smt_bool(raw: &str) -> bool {
    match raw.trim() {
        "true" => true,
        "false" => false,
        other => panic!("expected SMT boolean literal, got `{other}`"),
    }
}

fn env_for_action<'a>(
    bundle: &'a CompiledDogwoodBundle,
    action_substr: &str,
) -> &'a dogwood_symcc::CompiledEnvBundle {
    bundle
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains(action_substr))
        .unwrap_or_else(|| panic!("missing RequestEnv matching action `{action_substr}`"))
}

fn build_balanced_neq_expr(indices: &[usize]) -> String {
    match indices {
        [] => "true".to_string(),
        [only] => format!("x != context.input.p{only}"),
        many => {
            let mid = many.len() / 2;
            let lhs = build_balanced_neq_expr(&many[..mid]);
            let rhs = build_balanced_neq_expr(&many[mid..]);
            format!("({lhs} && {rhs})")
        }
    }
}

fn extract_event_string_field(ev: &WitnessEvent, field: &str) -> Option<String> {
    let ptr = format!("/input/{field}");
    ev.request_context
        .pointer(&ptr)
        .or_else(|| ev.logged.pointer(&ptr))
        .or_else(|| ev.logged.get(field))
        .and_then(serde_json::Value::as_str)
        .map(str::to_string)
}

fn build_forced_long_chain(
    horizon: u64,
    clock: ClockDiscipline,
) -> std::result::Result<(ClockMonitorProgram, usize), ClockMonitorReject> {
    // `((Y_1 true) S_H A) && !F_{H - 1} A`
    let mut b = ClockMonitorBuilder::new(1, clock)?;
    let atom_a = b.declare_atom();
    b.add_letter("A", vec![true], vec![1]);
    b.add_letter("not_A", vec![false], vec![1]);
    let n_a = b.atom(atom_a);
    let n_true = b.const_node(true);
    let n_y1 = b.previous(0, 1, n_true)?;
    let n_since = b.since(0, horizon, n_y1, n_a)?;
    let n_f = b.formerly(0, horizon - 1, n_a)?;
    let n_not_f = b.not(n_f)?;
    let target = b.and(n_since, n_not_f)?;
    Ok((b.build(), target))
}

fn make_single_child_lattice(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &dogwood_symcc::CompiledEnvBundle,
    key: &str,
    family: AxisFamily,
    child_label: &str,
    cedar_expr: &str,
) -> TemporalLattice {
    let env = env_bundle.env();
    let policy_src = format!(
        "permit(principal is {}, action == {}, resource is {}) when {{ {cedar_expr} }};",
        env.principal(),
        env.action(),
        env.resource(),
    );
    let policy = Policy::parse(None, &policy_src)
        .unwrap_or_else(|e| panic!("failed parsing predicate helper `{policy_src}`: {e}"));
    let compiled = bundle
        .compile_policy_in_env(&policy, env)
        .expect("predicate helper compilation must succeed");
    let asserts = never_matches_asserts(&compiled);
    let (match_term, enforce_prefix) = asserts
        .asserts()
        .as_slice()
        .split_last()
        .expect("compiled policy match asserts must be non-empty");
    TemporalLattice {
        key: key.to_string(),
        family,
        kind: TemporalLatticeKind::StaticTree,
        priority: DimPriority::High,
        nodes: vec![
            LatticeNode {
                id: 0,
                label: TOP_LABEL.to_string(),
                cedar_expr: None,
                parent: None,
                children: vec![1],
            },
            LatticeNode {
                id: 1,
                label: child_label.to_string(),
                cedar_expr: Some(cedar_expr.to_string()),
                parent: Some(0),
                children: Vec::new(),
            },
        ],
        compiled_terms: vec![
            None,
            Some(CompiledPredicateTerm::with_enforce(
                1,
                match_term.clone(),
                enforce_prefix.to_vec(),
            )),
        ],
    }
}

fn canonical_static_cube_set(
    res: &AccessSummaryResult,
) -> BTreeSet<(BTreeMap<String, String>, CubeStatus)> {
    res.cubes
        .iter()
        .map(|cube| {
            let source = if !cube.static_cedar_exprs.is_empty() {
                &cube.static_cedar_exprs
            } else {
                &cube.static_predicates
            };
            let preds = source
                .iter()
                .filter(|(k, v)| k.as_str() != "action" && v.trim() != TOP_LABEL)
                .map(|(k, v)| {
                    let normalized: String = v.chars().filter(|c| !c.is_whitespace()).collect();
                    (k.clone(), normalized)
                })
                .collect();
            (preds, cube.status)
        })
        .collect()
}

async fn eval_rhai_smt_concrete(
    session: &mut EnvIncrementalSession,
    script: &str,
    param_types: &[RhaiTy],
    ret_ty: &RhaiTy,
    concrete_args: &[RhaiConcreteVal],
    tag: &str,
) -> (Result<RhaiConcreteVal, String>, String, bool) {
    let RhaiCompileOutcome::Compiled(compiled) =
        compile_rhai_fn(tag, script, "evaluate", param_types, ret_ty)
    else {
        panic!("expected pure Rhai script `{script}` to compile cleanly");
    };
    let ref_val = eval_rhai_ir_concrete(&compiled, concrete_args);

    let smt_args: Vec<RhaiSmtArg> = concrete_args
        .iter()
        .map(|arg| match arg {
            RhaiConcreteVal::Int(n) => RhaiSmtArg::Int(smt_int(*n)),
            RhaiConcreteVal::Bool(b) => RhaiSmtArg::Bool(b.to_string()),
            RhaiConcreteVal::String(s) => RhaiSmtArg::String(dogwood_symcc::encoder::smt_str(s)),
            RhaiConcreteVal::Record(_) => panic!("record args unused in scalar helper"),
        })
        .collect();

    let mut em = SmtEmitter::new(1);
    let out = emit_rhai_fn_smt(&compiled, &smt_args, &mut em, tag);
    let val_sort = match ret_ty {
        RhaiTy::Int => "Int",
        RhaiTy::Bool => "Bool",
        RhaiTy::String => "String",
        RhaiTy::Record(_) => panic!("record return unused in scalar helper"),
    };
    let q_val = em.declare_const(&format!("{tag}_qv"), val_sort);
    let q_err = em.declare_const(&format!("{tag}_qe"), "Bool");
    em.assert(format!("(= {q_val} {})", out.val_smt));
    em.assert(format!("(= {q_err} {})", out.err_smt));
    let queries = vec![q_val.clone(), q_err.clone()];

    let res = session
        .check_scoped(&em.lines, &[], &queries, false, CoreValidity::Unbounded)
        .await
        .expect("cvc5 evaluation of compiled Rhai SMT must succeed");
    let IncrementalCheckResult::Sat {
        extracted_values, ..
    } = res
    else {
        panic!("expected SAT evaluating ground Rhai script `{script}`, got {res:?}");
    };
    let map: BTreeMap<String, String> = extracted_values.into_iter().collect();
    let smt_val = map.get(&q_val).expect("missing extracted Rhai val").clone();
    let smt_err = parse_smt_bool(map.get(&q_err).expect("missing extracted Rhai err"));
    (ref_val, smt_val, smt_err)
}

// ---------------------------------------------------------------------------
// 1. P0: 61-power binary carry, i64::MIN delta, 09a ConvexBox, 3-sig box
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p0_binary_carry_61_power_never_falsely_proved_and_i64_min_delta() {
    assert_eq!(I64_MIN_ABS_U64, 1u64 << 63);
    assert!(I64_MIN_ABS_U64 > i64::MAX as u64);
    assert_eq!(
        u128::from(I64_MIN_ABS_U64),
        i128::from(i64::MIN).unsigned_abs()
    );
    // Sound integer-cone bound for d=5, delta=2^63 is 680 (never the unsound literal-shrunk 50).
    assert_eq!(compute_integer_cone_j(5, 1), 50);
    assert_eq!(compute_integer_cone_j(5, I64_MIN_ABS_U64), 680);

    // Build a real Dogwood Sum + Count policy inspired by Professor's 61-power binary-carry
    // counterexample where the only integer literal in the temporal leaf is `0`.
    let mut input_fields = String::from("x: Long,\ntarget: Long,\ntargetCount: Long,\n");
    for i in 0..61 {
        let _ = writeln!(input_fields, "p{i}: Long,");
    }
    let carry_schema = format!(
        r#"
        namespace Owl {{
            entity Gateway;
            entity Agent;
            action "Emit" appliesTo {{
                principal: [Agent],
                resource: [Gateway],
                context: {{
                    input: {{
                        {input_fields}
                    }},
                }},
            }};
        }}
        "#
    );
    let indices: Vec<usize> = (0..61).collect();
    let neq_chain = build_balanced_neq_expr(&indices);
    let carry_policy = format!(
        r#"
        permit (
            principal is Owl::Agent,
            action == Owl::Action::"Emit",
            resource is Owl::Gateway
        )
        when temporal {{
            exists (total: Long). (
                (sum x for (x: Long), (t: Timepoint). where (
                    formerly within 60s (
                        Owl::Action::"Emit"::request{{ input.x: x }}
                        && x > 0
                        && !{neq_chain}
                        && tp(t)
                    )
                )) == total
                && total == context.input.target
            )
            && exists (cnt: Long). (
                (count for (t: Timepoint). where (
                    formerly within 60s (Owl::Action::"Emit"::request{{}} && tp(t))
                )) == cnt
                && cnt == context.input.targetCount
            )
        }};
        "#
    );

    let mut legacy_shrink_cfg = AnalysisConfig::default();
    legacy_shrink_cfg.tier2.shrink_delta_from_literals = true;
    legacy_shrink_cfg.tier2.enable_convex_box_bound = true;

    let carry_bundle = compile_bundle(
        &carry_schema,
        UNPINNED_REQUEST_EVENTS,
        &carry_policy,
        &legacy_shrink_cfg,
    );
    let box_info = derive_proven_sum_field_bounds(carry_bundle.executable_leaves());
    assert!(
        box_info.q_cell_base > MAX_CONVEX_BOX_Q_CELL,
        "61 symbolic membership comparisons must exceed ConvexBox q_cell cap, got {} (box_info={box_info:?})",
        box_info.q_cell_base
    );

    let carry_cert =
        classify_bundle(&carry_bundle, &legacy_shrink_cfg).expect("carry bundle classification");
    assert_eq!(carry_cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(
        carry_cert.fragment,
        Some(DecidableFragment::FlatMultiplicity)
    );
    let carry_sched = carry_cert
        .slot_schedule
        .as_ref()
        .expect("flat multiplicity must carry slot schedule");
    assert_ne!(carry_sched.delta_bound, 1);
    assert_eq!(carry_sched.delta_bound, I64_MIN_ABS_U64);
    assert_ne!(carry_sched.full_slots_j, 50);
    assert!(
        carry_sched.full_slots_j >= 61,
        "expected >= 61 slots for 61-power binary carry, got {}",
        carry_sched.full_slots_j
    );
    assert_eq!(carry_sched.full_slots_j, 680);
    assert!(matches!(
        carry_cert.bound_certificate,
        Some(BoundCertificate::IntegerCone {
            delta_cert,
            full_slots_j: 680,
            ..
        }) if delta_cert == I64_MIN_ABS_U64
    ));

    // Fixture `09a_sum_quota_guard`: ConvexBox enabled vs disabled.
    let mut cfg_box = AnalysisConfig::default();
    cfg_box.tier2.enable_convex_box_bound = true;
    cfg_box.tier2.shrink_delta_from_literals = true;
    let bundle_09a = load_fixture_bundle("09_full_operator_matrix/09a_sum_quota_guard", &cfg_box);
    let cert_box = classify_bundle(&bundle_09a, &cfg_box).expect("09a box classification");
    let sched_box = cert_box
        .slot_schedule
        .as_ref()
        .expect("09a must produce slot schedule");
    assert_eq!(sched_box.delta_bound, I64_MIN_ABS_U64);
    assert!(
        sched_box.full_slots_j <= 32,
        "09a ConvexBox full_slots_j must be <= 32, got {}",
        sched_box.full_slots_j
    );
    assert!(matches!(
        cert_box.bound_certificate,
        Some(BoundCertificate::ConvexBox {
            delta_cert,
            full_slots_j,
            ..
        }) if delta_cert == I64_MIN_ABS_U64 && full_slots_j <= 32
    ));

    // Real cvc5 query on `09a_sum_quota_guard` confirms allow witness replays natively.
    let res_09a = check_always_denies(&bundle_09a, &cfg_box)
        .await
        .expect("09a check_always_denies must succeed");
    match res_09a {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("expected VerifiedReplay counterexample for 09a, got {other:?}"),
    }

    let mut cfg_cone = AnalysisConfig::default();
    cfg_cone.tier2.enable_convex_box_bound = false;
    let cert_cone = classify_bundle(&bundle_09a, &cfg_cone).expect("09a cone classification");
    let sched_cone = cert_cone
        .slot_schedule
        .as_ref()
        .expect("09a cone must produce slot schedule");
    assert_eq!(sched_cone.delta_bound, I64_MIN_ABS_U64);
    assert!(
        sched_cone.full_slots_j >= 500,
        "09a IntegerCone fallback full_slots_j must be >= 500, got {}",
        sched_cone.full_slots_j
    );
    assert!(matches!(
        cert_cone.bound_certificate,
        Some(BoundCertificate::IntegerCone {
            delta_cert,
            full_slots_j,
            ..
        }) if delta_cert == I64_MIN_ABS_U64 && full_slots_j >= 500
    ));

    // Professor's 3-signature single-point box counterexample (S1: x=1, S2: x=2, S3: x=4, sum=7).
    let mut three_sig_analysis = ConvexBoxAnalysis {
        sum_feature_count: 1,
        proven_sum_bounds: vec![(0, 4)],
        box_eligible: true,
        ..ConvexBoxAnalysis::default()
    };
    for act in ["S1", "S2", "S3"] {
        let fk = SumFieldKey {
            namespace: vec!["Owl".to_string(), "Action".to_string()],
            action: act.to_string(),
            kind: "request".to_string(),
            field_path: vec!["input".to_string(), "x".to_string()],
        };
        let sk = (fk.namespace.clone(), fk.action.clone(), fk.kind.clone());
        three_sig_analysis.distinct_sum_fields.insert(fk);
        three_sig_analysis
            .sum_fields_per_sig
            .entry(sk)
            .or_default()
            .insert(vec!["input".to_string(), "x".to_string()]);
    }
    let three_sig_spec = QueryContributionSpec {
        bucket_count: 1,
        exists_count_features: 0,
        sum_features: 1,
        side_count: 1,
        extra_features: 0,
        distinct_signature_count: 3,
        has_distinct_value_agg: false,
        proven_sum_bounds: vec![(0, 4)],
    };
    let three_sig_bound = compute_sound_flat_bound(&three_sig_spec, &three_sig_analysis);
    assert!(
        three_sig_bound.full_slots_j >= 3,
        "3-signature single-point box must never merge below 3 slots, got {}",
        three_sig_bound.full_slots_j
    );
    assert_eq!(three_sig_bound.j_box, Some(6));
    assert!(matches!(
        three_sig_bound.certificate,
        BoundCertificate::ConvexBox {
            realizable_classes: 3,
            max_sum_fields_per_class: 1,
            j_box: 6,
            ..
        }
    ));

    // End-to-end 3-signature Dogwood policy: S1(x=1) + S2(x=2) + S3(x=4) == 7 requires 3 events.
    let three_sig_schema = r#"
    namespace Owl {
        entity Gateway;
        entity Agent;
        action "S1" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { x: Long } } };
        action "S2" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { x: Long } } };
        action "S3" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { x: Long } } };
        action "Check" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    }
    "#;
    let three_sig_policy = r#"
    permit (
        principal is Owl::Agent,
        action == Owl::Action::"Check",
        resource is Owl::Gateway
    )
    when temporal {
        exists (s1: Long). (
            (sum x for (x: Long), (t: Timepoint). where (
                formerly within 1h (
                    Owl::Action::"S1"::request{ input.x: x } && x == 1 && tp(t)
                )
            )) == s1 && s1 == 1
        )
        && exists (s2: Long). (
            (sum x for (x: Long), (t: Timepoint). where (
                formerly within 1h (
                    Owl::Action::"S2"::request{ input.x: x } && x == 2 && tp(t)
                )
            )) == s2 && s2 == 2
        )
        && exists (s3: Long). (
            (sum x for (x: Long), (t: Timepoint). where (
                formerly within 1h (
                    Owl::Action::"S3"::request{ input.x: x } && x == 4 && tp(t)
                )
            )) == s3 && s3 == 4
        )
        && exists (c1: Long). (
            (count_within(1h, Owl::Action::"S1"::request{})) == c1 && c1 <= 1
        )
        && exists (c2: Long). (
            (count_within(1h, Owl::Action::"S2"::request{})) == c2 && c2 <= 1
        )
        && exists (c3: Long). (
            (count_within(1h, Owl::Action::"S3"::request{})) == c3 && c3 <= 1
        )
    };
    "#;
    let cfg_default = AnalysisConfig::default();
    let three_bundle = compile_bundle(
        three_sig_schema,
        UNPINNED_REQUEST_EVENTS,
        three_sig_policy,
        &cfg_default,
    );
    let three_res = check_always_denies(&three_bundle, &cfg_default)
        .await
        .expect("3-signature check_always_denies must succeed");
    match three_res {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            let hist_actions: BTreeSet<&str> =
                witness.events.iter().map(|ev| ev.action.as_str()).collect();
            assert!(hist_actions.iter().any(|a| a.contains("S1")));
            assert!(hist_actions.iter().any(|a| a.contains("S2")));
            assert!(hist_actions.iter().any(|a| a.contains("S3")));
            assert!(witness.events.len() >= 4);
        }
        other => panic!("expected VerifiedReplay for 1+2+4=7 3-sig policy, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 2. P0: Honest ProofScope domain narrowing, max_phys_history, schedule, 6 Greenlight verdicts
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p0_honest_proof_scope_domain_max_phys_and_schedule() {
    let permit_all_policy = "permit(principal, action, resource);";
    let base_cfg = AnalysisConfig::default();
    let permit_all = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        permit_all_policy,
        &base_cfg,
    );

    // TypedImageDomain stays un-narrowed (`requested_domain == None`).
    let allow_typed = check_always_allows(&permit_all, &base_cfg)
        .await
        .expect("always_allows on TypedImageDomain");
    let CheckOutcome::Proved { scope: typed_scope } = &allow_typed else {
        panic!("permit-all must be Proved, got {allow_typed:?}");
    };
    assert_eq!(typed_scope.domain, QueryDomain::TypedImageDomain);
    assert_eq!(typed_scope.requested_domain, None);
    assert!(!domain_was_narrowed(QueryDomain::TypedImageDomain));

    // RequestDomain and SubmitDomain MUST record `domain == TypedImageDomain` and set `requested_domain`.
    for requested in [QueryDomain::SubmitDomain, QueryDomain::RequestDomain] {
        assert!(domain_was_narrowed(requested));
        assert_eq!(
            effective_symbolic_domain(requested),
            QueryDomain::TypedImageDomain
        );
        let cfg = AnalysisConfig {
            domain: requested,
            ..AnalysisConfig::default()
        };
        let allow_out = check_always_allows(&permit_all, &cfg)
            .await
            .expect("always_allows under widened domain");
        match allow_out {
            CheckOutcome::Proved { scope } => {
                assert_eq!(scope.domain, QueryDomain::TypedImageDomain);
                assert_eq!(scope.requested_domain, Some(requested));
            }
            other => panic!("expected Proved for {requested:?}, got {other:?}"),
        }
        let err_out = check_never_errors(&permit_all, &cfg)
            .await
            .expect("never_errors under widened domain");
        match err_out {
            CheckOutcome::Proved { scope } => {
                assert_eq!(scope.domain, QueryDomain::TypedImageDomain);
                assert_eq!(scope.requested_domain, Some(requested));
            }
            other => panic!("expected Proved for never_errors under {requested:?}, got {other:?}"),
        }
    }

    // Custom `max_phys_history` is stamped onto Tier-1 / Tier-2 proofs, and `0` blocks a 2-event history.
    let two_approvals_policy = r#"
    permit (
        principal is Owl::Agent,
        action == Owl::Action::"Transfer",
        resource is Owl::Gateway
    )
    when temporal {
        exists (c: Long). (
            (count_within(1h, Owl::Action::"Approve"::request{})) == c
            && c >= 2
        )
    };
    "#;
    let contra_count_policy = r#"
    permit (
        principal is Owl::Agent,
        action == Owl::Action::"Transfer",
        resource is Owl::Gateway
    )
    when temporal {
        exists (c: Long). (
            (count_within(1h, Owl::Action::"Approve"::request{})) == c
            && (c >= 2 && c <= 1)
        )
    };
    "#;

    let mut cfg_42 = AnalysisConfig::default();
    cfg_42.tier2.max_phys_history = 42;
    let contra_bundle = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        contra_count_policy,
        &cfg_42,
    );
    let contra_out = check_always_denies(&contra_bundle, &cfg_42)
        .await
        .expect("contradictory count check");
    match contra_out {
        CheckOutcome::Proved { scope } => {
            assert!(matches!(
                scope.tier_used,
                TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable
            ));
            assert_eq!(scope.max_phys_history, Some(42));
            assert_eq!(scope.history_bound, None);
            assert!(scope.is_phys_history_restricted());
            assert!(!scope.is_unbounded_global_proof());
        }
        other => panic!("expected Proved with max_phys_history=42, got {other:?}"),
    }

    let mut cfg_zero_phys = AnalysisConfig::default();
    cfg_zero_phys.tier2.max_phys_history = 0;
    let two_app_bundle = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        two_approvals_policy,
        &base_cfg,
    );
    let blocked_by_zero = check_always_denies(&two_app_bundle, &cfg_zero_phys)
        .await
        .expect("check with max_phys_history=0");
    match blocked_by_zero {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.max_phys_history, Some(0));
            assert!(matches!(
                scope.tier_used,
                TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable
            ));
            assert!(scope.is_phys_history_restricted());
            assert!(!scope.is_unbounded_global_proof());
        }
        other => panic!("max_phys_history=0 must reject 2-event history, got {other:?}"),
    }

    let allowed_default = check_always_denies(&two_app_bundle, &base_cfg)
        .await
        .expect("check with default max_phys_history");
    let cex_witness = match allowed_default {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(witness.events.len() >= 3);
            witness
        }
        other => panic!("default max_phys_history must allow 2-event witness, got {other:?}"),
    };

    // `compare_bundles` under `LiveUpdate { switch_at: 3 }` records exact schedule in `ProofScope`.
    let p_5m = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when temporal { formerly within 5m Owl::Action::"Approve"::request{} };
        "#,
        &base_cfg,
    );
    let p_10m = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when temporal { formerly within 10m Owl::Action::"Approve"::request{} };
        "#,
        &base_cfg,
    );
    let live_sched = DeploymentSchedule::LiveUpdate { switch_at: 3 };
    let live_rep = compare_bundles(
        &p_5m,
        &p_10m,
        ComparisonKind::Implies,
        live_sched,
        &base_cfg,
    )
    .await
    .expect("compare_bundles under LiveUpdate { switch_at: 3 }");
    assert!(
        live_rep.passed,
        "5m should imply 10m under LiveUpdate: {live_rep}"
    );
    let transfer_entry = live_rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("Transfer env outcome must exist");
    match &transfer_entry.outcome {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.schedule, live_sched);
        }
        other => panic!("expected Proved with LiveUpdate schedule, got {other:?}"),
    }

    // All 6 official AWS Greenlight verdict mappings + spelling-sensitivity detector.
    let spelling_bundle = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when { context.input.tag == "approved-v1" };
        "#,
        &base_cfg,
    );
    assert!(!detect_policy_spelling_sensitivity(&permit_all));
    assert!(detect_policy_spelling_sensitivity(&spelling_bundle));

    let bounded_proved = CheckOutcome::Proved {
        scope: ProofScope::from_config(
            &base_cfg,
            ProviderModelTier::None,
            TierLevel::Tier3BoundedK(8),
        ),
    };
    let sym_sat = CheckOutcome::SymbolicSat {
        scope: ProofScope::from_config(
            &base_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        ),
        required_len: 50_000,
        reason: "exceeds replay budget".to_string(),
        witness: None,
    };
    let cex = CheckOutcome::Counterexample {
        witness: cex_witness,
    };
    let unknown = CheckOutcome::Unknown {
        reason: "solver timeout".to_string(),
    };

    assert_eq!(
        map_to_greenlight_verdict(&allow_typed, false, false, false),
        GreenlightVerdict::Verified
    );
    assert_eq!(
        map_to_greenlight_verdict(&allow_typed, false, true, false),
        GreenlightVerdict::VerifiedAssuming
    );
    assert_eq!(
        map_to_greenlight_verdict(&sym_sat, true, false, false),
        GreenlightVerdict::VerifiedNotReplayed
    );
    assert_eq!(
        map_to_greenlight_verdict(
            &allow_typed,
            false,
            false,
            detect_policy_spelling_sensitivity(&spelling_bundle)
        ),
        GreenlightVerdict::HoldsOnlyForTheseSpellings
    );
    assert_eq!(
        map_to_greenlight_verdict(&cex, false, false, false),
        GreenlightVerdict::NotVerified
    );
    assert_eq!(
        map_to_greenlight_verdict(&allow_typed, true, false, false),
        GreenlightVerdict::NotVerified
    );
    assert_eq!(
        map_to_greenlight_verdict(&cex, true, false, false),
        GreenlightVerdict::Verified
    );
    assert_eq!(
        map_to_greenlight_verdict(&cex, true, true, false),
        GreenlightVerdict::VerifiedAssuming
    );
    // Bounded Tier-3 proof MUST map to `Inconclusive`, NEVER `Verified`.
    assert_eq!(
        map_to_greenlight_verdict(&bounded_proved, false, false, false),
        GreenlightVerdict::Inconclusive
    );
    assert_eq!(
        map_to_greenlight_verdict(&bounded_proved, true, false, false),
        GreenlightVerdict::Inconclusive
    );
    assert_eq!(
        map_to_greenlight_verdict(&sym_sat, false, false, false),
        GreenlightVerdict::Inconclusive
    );
    assert_eq!(
        map_to_greenlight_verdict(&unknown, false, false, false),
        GreenlightVerdict::Inconclusive
    );
    assert_eq!(GreenlightVerdict::Verified.to_string(), "Verified");
    assert_eq!(
        GreenlightVerdict::VerifiedAssuming.to_string(),
        "Verified, assuming"
    );
    assert_eq!(
        GreenlightVerdict::VerifiedNotReplayed.to_string(),
        "Verified, not replayed"
    );
    assert_eq!(
        GreenlightVerdict::HoldsOnlyForTheseSpellings.to_string(),
        "Holds only for these spellings"
    );
    assert_eq!(GreenlightVerdict::NotVerified.to_string(), "Not verified");
    assert_eq!(GreenlightVerdict::Inconclusive.to_string(), "Inconclusive");
}

// ---------------------------------------------------------------------------
// 3. P1: F_mem0 end-to-end 24h approval, out-of-window blocker, 24->72 DAG, LiveUpdate, Arrival
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p1_mem0_end_to_end_unbounded_approval_and_adversarial_counterexamples() {
    let cfg = AnalysisConfig::default();
    let p_5m = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit (
            principal is Owl::Agent,
            action == Owl::Action::"Transfer",
            resource is Owl::Gateway
        )
        when temporal {
            !Owl::Action::"Revoke"::request{} since within 5m Owl::Action::"Approve"::request{}
        };
        "#,
        &cfg,
    );
    let p_24h = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit (
            principal is Owl::Agent,
            action == Owl::Action::"Transfer",
            resource is Owl::Gateway
        )
        when temporal {
            !Owl::Action::"Revoke"::request{} since within 24h Owl::Action::"Approve"::request{}
        };
        "#,
        &cfg,
    );

    let cert_24h = classify_bundle(&p_24h, &cfg).expect("24h approval classification");
    assert_eq!(cert_24h.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(
        cert_24h.fragment,
        Some(DecidableFragment::SmallTraceMem0 {
            expanded_occurrences_m: 1,
            switch_offset_s: 0,
            complete_k: 1,
        })
    );

    // SAT: `check_always_denies` produces a native `VerifiedReplay` counterexample.
    let sat_out = check_always_denies(&p_24h, &cfg)
        .await
        .expect("24h approval check_always_denies");
    match sat_out {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("expected VerifiedReplay counterexample for 24h approval, got {other:?}"),
    }

    // UNSAT: `5m => 24h` is unbounded `Proved` (Tier-2 or Tier-1, NOT Tier3BoundedK).
    let implies_rep = check_implies(&p_5m, &p_24h, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("5m => 24h check_implies");
    assert!(
        implies_rep.passed,
        "5m approval must imply 24h approval: {implies_rep}"
    );
    let t_out = implies_rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("Transfer env outcome");
    match &t_out.outcome {
        CheckOutcome::Proved { scope } => {
            assert!(matches!(
                scope.tier_used,
                TierLevel::Tier2ExactDecidable | TierLevel::Tier1AbstractOver
            ));
            assert_eq!(scope.history_bound, None);
        }
        other => panic!("expected unbounded Proved for 5m => 24h, got {other:?}"),
    }

    // Out-of-window blocker maintaining negative `since` under local `Partitioned` + `Arrival`.
    // `Approve` is inside 5s, no `Revoke` is inside 5s, yet `!((!Revoke) since within 5s Approve)`
    // holds via a `Revoke` event placed between `Approve` and `Transfer` at an out-of-window timestamp.
    let blocker_policy = r#"
    permit (
        principal is Owl::Agent,
        action == Owl::Action::"Transfer",
        resource is Owl::Gateway
    )
    when temporal {
        formerly within 5s Owl::Action::"Approve"::request{}
        && !(formerly within 5s Owl::Action::"Revoke"::request{})
        && !(!Owl::Action::"Revoke"::request{} since within 5s Owl::Action::"Approve"::request{})
    };
    "#;
    let arrival_part_cfg = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        engine_mode: EngineMode::Partitioned,
        ..AnalysisConfig::default()
    };
    let blocker_arrival = compile_bundle(
        APPROVAL_SCHEMA,
        PINNED_REQUEST_EVENTS,
        blocker_policy,
        &arrival_part_cfg,
    );
    let blocker_cert =
        classify_bundle(&blocker_arrival, &arrival_part_cfg).expect("blocker mem0 classification");
    assert_eq!(blocker_cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(
        blocker_cert.fragment,
        Some(DecidableFragment::SmallTraceMem0 {
            expanded_occurrences_m: 2,
            switch_offset_s: 0,
            complete_k: 2,
        })
    );
    let blocker_sat = check_always_denies(&blocker_arrival, &arrival_part_cfg)
        .await
        .expect("out-of-window blocker SAT check under Arrival + Partitioned");
    match blocker_sat {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            let cur_ts = witness.events.last().expect("terminal event").timestamp;
            let app_idx = witness
                .events
                .iter()
                .position(|ev| ev.action.contains("Approve"))
                .expect("witness must include Approve anchor");
            let has_oow_revoke = witness.events.iter().enumerate().any(|(idx, ev)| {
                if !ev.action.contains("Revoke") || idx <= app_idx {
                    return false;
                }
                let age = i128::from(cur_ts) - i128::from(ev.timestamp);
                !(0..=5).contains(&age)
            });
            assert!(
                has_oow_revoke,
                "expected an out-of-window Revoke blocking negative `since`, got:\n{witness}"
            );
        }
        other => panic!("expected VerifiedReplay out-of-window blocker, got {other:?}"),
    }

    // Same policy under monotone `Nondecreasing` + `Partitioned` MUST be unbounded `Proved` (UNSAT).
    let mono_part_cfg = AnalysisConfig {
        clock: ClockDiscipline::Nondecreasing,
        engine_mode: EngineMode::Partitioned,
        ..AnalysisConfig::default()
    };
    let blocker_mono = compile_bundle(
        APPROVAL_SCHEMA,
        PINNED_REQUEST_EVENTS,
        blocker_policy,
        &mono_part_cfg,
    );
    let blocker_unsat = check_always_denies(&blocker_mono, &mono_part_cfg)
        .await
        .expect("out-of-window blocker impossible under Nondecreasing");
    match blocker_unsat {
        CheckOutcome::Proved { scope } => {
            assert!(matches!(
                scope.tier_used,
                TierLevel::Tier2ExactDecidable | TierLevel::Tier1AbstractOver
            ));
            assert_eq!(scope.history_bound, None);
        }
        other => panic!("expected unbounded Proved under Nondecreasing, got {other:?}"),
    }

    // Professor's 24 DAG nodes -> 72 history points counterexample.
    let sp = dummy_span();
    let top_true = Condition {
        span: sp,
        kind: ConditionKind::Comparison {
            op: CmpOp::Eq,
            left: TemporalTerm::Integer(1),
            right: TemporalTerm::Integer(1),
        },
    };
    let mut chain_d = top_true;
    for _ in 0..8 {
        chain_d = Condition {
            span: sp,
            kind: ConditionKind::Previous {
                within: WithinSpec::Concrete(Interval {
                    amount: 1,
                    unit: TimeUnit::Seconds,
                }),
                body: Box::new(chain_d),
            },
        };
    }
    let mut dag_formula: Option<Condition> = None;
    for j in 1..=8i64 {
        let aj = Condition {
            span: sp,
            kind: ConditionKind::Predicate(Predicate {
                span: sp,
                namespace: vec!["Owl".to_string(), "Action".to_string()],
                action: format!("A{j}"),
                kind: "request".to_string(),
                args: Vec::new(),
            }),
        };
        let pos_branch = Condition {
            span: sp,
            kind: ConditionKind::Formerly {
                within: WithinSpec::Concrete(Interval {
                    amount: 10 * j,
                    unit: TimeUnit::Seconds,
                }),
                body: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::And {
                        left: Box::new(aj.clone()),
                        right: Box::new(chain_d.clone()),
                    },
                }),
            },
        };
        let neg_branch = Condition {
            span: sp,
            kind: ConditionKind::Not {
                inner: Box::new(Condition {
                    span: sp,
                    kind: ConditionKind::Formerly {
                        within: WithinSpec::Concrete(Interval {
                            amount: 10 * j - 1,
                            unit: TimeUnit::Seconds,
                        }),
                        body: Box::new(aj),
                    },
                }),
            },
        };
        let conj = Condition {
            span: sp,
            kind: ConditionKind::And {
                left: Box::new(pos_branch),
                right: Box::new(neg_branch),
            },
        };
        dag_formula = Some(match dag_formula {
            None => conj,
            Some(acc) => Condition {
                span: sp,
                kind: ConditionKind::And {
                    left: Box::new(acc),
                    right: Box::new(conj),
                },
            },
        });
    }
    let full_dag = dag_formula.expect("non-empty 8-branch DAG formula");
    let cost = mem0_condition_cost(&full_dag, true).expect("DAG formula is inside F_mem0");
    let raw_occ = mem0_ast_occurrence_count(&full_dag, true).expect("DAG formula raw occurrences");
    assert_eq!(cost, 72);
    assert_ne!(cost, 24);
    assert_ne!(cost, 49);
    assert_eq!(raw_occ, 80);
    assert!(raw_occ >= cost);

    // Professor's `LiveUpdate { switch_at: 5 }` counterexample: single `formerly` -> `complete_k >= 6`.
    let old_deny = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"forbid(principal, action == Owl::Action::"Transfer", resource);"#,
        &cfg,
    );
    let new_formerly = compile_bundle(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when temporal { formerly within 1h Owl::Action::"Approve"::request{} };
        "#,
        &cfg,
    );
    let live_5 = DeploymentSchedule::LiveUpdate { switch_at: 5 };
    let (lhs_pols, rhs_pols) =
        scan_comparison_leaf_polarities(&new_formerly, &old_deny, ComparisonKind::Implies);
    let mem0_live = classify_mem0_pair(
        &new_formerly,
        &old_deny,
        &lhs_pols,
        &rhs_pols,
        false,
        false,
        live_5,
        &cfg,
        cfg.tier2.mem0_complete_k_cap,
    )
    .expect("single formerly under LiveUpdate belongs to F_mem0 with offset");
    assert_eq!(mem0_live.expanded_occurrences_m, 1);
    assert_eq!(mem0_live.switch_offset_s, 5);
    assert!(mem0_live.complete_k >= 6);
    assert_eq!(mem0_live.complete_k, 6);

    let pair_cert = classify_bundles_pair_for_query(
        &new_formerly,
        &old_deny,
        None,
        ComparisonKind::Implies,
        live_5,
        &cfg,
    )
    .expect("dual bundle classification under LiveUpdate");
    assert_eq!(
        pair_cert.fragment,
        Some(DecidableFragment::SmallTraceMem0 {
            expanded_occurrences_m: 1,
            switch_offset_s: 5,
            complete_k: 6,
        })
    );

    // `Arrival + Global` with non-empty partition keys rejects `F_mem0`; `Arrival + Partitioned` accepts.
    let arrival_global_cfg = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        engine_mode: EngineMode::Global,
        ..AnalysisConfig::default()
    };
    let pinned_since_src = r#"
    permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
    when temporal {
        !Owl::Action::"Revoke"::request{} since within 10m Owl::Action::"Approve"::request{}
    };
    "#;
    let pinned_global = compile_bundle(
        APPROVAL_SCHEMA,
        PINNED_REQUEST_EVENTS,
        pinned_since_src,
        &arrival_global_cfg,
    );
    let global_pols = all_leaves_bipolar(pinned_global.executable_leaves());
    assert_eq!(
        classify_mem0_single(&pinned_global, &global_pols, true, &arrival_global_cfg, 64),
        Err(Mem0RejectReason::ArrivalGlobalRelativized)
    );

    let pinned_part = compile_bundle(
        APPROVAL_SCHEMA,
        PINNED_REQUEST_EVENTS,
        pinned_since_src,
        &arrival_part_cfg,
    );
    let part_pols = all_leaves_bipolar(pinned_part.executable_leaves());
    let part_ok = classify_mem0_single(&pinned_part, &part_pols, true, &arrival_part_cfg, 64)
        .expect("Arrival + Partitioned must accept local F_mem0");
    assert_eq!(part_ok.complete_k, 1);
}

// ---------------------------------------------------------------------------
// 4. P3: 24h clock monitor, 86,401 forced chain, discontinuous {1,3}, b-recency & b-LRU
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p3_clock_monitor_24h_unbounded_and_86401_forced_chain_e2e() {
    // Clock count & node count invariant between 1h (3600s) and 24h (86400s); O(m log H) state bits.
    let (p_1h, _) =
        build_forced_long_chain(3_600, ClockDiscipline::Nondecreasing).expect("1h monitor build");
    let (p_24h, _) =
        build_forced_long_chain(86_400, ClockDiscipline::Nondecreasing).expect("24h monitor build");
    let s_1h = p_1h.stats();
    let s_24h = p_24h.stats();
    assert_eq!(s_1h.num_clocks, s_24h.num_clocks);
    assert_eq!(s_1h.num_nodes, s_24h.num_nodes);
    assert_eq!(s_1h.num_bool_bits, s_24h.num_bool_bits);
    assert_eq!(s_1h.num_clocks, 3);
    assert!(s_24h.estimated_state_bits > s_1h.estimated_state_bits);
    assert!(s_24h.estimated_state_bits - s_1h.estimated_state_bits <= 16);
    assert!(s_24h.estimated_state_bits < 64);

    // End-to-end real Dogwood nested past MTL[0, 24h] routing to `PropositionalClockMonitor`.
    let mtl_schema = r#"
    namespace Owl {
        entity Gateway;
        entity Agent;
        action "Approve" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        action "Tick" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        action "Transfer" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    }
    "#;
    let cfg = AnalysisConfig::default();

    // 1h vs 24h compiled Dogwood bundles keep identical clock and node counts.
    let make_nested_policy = |window: &str, extra: &str| {
        format!(
            r#"
            permit (
                principal is Owl::Agent,
                action == Owl::Action::"Transfer",
                resource is Owl::Gateway
            )
            when temporal {{
                (
                    (previous within 1s (!(!(Owl::Action::"Tick"::request{{}}) && !(Owl::Action::"Approve"::request{{}}))))
                    since within {window}
                    Owl::Action::"Approve"::request{{}}
                )
                {extra}
            }};
            "#
        )
    };
    let b_1h = compile_bundle(
        mtl_schema,
        UNPINNED_REQUEST_EVENTS,
        &make_nested_policy("1h", ""),
        &cfg,
    );
    let b_24h_sat = compile_bundle(
        mtl_schema,
        UNPINNED_REQUEST_EVENTS,
        &make_nested_policy("24h", ""),
        &cfg,
    );
    let u_1h = EventUniverse::build(&[&b_1h], env_for_action(&b_1h, "Transfer").env());
    let u_24h = EventUniverse::build(&[&b_24h_sat], env_for_action(&b_24h_sat, "Transfer").env());
    let cm_1h = compile_conditions_to_monitor(&[b_1h.executable_leaves()], &u_1h, &cfg)
        .expect("1h Dogwood bundle compiles to clock monitor");
    let cm_24h = compile_conditions_to_monitor(&[b_24h_sat.executable_leaves()], &u_24h, &cfg)
        .expect("24h Dogwood bundle compiles to clock monitor");
    assert_eq!(cm_1h.stats.num_clocks, cm_24h.stats.num_clocks);
    assert_eq!(cm_1h.stats.num_nodes, cm_24h.stats.num_nodes);
    assert!(cm_24h.stats.estimated_state_bits > cm_1h.stats.estimated_state_bits);

    // Confirm classifier genuinely picks `DecidableFragment::PropositionalClockMonitor` (not F_mem0).
    let pols_sat = all_leaves_bipolar(b_24h_sat.executable_leaves());
    let cert_sat = classify_bundle_for_query(&b_24h_sat, Some(&u_24h), &pols_sat, &cfg)
        .expect("24h nested MTL classification");
    assert_eq!(cert_sat.tier, TierLevel::Tier2ExactDecidable);
    assert!(matches!(
        cert_sat.fragment,
        Some(DecidableFragment::PropositionalClockMonitor { .. })
    ));

    // SAT short witness -> `VerifiedReplay` counterexample (Approve@0, Transfer@1).
    let sat_out = check_always_denies(&b_24h_sat, &cfg)
        .await
        .expect("24h nested MTL SAT query");
    match sat_out {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("expected VerifiedReplay counterexample for nested 24h MTL, got {other:?}"),
    }

    // SAT forced 86,401-event witness -> `SymbolicSat` with exact `required_len == 86_401`.
    let b_24h_forced = compile_bundle(
        mtl_schema,
        UNPINNED_REQUEST_EVENTS,
        &make_nested_policy(
            "24h",
            r#"&& !(formerly within 86399s Owl::Action::"Approve"::request{})"#,
        ),
        &cfg,
    );
    let forced_out = check_always_denies(&b_24h_forced, &cfg)
        .await
        .expect("24h forced chain end-to-end query");
    match forced_out {
        CheckOutcome::SymbolicSat { required_len, .. } => {
            assert_eq!(required_len, 86_401);
        }
        other => panic!("expected SymbolicSat(required_len=86401), got {other:?}"),
    }

    // UNSAT at 24h: `(Y_1(...) S_24h Approve) && !F_24h Approve` -> unbounded `Proved` (Tier-2).
    let b_24h_unsat = compile_bundle(
        mtl_schema,
        UNPINNED_REQUEST_EVENTS,
        &make_nested_policy(
            "24h",
            r#"&& !(formerly within 24h Owl::Action::"Approve"::request{})"#,
        ),
        &cfg,
    );
    let u_unsat = EventUniverse::build(
        &[&b_24h_unsat],
        env_for_action(&b_24h_unsat, "Transfer").env(),
    );
    let pols_unsat = all_leaves_bipolar(b_24h_unsat.executable_leaves());
    let cert_unsat = classify_bundle_for_query(&b_24h_unsat, Some(&u_unsat), &pols_unsat, &cfg)
        .expect("24h nested MTL UNSAT classification");
    assert!(matches!(
        cert_unsat.fragment,
        Some(DecidableFragment::PropositionalClockMonitor { .. })
    ));
    let unsat_out = check_always_denies(&b_24h_unsat, &cfg)
        .await
        .expect("24h nested MTL UNSAT query");
    match unsat_out {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert_eq!(scope.history_bound, None);
        }
        other => panic!("expected unbounded Tier2ExactDecidable Proved at 24h, got {other:?}"),
    }

    // Professor's forced long trace `((Y_1 true) S_{86400} A) && !F_{86399} A` under both clocks.
    let search_cfg = MonitorSearchConfig::default();
    for clock in [ClockDiscipline::Nondecreasing, ClockDiscipline::StrictTicks] {
        let (prog, target) = build_forced_long_chain(86_400, clock).expect("86400 monitor build");
        let started = Instant::now();
        let res = check_monitor_target(
            &prog,
            &prog.alphabet,
            &TargetEvalMode::CustomNode(target),
            &search_cfg,
        );
        let elapsed = started.elapsed();
        assert!(
            elapsed.as_secs() < 5,
            "86401 macro-accelerated reachability for {clock:?} took too long: {elapsed:?}"
        );
        match res {
            MonitorSearchResult::Reachable {
                segments,
                total_events,
                macro_used,
                ..
            } => {
                assert_eq!(total_events, 86_401);
                assert!(macro_used);
                match expand_witness_path(&segments, 10_000) {
                    ExpandedPath::OverBudget {
                        total_events: ev, ..
                    } => assert_eq!(ev, 86_401),
                    ExpandedPath::Exact(_) => {
                        panic!("expected OverBudget when expanding 86,401 events with cap 10,000")
                    }
                }
            }
            other => panic!("expected Reachable for {clock:?}, got {other:?}"),
        }
    }

    // Full exact expansion + independent pointwise replay for H = 50.
    let (prog_50, target_50) =
        build_forced_long_chain(50, ClockDiscipline::StrictTicks).expect("H=50 monitor build");
    let MonitorSearchResult::Reachable {
        segments: segs_50,
        total_events: ev_50,
        ..
    } = check_monitor_target(
        &prog_50,
        &prog_50.alphabet,
        &TargetEvalMode::CustomNode(target_50),
        &search_cfg,
    )
    else {
        panic!("expected Reachable for H=50 forced chain");
    };
    assert_eq!(ev_50, 51);
    let ExpandedPath::Exact(steps_50) = expand_witness_path(&segs_50, 100) else {
        panic!("expected exact expansion for H=50");
    };
    assert_eq!(steps_50.len(), 51);
    assert!(eval_monitor_on_concrete_trace(&prog_50, &steps_50)[target_50]);

    // Discontinuous delay set `{1, 3}` exclusion: 2-step sum is `{2, 4, 6}`, NEVER `3` or `5`.
    assert_eq!(is_valid_delay_set_convex(&[1, 3]), None);
    assert_eq!(is_valid_delay_set_convex(&[1, 2, 3]), Some((1, 3)));
    assert_eq!(frobenius_contiguous_threshold(2, 2), None);
    for target_sum in [2u64, 3, 4, 5, 6] {
        let mut b =
            ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks).expect("StrictTicks builder");
        let atom_a = b.declare_atom();
        b.add_letter("A", vec![true], vec![1]);
        b.add_letter("B", vec![false], vec![1]);
        let na = b.atom(atom_a);
        let not_a = b.not(na).expect("not_a");
        let n_true = b.const_node(true);
        let y_any = b.previous(0, u64::MAX, n_true).expect("y_any");
        let no_prev = b.not(y_any).expect("no_prev");
        let a_init = b.and(na, no_prev).expect("a_init");
        let y1 = b.previous(0, 1, n_true).expect("y1");
        let y2 = b.previous(0, 2, n_true).expect("y2");
        let not_y2 = b.not(y2).expect("not_y2");
        let y3 = b.previous(0, 3, n_true).expect("y3");
        let exact_3 = b.and(y3, not_y2).expect("exact_3");
        let step_1_or_3 = b.or(y1, exact_3).expect("step_1_or_3");
        let prev_a_init = b.previous(0, 3, a_init).expect("prev_a_init");
        let s1_tmp = b.and(not_a, step_1_or_3).expect("s1_tmp");
        let step1 = b.and(s1_tmp, prev_a_init).expect("step1");
        let prev_step1 = b.previous(0, 3, step1).expect("prev_step1");
        let s2_tmp = b.and(not_a, step_1_or_3).expect("s2_tmp");
        let step2 = b.and(s2_tmp, prev_step1).expect("step2");
        let f_hi = b.formerly(0, target_sum, na).expect("f_hi");
        let f_lo = b.formerly(0, target_sum - 1, na).expect("f_lo");
        let not_f_lo = b.not(f_lo).expect("not_f_lo");
        let exact_age = b.and(f_hi, not_f_lo).expect("exact_age");
        let goal = b.and(step2, exact_age).expect("goal");
        let prog = b.build();

        let res = check_monitor_target(
            &prog,
            &prog.alphabet,
            &TargetEvalMode::CustomNode(goal),
            &search_cfg,
        );
        if matches!(target_sum, 2 | 4 | 6) {
            let MonitorSearchResult::Reachable { segments, .. } = res else {
                panic!("expected 2-step sum {target_sum} reachable for {{1, 3}}, got {res:?}");
            };
            let ExpandedPath::Exact(steps) = expand_witness_path(&segments, 16) else {
                panic!("expected exact expansion for 2-step sum {target_sum}");
            };
            assert!(eval_monitor_on_concrete_trace(&prog, &steps)[goal]);
        } else {
            assert!(
                matches!(
                    res,
                    MonitorSearchResult::Unreachable {
                        inductive_verified: true,
                        ..
                    }
                ),
                "discontinuous delay set {{1, 3}} must NEVER fabricate 2-step sum {target_sum}, got {res:?}"
            );
        }
    }

    // Nested `b`-recency count monitor clock inside `since`.
    let mut b_rec =
        ClockMonitorBuilder::new(1, ClockDiscipline::StrictTicks).expect("recency builder");
    let ra = b_rec.declare_atom();
    b_rec.add_letter("A", vec![true], vec![1]);
    b_rec.add_letter("N", vec![false], vec![1]);
    let nra = b_rec.atom(ra);
    let cnt_eq3 = b_rec
        .recency_count(0, 10, nra, ThresholdOp::Eq, 3)
        .expect("recency_count == 3");
    let nested_since = b_rec.since(0, 20, cnt_eq3, cnt_eq3).expect("nested since");
    let prog_rec = b_rec.build();
    assert!(prog_rec.stats().has_recency_counters);
    let MonitorSearchResult::Reachable {
        segments: rec_segs, ..
    } = check_monitor_target(
        &prog_rec,
        &prog_rec.alphabet,
        &TargetEvalMode::CustomNode(nested_since),
        &search_cfg,
    )
    else {
        panic!("expected nested recency count == 3 reachable");
    };
    let ExpandedPath::Exact(rec_steps) = expand_witness_path(&rec_segs, 32) else {
        panic!("expected exact expansion for recency count");
    };
    assert!(eval_monitor_on_concrete_trace(&prog_rec, &rec_steps)[nested_since]);

    // `b`-LRU `count_distinct`: infinite domain reaches >= 3, finite domain size 2 is Unreachable,
    // repeated IDs deduplicate accurately across window expiry.
    let mut b_lru =
        ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing).expect("lru builder");
    let la = b_lru.declare_atom();
    b_lru.add_letter("Login", vec![true], vec![1]);
    let nla = b_lru.atom(la);
    let d_ge3 = b_lru
        .lru_distinct(0, 10, nla, 2, true, ThresholdOp::Ge, 3)
        .expect("lru >= 3");
    let d_eq2 = b_lru
        .lru_distinct(0, 10, nla, 2, true, ThresholdOp::Eq, 2)
        .expect("lru == 2");
    let d_eq1 = b_lru
        .lru_distinct(0, 10, nla, 2, true, ThresholdOp::Eq, 1)
        .expect("lru == 1");
    let prog_lru = b_lru.build();
    assert!(prog_lru.stats().has_lru_registers);

    let dedup_trace = vec![
        ConcreteTimedStep {
            timestamp: 0,
            letter_id: 0,
            vis_mask: 1,
            key_choice: Some(0),
        },
        ConcreteTimedStep {
            timestamp: 2,
            letter_id: 0,
            vis_mask: 1,
            key_choice: Some(0),
        },
        ConcreteTimedStep {
            timestamp: 4,
            letter_id: 0,
            vis_mask: 1,
            key_choice: Some(1),
        },
        ConcreteTimedStep {
            timestamp: 6,
            letter_id: 0,
            vis_mask: 1,
            key_choice: Some(0),
        },
    ];
    let vals_at_6 = eval_monitor_on_concrete_trace(&prog_lru, &dedup_trace);
    assert!(!vals_at_6[d_ge3]);
    assert!(vals_at_6[d_eq2]);

    let mut expired_trace = dedup_trace;
    expired_trace.push(ConcreteTimedStep {
        timestamp: 15,
        letter_id: 0,
        vis_mask: 1,
        key_choice: Some(0),
    });
    let vals_at_15 = eval_monitor_on_concrete_trace(&prog_lru, &expired_trace);
    assert!(vals_at_15[d_eq1]);
    assert!(!vals_at_15[d_eq2]);

    let mut b_lru_fin =
        ClockMonitorBuilder::new(1, ClockDiscipline::Nondecreasing).expect("finite lru builder");
    let lfa = b_lru_fin.declare_atom();
    b_lru_fin.add_letter("Login", vec![true], vec![1]);
    let nlfa = b_lru_fin.atom(lfa);
    let fin_ge3 = b_lru_fin
        .lru_distinct(0, 60, nlfa, 2, false, ThresholdOp::Ge, 3)
        .expect("finite lru >= 3");
    let prog_lru_fin = b_lru_fin.build();
    assert!(matches!(
        check_monitor_target(
            &prog_lru_fin,
            &prog_lru_fin.alphabet,
            &TargetEvalMode::CustomNode(fin_ge3),
            &search_cfg,
        ),
        MonitorSearchResult::Unreachable {
            inductive_verified: true,
            ..
        }
    ));

    // Overlapping `count_distinct` on the same signature is rejected conservatively (`UnsupportedSharedLruKeys`),
    // and signed/unbounded `sum` is rejected (`SignedOrUnboundedSum`).
    let lru_schema = r#"
    namespace Owl {
        entity Gateway;
        entity Agent;
        action "Login" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
        action "Alert" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    }
    "#;
    let shared_lru_bundle = compile_bundle(
        lru_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
        when temporal {
            exists (d1: Long). ((count_distinct_within(u, 5m, Owl::Action::"Login"::request{ input.user: u })) == d1 && d1 >= 2)
            && exists (d2: Long). ((count_distinct_within(v, 1h, Owl::Action::"Login"::request{ input.user: v })) == d2 && d2 >= 3)
        };
        "#,
        &cfg,
    );
    let u_lru = EventUniverse::build(
        &[&shared_lru_bundle],
        env_for_action(&shared_lru_bundle, "Alert").env(),
    );
    assert!(matches!(
        compile_conditions_to_monitor(&[shared_lru_bundle.executable_leaves()], &u_lru, &cfg),
        Err(ClockMonitorReject::UnsupportedSharedLruKeys { .. })
    ));

    let mut pay_fields = BTreeMap::new();
    pay_fields.insert(vec!["amount".to_string()], (TemporalSort::Int, true));
    let pay_universe = EventUniverse {
        signatures: vec![EventSigInfo {
            id: 0,
            namespace: vec!["Owl".to_string(), "Action".to_string()],
            action: "Pay".to_string(),
            kind: "request".to_string(),
            is_decision: true,
            fields: pay_fields,
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: BTreeMap::new(),
            side_field_sorts: BTreeMap::new(),
            side_valid: vec![true],
            side_pins: vec![Vec::new()],
        }],
        tracked_fields: BTreeMap::new(),
        current_decision_sigs: vec![0],
        side_partition_keys: vec![Vec::new()],
        side_unlogged_isolation: vec![false],
        enum_entities: BTreeMap::new(),
        side_enum_entities: BTreeMap::new(),
    };
    let sp = dummy_span();
    let signed_sum_leaf = ExecutableTemporalLeaf {
        id: "signed_sum".to_string(),
        content_hash: "h".to_string(),
        relativized: false,
        body_span: 0..1,
        principal: LeafScopeConstraint::Any,
        resource: LeafScopeConstraint::Any,
        target_actions: Vec::new(),
        horizon_secs: 3600,
        condition: Condition {
            span: sp,
            kind: ConditionKind::Comparison {
                op: CmpOp::Ge,
                left: TemporalTerm::Agg(Box::new(AggExpr {
                    span: sp,
                    kind: AggExprKind::Sum {
                        bound_var: BinderSlot::Name("a".to_string()),
                        for_vars: vec![
                            TypedBinder {
                                slot: BinderSlot::Name("a".to_string()),
                                ty: TemporalType::Named(vec!["Long".to_string()]),
                            },
                            TypedBinder {
                                slot: BinderSlot::Name("t".to_string()),
                                ty: TemporalType::Timepoint,
                            },
                        ],
                        body: Box::new(Condition {
                            span: sp,
                            kind: ConditionKind::Formerly {
                                within: WithinSpec::Concrete(Interval {
                                    amount: 1,
                                    unit: TimeUnit::Hours,
                                }),
                                body: Box::new(Condition {
                                    span: sp,
                                    kind: ConditionKind::And {
                                        left: Box::new(Condition {
                                            span: sp,
                                            kind: ConditionKind::Predicate(Predicate {
                                                span: sp,
                                                namespace: vec![
                                                    "Owl".to_string(),
                                                    "Action".to_string(),
                                                ],
                                                action: "Pay".to_string(),
                                                kind: "request".to_string(),
                                                args: vec![NamedArg {
                                                    name: "amount".to_string(),
                                                    value: TemporalTerm::Var("a".to_string()),
                                                }],
                                            }),
                                        }),
                                        right: Box::new(Condition {
                                            span: sp,
                                            kind: ConditionKind::Tp {
                                                var: BinderSlot::Name("t".to_string()),
                                            },
                                        }),
                                    },
                                }),
                            },
                        }),
                    },
                })),
                right: TemporalTerm::Integer(3),
            },
        },
    };
    assert_eq!(
        compile_conditions_to_monitor(&[&[signed_sum_leaf]], &pay_universe, &cfg).err(),
        Some(ClockMonitorReject::SignedOrUnboundedSum {
            var: "a".to_string()
        })
    );
}

// ---------------------------------------------------------------------------
// 5. P4: BAPA distinct end-to-end + Professor's A/B 1-tick bucket capacity counterexample
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p4_bapa_distinct_end_to_end_and_ab_capacity_counterexample() {
    let distinct_schema = r#"
    namespace Owl {
        entity Gateway;
        entity Agent;
        action "Login" appliesTo {
            principal: [Agent],
            resource: [Gateway],
            context: { input: { user: String } },
        };
        action "Alert" appliesTo {
            principal: [Agent],
            resource: [Gateway],
            context: { input: {} },
        };
    }
    "#;
    let cfg = AnalysisConfig::default();

    // Small threshold (`>= 5`): routes to `BapaDistinct` and replays 5 genuinely distinct strings.
    let b_ge5 = compile_bundle(
        distinct_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Owl::Action::"Login"::request{ input.user: u })) == d
                && d >= 5
            )
        };
        "#,
        &cfg,
    );
    let u_ge5 = EventUniverse::build(&[&b_ge5], env_for_action(&b_ge5, "Alert").env());
    let plan = analyze_bapa_distinct_leaves(b_ge5.executable_leaves(), &u_ge5, cfg.clock)
        .expect("count_distinct_within must yield BapaDistinctPlan");
    assert_eq!(plan.key_sort, BapaKeySort::String);
    assert_eq!(plan.basic_classes.len(), 1);
    let pols_ge5 = all_leaves_bipolar(b_ge5.executable_leaves());
    let cert_ge5 = classify_bundle_for_query(&b_ge5, Some(&u_ge5), &pols_ge5, &cfg)
        .expect("bapa classification");
    assert_eq!(cert_ge5.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(
        cert_ge5.fragment,
        Some(DecidableFragment::BapaDistinct {
            basic_classes: 1,
            profile_count: 1,
        })
    );

    let sat_5 = check_always_denies(&b_ge5, &cfg)
        .await
        .expect("bapa >= 5 query");
    match sat_5 {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            let distinct_users: BTreeSet<String> = witness
                .events
                .iter()
                .filter(|ev| ev.action.contains("Login"))
                .filter_map(|ev| extract_event_string_field(ev, "user"))
                .collect();
            assert!(
                distinct_users.len() >= 5,
                "expected >= 5 distinct Login users, got {distinct_users:?} in:\n{witness}"
            );
        }
        other => panic!("expected VerifiedReplay for distinct >= 5, got {other:?}"),
    }

    // Large threshold (`>= 500`) exceeding replay budget returns `SymbolicSat` cleanly without panic.
    let mut tight_budget_cfg = AnalysisConfig::default();
    tight_budget_cfg.replay_budget.max_replay_events = 20;
    let b_ge500 = compile_bundle(
        distinct_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Owl::Action::"Login"::request{ input.user: u })) == d
                && d >= 500
            )
        };
        "#,
        &tight_budget_cfg,
    );
    let over_budget = check_always_denies(&b_ge500, &tight_budget_cfg)
        .await
        .expect("bapa >= 500 query");
    match over_budget {
        CheckOutcome::SymbolicSat { required_len, .. } => {
            assert!(
                required_len >= 500,
                "expected required_len >= 500, got {required_len}"
            );
        }
        other => panic!("expected SymbolicSat for over-budget distinct >= 500, got {other:?}"),
    }

    // Contradictory threshold: `distinct >= 3 && count_within <= 2` -> unbounded `Proved` (`BapaDistinct`).
    let b_contra = compile_bundle(
        distinct_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Owl::Action::"Login"::request{ input.user: u })) == d
                && d >= 3
            )
            && exists (c: Long). (
                (count_within(1h, Owl::Action::"Login"::request{})) == c
                && c <= 2
            )
        };
        "#,
        &cfg,
    );
    let u_contra = EventUniverse::build(&[&b_contra], env_for_action(&b_contra, "Alert").env());
    let pols_contra = all_leaves_bipolar(b_contra.executable_leaves());
    let cert_contra = classify_bundle_for_query(&b_contra, Some(&u_contra), &pols_contra, &cfg)
        .expect("bapa contra classification");
    assert!(
        matches!(
            cert_contra.fragment,
            Some(DecidableFragment::BapaDistinct { .. })
        ),
        "expected BapaDistinct for b_contra, got {cert_contra:?}"
    );
    let contra_out = check_always_denies(&b_contra, &cfg)
        .await
        .expect("bapa distinct >= 3 && count <= 2 query");
    match contra_out {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert_eq!(scope.history_bound, None);
        }
        other => {
            panic!("expected unbounded BAPA Proved for distinct>=3 && count<=2, got {other:?}")
        }
    }

    // `StrictTicks` 2-second window allows at most 2 historical ticks (ages 1, 2) -> 4 distinct users UNSAT.
    let strict_cfg = AnalysisConfig {
        clock: ClockDiscipline::StrictTicks,
        ..AnalysisConfig::default()
    };
    let b_strict_4 = compile_bundle(
        distinct_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Alert", resource is Owl::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 2s, Owl::Action::"Login"::request{ input.user: u })) == d
                && d >= 4
            )
        };
        "#,
        &strict_cfg,
    );
    let strict_4_out = check_always_denies(&b_strict_4, &strict_cfg)
        .await
        .expect("bapa strict ticks 4 distinct in 2s");
    match strict_4_out {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert_eq!(scope.history_bound, None);
        }
        other => {
            panic!("expected unbounded Proved for 4 distinct in 2 strict ticks, got {other:?}")
        }
    }

    // Professor's mutually-exclusive A/B signature 1-tick bucket capacity counterexample.
    let ab_schema = r#"
    namespace Owl {
        entity Gateway;
        entity Agent;
        action "SigA" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { k: String } } };
        action "SigB" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { k: String } } };
        action "Check" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    }
    "#;
    let ab_1s = compile_bundle(
        ab_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Check", resource is Owl::Gateway)
        when temporal {
            exists (da: Long). (
                (count_distinct_within(u, 1s, Owl::Action::"SigA"::request{ input.k: u })) == da
                && da >= 1
            )
            && exists (db: Long). (
                (count_distinct_within(u, 1s, Owl::Action::"SigB"::request{ input.k: u })) == db
                && db >= 1
            )
        };
        "#,
        &strict_cfg,
    );
    let u_ab = EventUniverse::build(&[&ab_1s], env_for_action(&ab_1s, "Check").env());
    let pols_ab = all_leaves_bipolar(ab_1s.executable_leaves());
    let cert_ab = classify_bundle_for_query(&ab_1s, Some(&u_ab), &pols_ab, &strict_cfg)
        .expect("A/B BAPA classification");
    assert_eq!(
        cert_ab.fragment,
        Some(DecidableFragment::BapaDistinct {
            basic_classes: 2,
            profile_count: 3,
        })
    );
    let ab_1s_out = check_always_denies(&ab_1s, &strict_cfg)
        .await
        .expect("A/B 1-tick strict query");
    match ab_1s_out {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert_eq!(scope.history_bound, None);
        }
        other => panic!(
            "A/B mutually-exclusive signatures in 1 strict tick must be UNSAT (m_PA + m_PB >= 2 > 1), got {other:?}"
        ),
    }

    // Widening window to 2s (2 historical ticks) makes A + B satisfiable with native replay.
    let ab_2s = compile_bundle(
        ab_schema,
        UNPINNED_REQUEST_EVENTS,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Check", resource is Owl::Gateway)
        when temporal {
            exists (da: Long). (
                (count_distinct_within(u, 2s, Owl::Action::"SigA"::request{ input.k: u })) == da
                && da >= 1
            )
            && exists (db: Long). (
                (count_distinct_within(u, 2s, Owl::Action::"SigB"::request{ input.k: u })) == db
                && db >= 1
            )
        };
        "#,
        &strict_cfg,
    );
    let ab_2s_out = check_always_denies(&ab_2s, &strict_cfg)
        .await
        .expect("A/B 2-tick strict query");
    match ab_2s_out {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(witness.events.len() >= 3);
        }
        other => panic!("expected VerifiedReplay for A/B with 2 strict ticks, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 6. P4: Pure Rhai static SMT compiler, differential semantics & CEGAR fallback
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p4_pure_rhai_static_smt_compiler_differential_and_cegar() {
    let cfg = AnalysisConfig::default();

    // End-to-end SAT: `if x > 10 { x * 2 } else { 0 } >= 100` -> `VerifiedReplay`.
    let prov_double = r#"{
        "availableProviders": {
            "Risk::Score": {
                "argumentTypes": [{ "paramType": "integer" }],
                "outputType": { "paramType": "integer" },
                "implementation": {
                    "kind": "rhai",
                    "script": "fn evaluate(x) { if x > 10 { x * 2 } else { 0 } }"
                }
            }
        }
    }"#;
    let b_sat = compile_bundle_with_providers(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        prov_double,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when { Risk::Score(context.input.amount) >= 100 };
        "#,
        &cfg,
    );
    match check_always_denies(&b_sat, &cfg)
        .await
        .expect("pure Rhai SAT query")
    {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("expected VerifiedReplay for Risk::Score >= 100, got {other:?}"),
    }

    // End-to-end UNSAT: `if x > 0 { 10 } else { 5 } >= 20` -> `Proved` with `ExactKnown`.
    let prov_capped = r#"{
        "availableProviders": {
            "Risk::Score": {
                "argumentTypes": [{ "paramType": "integer" }],
                "outputType": { "paramType": "integer" },
                "implementation": {
                    "kind": "rhai",
                    "script": "fn evaluate(x) { if x > 0 { 10 } else { 5 } }"
                }
            }
        }
    }"#;
    let b_unsat = compile_bundle_with_providers(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        prov_capped,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when { Risk::Score(context.input.amount) >= 20 };
        "#,
        &cfg,
    );
    match check_always_denies(&b_unsat, &cfg)
        .await
        .expect("pure Rhai UNSAT query")
    {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.provider_tier, ProviderModelTier::ExactKnown);
        }
        other => panic!("expected Proved with ExactKnown for capped pure Rhai, got {other:?}"),
    }

    // Differential evaluation of compiled SMT in live `cvc5` vs `eval_rhai_ir_concrete`.
    let mut session = open_cvc5_session("rhai_diff", "", &cfg);

    // Short-circuit `&&` error non-propagation (`false && (1 / 0 == 0)` -> `false, err = false`).
    for script in [
        "fn evaluate(x) { false && (1 / 0 == 0) }",
        "fn evaluate(x) { false && (1 / x == 0) }",
    ] {
        let (ref_v, smt_v, smt_e) = eval_rhai_smt_concrete(
            &mut session,
            script,
            &[RhaiTy::Int],
            &RhaiTy::Bool,
            &[RhaiConcreteVal::Int(0)],
            "sc_and",
        )
        .await;
        assert_eq!(ref_v, Ok(RhaiConcreteVal::Bool(false)));
        assert!(
            !smt_e,
            "short-circuit && must not propagate RHS div-by-zero"
        );
        assert!(!parse_smt_bool(&smt_v));
    }

    // Unexecuted `if` branch error non-propagation (`if true { 42 } else { 1 / 0 }` -> `42, err = false`).
    let (ref_if_lit, smt_if_lit, err_if_lit) = eval_rhai_smt_concrete(
        &mut session,
        "fn evaluate(x) { if true { 42 } else { 1 / 0 } }",
        &[RhaiTy::Int],
        &RhaiTy::Int,
        &[RhaiConcreteVal::Int(0)],
        "if_lit",
    )
    .await;
    assert_eq!(ref_if_lit, Ok(RhaiConcreteVal::Int(42)));
    assert!(!err_if_lit);
    assert_eq!(parse_smt_int(&smt_if_lit), 42);

    let (ref_if_err, _, err_if_err) = eval_rhai_smt_concrete(
        &mut session,
        "fn evaluate(c, x) { if c { 42 } else { 1 / x } }",
        &[RhaiTy::Bool, RhaiTy::Int],
        &RhaiTy::Int,
        &[RhaiConcreteVal::Bool(false), RhaiConcreteVal::Int(0)],
        "if_taken_err",
    )
    .await;
    assert!(ref_if_err.is_err());
    assert!(err_if_err);

    // Truncating-toward-zero negative division and remainder (matching Rust/Rhai, NOT Euclidean `-4`).
    for (x, y, expected_q, expected_r) in
        [(-7i64, 2i64, -3i64, -1i64), (7, -2, -3, 1), (-7, -2, 3, -1)]
    {
        let (ref_q, smt_q, err_q) = eval_rhai_smt_concrete(
            &mut session,
            "fn evaluate(x, y) { x / y }",
            &[RhaiTy::Int, RhaiTy::Int],
            &RhaiTy::Int,
            &[RhaiConcreteVal::Int(x), RhaiConcreteVal::Int(y)],
            "trunc_div",
        )
        .await;
        assert_eq!(ref_q, Ok(RhaiConcreteVal::Int(expected_q)));
        assert!(!err_q);
        assert_eq!(parse_smt_int(&smt_q), i128::from(expected_q));

        let (ref_r, smt_r, err_r) = eval_rhai_smt_concrete(
            &mut session,
            "fn evaluate(x, y) { x % y }",
            &[RhaiTy::Int, RhaiTy::Int],
            &RhaiTy::Int,
            &[RhaiConcreteVal::Int(x), RhaiConcreteVal::Int(y)],
            "trunc_rem",
        )
        .await;
        assert_eq!(ref_r, Ok(RhaiConcreteVal::Int(expected_r)));
        assert!(!err_r);
        assert_eq!(parse_smt_int(&smt_r), i128::from(expected_r));
    }

    // `i64::MIN` negation and division overflow MUST set `err = true`.
    let (ref_neg_ovf, _, err_neg_ovf) = eval_rhai_smt_concrete(
        &mut session,
        "fn evaluate(x) { -x }",
        &[RhaiTy::Int],
        &RhaiTy::Int,
        &[RhaiConcreteVal::Int(i64::MIN)],
        "neg_min",
    )
    .await;
    assert!(ref_neg_ovf.is_err());
    assert!(err_neg_ovf);

    let (ref_div_ovf, _, err_div_ovf) = eval_rhai_smt_concrete(
        &mut session,
        "fn evaluate(x, y) { x / y }",
        &[RhaiTy::Int, RhaiTy::Int],
        &RhaiTy::Int,
        &[RhaiConcreteVal::Int(i64::MIN), RhaiConcreteVal::Int(-1)],
        "div_min",
    )
    .await;
    assert!(ref_div_ovf.is_err());
    assert!(err_div_ovf);

    // Non-pure Rhai loop rejection -> `Fallback` + `UninterpretedCongruence` + bounded CEGAR cache.
    let loop_script = "fn evaluate(x) { let i = 0; while i < 1 { i = i + 1; } 0 }";
    assert!(matches!(
        compile_rhai_fn(
            "Risk::LoopScore",
            loop_script,
            "evaluate",
            &[RhaiTy::Int],
            &RhaiTy::Int,
        ),
        RhaiCompileOutcome::Fallback { .. }
    ));

    let mut cache = PointwiseProviderCache::new(2);
    assert!(cache.record(PointwiseObservation {
        impl_identity: "loop_id_v1".to_string(),
        arg_smts: vec!["5".to_string()],
        result: PointwiseResult::Value("0".to_string()),
    }));
    // Duplicate observation for the same `(impl_identity, arg_smts)` is ignored.
    assert!(!cache.record(PointwiseObservation {
        impl_identity: "loop_id_v1".to_string(),
        arg_smts: vec!["5".to_string()],
        result: PointwiseResult::Value("99".to_string()),
    }));
    assert!(cache.record(PointwiseObservation {
        impl_identity: "loop_id_v1".to_string(),
        arg_smts: vec!["(- 1)".to_string()],
        result: PointwiseResult::Error,
    }));
    assert!(cache.is_exhausted());
    assert!(!cache.record(PointwiseObservation {
        impl_identity: "loop_id_v1".to_string(),
        arg_smts: vec!["7".to_string()],
        result: PointwiseResult::Value("0".to_string()),
    }));

    let mut em_cegar = SmtEmitter::new(2);
    let ax_in = em_cegar.declare_const("in", "Int");
    let ax_out = em_cegar.declare_const("out", "Int");
    let ax_err = em_cegar.declare_const("err", "Bool");
    cache.emit_axioms(
        "loop_id_v1",
        std::slice::from_ref(&ax_in),
        &ax_out,
        Some(&ax_err),
        &mut em_cegar,
    );
    em_cegar.assert(format!("(= {ax_in} 5)"));
    em_cegar.assert(format!("(or {ax_err} (not (= {ax_out} 0)))"));
    assert!(matches!(
        session
            .check_scoped(&em_cegar.lines, &[], &[], false, CoreValidity::Unbounded)
            .await
            .expect("CEGAR pointwise axiom check"),
        IncrementalCheckResult::Unsat { .. }
    ));
    session.close().await;

    // End-to-end Dogwood fallback on `while`-loop provider: EUF congruence proves `>= 80 => >= 50`
    // under `UninterpretedCongruence`, and unreachable `>= 50` falls back safely to `Unknown`.
    let prov_loop = format!(
        r#"{{
            "availableProviders": {{
                "Risk::LoopScore": {{
                    "argumentTypes": [{{ "paramType": "integer" }}],
                    "outputType": {{ "paramType": "integer" }},
                    "implementation": {{ "kind": "rhai", "script": "{loop_script}" }}
                }}
            }}
        }}"#
    );
    let b_loop_80 = compile_bundle_with_providers(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        &prov_loop,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when { Risk::LoopScore(context.input.amount) >= 80 };
        "#,
        &cfg,
    );
    let b_loop_50 = compile_bundle_with_providers(
        APPROVAL_SCHEMA,
        UNPINNED_REQUEST_EVENTS,
        &prov_loop,
        r#"
        permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
        when { Risk::LoopScore(context.input.amount) >= 50 };
        "#,
        &cfg,
    );
    let loop_imp = check_implies(&b_loop_80, &b_loop_50, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("loop provider check_implies");
    assert!(loop_imp.passed);
    let loop_t = loop_imp
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("Transfer env outcome");
    assert!(matches!(
        loop_t.outcome,
        CheckOutcome::Proved {
            scope: ProofScope {
                provider_tier: ProviderModelTier::UninterpretedCongruence,
                ..
            }
        }
    ));
    assert!(matches!(
        check_always_denies(&b_loop_50, &cfg)
            .await
            .expect("loop provider check_always_denies"),
        CheckOutcome::Unknown { .. }
    ));
}

// ---------------------------------------------------------------------------
// 7. P5: Parikh terminal signed sum with Eulerian trail reconstruction & cvc5
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p5_parikh_terminal_signed_sum_with_eulerian_trail_and_cvc5() {
    let cfg = AnalysisConfig::default();
    let mut session = open_cvc5_session("parikh_signed", "", &cfg);

    // Base `(!Revoke) since Approve` automaton with signed weights `{+100, -40, +15}`.
    // States: 0 = Initial, 1 = Approved (accepting), 2 = Revoked.
    // Reaching net sum == 135 mathematically forces at least one `-40` negative offset edge:
    // without `-40`, `100*a + 15*c = 135` (`a >= 1`) has no non-negative integer solution.
    let buckets = vec![
        BucketAgeRange {
            min_age: 0,
            max_age: 3_600,
        },
        BucketAgeRange {
            min_age: 3_601,
            max_age: 86_400,
        },
    ];
    let base_edges = vec![
        (0, 1, 0, vec![100]), // Approve (+100)
        (1, 1, 1, vec![100]), // Credit (+100)
        (1, 1, 2, vec![-40]), // Refund (-40)
        (1, 1, 3, vec![15]),  // Bonus (+15)
        (1, 2, 4, vec![0]),   // Revoke (0)
        (2, 1, 5, vec![100]), // ReApprove (+100)
    ];
    let auto = stratify_by_buckets(3, 0, &[1], &buckets, 1, &base_edges)
        .expect("valid bucket stratification");

    let mut em_sat = SmtEmitter::new(1);
    let meta_sat = encode_parikh_image(
        &auto,
        ClockDiscipline::Nondecreasing,
        64,
        &mut em_sat,
        "pk_sat",
    );
    em_sat.assert(format!("(= {} 135)", meta_sat.clamped_sum_vars[0]));
    let res_sat = session
        .check_scoped(
            &em_sat.lines,
            &[],
            &em_sat.value_queries,
            false,
            CoreValidity::Unbounded,
        )
        .await
        .expect("Parikh SAT query");
    let IncrementalCheckResult::Sat {
        extracted_values, ..
    } = res_sat
    else {
        panic!("expected SAT for net signed sum == 135, got {res_sat:?}");
    };
    let vals: BTreeMap<String, String> = extracted_values.into_iter().collect();
    let flows: Vec<u128> = meta_sat
        .edge_flow_vars
        .iter()
        .map(|fv| {
            let v = parse_smt_int(vals.get(fv).expect("missing flow var"));
            u128::try_from(v).expect("edge flow must be non-negative")
        })
        .collect();
    let used_negative_offset = flows
        .iter()
        .zip(auto.edges.iter())
        .any(|(&f, e)| f > 0 && e.weights == [-40]);
    assert!(
        used_negative_offset,
        "target sum 135 must use at least one -40 edge"
    );

    let ParikhTrailResult::Exact(trail) = reconstruct_eulerian_trail(&auto, &flows, 64) else {
        panic!("expected exact Eulerian trail reconstruction for Parikh flow");
    };
    let mut cur_state = auto.initial_state;
    let mut prev_bucket: Option<usize> = None;
    let mut counted_flows = vec![0u128; auto.edges.len()];
    for &eid in &trail {
        let (idx, edge) = auto
            .edges
            .iter()
            .enumerate()
            .find(|(_, e)| e.id == eid)
            .expect("trail edge ID must exist");
        assert_eq!(edge.from, cur_state, "Eulerian trail must be contiguous");
        if let Some(pb) = prev_bucket {
            assert!(
                edge.bucket <= pb,
                "monotone bucket indices must be non-increasing: {pb} -> {}",
                edge.bucket
            );
        }
        cur_state = edge.to;
        prev_bucket = Some(edge.bucket);
        counted_flows[idx] += 1;
    }
    assert!(auto.accepting_states.contains(&cur_state));
    assert_eq!(counted_flows, flows);
    assert_eq!(
        compute_trail_weights(&auto, &trail),
        Some((vec![135i128], vec![135i64]))
    );

    // No disconnected phantom cycles: state 0 has only +10 self-loop; unreachable state 1 has +135 loop.
    let phantom_auto = ParikhAutomaton {
        num_states: 2,
        initial_state: 0,
        accepting_states: vec![0],
        buckets: vec![BucketAgeRange {
            min_age: 0,
            max_age: 60,
        }],
        num_weight_dims: 1,
        edges: vec![
            ParikhEdge {
                id: 0,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 0,
                weights: vec![10],
                min_step_delay: 0,
                max_step_delay: None,
            },
            ParikhEdge {
                id: 1,
                from: 1,
                to: 1,
                bucket: 0,
                letter_id: 1,
                weights: vec![135],
                min_step_delay: 0,
                max_step_delay: None,
            },
        ],
    };
    let mut em_phantom = SmtEmitter::new(2);
    let meta_phantom = encode_parikh_image(
        &phantom_auto,
        ClockDiscipline::Nondecreasing,
        64,
        &mut em_phantom,
        "pk_ph",
    );
    em_phantom.assert(format!("(= {} 135)", meta_phantom.clamped_sum_vars[0]));
    assert!(matches!(
        session
            .check_scoped(&em_phantom.lines, &[], &[], false, CoreValidity::Unbounded)
            .await
            .expect("phantom cycle query"),
        IncrementalCheckResult::Unsat { .. }
    ));
    assert!(matches!(
        reconstruct_eulerian_trail(&phantom_auto, &[0, 1], 16),
        ParikhTrailResult::InvalidFlow(_)
    ));

    // `StrictTicks` bucket capacity: bucket [0, 2] allows at most 2 historical ticks (ages 1, 2).
    let cap_auto = ParikhAutomaton {
        num_states: 1,
        initial_state: 0,
        accepting_states: vec![0],
        buckets: vec![BucketAgeRange {
            min_age: 0,
            max_age: 2,
        }],
        num_weight_dims: 1,
        edges: vec![ParikhEdge {
            id: 0,
            from: 0,
            to: 0,
            bucket: 0,
            letter_id: 0,
            weights: vec![10],
            min_step_delay: 0,
            max_step_delay: None,
        }],
    };
    let mut em_cap_over = SmtEmitter::new(3);
    let meta_cap_over = encode_parikh_image(
        &cap_auto,
        ClockDiscipline::StrictTicks,
        16,
        &mut em_cap_over,
        "pk_c3",
    );
    em_cap_over.assert(format!("(= {} 3)", meta_cap_over.total_events_var));
    assert!(matches!(
        session
            .check_scoped(&em_cap_over.lines, &[], &[], false, CoreValidity::Unbounded)
            .await
            .expect("StrictTicks over-capacity query"),
        IncrementalCheckResult::Unsat { .. }
    ));

    let mut em_cap_ok = SmtEmitter::new(4);
    let meta_cap_ok = encode_parikh_image(
        &cap_auto,
        ClockDiscipline::StrictTicks,
        16,
        &mut em_cap_ok,
        "pk_c2",
    );
    em_cap_ok.assert(format!("(= {} 2)", meta_cap_ok.total_events_var));
    assert!(matches!(
        session
            .check_scoped(&em_cap_ok.lines, &[], &[], false, CoreValidity::Unbounded)
            .await
            .expect("StrictTicks at-capacity query"),
        IncrementalCheckResult::Sat { .. }
    ));

    // Terminal `clamp_i64` saturation on positive (`2 * i64::MAX`) and negative (`2 * i64::MIN`) sums.
    for (tag, weight, expected_clamped) in [
        ("pk_pos_sat", i64::MAX, i64::MAX),
        ("pk_neg_sat", i64::MIN, i64::MIN),
    ] {
        let clamp_auto = ParikhAutomaton {
            num_states: 1,
            initial_state: 0,
            accepting_states: vec![0],
            buckets: vec![BucketAgeRange {
                min_age: 0,
                max_age: 10,
            }],
            num_weight_dims: 1,
            edges: vec![ParikhEdge {
                id: 0,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 0,
                weights: vec![weight],
                min_step_delay: 0,
                max_step_delay: None,
            }],
        };
        let mut em_cl = SmtEmitter::new(5);
        let meta_cl = encode_parikh_image(
            &clamp_auto,
            ClockDiscipline::Nondecreasing,
            8,
            &mut em_cl,
            tag,
        );
        em_cl.assert(format!("(= {} 2)", meta_cl.edge_flow_vars[0]));
        let IncrementalCheckResult::Sat {
            extracted_values, ..
        } = session
            .check_scoped(
                &em_cl.lines,
                &[],
                &em_cl.value_queries,
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("Parikh clamp query")
        else {
            panic!("expected SAT for clamp saturation check `{tag}`");
        };
        let map: BTreeMap<String, String> = extracted_values.into_iter().collect();
        let raw_sum = parse_smt_int(map.get(&meta_cl.raw_sum_vars[0]).expect("raw_sum"));
        let clamped = parse_smt_int(map.get(&meta_cl.clamped_sum_vars[0]).expect("clamped_sum"));
        assert_eq!(raw_sum, i128::from(weight) * 2);
        assert_eq!(clamped, i128::from(expected_clamped));
    }

    // Confirm raw string constants remain consistent with i64 endpoints.
    assert_eq!(parse_smt_int(I64_MIN_STR), i128::from(i64::MIN));
    assert_eq!(parse_smt_int(I64_MAX_STR), i128::from(i64::MAX));
    session.close().await;
}

// ---------------------------------------------------------------------------
// 8. P2: Incremental session permutation invariance, core isolation & rebuild
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p2_incremental_session_permutation_invariance_core_isolation_and_rebuild() {
    let cfg = AnalysisConfig::default();
    let base_script = "\
        (declare-const x Int)\n\
        (declare-const a Bool)\n\
        (declare-const b Bool)\n\
        (declare-const c Bool)\n\
        (declare-const s_a Bool)\n\
        (declare-const s_b Bool)\n\
        (assert (=> a (> x 10)))\n\
        (assert (=> b (< x 5)))\n\
        (assert (=> c (= x 20)))\n";

    #[derive(Clone)]
    struct Case {
        id: usize,
        frame: Vec<String>,
        assumptions: Vec<String>,
    }

    let cases = vec![
        Case {
            id: 0,
            frame: vec!["(assert (= x 12))".to_string()],
            assumptions: vec!["a".to_string()],
        },
        Case {
            id: 1,
            frame: Vec::new(),
            assumptions: vec!["a".to_string(), "b".to_string(), "c".to_string()],
        },
        Case {
            id: 2,
            frame: vec!["(assert (= x 20))".to_string()],
            assumptions: vec!["a".to_string(), "c".to_string()],
        },
        Case {
            id: 3,
            frame: vec!["(assert false)".to_string()],
            assumptions: vec!["a".to_string(), "b".to_string()],
        },
        Case {
            id: 4,
            frame: vec!["(assert (= x 3))".to_string()],
            assumptions: vec!["b".to_string()],
        },
        Case {
            id: 5,
            frame: vec!["(assert (= x 7))".to_string()],
            assumptions: vec!["a".to_string()],
        },
    ];

    let classify_res = |r: &IncrementalCheckResult| -> (&'static str, bool) {
        match r {
            IncrementalCheckResult::Sat { .. } => ("sat", false),
            IncrementalCheckResult::Unsat { core } => {
                ("unsat", matches!(core, UnsatCoreStatus::ConfirmedEmpty))
            }
            IncrementalCheckResult::Unknown { .. } => ("unknown", false),
        }
    };

    // Baseline: fresh isolated session per query.
    let mut isolated = BTreeMap::new();
    for tc in &cases {
        let mut s = open_cvc5_session(&format!("iso_{}", tc.id), base_script, &cfg);
        let r = s
            .check_scoped(
                &tc.frame,
                &tc.assumptions,
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("isolated check_scoped");
        isolated.insert(tc.id, classify_res(&r));
        s.close().await;
    }

    // Forward order inside ONE persistent `cvc5` process.
    let mut fwd = open_cvc5_session("perm_fwd", base_script, &cfg);
    for tc in &cases {
        let r = fwd
            .check_scoped(
                &tc.frame,
                &tc.assumptions,
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("forward check_scoped");
        assert_eq!(
            classify_res(&r),
            isolated[&tc.id],
            "forward mismatch on case {}",
            tc.id
        );
    }
    assert_eq!(
        fwd.metrics().process_spawns,
        1,
        "forward session must reuse one persistent cvc5 process"
    );
    fwd.close().await;

    // Reverse / permuted order inside ONE persistent `cvc5` process.
    let mut rev = open_cvc5_session("perm_rev", base_script, &cfg);
    for tc in cases.iter().rev() {
        let r = rev
            .check_scoped(
                &tc.frame,
                &tc.assumptions,
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("reverse check_scoped");
        assert_eq!(
            classify_res(&r),
            isolated[&tc.id],
            "reverse mismatch on case {}",
            tc.id
        );
    }
    assert_eq!(
        rev.metrics().process_spawns,
        1,
        "reverse session must reuse one persistent cvc5 process"
    );
    rev.close().await;

    // Strict empty-core vs parse/error/unknown-literal separation.
    let sent = ["a".to_string(), "b".to_string()];
    assert_eq!(
        parse_unsat_assumptions_strict("()", &sent),
        UnsatCoreStatus::ConfirmedEmpty
    );
    assert_eq!(
        parse_unsat_assumptions_strict("(a b)", &sent),
        UnsatCoreStatus::Assumptions(vec!["a".to_string(), "b".to_string()])
    );
    assert!(matches!(
        parse_unsat_assumptions_strict("", &sent),
        UnsatCoreStatus::Unavailable { .. }
    ));
    assert!(matches!(
        parse_unsat_assumptions_strict(r#"(error "failed")"#, &sent),
        UnsatCoreStatus::Unavailable { .. }
    ));
    assert!(matches!(
        parse_unsat_assumptions_strict("(a unrequested_lit)", &sent),
        UnsatCoreStatus::Unavailable { .. }
    ));
    assert!(matches!(
        parse_unsat_assumptions_strict("() trailing", &sent),
        UnsatCoreStatus::Unavailable { .. }
    ));

    // Live `cvc5` `(check-sat-assuming (a b))` on `(assert false)` returns `ConfirmedEmpty`.
    let mut live = open_cvc5_session("live_core", base_script, &cfg);
    let empty_res = live
        .check_scoped(
            &["(assert false)".to_string()],
            &["a".to_string(), "b".to_string()],
            &[],
            false,
            CoreValidity::Unbounded,
        )
        .await
        .expect("live empty core check");
    assert_eq!(
        empty_res,
        IncrementalCheckResult::Unsat {
            core: UnsatCoreStatus::ConfirmedEmpty
        }
    );
    assert!(
        live.recheck_empty_core(&["(assert false)".to_string()])
            .await
            .expect("recheck empty core true")
    );
    assert!(
        !live
            .recheck_empty_core(&[])
            .await
            .expect("recheck empty core false on sat base")
    );

    // Strict bounded core isolation: `BoundedK(3)` blocks `BoundedK(2)` and `BoundedK(3)`,
    // and NEVER blocks `BoundedK(4)` or `CoreValidity::Unbounded`.
    let scope = live.scope_key().clone();
    let mut standalone_cache = ScopedCoreCache::new();
    standalone_cache.insert_core(
        scope.clone(),
        vec!["s_a".to_string(), "s_b".to_string()],
        CoreValidity::BoundedK(3),
    );
    let active_pair: BTreeSet<String> = ["s_a", "s_b"].into_iter().map(str::to_string).collect();
    assert!(standalone_cache.is_assignment_blocked(
        &scope,
        &active_pair,
        CoreValidity::BoundedK(2)
    ));
    assert!(standalone_cache.is_assignment_blocked(
        &scope,
        &active_pair,
        CoreValidity::BoundedK(3)
    ));
    assert!(!standalone_cache.is_assignment_blocked(
        &scope,
        &active_pair,
        CoreValidity::BoundedK(4)
    ));
    assert!(!standalone_cache.is_assignment_blocked(&scope, &active_pair, CoreValidity::Unbounded));

    live.core_cache_mut().insert_core(
        scope,
        vec!["s_a".to_string(), "s_b".to_string()],
        CoreValidity::BoundedK(3),
    );
    let pair = vec!["s_a".to_string(), "s_b".to_string()];
    let calls_before = live.metrics().check_sat_calls;
    assert!(matches!(
        live.check_scoped(&[], &pair, &[], false, CoreValidity::BoundedK(2))
            .await
            .expect("BoundedK(2) cache hit"),
        IncrementalCheckResult::Unsat { .. }
    ));
    assert!(matches!(
        live.check_scoped(&[], &pair, &[], false, CoreValidity::BoundedK(3))
            .await
            .expect("BoundedK(3) cache hit"),
        IncrementalCheckResult::Unsat { .. }
    ));
    assert_eq!(live.metrics().check_sat_calls, calls_before);
    assert_eq!(live.metrics().core_cache_hits, 2);

    // `s_a && s_b` is satisfiable in `base_script`; `BoundedK(4)` and `Unbounded` MUST bypass
    // the `BoundedK(3)` cache entry and return `Sat` from `cvc5`.
    assert!(matches!(
        live.check_scoped(&[], &pair, &[], false, CoreValidity::BoundedK(4))
            .await
            .expect("BoundedK(4) bypass"),
        IncrementalCheckResult::Sat { .. }
    ));
    assert!(matches!(
        live.check_scoped(&[], &pair, &[], false, CoreValidity::Unbounded)
            .await
            .expect("Unbounded bypass"),
        IncrementalCheckResult::Sat { .. }
    ));
    assert_eq!(live.metrics().core_cache_hits, 2);
    assert_eq!(live.metrics().process_spawns, 1);

    // Recovery rebuild after solver-side error while preserving learned unbounded `global_lemmas`.
    live.add_global_lemma("(assert (>= x 10))".to_string())
        .await
        .expect("add global lemma");
    assert_eq!(live.metrics().rebuilds_on_error, 0);
    let err_res = live
        .check_scoped(
            &["(assert __dw_undeclared_symbol_force_rebuild)".to_string()],
            &[],
            &[],
            false,
            CoreValidity::Unbounded,
        )
        .await;
    assert!(
        err_res.is_err(),
        "undeclared symbol must trigger solver error"
    );
    assert!(live.metrics().rebuilds_on_error >= 1);

    // Subsequent valid queries transparently respawn and keep `(>= x 10)` enforced.
    assert!(matches!(
        live.check_scoped(
            &["(assert (< x 10))".to_string()],
            &[],
            &[],
            false,
            CoreValidity::Unbounded,
        )
        .await
        .expect("post-rebuild lemma enforcement"),
        IncrementalCheckResult::Unsat { .. }
    ));
    assert!(matches!(
        live.check_scoped(
            &["(assert (= x 15))".to_string()],
            &[],
            &[],
            false,
            CoreValidity::Unbounded,
        )
        .await
        .expect("post-rebuild sat query"),
        IncrementalCheckResult::Sat { .. }
    ));
    assert!(live.metrics().process_spawns >= 2);
    live.close().await;
}

// ---------------------------------------------------------------------------
// 9. P1: SA core-guided Refine, dual-mode M2 (`alice/tag`) & zero-query `Sigma_may` projection
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p1_sa_core_guided_refine_dual_mode_m2_and_zero_query_may_projection() {
    let cfg = AnalysisConfig::default();

    // Part A: Core-guided `Refine` on 1 relevant dimension (`principal == alice`) + 4 decoy dims.
    let decoy_schema = r#"
    namespace Owl {
        entity Doc;
        entity Agent;
        action "Read" appliesTo {
            principal: [Agent],
            resource: [Doc],
            context: {
                input: {
                    d1: String,
                    d2: String,
                    d3: String,
                    d4: String,
                },
            },
        };
    }
    "#;
    let decoy_policy = r#"
    permit (
        principal == Owl::Agent::"alice",
        action == Owl::Action::"Read",
        resource is Owl::Doc
    );
    permit (
        principal == Owl::Agent::"alice",
        action == Owl::Action::"Read",
        resource is Owl::Doc
    )
    when {
        context.input.d1 == "x1"
        && context.input.d2 == "x2"
        && context.input.d3 == "x3"
        && context.input.d4 == "x4"
    };
    "#;
    let decoy_bundle = compile_bundle(decoy_schema, UNPINNED_REQUEST_EVENTS, decoy_policy, &cfg);

    let budget_full = AccessSummaryBudget {
        enable_core_guided_refine: false,
        ..AccessSummaryBudget::default()
    };
    let budget_core = AccessSummaryBudget {
        enable_core_guided_refine: true,
        ..AccessSummaryBudget::default()
    };
    let full_res = summarize_access(&decoy_bundle, SigmaKind::Zero, &budget_full, &cfg)
        .await
        .expect("full-BFS SA");
    let core_res = summarize_access(&decoy_bundle, SigmaKind::Zero, &budget_core, &cfg)
        .await
        .expect("core-guided SA");
    let full_read = &full_res[0];
    let core_read = &core_res[0];

    assert!(
        core_read.dimensions.len() >= 5,
        "expected 1 relevant + 4 decoy dimensions, got {:?}",
        core_read.dimensions
    );
    assert_eq!(
        canonical_static_cube_set(core_read),
        canonical_static_cube_set(full_read),
        "core-guided Refine must preserve exact maximal irreducible findings"
    );
    assert_eq!(core_read.cubes.len(), 1);
    assert!(
        core_read.queries_used < full_read.queries_used,
        "expected strictly fewer queries with core-guided Refine (core={}, full={})",
        core_read.queries_used,
        full_read.queries_used
    );

    // Part B: Dual-mode M2 (`Domain` vs `TargetAllow`) on Professor's exact `alice/tag` counterexample.
    let alice_tag_schema = r#"
    namespace Owl {
        entity Doc;
        entity Agent;
        action "Read" appliesTo {
            principal: [Agent],
            resource: [Doc],
            context: {
                input: {
                    tag: String,
                },
            },
        };
    }
    "#;
    let alice_tag_policy = r#"
    permit (
        principal == Owl::Agent::"alice",
        action == Owl::Action::"Read",
        resource is Owl::Doc
    )
    when { context.input.tag == "a" };
    "#;
    let at_bundle = compile_bundle(
        alice_tag_schema,
        UNPINNED_REQUEST_EVENTS,
        alice_tag_policy,
        &cfg,
    );
    let at_env = env_for_action(&at_bundle, "Read");
    let dim_principal = make_single_child_lattice(
        &at_bundle,
        at_env,
        "principal",
        AxisFamily::Principal,
        r#"Owl::Agent::"alice""#,
        r#"principal == Owl::Agent::"alice""#,
    );
    let dim_tag = make_single_child_lattice(
        &at_bundle,
        at_env,
        "context.input.tag",
        AxisFamily::Context,
        r#""a""#,
        r#"context.input.tag == "a""#,
    );
    let at_dims = vec![dim_principal, dim_tag];

    let make_candidates = || {
        let c1 = SummaryCube {
            static_predicates: BTreeMap::from([
                ("action".to_string(), at_env.env_summary().action.clone()),
                (
                    "principal".to_string(),
                    r#"Owl::Agent::"alice""#.to_string(),
                ),
            ]),
            static_cedar_exprs: BTreeMap::from([(
                "principal".to_string(),
                r#"principal == Owl::Agent::"alice""#.to_string(),
            )]),
            temporal_predicates: BTreeMap::new(),
            status: CubeStatus::May,
            semantically_minimal: false,
            witnesses: Vec::new(),
            note: None,
        };
        let c2 = SummaryCube {
            static_predicates: BTreeMap::from([
                ("action".to_string(), at_env.env_summary().action.clone()),
                ("context.input.tag".to_string(), r#""a""#.to_string()),
            ]),
            static_cedar_exprs: BTreeMap::from([(
                "context.input.tag".to_string(),
                r#"context.input.tag == "a""#.to_string(),
            )]),
            temporal_predicates: BTreeMap::new(),
            status: CubeStatus::May,
            semantically_minimal: false,
            witnesses: Vec::new(),
            note: None,
        };
        vec![(vec![1usize, 0usize], c1), (vec![0usize, 1usize], c2)]
    };

    let oracle = DualOracle::with_sigma_kind(&at_bundle, &cfg, SigmaKind::Zero);

    // `MinimalityMode::Domain` (`Excl_Omega`): `(alice, "b")` witnesses `c1 \ c2`, so BOTH survive.
    let (dom_cubes, dom_all_min, dom_cert) = m2_serial_prune_with_mode(
        &oracle,
        at_env,
        &at_dims,
        make_candidates(),
        MinimalityMode::Domain,
    )
    .await
    .expect("M2 Domain pruning");
    assert_eq!(dom_cubes.len(), 2);
    assert!(dom_all_min);
    assert_eq!(
        dom_cert,
        MinimalityCertificate {
            mode: MinimalityMode::Domain,
            deletion_guarantee: MinimalityDeletionGuarantee::DomainUnionPreserved,
            irredundancy: MinimalityIrredundancyCert::DomainUnionIrredundant,
            also_domain_irredundant: true,
        }
    );

    // `MinimalityMode::TargetAllow` (`Excl_T`): serial pruning drops `c1`, leaving 1 surviving cube.
    let (tgt_cubes, tgt_all_min, tgt_cert) = m2_serial_prune_with_mode(
        &oracle,
        at_env,
        &at_dims,
        make_candidates(),
        MinimalityMode::TargetAllow,
    )
    .await
    .expect("M2 TargetAllow pruning");
    assert_eq!(tgt_cubes.len(), 1);
    assert!(tgt_all_min);
    assert_eq!(
        tgt_cert,
        MinimalityCertificate {
            mode: MinimalityMode::TargetAllow,
            deletion_guarantee: MinimalityDeletionGuarantee::TargetCoveragePreserved,
            irredundancy: MinimalityIrredundancyCert::TargetCoverIrredundant,
            also_domain_irredundant: true,
        }
    );

    // Confirm `AccessSummaryBudget::minimality_mode` propagates into `AccessSummaryResult::minimality_cert`.
    let dom_summary = summarize_access(
        &at_bundle,
        SigmaKind::Zero,
        &AccessSummaryBudget {
            minimality_mode: MinimalityMode::Domain,
            ..AccessSummaryBudget::default()
        },
        &cfg,
    )
    .await
    .expect("summary with Domain mode");
    assert_eq!(
        dom_summary[0].minimality_cert.as_ref().map(|c| c.mode),
        Some(MinimalityMode::Domain)
    );

    // Part C: Zero-query `Sigma_may` projection (`summarize_all_tiers` & `project_cond_to_may`).
    let bundle_01 = load_fixture_bundle("01_zero_history_cold_start", &cfg);
    let proj_budget = AccessSummaryBudget {
        enable_zero_query_may_projection: true,
        ..AccessSummaryBudget::default()
    };
    let all_01 = summarize_all_tiers(&bundle_01, &proj_budget, &cfg)
        .await
        .expect("summarize_all_tiers on fixture 01");
    let indep_may_01 = summarize_access(&bundle_01, SigmaKind::May, &proj_budget, &cfg)
        .await
        .expect("independent Sigma_may on fixture 01");

    for indep in &indep_may_01 {
        let proj = all_01
            .iter()
            .find(|r| r.sigma_kind == SigmaKind::May && r.env == indep.env)
            .expect("projected Sigma_may entry for env");
        assert_eq!(
            proj.queries_used, 0,
            "projected Sigma_may for {} must use 0 SMT queries",
            proj.env
        );
        assert_eq!(
            canonical_static_cube_set(proj),
            canonical_static_cube_set(indep),
            "projected Sigma_may must match independent Sigma_may for {}",
            proj.env
        );
    }

    // Multi-cube temporal policy projection (antichain subsumption merges `(bob, vip)` under `bob`).
    let multi_temporal_schema = r#"
    namespace Owl {
        entity Gateway;
        entity Agent;
        action "Approve" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        action "Transfer" appliesTo {
            principal: [Agent],
            resource: [Gateway],
            context: { input: { tier: String } },
        };
    }
    "#;
    let multi_temporal_policy = r#"
    permit(principal == Owl::Agent::"alice", action == Owl::Action::"Transfer", resource is Owl::Gateway)
    when temporal { formerly within 10m Owl::Action::"Approve"::request{} };

    permit(principal == Owl::Agent::"bob", action == Owl::Action::"Transfer", resource is Owl::Gateway)
    when temporal { formerly within 10m Owl::Action::"Approve"::request{} };

    permit(principal == Owl::Agent::"bob", action == Owl::Action::"Transfer", resource is Owl::Gateway)
    when { context.input.tier == "vip" }
    when temporal { formerly within 1h Owl::Action::"Approve"::request{} };
    "#;
    let mt_bundle = compile_bundle(
        multi_temporal_schema,
        UNPINNED_REQUEST_EVENTS,
        multi_temporal_policy,
        &cfg,
    );
    let mt_all = summarize_all_tiers(&mt_bundle, &proj_budget, &cfg)
        .await
        .expect("summarize_all_tiers on multi-cube temporal policy");
    let mt_indep_may = summarize_access(&mt_bundle, SigmaKind::May, &proj_budget, &cfg)
        .await
        .expect("independent Sigma_may on multi-cube temporal policy");
    let mt_proj_transfer = mt_all
        .iter()
        .find(|r| r.sigma_kind == SigmaKind::May && r.env.action.contains("Transfer"))
        .expect("projected Transfer Sigma_may");
    let mt_indep_transfer = mt_indep_may
        .iter()
        .find(|r| r.env.action.contains("Transfer"))
        .expect("independent Transfer Sigma_may");
    let mt_cond_transfer = mt_all
        .iter()
        .find(|r| r.sigma_kind == SigmaKind::Cond && r.env.action.contains("Transfer"))
        .expect("conditional Transfer Sigma_cond");
    assert_eq!(mt_cond_transfer.cubes.len(), 3);
    assert_eq!(mt_proj_transfer.queries_used, 0);
    assert_eq!(mt_proj_transfer.cubes.len(), 2);
    assert_eq!(
        canonical_static_cube_set(mt_proj_transfer),
        canonical_static_cube_set(mt_indep_transfer)
    );

    // Direct `project_cond_to_may` check on the verified conditional summary of `01`.
    let cond_read_01 = all_01
        .iter()
        .find(|r| r.sigma_kind == SigmaKind::Cond && r.env.action.contains("Read"))
        .expect("Cond summary for Read");
    let direct_proj = project_cond_to_may(cond_read_01, &[]);
    assert!(direct_proj.exact_zero_query);
    assert!(direct_proj.uncertified_indices.is_empty());
    assert_eq!(direct_proj.result.queries_used, 0);
    assert_eq!(direct_proj.result.sigma_kind, SigmaKind::May);
    assert_eq!(direct_proj.result.cubes.len(), 1);
}

// ---------------------------------------------------------------------------
// 10. P2: Platform contract axioms block orphan responses & duplicate outcomes/keys
// ---------------------------------------------------------------------------

#[tokio::test]
async fn p2_platform_contract_axioms_block_orphan_response() {
    let cfg = AnalysisConfig::default();
    let mut session = open_cvc5_session("platform_contract", "", &cfg);

    let build_step_frame = |contract: &PlatformContractConfig, extra_assertions: &[&str]| {
        let mut em = SmtEmitter::new(1);
        let mut steps = Vec::with_capacity(3);
        let mut inputs = Vec::with_capacity(3);
        for i in 0..3 {
            let active = em.declare_const(&format!("act_{i}"), "Bool");
            let is_request = em.declare_const(&format!("req_{i}"), "Bool");
            let is_response = em.declare_const(&format!("resp_{i}"), "Bool");
            let is_error = em.declare_const(&format!("err_{i}"), "Bool");
            let allowed = em.declare_const(&format!("allow_{i}"), "Bool");
            let req_key = em.declare_const(&format!("key_{i}"), "String");
            let input_val = em.declare_const(&format!("in_{i}"), "Int");
            let input_eq: Vec<(usize, String)> = (0..i)
                .map(|j| (j, format!("(= {} {input_val})", inputs[j])))
                .collect();
            inputs.push(input_val);
            steps.push(StepPlatformVars {
                active,
                is_request,
                is_response,
                is_error,
                allowed,
                req_key,
                input_eq,
            });
        }
        emit_platform_contract_axioms(contract, &steps, &mut em);
        for raw in extra_assertions {
            let mut rendered = (*raw).to_string();
            for (i, s) in steps.iter().enumerate() {
                rendered = rendered
                    .replace(&format!("{{act{i}}}"), &s.active)
                    .replace(&format!("{{req{i}}}"), &s.is_request)
                    .replace(&format!("{{resp{i}}}"), &s.is_response)
                    .replace(&format!("{{err{i}}}"), &s.is_error)
                    .replace(&format!("{{allow{i}}}"), &s.allowed)
                    .replace(&format!("{{key{i}}}"), &s.req_key)
                    .replace(&format!("{{in{i}}}"), &inputs[i]);
            }
            em.assert(rendered);
        }
        em.lines
    };

    let disabled = PlatformContractConfig::default();
    let enabled = PlatformContractConfig::all_enabled();
    assert!(!disabled.is_any_enabled());
    assert!(enabled.is_any_enabled());

    // Case 1: Orphan response at step 0 (no earlier request at all).
    let orphan_0 = ["{act0}", "{resp0}", "(not {req0})", "(not {err0})"];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&disabled, &orphan_0),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("orphan response disabled"),
        IncrementalCheckResult::Sat { .. }
    ));
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &orphan_0),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("orphan response enabled"),
        IncrementalCheckResult::Unsat { .. }
    ));

    // Case 2: Response following a DENIED request with the same key -> SAT disabled, UNSAT enabled.
    let resp_after_denied = [
        "{act0}",
        "{req0}",
        "(not {allow0})",
        "(= {key0} \"k-1\")",
        "(= {in0} 42)",
        "{act1}",
        "{resp1}",
        "(not {req1})",
        "(not {err1})",
        "(= {key1} \"k-1\")",
        "(= {in1} 42)",
    ];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&disabled, &resp_after_denied),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("response after denied disabled"),
        IncrementalCheckResult::Sat { .. }
    ));
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &resp_after_denied),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("response after denied enabled"),
        IncrementalCheckResult::Unsat { .. }
    ));

    // Case 3: Response after allowed request with mismatched input payload -> UNSAT when enabled.
    let resp_bad_input = [
        "{act0}",
        "{req0}",
        "{allow0}",
        "(= {key0} \"k-2\")",
        "(= {in0} 42)",
        "{act1}",
        "{resp1}",
        "(not {req1})",
        "(not {err1})",
        "(= {key1} \"k-2\")",
        "(= {in1} 99)",
    ];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &resp_bad_input),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("response mismatched input enabled"),
        IncrementalCheckResult::Unsat { .. }
    ));

    // Case 4: Valid allowed request paired with matching response -> SAT when enabled.
    let valid_pair = [
        "{act0}",
        "{req0}",
        "(not {resp0})",
        "(not {err0})",
        "{allow0}",
        "(= {key0} \"k-ok\")",
        "(= {in0} 42)",
        "{act1}",
        "(not {req1})",
        "{resp1}",
        "(not {err1})",
        "(= {key1} \"k-ok\")",
        "(= {in1} 42)",
        "(not {act2})",
    ];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &valid_pair),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("valid paired response"),
        IncrementalCheckResult::Sat { .. }
    ));

    // Case 5: Error following a denied request is permitted; duplicate outcome or duplicate request key is UNSAT.
    let err_after_denied = [
        "{act0}",
        "{req0}",
        "(not {resp0})",
        "(not {err0})",
        "(not {allow0})",
        "(= {key0} \"k-err\")",
        "{act1}",
        "(not {req1})",
        "(not {resp1})",
        "{err1}",
        "(= {key1} \"k-err\")",
        "(not {act2})",
    ];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &err_after_denied),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("error after denied request"),
        IncrementalCheckResult::Sat { .. }
    ));

    let dup_outcome = [
        "{act0}",
        "{req0}",
        "(not {resp0})",
        "(not {err0})",
        "{allow0}",
        "(= {key0} \"k-dup\")",
        "(= {in0} 7)",
        "{act1}",
        "(not {req1})",
        "{resp1}",
        "(not {err1})",
        "(= {key1} \"k-dup\")",
        "(= {in1} 7)",
        "{act2}",
        "(not {req2})",
        "(not {resp2})",
        "{err2}",
        "(= {key2} \"k-dup\")",
    ];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &dup_outcome),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("duplicate outcome rejected"),
        IncrementalCheckResult::Unsat { .. }
    ));

    let dup_req_key = [
        "{act0}",
        "{req0}",
        "(not {resp0})",
        "(not {err0})",
        "(= {key0} \"k-same\")",
        "{act1}",
        "{req1}",
        "(not {resp1})",
        "(not {err1})",
        "(= {key1} \"k-same\")",
        "(not {act2})",
    ];
    assert!(matches!(
        session
            .check_scoped(
                &build_step_frame(&enabled, &dup_req_key),
                &[],
                &[],
                false,
                CoreValidity::Unbounded,
            )
            .await
            .expect("duplicate request key rejected"),
        IncrementalCheckResult::Unsat { .. }
    ));

    session.close().await;
}
