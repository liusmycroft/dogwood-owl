use cedar_policy_symcc::{CedarSymCompiler, always_denies_asserts};
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema, UNPINNED_EVENT_SCHEMA};

use crate::*;

const SCHEMA: &str = r#"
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
        action "Revoke" appliesTo {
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

fn default_schemas() -> (ServiceSchema, PolicySchema) {
    (
        ServiceSchema::defaults(),
        PolicySchema::from_cedarschema_str(SCHEMA).expect("schema 解析成功"),
    )
}

fn compile(src: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
    let (svc, pol) = default_schemas();
    CompiledDogwoodBundle::from_source(src, &svc, &pol, cfg).expect("策略编译成功")
}

/// 测试 1：Tier-1 窗口单调性 UNSAT（5m => 10m 全域证明）与反向 SAT 原生重放（10m => 5m）。
#[tokio::test]
async fn test_01_window_monotonicity_tier1_unsat_and_reverse_replay() {
    let cfg = AnalysisConfig::default();
    let p_5m = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 5m Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );
    let p_10m = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );

    // 5m 严格蕴含 10m：在 Tier-1 即证 UNSAT。
    let rep_ok = check_implies(&p_5m, &p_10m, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("check_implies 执行成功");
    assert!(rep_ok.passed, "5m 策略应蕴含 10m 策略: {rep_ok}");
    let transfer_ok = rep_ok
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer 环境");
    assert!(matches!(
        transfer_ok.outcome,
        CheckOutcome::Proved {
            scope: ProofScope {
                tier_used: TierLevel::Tier1AbstractOver,
                ..
            }
        }
    ));

    // 反向 10m => 5m 不成立：产出经过原生 Authorizer 重放的 VerifiedReplay 反例。
    let rep_bad = check_implies(&p_10m, &p_5m, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("反向 check_implies 执行成功");
    assert!(!rep_bad.passed, "10m 不应蕴含 5m");
    let transfer_bad = rep_bad
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer 环境");
    match &transfer_bad.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
        }
        other => panic!("期望 VerifiedReplay 反例，实际得到: {other:?}"),
    }
}

/// 测试 2：Tier-2 498/499 重数边界（Observe-Before-Decide 含当前步 +1）与物化原生重放。
#[tokio::test]
async fn test_02_tier2_multiplicity_498_499_boundary_and_replay() {
    let cfg = AnalysisConfig::default();
    let p_499 = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 499 } };
        "#,
        &cfg,
    );
    let p_500 = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 500 } };
        "#,
        &cfg,
    );

    let cert = classify_bundle(&p_499, &cfg).expect("分类成功");
    assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(cert.fragment, Some(DecidableFragment::FlatMultiplicity));

    // >= 500 严格蕴含 >= 499。
    let ok = check_implies(&p_500, &p_499, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("500 => 499 成功");
    assert!(ok.passed, ">=500 必须蕴含 >=499: {ok}");

    // >= 499 不蕴含 >= 500：需要恰好 498 条历史 + 1 条当前请求 = 499 条事件。
    let bad = check_implies(&p_499, &p_500, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("499 => 500 成功");
    assert!(!bad.passed, ">=499 不应蕴含 >=500");
    let transfer = bad
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer");
    match &transfer.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(
                witness.events.len(),
                499,
                "Observe-Before-Decide 下需恰好 498 历史 + 1 当前 = 499 事件"
            );
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
        }
        other => panic!("期望 499 事件 VerifiedReplay 反例，实际: {other:?}"),
    }
}

/// 测试 3：决策 2A 超万条重数模型直接签发 `SymbolicSatOverBudget`（跳过物理展开）。
#[tokio::test]
async fn test_03_decision_2a_over_budget_symbolic_sat() {
    let cfg = AnalysisConfig::default();
    assert_eq!(cfg.replay_budget.max_replay_events, 10_000);
    let p_huge = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 12000 } };
        "#,
        &cfg,
    );

    let outcome = check_always_denies(&p_huge, &cfg)
        .await
        .expect("check_always_denies 执行成功");
    match outcome {
        CheckOutcome::SymbolicSat {
            scope,
            required_len,
            witness,
            ..
        } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert!(
                required_len >= 12_000,
                "required_len 应 >= 12000，实际 {required_len}"
            );
            let w = witness.expect("应保留符号见证信息");
            assert!(matches!(
                w.status,
                WitnessStatus::SymbolicSatOverBudget {
                    max_replay: 10_000,
                    ..
                }
            ));
            assert!(
                w.events.len() <= 10,
                "超预算必须跳过万级物理展开，仅保留代表槽与当前步（实际 {}）",
                w.events.len()
            );
        }
        other => panic!("期望 SymbolicSat(SymbolicSatOverBudget)，实际: {other:?}"),
    }
}

/// 测试 4：Tier-2 `sum_within` 纯 LIA 64 位位分解与原生重放验真。
#[tokio::test]
async fn test_04_tier2_sum_within_lia_and_replay() {
    let cfg = AnalysisConfig::default();
    let p_sum = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when {
            temporal {
                sum_within(a, 1h, Demo::Action::"Transfer"::request{ input.amount: a }) >= 1000
            }
        };
        "#,
        &cfg,
    );

    let cert = classify_bundle(&p_sum, &cfg).expect("sum 策略分类成功");
    assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(cert.fragment, Some(DecidableFragment::FlatMultiplicity));

    let outcome = check_always_denies(&p_sum, &cfg)
        .await
        .expect("sum check_always_denies 执行成功");
    match outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("期望 sum_within VerifiedReplay 反例，实际: {other:?}"),
    }
}

/// 测试 5：Tier-3 `since` 与 `previous` 全算子求解 + `check_temporal_satisfiable`。
#[tokio::test]
async fn test_05_tier3_since_previous_and_temporal_satisfiable() {
    let cfg = AnalysisConfig {
        max_history_k: 4,
        ..AnalysisConfig::default()
    };
    let p_since = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when {
            temporal {
                !Demo::Action::"Revoke"::request{} since within 10m Demo::Action::"Approve"::request{}
            }
        };
        "#,
        &cfg,
    );

    let cert = classify_bundle(&p_since, &cfg).expect("since 分类成功");
    assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
    assert!(matches!(
        cert.fragment,
        Some(DecidableFragment::SmallTraceMem0 { .. })
    ));

    let mut cfg_bounded = cfg.clone();
    cfg_bounded.tier2.mem0_complete_k_cap = 0;
    cfg_bounded.tier2.enable_clock_monitor = false;
    let cert_bounded = classify_bundle(&p_since, &cfg_bounded).expect("since 关闭 F_mem0 分类成功");
    assert_eq!(cert_bounded.tier, TierLevel::Tier3BoundedK(4));

    let deny_res = check_always_denies(&p_since, &cfg)
        .await
        .expect("since check_always_denies 执行成功");
    match deny_res {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("期望 since VerifiedReplay 反例，实际: {other:?}"),
    }

    let leaf_id = p_since.executable_leaves()[0].id.clone();
    let rule_id = p_since
        .lowered()
        .as_cedar()
        .policies()
        .next()
        .expect("含 1 条规则")
        .id()
        .to_string();
    let sat_res = check_temporal_satisfiable(&p_since, &rule_id, &leaf_id, &cfg)
        .await
        .expect("check_temporal_satisfiable 执行成功");
    assert!(
        matches!(
            sat_res,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "since 时序叶应可满足并通过原生录制引擎验真: {sat_res:?}"
    );
}

/// 测试 6：乱序 `Arrival` 分歧——Global 相对化 `previous` 与 Partitioned 局部 `previous` 检出分歧并原生重放。
#[tokio::test]
async fn test_06_arrival_out_of_order_global_vs_partitioned_divergence() {
    let policy_src = r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when {
            temporal {
                previous within 5s Demo::Action::"Approve"::request{}
            }
        };
    "#;
    let global_cfg = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        engine_mode: EngineMode::Global,
        max_history_k: 3,
        ..AnalysisConfig::default()
    };
    let part_cfg = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        engine_mode: EngineMode::Partitioned,
        max_history_k: 3,
        ..AnalysisConfig::default()
    };
    let b_global = compile(policy_src, &global_cfg);
    let b_part = compile(policy_src, &part_cfg);
    assert_eq!(b_global.engine_mode(), EngineMode::Global);
    assert_eq!(b_part.engine_mode(), EngineMode::Partitioned);

    // 乱序 Arrival 下，Global 相对化允许 (Approve@0, Revoke@100, Transfer@1) 通过而 Partitioned 拒绝。
    let rep = check_implies(
        &b_global,
        &b_part,
        DeploymentSchedule::ColdStart,
        &global_cfg,
    )
    .await
    .expect("Arrival 分歧检查成功");
    assert!(
        !rep.passed,
        "乱序 Arrival 下 Global 与 Partitioned 必须检出分歧"
    );
    let transfer = rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer");
    match &transfer.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
            assert!(witness.events.len() >= 3, "乱序分歧至少需要 3 条事件");
        }
        other => panic!("期望 Arrival 分歧 VerifiedReplay 反例，实际: {other:?}"),
    }
}

/// 测试 7：`HostStrict` 溢出权限扩大检出与 `check_never_errors`。
#[tokio::test]
async fn test_07_host_strict_overflow_privilege_escalation_and_never_errors() {
    let old_src = r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount > 0 };
        forbid(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount + 1 < 0 };
    "#;
    let new_src = r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount > 0 };
    "#;

    let strict_cfg = AnalysisConfig::default();
    let old_b = compile(old_src, &strict_cfg);
    let new_b = compile(new_src, &strict_cfg);

    // 1. check_never_errors 检出 old 在 amount == i64::MAX 触发算术溢出错误。
    let err_res = check_never_errors(&old_b, &strict_cfg)
        .await
        .expect("check_never_errors 执行成功");
    match err_res {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(!witness.verdicts[0].errors.is_empty());
        }
        other => panic!("期望溢出错误 VerifiedReplay 反例，实际: {other:?}"),
    }

    // 2. HostStrict 下 old 在 i64::MAX 因报错被 fail-closed 拒绝，而 new 允许，故 new => old 失败！
    let strict_rep = check_implies(&new_b, &old_b, DeploymentSchedule::ColdStart, &strict_cfg)
        .await
        .expect("HostStrict check_implies 执行成功");
    assert!(
        !strict_rep.passed,
        "HostStrict 下移除溢出 forbid 会扩大 i64::MAX 权限"
    );
    let t_strict = strict_rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer");
    match &t_strict.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
            assert!(!witness.verdicts[1].errors.is_empty());
        }
        other => panic!("期望 HostStrict 权限扩大反例，实际: {other:?}"),
    }

    // 3. CedarRaw 下 old 跳过报错的 forbid，两侧均允许 amount > 0，故 new => old 通过。
    let raw_cfg = AnalysisConfig {
        decision_mode: DecisionMode::CedarRaw,
        ..AnalysisConfig::default()
    };
    let raw_rep = check_implies(&new_b, &old_b, DeploymentSchedule::ColdStart, &raw_cfg)
        .await
        .expect("CedarRaw check_implies 执行成功");
    assert!(
        raw_rep.passed,
        "CedarRaw 下跳过报错 forbid 后 new 蕴含 old: {raw_rep}"
    );
}

/// 测试 8：决策 1A——Provider EUF 同余 UNSAT + 单次原生 Rhai 复核（成功签发 VerifiedReplay，不符保守降级 Unknown）。
#[tokio::test]
async fn test_08_decision_1a_provider_euf_and_single_rhai_replay() {
    let cfg = AnalysisConfig::default();
    let pol_schema = PolicySchema::from_cedarschema_str(SCHEMA).expect("schema 解析成功");

    // 8a + 8b：Rhai 始终返回 100。
    let prov_100 = ProviderDeclarations::from_json(
        r#"{
            "availableProviders": {
                "Risk::Score": {
                    "argumentTypes": [{ "paramType": "integer" }],
                    "outputType": { "paramType": "integer" },
                    "implementation": { "kind": "rhai", "script": "fn evaluate(x) { 100 }" }
                }
            }
        }"#,
    )
    .expect("provider JSON 解析成功");
    let svc_100 = ServiceSchema::builder()
        .providers(prov_100)
        .build()
        .expect("service schema 构建成功");

    let p_ge_80 = CompiledDogwoodBundle::from_source(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { Risk::Score(context.input.amount) >= 80 };
        "#,
        &svc_100,
        &pol_schema,
        &cfg,
    )
    .expect("p_ge_80 编译成功");
    let p_ge_50 = CompiledDogwoodBundle::from_source(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { Risk::Score(context.input.amount) >= 50 };
        "#,
        &svc_100,
        &pol_schema,
        &cfg,
    )
    .expect("p_ge_50 编译成功");

    // 8a：靠 EUF 同余公理直接证 UNSAT（Score(x)>=80 => Score(x)>=50）。
    let euf_rep = check_implies(&p_ge_80, &p_ge_50, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("Provider EUF check_implies 成功");
    assert!(
        euf_rep.passed,
        "同实现 Provider 的阈值收紧应通过 EUF 同余证明: {euf_rep}"
    );
    let t_euf = euf_rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer");
    assert!(matches!(
        t_euf.outcome,
        CheckOutcome::Proved {
            scope: ProofScope {
                provider_tier: ProviderModelTier::ExactKnown,
                ..
            }
        }
    ));

    let mut cfg_euf_only = cfg.clone();
    cfg_euf_only.tier2.compile_pure_rhai = false;
    cfg_euf_only.tier2.provider_cegar_max_rounds = 0;
    let euf_only_rep = check_implies(
        &p_ge_80,
        &p_ge_50,
        DeploymentSchedule::ColdStart,
        &cfg_euf_only,
    )
    .await
    .expect("Provider EUF-only check_implies 成功");
    assert!(euf_only_rep.passed);
    let t_euf_only = euf_only_rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer");
    assert!(matches!(
        t_euf_only.outcome,
        CheckOutcome::Proved {
            scope: ProofScope {
                provider_tier: ProviderModelTier::UninterpretedCongruence,
                ..
            }
        }
    ));

    // 8b：单次原生 Rhai 复核命中（脚本恒返 100 >= 80）-> 签发 VerifiedReplay。
    let allow_res = check_always_denies(&p_ge_80, &cfg)
        .await
        .expect("Provider check_always_denies 成功");
    match allow_res {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("Rhai 返回 100 时单次复核应签发 VerifiedReplay，实际: {other:?}"),
    }

    // 8c：Rhai 始终返回 0，使 Score(x) >= 80 实际不可满足；黑盒 EUF 猜测 SAT 后经单次 Rhai 复核不符，保守降级 Unknown。
    let prov_0 = ProviderDeclarations::from_json(
        r#"{
            "availableProviders": {
                "Risk::Score": {
                    "argumentTypes": [{ "paramType": "integer" }],
                    "outputType": { "paramType": "integer" },
                    "implementation": { "kind": "rhai", "script": "fn evaluate(x) { 0 }" }
                }
            }
        }"#,
    )
    .expect("provider_0 JSON 解析成功");
    let svc_0 = ServiceSchema::builder()
        .providers(prov_0)
        .build()
        .expect("service_0 构建成功");
    let p_unreach = CompiledDogwoodBundle::from_source(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { Risk::Score(context.input.amount) >= 80 };
        "#,
        &svc_0,
        &pol_schema,
        &cfg,
    )
    .expect("p_unreach 编译成功");
    let exact_proved = check_always_denies(&p_unreach, &cfg)
        .await
        .expect("Provider 精确 Rhai 编译查询执行成功");
    assert!(
        matches!(
            exact_proved,
            CheckOutcome::Proved {
                scope: ProofScope {
                    provider_tier: ProviderModelTier::ExactKnown,
                    ..
                }
            }
        ),
        "纯 Rhai 恒返 0 默认应通过 ExactKnown 直接证明 UNSAT，实际: {exact_proved:?}"
    );
    let downgrade = check_always_denies(&p_unreach, &cfg_euf_only)
        .await
        .expect("Provider 降级查询执行成功");
    match downgrade {
        CheckOutcome::Unknown { reason } => {
            assert!(
                reason.contains("UninterpretedCongruence"),
                "降级理由须注明 ProviderModelTier::UninterpretedCongruence: {reason}"
            );
        }
        other => panic!("Rhai 单次复核不符必须降级 Unknown，实际: {other:?}"),
    }
}

/// 测试 9：`check_always_allows`、`check_equivalent` 与 `check_disjoint` 正反用例。
#[tokio::test]
async fn test_09_always_allows_equivalent_and_disjoint() {
    let cfg = AnalysisConfig::default();
    let allow_all = compile(
        r#"permit(principal is Demo::Agent, action, resource is Demo::Account);"#,
        &cfg,
    );
    assert!(matches!(
        check_always_allows(&allow_all, &cfg)
            .await
            .expect("always_allows"),
        CheckOutcome::Proved { .. }
    ));

    let p_a = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount >= 10 && context.input.amount <= 20 };
        "#,
        &cfg,
    );
    let p_a_equiv = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount > 9 && context.input.amount < 21 };
        "#,
        &cfg,
    );
    let p_b = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount >= 100 };
        "#,
        &cfg,
    );

    let eq_ok = check_equivalent(&p_a, &p_a_equiv, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("check_equivalent");
    assert!(eq_ok.passed, "等价策略应通过 check_equivalent: {eq_ok}");

    let eq_bad = check_equivalent(&p_a, &p_b, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("check_equivalent 反向");
    assert!(!eq_bad.passed, "不等价策略必须产出 VerifiedReplay 反例");

    let disj_ok = check_disjoint(&p_a, &p_b, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("check_disjoint 通过");
    assert!(
        disj_ok.passed,
        "[10,20] 与 [100,+inf) 应互不相交: {disj_ok}"
    );

    let disj_bad = check_disjoint(&p_a, &p_a_equiv, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("check_disjoint 失败");
    assert!(!disj_bad.passed, "相交策略必须检出反例");
}

/// 测试 10：`DeploymentSchedule::LiveUpdate { switch_at }` 原地热更新双历史投影与重放核验。
#[tokio::test]
async fn test_10_live_update_schedule_dual_history_replay() {
    let cfg = AnalysisConfig {
        max_history_k: 3,
        ..AnalysisConfig::default()
    };
    let old_p = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 5m Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );
    let new_p = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );
    let rep = check_implies(
        &new_p,
        &old_p,
        DeploymentSchedule::LiveUpdate { switch_at: 1 },
        &cfg,
    )
    .await
    .expect("LiveUpdate check_implies 执行成功");
    assert!(!rep.passed, "热更新放宽窗口应检出新增权限反例");
    let t = rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer");
    match &t.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(
                witness.schedule,
                DeploymentSchedule::LiveUpdate { switch_at: 1 }
            );
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
        }
        other => panic!("期望 LiveUpdate VerifiedReplay 反例，实际: {other:?}"),
    }
}

/// 测试 11：`JoinedProxySolver` 流式拦截、模型过滤、假设核与 17 项 `RESERVED_SMT_SYMBOLS` 保护。
#[tokio::test]
async fn test_11_joined_proxy_solver_streaming_filter_assumptions_and_reserved_symbols() {
    let cfg = AnalysisConfig::default();
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&cfg).expect("解析 cvc5");

    // 1. 端到端验证 CedarSymCompiler::new(JoinedProxySolver) 在注入二元与大整数扩展符号时仍能原生解码 Env。
    let p = compile(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount > 10 };
        "#,
        &cfg,
    );
    let transfer = p
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Transfer"))
        .expect("含 Transfer");

    let mut proxy = JoinedProxySolver::new(proc_cfg.clone());
    let mut frame = proxy.begin_frame();
    frame.extension_script = vec![
        "(declare-fun dw_q0_bin (Int Int) Int)".into(),
        "(declare-const dw_q0_big Int)".into(),
        "(assert (= (dw_q0_bin 1 2) 3))".into(),
        "(assert (= dw_q0_big 340282366920938463463374607431768211456))".into(), // 2^128，超过 u128!
    ];
    frame.value_queries = vec!["dw_q0_big".into()];
    proxy.arm_frame(frame);

    let mut symcc = CedarSymCompiler::new(proxy).expect("构造 CedarSymCompiler");
    let wfa = always_denies_asserts(transfer.compiled_pset());
    let env_opt = symcc
        .check_sat(&wfa)
        .await
        .expect("过滤扩展符号后 symcc 0.8.0 原生解码器应成功返回 Env");
    assert!(env_opt.is_some(), "应解码出具体 Cedar Env 反例");
    let extracted = match symcc.solver().last_result() {
        Some(ProxyCheckResult::Sat {
            extracted_values, ..
        }) => extracted_values.clone(),
        other => panic!("期望同帧 Sat 提取结果，实际: {other:?}"),
    };
    assert_eq!(
        extracted[0].1, "340282366920938463463374607431768211456",
        "同帧 get-value 应精确读回超大整数"
    );
    symcc.solver_mut().clean_up().await;

    // 2. 验证 check-sat-assuming 与 get-unsat-assumptions。
    let mut proxy2 = JoinedProxySolver::new(proc_cfg);
    let mut f2 = proxy2.begin_frame();
    f2.extension_script = vec![
        "(declare-const dw_q0_a Bool)".into(),
        "(declare-const dw_q0_b Bool)".into(),
        "(declare-const dw_q0_c Bool)".into(),
        "(assert (=> dw_q0_a (not dw_q0_b)))".into(),
    ];
    f2.assumptions = vec!["dw_q0_a".into(), "dw_q0_b".into(), "dw_q0_c".into()];
    let res = proxy2
        .execute_raw_frame("", &f2)
        .await
        .expect("check-sat-assuming 成功");
    match res {
        ProxyCheckResult::Unsat {
            unsat_assumptions,
            core_status,
        } => {
            assert!(unsat_assumptions.contains(&"dw_q0_a".to_string()));
            assert!(unsat_assumptions.contains(&"dw_q0_b".to_string()));
            assert!(matches!(
                core_status,
                crate::UnsatCoreStatus::Assumptions(_)
            ));
        }
        other => panic!("期望 Unsat 及假设核，实际: {other:?}"),
    }
    proxy2.clean_up().await;

    // 3. 验证 rename_cedar_block 保护全部 17 个 RESERVED_SMT_SYMBOLS。
    assert_eq!(RESERVED_SMT_SYMBOLS.len(), 17);
    let sample = r#"
        (declare-datatype Option (par (X) ((none) (some (val X)))))
        (declare-datatype Decimal ((Decimal (decimalVal (_ BitVec 64)))))
        (declare-datatype E0 ((E0 (E0_eid String))))
        (declare-const t0 (Option E0))
        (assert (= t0 (some (E0 "a"))))
    "#;
    let items = crate::sexpr::parse_smt_items(sample).expect("解析 SMT");
    let mut builtins = std::collections::BTreeSet::new();
    let renamed = crate::sexpr::rename_cedar_block(&items, "rhs_", &mut builtins);
    let text: String = renamed
        .iter()
        .map(|i| i.expr.render())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(text.contains("rhs_E0") && text.contains("rhs_t0"));
    assert!(
        !text.contains("rhs_Option") && !text.contains("rhs_Decimal") && !text.contains("rhs_some")
    );
}

/// 测试 12：Phase 4 通用单环境查询接口 `solve_env_custom_query`（含零历史 Observe-Before-Decide 语义）。
#[tokio::test]
async fn test_12_solve_env_custom_query_zero_history_observe_before_decide() {
    let cfg = AnalysisConfig::default();
    let unpinned_svc = ServiceSchema::builder()
        .event_schema_str(UNPINNED_EVENT_SCHEMA)
        .build()
        .expect("unpinned service");
    let pol = PolicySchema::from_cedarschema_str(SCHEMA).expect("schema");
    let bundle = CompiledDogwoodBundle::from_source(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 1 } };
        "#,
        &unpinned_svc,
        &pol,
        &cfg,
    )
    .expect("编译成功");

    let transfer = bundle
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Transfer"))
        .expect("含 Transfer");

    // Observe-Before-Decide：在 ZeroHistory（τ = ∅）下，当前 Transfer 请求先入库，count_within >= 1 恒真！
    let q_allow = CustomEnvQuery {
        target_terms: vec![transfer.decision_term(cfg.decision_mode).clone()],
        mode: EnvQueryMode::ZeroHistory,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: std::collections::BTreeMap::new(),
    };
    let res_allow = solve_env_custom_query(&bundle, transfer, &q_allow, &cfg)
        .await
        .expect("ZeroHistory allow 查询成功");
    assert!(
        matches!(
            res_allow,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ref events,
                    ..
                }
            } if events.len() == 1
        ),
        "零历史 Observe-Before-Decide 下当前步即贡献 1 次计数，应产出 1 步 VerifiedReplay: {res_allow:?}"
    );

    // 反向检查 ZeroHistory 下是否存在 Deny（应 UNSAT Proved，因为 Transfer 自身永远满足 count >= 1）。
    let q_deny = CustomEnvQuery {
        target_terms: vec![cedar_policy_symcc::term_factory::not(
            transfer.decision_term(cfg.decision_mode).clone(),
        )],
        mode: EnvQueryMode::ZeroHistory,
        expected_decision: Some(DecisionKind::Deny),
        expect_error: false,
        expected_leaves: std::collections::BTreeMap::new(),
    };
    let res_deny = solve_env_custom_query(&bundle, transfer, &q_deny, &cfg)
        .await
        .expect("ZeroHistory deny 查询成功");
    assert!(
        matches!(
            res_deny,
            CheckOutcome::Proved {
                scope: ProofScope {
                    tier_used: TierLevel::Tier0ZeroHistory,
                    history_bound: Some(0),
                    ..
                }
            }
        ),
        "ZeroHistory 下 Transfer 永不拒绝，应 Proved(Tier0ZeroHistory): {res_deny:?}"
    );
}

// ===========================================================================
// State 3 第 1 轮迭代专项回归测试（覆盖 C-1..C-5, M-1..M-4, m-1..m-2）
// ===========================================================================

/// C-1 回归：Tier-1 必须将 `let_env` 绑定环境拼入 `canonical_cond_key`，消除跨窗口虚假 Proved。
#[tokio::test]
async fn regression_c1_tier1_let_env_cross_window_soundness() {
    let (svc, pol) = default_schemas();
    let cfg = AnalysisConfig {
        max_history_k: 4,
        ..AnalysisConfig::default()
    };
    let p1_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            exists (n: Long). (
                (count_within(5m, Demo::Action::"Approve"::request{})) == n
                && formerly within 1h Demo::Action::"Revoke"::request{ input.amount: n }
            )
        };
    "#;
    let p2_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            exists (n: Long). (
                (count_within(10m, Demo::Action::"Approve"::request{})) == n
                && formerly within 1h Demo::Action::"Revoke"::request{ input.amount: n }
            )
        };
    "#;
    let b1 = CompiledDogwoodBundle::from_source(p1_src, &svc, &pol, &cfg).expect("P1 编译");
    let b2 = CompiledDogwoodBundle::from_source(p2_src, &svc, &pol, &cfg).expect("P2 编译");

    let rep = check_implies(&b1, &b2, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("check_implies(P1, P2)");
    assert!(
        !rep.passed,
        "P1 不蕴含 P2，严禁在 Tier-1 误判 Proved: {rep}"
    );
    let transfer = rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer 环境");
    match &transfer.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
        }
        other => panic!("P1 => P2 应产出 VerifiedReplay 反例，实际: {other:?}"),
    }

    let self_rep = check_implies(&b1, &b1, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("自蕴含");
    assert!(self_rep.passed, "P1 自蕴含应成立: {self_rep}");
}

/// C-2 回归：复合类型（Record / Set）支持精确相等判定；暂不支持的扩展类型保守返回 Unknown，严禁虚假 Proved。
#[tokio::test]
async fn regression_c2_composite_record_set_and_unsupported_ext_fallback() {
    let cfg = AnalysisConfig::default();
    let (svc, pol) = default_schemas();

    // 2a. Record 相等（context.input == context.input）必须产出 VerifiedReplay。
    let rec_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            formerly within 1h (
                Demo::Action::"Approve"::request{}
                && context.input == context.input
            )
        };
    "#;
    let b_rec = CompiledDogwoodBundle::from_source(rec_src, &svc, &pol, &cfg).expect("Record 编译");
    let res_rec = check_always_denies(&b_rec, &cfg)
        .await
        .expect("Record 查询");
    assert!(
        matches!(
            res_rec,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "Record 自等条件应可满足并产出 VerifiedReplay，实际: {res_rec:?}"
    );

    // 2b. Set 相等（context.input.tags == context.input.tags）必须产出 VerifiedReplay。
    let set_schema = r#"
        namespace Demo {
            entity Agent;
            entity Account;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { tags: Set<String> } },
            };
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { tags: Set<String> } },
            };
        }
    "#;
    let set_pol = PolicySchema::from_cedarschema_str(set_schema).expect("Set schema");
    let set_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            formerly within 1h (
                Demo::Action::"Approve"::request{}
                && context.input.tags == context.input.tags
            )
        };
    "#;
    let b_set =
        CompiledDogwoodBundle::from_source(set_src, &svc, &set_pol, &cfg).expect("Set 编译");
    let res_set = check_always_denies(&b_set, &cfg).await.expect("Set 查询");
    assert!(
        matches!(
            res_set,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "Set 自等条件应可满足并产出 VerifiedReplay，实际: {res_set:?}"
    );

    // 2c. 含可选字段的复合 Record 相等（context.input == context.input）须产出 VerifiedReplay；
    // 同时核验暂不支持类型（SymVal::unsupported）与异构 SmtSet 经受检接口返回 None（触发保守 Unknown）。
    let opt_rec_schema = r#"
        namespace Demo {
            entity Agent;
            entity Account;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { label?: String, amount: Long } },
            };
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { label?: String, amount: Long } },
            };
        }
    "#;
    let opt_pol = PolicySchema::from_cedarschema_str(opt_rec_schema).expect("opt rec schema");
    let opt_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            formerly within 1h (
                Demo::Action::"Approve"::request{}
                && context.input == context.input
            )
        };
    "#;
    let b_opt =
        CompiledDogwoodBundle::from_source(opt_src, &svc, &opt_pol, &cfg).expect("opt rec 编译");
    let res_opt = check_always_denies(&b_opt, &cfg)
        .await
        .expect("opt rec 查询");
    assert!(
        matches!(
            res_opt,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "含可选字段的复合 Record 自等须产出 VerifiedReplay，实际: {res_opt:?}"
    );
    assert!(
        crate::encoder::sym_dom_eq_checked(
            &crate::encoder::SymVal::unsupported("ext:ipaddr"),
            &crate::encoder::SymVal::unsupported("ext:ipaddr"),
        )
        .is_none(),
        "Unsupported 载荷经受检相等必须返回 None，严禁折叠为 false"
    );
    let s1 = crate::encoder::SymVal {
        pres: "true".into(),
        payload: crate::encoder::SymPayload::SmtSet {
            smt: "s1".into(),
            elem_sort: "E0".into(),
            elem_ty: cedar_policy_symcc::term_type::TermType::String,
        },
    };
    let s2 = crate::encoder::SymVal {
        pres: "true".into(),
        payload: crate::encoder::SymPayload::SmtSet {
            smt: "s2".into(),
            elem_sort: "rhs_E0".into(),
            elem_ty: cedar_policy_symcc::term_type::TermType::String,
        },
    };
    assert!(
        crate::encoder::sym_dom_eq_checked(&s1, &s2).is_none(),
        "异构 SMT sort 集合比较必须返回 None 触发保守 Unknown"
    );
}

/// C-3 回归：含 Comparison 等式绑定或 Or 分支绑定的 Sum 须回退 Tier-3 并产出 VerifiedReplay。
#[tokio::test]
async fn regression_c3_tier2_sum_eq_binding_and_or_branch_fallback() {
    let (svc, pol) = default_schemas();
    let cfg = AnalysisConfig {
        max_history_k: 3,
        ..AnalysisConfig::default()
    };

    let eq_sum_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            (sum a for (a: Long), (t: Timepoint). where (
                formerly within 1h (Demo::Action::"Approve"::request{} && a == 10 && tp(t))
            )) >= 10
        };
    "#;
    let b_eq =
        CompiledDogwoodBundle::from_source(eq_sum_src, &svc, &pol, &cfg).expect("eq sum 编译");
    let cert_eq = classify_bundle(&b_eq, &cfg).expect("eq sum 分类");
    assert!(
        matches!(cert_eq.tier, TierLevel::Tier3BoundedK(_)),
        "等式产生器 Sum 应回退 Tier-3，实际: {:?}",
        cert_eq.tier
    );
    let res_eq = check_always_denies(&b_eq, &cfg).await.expect("eq sum 查询");
    assert!(
        matches!(
            res_eq,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "等式产生器 Sum 应产出 VerifiedReplay，实际: {res_eq:?}"
    );

    // 3b. 直接构造含 Or 分支绑定的 Sum AST，验证分类器拒绝归入 Tier-2（须回退 Tier-3）。
    use dogwood_language::temporal_ast::{
        Condition, ConditionKind, NamedArg, Predicate, Term as TTerm,
    };
    let sp = b_eq.executable_leaves()[0].condition.span;
    let make_pred = |act: &str| Condition {
        span: sp,
        kind: ConditionKind::Predicate(Predicate {
            span: sp,
            namespace: vec!["Demo".into(), "Action".into()],
            action: act.into(),
            kind: "request".into(),
            args: vec![NamedArg {
                name: "input.amount".into(),
                value: TTerm::Var("a".into()),
            }],
        }),
    };
    let or_cond = Condition {
        span: sp,
        kind: ConditionKind::Or {
            left: Box::new(make_pred("Approve")),
            right: Box::new(make_pred("Revoke")),
        },
    };
    assert!(
        !crate::tier::sum_var_bound_by_single_positive_pred(&or_cond, "a"),
        "Or 分支绑定 Sum 不应归入 Tier-2 扁平重数片段"
    );
    assert!(
        crate::tier::sum_var_bound_by_single_positive_pred(&make_pred("Approve"), "a"),
        "单一正 Predicate 参数绑定 Sum 应允许归入 Tier-2"
    );
}

/// C-4 回归：同动作多决策签名集合均须可达，零决策签名环境直接判 Proved 无 ReplayMismatch。
#[tokio::test]
async fn regression_c4_multi_decision_sigs_and_zero_decision_env() {
    let multi_ev_schema = r#"
        decision event <A>::request {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            pin callerResource: resourceType(A) = resource,
        }
        decision event <A>::response {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            pin callerResource: resourceType(A) = resource,
        }
    "#;
    let action_schema = r#"
        namespace Demo {
            entity Agent;
            entity Account;
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { amount: Long } },
            };
        }
    "#;
    let svc_multi = ServiceSchema::builder()
        .event_schema_str(multi_ev_schema)
        .build()
        .expect("多决策事件 schema");
    let pol = PolicySchema::from_cedarschema_str(action_schema).expect("动作 schema");
    let cfg = AnalysisConfig::default();

    let src_multi = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            formerly within 10s Demo::Action::"Transfer"::response{}
        };
    "#;
    let b_multi =
        CompiledDogwoodBundle::from_source(src_multi, &svc_multi, &pol, &cfg).expect("多决策编译");

    // 1. Transfer 拥有 request + response 两个决策签名：ZeroHistory 下选 response 一步放行。
    let transfer = &b_multi.envs()[0];
    let q_tr = CustomEnvQuery {
        target_terms: vec![transfer.decision_term(cfg.decision_mode).clone()],
        mode: EnvQueryMode::ZeroHistory,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: std::collections::BTreeMap::new(),
    };
    let res_tr = solve_env_custom_query(&b_multi, transfer, &q_tr, &cfg)
        .await
        .expect("Transfer ZeroHistory 查询");
    match res_tr {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.events.len(), 1);
            assert_eq!(witness.events[0].kind, "response");
        }
        other => panic!("Transfer 零历史应选 response 产出 VerifiedReplay，实际: {other:?}"),
    }

    // 2. 仅含非决策事件 audit 的事件 Schema：无可达决策点，直接判 Proved（严禁抛出 ReplayMismatch）。
    let zero_dec_schema = r#"
        event <A>::audit {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            pin callerResource: resourceType(A) = resource,
        }
    "#;
    let svc_zero = ServiceSchema::builder()
        .event_schema_str(zero_dec_schema)
        .build()
        .expect("零决策事件 schema");
    let b_zero = CompiledDogwoodBundle::from_source(
        r#"permit (principal, action == Demo::Action::"Transfer", resource);"#,
        &svc_zero,
        &pol,
        &cfg,
    )
    .expect("零决策策略编译");
    let res_zero = check_always_denies(&b_zero, &cfg)
        .await
        .expect("零决策环境查询不应抛出 ReplayMismatch");
    assert!(
        matches!(res_zero, CheckOutcome::Proved { .. }),
        "零决策签名环境无可达坏状态，应返回 Proved，实际: {res_zero:?}"
    );
}

/// C-5 回归：`solve_env_custom_query` 逐项具体复核 `target_terms`、正负多叶与 `provider_observations`。
#[tokio::test]
async fn regression_c5_custom_query_target_terms_provider_and_negative_leaf() {
    let prov_schema = r#"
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
    let pol = PolicySchema::from_cedarschema_str(prov_schema).expect("provider schema");
    let cfg = AnalysisConfig::default();

    // 5a. R0 需 Risk::Ok.ok == true（Rhai 恒返 false），R1 无条件放行 tag == "bypass"。
    // 查询 target_terms = [allow, r0_matches]：重放虽借 R1 得 Allow，但 r0_matches 为 false，
    // 须遵循决策 1A 保守降级为 Unknown（注明 UninterpretedCongruence）。
    let decls_false = ProviderDeclarations::from_json(
        r#"{
            "availableProviders": {
                "Risk::Ok": {
                    "argumentTypes": [{ "paramType": "string" }],
                    "outputType": {
                        "paramType": "record",
                        "fields": { "ok": { "paramType": "bool" } },
                        "required": ["ok"]
                    },
                    "implementation": {
                        "kind": "rhai",
                        "script": "fn evaluate(tag) { #{ ok: false } }"
                    }
                }
            }
        }"#,
    )
    .expect("false provider");
    let svc_false = ServiceSchema::builder()
        .providers(decls_false)
        .build()
        .expect("svc_false");
    let src_bypass = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when { context.input.tag == "bypass" }
        when guardrails { Risk::Ok(context.input.tag).ok == true };

        permit (principal, action == Demo::Action::"Transfer", resource)
        when { context.input.tag == "bypass" };
    "#;
    let b_false =
        CompiledDogwoodBundle::from_source(src_bypass, &svc_false, &pol, &cfg).expect("编译");
    let env_f = &b_false.envs()[0];
    let r0 = &env_f.compiled_rules()[0];
    let r0_pset = r0.compiled.clone().into_compiled_policyset();
    let r0_asserts = always_denies_asserts(&r0_pset);
    let r0_match_term = r0_asserts.asserts().last().cloned().expect("r0 匹配断言");

    let q_r0 = CustomEnvQuery {
        target_terms: vec![
            env_f.decision_term(cfg.decision_mode).clone(),
            r0_match_term,
        ],
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: std::collections::BTreeMap::new(),
    };
    let res_r0 = solve_env_custom_query(&b_false, env_f, &q_r0, &cfg)
        .await
        .expect("C-5 查询");
    match &res_r0 {
        CheckOutcome::Unknown { reason } => {
            assert!(
                reason.contains("UninterpretedCongruence") && res_r0.is_conservative_unknown(),
                "R0 未被真实 Rhai 复现时应降级为 UninterpretedCongruence 保守 Unknown: {reason}"
            );
        }
        other => panic!("C-5 禁止借 R1 掩盖 R0 假反例，应降级 Unknown，实际: {other:?}"),
    }

    // 5b. Rhai 恒返 true 时，R0 复核通过且 provider_observations 记录真实输出。
    let decls_true = ProviderDeclarations::from_json(
        r#"{
            "availableProviders": {
                "Risk::Ok": {
                    "argumentTypes": [{ "paramType": "string" }],
                    "outputType": {
                        "paramType": "record",
                        "fields": { "ok": { "paramType": "bool" } },
                        "required": ["ok"]
                    },
                    "implementation": {
                        "kind": "rhai",
                        "script": "fn evaluate(tag) { #{ ok: true } }"
                    }
                }
            }
        }"#,
    )
    .expect("true provider");
    let svc_true = ServiceSchema::builder()
        .providers(decls_true)
        .build()
        .expect("svc_true");
    let b_true =
        CompiledDogwoodBundle::from_source(src_bypass, &svc_true, &pol, &cfg).expect("编译");
    let env_t = &b_true.envs()[0];
    let q_t = CustomEnvQuery {
        target_terms: vec![env_t.decision_term(cfg.decision_mode).clone()],
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: std::collections::BTreeMap::new(),
    };
    match solve_env_custom_query(&b_true, env_t, &q_t, &cfg)
        .await
        .expect("true provider 查询")
    {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                !witness.provider_observations.is_empty(),
                "重放见证必须记录真实 Provider 求值结果"
            );
            assert!(
                witness
                    .provider_observations
                    .values()
                    .any(|v| v.get("ok") == Some(&serde_json::Value::Bool(true))),
                "provider_observations 须含 ok=true: {:?}",
                witness.provider_observations
            );
        }
        other => panic!("Rhai 恒真时应产出 VerifiedReplay，实际: {other:?}"),
    }

    // 5c. 负向叶校验：expected_leaves = { leaf_id: false } + target_terms = [!leaf_term]。
    let (svc_d, pol_d) = default_schemas();
    let neg_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            formerly within 10m Demo::Action::"Approve"::request{}
        };
    "#;
    let b_neg =
        CompiledDogwoodBundle::from_source(neg_src, &svc_d, &pol_d, &cfg).expect("负叶编译");
    let leaf_id = b_neg.executable_leaves()[0].id.clone();
    let transfer = b_neg
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Transfer"))
        .expect("含 Transfer");
    let leaf_term = cedar_policy_symcc::term_factory::record_get(
        transfer.symenv().request.context.clone(),
        &smol_str::SmolStr::new(&leaf_id),
    );
    let q_neg = CustomEnvQuery {
        target_terms: vec![cedar_policy_symcc::term_factory::not(leaf_term)],
        mode: EnvQueryMode::ZeroHistory,
        expected_decision: None,
        expect_error: false,
        expected_leaves: std::collections::BTreeMap::new(),
    }
    .with_expected_leaf(&leaf_id, false);
    match solve_env_custom_query(&b_neg, transfer, &q_neg, &cfg)
        .await
        .expect("负叶查询")
    {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Deny);
        }
        other => panic!("负叶校验应产出 VerifiedReplay，实际: {other:?}"),
    }
}

/// M-1 & M-2 回归：验证 09a 配额双规则 < 3s、delta 字面收缩生效、三动作默认 Schema k=8 previous 等价 < 2s。
#[tokio::test]
async fn regression_m1_m2_performance_09a_and_k8_previous() {
    use std::time::Instant;

    // 1. 09a_sum_quota_guard 性能与健全凸箱 J_box（取代不健全的字面阈值 delta 收缩）验证。
    let fdir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/09_full_operator_matrix/09a_sum_quota_guard");
    let ev_src = std::fs::read_to_string(fdir.join("events.dwschema")).expect("events");
    let act_src = std::fs::read_to_string(fdir.join("actions.cedarschema")).expect("actions");
    let pol_src = std::fs::read_to_string(fdir.join("policies.dw")).expect("policies");
    let svc_09a = ServiceSchema::builder()
        .event_schema_str(&ev_src)
        .build()
        .expect("svc 09a");
    let pol_09a = PolicySchema::from_cedarschema_str(&act_src).expect("pol 09a");

    let cfg_shrink = AnalysisConfig::default();
    let b_09a = CompiledDogwoodBundle::from_source(&pol_src, &svc_09a, &pol_09a, &cfg_shrink)
        .expect("09a 编译");
    let cert_shrink = classify_bundle(&b_09a, &cfg_shrink).expect("09a 凸箱分类");
    let sched_shrink = cert_shrink.slot_schedule.as_ref().expect("含重数槽计划");
    assert_eq!(
        sched_shrink.delta_bound,
        crate::I64_MIN_ABS_U64,
        "任意有符号 i64 求和不得按字面阈值收缩 delta，必须保持 2^63: {sched_shrink:?}"
    );
    assert!(
        sched_shrink.full_slots_j <= 64,
        "健全整数凸箱快路径应将 09a 满槽界压至 <= 64，实际: {sched_shrink:?}"
    );
    let mut cfg_noshrink = AnalysisConfig::default();
    cfg_noshrink.tier2.enable_convex_box_bound = false;
    cfg_noshrink.tier2.shrink_delta_from_literals = true;
    let cert_noshrink = classify_bundle(&b_09a, &cfg_noshrink).expect("09a 整数锥分类");
    let sched_noshrink = cert_noshrink.slot_schedule.as_ref().expect("含整数锥计划");
    assert_eq!(sched_noshrink.delta_bound, crate::I64_MIN_ABS_U64);
    assert!(
        sched_noshrink.full_slots_j > sched_shrink.full_slots_j,
        "关闭凸箱快路径时应回退健全整数锥界 J_cert（即使旧开关 shrink_delta_from_literals=true 亦不得误缩）"
    );

    let t0 = Instant::now();
    let d09 = check_always_denies(&b_09a, &cfg_shrink)
        .await
        .expect("09a denies");
    let a09 = check_always_allows(&b_09a, &cfg_shrink)
        .await
        .expect("09a allows");
    let elapsed_09a = t0.elapsed();
    assert!(
        matches!(d09, CheckOutcome::Counterexample { .. })
            && matches!(a09, CheckOutcome::Counterexample { .. }),
        "09a 放行侧与拒绝侧均应产出 VerifiedReplay: d={d09:?}, a={a09:?}"
    );
    assert!(
        elapsed_09a.as_secs_f64() < 3.0,
        "09a 双查询总耗时须 < 3s，实际: {elapsed_09a:?}"
    );

    // 2. 三动作默认 Schema 下 k=8 previous 自等价须在 2s 内通过（验证 M-2 空绑定 Or 折叠 + known_slot 剪枝）。
    let (svc, pol) = default_schemas();
    let cfg_k8 = AnalysisConfig {
        max_history_k: 8,
        ..AnalysisConfig::default()
    };
    let prev_src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            previous within 10s Demo::Action::"Approve"::request{}
        };
    "#;
    let b_prev =
        CompiledDogwoodBundle::from_source(prev_src, &svc, &pol, &cfg_k8).expect("prev 编译");
    // 用不同窗口或显式检查 Tier-3（令两侧分别在 Partitioned vs Global 对比，绕过 Tier-1 共享直接压测 Tier-3 k=8）。
    let cfg_part = AnalysisConfig {
        max_history_k: 8,
        engine_mode: EngineMode::Partitioned,
        ..AnalysisConfig::default()
    };
    let b_prev_part =
        CompiledDogwoodBundle::from_source(prev_src, &svc, &pol, &cfg_part).expect("prev part");
    let t1 = Instant::now();
    let eq_rep = check_equivalent(
        &b_prev,
        &b_prev_part,
        DeploymentSchedule::ColdStart,
        &cfg_k8,
    )
    .await
    .expect("k=8 previous check_equivalent");
    let elapsed_k8 = t1.elapsed();
    assert!(
        eq_rep.passed,
        "Nondecreasing 下 Global 与 Partitioned previous 应等价: {eq_rep}"
    );
    assert!(
        elapsed_k8.as_secs_f64() < 2.0,
        "三动作默认 Schema k=8 previous 等价查询须在 2s 内完成，实际: {elapsed_k8:?}"
    );
}

/// M-3 回归：双策略 `rhs_` 重命名后，RBAC 祖先集成员、Option<Entity>、嵌套 Record 与字面实体属性均完整桥接。
#[tokio::test]
async fn regression_m3_dual_policy_rbac_ancestors_and_nested_attrs() {
    let rbac_schema = r#"
        namespace Demo {
            entity Group;
            entity Agent in [Group] = {
                dept: String,
                manager?: Agent,
                profile: { tier: Long },
            };
            entity Account;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { amount: Long } },
            };
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { amount: Long } },
            };
        }
    "#;
    let svc = ServiceSchema::defaults();
    let pol = PolicySchema::from_cedarschema_str(rbac_schema).expect("RBAC schema");
    let cfg = AnalysisConfig::default();

    // 3a. principal in Demo::Group::"admins" + 嵌套属性 + 时序条件自蕴含。
    let src_rbac = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when {
            principal in Demo::Group::"admins"
            && principal.profile.tier >= 2
            && principal has manager
            && principal.manager == Demo::Agent::"boss"
            && Demo::Agent::"root".dept == "ops"
        }
        when temporal {
            formerly within 10m Demo::Action::"Approve"::request{}
        };
    "#;
    let b_rbac = CompiledDogwoodBundle::from_source(src_rbac, &svc, &pol, &cfg).expect("RBAC 编译");
    let rep = check_implies(&b_rbac, &b_rbac, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("RBAC 自蕴含");
    assert!(rep.passed, "RBAC 策略自蕴含必须 100% 通过: {rep}");

    // 3b. 含不同时序窗口以跳过 Tier-1 直接压测双侧祖先集桥接（5m 蕴含 10m；反向 10m 不蕴含 5m 须重放通过）。
    let src_5m = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when { principal in Demo::Group::"admins" }
        when temporal { formerly within 5m Demo::Action::"Approve"::request{} };
    "#;
    let src_10m = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when { principal in Demo::Group::"admins" }
        when temporal { formerly within 10m Demo::Action::"Approve"::request{} };
    "#;
    let b_5m = CompiledDogwoodBundle::from_source(src_5m, &svc, &pol, &cfg).expect("5m");
    let b_10m = CompiledDogwoodBundle::from_source(src_10m, &svc, &pol, &cfg).expect("10m");
    let fwd = check_implies(&b_5m, &b_10m, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("5m => 10m");
    assert!(fwd.passed, "RBAC 5m 应蕴含 10m: {fwd}");
    let rev = check_implies(&b_10m, &b_5m, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("10m => 5m");
    assert!(!rev.passed, "RBAC 10m 不蕴含 5m");
    let transfer = rev
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("Transfer");
    assert!(
        matches!(
            transfer.outcome,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "RBAC 反向查询应产出 VerifiedReplay，实际: {:?}",
        transfer.outcome
    );
}

/// M-4 回归：落入模型默认分支的策略字面实体须自动物化并通过原生重放。
#[tokio::test]
async fn regression_m4_literal_entity_in_default_model_branch() {
    let lit_schema = r#"
        namespace Demo {
            entity Agent = {
                dept: String,
            };
            entity Account;
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Account],
                context: { input: { amount: Long } },
            };
        }
    "#;
    let svc = ServiceSchema::defaults();
    let pol = PolicySchema::from_cedarschema_str(lit_schema).expect("lit schema");
    let cfg = AnalysisConfig::default();

    let src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when {
            principal != Demo::Agent::"root"
            && Demo::Agent::"root".dept == "ops"
            && principal.dept == "sec"
        };
    "#;
    let b = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg).expect("M-4 编译");
    let res = check_always_denies(&b, &cfg)
        .await
        .expect("M-4 不应因缺少字面实体 root 抛出 ReplayMismatch");
    match res {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                witness.entities.iter().any(|e| e.uid.contains("root")),
                "见证实体表须包含字面实体 root: {:?}",
                witness.entities
            );
        }
        other => panic!("M-4 应产出 VerifiedReplay，实际: {other:?}"),
    }
}

/// m-1 回归：核验 MirrorMode::Current 右项缺席蕴含、双侧 pin 按侧隔离，以及 Tier-3 顶层裸谓词 vis[n] 守卫。
#[tokio::test]
async fn regression_minor1_mirror_current_and_tier3_bare_predicate() {
    use crate::encoder::{SymPayload, SymVal, mirror_eq_expr};

    // 1. MirrorMode::Current 右项缺席时允许保留已记录左项（生成单向蕴含而非双向 sym_opt_dom_eq）。
    let fv = SymVal {
        pres: "p_log".into(),
        payload: SymPayload::String("v_log".into()),
    };
    let target = SymVal {
        pres: "p_req".into(),
        payload: SymPayload::String("v_req".into()),
    };
    let strict_expr = mirror_eq_expr(&fv, &target, MirrorMode::Strict);
    let current_expr = mirror_eq_expr(&fv, &target, MirrorMode::Current);
    assert!(
        strict_expr.contains("(not p_log)") && strict_expr.contains("(not p_req)"),
        "Strict 须要求双向同缺席或同在场相等: {strict_expr}"
    );
    assert!(
        current_expr.starts_with("(=> p_req ") && !current_expr.contains("(not p_log)"),
        "Current 在右项缺席时应允许保留左项: {current_expr}"
    );
    assert_eq!(
        mirror_eq_expr(&fv, &SymVal::absent(), MirrorMode::Current),
        "true"
    );

    // 2. Tier-3 顶层裸谓词（结合 previous 强制走 Tier-3）与 MirrorMode::Current 端到端重放。
    let (svc, pol) = default_schemas();
    let cfg_cur = AnalysisConfig {
        mirror: MirrorMode::Current,
        max_history_k: 2,
        ..AnalysisConfig::default()
    };
    let src = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            Demo::Action::"Transfer"::request{ input.amount: 7 }
            && previous within 10s Demo::Action::"Approve"::request{}
        };
    "#;
    let b = CompiledDogwoodBundle::from_source(src, &svc, &pol, &cfg_cur).expect("m-1 编译");
    assert!(matches!(
        classify_bundle(&b, &cfg_cur).expect("分类").tier,
        TierLevel::Tier3BoundedK(_)
    ));
    let res = check_always_denies(&b, &cfg_cur).await.expect("m-1 查询");
    assert!(
        matches!(
            res,
            CheckOutcome::Counterexample {
                witness: TraceWitness {
                    status: WitnessStatus::VerifiedReplay,
                    ..
                }
            }
        ),
        "Tier-3 顶层裸谓词在 MirrorMode::Current 下应产出 VerifiedReplay: {res:?}"
    );

    // 3. 双侧 pin 隔离：左侧有默认 callerPrincipal pin、右侧使用 UNPINNED_EVENT_SCHEMA，自对比不崩溃。
    let svc_unpinned = ServiceSchema::builder()
        .event_schema_str(UNPINNED_EVENT_SCHEMA)
        .build()
        .expect("unpinned");
    let src_simple = r#"
        permit (principal, action == Demo::Action::"Transfer", resource)
        when temporal {
            formerly within 10m Demo::Action::"Approve"::request{}
        };
    "#;
    let b_pin = CompiledDogwoodBundle::from_source(src_simple, &svc, &pol, &cfg_cur).expect("pin");
    let b_unpin = CompiledDogwoodBundle::from_source(src_simple, &svc_unpinned, &pol, &cfg_cur)
        .expect("unpin");
    let rep = check_implies(&b_pin, &b_unpin, DeploymentSchedule::ColdStart, &cfg_cur)
        .await
        .expect("双侧不同 pin 检查");
    assert!(rep.passed, "加 pin 侧（严格子集）应蕴含无 pin 侧: {rep}");
}
