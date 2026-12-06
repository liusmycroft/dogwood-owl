//! Wave 3B 集成与差分测试。
//! Part A：真实加载 fixtures/ 黄金夹具，端到端驱动四级求解与原生重放门禁。
//! Part B：固定种子伪随机事件迹对拍原生 Authorizer，核验 Proved 可靠性与反例独立重放一致性。

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use dogwood_language::{
    Authorizer, Event, LoweredPolicySet, PolicySchema, ProviderDeclarations, ServiceSchema, Value,
};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle, CompiledEnvBundle,
    CustomEnvQuery, DecisionKind, DecisionMode, DecidableFragment, DeploymentSchedule, EngineMode,
    EnvQueryMode, ProofScope, ProviderModelTier, TierLevel, WitnessStatus, apply_decision_mode,
    check_always_allows, check_always_denies, check_equivalent, check_implies, check_never_errors,
    classify_bundle, solve_env_custom_query,
};

fn fixture_dir(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures")
        .join(rel)
}

fn fixture_service(dir: &Path) -> ServiceSchema {
    let event_src = fs::read_to_string(dir.join("events.dwschema")).expect("读取 events.dwschema");
    let mut builder = ServiceSchema::builder().event_schema_str(&event_src);
    let providers_path = dir.join("providers.json");
    if providers_path.exists() {
        let json = fs::read_to_string(&providers_path).expect("读取 providers.json");
        builder = builder.providers(ProviderDeclarations::from_json(&json).expect("provider 解析"));
    }
    builder.build().expect("service schema 构建")
}

fn load_fixture_bundle(rel: &str, policy_file: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
    let dir = fixture_dir(rel);
    let svc = fixture_service(&dir);
    let schema_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读取动作 schema");
    let pol = PolicySchema::from_cedarschema_str(&schema_src).expect("动作 schema 解析");
    let src = fs::read_to_string(dir.join(policy_file)).expect("读取策略");
    CompiledDogwoodBundle::from_source(&src, &svc, &pol, cfg).expect("夹具策略编译")
}

fn env_by_action<'a>(bundle: &'a CompiledDogwoodBundle, action: &str) -> &'a CompiledEnvBundle {
    bundle
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains(action))
        .unwrap_or_else(|| panic!("夹具含 {action} 环境"))
}

fn allow_query(
    cfg: &AnalysisConfig,
    mode: EnvQueryMode,
    env: &CompiledEnvBundle,
) -> CustomEnvQuery {
    CustomEnvQuery {
        target_terms: vec![env.decision_term(cfg.decision_mode).clone()],
        mode,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    }
}

// ---------------------------------------------------------------------------
// Part A：黄金夹具端到端集成
// ---------------------------------------------------------------------------

/// 01：零历史冷启动暴露面分离。Read 零历史可满足，Transfer 零历史 UNSAT，全历史 Transfer 可放行。
#[tokio::test]
async fn part_a_01_zero_history_cold_start() {
    let cfg = AnalysisConfig::default();
    let bundle = load_fixture_bundle("01_zero_history_cold_start", "policies.dw", &cfg);

    let read = env_by_action(&bundle, "Read");
    let q_read = allow_query(&cfg, EnvQueryMode::ZeroHistory, read);
    let res_read = solve_env_custom_query(&bundle, read, &q_read, &cfg)
        .await
        .expect("Read 零历史查询");
    match res_read {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.events.len(), 1, "Read 冷启动反例仅需当前 1 步");
        }
        other => panic!("Read 零历史应产出 1 步 VerifiedReplay，实际: {other:?}"),
    }

    let transfer = env_by_action(&bundle, "Transfer");
    let q_zero = allow_query(&cfg, EnvQueryMode::ZeroHistory, transfer);
    let res_zero = solve_env_custom_query(&bundle, transfer, &q_zero, &cfg)
        .await
        .expect("Transfer 零历史查询");
    assert!(
        matches!(
            res_zero,
            CheckOutcome::Proved {
                scope: ProofScope {
                    tier_used: TierLevel::Tier0ZeroHistory,
                    ..
                }
            }
        ),
        "Transfer 空历史不可满足，应 Proved(Tier0ZeroHistory): {res_zero:?}"
    );

    // 全历史恒拒绝检查产出 VerifiedReplay（Read 环境先命中）。
    let denies = check_always_denies(&bundle, &cfg)
        .await
        .expect("01 check_always_denies");
    assert!(matches!(
        denies,
        CheckOutcome::Counterexample {
            witness: dogwood_symcc::TraceWitness {
                status: WitnessStatus::VerifiedReplay,
                ..
            }
        }
    ));

    // Transfer 环境全历史放行反例须含历史 Approve 与末端 Transfer。
    let q_full = allow_query(&cfg, EnvQueryMode::ExactOrBounded, transfer);
    let res_full = solve_env_custom_query(&bundle, transfer, &q_full, &cfg)
        .await
        .expect("Transfer 全历史查询");
    match res_full {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                witness.events.iter().any(|e| e.action.contains("Approve")),
                "Transfer 放行见证须含历史 Approve: {:?}",
                witness.events
            );
            assert!(
                witness.events.last().expect("非空").action.contains("Transfer"),
                "末端事件须为 Transfer 决策"
            );
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("Transfer 全历史应产出 VerifiedReplay，实际: {other:?}"),
    }
}

/// 02：同体异窗单调性在 Tier-1 消除假反例，恒拒绝全域得证。
#[tokio::test]
async fn part_a_02_window_monotonicity_spurious() {
    let cfg = AnalysisConfig::default();
    let bundle = load_fixture_bundle("02_window_monotonicity_spurious", "policies.dw", &cfg);
    let outcome = check_always_denies(&bundle, &cfg)
        .await
        .expect("02 check_always_denies");
    match outcome {
        CheckOutcome::Proved { scope } => {
            assert_eq!(
                scope.tier_used,
                TierLevel::Tier1AbstractOver,
                "within 5m && !within 1h 假反例应在 Tier-1 窗口单调引理下消除"
            );
        }
        other => panic!("02 应 Proved(Tier1AbstractOver)，实际: {other:?}"),
    }
}

/// 03：大阈值限流单重数槽边界，499 历史 + 1 当前 = 500 事件体现先观察后裁决。
#[tokio::test]
async fn part_a_03_high_threshold_multiplicity() {
    let cfg = AnalysisConfig::default();
    let bundle = load_fixture_bundle("03_high_threshold_multiplicity", "policies.dw", &cfg);

    let cert = classify_bundle(&bundle, &cfg).expect("03 分类");
    assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(cert.fragment, Some(DecidableFragment::FlatMultiplicity));

    let denies = check_always_denies(&bundle, &cfg)
        .await
        .expect("03 check_always_denies");
    match denies {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("03 放行侧应产出 VerifiedReplay，实际: {other:?}"),
    }

    let allows = check_always_allows(&bundle, &cfg)
        .await
        .expect("03 check_always_allows");
    match allows {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Deny);
            assert_eq!(
                witness.events.len(),
                500,
                "forbid 最小触发需 499 历史 + 1 当前 = 500 事件"
            );
        }
        other => panic!("03 拒绝侧应产出 500 事件 VerifiedReplay，实际: {other:?}"),
    }
}

/// 04：Nondecreasing 下双引擎形态等价；Arrival 乱序下检出分歧并原生重放。
#[tokio::test]
async fn part_a_04_arrival_clock_divergence() {
    let dir = "04_arrival_clock_divergence";
    let nd_global = AnalysisConfig {
        engine_mode: EngineMode::Global,
        ..AnalysisConfig::default()
    };
    let nd_part = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..AnalysisConfig::default()
    };
    let b_global = load_fixture_bundle(dir, "policies.dw", &nd_global);
    let b_part = load_fixture_bundle(dir, "policies.dw", &nd_part);
    let eq = check_equivalent(&b_global, &b_part, DeploymentSchedule::ColdStart, &nd_global)
        .await
        .expect("Nondecreasing check_equivalent");
    assert!(eq.passed, "Nondecreasing 下 Global 与 Partitioned 应等价: {eq}");

    let arr_global = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        engine_mode: EngineMode::Global,
        max_history_k: 3,
        ..AnalysisConfig::default()
    };
    let arr_part = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        engine_mode: EngineMode::Partitioned,
        max_history_k: 3,
        ..AnalysisConfig::default()
    };
    let g = load_fixture_bundle(dir, "policies.dw", &arr_global);
    let p = load_fixture_bundle(dir, "policies.dw", &arr_part);
    let rep = check_implies(&g, &p, DeploymentSchedule::ColdStart, &arr_global)
        .await
        .expect("Arrival check_implies");
    assert!(!rep.passed, "Arrival 乱序下双引擎形态必须检出分歧");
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
        other => panic!("Arrival 分歧应产出 VerifiedReplay，实际: {other:?}"),
    }
}

/// 05：HostStrict 溢出升级与跨版本新增访问，CedarRaw 口径下无新增访问。
#[tokio::test]
async fn part_a_05_host_strict_overflow_escalation() {
    let dir = "05_host_strict_overflow_escalation";
    let strict = AnalysisConfig::default();
    let old = load_fixture_bundle(dir, "old_policies.dw", &strict);
    let new = load_fixture_bundle(dir, "new_policies.dw", &strict);

    let err_old = check_never_errors(&old, &strict)
        .await
        .expect("old check_never_errors");
    match err_old {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                !witness.verdicts[0].errors.is_empty(),
                "old 版本反例须携带整数溢出诊断"
            );
        }
        other => panic!("old 应产出溢出错误 VerifiedReplay，实际: {other:?}"),
    }

    let err_new = check_never_errors(&new, &strict)
        .await
        .expect("new check_never_errors");
    assert!(
        matches!(err_new, CheckOutcome::Proved { .. }),
        "new 版本移除溢出表达式后应 Proved: {err_new:?}"
    );

    let strict_rep = check_implies(&new, &old, DeploymentSchedule::ColdStart, &strict)
        .await
        .expect("HostStrict check_implies");
    assert!(!strict_rep.passed, "HostStrict 下 new 引入新增访问");
    let t = strict_rep
        .env_outcomes
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("含 Transfer 环境");
    match &t.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Deny);
        }
        other => panic!("HostStrict 新增访问应产出 VerifiedReplay，实际: {other:?}"),
    }

    let raw = AnalysisConfig {
        decision_mode: DecisionMode::CedarRaw,
        ..AnalysisConfig::default()
    };
    let raw_rep = check_implies(&new, &old, DeploymentSchedule::ColdStart, &raw)
        .await
        .expect("CedarRaw check_implies");
    assert!(raw_rep.passed, "CedarRaw 下 old 经宽泛 permit 放行，无新增访问: {raw_rep}");
}

/// 09a：sum 配额守卫走 Tier-2 扁平重数，放行侧与拒绝侧均产出验真反例。
#[tokio::test]
async fn part_a_09a_sum_quota_guard() {
    let cfg = AnalysisConfig::default();
    let bundle = load_fixture_bundle(
        "09_full_operator_matrix/09a_sum_quota_guard",
        "policies.dw",
        &cfg,
    );
    let cert = classify_bundle(&bundle, &cfg).expect("09a 分类");
    assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(cert.fragment, Some(DecidableFragment::FlatMultiplicity));

    let denies = check_always_denies(&bundle, &cfg)
        .await
        .expect("09a check_always_denies");
    match denies {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("09a 放行侧应产出 VerifiedReplay，实际: {other:?}"),
    }

    let allows = check_always_allows(&bundle, &cfg)
        .await
        .expect("09a check_always_allows");
    match allows {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Deny);
        }
        other => panic!("09a 拒绝侧应产出 VerifiedReplay，实际: {other:?}"),
    }
}

/// 09b：since + exists 数据绑定走 Tier-3 有界展开，k=4 产出验真放行反例。
#[tokio::test]
async fn part_a_09b_since_and_value_binder() {
    let cfg = AnalysisConfig {
        max_history_k: 4,
        ..AnalysisConfig::default()
    };
    let bundle = load_fixture_bundle(
        "09_full_operator_matrix/09b_since_and_value_binder",
        "policies.dw",
        &cfg,
    );
    let cert = classify_bundle(&bundle, &cfg).expect("09b 分类");
    assert_eq!(cert.tier, TierLevel::Tier3BoundedK(4));

    let denies = check_always_denies(&bundle, &cfg)
        .await
        .expect("09b check_always_denies");
    match denies {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            let actions: Vec<&str> = witness.events.iter().map(|e| e.action.as_str()).collect();
            assert!(actions.iter().any(|a| a.contains("Login")), "见证含 Login: {actions:?}");
            assert!(actions.iter().any(|a| a.contains("Approve")), "见证含 Approve: {actions:?}");
            assert!(
                actions.last().expect("非空见证").contains("Transfer"),
                "末端决策事件为 Transfer: {actions:?}"
            );
        }
        other => panic!("09b 应产出 VerifiedReplay，实际: {other:?}"),
    }
}

/// 09c：count >= 25000 超预算模型签发 SymbolicSatOverBudget，禁止物化 25001 事件。
#[tokio::test]
async fn part_a_09c_over_budget_symbolic_sat() {
    let cfg = AnalysisConfig::default();
    let bundle = load_fixture_bundle(
        "09_full_operator_matrix/09c_over_budget_50k_count",
        "policies.dw",
        &cfg,
    );
    let cert = classify_bundle(&bundle, &cfg).expect("09c 分类");
    assert_eq!(cert.tier, TierLevel::Tier2ExactDecidable);
    assert_eq!(cert.fragment, Some(DecidableFragment::FlatMultiplicity));

    let start = Instant::now();
    let denies = check_always_denies(&bundle, &cfg)
        .await
        .expect("09c check_always_denies");
    let elapsed = start.elapsed();
    assert!(elapsed.as_secs() < 5, "超预算路径应快速返回，实际 {elapsed:?}");
    match denies {
        CheckOutcome::SymbolicSat {
            required_len,
            witness,
            ..
        } => {
            assert!(required_len >= 25_001, "放行需 25000 历史 + 1 当前: {required_len}");
            let w = witness.expect("超预算须保留符号见证");
            match w.status {
                WitnessStatus::SymbolicSatOverBudget {
                    required_len: wl,
                    max_replay,
                } => {
                    assert!(wl >= 25_001);
                    assert_eq!(max_replay, 10_000);
                }
                other => panic!("超预算见证状态应为 SymbolicSatOverBudget，实际: {other:?}"),
            }
        }
        other => panic!("09c 应产出 SymbolicSat 超预算结论，实际: {other:?}"),
    }
}

/// 09d：EUF 同余 + 单次 Rhai 复核。sat 侧验真反例，blocked 侧保守 Unknown，紧策略蕴含成立。
#[tokio::test]
async fn part_a_09d_provider_congruence_vs_rhai() {
    let rel = "09_full_operator_matrix/09d_provider_congruence_vs_rhai";
    let cfg = AnalysisConfig::default();
    let sat = load_fixture_bundle(rel, "policies_sat.dw", &cfg);

    let denies = check_always_denies(&sat, &cfg)
        .await
        .expect("09d sat check_always_denies");
    match denies {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
        }
        other => panic!("09d sat 应产出 Rhai 复核通过的 VerifiedReplay，实际: {other:?}"),
    }

    let blocked = load_fixture_bundle(rel, "policies_rhai_blocked.dw", &cfg);
    let blocked_res = check_always_denies(&blocked, &cfg)
        .await
        .expect("09d blocked check_always_denies");
    match blocked_res {
        CheckOutcome::Unknown { reason } => {
            assert!(
                reason.contains("UninterpretedCongruence"),
                "blocked 侧应保守降级并说明 EUF 复核失配: {reason}"
            );
        }
        other => panic!("09d blocked 应产出保守 Unknown，实际: {other:?}"),
    }

    let dir = fixture_dir(rel);
    let svc = fixture_service(&dir);
    let schema_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读取动作 schema");
    let pol = PolicySchema::from_cedarschema_str(&schema_src).expect("动作 schema 解析");
    let tight_src = r#"
permit (
    principal,
    action == Owl::Action::"Scan",
    resource
)
when { context.input.payload == "SECRET plan" }
when { context.input.payload like "*SECRET*" }
when guardrails {
    Risk::Score(context.input.payload).at(decimal("0.90")) == true
};
"#;
    let tight =
        CompiledDogwoodBundle::from_source(tight_src, &svc, &pol, &cfg).expect("紧策略编译");
    let rep = check_implies(&tight, &sat, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("09d check_implies(tight, sat)");
    assert!(rep.passed, "紧策略允许集应包含于 sat 允许集: {rep}");
    for entry in &rep.env_outcomes {
        match &entry.outcome {
            CheckOutcome::Proved { scope } => {
                assert_eq!(scope.provider_tier, ProviderModelTier::UninterpretedCongruence);
            }
            other => panic!("逐环境应 Proved，实际: {other:?}"),
        }
    }
}

// ---------------------------------------------------------------------------
// Part B：确定性随机差分对拍（固定种子 SplitMix64，零新增依赖）
// ---------------------------------------------------------------------------

const PART_B_SCHEMA: &str = r#"
namespace Demo {
    entity Agent;
    entity Account;
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { input: { amount: Long } },
    };
    action "Revoke" appliesTo {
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

fn compile_b(src: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
    let pol = PolicySchema::from_cedarschema_str(PART_B_SCHEMA).expect("Part B schema 解析");
    CompiledDogwoodBundle::from_source(src, &ServiceSchema::defaults(), &pol, cfg)
        .expect("Part B 策略编译")
}

/// 固定种子 SplitMix64 伪随机数发生器。
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n
    }
}

fn demo_event(ts: i64, action: &str, user: &str, amount: i64, seq: usize) -> Event {
    let input = Value::Object(BTreeMap::from([(
        "amount".to_string(),
        Value::Int(amount),
    )]));
    Event::builder_for(&["Demo", "Action"], action, "request")
        .timestamp(ts)
        .principal_for("Demo::Agent", user)
        .resource_for("Demo::Account", "acct")
        .logged_field("input", input.clone())
        .logged_field(
            "callerPrincipal",
            Value::Entity { ty: "Demo::Agent".into(), id: user.into() },
        )
        .logged_field(
            "callerResource",
            Value::Entity { ty: "Demo::Account".into(), id: "acct".into() },
        )
        .logged_field("requestId", Value::String(format!("r{seq}")))
        .logged_field("sessionId", Value::String("s0".into()))
        .request_context_field("input", input)
        .build()
}

const USERS: [&str; 3] = ["alice", "bob", "carol"];
const ACTIONS: [&str; 3] = ["Approve", "Revoke", "Transfer"];
const AMOUNTS: [i64; 7] = [0, 1, 300, 500, 999, 1000, 5000];
const EXTREME_AMOUNTS: [i64; 5] = [i64::MAX, i64::MIN, -7, i64::MAX - 1, 9223372036854775806];

/// 生成一条长度 1..=8 的随机迹；末端固定为 Transfer 决策事件。
/// `arrival` 控制时间戳乱序；`extreme` 引入 i64 边界金额。
fn random_trace(rng: &mut Rng, arrival: bool, extreme: bool) -> Vec<Event> {
    let len = 1 + rng.below(8) as usize;
    let mut ts: i64 = if arrival { rng.below(200) as i64 } else { 0 };
    let mut events = Vec::with_capacity(len);
    for i in 0..len {
        if i > 0 {
            ts = if arrival {
                rng.below(200) as i64
            } else {
                ts + rng.below(120) as i64
            };
        }
        let action = if i == len - 1 {
            "Transfer"
        } else {
            ACTIONS[rng.below(3) as usize]
        };
        let user = USERS[rng.below(3) as usize];
        let amount = if extreme && rng.below(2) == 0 {
            EXTREME_AMOUNTS[rng.below(EXTREME_AMOUNTS.len() as u64) as usize]
        } else {
            AMOUNTS[rng.below(AMOUNTS.len() as u64) as usize]
        };
        events.push(demo_event(ts, action, user, amount, i));
    }
    events
}

/// 拆分 `Ns::Type::"id"` 形式_uid：返回类型路径与去引号 id。
fn split_uid(s: &str) -> (Vec<String>, String) {
    let (prefix, quoted) = s.rsplit_once("::").unwrap_or_else(|| panic!("非法 uid: {s}"));
    let id = quoted.trim_matches('"').to_string();
    (prefix.split("::").map(str::to_string).collect(), id)
}

const PART_B_ENTITY_TYPES: [&str; 2] = ["Demo::Agent", "Demo::Account"];

/// 见证 JSON 值还原为原生 Value；实体白名单消歧字符串与实体 uid。
fn json_to_value(j: &serde_json::Value) -> Value {
    match j {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => Value::Int(n.as_i64().expect("见证整数")),
        serde_json::Value::String(s) => {
            if let Some((ty, quoted)) = s.rsplit_once("::")
                && PART_B_ENTITY_TYPES.contains(&ty)
                && quoted.starts_with('"')
                && quoted.ends_with('"')
            {
                return Value::Entity {
                    ty: ty.to_string(),
                    id: quoted.trim_matches('"').to_string(),
                };
            }
            Value::String(s.clone())
        }
        serde_json::Value::Array(items) => Value::Array(items.iter().map(json_to_value).collect()),
        serde_json::Value::Object(map) => Value::Object(
            map.iter()
                .map(|(k, v)| (k.clone(), json_to_value(v)))
                .collect(),
        ),
    }
}

/// 从 WitnessEvent 独立重建原生 Event（不复用 symcc 物化路径）。
fn rebuild_event(we: &dogwood_symcc::WitnessEvent) -> Event {
    let (ns, id) = split_uid(&we.action);
    let ns_refs: Vec<&str> = ns.iter().map(String::as_str).collect();
    let mut b = Event::builder_for(&ns_refs, &id, &we.kind).timestamp(we.timestamp);
    if let Some(p) = &we.principal {
        let (pty, pid) = split_uid(p);
        b = b.principal_for(&pty.join("::"), &pid);
    }
    if let Some(r) = &we.resource {
        let (rty, rid) = split_uid(r);
        b = b.resource_for(&rty.join("::"), &rid);
    }
    for (k, v) in we.logged.as_object().expect("logged 为对象") {
        b = b.logged_field(k, json_to_value(v));
    }
    for (k, v) in we.request_context.as_object().expect("request_context 为对象") {
        b = b.request_context_field(k, json_to_value(v));
    }
    b.build()
}

struct IndepVerdict {
    decision: DecisionKind,
    rules: Vec<String>,
    errors: Vec<String>,
    mask: Vec<bool>,
}

/// 独立原生重放：全新 Authorizer 逐步 submit，口径与生产网关一致。
fn independent_side(
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> IndepVerdict {
    let mirror = cfg.mirror.as_mirror_rule();
    let mut builder = Authorizer::builder(lowered.clone()).mirror_rule(mirror);
    if partitioned {
        builder = builder.partition_temporal();
    }
    let mut az = builder.build().expect("独立 Authorizer 构建");
    let mut mask = Vec::with_capacity(events.len());
    let mut final_resp = None;
    for (step, ev) in events.iter().enumerate() {
        match az.submit(ev) {
            Ok(None) => mask.push(true),
            Err(_) => mask.push(false),
            Ok(Some(resp)) => {
                mask.push(lowered.check_event_conformance(ev, mirror).is_ok());
                if step == events.len() - 1 {
                    final_resp = Some(resp);
                }
            }
        }
    }
    let resp = final_resp.expect("末端事件须产出授权裁决");
    let (decision, errors) = apply_decision_mode(&resp, cfg.decision_mode);
    let rules = resp
        .diagnostics()
        .reason()
        .map(|r| r.cedar_policy_id.clone())
        .collect();
    IndepVerdict { decision, rules, errors, mask }
}

/// 见证完备性核验：独立重建事件并逐侧比对裁决、规则、错误与录入掩码。
fn assert_witness_replay(
    witness: &dogwood_symcc::TraceWitness,
    sides: &[(&LoweredPolicySet, bool)],
    cfg: &AnalysisConfig,
) {
    assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
    assert_eq!(sides.len(), witness.verdicts.len(), "侧数一致");
    let events: Vec<Event> = witness.events.iter().map(rebuild_event).collect();
    for (i, (lowered, partitioned)) in sides.iter().enumerate() {
        let v = independent_side(lowered, &events, *partitioned, cfg);
        let w = &witness.verdicts[i];
        assert_eq!(v.decision, w.decision, "侧 {} 裁决一致", w.label);
        assert_eq!(v.rules, w.determining_rules, "侧 {} 命中规则一致", w.label);
        assert_eq!(v.errors, w.errors, "侧 {} 错误诊断一致", w.label);
        assert_eq!(v.mask, w.ingested_mask, "侧 {} 录入掩码一致", w.label);
    }
}

/// 可靠性对拍：200 条随机迹上 Proved 蕴含零违例。
fn soundness_implies(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    cfg: &AnalysisConfig,
    seed: u64,
    arrival: bool,
    extreme: bool,
) {
    let mut rng = Rng(seed);
    let part = cfg.engine_mode == EngineMode::Partitioned;
    for t in 0..200 {
        let evs = random_trace(&mut rng, arrival, extreme);
        let l = independent_side(lhs.lowered(), &evs, part, cfg);
        let r = independent_side(rhs.lowered(), &evs, part, cfg);
        assert!(
            l.decision != DecisionKind::Allow || r.decision == DecisionKind::Allow,
            "迹 {t} 违反已证蕴含: lhs={:?} rhs={:?} events={evs:?}",
            l.decision,
            r.decision
        );
    }
}

/// 组 1：窗口单调性 5m ⇒ 10m。正向 Proved 零违例；反向反例独立重放一致。
#[tokio::test]
async fn part_b_group1_window_monotonicity() {
    let cfg = AnalysisConfig::default();
    let p5 = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 5m Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );
    let p10 = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );
    let ok = check_implies(&p5, &p10, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组1 正向 check_implies");
    assert!(ok.passed, "5m 应蕴含 10m: {ok}");
    soundness_implies(&p5, &p10, &cfg, 0xB101_0001, false, false);

    let bad = check_implies(&p10, &p5, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组1 反向 check_implies");
    assert!(!bad.passed, "10m 不应蕴含 5m");
    for entry in &bad.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &entry.outcome {
            assert_witness_replay(witness, &[(p10.lowered(), false), (p5.lowered(), false)], &cfg);
        }
    }
}

/// 组 2：count 阈值收紧 >=5 ⇒ >=3。正向 Proved 零违例；反向反例独立重放一致。
#[tokio::test]
async fn part_b_group2_count_threshold() {
    let cfg = AnalysisConfig::default();
    let p5 = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 5 } };
        "#,
        &cfg,
    );
    let p3 = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { count_within(1h, Demo::Action::"Transfer"::request{}) >= 3 } };
        "#,
        &cfg,
    );
    let ok = check_implies(&p5, &p3, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组2 正向 check_implies");
    assert!(ok.passed, ">=5 应蕴含 >=3: {ok}");
    soundness_implies(&p5, &p3, &cfg, 0xB102_0002, false, false);

    let bad = check_implies(&p3, &p5, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组2 反向 check_implies");
    assert!(!bad.passed, ">=3 不应蕴含 >=5");
    for entry in &bad.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &entry.outcome {
            assert_witness_replay(witness, &[(p3.lowered(), false), (p5.lowered(), false)], &cfg);
        }
    }
}

/// 组 3：sum 阈值收紧 >=1000 ⇒ >=500。正向 Proved 零违例；反向反例独立重放一致。
#[tokio::test]
async fn part_b_group3_sum_threshold() {
    let cfg = AnalysisConfig::default();
    let p1000 = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { sum_within(a, 1h, Demo::Action::"Transfer"::request{input.amount: a}) >= 1000 } };
        "#,
        &cfg,
    );
    let p500 = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { sum_within(a, 1h, Demo::Action::"Transfer"::request{input.amount: a}) >= 500 } };
        "#,
        &cfg,
    );
    let ok = check_implies(&p1000, &p500, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组3 正向 check_implies");
    assert!(ok.passed, "sum>=1000 应蕴含 sum>=500: {ok}");
    soundness_implies(&p1000, &p500, &cfg, 0xB103_0003, false, false);

    let bad = check_implies(&p500, &p1000, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组3 反向 check_implies");
    assert!(!bad.passed, "sum>=500 不应蕴含 sum>=1000");
    for entry in &bad.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &entry.outcome {
            assert_witness_replay(
                witness,
                &[(p500.lowered(), false), (p1000.lowered(), false)],
                &cfg,
            );
        }
    }
}

/// 组 4：since 安全守卫。开放会话守卫蕴含裸 Approve 窗口；反向反例独立重放一致。
#[tokio::test]
async fn part_b_group4_since_safety_guard() {
    let cfg = AnalysisConfig::default();
    let guarded = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal {
            (formerly within 1h Demo::Action::"Approve"::request{})
            && (!Demo::Action::"Revoke"::request{} since within 1h Demo::Action::"Approve"::request{})
        } };
        "#,
        &cfg,
    );
    let plain = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { formerly within 1h Demo::Action::"Approve"::request{} } };
        "#,
        &cfg,
    );
    let ok = check_implies(&guarded, &plain, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组4 正向 check_implies");
    assert!(ok.passed, "守卫策略应蕴含裸 Approve 窗口: {ok}");
    soundness_implies(&guarded, &plain, &cfg, 0xB104_0004, false, false);

    let bad = check_implies(&plain, &guarded, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("组4 反向 check_implies");
    assert!(!bad.passed, "裸 Approve 窗口不应蕴含守卫策略");
    for entry in &bad.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &entry.outcome {
            assert_witness_replay(
                witness,
                &[(plain.lowered(), false), (guarded.lowered(), false)],
                &cfg,
            );
        }
    }
}

/// 组 5：HostStrict 算术溢出。旧策略错误反例独立重放；新策略 Proved 后 200 条边界迹零错误。
#[tokio::test]
async fn part_b_group5_host_strict_overflow() {
    let cfg = AnalysisConfig::default();
    let old = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { context.input.amount + 9223372036854775807 > 0 };
        "#,
        &cfg,
    );
    let new = compile_b(
        r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account);
        "#,
        &cfg,
    );

    let err_old = check_never_errors(&old, &cfg)
        .await
        .expect("组5 old check_never_errors");
    match err_old {
        CheckOutcome::Counterexample { witness } => {
            assert!(!witness.verdicts[0].errors.is_empty(), "old 反例须携带溢出诊断");
            assert_witness_replay(&witness, &[(old.lowered(), false)], &cfg);
        }
        other => panic!("组5 old 应产出溢出错误反例，实际: {other:?}"),
    }

    let err_new = check_never_errors(&new, &cfg)
        .await
        .expect("组5 new check_never_errors");
    assert!(matches!(err_new, CheckOutcome::Proved { .. }), "组5 new 应 Proved: {err_new:?}");
    let mut rng = Rng(0xB105_0005);
    for t in 0..200 {
        let evs = random_trace(&mut rng, false, true);
        let v = independent_side(new.lowered(), &evs, false, &cfg);
        assert!(v.errors.is_empty(), "迹 {t} 已证无错策略触发错误: {:?}", v.errors);
        assert_eq!(v.decision, DecisionKind::Allow, "迹 {t} 无条件 permit 应放行");
    }
}

const PART_B_SCHEMA_TRANSFER_ONLY: &str = r#"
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

fn compile_b_single(src: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
    let pol =
        PolicySchema::from_cedarschema_str(PART_B_SCHEMA_TRANSFER_ONLY).expect("单动作 schema 解析");
    CompiledDogwoodBundle::from_source(src, &ServiceSchema::defaults(), &pol, cfg)
        .expect("单动作策略编译")
}

/// 生成纯 Transfer 随机迹（组 6 单动作域专用）。
fn random_transfer_trace(rng: &mut Rng, arrival: bool) -> Vec<Event> {
    let len = 1 + rng.below(8) as usize;
    let mut ts: i64 = if arrival { rng.below(200) as i64 } else { 0 };
    let mut events = Vec::with_capacity(len);
    for i in 0..len {
        if i > 0 {
            ts = if arrival {
                rng.below(200) as i64
            } else {
                ts + rng.below(120) as i64
            };
        }
        let user = USERS[rng.below(3) as usize];
        let amount = AMOUNTS[rng.below(AMOUNTS.len() as u64) as usize];
        events.push(demo_event(ts, "Transfer", user, amount, i));
    }
    events
}

/// 组 6：Arrival 乱序时钟。Nondecreasing 双引擎等价 Proved 零违例；Arrival 分歧反例独立重放。
#[tokio::test]
async fn part_b_group6_arrival_out_of_order() {
    let src = r#"
        permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
        when { temporal { previous within 30s Demo::Action::"Transfer"::request{input.amount: context.input.amount} } };
    "#;
    let nd = AnalysisConfig::default();
    let g = compile_b_single(src, &nd);
    let p_cfg = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..AnalysisConfig::default()
    };
    let p = compile_b_single(src, &p_cfg);
    let eq = check_equivalent(&g, &p, DeploymentSchedule::ColdStart, &nd)
        .await
        .expect("组6 Nondecreasing check_equivalent");
    assert!(eq.passed, "Nondecreasing 下双引擎应等价: {eq}");
    let mut rng = Rng(0xB106_0006);
    for t in 0..200 {
        let evs = random_transfer_trace(&mut rng, false);
        let vg = independent_side(g.lowered(), &evs, false, &nd);
        let vp = independent_side(g.lowered(), &evs, true, &nd);
        assert_eq!(vg.decision, vp.decision, "迹 {t} Nondecreasing 双引擎裁决分歧");
    }

    let arr = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        max_history_k: 3,
        ..AnalysisConfig::default()
    };
    let ag = compile_b_single(src, &arr);
    let ap = compile_b_single(src, &AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..arr.clone()
    });
    let div = check_equivalent(&ag, &ap, DeploymentSchedule::ColdStart, &arr)
        .await
        .expect("组6 Arrival check_equivalent");
    assert!(!div.passed, "Arrival 乱序下双引擎应检出分歧");
    let mut replayed = 0;
    for entry in &div.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &entry.outcome {
            assert_witness_replay(witness, &[(ag.lowered(), false), (ag.lowered(), true)], &arr);
            replayed += 1;
        }
    }
    assert!(replayed >= 1, "Arrival 分歧须产出至少一个验真反例");
}