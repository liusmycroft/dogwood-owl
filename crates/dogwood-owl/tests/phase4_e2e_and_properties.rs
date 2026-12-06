//! Wave 4B 全栈端到端验收与分层抽象数学性质对拍。
//! Part A：黄金夹具 01–10 经 `dogwood_owl::cli::execute` 全栈驱动，覆盖 JSON 反序列化与 text 可读输出。
//! Part B：固定种子 SplitMix64 随机迹对拍原生 Authorizer，核验零历史精确覆盖、全历史零漏报与 M1 结构反链。

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use clap::Parser;
use dogwood_language::{Authorizer, Event, PolicySchema, ServiceSchema, Value};
use dogwood_owl::cli::{Cli, EXIT_FINDING, EXIT_OK, execute};
use dogwood_owl::report::{
    AnalyzeReport, DefectFinding, DefectKind, PerimeterDimension, Severity, ValidateReport,
};
use dogwood_owl::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SigmaKind, SummaryCube, summarize_access,
};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, DecisionKind, WitnessStatus,
    apply_decision_mode,
};

fn fixture(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures")
        .join(rel)
}

/// 构造全局参数前缀：动作 schema、事件 schema 与输出格式。
fn base_argv(dir: &Path, event_schema: &str, format: &str) -> Vec<String> {
    vec![
        "dogwood-owl".into(),
        "--schema".into(),
        dir.join("actions.cedarschema").to_string_lossy().into_owned(),
        "--event-schema".into(),
        dir.join(event_schema).to_string_lossy().into_owned(),
        "--format".into(),
        format.into(),
    ]
}

fn policy_arg(dir: &Path, file: &str) -> Vec<String> {
    vec![
        "--policy".into(),
        dir.join(file).to_string_lossy().into_owned(),
    ]
}

async fn run_cli(argv: &[String]) -> (i32, String) {
    let cli = Cli::try_parse_from(argv.iter().cloned()).expect("CLI 参数解析成功");
    execute(cli).await.expect("CLI 执行成功")
}

fn find_finding(report: &ValidateReport, kind: DefectKind) -> &DefectFinding {
    report
        .findings
        .iter()
        .find(|f| f.kind == kind)
        .unwrap_or_else(|| panic!("报告缺少 {kind} 发现: {report}"))
}

fn summary_for<'a>(
    report: &'a AnalyzeReport,
    action: &str,
    kind: SigmaKind,
) -> &'a AccessSummaryResult {
    report
        .summaries
        .iter()
        .find(|s| s.sigma_kind == kind && s.env.action.contains(action))
        .unwrap_or_else(|| panic!("缺少 {action} 的 {kind} 摘要: {report}"))
}

// ---------------------------------------------------------------------------
// Part A：黄金夹具全栈 CLI 端到端
// ---------------------------------------------------------------------------

/// 01：默认 analyze 同时产出三层摘要；Read 落 Sigma_zero，Transfer 零历史为空。
#[tokio::test]
async fn part_a_01_zero_history_three_tier_summary() {
    let dir = fixture("01_zero_history_cold_start");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("analyze".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_OK, "01 默认 analyze 应返回 EXIT_OK: {out}");
    let report: AnalyzeReport =
        serde_json::from_str(&out).expect("AnalyzeReport JSON 反序列化成功");

    let read_zero = summary_for(&report, "Read", SigmaKind::Zero);
    assert!(!read_zero.cubes.is_empty(), "Read 应落入 Sigma_zero");
    let transfer_zero = summary_for(&report, "Transfer", SigmaKind::Zero);
    assert!(
        transfer_zero.cubes.is_empty(),
        "Transfer 零历史应 UNSAT，Sigma_zero 立方体须为空"
    );
    assert!(
        !summary_for(&report, "Transfer", SigmaKind::May)
            .cubes
            .is_empty(),
        "Transfer 应落入 Sigma_may"
    );
    assert!(
        !summary_for(&report, "Transfer", SigmaKind::Cond)
            .cubes
            .is_empty(),
        "Transfer 应落入 Sigma_cond"
    );

    // text 口径输出三层摘要名称。
    let mut argv_text = base_argv(&dir, "events.dwschema", "text");
    argv_text.push("analyze".into());
    argv_text.extend(policy_arg(&dir, "policies.dw"));
    let (code_text, out_text) = run_cli(&argv_text).await;
    assert_eq!(code_text, EXIT_OK);
    for name in ["Sigma_zero", "Sigma_may", "Sigma_cond"] {
        assert!(out_text.contains(name), "text 输出应含 {name}: {out_text}");
    }
}

/// 02：validate 检出同体异窗矛盾 UnsatisfiableTemporalGuard（High）。
#[tokio::test]
async fn part_a_02_unsat_temporal_guard_high() {
    let dir = fixture("02_window_monotonicity_spurious");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("validate".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_FINDING, "02 应返回 EXIT_FINDING: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    assert!(!report.clean);
    let finding = find_finding(&report, DefectKind::UnsatisfiableTemporalGuard);
    assert_eq!(finding.severity, Severity::High);

    let mut argv_text = base_argv(&dir, "events.dwschema", "text");
    argv_text.push("validate".into());
    argv_text.extend(policy_arg(&dir, "policies.dw"));
    let (code_text, out_text) = run_cli(&argv_text).await;
    assert_eq!(code_text, EXIT_FINDING);
    assert!(out_text.contains("FAIL"), "text 输出应含 FAIL");
    assert!(
        out_text.contains("UnsatisfiableTemporalGuard"),
        "text 输出应含缺陷名: {out_text}"
    );
}

/// 03：analyze --summary-mode cond 产出阈值区间立方体与 VerifiedIrreducible 见证。
#[tokio::test]
async fn part_a_03_cond_interval_and_verified_witness() {
    let dir = fixture("03_high_threshold_multiplicity");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("analyze".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    argv.extend(["--summary-mode".into(), "cond".into()]);
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_OK, "03 cond 摘要应返回 EXIT_OK: {out}");
    let report: AnalyzeReport =
        serde_json::from_str(&out).expect("AnalyzeReport JSON 反序列化成功");
    let call = summary_for(&report, "Call", SigmaKind::Cond);
    assert!(
        call.cubes.iter().any(|c| c
            .temporal_predicates
            .values()
            .any(|v| v.contains("500"))),
        "Call 的 Sigma_cond 应含阈值 500 区间立方体: {call}"
    );
    assert!(
        call.cubes.iter().any(|c| c.status == CubeStatus::VerifiedIrreducible
            && !c.witnesses.is_empty()),
        "Call 的 Sigma_cond 应含 VerifiedIrreducible 见证: {call}"
    );
}

/// 06：缺陷版检出 CrossPartitionStateBleed（High + VerifiedReplay）；修复版 clean。
#[tokio::test]
async fn part_a_06_cross_partition_bleed_buggy_and_fixed() {
    let dir = fixture("06_cross_partition_state_bleed");
    let perimeter = dir.join("perimeter.json").to_string_lossy().into_owned();

    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("validate".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    argv.extend(["--perimeter".into(), perimeter.clone()]);
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_FINDING, "06 缺陷版应返回 EXIT_FINDING: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    let finding = find_finding(&report, DefectKind::CrossPartitionStateBleed);
    assert_eq!(finding.severity, Severity::High);
    assert!(
        finding
            .witnesses
            .iter()
            .any(|w| w.status == WitnessStatus::VerifiedReplay),
        "跨分区泄漏应携带 VerifiedReplay 见证: {finding}"
    );

    let mut argv_fixed = base_argv(&dir, "events_fixed.dwschema", "json");
    argv_fixed.push("validate".into());
    argv_fixed.extend(policy_arg(&dir, "policies.dw"));
    argv_fixed.extend(["--perimeter".into(), perimeter]);
    let (code_fixed, out_fixed) = run_cli(&argv_fixed).await;
    assert_eq!(code_fixed, EXIT_OK, "06 修复版应返回 EXIT_OK: {out_fixed}");
    let report_fixed: ValidateReport =
        serde_json::from_str(&out_fixed).expect("修复版 ValidateReport 反序列化成功");
    assert!(report_fixed.clean, "修复版应 clean: {report_fixed}");
    assert!(
        !report_fixed
            .findings
            .iter()
            .any(|f| f.kind == DefectKind::CrossPartitionStateBleed),
        "修复版不应检出跨分区泄漏"
    );
}

/// 07：validate 检出未登记局部旁路（Medium）；analyze 检出 Flow 越界与 admin 绕过见证。
#[tokio::test]
async fn part_a_07_perimeter_bypass_and_flow_violation() {
    let dir = fixture("07_agentic_data_perimeter_trifecta");
    let perimeter = dir.join("perimeter.json").to_string_lossy().into_owned();
    let providers = dir.join("providers.json").to_string_lossy().into_owned();

    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.extend(["--providers".into(), providers.clone()]);
    argv.push("validate".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    argv.extend(["--perimeter".into(), perimeter.clone()]);
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_FINDING, "07 validate 应返回 EXIT_FINDING: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    let finding = find_finding(
        &report,
        DefectKind::UnconditionalPermitBypassingTemporalGuard,
    );
    assert_eq!(finding.severity, Severity::Medium);

    let mut argv_analyze = base_argv(&dir, "events.dwschema", "json");
    argv_analyze.extend(["--providers".into(), providers]);
    argv_analyze.push("analyze".into());
    argv_analyze.extend(policy_arg(&dir, "policies.dw"));
    argv_analyze.extend(["--perimeter".into(), perimeter]);
    let (code_a, out_a) = run_cli(&argv_analyze).await;
    assert_eq!(code_a, EXIT_FINDING, "07 analyze 应返回 EXIT_FINDING: {out_a}");
    let report_a: AnalyzeReport =
        serde_json::from_str(&out_a).expect("AnalyzeReport JSON 反序列化成功");
    let perimeter_report = report_a.perimeter.as_ref().expect("analyze 应附周界报告");
    assert!(!perimeter_report.clean, "07 周界应越界");
    let flow = perimeter_report
        .violations
        .iter()
        .find(|v| v.dimension == PerimeterDimension::Flow && v.env.action.contains("Exfil"))
        .unwrap_or_else(|| panic!("应含 Exfil 的 Flow 越界: {perimeter_report}"));
    match &flow.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                witness
                    .events
                    .iter()
                    .any(|e| e.principal.as_deref().is_some_and(|p| p.contains("admin"))),
                "见证应含 admin 主体绕过 Cleanse 的事件"
            );
        }
        other => panic!("Flow 越界应携带已重放反例，实际: {other:?}"),
    }
}

/// 08：race 检出 ResponseBasedRateLimitRace（High）；负窗口映射 ValidationError。
#[tokio::test]
async fn part_a_08_quota_race_and_invalid_window() {
    let race = fixture("08_quota_race_and_invalid_window/race");
    let mut argv = base_argv(&race, "events.dwschema", "json");
    argv.push("validate".into());
    argv.extend(policy_arg(&race, "policies.dw"));
    argv.extend([
        "--perimeter".into(),
        race.join("perimeter.json").to_string_lossy().into_owned(),
    ]);
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_FINDING, "08 race 应返回 EXIT_FINDING: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    let finding = find_finding(&report, DefectKind::ResponseBasedRateLimitRace);
    assert_eq!(finding.severity, Severity::High);

    let bad = fixture("08_quota_race_and_invalid_window/invalid_negative_window");
    let mut argv_bad = base_argv(&bad, "events.dwschema", "json");
    argv_bad.push("validate".into());
    argv_bad.extend(policy_arg(&bad, "policies.dw"));
    let (code_bad, out_bad) = run_cli(&argv_bad).await;
    assert_eq!(code_bad, EXIT_FINDING, "08 负窗口应返回 EXIT_FINDING: {out_bad}");
    let report_bad: ValidateReport =
        serde_json::from_str(&out_bad).expect("负窗口 ValidateReport 反序列化成功");
    assert!(!report_bad.clean);
    let validation = find_finding(&report_bad, DefectKind::ValidationError);
    assert_eq!(validation.severity, Severity::High);
}

/// 10a：validate 同时检出 UNSAT（policy_0）与冗余（policy_1）时序守卫。
#[tokio::test]
async fn part_a_10a_unsat_and_redundant_guards() {
    let dir = fixture("10_phase4_defects_and_sa/10a_unsat_and_redundant_guards");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("validate".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_FINDING, "10a 应返回 EXIT_FINDING: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    let unsat = find_finding(&report, DefectKind::UnsatisfiableTemporalGuard);
    assert_eq!(unsat.policy_id.as_deref(), Some("policy_0"));
    assert_eq!(unsat.severity, Severity::High);
    let redundant = find_finding(&report, DefectKind::RedundantTemporalGuard);
    assert_eq!(redundant.policy_id.as_deref(), Some("policy_1"));
    assert_eq!(redundant.severity, Severity::High);
}

/// 10b：validate 检出被完全遮蔽的 forbid（policy_2）。
#[tokio::test]
async fn part_a_10b_shadowed_forbid() {
    let dir = fixture("10_phase4_defects_and_sa/10b_shadowed_forbid");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("validate".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_FINDING, "10b 应返回 EXIT_FINDING: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    let shadowed = find_finding(&report, DefectKind::ShadowedForbid);
    assert_eq!(shadowed.policy_id.as_deref(), Some("policy_2"));
}

/// 10c：显式登记豁免降级 Info，validate 保持 clean 且退出码 0。
#[tokio::test]
async fn part_a_10c_declared_exemption_clean() {
    let dir = fixture("10_phase4_defects_and_sa/10c_declared_exemption_clean");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("validate".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    argv.extend([
        "--perimeter".into(),
        dir.join("perimeter.json").to_string_lossy().into_owned(),
    ]);
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_OK, "10c 显式豁免应返回 EXIT_OK: {out}");
    let report: ValidateReport =
        serde_json::from_str(&out).expect("ValidateReport JSON 反序列化成功");
    assert!(report.clean, "10c 应 clean: {report}");
    let bypass = find_finding(
        &report,
        DefectKind::UnconditionalPermitBypassingTemporalGuard,
    );
    assert_eq!(bypass.severity, Severity::Info);

    let mut argv_text = base_argv(&dir, "events.dwschema", "text");
    argv_text.push("validate".into());
    argv_text.extend(policy_arg(&dir, "policies.dw"));
    argv_text.extend([
        "--perimeter".into(),
        dir.join("perimeter.json").to_string_lossy().into_owned(),
    ]);
    let (code_text, out_text) = run_cli(&argv_text).await;
    assert_eq!(code_text, EXIT_OK);
    assert!(out_text.contains("PASS"), "text 输出应含 PASS: {out_text}");
    assert!(out_text.contains("INFO"), "text 输出应含 INFO 降级提示");
}

/// 10d：默认三层摘要分层正确；小预算封顶保持过近似并写入告警。
#[tokio::test]
async fn part_a_10d_multi_tier_summary_and_budget_cap() {
    let dir = fixture("10_phase4_defects_and_sa/10d_multi_tier_access_summary");
    let mut argv = base_argv(&dir, "events.dwschema", "json");
    argv.push("analyze".into());
    argv.extend(policy_arg(&dir, "policies.dw"));
    let (code, out) = run_cli(&argv).await;
    assert_eq!(code, EXIT_OK, "10d 默认 analyze 应返回 EXIT_OK: {out}");
    let report: AnalyzeReport =
        serde_json::from_str(&out).expect("AnalyzeReport JSON 反序列化成功");

    let health_zero = summary_for(&report, "HealthCheck", SigmaKind::Zero);
    assert!(!health_zero.cubes.is_empty(), "HealthCheck 应落入 Sigma_zero");
    let read_zero = summary_for(&report, "Read", SigmaKind::Zero);
    assert!(!read_zero.cubes.is_empty(), "Read 静态条件应落入 Sigma_zero");
    let write_zero = summary_for(&report, "Write", SigmaKind::Zero);
    assert!(
        write_zero.cubes.is_empty(),
        "Write 时序守卫应排除出 Sigma_zero: {write_zero}"
    );
    let write_may = summary_for(&report, "Write", SigmaKind::May);
    assert!(!write_may.cubes.is_empty(), "Write 应落入 Sigma_may");
    let write_cond = summary_for(&report, "Write", SigmaKind::Cond);
    assert!(!write_cond.cubes.is_empty(), "Write 应落入 Sigma_cond");

    let mut argv_cap = base_argv(&dir, "events.dwschema", "json");
    argv_cap.push("analyze".into());
    argv_cap.extend(policy_arg(&dir, "policies.dw"));
    argv_cap.extend(["--max-queries".into(), "2".into()]);
    let (code_cap, out_cap) = run_cli(&argv_cap).await;
    assert_eq!(code_cap, EXIT_OK, "小预算 analyze 应返回 EXIT_OK: {out_cap}");
    let report_cap: AnalyzeReport =
        serde_json::from_str(&out_cap).expect("封顶 AnalyzeReport 反序列化成功");
    assert!(
        !report_cap.warnings.is_empty(),
        "预算封顶必须写入 warnings: {report_cap}"
    );
    assert!(
        report_cap.summaries.iter().any(|s| s.truncated),
        "封顶摘要必须标记 truncated"
    );
    assert!(
        out_cap.contains("budget-capped-over-approx"),
        "JSON 必须携带 budget-capped-over-approx 状态: {out_cap}"
    );
    let capped = report_cap
        .summaries
        .iter()
        .flat_map(|s| s.cubes.iter())
        .any(|c| c.status == CubeStatus::BudgetCappedOverApprox);
    assert!(capped, "封顶后必须存在 BudgetCappedOverApprox 立方体");
}

// ---------------------------------------------------------------------------
// Part B：分层抽象数学性质对拍（固定种子 SplitMix64，零新增依赖）
// ---------------------------------------------------------------------------

const PART_B_SCHEMA: &str = r#"
namespace Demo {
    entity Agent;
    entity Account;
    action "Transfer" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { input: { amount: Long } },
    };
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { input: { amount: Long } },
    };
    action "Read" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { input: { tier: String } },
    };
    action "Call" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { input: { user: String } },
    };
    action "Ping" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { input: { user: String } },
    };
}
"#;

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

fn compile_part_b(src: &str) -> CompiledDogwoodBundle {
    let pol = PolicySchema::from_cedarschema_str(PART_B_SCHEMA).expect("Part B schema 解析");
    CompiledDogwoodBundle::from_source(src, &ServiceSchema::defaults(), &pol, &AnalysisConfig::default())
        .expect("Part B 策略编译")
}

fn amount_input(v: i64) -> Value {
    Value::Object(BTreeMap::from([("amount".to_string(), Value::Int(v))]))
}

fn tier_input(s: &str) -> Value {
    Value::Object(BTreeMap::from([("tier".to_string(), Value::String(s.into()))]))
}

fn user_input(s: &str) -> Value {
    Value::Object(BTreeMap::from([("user".to_string(), Value::String(s.into()))]))
}

fn part_b_event(ts: i64, action: &str, user: &str, input: Value, seq: usize) -> Event {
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

fn action_uid(a: &str) -> String {
    format!("Demo::Action::\"{a}\"")
}

fn agent_uid(u: &str) -> String {
    format!("Demo::Agent::\"{u}\"")
}

#[derive(Debug)]
enum AttrVal {
    Int(i64),
    Str(String),
}

/// 末端请求的静态坐标，键与摘要维键一致（如 context.input.amount）。
#[derive(Debug)]
struct StaticReq {
    action: String,
    principal: String,
    resource: String,
    attrs: BTreeMap<String, AttrVal>,
}

/// 独立原生重放：全新 Authorizer 逐步 submit，末端裁决为 Allow 时返回 true。
fn native_allow(bundle: &CompiledDogwoodBundle, events: &[Event], cfg: &AnalysisConfig) -> bool {
    let mirror = cfg.mirror.as_mirror_rule();
    let mut az = Authorizer::builder(bundle.lowered().clone())
        .mirror_rule(mirror)
        .build()
        .expect("Part B Authorizer 构建");
    let mut final_resp = None;
    for (step, ev) in events.iter().enumerate() {
        if let Ok(Some(resp)) = az.submit(ev)
            && step == events.len() - 1
        {
            final_resp = Some(resp);
        }
    }
    match final_resp {
        Some(resp) => apply_decision_mode(&resp, cfg.decision_mode).0 == DecisionKind::Allow,
        None => false,
    }
}

/// 单维标签命中判定；`eqs` 为该维在策略中出现过的全部等值分支。
fn label_hits(key: &str, label: &str, req: &StaticReq, eqs: &BTreeSet<String>) -> bool {
    if label == "any" {
        return true;
    }
    if key == "action" {
        return label == req.action;
    }
    if key == "principal" || key == "resource" {
        let val = if key == "principal" { &req.principal } else { &req.resource };
        if let Some(uid) = label.strip_prefix("== ") {
            return uid == val;
        }
        if label == "other" {
            return !eqs.contains(val);
        }
        panic!("未知实体维标签: {key} -> {label}");
    }
    let Some(attr) = req.attrs.get(key) else {
        return label == "absent";
    };
    match attr {
        AttrVal::Int(v) => {
            if let Some(n) = label.strip_prefix("< ") {
                return *v < n.parse::<i64>().expect("整数上界");
            }
            if let Some(n) = label.strip_prefix(">= ") {
                return *v >= n.parse::<i64>().expect("整数下界");
            }
            if let Some(n) = label.strip_prefix("== ") {
                return *v == n.parse::<i64>().expect("整数等值");
            }
            if let Some(body) = label.strip_prefix('[').and_then(|s| s.strip_suffix(')')) {
                let (lo, hi) = body.split_once(", ").expect("区间标签格式");
                return *v >= lo.parse::<i64>().expect("区间下界")
                    && *v < hi.parse::<i64>().expect("区间上界");
            }
            panic!("未知整数维标签: {key} -> {label}");
        }
        AttrVal::Str(s) => {
            if let Some(q) = label.strip_prefix("== ") {
                return q.strip_prefix('"').and_then(|t| t.strip_suffix('"')) == Some(s.as_str());
            }
            if label == "other" {
                return !eqs.contains(&format!("\"{s}\""));
            }
            panic!("未知字符串维标签: {key} -> {label}");
        }
    }
}

fn cube_hits(
    cube: &SummaryCube,
    req: &StaticReq,
    eqs: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    let empty = BTreeSet::new();
    cube.static_predicates.iter().all(|(key, label)| {
        label_hits(key, label, req, eqs.get(key).unwrap_or(&empty))
    })
}

/// 覆盖断言：请求必须命中同动作摘要中的至少一个立方体。
fn assert_covered(
    results: &[AccessSummaryResult],
    req: &StaticReq,
    eqs: &BTreeMap<String, BTreeSet<String>>,
    label: &str,
) {
    let relevant: Vec<&AccessSummaryResult> =
        results.iter().filter(|r| r.env.action == req.action).collect();
    assert!(!relevant.is_empty(), "{label}: 缺少动作 {} 的摘要", req.action);
    let hit = relevant
        .iter()
        .flat_map(|r| r.cubes.iter())
        .any(|c| cube_hits(c, req, eqs));
    assert!(hit, "{label}: 请求 {req:?} 未被任何立方体覆盖，摘要: {relevant:?}");
}

/// M1 结构反链：同一摘要内任意两个立方体的谓词坐标组合互异。
fn assert_m1_antichain(results: &[AccessSummaryResult], label: &str) {
    for r in results {
        let mut seen: BTreeSet<(BTreeMap<String, String>, BTreeMap<String, String>)> =
            BTreeSet::new();
        for c in &r.cubes {
            let coords = (c.static_predicates.clone(), c.temporal_predicates.clone());
            assert!(
                seen.insert(coords.clone()),
                "{label}: {} 出现重复坐标立方体 {coords:?}",
                r.env
            );
        }
    }
}

/// 三条性质统一对拍：零历史精确覆盖、全历史零漏报（含封顶预算）、M1 反链。
async fn run_group(
    name: &str,
    policy: &str,
    seed: u64,
    make_trace: fn(&mut Rng, usize) -> (Vec<Event>, StaticReq),
    known_eqs: &[(&str, &[&str])],
) {
    let bundle = compile_part_b(policy);
    let cfg = AnalysisConfig::default();
    let budget = AccessSummaryBudget::default();
    let capped = AccessSummaryBudget { max_queries: 2, ..AccessSummaryBudget::default() };
    let zero = summarize_access(&bundle, SigmaKind::Zero, &budget, &cfg)
        .await
        .expect("Sigma_zero 摘要");
    let may = summarize_access(&bundle, SigmaKind::May, &budget, &cfg)
        .await
        .expect("Sigma_may 摘要");
    let may_capped = summarize_access(&bundle, SigmaKind::May, &capped, &cfg)
        .await
        .expect("封顶 Sigma_may 摘要");

    assert_m1_antichain(&zero, &format!("{name}/zero"));
    assert_m1_antichain(&may, &format!("{name}/may"));
    assert_m1_antichain(&may_capped, &format!("{name}/may_capped"));

    let mut eqs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (key, vals) in known_eqs {
        eqs.insert(
            (*key).to_string(),
            vals.iter().map(|v| (*v).to_string()).collect(),
        );
    }
    for results in [&zero, &may, &may_capped] {
        for r in results {
            for c in &r.cubes {
                for (key, label) in &c.static_predicates {
                    if let Some(v) = label.strip_prefix("== ")
                        && key != "action"
                        && !matches!(c.status, CubeStatus::BudgetCappedOverApprox)
                    {
                        eqs.entry(key.clone()).or_default().insert(v.to_string());
                    }
                }
            }
        }
    }

    let mut rng = Rng(seed);
    let mut zero_checked = 0usize;
    let mut allow_checked = 0usize;
    for t in 0..220 {
        let (events, req) = make_trace(&mut rng, t);
        if !native_allow(&bundle, &events, &cfg) {
            continue;
        }
        allow_checked += 1;
        assert_covered(&may, &req, &eqs, &format!("{name}/迹{t}/may"));
        assert_covered(&may_capped, &req, &eqs, &format!("{name}/迹{t}/may_capped"));
        if events.len() == 1 {
            zero_checked += 1;
            assert_covered(&zero, &req, &eqs, &format!("{name}/迹{t}/zero"));
        }
    }
    assert!(zero_checked >= 10, "{name}: 零历史 Allow 样本不足: {zero_checked}");
    assert!(allow_checked >= 30, "{name}: 全历史 Allow 样本不足: {allow_checked}");
}

// 组 1：实体等值 + 整数区间 + forbid 掏空。
const GROUP1_POLICY: &str = r#"
permit (
    principal,
    action == Demo::Action::"Transfer",
    resource
)
when { context.input.amount < 1000 };

permit (
    principal == Demo::Agent::"vip",
    action == Demo::Action::"Transfer",
    resource
);

forbid (
    principal,
    action == Demo::Action::"Transfer",
    resource
)
when { context.input.amount >= 500 && principal != Demo::Agent::"vip" };
"#;

fn gen_group1(rng: &mut Rng, t: usize) -> (Vec<Event>, StaticReq) {
    const USERS: [&str; 3] = ["alice", "bob", "vip"];
    const AMOUNTS: [i64; 7] = [0, 100, 499, 500, 999, 1000, 2000];
    let len = if t % 4 == 0 { 1 } else { 2 + rng.below(5) as usize };
    let user = USERS[rng.below(3) as usize];
    let amount = AMOUNTS[rng.below(7) as usize];
    let mut ts = 0i64;
    let mut events = Vec::with_capacity(len);
    for i in 0..len - 1 {
        if i > 0 {
            ts += rng.below(120) as i64;
        }
        let action = if rng.below(2) == 0 { "Approve" } else { "Transfer" };
        let hu = USERS[rng.below(3) as usize];
        let ha = AMOUNTS[rng.below(7) as usize];
        events.push(part_b_event(ts, action, hu, amount_input(ha), i));
    }
    if len > 1 {
        ts += rng.below(120) as i64;
    }
    events.push(part_b_event(ts, "Transfer", user, amount_input(amount), len - 1));
    let req = StaticReq {
        action: action_uid("Transfer"),
        principal: agent_uid(user),
        resource: "Demo::Account::\"acct\"".into(),
        attrs: BTreeMap::from([("context.input.amount".to_string(), AttrVal::Int(amount))]),
    };
    (events, req)
}

#[tokio::test]
async fn part_b_group1_entity_eq_and_int_interval() {
    run_group(
        "组1",
        GROUP1_POLICY,
        0x5EED_0001,
        gen_group1,
        &[("principal", &[r#"Demo::Agent::"vip""#])],
    )
    .await;
}

// 组 2：字符串分支 + formerly 时序窗口（默认 pinned 口径按主体隔离）。
const GROUP2_POLICY: &str = r#"
permit (
    principal,
    action == Demo::Action::"Read",
    resource
)
when { context.input.tier == "public" };

permit (
    principal,
    action == Demo::Action::"Read",
    resource
)
when { context.input.tier == "internal" }
when temporal {
    formerly within 10m Demo::Action::"Approve"::request{}
};
"#;

fn gen_group2(rng: &mut Rng, t: usize) -> (Vec<Event>, StaticReq) {
    const USERS: [&str; 3] = ["alice", "bob", "vip"];
    const TIERS: [&str; 3] = ["public", "internal", "secret"];
    let len = if t % 4 == 0 { 1 } else { 2 + rng.below(5) as usize };
    let user = USERS[rng.below(3) as usize];
    let tier = TIERS[rng.below(3) as usize];
    let mut ts = 0i64;
    let mut events = Vec::with_capacity(len);
    for i in 0..len - 1 {
        if i > 0 {
            ts += rng.below(900) as i64 + 1;
        }
        let hu = USERS[rng.below(3) as usize];
        if rng.below(2) == 0 {
            events.push(part_b_event(ts, "Approve", hu, amount_input(100), i));
        } else {
            let ht = TIERS[rng.below(3) as usize];
            events.push(part_b_event(ts, "Read", hu, tier_input(ht), i));
        }
    }
    if len > 1 {
        ts += rng.below(900) as i64 + 1;
    }
    events.push(part_b_event(ts, "Read", user, tier_input(tier), len - 1));
    let req = StaticReq {
        action: action_uid("Read"),
        principal: agent_uid(user),
        resource: "Demo::Account::\"acct\"".into(),
        attrs: BTreeMap::from([("context.input.tier".to_string(), AttrVal::Str(tier.into()))]),
    };
    (events, req)
}

#[tokio::test]
async fn part_b_group2_string_branch_and_formerly_window() {
    run_group(
        "组2",
        GROUP2_POLICY,
        0x5EED_0002,
        gen_group2,
        &[("context.input.tier", &[r#""public""#, r#""internal""#])],
    )
    .await;
}

// 组 3：count 阈值守卫（1h 内同 user 的 Ping 计数 < 3）。
const GROUP3_POLICY: &str = r#"
permit (
    principal,
    action == Demo::Action::"Call",
    resource
)
when { context.input.user != "blocked" }
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (Demo::Action::"Ping"::request{ input.user: context.input.user } && tp(t))
        )) == n && n < 3
    )
};
"#;

fn gen_group3(rng: &mut Rng, t: usize) -> (Vec<Event>, StaticReq) {
    const USERS: [&str; 3] = ["alice", "bob", "blocked"];
    let len = if t % 4 == 0 { 1 } else { 2 + rng.below(5) as usize };
    let user = USERS[rng.below(3) as usize];
    let mut ts = 0i64;
    let mut events = Vec::with_capacity(len);
    for i in 0..len - 1 {
        if i > 0 {
            ts += rng.below(5000) as i64 + 1;
        }
        let hu = USERS[rng.below(3) as usize];
        if rng.below(3) > 0 {
            let pu = if rng.below(4) == 0 { USERS[rng.below(3) as usize] } else { hu };
            events.push(part_b_event(ts, "Ping", hu, user_input(pu), i));
        } else {
            events.push(part_b_event(ts, "Call", hu, user_input(hu), i));
        }
    }
    if len > 1 {
        ts += rng.below(5000) as i64 + 1;
    }
    events.push(part_b_event(ts, "Call", user, user_input(user), len - 1));
    let req = StaticReq {
        action: action_uid("Call"),
        principal: agent_uid(user),
        resource: "Demo::Account::\"acct\"".into(),
        attrs: BTreeMap::from([("context.input.user".to_string(), AttrVal::Str(user.into()))]),
    };
    (events, req)
}

#[tokio::test]
async fn part_b_group3_count_threshold() {
    run_group(
        "组3",
        GROUP3_POLICY,
        0x5EED_0003,
        gen_group3,
        &[("context.input.user", &[r#""blocked""#])],
    )
    .await;
}