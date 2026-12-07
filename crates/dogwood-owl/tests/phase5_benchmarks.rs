//! Phase 5 决策 2A：全分级性能基准评测、规模扩展曲线与 A1–A9 九维消融实验。
//! 默认冒烟单测校验基准构造与策略编译（含 11..18 新增内联基准，无求解器调用，极速通过）；
//! `#[ignore]` 全量基准热身后实测，全部耗时来自 `Instant` 真实测量，
//! 结果自动导出 `docs/benchmarks/phase5-benchmarks.json` 与 `docs/benchmarks/phase5-benchmarks.md`。
//! 运行方式：`cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture`。

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::future::Future;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use clap::Parser;
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
use dogwood_owl::cli::{Cli, execute};
use dogwood_owl::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, ResourcePerimeter,
    check_data_perimeter, run_static_defect_checks,
};
use dogwood_owl::report::{AnalyzeReport, ValidateReport};
use dogwood_owl::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SigmaKind, TOP_LABEL, export_ceiling,
    export_static_projection_ceiling, summarize_access, summarize_all_tiers,
};
use dogwood_symcc::encoder::clock_monitor::{
    ClockMonitorBuilder, ClockMonitorProgram, ClockMonitorReject, MonitorSearchConfig,
    MonitorSearchResult, TargetEvalMode, check_monitor_target,
};
use dogwood_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle,
    DecidableFragment, DeploymentSchedule, ProofScope, ProviderModelTier, Tier2Config, TierLevel,
    check_always_denies, check_disjoint, check_implies, check_never_errors, classify_bundle,
    detect_policy_spelling_sensitivity, map_to_greenlight_verdict,
};
use serde_json::{Value, json};

const WARMUP_RUNS: usize = 1;
const MEASURED_RUNS: usize = 3;
const BENCH_SOLVER_TIMEOUT_MS: u64 = 12_000;
const ADAPTIVE_SINGLE_SAMPLE_MS: f64 = 4_000.0;

fn bench_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: BENCH_SOLVER_TIMEOUT_MS,
        ..AnalysisConfig::default()
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixtures_dir() -> PathBuf {
    repo_root().join("fixtures")
}

fn scratch_dir() -> PathBuf {
    std::env::temp_dir().join(format!("dogwood_owl_phase5_bench_{}", std::process::id()))
}

struct BenchStats {
    median_ms: f64,
    mean_ms: f64,
    samples_ms: Vec<f64>,
}

impl BenchStats {
    fn from_samples(samples: Vec<f64>) -> Self {
        let mut sorted = samples.clone();
        sorted.sort_by(f64::total_cmp);
        let mid = sorted.len() / 2;
        let median_ms = if sorted.len() % 2 == 0 {
            (sorted[mid - 1] + sorted[mid]) / 2.0
        } else {
            sorted[mid]
        };
        let mean_ms = samples.iter().sum::<f64>() / samples.len() as f64;
        Self {
            median_ms,
            mean_ms,
            samples_ms: samples,
        }
    }

    fn to_json(&self) -> Value {
        json!({
            "median_ms": round3(self.median_ms),
            "mean_ms": round3(self.mean_ms),
            "samples_ms": self.samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        })
    }
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

/// 热身 `WARMUP_RUNS` 次后连续实测 `MEASURED_RUNS` 次，返回耗时统计与末次结果。
async fn bench<T, F, Fut>(mut f: F) -> (BenchStats, T)
where
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    let mut last = f().await;
    let mut samples = Vec::with_capacity(MEASURED_RUNS);
    for _ in 0..MEASURED_RUNS {
        let start = Instant::now();
        last = f().await;
        samples.push(start.elapsed().as_secs_f64() * 1000.0);
    }
    (BenchStats::from_samples(samples), last)
}

/// 自适应采样：快用例执行 1 次热身 + 3 次实测；若首次耗时已超过 `ADAPTIVE_SINGLE_SAMPLE_MS`
/// （如刻意触发的 Tier-3 BMC 超时对照组），直接记录该次真实耗时以避免整套消融长时间阻塞。
async fn bench_adaptive<T, F, Fut>(mut f: F) -> (BenchStats, T)
where
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    let w_start = Instant::now();
    let mut last = f().await;
    let first_ms = w_start.elapsed().as_secs_f64() * 1000.0;
    if first_ms >= ADAPTIVE_SINGLE_SAMPLE_MS {
        return (BenchStats::from_samples(vec![first_ms]), last);
    }
    let mut samples = Vec::with_capacity(MEASURED_RUNS);
    for _ in 0..MEASURED_RUNS {
        let start = Instant::now();
        last = f().await;
        let elapsed = start.elapsed().as_secs_f64() * 1000.0;
        samples.push(elapsed);
        if elapsed >= ADAPTIVE_SINGLE_SAMPLE_MS {
            break;
        }
    }
    (BenchStats::from_samples(samples), last)
}

async fn run_cli(argv: &[String]) -> dogwood_symcc::Result<(i32, String)> {
    let cli = Cli::try_parse_from(argv.iter().cloned()).expect("CLI 参数解析成功");
    execute(cli).await
}

fn base_argv(dir: &Path, providers: Option<&Path>) -> Vec<String> {
    let mut argv = vec![
        "dogwood-owl".into(),
        "--schema".into(),
        dir.join("actions.cedarschema")
            .to_string_lossy()
            .into_owned(),
        "--event-schema".into(),
        dir.join("events.dwschema").to_string_lossy().into_owned(),
        "--format".into(),
        "json".into(),
    ];
    if let Some(p) = providers {
        argv.push("--providers".into());
        argv.push(p.to_string_lossy().into_owned());
    }
    argv
}

struct ManifestEntry {
    id: String,
    dir: PathBuf,
    policies: Vec<String>,
    providers: Option<PathBuf>,
    perimeter: Option<PathBuf>,
}

fn load_manifest() -> Vec<ManifestEntry> {
    let raw = fs::read_to_string(fixtures_dir().join("manifest.json")).expect("读 manifest.json");
    let root: Value = serde_json::from_str(&raw).expect("manifest.json 合法 JSON");
    root["fixtures"]
        .as_array()
        .expect("fixtures 数组")
        .iter()
        .map(|f| {
            let dir = fixtures_dir().join(f["dir"].as_str().expect("dir 字段"));
            ManifestEntry {
                id: f["id"].as_str().expect("id 字段").to_string(),
                policies: f["policies"]
                    .as_array()
                    .expect("policies 数组")
                    .iter()
                    .map(|p| p.as_str().expect("policy 文件名").to_string())
                    .collect(),
                providers: f["providers"].as_str().map(|p| dir.join(p)),
                perimeter: f["perimeter"].as_str().map(|p| dir.join(p)),
                dir,
            }
        })
        .collect()
}

fn command_stdout(cmd: &mut Command) -> String {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "unavailable".into())
}

/// 实测采集运行环境：OS/架构/CPU、git commit、rustc/cargo/cvc5 版本字符串与 UTC 时间戳。
fn capture_environment() -> Value {
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_full = command_stdout(Command::new("cvc5").arg("--version"));
    let root = repo_root();
    let git_commit = command_stdout(
        Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"]),
    );
    let git_short = command_stdout(Command::new("git").current_dir(&root).args([
        "rev-parse",
        "--short",
        "HEAD",
    ]));
    let cpu_cores = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(0);
    json!({
        "os": std::env::consts::OS,
        "arch": std::env::consts::ARCH,
        "kernel": command_stdout(Command::new("uname").arg("-sr")),
        "cpu_cores": cpu_cores,
        "git_commit": git_commit,
        "git_short_commit": git_short,
        "rustc_version": command_stdout(Command::new(rustc_path).arg("--version")),
        "cargo_version": command_stdout(Command::new(env!("CARGO")).arg("--version")),
        "cvc5_version": cvc5_full.lines().next().unwrap_or("unavailable"),
        "profile": if cfg!(debug_assertions) { "debug" } else { "release" },
        "timestamp_unix_secs": SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("系统时钟晚于 UNIX_EPOCH")
            .as_secs(),
        "timestamp_utc": command_stdout(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ")),
        "warmup_runs": WARMUP_RUNS,
        "measured_runs": MEASURED_RUNS,
        "solver_timeout_ms_default": AnalysisConfig::default().solver_timeout_ms,
        "bench_solver_timeout_ms": BENCH_SOLVER_TIMEOUT_MS,
        "max_history_k_default": AnalysisConfig::default().max_history_k,
        "max_replay_events_default": AnalysisConfig::default().replay_budget.max_replay_events,
    })
}

fn outcome_json(outcome: &CheckOutcome) -> Value {
    serde_json::to_value(outcome).expect("CheckOutcome 可序列化")
}

fn outcome_label(outcome: &CheckOutcome) -> &'static str {
    match outcome {
        CheckOutcome::Proved { .. } => "Proved",
        CheckOutcome::Counterexample { .. } => "Counterexample",
        CheckOutcome::SymbolicSat { .. } => "SymbolicSat",
        CheckOutcome::Unknown { .. } => "Unknown",
    }
}

fn scope_has_assumptions(scope: &ProofScope) -> bool {
    scope.is_domain_narrowed()
        || scope.platform_contract.is_any_enabled()
        || scope.provider_tier == ProviderModelTier::ContractOverApprox
}

fn outcome_verdict_str(outcome: &CheckOutcome, spelling_sensitive: bool) -> String {
    let has_assumptions = match outcome {
        CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
            scope_has_assumptions(scope)
        }
        CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => false,
    };
    map_to_greenlight_verdict(outcome, false, has_assumptions, spelling_sensitive).to_string()
}

fn outcome_summary(outcome: &CheckOutcome) -> Value {
    let v = outcome_json(outcome);
    let (tier_used, provider_tier, unbounded_global, domain_narrowed) = match outcome {
        CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => (
            serde_json::to_value(scope.tier_used).unwrap_or(Value::Null),
            serde_json::to_value(scope.provider_tier).unwrap_or(Value::Null),
            Value::Bool(scope.is_unbounded_global_proof()),
            Value::Bool(scope.is_domain_narrowed()),
        ),
        CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => {
            (Value::Null, Value::Null, Value::Null, Value::Null)
        }
    };
    json!({
        "status": v["status"],
        "label": outcome_label(outcome),
        "verdict": outcome_verdict_str(outcome, false),
        "tier_used": tier_used,
        "provider_tier": provider_tier,
        "unbounded_global_proof": unbounded_global,
        "domain_narrowed": domain_narrowed,
        "required_len": v.get("required_len").cloned().unwrap_or(Value::Null),
    })
}

fn result_outcome_summary(res: &dogwood_symcc::Result<CheckOutcome>) -> Value {
    match res {
        Ok(outcome) => outcome_summary(outcome),
        Err(err) => json!({
            "status": if err.is_solver_unknown() { "solver-unknown" } else { "error" },
            "label": if err.is_solver_unknown() { "SolverUnknown" } else { "Error" },
            "error": err.to_string(),
        }),
    }
}

fn fragment_name(frag: Option<&DecidableFragment>) -> &'static str {
    match frag {
        Some(DecidableFragment::FlatMultiplicity) => "FlatMultiplicity",
        Some(DecidableFragment::BapaDistinct { .. }) => "BapaDistinct",
        Some(DecidableFragment::SmallTraceMem0 { .. }) => "SmallTraceMem0",
        Some(DecidableFragment::PropositionalClockMonitor { .. }) => "PropositionalClockMonitor",
        Some(DecidableFragment::ParikhTerminal { .. }) => "ParikhTerminal",
        Some(DecidableFragment::PropositionalAutomaton) => "PropositionalAutomaton",
        Some(DecidableFragment::HorizonDensityBounded { .. }) => "HorizonDensityBounded",
        None => "None",
    }
}

fn bound_cert_name(cert: Option<&BoundCertificate>) -> &'static str {
    match cert {
        Some(BoundCertificate::ZeroHistory) => "ZeroHistory",
        Some(BoundCertificate::ExistsCountFinite { .. }) => "ExistsCountFinite",
        Some(BoundCertificate::ConvexBox { .. }) => "ConvexBox",
        Some(BoundCertificate::IntegerCone { .. }) => "IntegerCone",
        Some(BoundCertificate::SmallTraceMem0 { .. }) => "SmallTraceMem0",
        Some(BoundCertificate::ClockMonitorDta { .. }) => "ClockMonitorDta",
        Some(BoundCertificate::BapaDistinct { .. }) => "BapaDistinct",
        Some(BoundCertificate::ParikhTerminal { .. }) => "ParikhTerminal",
        Some(BoundCertificate::HorizonDensity { .. }) => "HorizonDensity",
        Some(BoundCertificate::BoundedFallback { .. }) => "BoundedFallback",
        None => "None",
    }
}

/// 编译夹具策略为符号束（含事件 schema 与可选 Provider 声明）。
fn compile_bundle(
    dir: &Path,
    policy_path: &Path,
    providers: Option<&Path>,
    config: &AnalysisConfig,
) -> dogwood_symcc::Result<CompiledDogwoodBundle> {
    let action_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读 action schema");
    let event_src = fs::read_to_string(dir.join("events.dwschema")).expect("读 event schema");
    let policy_src = fs::read_to_string(policy_path).expect("读策略文件");
    let policy_schema = PolicySchema::from_cedarschema_str(&action_src)?;
    let mut builder = ServiceSchema::builder().event_schema_str(&event_src);
    if let Some(p) = providers {
        let decls = ProviderDeclarations::from_json_file(p).expect("Provider 声明加载成功");
        builder = builder.providers(decls);
    }
    let service_schema = builder.build()?;
    CompiledDogwoodBundle::from_source(&policy_src, &service_schema, &policy_schema, config)
}

/// 编译内联基准策略为符号束。
fn compile_inline(
    action_src: &str,
    event_src: &str,
    policy_src: &str,
    providers_json: Option<&str>,
    config: &AnalysisConfig,
) -> dogwood_symcc::Result<CompiledDogwoodBundle> {
    let policy_schema = PolicySchema::from_cedarschema_str(action_src)?;
    let mut builder = ServiceSchema::builder().event_schema_str(event_src);
    if let Some(raw) = providers_json {
        let decls = ProviderDeclarations::from_json(raw).expect("内联 Provider JSON 合法");
        builder = builder.providers(decls);
    }
    let service_schema = builder.build()?;
    CompiledDogwoodBundle::from_source(policy_src, &service_schema, &policy_schema, config)
}

fn load_perimeter(path: Option<&Path>) -> Option<PerimeterConfig> {
    path.map(|p| {
        let raw = fs::read_to_string(p).expect("读 perimeter.json");
        serde_json::from_str(&raw).expect("PerimeterConfig 严格反序列化成功")
    })
}

/// validate 工作负载：编译 + 全部 6 类静态缺陷检查 +（若配置存在）四维数据周界检查。
async fn validate_workload(
    dir: &Path,
    policy_path: &Path,
    providers: Option<&Path>,
    perimeter_path: Option<&Path>,
) -> Value {
    let config = bench_config();
    let bundle = match compile_bundle(dir, policy_path, providers, &config) {
        Ok(b) => b,
        Err(err) => {
            return json!({
                "status": "compile-rejected",
                "compile_error": err.to_string(),
                "clean": false,
                "defect_count": null,
                "perimeter_violations": null,
            });
        }
    };
    let perimeter = load_perimeter(perimeter_path);
    let findings = run_static_defect_checks(&bundle, perimeter.as_ref(), &config)
        .await
        .expect("静态缺陷检查执行成功");
    let report = ValidateReport::from_findings(findings, bundle.validation_warnings().to_vec());
    let perimeter_violations = match perimeter.as_ref() {
        Some(p) => {
            let pr = check_data_perimeter(&bundle, p, &config)
                .await
                .expect("四维数据周界检查执行成功");
            Some(pr.violations.len())
        }
        None => None,
    };
    json!({
        "status": "ok",
        "clean": report.clean,
        "defect_count": report.findings.len(),
        "perimeter_violations": perimeter_violations,
        "defect_kinds": report.findings.iter().map(|f| f.kind.to_string()).collect::<Vec<_>>(),
    })
}

fn sigma_cube_count(report: &AnalyzeReport, kind: SigmaKind) -> usize {
    report
        .summaries
        .iter()
        .filter(|s| s.sigma_kind == kind)
        .map(|s| s.cubes.len())
        .sum()
}

fn analyze_metrics(code: i32, out: &str) -> Value {
    let report: AnalyzeReport = serde_json::from_str(out).expect("AnalyzeReport JSON 反序列化成功");
    json!({
        "status": "ok",
        "exit_code": code,
        "zero_cubes": sigma_cube_count(&report, SigmaKind::Zero),
        "may_cubes": sigma_cube_count(&report, SigmaKind::May),
        "cond_cubes": sigma_cube_count(&report, SigmaKind::Cond),
        "budget_capped_cubes": report.summaries.iter()
            .flat_map(|s| &s.cubes)
            .filter(|c| c.status == CubeStatus::BudgetCappedOverApprox)
            .count(),
        "queries_used_total": report.summaries.iter().map(|s| s.queries_used).sum::<usize>(),
        "truncated": report.summaries.iter().any(|s| s.truncated),
    })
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

/// 模块 B1：manifest 全部 17 组黄金夹具（01..10）逐策略 analyze(All) 与 validate 端到端实测。
async fn bench_golden_fixtures() -> Vec<Value> {
    let mut rows = Vec::new();
    let cfg = bench_config();
    for entry in load_manifest() {
        for policy in &entry.policies {
            let policy_path = entry.dir.join(policy);
            let cert_info =
                compile_bundle(&entry.dir, &policy_path, entry.providers.as_deref(), &cfg)
                    .ok()
                    .and_then(|b| classify_bundle(&b, &cfg).ok())
                    .map(|c| {
                        json!({
                            "tier": c.tier,
                            "fragment": fragment_name(c.fragment.as_ref()),
                            "bound_certificate": bound_cert_name(c.bound_certificate.as_ref()),
                        })
                    })
                    .unwrap_or(Value::Null);

            let mut argv = base_argv(&entry.dir, entry.providers.as_deref());
            argv.push("analyze".into());
            argv.push("--policy".into());
            argv.push(policy_path.to_string_lossy().into_owned());
            let (a_stats, a_result) = bench(|| run_cli(&argv)).await;
            let analyze = match a_result {
                Ok((code, out)) => with_stats(analyze_metrics(code, &out), &a_stats),
                Err(err) => json!({
                    "status": "compile-rejected",
                    "compile_error": err.to_string(),
                    "median_ms": round3(a_stats.median_ms),
                    "mean_ms": round3(a_stats.mean_ms),
                }),
            };
            let (v_stats, validate) = bench(|| {
                validate_workload(
                    &entry.dir,
                    &policy_path,
                    entry.providers.as_deref(),
                    entry.perimeter.as_deref(),
                )
            })
            .await;
            let validate = with_stats(validate, &v_stats);
            rows.push(json!({
                "id": entry.id,
                "policy": policy,
                "has_perimeter": entry.perimeter.is_some(),
                "classification": cert_info,
                "analyze": analyze,
                "validate": validate,
            }));
            println!(
                "[B1] {} / {}: analyze median {:.3} ms, validate median {:.3} ms",
                entry.id, policy, a_stats.median_ms, v_stats.median_ms
            );
        }
    }
    rows
}

fn with_stats(mut metrics: Value, stats: &BenchStats) -> Value {
    metrics
        .as_object_mut()
        .expect("metrics 对象")
        .extend(stats.to_json().as_object().expect("stats 对象").clone());
    metrics
}

// ---------------------------------------------------------------------------
// 新增内联基准包 11..18（覆盖 BapaDistinct / ClockMonitor / K-LRU / ConvexBox /
// PureCompiledSmt Rhai / LiveUpdate / Enterprise Perimeter / Signed Ledger）
// ---------------------------------------------------------------------------

const UNPINNED_NOTICE_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
}

event <A>::notice {
    ...inputs(A),
}
"#;

const ENTERPRISE_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}

event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}
"#;

const B11_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { approver: String } },
    };
    action "Release" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: {} },
    };
}
"#;

fn b11_quorum_sat_policy(n: u64) -> String {
    format!(
        r#"
permit(principal is Owl::Agent, action == Owl::Action::"Release", resource is Owl::Gateway)
when temporal {{
    exists (d: Long). (
        (count_distinct_within(u, 24h, Owl::Action::"Approve"::notice{{ input.approver: u }})) == d
        && d >= {n}
    )
}};
"#
    )
}

fn b11_quorum_unsat_policy(n: u64) -> String {
    let cap = n.saturating_sub(1);
    format!(
        r#"
permit(principal is Owl::Agent, action == Owl::Action::"Release", resource is Owl::Gateway)
when temporal {{
    (exists (d: Long). (
        (count_distinct_within(u, 24h, Owl::Action::"Approve"::notice{{ input.approver: u }})) == d
        && d >= {n}
    ))
    && (exists (c: Long). (
        (count_within(24h, Owl::Action::"Approve"::notice{{}})) == c
        && c <= {cap}
    ))
}};
"#
    )
}

const B12_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "MfaVerify" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Heartbeat" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "SuspiciousIp" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

fn b12_session_mfa_policy(window_secs: u64, unsat_tail: bool) -> String {
    let hb = window_secs.clamp(1, 60);
    let extra = if unsat_tail {
        format!("    && !(formerly within {window_secs}s Owl::Action::\"MfaVerify\"::notice{{}})\n")
    } else {
        String::new()
    };
    format!(
        r#"
permit(principal is Owl::Agent, action == Owl::Action::"Trade", resource is Owl::Gateway)
when temporal {{
    (
        (previous within {hb}s (!(!(Owl::Action::"Heartbeat"::notice{{}}) && !(Owl::Action::"MfaVerify"::notice{{}}))))
        since within {window_secs}s
        Owl::Action::"MfaVerify"::notice{{}}
    )
    && (!(Owl::Action::"SuspiciousIp"::notice{{}}) since within {window_secs}s Owl::Action::"MfaVerify"::notice{{}})
{extra}}};
"#
    )
}

const B13_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "ChangeFreezeLift" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Freeze" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "SignOff" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { reviewer: String } },
    };
    action "Deploy" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

const B13_KLRU_POLICY: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Deploy", resource is Owl::Gateway)
when temporal {
    (!(Owl::Action::"Freeze"::notice{}) since within 4h Owl::Action::"ChangeFreezeLift"::notice{})
    && (exists (d: Long). (
        (count_distinct_within(r, 1h, Owl::Action::"SignOff"::notice{ input.reviewer: r })) == d
        && d >= 3
    ))
};
"#;

fn b14_convex_box_schema(categories: usize) -> String {
    let mut s = String::from(
        "namespace Owl {\n  entity Gateway;\n  entity Agent;\n  \
         action \"Checkout\" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { amount: Long } } };\n",
    );
    for k in 0..categories {
        let _ = writeln!(
            s,
            "  action \"Spend{k}\" appliesTo {{ principal: [Agent], resource: [Gateway], context: {{ input: {{ amount: Long }} }} }};"
        );
    }
    s.push_str("}\n");
    s
}

fn b14_convex_box_policy(categories: usize, step_cap: u64, limit: u64) -> String {
    let mut s = String::from(
        "permit(principal is Owl::Agent, action == Owl::Action::\"Checkout\", resource is Owl::Gateway);\n",
    );
    for k in 0..categories {
        let cat_limit = limit + (k as u64) * 250_000;
        let _ = writeln!(
            s,
            "forbid(principal is Owl::Agent, action == Owl::Action::\"Checkout\", resource is Owl::Gateway)\n\
             when temporal {{\n\
               exists (total: Long). (\n\
                 (sum a for (a: Long), (t: Timepoint). where (\n\
                   formerly within 1h (Owl::Action::\"Spend{k}\"::notice{{ input.amount: a }} && a >= 0 && a <= {step_cap} && tp(t))\n\
                 )) == total && total > {cat_limit}\n\
               )\n\
             }};"
        );
    }
    s
}

const B15_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "Evaluate" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: {
            input: {
                payload: String,
                amount: Long,
                meta: { tier: String, weight: Long },
            },
        },
    };
}
"#;

const B15_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Risk::Score": {
      "argumentTypes": [
        { "paramType": "string" },
        { "paramType": "integer" },
        {
          "paramType": "record",
          "fields": {
            "tier": { "paramType": "string" },
            "weight": { "paramType": "integer" }
          },
          "required": ["tier", "weight"]
        }
      ],
      "outputType": { "paramType": "integer" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(payload, amount, meta) { let base = if payload.starts_with(\"ADMIN:\") { 40 } else if payload.len() > 128 { 25 } else { 10 }; let w = if meta.tier == \"high\" && meta.weight > 5 { 30 } else { 10 }; if amount > 1000 { base + w + 15 } else { base + w } }"
      }
    }
  }
}"#;

const B15_POLICY_UNSAT: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Evaluate", resource is Owl::Gateway)
when { Risk::Score(context.input.payload, context.input.amount, context.input.meta) >= 100 };
"#;

const B15_POLICY_SAT: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Evaluate", resource is Owl::Gateway)
when { Risk::Score(context.input.payload, context.input.amount, context.input.meta) >= 80 };
"#;

const B15_SCALAR_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "Score" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { amount: Long } },
    };
}
"#;

const B15_SCALAR_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Risk::Tier": {
      "argumentTypes": [{ "paramType": "integer" }],
      "outputType": { "paramType": "integer" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(x) { if x > 100 { 15 } else if x > 0 { 10 } else { 5 } }"
      }
    }
  }
}"#;

const B15_SCALAR_UNPINNED_POLICY: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Score", resource is Owl::Gateway)
when { Risk::Tier(context.input.amount) >= 20 };
"#;

const B15_SCALAR_PINNED_POLICY: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Score", resource is Owl::Gateway)
when { context.input.amount == 42 && Risk::Tier(context.input.amount) >= 20 };
"#;

const B16_OLD_POLICY: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
when { context.input.amount <= 1000 }
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (Owl::Action::"Transfer"::request{} && tp(t))
        )) == n && n <= 5
    )
};
"#;

const B16_NEW_POLICY: &str = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
when { context.input.amount <= 500 }
when temporal {
    formerly within 15m Owl::Action::"Ping"::notice{}
    && (exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (Owl::Action::"Transfer"::request{} && tp(t))
        )) == n && n <= 3
    ))
};
"#;

const B17_SCHEMA: &str = r#"
namespace Owl {
    entity Org;
    entity OU in [Org];
    entity Account in [OU];
    entity Agent in [Account] = { org: String, role: String };
    entity Resource = { owner: String, classification: String };
    type EnterpriseInput = { doc: String, amount: Long };
    type EnterpriseOutput = { ok: Bool };
    action "Read" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
    action "ExternalRead" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
    action "Cleanse" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
    action "Export" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
}
"#;

const B17_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Org::RiskScore": {
      "argumentTypes": [{ "paramType": "integer" }],
      "outputType": { "paramType": "integer" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(amount) { if amount > 10000 { 90 } else if amount > 1000 { 50 } else { 10 } }"
      }
    },
    "Org::LabelCheck": {
      "argumentTypes": [{ "paramType": "string" }],
      "outputType": { "paramType": "bool" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(doc) { doc.starts_with(\"PUB:\") || doc.starts_with(\"SAFE:\") }"
      }
    },
    "Org::DlpScan": {
      "argumentTypes": [{ "paramType": "string" }],
      "outputType": {
        "paramType": "record",
        "fields": { "score": { "paramType": "decimal" } },
        "required": ["score"]
      },
      "availableMethods": {
        "above": {
          "argumentTypes": [{ "paramType": "decimal" }],
          "outputType": { "paramType": "bool" }
        }
      },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(doc) { if type_of(doc) == \"()\" { return #{ score: parse_decimal(\"0.00\") }; } let s = if doc.contains(\"SECRET\") { parse_decimal(\"0.95\") } else { parse_decimal(\"0.05\") }; #{ score: s } }\nfn above(o, thr) { if type_of(thr) == \"()\" { return false; } o.score > thr }"
      }
    }
  }
}"#;

const B17_POLICY: &str = r#"
@id("read_internal")
permit(principal in Owl::Org::"acme", action == Owl::Action::"Read", resource is Owl::Resource)
when {
    principal.org == "acme"
    && resource.owner == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
};

@id("read_public")
permit(principal in Owl::Org::"acme", action == Owl::Action::"Read", resource == Owl::Resource::"public-kb")
when {
    principal.org == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
};

@id("read_ou_finance")
permit(principal in Owl::OU::"finance", action == Owl::Action::"Read", resource is Owl::Resource)
when {
    principal.org == "acme"
    && resource.owner == "acme"
    && resource.classification == "internal"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.10.0.0/16"))
};

@id("cleanse_ops")
permit(principal in Owl::Org::"acme", action == Owl::Action::"Cleanse", resource is Owl::Resource)
when {
    principal.org == "acme"
    && principal.role == "reviewer"
    && resource.owner == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
};

@id("export_low_risk")
permit(principal in Owl::Org::"acme", action == Owl::Action::"Export", resource is Owl::Resource)
when {
    principal.org == "acme"
    && resource.owner == "acme"
    && resource.classification == "public"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
}
when guardrails {
    Org::RiskScore(context.input.amount) <= 50
    && Org::LabelCheck(context.input.doc) == true
}
when temporal {
    !(Owl::Action::"ExternalRead"::notice{})
    since within 10m Owl::Action::"Cleanse"::notice{ input.doc: context.input.doc }
};

@id("export_senior_reviewed")
permit(principal in Owl::OU::"security", action == Owl::Action::"Export", resource is Owl::Resource)
when {
    principal.org == "acme"
    && principal.role == "lead"
    && resource.owner == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
    && context.input.amount <= 5000
}
when temporal {
    !(Owl::Action::"ExternalRead"::notice{})
    since within 10m Owl::Action::"Cleanse"::notice{ input.doc: context.input.doc }
};

@id("forbid_high_dlp")
forbid(principal is Owl::Agent, action == Owl::Action::"Export", resource is Owl::Resource)
when guardrails { Org::DlpScan(context.input.doc).above(decimal("0.80")) == true };

@id("forbid_restricted_export")
forbid(principal is Owl::Agent, action == Owl::Action::"Export", resource is Owl::Resource)
when { resource.classification == "restricted" };

@id("forbid_untrusted_vpc")
forbid(principal is Owl::Agent, action, resource is Owl::Resource)
when { context.vpc != "vpc-prod" };

@id("forbid_guest_role")
forbid(principal is Owl::Agent, action == Owl::Action::"Export", resource is Owl::Resource)
when { principal.role == "guest" };

@id("forbid_burst_export")
forbid(principal is Owl::Agent, action == Owl::Action::"Export", resource is Owl::Resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (Owl::Action::"Export"::request{} && tp(t))
        )) == n && n > 10
    )
};

@id("forbid_outside_cidr")
forbid(principal is Owl::Agent, action, resource is Owl::Resource)
when { !(context.sourceIp.isInRange(ip("10.0.0.0/8"))) };
"#;

fn b17_perimeter_config() -> PerimeterConfig {
    PerimeterConfig {
        identity: IdentityPerimeter {
            trusted_orgs: vec!["acme".into()],
            trusted_org_attr: Some("org".into()),
            delegation_actions: Vec::new(),
        },
        resource: ResourcePerimeter {
            trusted_owners: vec!["acme".into()],
            readonly_public_exemptions: vec![(
                r#"Owl::Action::"Read""#.into(),
                r#"Owl::Resource::"public-kb""#.into(),
            )],
        },
        network: NetworkPerimeter {
            expected_vpcs: vec!["vpc-prod".into()],
            expected_cidrs: vec!["10.0.0.0/8".into()],
            source_ip_attr: Some("sourceIp".into()),
            vpc_attr: Some("vpc".into()),
            trusted_providers: vec![
                "Org::RiskScore".into(),
                "Org::LabelCheck".into(),
                "Org::DlpScan".into(),
            ],
            block_all_providers: false,
        },
        flow: FlowPerimeter {
            untrusted_sources: vec![r#"Owl::Action::"ExternalRead"::notice"#.into()],
            sensitive_sinks: vec![r#"Owl::Action::"Export""#.into()],
            trusted_approvals: vec![r#"Owl::Action::"Cleanse"::notice"#.into()],
            critical_params: BTreeMap::from([(
                r#"Owl::Action::"Export""#.into(),
                vec!["context.input.doc".into()],
            )]),
            approval_lifetime_secs: Some(600),
        },
        expected_isolation_keys: vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]],
        quota_rules: Vec::new(),
        static_exemptions: Vec::new(),
    }
}

const B18_SCHEMA: &str = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "OpenSession" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Halt" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "LedgerEntry" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { delta: Long } },
    };
    action "Settle" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

fn b18_signed_ledger_policy(limit: i64) -> String {
    let neg = -limit;
    format!(
        r#"
permit(principal is Owl::Agent, action == Owl::Action::"Settle", resource is Owl::Gateway)
when temporal {{
    (!(Owl::Action::"Halt"::notice{{}}) since within 1h Owl::Action::"OpenSession"::notice{{}})
    && (exists (net: Long). (
        (sum delta for (delta: Long), (t: Timepoint). where (
            formerly within 1h (Owl::Action::"LedgerEntry"::notice{{ input.delta: delta }} && tp(t))
        )) == net && net >= {neg} && net <= {limit}
    ))
}};
"#
    )
}

fn build_forced_long_chain(
    horizon: u64,
    clock: ClockDiscipline,
) -> std::result::Result<(ClockMonitorProgram, usize), ClockMonitorReject> {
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

/// 模块 B1b：新增 11..18 八组内联基准包实测。
async fn bench_extended_suite_11_to_18() -> Vec<Value> {
    let cfg = bench_config();
    let mut rows = Vec::new();

    // 11_bapa_quorum_four_eyes (N = 25)
    {
        let sat_b = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b11_quorum_sat_policy(25),
            None,
            &cfg,
        )
        .expect("11 sat 编译成功");
        let unsat_b = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b11_quorum_unsat_policy(25),
            None,
            &cfg,
        )
        .expect("11 unsat 编译成功");
        let cert = classify_bundle(&sat_b, &cfg).expect("11 classify");
        let (sat_stats, sat_res) = bench_adaptive(|| check_always_denies(&sat_b, &cfg)).await;
        let (unsat_stats, unsat_res) = bench_adaptive(|| check_always_denies(&unsat_b, &cfg)).await;
        println!(
            "[B1b] 11_bapa_quorum_four_eyes: frag={}, sat {:.3} ms, unsat {:.3} ms",
            fragment_name(cert.fragment.as_ref()),
            sat_stats.median_ms,
            unsat_stats.median_ms
        );
        rows.push(json!({
            "id": "11_bapa_quorum_four_eyes",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "sat_quorum_25": with_stats(result_outcome_summary(&sat_res), &sat_stats),
            "unsat_contra_25": with_stats(result_outcome_summary(&unsat_res), &unsat_stats),
        }));
    }

    // 12_clock_monitor_session_mfa (8h + previous 60s)
    {
        let sat_b = compile_inline(
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b12_session_mfa_policy(28_800, false),
            None,
            &cfg,
        )
        .expect("12 sat 编译成功");
        let unsat_b = compile_inline(
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b12_session_mfa_policy(28_800, true),
            None,
            &cfg,
        )
        .expect("12 unsat 编译成功");
        let cert = classify_bundle(&sat_b, &cfg).expect("12 classify");
        let (sat_stats, sat_res) = bench_adaptive(|| check_always_denies(&sat_b, &cfg)).await;
        let (unsat_stats, unsat_res) = bench_adaptive(|| check_always_denies(&unsat_b, &cfg)).await;
        println!(
            "[B1b] 12_clock_monitor_session_mfa: frag={}, sat {:.3} ms, unsat {:.3} ms",
            fragment_name(cert.fragment.as_ref()),
            sat_stats.median_ms,
            unsat_stats.median_ms
        );
        rows.push(json!({
            "id": "12_clock_monitor_session_mfa",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "sat_8h": with_stats(result_outcome_summary(&sat_res), &sat_stats),
            "unsat_8h": with_stats(result_outcome_summary(&unsat_res), &unsat_stats),
        }));
    }

    // 13_clock_monitor_klru_cooldown (since within 4h + count_distinct(1h) >= 3)
    {
        let b = compile_inline(
            B13_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B13_KLRU_POLICY,
            None,
            &cfg,
        )
        .expect("13 编译成功");
        let cert = classify_bundle(&b, &cfg).expect("13 classify");
        let (stats, res) = bench_adaptive(|| check_always_denies(&b, &cfg)).await;
        println!(
            "[B1b] 13_clock_monitor_klru_cooldown: frag={}, median {:.3} ms",
            fragment_name(cert.fragment.as_ref()),
            stats.median_ms
        );
        rows.push(json!({
            "id": "13_clock_monitor_klru_cooldown",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "check_always_denies": with_stats(result_outcome_summary(&res), &stats),
        }));
    }

    // 14_convex_box_multi_sum_budget (6 categories, Delta = 10^6)
    {
        let schema = b14_convex_box_schema(6);
        let pol = b14_convex_box_policy(6, 1_000_000, 5_000_000);
        let b =
            compile_inline(&schema, UNPINNED_NOTICE_EVENTS, &pol, None, &cfg).expect("14 编译成功");
        let cert = classify_bundle(&b, &cfg).expect("14 classify");
        let (stats, res) = bench_adaptive(|| check_always_denies(&b, &cfg)).await;
        println!(
            "[B1b] 14_convex_box_multi_sum_budget: cert={}, full_slots_j={:?}, median {:.3} ms",
            bound_cert_name(cert.bound_certificate.as_ref()),
            cert.slot_schedule.as_ref().map(|s| s.full_slots_j),
            stats.median_ms
        );
        rows.push(json!({
            "id": "14_convex_box_multi_sum_budget",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "slot_schedule": cert.slot_schedule,
            "check_always_denies": with_stats(result_outcome_summary(&res), &stats),
        }));
    }

    // 15_pure_rhai_risk_scorer (record + i64 arith + .starts_with + .len)
    {
        let unsat_b = compile_inline(
            B15_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B15_POLICY_UNSAT,
            Some(B15_PROVIDERS_JSON),
            &cfg,
        )
        .expect("15 unsat 编译成功");
        let sat_b = compile_inline(
            B15_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B15_POLICY_SAT,
            Some(B15_PROVIDERS_JSON),
            &cfg,
        )
        .expect("15 sat 编译成功");
        let spelling = detect_policy_spelling_sensitivity(&unsat_b);
        let (u_stats, u_res) = bench_adaptive(|| check_always_denies(&unsat_b, &cfg)).await;
        let (s_stats, s_res) = bench_adaptive(|| check_always_denies(&sat_b, &cfg)).await;
        println!(
            "[B1b] 15_pure_rhai_risk_scorer: unsat {:.3} ms, sat {:.3} ms",
            u_stats.median_ms, s_stats.median_ms
        );
        rows.push(json!({
            "id": "15_pure_rhai_risk_scorer",
            "spelling_sensitive": spelling,
            "unsat_ge_100": with_stats(result_outcome_summary(&u_res), &u_stats),
            "sat_ge_80": with_stats(result_outcome_summary(&s_res), &s_stats),
        }));
    }

    // 16_live_update_threshold_tightening (LiveUpdate { switch_at: 3 })
    {
        let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Transfer".into(), true)];
        let schema = synth_actions_schema(&actions);
        let old_b = compile_inline(&schema, SYNTH_EVENTS, B16_OLD_POLICY, None, &cfg)
            .expect("16 old 编译成功");
        let new_b = compile_inline(&schema, SYNTH_EVENTS, B16_NEW_POLICY, None, &cfg)
            .expect("16 new 编译成功");
        let sched = DeploymentSchedule::LiveUpdate { switch_at: 3 };
        let (imp_stats, imp_res) =
            bench_adaptive(|| check_implies(&new_b, &old_b, sched, &cfg)).await;
        let (rev_stats, rev_res) =
            bench_adaptive(|| check_implies(&old_b, &new_b, sched, &cfg)).await;
        let (disj_stats, disj_res) =
            bench_adaptive(|| check_disjoint(&new_b, &old_b, sched, &cfg)).await;
        let fmt_cmp = |r: &dogwood_symcc::Result<dogwood_symcc::ComparisonReport>| match r {
            Ok(rep) => json!({
                "passed": rep.passed,
                "inconclusive": rep.inconclusive,
                "all_proved_allowing_bounded": rep.all_proved_allowing_bounded(),
                "env_outcomes": rep.env_outcomes.iter().map(|e| json!({
                    "env": e.env.to_string(),
                    "outcome": outcome_summary(&e.outcome),
                })).collect::<Vec<_>>(),
            }),
            Err(e) => json!({ "error": e.to_string() }),
        };
        println!(
            "[B1b] 16_live_update_threshold_tightening: tighten {:.3} ms, loosen {:.3} ms, disjoint {:.3} ms",
            imp_stats.median_ms, rev_stats.median_ms, disj_stats.median_ms
        );
        rows.push(json!({
            "id": "16_live_update_threshold_tightening",
            "schedule": "live-update(switch_at=3)",
            "tighten_new_implies_old": with_stats(fmt_cmp(&imp_res), &imp_stats),
            "loosen_old_implies_new": with_stats(fmt_cmp(&rev_res), &rev_stats),
            "disjoint_pre_and_post_switch": with_stats(fmt_cmp(&disj_res), &disj_stats),
        }));
    }

    // 17_enterprise_data_perimeter_suite (org hierarchy + CIDR + 3 Rhai providers + perimeter + defects + SA + ceiling)
    {
        let b = compile_inline(
            B17_SCHEMA,
            ENTERPRISE_EVENTS,
            B17_POLICY,
            Some(B17_PROVIDERS_JSON),
            &cfg,
        )
        .expect("17 编译成功");
        let perim = b17_perimeter_config();
        let budget = AccessSummaryBudget {
            max_dims: 6,
            max_queries: 64,
            ..AccessSummaryBudget::default()
        };
        let (p_stats, p_res) = bench_adaptive(|| check_data_perimeter(&b, &perim, &cfg)).await;
        let (d_stats, d_res) =
            bench_adaptive(|| run_static_defect_checks(&b, Some(&perim), &cfg)).await;
        let (sa_stats, sa_res) = bench_adaptive(|| summarize_all_tiers(&b, &budget, &cfg)).await;

        let sa_json = match &sa_res {
            Ok(all) => {
                let zero_cubes: usize = all
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::Zero)
                    .map(|r| r.cubes.len())
                    .sum();
                let cond_list: Vec<AccessSummaryResult> = all
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::Cond)
                    .cloned()
                    .collect();
                let may_list: Vec<AccessSummaryResult> = all
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::May)
                    .cloned()
                    .collect();
                // 严禁对 SigmaKind::Zero 导出红线；仅从 Cond / May 导出。
                let cond_unbounded = cond_list.iter().all(|r| {
                    r.proof_scope
                        .as_ref()
                        .is_some_and(ProofScope::is_unbounded_global_proof)
                });
                let may_unbounded = may_list.iter().all(|r| {
                    r.proof_scope
                        .as_ref()
                        .is_some_and(ProofScope::is_unbounded_global_proof)
                });
                let cond_ceil = export_static_projection_ceiling(&cond_list);
                let may_ceil = export_ceiling(&may_list);
                json!({
                    "zero_cubes": zero_cubes,
                    "cond_cubes": cond_list.iter().map(|r| r.cubes.len()).sum::<usize>(),
                    "may_cubes": may_list.iter().map(|r| r.cubes.len()).sum::<usize>(),
                    "may_queries_used": may_list.iter().map(|r| r.queries_used).sum::<usize>(),
                    "total_queries_used": all.iter().map(|r| r.queries_used).sum::<usize>(),
                    "truncated": all.iter().any(|r| r.truncated),
                    "cond_unbounded": cond_unbounded,
                    "may_unbounded": may_unbounded,
                    "cond_ceiling_bytes": cond_ceil.as_ref().ok().map(String::len),
                    "cond_ceiling_status": if cond_ceil.is_ok() { "ok" } else { "rejected" },
                    "may_ceiling_bytes": may_ceil.as_ref().ok().map(String::len),
                    "may_ceiling_status": if may_ceil.is_ok() { "ok" } else { "rejected" },
                })
            }
            Err(e) => json!({ "error": e.to_string() }),
        };
        let p_json = match &p_res {
            Ok(pr) => json!({
                "clean": pr.clean,
                "violation_count": pr.violations.len(),
            }),
            Err(e) => json!({ "error": e.to_string() }),
        };
        let d_json = match &d_res {
            Ok(findings) => json!({
                "defect_count": findings.len(),
                "kinds": findings.iter().map(|f| f.kind.to_string()).collect::<Vec<_>>(),
            }),
            Err(e) => json!({ "error": e.to_string() }),
        };
        println!(
            "[B1b] 17_enterprise_data_perimeter_suite: perim {:.3} ms, defects {:.3} ms, sa {:.3} ms",
            p_stats.median_ms, d_stats.median_ms, sa_stats.median_ms
        );
        rows.push(json!({
            "id": "17_enterprise_data_perimeter_suite",
            "rule_count": 12,
            "provider_count": 3,
            "perimeter": with_stats(p_json, &p_stats),
            "defects": with_stats(d_json, &d_stats),
            "sa_and_ceiling": with_stats(sa_json, &sa_stats),
        }));
    }

    // 18_signed_ledger_net_exposure (signed sum + since -> honest Tier3BoundedK boundary case)
    {
        let k4_cfg = AnalysisConfig {
            max_history_k: 4,
            ..bench_config()
        };
        let tight_b = compile_inline(
            B18_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b18_signed_ledger_policy(5_000),
            None,
            &k4_cfg,
        )
        .expect("18 tight 编译成功");
        let loose_b = compile_inline(
            B18_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b18_signed_ledger_policy(10_000),
            None,
            &k4_cfg,
        )
        .expect("18 loose 编译成功");
        let cert = classify_bundle(&tight_b, &k4_cfg).expect("18 classify");
        assert_eq!(
            cert.tier,
            TierLevel::Tier3BoundedK(4),
            "18 有符号 sum + since 须诚实回退至 Tier3BoundedK(4)"
        );
        let (sat_stats, sat_res) = bench_adaptive(|| check_always_denies(&tight_b, &k4_cfg)).await;
        let (imp_stats, imp_res) = bench_adaptive(|| {
            check_implies(&tight_b, &loose_b, DeploymentSchedule::ColdStart, &k4_cfg)
        })
        .await;
        let imp_json = match &imp_res {
            Ok(rep) => json!({
                "passed": rep.passed,
                "inconclusive": rep.inconclusive,
                "all_proved_allowing_bounded": rep.all_proved_allowing_bounded(),
            }),
            Err(e) => json!({ "error": e.to_string() }),
        };
        println!(
            "[B1b] 18_signed_ledger_net_exposure: tier={:?}, sat {:.3} ms, imp {:.3} ms",
            cert.tier, sat_stats.median_ms, imp_stats.median_ms
        );
        rows.push(json!({
            "id": "18_signed_ledger_net_exposure",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "parikh_auto_routed": false,
            "check_always_denies": with_stats(result_outcome_summary(&sat_res), &sat_stats),
            "implies_tight_to_loose_k4": with_stats(imp_json, &imp_stats),
        }));
    }

    rows
}

// ---------------------------------------------------------------------------
// 模块 B3：A1..A9 九维消融实验（严格使用真实 Tier2Config / MonitorSearchConfig 字段）
// ---------------------------------------------------------------------------

async fn bench_ablations_a1_to_a9() -> Value {
    let base = bench_config();

    // A1: 强制 Tier-3 BMC (K=8, 16) vs 全栈 Tier 0-3 路由
    let mut a1_rows = Vec::new();
    let a1_cases: Vec<(&str, &str, &str, String)> = vec![
        (
            "11_bapa_quorum_unsat_25",
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            b11_quorum_unsat_policy(25),
        ),
        (
            "12_clock_monitor_mfa_unsat_8h",
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            b12_session_mfa_policy(28_800, true),
        ),
        (
            "13_clock_monitor_klru_cooldown",
            B13_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B13_KLRU_POLICY.to_string(),
        ),
    ];
    for (name, schema, evs, pol) in &a1_cases {
        let full_b = compile_inline(schema, evs, pol, None, &base).expect("A1 full 编译");
        let (full_s, full_r) = bench_adaptive(|| check_always_denies(&full_b, &base)).await;
        let mut bmc_entries = Vec::new();
        for k in [8usize, 16] {
            let bmc_cfg = AnalysisConfig {
                max_history_k: k,
                tier2: Tier2Config {
                    enable_bapa_distinct: false,
                    enable_clock_monitor: false,
                    mem0_complete_k_cap: 0,
                    ..Tier2Config::default()
                },
                ..bench_config()
            };
            let bmc_b = compile_inline(schema, evs, pol, None, &bmc_cfg).expect("A1 bmc 编译");
            let (bs, br) = bench_adaptive(|| check_always_denies(&bmc_b, &bmc_cfg)).await;
            bmc_entries.push(with_stats(
                json!({ "k": k, "outcome": result_outcome_summary(&br) }),
                &bs,
            ));
        }
        println!("[A1] {name}: full {:.3} ms", full_s.median_ms);
        a1_rows.push(json!({
            "case": name,
            "full_stack": with_stats(result_outcome_summary(&full_r), &full_s),
            "forced_tier3_bmc": bmc_entries,
        }));
    }

    // A2: SA 持久会话复用 + core-guided refine 对照（使用真实 AccessSummaryBudget 字段）
    let mut a2_rows = Vec::new();
    let d10_dir = fixtures_dir().join("10_phase4_defects_and_sa/10d_multi_tier_access_summary");
    let d10_bundle =
        compile_bundle(&d10_dir, &d10_dir.join("policies.dw"), None, &base).expect("10d 编译成功");
    let b17_bundle = compile_inline(
        B17_SCHEMA,
        ENTERPRISE_EVENTS,
        B17_POLICY,
        Some(B17_PROVIDERS_JSON),
        &base,
    )
    .expect("17 编译成功");
    for (name, bundle, max_q) in [
        ("10d_multi_tier", &d10_bundle, 128usize),
        ("17_enterprise", &b17_bundle, 64),
    ] {
        let bud_unguided = AccessSummaryBudget {
            max_dims: 6,
            max_queries: max_q,
            enable_core_guided_refine: false,
            enable_zero_query_may_projection: false,
            ..AccessSummaryBudget::default()
        };
        let bud_guided = AccessSummaryBudget {
            enable_core_guided_refine: true,
            ..bud_unguided.clone()
        };
        let bud_full = AccessSummaryBudget {
            enable_zero_query_may_projection: true,
            ..bud_guided.clone()
        };
        let (s_indep, r_indep) = bench_adaptive(|| async {
            let z = summarize_access(bundle, SigmaKind::Zero, &bud_unguided, &base).await?;
            let m = summarize_access(bundle, SigmaKind::May, &bud_unguided, &base).await?;
            let c = summarize_access(bundle, SigmaKind::Cond, &bud_unguided, &base).await?;
            let q: usize = z.iter().chain(&m).chain(&c).map(|r| r.queries_used).sum();
            Ok::<usize, dogwood_symcc::Error>(q)
        })
        .await;
        let (s_guided, r_guided) =
            bench_adaptive(|| summarize_all_tiers(bundle, &bud_guided, &base)).await;
        let (s_full, r_full) =
            bench_adaptive(|| summarize_all_tiers(bundle, &bud_full, &base)).await;
        println!(
            "[A2] {name}: separate_unguided {:.3} ms, shared_guided {:.3} ms, shared_guided_proj {:.3} ms",
            s_indep.median_ms, s_guided.median_ms, s_full.median_ms
        );
        a2_rows.push(json!({
            "case": name,
            "separate_unguided": with_stats(
                json!({ "queries_used_total": r_indep.ok() }),
                &s_indep,
            ),
            "shared_core_guided": with_stats(
                json!({ "queries_used_total": r_guided.ok().map(|v| v.iter().map(|r| r.queries_used).sum::<usize>()) }),
                &s_guided,
            ),
            "shared_core_guided_plus_proj": with_stats(
                json!({ "queries_used_total": r_full.ok().map(|v| v.iter().map(|r| r.queries_used).sum::<usize>()) }),
                &s_full,
            ),
        }));
    }

    // A3: lazy_slot_widening: false vs true
    let mut a3_rows = Vec::new();
    let f09a_dir = fixtures_dir().join("09_full_operator_matrix/09a_sum_quota_guard");
    let b14_schema_2 = b14_convex_box_schema(2);
    let b14_pol_2 = b14_convex_box_policy(2, 1_000_000, 5_000_000);
    let b14_schema_6 = b14_convex_box_schema(6);
    let b14_pol_6 = b14_convex_box_policy(6, 1_000_000, 5_000_000);
    for (name, bundle_opt) in [
        (
            "09a_sum_quota_guard",
            compile_bundle(&f09a_dir, &f09a_dir.join("policies.dw"), None, &base).expect("09a"),
        ),
        (
            "14_convex_box_2cat",
            compile_inline(
                &b14_schema_2,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_2,
                None,
                &base,
            )
            .expect("14_2"),
        ),
        (
            "14_convex_box_6cat",
            compile_inline(
                &b14_schema_6,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_6,
                None,
                &base,
            )
            .expect("14_6"),
        ),
    ] {
        let mut eager_cfg = bench_config();
        eager_cfg.tier2.lazy_slot_widening = false;
        let mut lazy_cfg = bench_config();
        lazy_cfg.tier2.lazy_slot_widening = true;
        let eager_cert = classify_bundle(&bundle_opt, &eager_cfg).expect("A3 eager cert");
        let lazy_cert = classify_bundle(&bundle_opt, &lazy_cfg).expect("A3 lazy cert");
        let (se, re) = bench_adaptive(|| check_always_denies(&bundle_opt, &eager_cfg)).await;
        let (sl, rl) = bench_adaptive(|| check_always_denies(&bundle_opt, &lazy_cfg)).await;
        println!(
            "[A3] {name}: eager {:.3} ms, lazy {:.3} ms",
            se.median_ms, sl.median_ms
        );
        a3_rows.push(json!({
            "case": name,
            "eager_false": with_stats(
                json!({
                    "stages": eager_cert.slot_schedule.as_ref().map(|s| &s.stages),
                    "full_slots_j": eager_cert.slot_schedule.as_ref().map(|s| s.full_slots_j),
                    "outcome": result_outcome_summary(&re),
                }),
                &se,
            ),
            "lazy_true": with_stats(
                json!({
                    "stages": lazy_cert.slot_schedule.as_ref().map(|s| &s.stages),
                    "full_slots_j": lazy_cert.slot_schedule.as_ref().map(|s| s.full_slots_j),
                    "outcome": result_outcome_summary(&rl),
                }),
                &sl,
            ),
        }));
    }

    // A4: enable_convex_box_bound: false (IntegerCone) vs true (ConvexBox)
    let mut a4_rows = Vec::new();
    for (name, bundle) in [
        (
            "09a_sum_quota_guard",
            compile_bundle(&f09a_dir, &f09a_dir.join("policies.dw"), None, &base).expect("09a"),
        ),
        (
            "14_convex_box_2cat",
            compile_inline(
                &b14_schema_2,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_2,
                None,
                &base,
            )
            .expect("14_2"),
        ),
        (
            "14_convex_box_6cat",
            compile_inline(
                &b14_schema_6,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_6,
                None,
                &base,
            )
            .expect("14_6"),
        ),
    ] {
        let mut cone_cfg = bench_config();
        cone_cfg.tier2.enable_convex_box_bound = false;
        let mut box_cfg = bench_config();
        box_cfg.tier2.enable_convex_box_bound = true;
        let cone_cert = classify_bundle(&bundle, &cone_cfg).expect("A4 cone cert");
        let box_cert = classify_bundle(&bundle, &box_cfg).expect("A4 box cert");
        let j_cone = cone_cert.slot_schedule.as_ref().map(|s| s.full_slots_j);
        let j_box = box_cert.slot_schedule.as_ref().map(|s| s.full_slots_j);
        let (sc, rc) = bench_adaptive(|| check_always_denies(&bundle, &cone_cfg)).await;
        let (sb, rb) = bench_adaptive(|| check_always_denies(&bundle, &box_cfg)).await;
        let ratio = match (j_cone, j_box) {
            (Some(c), Some(b)) if b > 0 => Some(round3(c as f64 / b as f64)),
            _ => None,
        };
        println!(
            "[A4] {name}: J_cone={j_cone:?} ({:.3} ms) vs J_box={j_box:?} ({:.3} ms), ratio={ratio:?}",
            sc.median_ms, sb.median_ms
        );
        a4_rows.push(json!({
            "case": name,
            "slot_compression_ratio": ratio,
            "integer_cone_false": with_stats(
                json!({
                    "certificate": cone_cert.bound_certificate,
                    "full_slots_j": j_cone,
                    "dimension_d": cone_cert.slot_schedule.as_ref().map(|s| s.dimension_d),
                    "delta_bound": cone_cert.slot_schedule.as_ref().map(|s| s.delta_bound),
                    "outcome": result_outcome_summary(&rc),
                }),
                &sc,
            ),
            "convex_box_true": with_stats(
                json!({
                    "certificate": box_cert.bound_certificate,
                    "full_slots_j": j_box,
                    "dimension_d": box_cert.slot_schedule.as_ref().map(|s| s.dimension_d),
                    "delta_bound": box_cert.slot_schedule.as_ref().map(|s| s.delta_bound),
                    "outcome": result_outcome_summary(&rb),
                }),
                &sb,
            ),
        }));
    }

    // A5: SmallTraceMem0 mem0_complete_k_cap: 0 vs 12 vs 64 (default)
    let mut a5_rows = Vec::new();
    let mem0_schema = r#"
namespace Owl {
    entity Gateway;
    entity Agent;
    action "Approve" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Revoke" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Transfer" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
}
"#;
    let mem0_pol = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
when temporal {
    !(Owl::Action::"Revoke"::notice{ input.user: context.input.user })
    since within 24h
    Owl::Action::"Approve"::notice{ input.user: context.input.user }
};
"#;
    let mem0_unsat_pol = r#"
permit(principal is Owl::Agent, action == Owl::Action::"Transfer", resource is Owl::Gateway)
when temporal {
    (!(Owl::Action::"Revoke"::notice{ input.user: context.input.user })
        since within 24h
        Owl::Action::"Approve"::notice{ input.user: context.input.user })
    && !(formerly within 24h Owl::Action::"Approve"::notice{ input.user: context.input.user })
};
"#;
    for (name, pol) in [
        ("mem0_approval_sat", mem0_pol),
        ("mem0_approval_unsat", mem0_unsat_pol),
    ] {
        let mut caps = Vec::new();
        for cap in [0usize, 12, 64] {
            let mut mcfg = bench_config();
            mcfg.tier2.mem0_complete_k_cap = cap;
            let b = compile_inline(mem0_schema, UNPINNED_NOTICE_EVENTS, pol, None, &mcfg)
                .expect("A5 编译");
            let cert = classify_bundle(&b, &mcfg).expect("A5 classify");
            let (st, res) = bench_adaptive(|| check_always_denies(&b, &mcfg)).await;
            caps.push(with_stats(
                json!({
                    "mem0_complete_k_cap": cap,
                    "tier": cert.tier,
                    "fragment": fragment_name(cert.fragment.as_ref()),
                    "bound_certificate": cert.bound_certificate,
                    "outcome": result_outcome_summary(&res),
                }),
                &st,
            ));
        }
        println!("[A5] {name} done");
        a5_rows.push(json!({ "case": name, "caps": caps }));
    }

    // A6: ClockMonitor 窗口尺度扫描 W ∈ {10, 100, 1000, 10000, 86400} + enable_loop_acceleration 开关
    let mut a6_rows = Vec::new();
    for w in [10u64, 100, 1_000, 10_000, 86_400] {
        let (prog, target) =
            build_forced_long_chain(w, ClockDiscipline::Nondecreasing).expect("A6 monitor build");
        let cfg_on = MonitorSearchConfig {
            max_zones: 20_000,
            enable_loop_acceleration: true,
            verify_unsat_invariant: true,
        };
        let cfg_off = MonitorSearchConfig {
            max_zones: 20_000,
            enable_loop_acceleration: false,
            verify_unsat_invariant: true,
        };
        let (s_on, r_on) = bench_adaptive(|| async {
            check_monitor_target(
                &prog,
                &prog.alphabet,
                &TargetEvalMode::CustomNode(target),
                &cfg_on,
            )
        })
        .await;
        let (s_off, r_off) = bench_adaptive(|| async {
            check_monitor_target(
                &prog,
                &prog.alphabet,
                &TargetEvalMode::CustomNode(target),
                &cfg_off,
            )
        })
        .await;
        let fmt_mon = |r: &MonitorSearchResult| match r {
            MonitorSearchResult::Reachable {
                total_events,
                macro_used,
                explored_zones,
                ..
            } => json!({
                "status": "reachable",
                "total_events": total_events.to_string(),
                "macro_used": macro_used,
                "explored_zones": explored_zones,
            }),
            MonitorSearchResult::Unreachable {
                explored_states,
                explored_zones,
                inductive_verified,
            } => json!({
                "status": "unreachable",
                "explored_states": explored_states,
                "explored_zones": explored_zones,
                "inductive_verified": inductive_verified,
            }),
            MonitorSearchResult::ResourceCapped {
                reason,
                explored_zones,
            } => json!({
                "status": "resource-capped",
                "reason": reason,
                "explored_zones": explored_zones,
            }),
        };

        let mfa_b = compile_inline(
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b12_session_mfa_policy(w, true),
            None,
            &base,
        )
        .expect("A6 e2e mfa 编译");
        let (s_e2e, r_e2e) = bench_adaptive(|| check_always_denies(&mfa_b, &base)).await;
        println!(
            "[A6] W={w}s: accel_on {:.3} ms, accel_off {:.3} ms, e2e_mfa_unsat {:.3} ms",
            s_on.median_ms, s_off.median_ms, s_e2e.median_ms
        );
        a6_rows.push(json!({
            "window_secs": w,
            "monitor_accel_on": with_stats(fmt_mon(&r_on), &s_on),
            "monitor_accel_off": with_stats(fmt_mon(&r_off), &s_off),
            "e2e_12_mfa_unsat": with_stats(result_outcome_summary(&r_e2e), &s_e2e),
        }));
    }

    // A7: 零查询投影 Sigma_cond -> Sigma_may vs 直接求解 SigmaKind::May
    let mut a7_rows = Vec::new();
    let f01_dir = fixtures_dir().join("01_zero_history_cold_start");
    let f01_bundle =
        compile_bundle(&f01_dir, &f01_dir.join("policies.dw"), None, &base).expect("01");
    for (name, bundle, max_q) in [
        ("01_zero_history_cold_start", &f01_bundle, 128usize),
        ("10d_multi_tier_access_summary", &d10_bundle, 128),
        ("17_enterprise_data_perimeter_suite", &b17_bundle, 64),
    ] {
        let bud_proj = AccessSummaryBudget {
            max_dims: 6,
            max_queries: max_q,
            enable_zero_query_may_projection: true,
            ..AccessSummaryBudget::default()
        };
        let bud_direct = AccessSummaryBudget {
            enable_zero_query_may_projection: false,
            ..bud_proj.clone()
        };
        let (sp, rp) = bench_adaptive(|| summarize_all_tiers(bundle, &bud_proj, &base)).await;
        let (sd, rd) =
            bench_adaptive(|| summarize_access(bundle, SigmaKind::May, &bud_direct, &base)).await;
        let detail = match (&rp, &rd) {
            (Ok(all), Ok(direct)) => {
                let proj_may: Vec<&AccessSummaryResult> = all
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::May)
                    .collect();
                let proj_q: usize = proj_may.iter().map(|r| r.queries_used).sum();
                let direct_q: usize = direct.iter().map(|r| r.queries_used).sum();
                let sets_eq = direct.iter().all(|d| {
                    proj_may.iter().find(|p| p.env == d.env).is_some_and(|p| {
                        canonical_static_cube_set(p) == canonical_static_cube_set(d)
                    })
                });
                json!({
                    "projected_may_queries": proj_q,
                    "direct_may_queries": direct_q,
                    "projected_may_cubes": proj_may.iter().map(|r| r.cubes.len()).sum::<usize>(),
                    "direct_may_cubes": direct.iter().map(|r| r.cubes.len()).sum::<usize>(),
                    "cube_sets_equal": sets_eq,
                    "all_tiers_total_queries": all.iter().map(|r| r.queries_used).sum::<usize>(),
                })
            }
            _ => json!({ "error": "summarize failed" }),
        };
        println!(
            "[A7] {name}: all_with_proj {:.3} ms, direct_may {:.3} ms",
            sp.median_ms, sd.median_ms
        );
        a7_rows.push(json!({
            "case": name,
            "comparison": detail,
            "all_tiers_zero_query_proj_stats": sp.to_json(),
            "direct_sigma_may_stats": sd.to_json(),
        }));
    }

    // A8: compile_pure_rhai: true vs (false, cegar=4) vs (false, cegar=0)
    let mut a8_rows = Vec::new();
    let a8_cases = [
        (
            "15_record_risk_scorer_unsat",
            B15_SCHEMA,
            B15_POLICY_UNSAT,
            B15_PROVIDERS_JSON,
        ),
        (
            "15_scalar_unpinned_unsat",
            B15_SCALAR_SCHEMA,
            B15_SCALAR_UNPINNED_POLICY,
            B15_SCALAR_PROVIDERS_JSON,
        ),
        (
            "15_scalar_pinned_42_unsat",
            B15_SCALAR_SCHEMA,
            B15_SCALAR_PINNED_POLICY,
            B15_SCALAR_PROVIDERS_JSON,
        ),
    ];
    for (name, schema, pol, prov) in a8_cases {
        let modes = [
            ("pure_compiled_smt", true, 4usize),
            ("point_refined_cegar_4", false, 4),
            ("uninterpreted_congruence_0", false, 0),
        ];
        let mut results = Vec::new();
        for (label, compile_pure, rounds) in modes {
            let mut rcfg = bench_config();
            rcfg.tier2.compile_pure_rhai = compile_pure;
            rcfg.tier2.provider_cegar_max_rounds = rounds;
            let b = compile_inline(schema, UNPINNED_NOTICE_EVENTS, pol, Some(prov), &rcfg)
                .expect("A8 编译");
            let (st, res) = bench_adaptive(|| check_always_denies(&b, &rcfg)).await;
            results.push(with_stats(
                json!({
                    "mode": label,
                    "compile_pure_rhai": compile_pure,
                    "provider_cegar_max_rounds": rounds,
                    "outcome": result_outcome_summary(&res),
                }),
                &st,
            ));
        }
        println!("[A8] {name} done");
        a8_rows.push(json!({ "case": name, "modes": results }));
    }

    // A9: BapaDistinct 阈值扫描 N ∈ {2, 5, 10, 25, 50, 100} vs enable_bapa_distinct: false
    let mut a9_rows = Vec::new();
    for n in [2u64, 5, 10, 25, 50, 100] {
        let mut on_cfg = bench_config();
        on_cfg.tier2.enable_bapa_distinct = true;
        let mut off_cfg = bench_config();
        off_cfg.tier2.enable_bapa_distinct = false;
        let pol_sat = b11_quorum_sat_policy(n);
        let pol_unsat = b11_quorum_unsat_policy(n);
        let b_sat_on = compile_inline(B11_SCHEMA, UNPINNED_NOTICE_EVENTS, &pol_sat, None, &on_cfg)
            .expect("A9");
        let b_unsat_on = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &pol_unsat,
            None,
            &on_cfg,
        )
        .expect("A9");
        let b_unsat_off = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &pol_unsat,
            None,
            &off_cfg,
        )
        .expect("A9");
        let (ss_on, rs_on) = bench_adaptive(|| check_always_denies(&b_sat_on, &on_cfg)).await;
        let (su_on, ru_on) = bench_adaptive(|| check_always_denies(&b_unsat_on, &on_cfg)).await;
        let (su_off, ru_off) = bench_adaptive(|| check_always_denies(&b_unsat_off, &off_cfg)).await;
        println!(
            "[A9] N={n}: bapa_sat {:.3} ms, bapa_unsat {:.3} ms, bapa_off_unsat {:.3} ms",
            ss_on.median_ms, su_on.median_ms, su_off.median_ms
        );
        a9_rows.push(json!({
            "threshold_n": n,
            "bapa_enabled_sat": with_stats(result_outcome_summary(&rs_on), &ss_on),
            "bapa_enabled_unsat": with_stats(result_outcome_summary(&ru_on), &su_on),
            "bapa_disabled_unsat": with_stats(result_outcome_summary(&ru_off), &su_off),
        }));
    }

    json!({
        "a1_bmc_vs_full_stack": a1_rows,
        "a2_session_and_core_guided_sa": a2_rows,
        "a3_lazy_slot_widening": a3_rows,
        "a4_convex_box_vs_integer_cone": a4_rows,
        "a5_mem0_complete_k_cap": a5_rows,
        "a6_clock_monitor_window_scale": a6_rows,
        "a7_zero_query_may_projection": a7_rows,
        "a8_pure_rhai_vs_cegar_vs_euf": a8_rows,
        "a9_bapa_distinct_threshold_sweep": a9_rows,
    })
}

// ---------------------------------------------------------------------------
// 模块 B2：合成策略构造（Curve 1/2/3/4/5 既有扩展曲线）
// ---------------------------------------------------------------------------

const SYNTH_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource:  resourceType(A),
    requestId:       String,
}

event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource:  resourceType(A),
    requestId:       String,
}
"#;

fn synth_actions_schema(actions: &[(String, bool)]) -> String {
    let mut s = String::from(
        "namespace Owl {\n  type SystemContext = { now: datetime };\n  \
         type UserInput = { user: String };\n  \
         type AmountInput = { user: String, amount: Long };\n  \
         type EmptyOutput = {  };\n  entity Gateway;\n  entity Agent = { id: String };\n",
    );
    for (name, has_amount) in actions {
        let input = if *has_amount {
            "AmountInput"
        } else {
            "UserInput"
        };
        s.push_str(&format!(
            "  action \"{name}\" appliesTo {{ principal: [Agent], resource: [Gateway], \
             context: {{ input: {input}, output?: EmptyOutput, system: SystemContext }} }};\n"
        ));
    }
    s.push_str("}\n");
    s
}

fn write_synth_case(name: &str, actions: &[(String, bool)], files: &[(&str, String)]) -> PathBuf {
    let dir = scratch_dir().join(name);
    fs::create_dir_all(&dir).expect("创建合成夹具目录");
    fs::write(
        dir.join("actions.cedarschema"),
        synth_actions_schema(actions),
    )
    .expect("写 action schema");
    fs::write(dir.join("events.dwschema"), SYNTH_EVENTS).expect("写 event schema");
    for (file, content) in files {
        fs::write(dir.join(file), content).expect("写合成策略");
    }
    dir
}

/// Curve 1：w 条 permit 规则对同一事件体 `Ping::notice` 各取一个不同时间窗。
fn curve1_policy(w: usize) -> String {
    let mut s = String::new();
    for k in 0..w {
        let limit = 100 * k;
        let window = 2 * k + 1;
        s.push_str(&format!(
            "permit (\n    principal,\n    action == Owl::Action::\"Call\",\n    resource\n)\nwhen {{ context.input.amount >= {limit} }}\nwhen temporal {{\n    formerly within {window}m Owl::Action::\"Ping\"::notice{{ input.user: context.input.user }}\n}};\n"
        ));
    }
    s
}

/// Curve 2：09c 型历史计数门限（Ping 为 history-only notice，当前 Archive 不计入）。
fn curve2_policy(threshold: u64) -> String {
    format!(
        "permit (\n    principal,\n    action == Owl::Action::\"Archive\",\n    resource\n)\nwhen temporal {{\n    exists (n: Long). (\n        (count for (t: Timepoint). where (\n            formerly within 24h (Owl::Action::\"Ping\"::notice{{ input.user: context.input.user }} && tp(t))\n        )) == n && n >= {threshold}\n    )\n}};\n"
    )
}

/// Curve 1 — Tier-1 多时间窗扩展：W ∈ {1,2,4,8,12}。
async fn bench_curve1() -> Vec<Value> {
    let actions: Vec<(String, bool)> = vec![("Call".into(), true), ("Ping".into(), false)];
    let cfg = bench_config();
    let mut rows = Vec::new();
    for w in [1usize, 2, 4, 8, 12] {
        let dir = write_synth_case(
            &format!("curve1_w{w}"),
            &actions,
            &[("policies.dw", curve1_policy(w))],
        );
        let policy = dir.join("policies.dw");
        let bundle = compile_bundle(&dir, &policy, None, &cfg).expect("curve1 策略编译成功");
        let (ne_stats, ne_result) = bench(|| check_never_errors(&bundle, &cfg)).await;
        let ne_outcome = ne_result.expect("check_never_errors 执行成功");
        let never_errors = with_stats(
            json!({ "outcome": outcome_summary(&ne_outcome) }),
            &ne_stats,
        );
        let mut argv = base_argv(&dir, None);
        argv.extend([
            "analyze".into(),
            "--policy".into(),
            policy.to_string_lossy().into_owned(),
        ]);
        let (a_stats, a_result) = bench_adaptive(|| run_cli(&argv)).await;
        let (code, out) = a_result.expect("curve1 analyze 执行成功");
        let analyze = with_stats(analyze_metrics(code, &out), &a_stats);
        println!(
            "[Curve1] W={w}: never_errors {:.3} ms ({}), analyze {:.3} ms",
            ne_stats.median_ms,
            outcome_label(&ne_outcome),
            a_stats.median_ms
        );
        rows.push(
            json!({ "w_count": w, "check_never_errors": never_errors, "analyze_all": analyze }),
        );
    }
    rows
}

/// Curve 2 — Tier-2 计数阈值规模无关性：N ∈ {3,10,100,1000,25000}。
async fn bench_curve2() -> Vec<Value> {
    let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Archive".into(), false)];
    let cfg = bench_config();
    let mut rows = Vec::new();
    for n in [3u64, 10, 100, 1_000, 25_000] {
        let dir = write_synth_case(
            &format!("curve2_n{n}"),
            &actions,
            &[
                ("policies_lo.dw", curve2_policy(n - 1)),
                ("policies_hi.dw", curve2_policy(n)),
            ],
        );
        let lo = compile_bundle(&dir, &dir.join("policies_lo.dw"), None, &cfg)
            .expect("curve2 宽策略编译成功");
        let hi = compile_bundle(&dir, &dir.join("policies_hi.dw"), None, &cfg)
            .expect("curve2 紧策略编译成功");
        let (stats, result) =
            bench(|| check_implies(&lo, &hi, DeploymentSchedule::ColdStart, &cfg)).await;
        let report = result.expect("check_implies 执行成功");
        assert!(!report.passed, "Curve2 N={n}: 宽策略蕴含紧策略必为假");
        let outcomes: Vec<Value> = report
            .env_outcomes
            .iter()
            .map(|e| json!({ "env": e.env.to_string(), "outcome": outcome_summary(&e.outcome) }))
            .collect();
        println!(
            "[Curve2] N={n}: check_implies {:.3} ms, outcomes={:?}",
            stats.median_ms,
            report
                .env_outcomes
                .iter()
                .map(|e| outcome_label(&e.outcome))
                .collect::<Vec<_>>()
        );
        rows.push(with_stats(
            json!({
                "threshold_n": n,
                "passed": report.passed,
                "inconclusive": report.inconclusive,
                "env_outcomes": outcomes,
            }),
            &stats,
        ));
    }
    rows
}

/// Curve 3：R 条独立动作的 `sum(...) > Limit` forbid 规则 + 1 条 permit。
fn curve3_policy(r: usize) -> String {
    let mut s = String::from(
        "permit (\n    principal,\n    action == Owl::Action::\"Transfer\",\n    resource\n);\n",
    );
    for k in 0..r {
        let limit = 1000 + 100 * k;
        s.push_str(&format!(
            "forbid (\n    principal,\n    action == Owl::Action::\"Transfer\",\n    resource\n)\nwhen temporal {{\n    exists (total: Long). (\n        (sum a for (a: Long), (t: Timepoint). where (\n            formerly within 1h (Owl::Action::\"Pay{k}\"::notice{{ input.user: context.input.user, input.amount: a }} && tp(t))\n        )) == total && total > {limit}\n    )\n}};\n"
        ));
    }
    s
}

/// Curve 3 — Tier-2 加权 sum 规则规模：R ∈ {1,2,4,6,8}。
async fn bench_curve3() -> Vec<Value> {
    let cfg = bench_config();
    let mut rows = Vec::new();
    for r in [1usize, 2, 4, 6, 8] {
        let actions: Vec<(String, bool)> = std::iter::once(("Transfer".to_string(), true))
            .chain((0..r).map(|k| (format!("Pay{k}"), true)))
            .collect();
        let dir = write_synth_case(
            &format!("curve3_r{r}"),
            &actions,
            &[("policies.dw", curve3_policy(r))],
        );
        let policy = dir.join("policies.dw");
        let (v_stats, validate) =
            bench_adaptive(|| validate_workload(&dir, &policy, None, None)).await;
        let validate = with_stats(validate, &v_stats);
        let bundle = compile_bundle(&dir, &policy, None, &cfg).expect("curve3 策略编译成功");
        let (ne_stats, ne_result) = bench(|| check_never_errors(&bundle, &cfg)).await;
        let ne_outcome = ne_result.expect("check_never_errors 执行成功");
        let never_errors = with_stats(
            json!({ "outcome": outcome_summary(&ne_outcome) }),
            &ne_stats,
        );
        println!(
            "[Curve3] R={r}: validate {:.3} ms, never_errors {:.3} ms ({})",
            v_stats.median_ms,
            ne_stats.median_ms,
            outcome_label(&ne_outcome)
        );
        rows.push(
            json!({ "r_rules": r, "validate": validate, "check_never_errors": never_errors }),
        );
    }
    rows
}

/// Curve 4：固定 previous + since 时序链策略（复用夹具 09b 的 schema，只读引用）。
fn curve4_policy() -> String {
    String::from(
        "permit (\n    principal,\n    action == Owl::Action::\"Transfer\",\n    resource\n)\nwhen temporal {\n    exists (u: String). exists (limit: Long). (\n        formerly within 1h Owl::Action::\"Login\"::notice{ input.user: u }\n        && formerly within 1h Owl::Action::\"Approve\"::notice{ input.user: u, input.limit: limit }\n        && previous within 1h Owl::Action::\"Approve\"::notice{ input.user: u, input.limit: limit }\n        && context.input.user == u\n        && context.input.amount <= limit\n        && (\n            !Owl::Action::\"Revoke\"::notice{ input.user: u }\n            since within 1h\n            Owl::Action::\"Approve\"::notice{ input.user: u, input.limit: limit }\n        )\n    )\n};\n",
    )
}

/// Curve 4 — Tier-3 相对化链深度：horizon_k ∈ {2,4,6,8}（`--max-history`）。
async fn bench_curve4() -> Vec<Value> {
    let schema_dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let dir = scratch_dir().join("curve4");
    fs::create_dir_all(&dir).expect("创建 curve4 目录");
    let policy = dir.join("policies.dw");
    fs::write(&policy, curve4_policy()).expect("写 curve4 策略");
    let mut rows = Vec::new();
    for k in [2usize, 4, 6, 8] {
        let mut v_argv = base_argv(&schema_dir, None);
        v_argv.extend([
            "--max-history".into(),
            k.to_string(),
            "validate".into(),
            "--policy".into(),
            policy.to_string_lossy().into_owned(),
        ]);
        let (v_stats, v_result) = bench_adaptive(|| run_cli(&v_argv)).await;
        let (v_code, v_out) = v_result.expect("curve4 validate 执行成功");
        let v_report: ValidateReport =
            serde_json::from_str(&v_out).expect("ValidateReport JSON 反序列化成功");
        let validate = with_stats(
            json!({
                "exit_code": v_code,
                "clean": v_report.clean,
                "defect_count": v_report.findings.len(),
            }),
            &v_stats,
        );
        let mut c_argv = base_argv(&schema_dir, None);
        c_argv.extend([
            "--max-history".into(),
            k.to_string(),
            "check-no-new-access".into(),
            "--old".into(),
            policy.to_string_lossy().into_owned(),
            "--new".into(),
            policy.to_string_lossy().into_owned(),
        ]);
        let (c_stats, c_result) = bench_adaptive(|| run_cli(&c_argv)).await;
        let (c_code, c_out) = c_result.expect("curve4 check-implies 执行成功");
        let c_report: Value = serde_json::from_str(&c_out).expect("ComparisonReport JSON");
        let implies = with_stats(
            json!({
                "exit_code": c_code,
                "passed": c_report["passed"],
                "inconclusive": c_report.get("inconclusive").cloned().unwrap_or(Value::Null),
            }),
            &c_stats,
        );
        println!(
            "[Curve4] k={k}: validate {:.3} ms, check_implies {:.3} ms",
            v_stats.median_ms, c_stats.median_ms
        );
        rows.push(json!({ "horizon_k": k, "validate": validate, "check_implies": implies }));
    }
    rows
}

/// Curve 5 — 五维分层抽象查询预算扩展：夹具 10d 上 max_queries ∈ {3,8,16,64,256}。
async fn bench_curve5() -> Vec<Value> {
    let dir = fixtures_dir().join("10_phase4_defects_and_sa/10d_multi_tier_access_summary");
    let mut rows = Vec::new();
    for q in [3usize, 8, 16, 64, 256] {
        let mut argv = base_argv(&dir, None);
        argv.extend([
            "analyze".into(),
            "--policy".into(),
            dir.join("policies.dw").to_string_lossy().into_owned(),
            "--max-queries".into(),
            q.to_string(),
        ]);
        let (stats, result) = bench_adaptive(|| run_cli(&argv)).await;
        let (code, out) = result.expect("curve5 analyze 执行成功");
        let metrics = with_stats(analyze_metrics(code, &out), &stats);
        println!(
            "[Curve5] max_queries={q}: analyze {:.3} ms, capped={}, truncated={}",
            stats.median_ms, metrics["budget_capped_cubes"], metrics["truncated"]
        );
        rows.push(json!({ "max_queries": q, "analyze_all": metrics }));
    }
    rows
}

fn render_markdown_report(report: &Value) -> String {
    let env = &report["environment"];
    let mut md = String::new();
    let _ = writeln!(md, "# Phase 5 全分级基准与九维消融实测报告\n");
    let _ = writeln!(
        md,
        "数据来源：`docs/benchmarks/phase5-benchmarks.json`（由 `phase5_benchmarks.rs` `Instant` 真实测量自动生成）。\n"
    );
    let _ = writeln!(md, "## 1. 运行环境\n");
    let _ = writeln!(md, "| 项目 | 实测值 |\n| --- | --- |");
    for (k, label) in [
        ("os", "OS"),
        ("arch", "架构"),
        ("kernel", "内核"),
        ("cpu_cores", "CPU 逻辑核数"),
        ("git_commit", "Git Commit"),
        ("rustc_version", "rustc"),
        ("cargo_version", "cargo"),
        ("cvc5_version", "cvc5"),
        ("profile", "构建配置"),
        ("bench_solver_timeout_ms", "单次求解超时 (ms)"),
        ("timestamp_utc", "UTC 采样时间"),
    ] {
        let val = env
            .get(k)
            .map(|v| {
                v.as_str()
                    .map(str::to_string)
                    .unwrap_or_else(|| v.to_string())
            })
            .unwrap_or_else(|| "unavailable".into());
        let _ = writeln!(md, "| {label} | `{val}` |");
    }

    let _ = writeln!(md, "\n## 2. B1：黄金夹具 `01`..`10`（19 行策略）\n");
    let _ = writeln!(
        md,
        "| 夹具 | 策略 | 片段 | analyze 中位 (ms) | 立方体 (z/m/c) | Q | validate 中位 (ms) | 缺陷数 |\n| --- | --- | --- | ---: | --- | ---: | ---: | ---: |"
    );
    if let Some(rows) = report["b1_golden_fixtures"].as_array() {
        for r in rows {
            let id = r["id"].as_str().unwrap_or("");
            let pol = r["policy"].as_str().unwrap_or("");
            let frag = r["classification"]["fragment"].as_str().unwrap_or("—");
            let am = r["analyze"]["median_ms"]
                .as_f64()
                .map(|v| format!("{v:.3}"))
                .unwrap_or_else(|| "—".into());
            let cubes = if r["analyze"]["status"] == "ok" {
                format!(
                    "{}/{}/{}",
                    r["analyze"]["zero_cubes"],
                    r["analyze"]["may_cubes"],
                    r["analyze"]["cond_cubes"]
                )
            } else {
                "compile-rejected".into()
            };
            let q = r["analyze"]["queries_used_total"]
                .as_u64()
                .map(|v| v.to_string())
                .unwrap_or_else(|| "—".into());
            let vm = r["validate"]["median_ms"]
                .as_f64()
                .map(|v| format!("{v:.3}"))
                .unwrap_or_else(|| "—".into());
            let dc = r["validate"]["defect_count"]
                .as_u64()
                .map(|v| v.to_string())
                .unwrap_or_else(|| "—".into());
            let _ = writeln!(
                md,
                "| `{id}` | `{pol}` | `{frag}` | {am} | {cubes} | {q} | {vm} | {dc} |"
            );
        }
    }

    let _ = writeln!(md, "\n## 3. B1b：扩展基准包 `11`..`18`\n");
    let _ = writeln!(
        md,
        "| 基准包 | 分类片段 / 说明 | 关键指标（中位 ms） |\n| --- | --- | --- |"
    );
    if let Some(rows) = report["b1b_extended_suite_11_to_18"].as_array() {
        for r in rows {
            let id = r["id"].as_str().unwrap_or("");
            let frag = r["fragment"]
                .as_str()
                .or_else(|| r["schedule"].as_str())
                .unwrap_or("—");
            let summary = match id {
                "11_bapa_quorum_four_eyes" => format!(
                    "sat={} ({:.3} ms), unsat={} ({:.3} ms)",
                    r["sat_quorum_25"]["label"].as_str().unwrap_or("?"),
                    r["sat_quorum_25"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["unsat_contra_25"]["label"].as_str().unwrap_or("?"),
                    r["unsat_contra_25"]["median_ms"].as_f64().unwrap_or(0.0),
                ),
                "12_clock_monitor_session_mfa" => format!(
                    "sat_8h={} ({:.3} ms), unsat_8h={} ({:.3} ms)",
                    r["sat_8h"]["label"].as_str().unwrap_or("?"),
                    r["sat_8h"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["unsat_8h"]["label"].as_str().unwrap_or("?"),
                    r["unsat_8h"]["median_ms"].as_f64().unwrap_or(0.0),
                ),
                "13_clock_monitor_klru_cooldown" => format!(
                    "{} ({:.3} ms)",
                    r["check_always_denies"]["label"].as_str().unwrap_or("?"),
                    r["check_always_denies"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                "14_convex_box_multi_sum_budget" => format!(
                    "J={}, {} ({:.3} ms)",
                    r["slot_schedule"]["full_slots_j"],
                    r["check_always_denies"]["label"].as_str().unwrap_or("?"),
                    r["check_always_denies"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                "15_pure_rhai_risk_scorer" => format!(
                    "unsat={} ({:.3} ms), sat={} ({:.3} ms)",
                    r["unsat_ge_100"]["label"].as_str().unwrap_or("?"),
                    r["unsat_ge_100"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["sat_ge_80"]["label"].as_str().unwrap_or("?"),
                    r["sat_ge_80"]["median_ms"].as_f64().unwrap_or(0.0),
                ),
                "16_live_update_threshold_tightening" => format!(
                    "tighten passed={} ({:.3} ms), loosen passed={} ({:.3} ms), disjoint passed={} ({:.3} ms)",
                    r["tighten_new_implies_old"]["passed"],
                    r["tighten_new_implies_old"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                    r["loosen_old_implies_new"]["passed"],
                    r["loosen_old_implies_new"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                    r["disjoint_pre_and_post_switch"]["passed"],
                    r["disjoint_pre_and_post_switch"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                "17_enterprise_data_perimeter_suite" => format!(
                    "perim {:.3} ms (clean={}), defects {:.3} ms (n={}), sa {:.3} ms (may_q={}, ceil_cond={}, ceil_may={})",
                    r["perimeter"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["perimeter"]["clean"],
                    r["defects"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["defects"]["defect_count"],
                    r["sa_and_ceiling"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["sa_and_ceiling"]["may_queries_used"],
                    r["sa_and_ceiling"]["cond_ceiling_status"]
                        .as_str()
                        .unwrap_or("?"),
                    r["sa_and_ceiling"]["may_ceiling_status"]
                        .as_str()
                        .unwrap_or("?"),
                ),
                "18_signed_ledger_net_exposure" => format!(
                    "sat={} ({:.3} ms), imp_k4 passed={} inconclusive={} ({:.3} ms)",
                    r["check_always_denies"]["label"].as_str().unwrap_or("?"),
                    r["check_always_denies"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                    r["implies_tight_to_loose_k4"]["passed"],
                    r["implies_tight_to_loose_k4"]["inconclusive"],
                    r["implies_tight_to_loose_k4"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                _ => r.to_string(),
            };
            let _ = writeln!(md, "| `{id}` | `{frag}` | {summary} |");
        }
    }

    let _ = writeln!(md, "\n## 4. B3：A1–A9 九维消融摘要\n");
    let ab = &report["b3_ablations"];

    let _ = writeln!(md, "### A4：`ConvexBox` vs `IntegerCone`\n");
    let _ = writeln!(
        md,
        "| 用例 | $J_{{\\mathrm{{cone}}}}$ | Cone 中位 (ms) | $J_{{\\mathrm{{box}}}}$ | Box 中位 (ms) | 槽位压缩比 |\n| --- | ---: | ---: | ---: | ---: | ---: |"
    );
    if let Some(rows) = ab["a4_convex_box_vs_integer_cone"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| `{}` | {} | {:.3} | {} | {:.3} | {}× |",
                r["case"].as_str().unwrap_or(""),
                r["integer_cone_false"]["full_slots_j"],
                r["integer_cone_false"]["median_ms"].as_f64().unwrap_or(0.0),
                r["convex_box_true"]["full_slots_j"],
                r["convex_box_true"]["median_ms"].as_f64().unwrap_or(0.0),
                r["slot_compression_ratio"],
            );
        }
    }

    let _ = writeln!(md, "\n### A6：`ClockMonitor` 窗口尺度扫描\n");
    let _ = writeln!(
        md,
        "| W (s) | Accel ON (ms / status / zones) | Accel OFF (ms / status / zones) | E2E MFA UNSAT (ms / label) |\n| ---: | --- | --- | --- |"
    );
    if let Some(rows) = ab["a6_clock_monitor_window_scale"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| {} | {:.3} / {} / {} | {:.3} / {} / {} | {:.3} / {} |",
                r["window_secs"],
                r["monitor_accel_on"]["median_ms"].as_f64().unwrap_or(0.0),
                r["monitor_accel_on"]["status"].as_str().unwrap_or("?"),
                r["monitor_accel_on"]["explored_zones"],
                r["monitor_accel_off"]["median_ms"].as_f64().unwrap_or(0.0),
                r["monitor_accel_off"]["status"].as_str().unwrap_or("?"),
                r["monitor_accel_off"]["explored_zones"],
                r["e2e_12_mfa_unsat"]["median_ms"].as_f64().unwrap_or(0.0),
                r["e2e_12_mfa_unsat"]["label"].as_str().unwrap_or("?"),
            );
        }
    }

    let _ = writeln!(
        md,
        "\n### A7：零查询投影 $\\Sigma_{{\\mathrm{{cond}}}} \\implies \\Sigma_{{\\mathrm{{may}}}}$\n"
    );
    let _ = writeln!(
        md,
        "| 用例 | 投影 May 查询 | 直接 May 查询 | 立方体集合等价 | All(含投影) ms | 直接 May ms |\n| --- | ---: | ---: | --- | ---: | ---: |"
    );
    if let Some(rows) = ab["a7_zero_query_may_projection"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| `{}` | {} | {} | {} | {:.3} | {:.3} |",
                r["case"].as_str().unwrap_or(""),
                r["comparison"]["projected_may_queries"],
                r["comparison"]["direct_may_queries"],
                r["comparison"]["cube_sets_equal"],
                r["all_tiers_zero_query_proj_stats"]["median_ms"]
                    .as_f64()
                    .unwrap_or(0.0),
                r["direct_sigma_may_stats"]["median_ms"]
                    .as_f64()
                    .unwrap_or(0.0),
            );
        }
    }

    let _ = writeln!(md, "\n### A9：`BapaDistinct` 去数阈值扫描\n");
    let _ = writeln!(
        md,
        "| N | BAPA SAT (ms / label) | BAPA UNSAT (ms / label / unbounded) | BAPA OFF UNSAT (ms / label / unbounded) |\n| ---: | --- | --- | --- |"
    );
    if let Some(rows) = ab["a9_bapa_distinct_threshold_sweep"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| {} | {:.3} / {} | {:.3} / {} / {} | {:.3} / {} / {} |",
                r["threshold_n"],
                r["bapa_enabled_sat"]["median_ms"].as_f64().unwrap_or(0.0),
                r["bapa_enabled_sat"]["label"].as_str().unwrap_or("?"),
                r["bapa_enabled_unsat"]["median_ms"].as_f64().unwrap_or(0.0),
                r["bapa_enabled_unsat"]["label"].as_str().unwrap_or("?"),
                r["bapa_enabled_unsat"]["unbounded_global_proof"],
                r["bapa_disabled_unsat"]["median_ms"]
                    .as_f64()
                    .unwrap_or(0.0),
                r["bapa_disabled_unsat"]["label"].as_str().unwrap_or("?"),
                r["bapa_disabled_unsat"]["unbounded_global_proof"],
            );
        }
    }

    let _ = writeln!(
        md,
        "\n> 完整 `A1`、`A2`、`A3`、`A5`、`A8` 与 `Curve 1–5` 原始样本数组见 `docs/benchmarks/phase5-benchmarks.json`。"
    );
    md
}

fn cleanup_scratch_prefix(prefix: &str) {
    if let Ok(entries) = fs::read_dir(scratch_dir()) {
        for entry in entries.flatten() {
            if entry.file_name().to_string_lossy().starts_with(prefix) {
                let _ = fs::remove_dir_all(entry.path());
            }
        }
    }
}

/// 默认冒烟单测：校验 manifest 完整性、基准计时构造、全部曲线策略与新增 11..18 内联基准可编译且分类准确（无求解器调用）。
#[tokio::test]
async fn smoke_benchmark_construction_compiles_and_manifest_complete() {
    let manifest = load_manifest();
    assert_eq!(manifest.len(), 17, "manifest 必须含 17 组黄金夹具");
    for entry in &manifest {
        assert!(
            entry.dir.join("actions.cedarschema").is_file(),
            "{}",
            entry.id
        );
        assert!(entry.dir.join("events.dwschema").is_file(), "{}", entry.id);
        for p in &entry.policies {
            assert!(entry.dir.join(p).is_file(), "{}/{}", entry.id, p);
        }
    }

    let (stats, value) = bench(|| async { 7u32 }).await;
    assert_eq!(value, 7);
    assert_eq!(stats.samples_ms.len(), MEASURED_RUNS);
    assert!(stats.median_ms >= 0.0 && stats.mean_ms >= 0.0);

    let cfg = bench_config();
    let actions: Vec<(String, bool)> = vec![("Call".into(), true), ("Ping".into(), false)];
    let dir = write_synth_case(
        "smoke_curve1",
        &actions,
        &[("policies.dw", curve1_policy(2))],
    );
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve1 冒烟策略编译成功");

    let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Archive".into(), false)];
    let dir = write_synth_case(
        "smoke_curve2",
        &actions,
        &[("policies.dw", curve2_policy(3))],
    );
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve2 冒烟策略编译成功");

    let actions: Vec<(String, bool)> = vec![("Transfer".into(), true), ("Pay0".into(), true)];
    let dir = write_synth_case(
        "smoke_curve3",
        &actions,
        &[("policies.dw", curve3_policy(1))],
    );
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve3 冒烟策略编译成功");

    let schema_dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let dir = scratch_dir().join("smoke_curve4");
    fs::create_dir_all(&dir).expect("创建 smoke_curve4 目录");
    let policy = dir.join("policies.dw");
    fs::write(&policy, curve4_policy()).expect("写 curve4 冒烟策略");
    compile_bundle(&schema_dir, &policy, None, &cfg).expect("curve4 冒烟策略编译成功");

    // 校验新增内联基准 11..18 全部可编译且静态分类命中预期片段（零 cvc5 调用）。
    let b11 = compile_inline(
        B11_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b11_quorum_sat_policy(25),
        None,
        &cfg,
    )
    .expect("11_bapa_quorum_four_eyes 编译成功");
    let b11_u = compile_inline(
        B11_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b11_quorum_unsat_policy(25),
        None,
        &cfg,
    )
    .expect("11_bapa_quorum_unsat 编译成功");
    let c11 = classify_bundle(&b11, &cfg).expect("11 classify");
    assert!(
        matches!(c11.fragment, Some(DecidableFragment::BapaDistinct { .. })),
        "11 须命中 BapaDistinct: {c11:?}"
    );
    let _ = classify_bundle(&b11_u, &cfg).expect("11 unsat classify");

    let b12 = compile_inline(
        B12_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b12_session_mfa_policy(28_800, false),
        None,
        &cfg,
    )
    .expect("12_clock_monitor_session_mfa 编译成功");
    let c12 = classify_bundle(&b12, &cfg).expect("12 classify");
    assert!(
        matches!(
            c12.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ),
        "12 须命中 PropositionalClockMonitor: {c12:?}"
    );

    let b13 = compile_inline(
        B13_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B13_KLRU_POLICY,
        None,
        &cfg,
    )
    .expect("13_clock_monitor_klru_cooldown 编译成功");
    let c13 = classify_bundle(&b13, &cfg).expect("13 classify");
    assert!(
        matches!(
            c13.fragment,
            Some(DecidableFragment::PropositionalClockMonitor {
                has_lru_registers: true,
                ..
            })
        ),
        "13 须命中带 LRU 寄存器的 PropositionalClockMonitor: {c13:?}"
    );

    let b14_s = b14_convex_box_schema(6);
    let b14_p = b14_convex_box_policy(6, 1_000_000, 5_000_000);
    let b14 = compile_inline(&b14_s, UNPINNED_NOTICE_EVENTS, &b14_p, None, &cfg)
        .expect("14_convex_box_multi_sum_budget 编译成功");
    let c14 = classify_bundle(&b14, &cfg).expect("14 classify");
    assert!(
        matches!(
            c14.bound_certificate,
            Some(BoundCertificate::ConvexBox { .. })
        ),
        "14 须命中 ConvexBox: {c14:?}"
    );

    compile_inline(
        B15_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_POLICY_UNSAT,
        Some(B15_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15_pure_rhai_risk_scorer unsat 编译成功");
    compile_inline(
        B15_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_POLICY_SAT,
        Some(B15_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15_pure_rhai_risk_scorer sat 编译成功");
    compile_inline(
        B15_SCALAR_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_SCALAR_UNPINNED_POLICY,
        Some(B15_SCALAR_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15 scalar unpinned 编译成功");
    compile_inline(
        B15_SCALAR_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_SCALAR_PINNED_POLICY,
        Some(B15_SCALAR_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15 scalar pinned 编译成功");

    let b16_s = synth_actions_schema(&[("Ping".into(), false), ("Transfer".into(), true)]);
    compile_inline(&b16_s, SYNTH_EVENTS, B16_OLD_POLICY, None, &cfg).expect("16 old 编译成功");
    compile_inline(&b16_s, SYNTH_EVENTS, B16_NEW_POLICY, None, &cfg).expect("16 new 编译成功");

    compile_inline(
        B17_SCHEMA,
        ENTERPRISE_EVENTS,
        B17_POLICY,
        Some(B17_PROVIDERS_JSON),
        &cfg,
    )
    .expect("17_enterprise_data_perimeter_suite 编译成功");

    let b18 = compile_inline(
        B18_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b18_signed_ledger_policy(10_000),
        None,
        &cfg,
    )
    .expect("18_signed_ledger_net_exposure 编译成功");
    let c18 = classify_bundle(&b18, &cfg).expect("18 classify");
    assert!(
        matches!(c18.tier, TierLevel::Tier3BoundedK(_)),
        "18 有符号 ledger sum + since 须诚实回退 Tier3BoundedK: {c18:?}"
    );

    let f01 = fixtures_dir().join("01_zero_history_cold_start");
    let mut argv = base_argv(&f01, None);
    argv.extend([
        "analyze".into(),
        "--policy".into(),
        f01.join("policies.dw").to_string_lossy().into_owned(),
    ]);
    let cli = Cli::try_parse_from(argv.iter().cloned()).expect("CLI 参数解析成功");
    cli.build_analysis_config().expect("默认分析配置合法");
    cleanup_scratch_prefix("smoke");
}

/// 全量基准与 A1..A9 消融（真实耗时测量，release 模式运行）：
/// `cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture`
#[tokio::test]
#[ignore]
async fn run_full_phase5_benchmarks_and_export() {
    let environment = capture_environment();
    println!("[env] {environment}");

    let b1 = bench_golden_fixtures().await;
    assert_eq!(
        b1.len(),
        19,
        "17 组夹具中 05 与 09d 各含 2 份策略，共 19 行"
    );
    for row in &b1 {
        if row["id"]
            .as_str()
            .expect("id")
            .contains("invalid_negative_window")
        {
            assert_eq!(row["validate"]["status"], "compile-rejected");
            assert_eq!(row["validate"]["clean"], false);
        }
    }

    let b1b = bench_extended_suite_11_to_18().await;
    assert_eq!(b1b.len(), 8, "扩展基准包 11..18 共 8 组");

    let curve1 = bench_curve1().await;
    let curve2 = bench_curve2().await;
    let curve3 = bench_curve3().await;
    let curve4 = bench_curve4().await;
    let curve5 = bench_curve5().await;

    let over_budget = curve2.last().expect("curve2 非空");
    assert!(
        over_budget["env_outcomes"]
            .as_array()
            .expect("env_outcomes 数组")
            .iter()
            .any(|e| e["outcome"]["status"] == "symbolic-sat"),
        "N=25000 必须按决策 2A 签发 SymbolicSatOverBudget: {over_budget}"
    );
    assert_eq!(
        curve5[0]["analyze_all"]["truncated"], true,
        "max_queries=3 必触发预算封顶"
    );

    let ablations = bench_ablations_a1_to_a9().await;

    let report = json!({
        "suite": "phase5-benchmarks",
        "decision": "2A",
        "environment": environment,
        "b1_golden_fixtures": b1,
        "b1b_extended_suite_11_to_18": b1b,
        "b2_scaling_curves": {
            "curve1_tier1_multi_window": curve1,
            "curve2_tier2_count_threshold": curve2,
            "curve3_tier2_sum_rules": curve3,
            "curve4_tier3_horizon_k": curve4,
            "curve5_max_queries_budget": curve5,
        },
        "b3_ablations": ablations,
    });
    let out_dir = repo_root().join("docs/benchmarks");
    fs::create_dir_all(&out_dir).expect("创建 docs/benchmarks 目录");
    let json_path = out_dir.join("phase5-benchmarks.json");
    fs::write(
        &json_path,
        serde_json::to_string_pretty(&report).expect("基准报告序列化成功"),
    )
    .expect("写 phase5-benchmarks.json");
    let md_path = out_dir.join("phase5-benchmarks.md");
    fs::write(&md_path, render_markdown_report(&report)).expect("写 phase5-benchmarks.md");
    cleanup_scratch_prefix("curve");
    println!(
        "基准数据已写入 {} 与 {}",
        json_path.display(),
        md_path.display()
    );
}
