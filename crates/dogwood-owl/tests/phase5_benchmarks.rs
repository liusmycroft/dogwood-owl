//! Phase 5 决策 2A：全分级性能基准评测与规模扩展曲线实测。
//! 默认冒烟单测校验基准构造与策略编译（无求解器调用，极速通过）；
//! `#[ignore]` 全量基准每项热身 1 次后连续实测 3 次，取中位数与均值，
//! 全部耗时来自 `Instant` 真实测量，结果导出 `docs/benchmarks/phase5-benchmarks.json`。
//! 运行方式：`cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture`。

use std::fs;
use std::future::Future;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use clap::Parser;
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
use dogwood_owl::cli::{Cli, execute};
use dogwood_owl::perimeter::{PerimeterConfig, check_data_perimeter, run_static_defect_checks};
use dogwood_owl::report::{AnalyzeReport, ValidateReport};
use dogwood_owl::sa::{CubeStatus, SigmaKind};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, DeploymentSchedule, check_implies,
    check_never_errors,
};
use serde_json::{Value, json};

const WARMUP_RUNS: usize = 1;
const MEASURED_RUNS: usize = 3;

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
    // 热身 1 次（WARMUP_RUNS = 1），随后连续实测 MEASURED_RUNS 次。
    let mut last = f().await;
    let mut samples = Vec::with_capacity(MEASURED_RUNS);
    for _ in 0..MEASURED_RUNS {
        let start = Instant::now();
        last = f().await;
        samples.push(start.elapsed().as_secs_f64() * 1000.0);
    }
    let mut sorted = samples.clone();
    sorted.sort_by(f64::total_cmp);
    let mid = sorted.len() / 2;
    let median_ms = if sorted.len() % 2 == 0 {
        (sorted[mid - 1] + sorted[mid]) / 2.0
    } else {
        sorted[mid]
    };
    let mean_ms = samples.iter().sum::<f64>() / samples.len() as f64;
    (
        BenchStats {
            median_ms,
            mean_ms,
            samples_ms: samples,
        },
        last,
    )
}

async fn run_cli(argv: &[String]) -> dogwood_symcc::Result<(i32, String)> {
    let cli = Cli::try_parse_from(argv.iter().cloned()).expect("CLI 参数解析成功");
    execute(cli).await
}

fn base_argv(dir: &Path, providers: Option<&Path>) -> Vec<String> {
    let mut argv = vec![
        "dogwood-owl".into(),
        "--schema".into(),
        dir.join("actions.cedarschema").to_string_lossy().into_owned(),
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

/// 实测采集运行环境：OS/架构、rustc/cargo/cvc5 版本字符串与 UTC 时间戳。
fn capture_environment() -> Value {
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_full = command_stdout(Command::new("cvc5").arg("--version"));
    json!({
        "os": std::env::consts::OS,
        "arch": std::env::consts::ARCH,
        "kernel": command_stdout(Command::new("uname").arg("-sr")),
        "macos_version": command_stdout(Command::new("sw_vers").arg("-productVersion")),
        "rustc_version": command_stdout(Command::new(rustc_path).arg("--version")),
        "cargo_version": command_stdout(Command::new(env!("CARGO")).arg("--version")),
        "cvc5_version": cvc5_full.lines().next().unwrap_or("unavailable"),
        "profile": if cfg!(debug_assertions) { "debug" } else { "release" },
        "timestamp_unix_secs": SystemTime::now().duration_since(UNIX_EPOCH).expect("系统时钟晚于 UNIX_EPOCH").as_secs(),
        "timestamp_utc": command_stdout(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ")),
        "warmup_runs": WARMUP_RUNS,
        "measured_runs": MEASURED_RUNS,
        "solver_timeout_ms": AnalysisConfig::default().solver_timeout_ms,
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

/// 编译夹具或合成策略为符号束（含事件 schema 与可选 Provider 声明）。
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
    let config = AnalysisConfig::default();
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

/// 模块 B1：manifest 全部 17 组黄金夹具逐策略 analyze(All) 与 validate 端到端实测。
async fn bench_golden_fixtures() -> Vec<Value> {
    let mut rows = Vec::new();
    for entry in load_manifest() {
        for policy in &entry.policies {
            let policy_path = entry.dir.join(policy);
            let mut argv = base_argv(&entry.dir, entry.providers.as_deref());
            argv.push("analyze".into());
            argv.push("--policy".into());
            argv.push(policy_path.to_string_lossy().into_owned());
            let (a_stats, a_result) = bench(|| run_cli(&argv)).await;
            let analyze = match a_result {
                Ok((code, out)) => {
                    let mut m = analyze_metrics(code, &out);
                    m.as_object_mut().expect("metrics 对象").extend(
                        a_stats.to_json().as_object().expect("stats 对象").clone(),
                    );
                    m
                }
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
            let mut validate = validate;
            validate.as_object_mut().expect("validate 对象").extend(
                v_stats.to_json().as_object().expect("stats 对象").clone(),
            );
            rows.push(json!({
                "id": entry.id,
                "policy": policy,
                "has_perimeter": entry.perimeter.is_some(),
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

fn outcome_summary(outcome: &CheckOutcome) -> Value {
    let v = outcome_json(outcome);
    json!({
        "status": v["status"],
        "label": outcome_label(outcome),
        "required_len": v.get("required_len").cloned().unwrap_or(Value::Null),
    })
}

// ---------------------------------------------------------------------------
// 模块 B2：合成策略构造（Curve 1/2/3 共用 schema 生成器与事件 schema）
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
        let input = if *has_amount { "AmountInput" } else { "UserInput" };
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
    fs::write(dir.join("actions.cedarschema"), synth_actions_schema(actions)).expect("写 action schema");
    fs::write(dir.join("events.dwschema"), SYNTH_EVENTS).expect("写 event schema");
    for (file, content) in files {
        fs::write(dir.join(file), content).expect("写合成策略");
    }
    dir
}

/// Curve 1：w 条 permit 规则对同一事件体 `Ping::notice` 各取一个不同时间窗，
/// 静态 amount 梯度区分规则；同体多窗经 sa.rs WindowChain 单调链折叠为 O(W) 坐标轴。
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
    let cfg = AnalysisConfig::default();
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
        let (a_stats, a_result) = bench(|| run_cli(&argv)).await;
        let (code, out) = a_result.expect("curve1 analyze 执行成功");
        let analyze = with_stats(analyze_metrics(code, &out), &a_stats);
        println!(
            "[Curve1] W={w}: never_errors {:.3} ms ({}), analyze {:.3} ms",
            ne_stats.median_ms,
            outcome_label(&ne_outcome),
            a_stats.median_ms
        );
        rows.push(json!({ "w_count": w, "check_never_errors": never_errors, "analyze_all": analyze }));
    }
    rows
}

/// Curve 2 — Tier-2 计数阈值规模无关性：N ∈ {3,10,100,1000,25000}。
/// check_implies(阈值 N-1 的宽策略, 阈值 N 的紧策略) 必为假，反例需求长度随 N 线性增长；
/// N=25000 时 required_len=25000 超过 M_replay=10000，按决策 2A 签发 SymbolicSatOverBudget。
async fn bench_curve2() -> Vec<Value> {
    let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Archive".into(), false)];
    let cfg = AnalysisConfig::default();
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
            report.env_outcomes.iter().map(|e| outcome_label(&e.outcome)).collect::<Vec<_>>()
        );
        rows.push(with_stats(
            json!({ "threshold_n": n, "passed": report.passed, "env_outcomes": outcomes }),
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
    let cfg = AnalysisConfig::default();
    let mut rows = Vec::new();
    for r in [1usize, 2, 4, 6, 8] {
        // schema 只声明当前 R 所需的动作，避免无关动作环境拖慢符号编译。
        let actions: Vec<(String, bool)> = std::iter::once(("Transfer".to_string(), true))
            .chain((0..r).map(|k| (format!("Pay{k}"), true)))
            .collect();
        let dir = write_synth_case(
            &format!("curve3_r{r}"),
            &actions,
            &[("policies.dw", curve3_policy(r))],
        );
        let policy = dir.join("policies.dw");
        let (v_stats, validate) = bench(|| validate_workload(&dir, &policy, None, None)).await;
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
        rows.push(json!({ "r_rules": r, "validate": validate, "check_never_errors": never_errors }));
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
        let (v_stats, v_result) = bench(|| run_cli(&v_argv)).await;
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
        let (c_stats, c_result) = bench(|| run_cli(&c_argv)).await;
        let (c_code, c_out) = c_result.expect("curve4 check-implies 执行成功");
        let c_report: Value = serde_json::from_str(&c_out).expect("ComparisonReport JSON");
        let implies = with_stats(
            json!({ "exit_code": c_code, "passed": c_report["passed"] }),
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
        let (stats, result) = bench(|| run_cli(&argv)).await;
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

fn cleanup_scratch_prefix(prefix: &str) {
    if let Ok(entries) = fs::read_dir(scratch_dir()) {
        for entry in entries.flatten() {
            if entry.file_name().to_string_lossy().starts_with(prefix) {
                let _ = fs::remove_dir_all(entry.path());
            }
        }
    }
}

/// 默认冒烟单测：校验 manifest 完整性、基准计时构造与全部曲线策略可编译（无求解器调用）。
#[tokio::test]
async fn smoke_benchmark_construction_compiles_and_manifest_complete() {
    let manifest = load_manifest();
    assert_eq!(manifest.len(), 17, "manifest 必须含 17 组黄金夹具");
    for entry in &manifest {
        assert!(entry.dir.join("actions.cedarschema").is_file(), "{}", entry.id);
        assert!(entry.dir.join("events.dwschema").is_file(), "{}", entry.id);
        for p in &entry.policies {
            assert!(entry.dir.join(p).is_file(), "{}/{}", entry.id, p);
        }
    }

    let (stats, value) = bench(|| async { 7u32 }).await;
    assert_eq!(value, 7);
    assert_eq!(stats.samples_ms.len(), MEASURED_RUNS);
    assert!(stats.median_ms >= 0.0 && stats.mean_ms >= 0.0);

    let cfg = AnalysisConfig::default();
    let actions: Vec<(String, bool)> = vec![("Call".into(), true), ("Ping".into(), false)];
    let dir = write_synth_case("smoke_curve1", &actions, &[("policies.dw", curve1_policy(2))]);
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve1 冒烟策略编译成功");

    let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Archive".into(), false)];
    let dir = write_synth_case("smoke_curve2", &actions, &[("policies.dw", curve2_policy(3))]);
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve2 冒烟策略编译成功");

    let actions: Vec<(String, bool)> = vec![("Transfer".into(), true), ("Pay0".into(), true)];
    let dir = write_synth_case("smoke_curve3", &actions, &[("policies.dw", curve3_policy(1))]);
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve3 冒烟策略编译成功");

    let schema_dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let dir = scratch_dir().join("smoke_curve4");
    fs::create_dir_all(&dir).expect("创建 smoke_curve4 目录");
    let policy = dir.join("policies.dw");
    fs::write(&policy, curve4_policy()).expect("写 curve4 冒烟策略");
    compile_bundle(&schema_dir, &policy, None, &cfg).expect("curve4 冒烟策略编译成功");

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

/// 全量基准（真实耗时测量，release 模式运行）：
/// `cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture`
#[tokio::test]
#[ignore]
async fn run_full_phase5_benchmarks_and_export() {
    let environment = capture_environment();
    println!("[env] {environment}");

    let b1 = bench_golden_fixtures().await;
    assert_eq!(b1.len(), 19, "17 组夹具中 05 与 09d 各含 2 份策略，共 19 行");
    for row in &b1 {
        if row["id"].as_str().expect("id").contains("invalid_negative_window") {
            assert_eq!(row["validate"]["status"], "compile-rejected");
            assert_eq!(row["validate"]["clean"], false);
        }
    }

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
    assert_eq!(curve5[0]["analyze_all"]["truncated"], true, "max_queries=3 必触发预算封顶");

    let report = json!({
        "suite": "phase5-benchmarks",
        "decision": "2A",
        "environment": environment,
        "b1_golden_fixtures": b1,
        "b2_scaling_curves": {
            "curve1_tier1_multi_window": curve1,
            "curve2_tier2_count_threshold": curve2,
            "curve3_tier2_sum_rules": curve3,
            "curve4_tier3_horizon_k": curve4,
            "curve5_max_queries_budget": curve5,
        },
    });
    let out_dir = repo_root().join("docs/benchmarks");
    fs::create_dir_all(&out_dir).expect("创建 docs/benchmarks 目录");
    let out_path = out_dir.join("phase5-benchmarks.json");
    fs::write(
        &out_path,
        serde_json::to_string_pretty(&report).expect("基准报告序列化成功"),
    )
    .expect("写 phase5-benchmarks.json");
    cleanup_scratch_prefix("curve");
    println!("基准数据已写入 {}", out_path.display());
}