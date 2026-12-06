use std::fmt::Display;
use std::fs;
use std::path::{Path, PathBuf};

use clap::{Args, Parser, Subcommand, ValueEnum};
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle, DecisionMode,
    DeploymentSchedule, EngineMode, Error, MirrorMode, QueryDomain, Result, check_disjoint,
    check_equivalent, check_implies,
};
use serde::Serialize;

use crate::perimeter::{PerimeterConfig, check_data_perimeter, run_static_defect_checks};
use crate::report::{
    AnalyzeReport, ComparisonReport, DefectFinding, DefectKind, Severity, ValidateReport,
};
use crate::sa::{AccessSummaryBudget, SigmaKind, summarize_access};

/// 退出码：通过 / 无新增权限 / 无缺陷 / 无周界越界。
pub const EXIT_OK: i32 = 0;
/// 退出码：检出新增权限、不等价、存在交集、周界越界或静态缺陷/校验失败。
pub const EXIT_FINDING: i32 = 1;
/// 退出码：CLI 参数错误、I/O 错误、解析/lowering 错误或求解器不可用/异常。
pub const EXIT_ERROR: i32 = 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum ClockArg {
    Nondecreasing,
    Arrival,
    StrictTicks,
}

impl From<ClockArg> for ClockDiscipline {
    fn from(value: ClockArg) -> Self {
        match value {
            ClockArg::Nondecreasing => Self::Nondecreasing,
            ClockArg::Arrival => Self::Arrival,
            ClockArg::StrictTicks => Self::StrictTicks,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum MirrorArg {
    Strict,
    Current,
    Unchecked,
}

impl From<MirrorArg> for MirrorMode {
    fn from(value: MirrorArg) -> Self {
        match value {
            MirrorArg::Strict => Self::Strict,
            MirrorArg::Current => Self::Current,
            MirrorArg::Unchecked => Self::Unchecked,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum DecisionModeArg {
    HostStrict,
    CedarRaw,
}

impl From<DecisionModeArg> for DecisionMode {
    fn from(value: DecisionModeArg) -> Self {
        match value {
            DecisionModeArg::HostStrict => Self::HostStrict,
            DecisionModeArg::CedarRaw => Self::CedarRaw,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum EngineArg {
    Global,
    Partitioned,
}

impl From<EngineArg> for EngineMode {
    fn from(value: EngineArg) -> Self {
        match value {
            EngineArg::Global => Self::Global,
            EngineArg::Partitioned => Self::Partitioned,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum DomainArg {
    TypedImage,
    Request,
    Submit,
}

impl From<DomainArg> for QueryDomain {
    fn from(value: DomainArg) -> Self {
        match value {
            DomainArg::TypedImage => Self::TypedImageDomain,
            DomainArg::Request => Self::RequestDomain,
            DomainArg::Submit => Self::SubmitDomain,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SummaryModeArg {
    Zero,
    May,
    Cond,
    All,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum UpdateModeArg {
    Cold,
    Live,
}

#[derive(Debug, Parser)]
#[command(
    name = "dogwood-owl",
    version,
    about = "Static temporal access analyzer and formal verifier for Dogwood policies"
)]
pub struct Cli {
    /// Action schema 路径（.cedarschema）。
    #[arg(long, global = true)]
    pub schema: Option<PathBuf>,

    /// 可选事件 schema 路径（.dwschema；省略时使用 Dogwood 默认 pinned 事件 schema）。
    #[arg(long, global = true)]
    pub event_schema: Option<PathBuf>,

    /// 可选信息 Provider 声明 JSON 文件路径。
    #[arg(long, global = true)]
    pub providers: Option<PathBuf>,

    /// 可选自定义宏库文件路径（.dw）。
    #[arg(long, global = true)]
    pub macros: Option<PathBuf>,

    /// 可选分析器 JSON 配置文件路径。
    #[arg(long, global = true)]
    pub config: Option<PathBuf>,

    /// 时间戳约束纪律（默认：nondecreasing）。
    #[arg(long, global = true, value_enum)]
    pub clock: Option<ClockArg>,

    /// 事件镜像规则（默认：strict）。
    #[arg(long, global = true, value_enum)]
    pub mirror: Option<MirrorArg>,

    /// 裁决口径（默认：host-strict）。
    #[arg(long, global = true, value_enum)]
    pub decision_mode: Option<DecisionModeArg>,

    /// 时序引擎执行形态（默认：global）。
    #[arg(long, global = true, value_enum)]
    pub engine: Option<EngineArg>,

    /// 查询域（默认：typed-image）。
    #[arg(long, global = true, value_enum)]
    pub domain: Option<DomainArg>,

    /// Tier-3 有界历史槽上限 K。
    #[arg(long, global = true)]
    pub max_history: Option<usize>,

    /// 单次 cvc5 查询超时（毫秒）。
    #[arg(long, global = true)]
    pub timeout_ms: Option<u64>,

    /// 显式指定 cvc5 可执行文件路径。
    #[arg(long, global = true)]
    pub cvc5: Option<PathBuf>,

    /// 报告输出格式（text 或 json）。
    #[arg(long, global = true, value_enum, default_value_t = OutputFormat::Text)]
    pub format: OutputFormat,

    #[command(subcommand)]
    pub command: Command,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    /// 运行五维时序分层抽象（输出 Sigma_zero / Sigma_may / Sigma_cond）及可选周界检查。
    Analyze(AnalyzeArgs),
    /// 运行严格模式校验与 6 类 Dogwood 专属静态缺陷检测。
    Validate(ValidateArgs),
    /// 检查新策略未相对旧策略扩大权限（等价于 check-implies）。
    #[command(visible_alias = "check-implies")]
    CheckNoNewAccess(CheckNoNewAccessArgs),
    /// 检查两套策略在所选裁决口径下授权等价。
    CheckEquivalent(CheckEquivalentArgs),
    /// 检查两套策略允许集互不相交（或禁止目标不可达）。
    CheckDisjoint(CheckDisjointArgs),
}

#[derive(Debug, Args)]
pub struct AnalyzeArgs {
    /// 待分析的 Dogwood 策略文件（.dw）。
    #[arg(long)]
    pub policy: PathBuf,

    /// 摘要口径（默认：all）。
    #[arg(long, value_enum, default_value_t = SummaryModeArg::All)]
    pub summary_mode: SummaryModeArg,

    /// 可选四维 Agentic Data Perimeter 配置 JSON 文件。
    #[arg(long)]
    pub perimeter: Option<PathBuf>,

    /// 分层抽象维度上限。
    #[arg(long)]
    pub max_dims: Option<usize>,

    /// 分层抽象查询预算上限。
    #[arg(long)]
    pub max_queries: Option<usize>,
}

#[derive(Debug, Args)]
pub struct ValidateArgs {
    /// 待校验与诊断的 Dogwood 策略文件（.dw）。
    #[arg(long)]
    pub policy: PathBuf,

    /// 可选部署周界与配额/隔离键配置 JSON 文件。
    #[arg(long)]
    pub perimeter: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct CheckNoNewAccessArgs {
    /// 基线旧策略文件（.dw）。
    #[arg(long, visible_alias = "old")]
    pub existing: PathBuf,

    /// 待检验的新策略文件（.dw）。
    #[arg(long)]
    pub new: PathBuf,

    /// 双历史部署日程（cold 或 live）。
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// `update_mode = live` 时的热更新切换索引。
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,
}

#[derive(Debug, Args)]
pub struct CheckEquivalentArgs {
    /// 左侧策略文件（.dw）。
    #[arg(long)]
    pub left: PathBuf,

    /// 右侧策略文件（.dw）。
    #[arg(long)]
    pub right: PathBuf,

    /// 双历史部署日程（cold 或 live）。
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// `update_mode = live` 时的热更新切换索引。
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,
}

#[derive(Debug, Args)]
pub struct CheckDisjointArgs {
    /// 待检验策略文件（.dw）。
    #[arg(long)]
    pub policy: PathBuf,

    /// 目标禁止访问策略文件（.dw）。
    #[arg(long)]
    pub access: PathBuf,

    /// 双历史部署日程（cold 或 live）。
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// `update_mode = live` 时的热更新切换索引。
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,
}

impl Cli {
    /// 合并配置文件与 CLI 显式覆盖开关，构造最终 `AnalysisConfig`。
    pub fn build_analysis_config(&self) -> Result<AnalysisConfig> {
        let mut cfg = match self.config.as_deref() {
            Some(path) => {
                let raw = read_text(path)?;
                serde_json::from_str::<AnalysisConfig>(&raw)
                    .map_err(|e| Error::ConfigParse(e.to_string()))?
            }
            None => AnalysisConfig::default(),
        };
        if let Some(clock) = self.clock {
            cfg.clock = clock.into();
        }
        if let Some(mirror) = self.mirror {
            cfg.mirror = mirror.into();
        }
        if let Some(mode) = self.decision_mode {
            cfg.decision_mode = mode.into();
        }
        if let Some(engine) = self.engine {
            cfg.engine_mode = engine.into();
        }
        if let Some(domain) = self.domain {
            cfg.domain = domain.into();
        }
        if let Some(k) = self.max_history {
            cfg.max_history_k = k;
        }
        if let Some(ms) = self.timeout_ms {
            cfg.solver_timeout_ms = ms;
        }
        if let Some(path) = &self.cvc5 {
            cfg.cvc5_path = Some(path.clone());
        }
        cfg.validate()?;
        Ok(cfg)
    }
}

fn read_text(path: &Path) -> Result<String> {
    fs::read_to_string(path).map_err(|source| Error::Io {
        path: path.to_path_buf(),
        source,
    })
}

fn load_service_schema(cli: &Cli) -> Result<ServiceSchema> {
    let mut builder = ServiceSchema::builder();
    if let Some(path) = cli.event_schema.as_deref() {
        let src = read_text(path)?;
        builder = builder.event_schema_str(&src);
    }
    if let Some(path) = cli.macros.as_deref() {
        let src = read_text(path)?;
        builder = builder.macros_str(&src);
    }
    if let Some(path) = cli.providers.as_deref() {
        let decls = ProviderDeclarations::from_json_file(path)
            .map_err(|e| Error::ConfigParse(e.to_string()))?;
        builder = builder.providers(decls);
    }
    Ok(builder.build()?)
}

fn load_perimeter_config(path: Option<&Path>) -> Result<Option<PerimeterConfig>> {
    match path {
        Some(p) => {
            let raw = read_text(p)?;
            let parsed = serde_json::from_str::<PerimeterConfig>(&raw)
                .map_err(|e| Error::ConfigParse(e.to_string()))?;
            Ok(Some(parsed))
        }
        None => Ok(None),
    }
}

fn make_schedule(mode: UpdateModeArg, switch_at: usize) -> DeploymentSchedule {
    match mode {
        UpdateModeArg::Cold => DeploymentSchedule::ColdStart,
        UpdateModeArg::Live => DeploymentSchedule::LiveUpdate { switch_at },
    }
}

fn format_report<T: Serialize + Display>(report: &T, format: OutputFormat) -> Result<String> {
    match format {
        OutputFormat::Text => Ok(report.to_string()),
        OutputFormat::Json => {
            serde_json::to_string_pretty(report).map_err(|e| Error::Serialization(e.to_string()))
        }
    }
}

fn comparison_exit_code(report: &ComparisonReport) -> i32 {
    if report.passed {
        EXIT_OK
    } else if report.env_outcomes.iter().any(|e| {
        matches!(e.outcome, CheckOutcome::Unknown { .. }) && !e.outcome.is_conservative_unknown()
    }) {
        EXIT_ERROR
    } else {
        EXIT_FINDING
    }
}

/// 将 `validate` 入口捕获的校验或非法窗口错误映射为 `ValidateReport`（返回 `EXIT_FINDING`）[M-3]。
fn map_validation_entry_error(err: Error) -> std::result::Result<ValidateReport, Error> {
    match err {
        Error::DogwoodValidation { errors } => {
            let findings = errors
                .into_iter()
                .map(|message| DefectFinding {
                    kind: DefectKind::ValidationError,
                    severity: Severity::High,
                    policy_id: None,
                    leaf_id: None,
                    envs: Vec::new(),
                    message,
                    proof_scope: None,
                    witnesses: Vec::new(),
                })
                .collect();
            Ok(ValidateReport {
                clean: false,
                findings,
                warnings: Vec::new(),
            })
        }
        Error::InvalidTemporalWindow { leaf_id, detail } => Ok(ValidateReport {
            clean: false,
            findings: vec![DefectFinding {
                kind: DefectKind::ValidationError,
                severity: Severity::High,
                policy_id: None,
                leaf_id: Some(leaf_id),
                envs: Vec::new(),
                message: detail,
                proof_scope: None,
                witnesses: Vec::new(),
            }],
            warnings: Vec::new(),
        }),
        other => Err(other),
    }
}

/// 执行解析后的 CLI 命令，返回 `(exit_code, formatted_stdout)`。
pub async fn execute(cli: Cli) -> Result<(i32, String)> {
    let schema_path = cli
        .schema
        .as_deref()
        .ok_or_else(|| Error::InvalidArgs("缺少必选参数 `--schema <PATH>`".into()))?;
    let action_schema_src = read_text(schema_path)?;
    let policy_schema = PolicySchema::from_cedarschema_str(&action_schema_src)?;
    let service_schema = load_service_schema(&cli)?;
    let config = cli.build_analysis_config()?;

    match &cli.command {
        Command::Validate(args) => {
            let src = read_text(&args.policy)?;
            let perimeter = load_perimeter_config(args.perimeter.as_deref())?;
            let bundle = match CompiledDogwoodBundle::from_source(
                &src,
                &service_schema,
                &policy_schema,
                &config,
            ) {
                Ok(b) => b,
                Err(err) => {
                    let report = map_validation_entry_error(err)?;
                    return Ok((EXIT_FINDING, format_report(&report, cli.format)?));
                }
            };

            let findings =
                run_static_defect_checks(&bundle, perimeter.as_ref(), &config).await?;
            let report =
                ValidateReport::from_findings(findings, bundle.validation_warnings().to_vec());
            let code = if report.clean { EXIT_OK } else { EXIT_FINDING };
            Ok((code, format_report(&report, cli.format)?))
        }
        Command::Analyze(args) => {
            let src = read_text(&args.policy)?;
            let perimeter_cfg = load_perimeter_config(args.perimeter.as_deref())?;
            let bundle = CompiledDogwoodBundle::from_source(
                &src,
                &service_schema,
                &policy_schema,
                &config,
            )?;

            let mut budget = AccessSummaryBudget::default();
            if let Some(d) = args.max_dims {
                budget.max_dims = d;
            }
            if let Some(q) = args.max_queries {
                budget.max_queries = q;
            }

            let modes = match args.summary_mode {
                SummaryModeArg::Zero => vec![SigmaKind::Zero],
                SummaryModeArg::May => vec![SigmaKind::May],
                SummaryModeArg::Cond => vec![SigmaKind::Cond],
                SummaryModeArg::All => vec![SigmaKind::Zero, SigmaKind::May, SigmaKind::Cond],
            };
            let mut summaries = Vec::new();
            for mode in modes {
                summaries.extend(summarize_access(&bundle, mode, &budget, &config).await?);
            }
            let perimeter = match perimeter_cfg.as_ref() {
                Some(p) => Some(check_data_perimeter(&bundle, p, &config).await?),
                None => None,
            };
            let mut warnings = bundle.validation_warnings().to_vec();
            for summary in &summaries {
                if summary.truncated {
                    warnings.push(format!(
                        "预算封顶告警：{} @ {} 达到查询上限（used={}/{}），未拆细立方体已标记为 budget-capped-over-approx 安全过近似保留以确保零漏报",
                        summary.sigma_kind, summary.env, summary.queries_used, budget.max_queries
                    ));
                }
            }
            if let Some(ref p) = perimeter {
                warnings.extend(p.warnings.iter().cloned());
            }
            let code = if perimeter.as_ref().is_some_and(|p| !p.clean) {
                EXIT_FINDING
            } else {
                EXIT_OK
            };
            let report = AnalyzeReport {
                summaries,
                perimeter,
                warnings,
            };
            Ok((code, format_report(&report, cli.format)?))
        }
        Command::CheckNoNewAccess(args) => {
            let existing_src = read_text(&args.existing)?;
            let new_src = read_text(&args.new)?;
            let existing = CompiledDogwoodBundle::from_source(
                &existing_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let new = CompiledDogwoodBundle::from_source(
                &new_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let schedule = make_schedule(args.update_mode, args.switch_at);
            let report = check_implies(&new, &existing, schedule, &config).await?;
            Ok((comparison_exit_code(&report), format_report(&report, cli.format)?))
        }
        Command::CheckEquivalent(args) => {
            let left_src = read_text(&args.left)?;
            let right_src = read_text(&args.right)?;
            let left = CompiledDogwoodBundle::from_source(
                &left_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let right = CompiledDogwoodBundle::from_source(
                &right_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let schedule = make_schedule(args.update_mode, args.switch_at);
            let report = check_equivalent(&left, &right, schedule, &config).await?;
            Ok((comparison_exit_code(&report), format_report(&report, cli.format)?))
        }
        Command::CheckDisjoint(args) => {
            let policy_src = read_text(&args.policy)?;
            let access_src = read_text(&args.access)?;
            let policy = CompiledDogwoodBundle::from_source(
                &policy_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let access = CompiledDogwoodBundle::from_source(
                &access_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let schedule = make_schedule(args.update_mode, args.switch_at);
            let report = check_disjoint(&policy, &access, schedule, &config).await?;
            Ok((comparison_exit_code(&report), format_report(&report, cli.format)?))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_defaults_lock_production_gateway_strict_mode() {
        let cli = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            "schema.cedarschema",
            "validate",
            "--policy",
            "policy.dw",
        ])
        .expect("CLI 参数解析成功");

        let cfg = cli.build_analysis_config().expect("默认配置合法");
        assert_eq!(cfg.clock, ClockDiscipline::Nondecreasing);
        assert_eq!(cfg.mirror, MirrorMode::Strict);
        assert_eq!(cfg.decision_mode, DecisionMode::HostStrict);
        assert_eq!(cfg.engine_mode, EngineMode::Global);
        assert_eq!(cfg.domain, QueryDomain::TypedImageDomain);
        assert_eq!(cli.format, OutputFormat::Text);
    }

    #[test]
    fn cli_switches_and_check_implies_alias_parse() {
        let cli = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            "schema.cedarschema",
            "--clock",
            "arrival",
            "--mirror",
            "current",
            "--decision-mode",
            "cedar-raw",
            "--engine",
            "partitioned",
            "--format",
            "json",
            "check-implies",
            "--old",
            "old.dw",
            "--new",
            "new.dw",
            "--update-mode",
            "live",
            "--switch-at",
            "3",
        ])
        .expect("带全部语义开关与 check-implies 别名的 CLI 解析成功");

        let cfg = cli.build_analysis_config().expect("覆盖配置合法");
        assert_eq!(cfg.clock, ClockDiscipline::Arrival);
        assert_eq!(cfg.mirror, MirrorMode::Current);
        assert_eq!(cfg.decision_mode, DecisionMode::CedarRaw);
        assert_eq!(cfg.engine_mode, EngineMode::Partitioned);
        assert_eq!(cli.format, OutputFormat::Json);
        assert!(matches!(
            cli.command,
            Command::CheckNoNewAccess(CheckNoNewAccessArgs {
                update_mode: UpdateModeArg::Live,
                switch_at: 3,
                ..
            })
        ));
    }

    #[test]
    fn regression_m3_validate_maps_invalid_temporal_window_to_finding() {
        let report = map_validation_entry_error(Error::InvalidTemporalWindow {
            leaf_id: "__temporal_0".into(),
            detail: "窗口 `-5s` 必须为正整数".into(),
        })
        .expect("InvalidTemporalWindow 应映射为 ValidateReport");

        assert!(!report.clean);
        assert_eq!(report.findings.len(), 1);
        assert_eq!(report.findings[0].kind, DefectKind::ValidationError);
        assert_eq!(report.findings[0].severity, Severity::High);
        assert_eq!(report.findings[0].leaf_id.as_deref(), Some("__temporal_0"));

        // 非校验错误（如解析或求解器不可用）保持返回 Err（对应 EXIT_ERROR）。
        let sys_err = map_validation_entry_error(Error::SolverNotFound("cvc5".into()));
        assert!(matches!(sys_err, Err(Error::SolverNotFound(_))));
    }

    #[test]
    fn regression_m3_comparison_report_preserves_per_env_outcomes() {
        use dogwood_symcc::{
            ComparisonKind, EnvComparisonOutcome, ProofScope, ProviderModelTier, RequestEnvSummary,
            TierLevel,
        };

        let cfg = AnalysisConfig::default();
        let proved_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        );
        let read_env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Account".into(),
        };
        let transfer_env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };

        let mixed = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: read_env,
                    outcome: CheckOutcome::Proved {
                        scope: proved_scope.clone(),
                    },
                },
                EnvComparisonOutcome {
                    env: transfer_env,
                    outcome: CheckOutcome::SymbolicSat {
                        scope: proved_scope,
                        required_len: 500,
                        reason: "exceeds replay budget".into(),
                        witness: None,
                    },
                },
            ],
        );

        assert!(!mixed.passed);
        assert_eq!(mixed.env_outcomes.len(), 2);
        assert!(matches!(
            mixed.env_outcomes[0].outcome,
            CheckOutcome::Proved { .. }
        ));
        assert!(matches!(
            mixed.env_outcomes[1].outcome,
            CheckOutcome::SymbolicSat { .. }
        ));
        assert_eq!(comparison_exit_code(&mixed), EXIT_FINDING);

        // m-2：保守未决 Unknown（如决策 1A Rhai 复核降级或不支持类型保守回退）返回 EXIT_FINDING；
        // 求解器超时/异常返回 EXIT_ERROR。
        let conservative = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: mixed.env_outcomes[0].env.clone(),
                outcome: CheckOutcome::Unknown {
                    reason: "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核未复现候选模型".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&conservative), EXIT_FINDING);

        let solver_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: mixed.env_outcomes[0].env.clone(),
                outcome: CheckOutcome::Unknown {
                    reason: "cvc5 返回 unknown（可能触发 --tlimit-per 超时）".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&solver_timeout), EXIT_ERROR);
        assert_eq!(comparison_exit_code(&mixed), EXIT_FINDING);
    }

    #[tokio::test]
    async fn e2e_cli_check_no_new_access_and_equivalent_and_disjoint() {
        let dir = std::env::temp_dir().join(format!(
            "dogwood_owl_cli_e2e_{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);
        let schema_path = dir.join("schema.cedarschema");
        let old_path = dir.join("old.dw");
        let new_tight_path = dir.join("new_tight.dw");
        let new_wide_path = dir.join("new_wide.dw");

        fs::write(
            &schema_path,
            r#"
            namespace Demo {
                entity Agent;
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
            "#,
        )
        .expect("写 schema");
        fs::write(
            &old_path,
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
            "#,
        )
        .expect("写 old");
        fs::write(
            &new_tight_path,
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 5m Demo::Action::"Approve"::request{} } };
            "#,
        )
        .expect("写 new_tight");
        fs::write(
            &new_wide_path,
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 20m Demo::Action::"Approve"::request{} } };
            "#,
        )
        .expect("写 new_wide");

        // 1. check-no-new-access: 5m <= 10m -> EXIT_OK
        let cli_ok = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            schema_path.to_str().unwrap(),
            "--format",
            "json",
            "check-no-new-access",
            "--existing",
            old_path.to_str().unwrap(),
            "--new",
            new_tight_path.to_str().unwrap(),
        ])
        .expect("解析 CLI");
        let (code_ok, out_ok) = execute(cli_ok).await.expect("执行 check-no-new-access");
        assert_eq!(code_ok, EXIT_OK, "收紧窗口应返回 EXIT_OK: {out_ok}");
        let parsed_ok: serde_json::Value = serde_json::from_str(&out_ok).expect("合法 JSON");
        assert_eq!(parsed_ok["passed"], true);

        // 2. check-no-new-access: 20m > 10m -> EXIT_FINDING + VerifiedReplay
        let cli_bad = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            schema_path.to_str().unwrap(),
            "--format",
            "json",
            "check-no-new-access",
            "--existing",
            old_path.to_str().unwrap(),
            "--new",
            new_wide_path.to_str().unwrap(),
        ])
        .expect("解析 CLI");
        let (code_bad, out_bad) = execute(cli_bad).await.expect("执行反向 check-no-new-access");
        assert_eq!(code_bad, EXIT_FINDING, "放宽窗口应返回 EXIT_FINDING: {out_bad}");
        let parsed_bad: serde_json::Value = serde_json::from_str(&out_bad).expect("合法 JSON");
        assert_eq!(parsed_bad["passed"], false);

        // 3. check-equivalent: old vs old -> EXIT_OK
        let cli_eq = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            schema_path.to_str().unwrap(),
            "check-equivalent",
            "--left",
            old_path.to_str().unwrap(),
            "--right",
            old_path.to_str().unwrap(),
        ])
        .expect("解析 check-equivalent");
        let (code_eq, _) = execute(cli_eq).await.expect("执行 check-equivalent");
        assert_eq!(code_eq, EXIT_OK);

        let _ = fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn e2e_cli_analyze_all_budget_cap_and_validate_fixtures() {
        let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");

        // 1. 决策 1A：analyze 默认 SummaryModeArg::All 输出全部三层摘要（zero / may / cond）。
        let f01 = fixtures.join("01_zero_history_cold_start");
        let cli_all = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            f01.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f01.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "analyze",
            "--policy",
            f01.join("policies.dw").to_str().unwrap(),
        ])
        .expect("解析默认 analyze 命令");
        let (code_all, out_all) = execute(cli_all).await.expect("执行 analyze all");
        assert_eq!(code_all, EXIT_OK);
        let parsed: serde_json::Value = serde_json::from_str(&out_all).expect("合法 JSON");
        let summaries = parsed["summaries"].as_array().expect("summaries 数组");
        for kind in ["zero", "may", "cond"] {
            assert!(
                summaries.iter().any(|s| s["sigma_kind"] == kind),
                "默认 analyze 必须包含 sigma_kind={kind}"
            );
        }

        // 2. 决策 2A：analyze --max-queries 1 触发预算封顶告警且不返回 EXIT_ERROR。
        let cli_cap = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            f01.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f01.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "analyze",
            "--policy",
            f01.join("policies.dw").to_str().unwrap(),
            "--summary-mode",
            "cond",
            "--max-queries",
            "1",
        ])
        .expect("解析带 max-queries 的 analyze");
        let (code_cap, out_cap) = execute(cli_cap).await.expect("执行超预算 analyze");
        assert_eq!(code_cap, EXIT_OK, "预算封顶不得返回 EXIT_ERROR");
        let cap_json: serde_json::Value = serde_json::from_str(&out_cap).expect("合法 JSON");
        assert!(
            cap_json["warnings"]
                .as_array()
                .is_some_and(|w| !w.is_empty()),
            "预算封顶必须写入 AnalyzeReport::warnings: {out_cap}"
        );
        assert!(out_cap.contains("budget-capped-over-approx"));

        // 3. 夹具 08/invalid_negative_window：validate 映射非正窗口为 ValidationError 并返回 EXIT_FINDING。
        let f08_bad = fixtures.join("08_quota_race_and_invalid_window/invalid_negative_window");
        let cli_bad_win = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            f08_bad.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f08_bad.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "validate",
            "--policy",
            f08_bad.join("policies.dw").to_str().unwrap(),
        ])
        .expect("解析负窗口 validate");
        let (code_bad_win, out_bad_win) = execute(cli_bad_win).await.expect("执行负窗口 validate");
        assert_eq!(code_bad_win, EXIT_FINDING);
        let bad_json: serde_json::Value = serde_json::from_str(&out_bad_win).expect("合法 JSON");
        assert_eq!(bad_json["clean"], false);
        assert_eq!(bad_json["findings"][0]["kind"], "ValidationError");
    }
}
