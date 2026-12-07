use std::fmt::Display;
use std::fs;
use std::path::{Path, PathBuf};

use clap::{Args, Parser, Subcommand, ValueEnum};
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle, DecisionMode,
    DeploymentSchedule, EngineMode, Error, MirrorMode, PlatformContractConfig, QueryDomain, Result,
    check_disjoint, check_equivalent, check_implies, detect_policy_spelling_sensitivity,
};
use serde::Serialize;

use crate::perimeter::{
    PerimeterConfig, check_data_perimeter, run_static_defect_checks_with_warnings,
};
use crate::report::{
    AnalyzeReport, ComparisonReport, DefectFinding, DefectKind, PerimeterReport, Severity,
    ValidateReport, format_comparison_text,
};
use crate::sa::{
    AccessSummaryBudget, AccessSummaryResult, CeilingExportOptions, CubeStatus, MinimalityMode,
    SaTraceReport, SigmaKind, export_ceiling_with_options, summarize_access,
    summarize_access_with_trace, summarize_all_tiers, summarize_all_tiers_with_trace,
};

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
pub enum MinimalityModeArg {
    Domain,
    TargetAllow,
}

impl From<MinimalityModeArg> for MinimalityMode {
    fn from(value: MinimalityModeArg) -> Self {
        match value {
            MinimalityModeArg::Domain => Self::Domain,
            MinimalityModeArg::TargetAllow => Self::TargetAllow,
        }
    }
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

    /// 启用全部平台事件录入契约公理（请求-响应同键配对、单结果约束、唯一请求键）。
    #[arg(long, global = true)]
    pub platform_contract: bool,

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

    /// 将无时序条件的摘要导出为标准 Cedar `permit` 红线策略文件（`--summary-mode all` 时导出 `Sigma_may`）。
    #[arg(long)]
    pub export_ceiling: Option<PathBuf>,

    /// 将摘要导出为静态过近似 Cedar `permit` 红线策略文件（丢弃时序合取项并附注释）。
    #[arg(long)]
    pub export_static_ceiling: Option<PathBuf>,

    /// 声明为单亲层级的实体类型全名（可重复传入，经严格 1-hop 无环核验后生效）。
    #[arg(long = "single-parent")]
    pub single_parent: Vec<String>,

    /// 维度白名单键名（可重复传入；省略时分析全部提取维度）。
    #[arg(long = "focus-dim")]
    pub focus_dim: Vec<String>,

    /// 可选 BFS 追踪报告 JSON 输出路径。
    #[arg(long)]
    pub trace: Option<PathBuf>,

    /// M2 语义极小化剪枝域（domain 或 target-allow；默认：domain）。
    #[arg(long, value_enum)]
    pub minimality_mode: Option<MinimalityModeArg>,

    /// 禁用基于不可满足核（unsat core）的多轴定向 Refine。
    #[arg(long)]
    pub no_core_refine: bool,

    /// 禁用 Sigma_cond -> Sigma_may 零查询静态投影。
    #[arg(long)]
    pub no_may_projection: bool,

    /// 允许导出依赖 `--single-parent` 单亲层级前提假设的 Cedar 红线策略（默认拒绝）。
    #[arg(long)]
    pub allow_single_parent_assumptions: bool,

    /// 允许周界检查在无域窄化、非 `ContractOverApprox` 的有界 `Tier3BoundedK` 证明下返回退出码 0（默认返回 `EXIT_FINDING`）。
    #[arg(long)]
    pub allow_bounded_bmc: bool,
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

    /// 允许在无域窄化、非 `ContractOverApprox` 的有界 `Tier3BoundedK` 证明下返回退出码 0（默认返回 `EXIT_FINDING`）。
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

#[derive(Debug, Args)]
pub struct CheckEquivalentArgs {
    /// 左侧策略文件（.dw）；在 `--update-mode live` 下作为切换后新策略（校验 `(right -> left) == right`）。
    #[arg(long, visible_alias = "new")]
    pub left: PathBuf,

    /// 右侧策略文件（.dw）；在 `--update-mode live` 下作为切换前旧策略与基线对照策略（校验 `(right -> left) == right`）。
    #[arg(long, visible_alias = "old")]
    pub right: PathBuf,

    /// 双历史部署日程（cold 或 live）。
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// `update_mode = live` 时的热更新切换索引。
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,

    /// 允许在无域窄化、非 `ContractOverApprox` 的有界 `Tier3BoundedK` 证明下返回退出码 0（默认返回 `EXIT_FINDING`）。
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

#[derive(Debug, Args)]
pub struct CheckDisjointArgs {
    /// 待检验策略文件（.dw）。
    #[arg(long)]
    pub policy: PathBuf,

    /// 目标禁止访问策略文件（.dw）。
    #[arg(long)]
    pub access: PathBuf,

    /// 双历史部署日程（仅支持 cold；live 模式会误将禁止规约 `--access` 当作切换前旧策略，已禁用）。
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// 保留参数（仅 `cold` 模式有效）。
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,

    /// 允许在无域窄化、非 `ContractOverApprox` 的有界 `Tier3BoundedK` 证明下返回退出码 0（默认返回 `EXIT_FINDING`）。
    #[arg(long)]
    pub allow_bounded_bmc: bool,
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
        if self.platform_contract {
            cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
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

fn format_comparison_report(
    report: &ComparisonReport,
    spelling_sensitive: bool,
    format: OutputFormat,
) -> Result<String> {
    match format {
        OutputFormat::Text => Ok(format_comparison_text(report, spelling_sensitive)),
        OutputFormat::Json => {
            serde_json::to_string_pretty(report).map_err(|e| Error::Serialization(e.to_string()))
        }
    }
}

fn is_non_error_unknown(outcome: &CheckOutcome) -> bool {
    if outcome.is_conservative_unknown() {
        return true;
    }
    match outcome {
        CheckOutcome::Unknown { reason } => {
            let lower = reason.to_ascii_lowercase();
            let is_timeout_or_resource = lower.contains("timeout")
                || lower.contains("tlimit")
                || lower.contains("resourceout")
                || lower.contains("memout")
                || reason.contains("超时");
            !is_timeout_or_resource && (lower.contains("incomplete") || reason.contains("理论未决"))
        }
        _ => false,
    }
}

#[cfg_attr(not(test), allow(dead_code))]
fn comparison_exit_code(report: &ComparisonReport) -> i32 {
    comparison_exit_code_with_options(report, false)
}

fn comparison_exit_code_with_options(report: &ComparisonReport, allow_bounded_bmc: bool) -> i32 {
    if report.passed || (allow_bounded_bmc && report.all_proved_allowing_bounded()) {
        EXIT_OK
    } else if report.env_outcomes.iter().any(|e| {
        matches!(
            e.outcome,
            CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
        )
    }) {
        EXIT_FINDING
    } else if report.env_outcomes.iter().any(|e| {
        matches!(e.outcome, CheckOutcome::Unknown { .. }) && !is_non_error_unknown(&e.outcome)
    }) {
        EXIT_ERROR
    } else {
        EXIT_FINDING
    }
}

#[cfg_attr(not(test), allow(dead_code))]
fn perimeter_exit_code(perimeter: Option<&PerimeterReport>) -> i32 {
    perimeter_exit_code_with_options(perimeter, false)
}

fn perimeter_exit_code_with_options(
    perimeter: Option<&PerimeterReport>,
    allow_bounded_bmc: bool,
) -> i32 {
    let Some(report) = perimeter else {
        return EXIT_OK;
    };
    if report.clean || (allow_bounded_bmc && report.all_proved_allowing_bounded()) {
        EXIT_OK
    } else if report.violations.iter().any(|v| {
        matches!(
            v.outcome,
            CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
        )
    }) {
        EXIT_FINDING
    } else if report.violations.iter().any(|v| {
        matches!(v.outcome, CheckOutcome::Unknown { .. }) && !is_non_error_unknown(&v.outcome)
    }) {
        EXIT_ERROR
    } else {
        EXIT_FINDING
    }
}

fn format_truncation_warning(
    summary: &AccessSummaryResult,
    budget: &AccessSummaryBudget,
) -> String {
    let hit_timeout = summary.cubes.iter().any(|cube| {
        cube.note
            .as_deref()
            .is_some_and(|n| n.contains("求解器超时") || n.to_ascii_lowercase().contains("timeout"))
    });
    let has_budget_cap_note = summary.cubes.iter().any(|cube| {
        cube.note
            .as_deref()
            .is_some_and(|n| n.contains("max_queries"))
    });
    let has_unminimal_cube = summary.cubes.iter().any(|cube| !cube.semantically_minimal);
    let hit_query_budget = has_budget_cap_note
        || (summary.queries_used >= budget.max_queries && has_unminimal_cube && !hit_timeout);

    let mut causes = Vec::new();
    if hit_query_budget {
        causes.push(format!(
            "达到查询上限 max_queries（used={}/{}）",
            summary.queries_used, budget.max_queries
        ));
    }
    if hit_timeout {
        causes.push(format!(
            "求解器超时（used={}/{}）",
            summary.queries_used, budget.max_queries
        ));
    }
    if summary.dimensions.len() >= budget.max_dims {
        causes.push(format!(
            "达到维度上限 max_dims（kept={}/{}）",
            summary.dimensions.len(),
            budget.max_dims
        ));
    }
    if causes.is_empty() {
        causes.push(format!(
            "触发摘要截断（dims={}/{}, used={}/{}）",
            summary.dimensions.len(),
            budget.max_dims,
            summary.queries_used,
            budget.max_queries
        ));
    }

    let has_budget_capped_cube = summary
        .cubes
        .iter()
        .any(|cube| cube.status == CubeStatus::BudgetCappedOverApprox);
    let prefix = if hit_query_budget {
        "预算封顶告警"
    } else {
        "摘要截断告警"
    };
    let suffix = if has_budget_capped_cube {
        "未拆细立方体已标记为 budget-capped-over-approx 安全过近似保留以确保零漏报"
    } else {
        "已按安全过近似保留结果以确保零漏报"
    };

    format!(
        "{prefix}：{} @ {} {}，{suffix}",
        summary.sigma_kind,
        summary.env,
        causes.join("、"),
    )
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

            let (findings, defect_warnings) =
                run_static_defect_checks_with_warnings(&bundle, perimeter.as_ref(), &config)
                    .await?;
            let mut warnings = bundle.validation_warnings().to_vec();
            warnings.extend(defect_warnings);
            let report = ValidateReport::from_findings(findings, warnings);
            let code = if report.clean { EXIT_OK } else { EXIT_FINDING };
            Ok((code, format_report(&report, cli.format)?))
        }
        Command::Analyze(args) => {
            if args.summary_mode == SummaryModeArg::Zero
                && (args.export_ceiling.is_some() || args.export_static_ceiling.is_some())
            {
                return Err(Error::InvalidArgs(
                    "禁止将 `--summary-mode zero` 与 `--export-ceiling` / `--export-static-ceiling` 组合使用：SigmaKind::Zero 仅摘要空历史（长度 0），不满足全历史过近似定理 Allow(P) => Allow(ceiling)；请改用 `--summary-mode may`、`--summary-mode cond`（配合 `--export-static-ceiling`）或 `--summary-mode all`".into(),
                ));
            }
            let src = read_text(&args.policy)?;
            let perimeter_cfg = load_perimeter_config(args.perimeter.as_deref())?;
            let bundle =
                CompiledDogwoodBundle::from_source(&src, &service_schema, &policy_schema, &config)?;

            let mut budget = AccessSummaryBudget::default();
            if let Some(d) = args.max_dims {
                budget.max_dims = d;
            }
            if let Some(q) = args.max_queries {
                budget.max_queries = q;
            }
            if !args.focus_dim.is_empty() {
                budget.focus_dims = Some(args.focus_dim.clone());
            }
            if !args.single_parent.is_empty() {
                budget.single_parent_types = args.single_parent.clone();
            }
            if let Some(mode) = args.minimality_mode {
                budget.minimality_mode = mode.into();
            }
            if args.no_core_refine {
                budget.enable_core_guided_refine = false;
            }
            if args.no_may_projection {
                budget.enable_zero_query_may_projection = false;
            }

            let mut summaries = Vec::new();
            let mut trace_envs = Vec::new();
            if args.summary_mode == SummaryModeArg::All && budget.enable_zero_query_may_projection {
                if args.trace.is_some() {
                    let (all_res, all_trace) =
                        summarize_all_tiers_with_trace(&bundle, &budget, &config).await?;
                    summaries.extend(all_res);
                    trace_envs.extend(all_trace.envs);
                } else {
                    summaries.extend(summarize_all_tiers(&bundle, &budget, &config).await?);
                }
            } else {
                let modes = match args.summary_mode {
                    SummaryModeArg::Zero => vec![SigmaKind::Zero],
                    SummaryModeArg::May => vec![SigmaKind::May],
                    SummaryModeArg::Cond => vec![SigmaKind::Cond],
                    SummaryModeArg::All => vec![SigmaKind::Zero, SigmaKind::May, SigmaKind::Cond],
                };
                for mode in modes {
                    if args.trace.is_some() {
                        let (mode_res, mode_trace) =
                            summarize_access_with_trace(&bundle, mode, &budget, &config).await?;
                        summaries.extend(mode_res);
                        trace_envs.extend(mode_trace.envs);
                    } else {
                        summaries.extend(summarize_access(&bundle, mode, &budget, &config).await?);
                    }
                }
            }
            if let Some(path) = args.export_ceiling.as_deref() {
                let target: Vec<_> = if args.summary_mode == SummaryModeArg::All {
                    summaries
                        .iter()
                        .filter(|s| s.sigma_kind == SigmaKind::May)
                        .cloned()
                        .collect()
                } else {
                    summaries.clone()
                };
                let ceiling_text = export_ceiling_with_options(
                    &target,
                    Some(bundle.augmented_schema()),
                    CeilingExportOptions {
                        project_temporal: false,
                        allow_single_parent_axioms: args.allow_single_parent_assumptions,
                        require_partial_store_soundness: false,
                    },
                )?;
                fs::write(path, ceiling_text).map_err(|source| Error::Io {
                    path: path.to_path_buf(),
                    source,
                })?;
            }
            if let Some(path) = args.export_static_ceiling.as_deref() {
                let target: Vec<_> = if args.summary_mode == SummaryModeArg::All {
                    summaries
                        .iter()
                        .filter(|s| s.sigma_kind == SigmaKind::Cond)
                        .cloned()
                        .collect()
                } else {
                    summaries.clone()
                };
                let ceiling_text = export_ceiling_with_options(
                    &target,
                    Some(bundle.augmented_schema()),
                    CeilingExportOptions {
                        project_temporal: true,
                        allow_single_parent_axioms: args.allow_single_parent_assumptions,
                        require_partial_store_soundness: false,
                    },
                )?;
                fs::write(path, ceiling_text).map_err(|source| Error::Io {
                    path: path.to_path_buf(),
                    source,
                })?;
            }
            if let Some(path) = args.trace.as_deref() {
                let trace_report = SaTraceReport { envs: trace_envs };
                let trace_json = serde_json::to_string_pretty(&trace_report)
                    .map_err(|e| Error::Serialization(e.to_string()))?;
                fs::write(path, trace_json).map_err(|source| Error::Io {
                    path: path.to_path_buf(),
                    source,
                })?;
            }
            let perimeter = match perimeter_cfg.as_ref() {
                Some(p) => Some(check_data_perimeter(&bundle, p, &config).await?),
                None => None,
            };
            let mut warnings = bundle.validation_warnings().to_vec();
            for summary in &summaries {
                if summary.truncated {
                    warnings.push(format_truncation_warning(summary, &budget));
                }
            }
            if let Some(ref p) = perimeter {
                warnings.extend(p.warnings.iter().cloned());
            }
            let code = perimeter_exit_code_with_options(perimeter.as_ref(), args.allow_bounded_bmc);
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
            let spelling_sensitive = detect_policy_spelling_sensitivity(&new)
                || detect_policy_spelling_sensitivity(&existing);
            Ok((
                comparison_exit_code_with_options(&report, args.allow_bounded_bmc),
                format_comparison_report(&report, spelling_sensitive, cli.format)?,
            ))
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
            let spelling_sensitive = detect_policy_spelling_sensitivity(&left)
                || detect_policy_spelling_sensitivity(&right);
            Ok((
                comparison_exit_code_with_options(&report, args.allow_bounded_bmc),
                format_comparison_report(&report, spelling_sensitive, cli.format)?,
            ))
        }
        Command::CheckDisjoint(args) => {
            if args.update_mode == UpdateModeArg::Live {
                return Err(Error::InvalidArgs(
                    "`check-disjoint` 不支持 `--update-mode live`：双包热更新日程会将禁止访问规约 `--access` 当作切换前线上旧策略运行；请改用 `--update-mode cold`，分别对切换前旧策略与切换后新策略执行 `check-disjoint`".into(),
                ));
            }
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
            let spelling_sensitive = detect_policy_spelling_sensitivity(&policy)
                || detect_policy_spelling_sensitivity(&access);
            Ok((
                comparison_exit_code_with_options(&report, args.allow_bounded_bmc),
                format_comparison_report(&report, spelling_sensitive, cli.format)?,
            ))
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
        let proved_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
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
        let dir = std::env::temp_dir().join(format!("dogwood_owl_cli_e2e_{}", std::process::id()));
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
        let (code_bad, out_bad) = execute(cli_bad)
            .await
            .expect("执行反向 check-no-new-access");
        assert_eq!(
            code_bad, EXIT_FINDING,
            "放宽窗口应返回 EXIT_FINDING: {out_bad}"
        );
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

    #[tokio::test]
    async fn e2e_cli_analyze_export_ceiling_static_ceiling_and_trace() {
        let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
        let f01 = fixtures.join("01_zero_history_cold_start");
        let pid = std::process::id();
        let tmp = std::env::temp_dir();
        let ceiling_path = tmp.join(format!("dw_owl_cli_ceiling_{pid}.cedar"));
        let static_ceiling_path = tmp.join(format!("dw_owl_cli_static_ceiling_{pid}.cedar"));
        let trace_path = tmp.join(format!("dw_owl_cli_trace_{pid}.json"));

        let cli = Cli::try_parse_from([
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
            "all",
            "--export-ceiling",
            ceiling_path.to_str().unwrap(),
            "--export-static-ceiling",
            static_ceiling_path.to_str().unwrap(),
            "--trace",
            trace_path.to_str().unwrap(),
        ])
        .expect("解析带 ceiling/trace 的 analyze");

        let (code, _) = execute(cli).await.expect("执行带 ceiling/trace 的 analyze");
        assert_eq!(code, EXIT_OK);

        let ceiling_src = fs::read_to_string(&ceiling_path).expect("读取 ceiling 文件");
        let static_src =
            fs::read_to_string(&static_ceiling_path).expect("读取 static ceiling 文件");
        let trace_src = fs::read_to_string(&trace_path).expect("读取 trace 文件");
        let _ = fs::remove_file(&ceiling_path);
        let _ = fs::remove_file(&static_ceiling_path);
        let _ = fs::remove_file(&trace_path);

        assert!(ceiling_src.contains("permit("));
        assert!(static_src.contains("temporal guard over-approximated:"));
        let trace_val: serde_json::Value =
            serde_json::from_str(&trace_src).expect("合法 trace JSON");
        assert!(
            trace_val["envs"]
                .as_array()
                .is_some_and(|envs| !envs.is_empty())
        );

        // --single-parent 与 --focus-dim 重复参数解析校验。
        let parsed = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            "a.cedarschema",
            "analyze",
            "--policy",
            "p.dw",
            "--single-parent",
            "Demo::Org",
            "--single-parent",
            "Demo::Team",
            "--focus-dim",
            "principal",
            "--focus-dim",
            "context.input.vpc",
        ])
        .expect("解析 --single-parent 与 --focus-dim");
        let Command::Analyze(a) = parsed.command else {
            panic!("预期 Analyze 子命令");
        };
        assert_eq!(a.single_parent, vec!["Demo::Org", "Demo::Team"]);
        assert_eq!(a.focus_dim, vec!["principal", "context.input.vpc"]);
    }

    #[test]
    fn truncation_warning_distinguishes_max_dims_timeout_and_query_budget() {
        use std::collections::BTreeMap;

        use dogwood_symcc::RequestEnvSummary;

        use crate::sa::SummaryCube;

        let env = RequestEnvSummary {
            principal: "Demo::User".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Doc".into(),
        };
        let budget = AccessSummaryBudget {
            max_dims: 1,
            max_queries: 10,
            ..AccessSummaryBudget::default()
        };

        let dim_sum = AccessSummaryResult {
            env: env.clone(),
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal.org_id".into()],
            cubes: Vec::new(),
            queries_used: 3,
            truncated: true,
            global_minimality_certified: false,
            proof_scope: None,
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: None,
        };
        let dim_msg = format_truncation_warning(&dim_sum, &budget);
        assert!(dim_msg.contains("max_dims"));
        assert!(!dim_msg.contains("达到查询上限"));

        let timeout_sum = AccessSummaryResult {
            cubes: vec![SummaryCube {
                static_predicates: BTreeMap::new(),
                static_cedar_exprs: BTreeMap::new(),
                temporal_predicates: BTreeMap::new(),
                status: CubeStatus::BudgetCappedOverApprox,
                semantically_minimal: false,
                witnesses: Vec::new(),
                note: Some("求解器超时，安全过近似保留: solver timeout".into()),
            }],
            queries_used: 2,
            ..dim_sum.clone()
        };
        let timeout_msg = format_truncation_warning(&timeout_sum, &budget);
        assert!(timeout_msg.contains("求解器超时"));
        assert!(!timeout_msg.contains("达到查询上限"));

        let budget_sum = AccessSummaryResult {
            cubes: vec![SummaryCube {
                static_predicates: BTreeMap::new(),
                static_cedar_exprs: BTreeMap::new(),
                temporal_predicates: BTreeMap::new(),
                status: CubeStatus::BudgetCappedOverApprox,
                semantically_minimal: false,
                witnesses: Vec::new(),
                note: Some("查询达到 max_queries 上限，安全过近似保留".into()),
            }],
            queries_used: 10,
            ..dim_sum
        };
        let budget_msg = format_truncation_warning(&budget_sum, &budget);
        assert!(budget_msg.contains("达到查询上限"));
        assert!(budget_msg.contains("budget-capped-over-approx"));
    }

    #[test]
    fn s35_truncation_warning_reports_both_max_queries_and_max_dims() {
        use std::collections::BTreeMap;

        use dogwood_symcc::RequestEnvSummary;

        use crate::sa::SummaryCube;

        let env = RequestEnvSummary {
            principal: "Demo::User".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Doc".into(),
        };
        let tight_budget = AccessSummaryBudget {
            max_dims: 1,
            max_queries: 10,
            ..AccessSummaryBudget::default()
        };
        let both_sum = AccessSummaryResult {
            env,
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal.org_id".into()],
            cubes: vec![SummaryCube {
                static_predicates: BTreeMap::new(),
                static_cedar_exprs: BTreeMap::new(),
                temporal_predicates: BTreeMap::new(),
                status: CubeStatus::BudgetCappedOverApprox,
                semantically_minimal: false,
                witnesses: Vec::new(),
                note: Some("查询达到 max_queries 上限，安全过近似保留".into()),
            }],
            queries_used: 10,
            truncated: true,
            global_minimality_certified: false,
            proof_scope: None,
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: None,
        };
        let both_msg = format_truncation_warning(&both_sum, &tight_budget);
        assert!(
            both_msg.contains("max_queries"),
            "缺少 max_queries: {both_msg}"
        );
        assert!(
            both_msg.contains("达到查询上限"),
            "缺少查询上限说明: {both_msg}"
        );
        assert!(
            both_msg.contains("max_dims"),
            "同时触顶时不得吞掉 max_dims: {both_msg}"
        );

        let wide_dim_budget = AccessSummaryBudget {
            max_dims: 4,
            ..tight_budget
        };
        let queries_only_msg = format_truncation_warning(&both_sum, &wide_dim_budget);
        assert!(queries_only_msg.contains("max_queries"));
        assert!(!queries_only_msg.contains("max_dims"));
    }

    #[test]
    fn s35_perimeter_exit_code_distinguishes_unknown_only_from_confirmed_findings() {
        use std::collections::BTreeMap;

        use dogwood_symcc::{
            ProofScope, ProviderModelTier, RequestEnvSummary, TierLevel, TraceWitness,
            WitnessStatus,
        };

        use crate::report::{PerimeterDimension, PerimeterViolation};

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Exfil""#.into(),
            resource: "Demo::Doc".into(),
        };
        assert_eq!(perimeter_exit_code(None), EXIT_OK);

        let clean = PerimeterReport {
            clean: true,
            violations: Vec::new(),
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&clean)), EXIT_OK);

        let unknown_violation = PerimeterViolation {
            dimension: PerimeterDimension::Flow,
            env: env.clone(),
            message: "solver timeout".into(),
            outcome: CheckOutcome::Unknown {
                reason: "cvc5 timeout".into(),
            },
        };
        let unknown_only = PerimeterReport {
            clean: false,
            violations: vec![unknown_violation.clone()],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&unknown_only)), EXIT_ERROR);

        let confirmed_cex = PerimeterReport {
            clean: false,
            violations: vec![
                unknown_violation.clone(),
                PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env.clone(),
                    message: "outside CIDR".into(),
                    outcome: CheckOutcome::Counterexample {
                        witness: TraceWitness {
                            status: WitnessStatus::VerifiedReplay,
                            schedule: DeploymentSchedule::ColdStart,
                            events: Vec::new(),
                            entities: Vec::new(),
                            provider_observations: BTreeMap::new(),
                            verdicts: Vec::new(),
                        },
                    },
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&confirmed_cex)), EXIT_FINDING);

        let scope = ProofScope::from_config(
            &AnalysisConfig::default(),
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let mixed_symbolic = PerimeterReport {
            clean: false,
            violations: vec![
                unknown_violation,
                PerimeterViolation {
                    dimension: PerimeterDimension::Flow,
                    env,
                    message: "symbolic violation".into(),
                    outcome: CheckOutcome::SymbolicSat {
                        scope,
                        required_len: 500,
                        reason: "over replay budget".into(),
                        witness: None,
                    },
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&mixed_symbolic)), EXIT_FINDING);
    }

    #[test]
    fn m9_exit_codes_handle_conservative_unknown_and_mixed_cex_timeout() {
        use std::collections::BTreeMap;

        use dogwood_symcc::{
            ComparisonKind, EnvComparisonOutcome, ProofScope, ProviderModelTier, RequestEnvSummary,
            TierLevel, TraceWitness, WitnessStatus,
        };

        use crate::report::{PerimeterDimension, PerimeterViolation};

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };
        let conservative_unknown = CheckOutcome::Unknown {
            reason: "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核未复现候选模型"
                .into(),
        };
        let timeout_unknown = CheckOutcome::Unknown {
            reason: "cvc5 返回 unknown（可能触发 --tlimit-per 超时）".into(),
        };
        let cex = CheckOutcome::Counterexample {
            witness: TraceWitness {
                status: WitnessStatus::VerifiedReplay,
                schedule: DeploymentSchedule::ColdStart,
                events: Vec::new(),
                entities: Vec::new(),
                provider_observations: BTreeMap::new(),
                verdicts: Vec::new(),
            },
        };
        let scope = ProofScope::from_config(
            &AnalysisConfig::default(),
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let sym_sat = CheckOutcome::SymbolicSat {
            scope: scope.clone(),
            required_len: 500,
            reason: "exceeds replay budget".into(),
            witness: None,
        };
        let proved = CheckOutcome::Proved { scope };

        let conservative_only_perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env: env.clone(),
                message: "conservative unknown".into(),
                outcome: conservative_unknown.clone(),
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code(Some(&conservative_only_perim)),
            EXIT_FINDING
        );

        let mixed_unknown_perim = PerimeterReport {
            clean: false,
            violations: vec![
                PerimeterViolation {
                    dimension: PerimeterDimension::Flow,
                    env: env.clone(),
                    message: "timeout".into(),
                    outcome: timeout_unknown.clone(),
                },
                PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env.clone(),
                    message: "conservative".into(),
                    outcome: conservative_unknown.clone(),
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&mixed_unknown_perim)), EXIT_ERROR);

        let mixed_cex_and_unknown_perim = PerimeterReport {
            clean: false,
            violations: vec![
                PerimeterViolation {
                    dimension: PerimeterDimension::Flow,
                    env: env.clone(),
                    message: "timeout".into(),
                    outcome: timeout_unknown.clone(),
                },
                PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env.clone(),
                    message: "conservative".into(),
                    outcome: conservative_unknown.clone(),
                },
                PerimeterViolation {
                    dimension: PerimeterDimension::Identity,
                    env: env.clone(),
                    message: "confirmed cex".into(),
                    outcome: cex.clone(),
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code(Some(&mixed_cex_and_unknown_perim)),
            EXIT_FINDING
        );

        let cex_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: cex,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&cex_and_timeout), EXIT_FINDING);

        let sym_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: sym_sat,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&sym_and_timeout), EXIT_FINDING);

        let proved_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: proved.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown.clone(),
                },
            ],
        );
        assert_eq!(comparison_exit_code(&proved_and_timeout), EXIT_ERROR);

        let conservative_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: conservative_unknown.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&conservative_and_timeout), EXIT_ERROR);

        let proved_and_conservative = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: proved,
                },
                EnvComparisonOutcome {
                    env,
                    outcome: conservative_unknown,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&proved_and_conservative), EXIT_FINDING);
    }

    #[tokio::test]
    async fn p0_8_p0_12_p0_2_p0_4_cli_exit_codes_and_guards() {
        use std::collections::BTreeMap;

        use dogwood_symcc::{
            ComparisonKind, EnvComparisonOutcome, ProofScope, ProviderModelTier, RequestEnvSummary,
            TierLevel,
        };

        use crate::report::{PerimeterDimension, PerimeterViolation};

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };
        let cfg = AnalysisConfig::default();

        // 1. 有界 Tier3BoundedK：默认 EXIT_FINDING，启用 --allow-bounded-bmc 后返回 EXIT_OK。
        let bounded_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(2));
        let bounded_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: bounded_scope.clone(),
                },
            }],
        );
        assert!(!bounded_report.passed);
        assert!(bounded_report.inconclusive);
        assert_eq!(
            comparison_exit_code_with_options(&bounded_report, false),
            EXIT_FINDING
        );
        assert_eq!(
            comparison_exit_code_with_options(&bounded_report, true),
            EXIT_OK
        );

        let bounded_perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env: env.clone(),
                message: "Inconclusive bounded proof".into(),
                outcome: CheckOutcome::Proved {
                    scope: bounded_scope,
                },
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code_with_options(Some(&bounded_perim), false),
            EXIT_FINDING
        );
        assert_eq!(
            perimeter_exit_code_with_options(Some(&bounded_perim), true),
            EXIT_OK
        );

        // 2. 域窄化（RequestDomain）与 ContractOverApprox：即便启用 --allow-bounded-bmc 仍返回 EXIT_FINDING。
        let narrowed_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let narrowed_scope = ProofScope::from_config(
            &narrowed_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let narrowed_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Equivalent,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: narrowed_scope.clone(),
                },
            }],
        );
        assert_eq!(
            comparison_exit_code_with_options(&narrowed_report, false),
            EXIT_FINDING
        );
        assert_eq!(
            comparison_exit_code_with_options(&narrowed_report, true),
            EXIT_FINDING
        );

        let narrowed_perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Identity,
                env: env.clone(),
                message: "Inconclusive narrowed domain".into(),
                outcome: CheckOutcome::Proved {
                    scope: narrowed_scope,
                },
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code_with_options(Some(&narrowed_perim), true),
            EXIT_FINDING
        );

        let contract_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ContractOverApprox,
            TierLevel::Tier2ExactDecidable,
        );
        let contract_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Disjoint,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: contract_scope,
                },
            }],
        );
        assert_eq!(
            comparison_exit_code_with_options(&contract_report, false),
            EXIT_FINDING
        );
        assert_eq!(
            comparison_exit_code_with_options(&contract_report, true),
            EXIT_FINDING
        );

        // 3. P4-5：理论未决 incomplete 映射为 EXIT_FINDING；timeout / resourceout 保持 EXIT_ERROR。
        let incomplete_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Unknown {
                    reason: "cvc5 returned unknown (:reason-unknown incomplete)".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&incomplete_report), EXIT_FINDING);

        let resourceout_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env,
                outcome: CheckOutcome::Unknown {
                    reason: "cvc5 返回 unknown（:reason-unknown = resourceout，可能触发 --tlimit-per 超时）".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&resourceout_report), EXIT_ERROR);

        // 4. 新 CLI 选项与别名解析检查。
        let parsed_eq = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            "s.cedarschema",
            "check-equivalent",
            "--new",
            "new.dw",
            "--old",
            "old.dw",
            "--update-mode",
            "live",
            "--allow-bounded-bmc",
        ])
        .expect("check-equivalent --new/--old/--allow-bounded-bmc");
        assert!(matches!(
            parsed_eq.command,
            Command::CheckEquivalent(CheckEquivalentArgs {
                allow_bounded_bmc: true,
                update_mode: UpdateModeArg::Live,
                ..
            })
        ));

        let parsed_analyze = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            "s.cedarschema",
            "analyze",
            "--policy",
            "p.dw",
            "--allow-single-parent-assumptions",
            "--allow-bounded-bmc",
        ])
        .expect("analyze new flags");
        assert!(matches!(
            parsed_analyze.command,
            Command::Analyze(AnalyzeArgs {
                allow_single_parent_assumptions: true,
                allow_bounded_bmc: true,
                ..
            })
        ));

        // 5. P0-2：拒绝 --summary-mode zero 搭配 --export-ceiling / --export-static-ceiling。
        let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
        let f01 = fixtures.join("01_zero_history_cold_start");
        let schema_str = f01
            .join("actions.cedarschema")
            .to_str()
            .unwrap()
            .to_string();
        let events_str = f01.join("events.dwschema").to_str().unwrap().to_string();
        let policy_str = f01.join("policies.dw").to_str().unwrap().to_string();
        let dummy_out = std::env::temp_dir()
            .join(format!("dw_owl_zero_ceiling_{}.cedar", std::process::id()))
            .to_str()
            .unwrap()
            .to_string();

        for flag in ["--export-ceiling", "--export-static-ceiling"] {
            let cli_zero = Cli::try_parse_from([
                "dogwood-owl",
                "--schema",
                &schema_str,
                "--event-schema",
                &events_str,
                "analyze",
                "--policy",
                &policy_str,
                "--summary-mode",
                "zero",
                flag,
                &dummy_out,
            ])
            .expect("parse zero ceiling");
            let err = execute(cli_zero)
                .await
                .expect_err("zero summary mode must reject ceiling export");
            assert!(
                matches!(err, Error::InvalidArgs(_)),
                "expected InvalidArgs for {flag}, got: {err:?}"
            );
        }

        // 6. P0-4：check-disjoint 拒绝 --update-mode live，防止将 --access 作为切换前旧策略运行。
        let cli_disjoint_live = Cli::try_parse_from([
            "dogwood-owl",
            "--schema",
            &schema_str,
            "--event-schema",
            &events_str,
            "check-disjoint",
            "--policy",
            &policy_str,
            "--access",
            &policy_str,
            "--update-mode",
            "live",
            "--switch-at",
            "1",
        ])
        .expect("parse check-disjoint live");
        let err = execute(cli_disjoint_live)
            .await
            .expect_err("check-disjoint --update-mode live must be rejected");
        assert!(matches!(err, Error::InvalidArgs(_)), "got: {err:?}");
    }
}
