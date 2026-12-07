use std::fmt;
use std::path::PathBuf;

use cedar_policy::RequestEnv;
use dogwood_language::MirrorRule;
use serde::{Deserialize, Serialize};
use thiserror::Error;

pub type Result<T> = std::result::Result<T, Error>;

/// 核心符号编译、求解与重放错误。
#[derive(Debug, Error)]
pub enum Error {
    #[error("读取文件失败 {path}: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("Dogwood 前端解析或 lowering 失败: {0}")]
    DogwoodFrontend(String),

    #[error("Dogwood 策略校验失败（共 {} 项）:\n{}", errors.len(), errors.join("\n"))]
    DogwoodValidation { errors: Vec<String> },

    #[error("时序叶 `{leaf_id}` 窗口非法: {detail}")]
    InvalidTemporalWindow { leaf_id: String, detail: String },

    #[error("配置解析或校验失败: {0}")]
    ConfigParse(String),

    #[error("无效参数: {0}")]
    InvalidArgs(String),

    #[error("未找到 cvc5 可执行文件: {0}")]
    SolverNotFound(String),

    #[error("Cedar 符号编译或求解失败: {0}")]
    Symcc(#[source] Box<cedar_policy_symcc::err::Error>),

    #[error("序列化或反序列化失败: {0}")]
    Serialization(String),

    #[error("原生重放核验失配（第 {step} 步）: {detail}")]
    ReplayMismatch { step: usize, detail: String },

    #[error("Schema 未声明任何可适用的 RequestEnv")]
    EmptyRequestEnvs,
}

impl Error {
    /// 底层 SMT 求解器是否返回 `unknown`（例如触发 `--tlimit-per` 超时）。
    pub fn is_solver_unknown(&self) -> bool {
        matches!(
            self,
            Self::Symcc(inner)
                if matches!(inner.as_ref(), cedar_policy_symcc::err::Error::SolverUnknown)
        )
    }
}

impl From<cedar_policy_symcc::err::Error> for Error {
    fn from(err: cedar_policy_symcc::err::Error) -> Self {
        Self::Symcc(Box::new(err))
    }
}

impl From<dogwood_language::Error> for Error {
    fn from(err: dogwood_language::Error) -> Self {
        Self::DogwoodFrontend(err.to_string())
    }
}

/// 时间戳约束纪律（默认生产网关模式：`Nondecreasing`）。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClockDiscipline {
    /// 允许同秒多点，禁止时间倒退（默认）。
    #[default]
    Nondecreasing,
    /// 按接收次序保留原始时间戳，允许乱序。
    Arrival,
    /// 相邻已录入点严格递增至少 1 tick。
    StrictTicks,
}

impl fmt::Display for ClockDiscipline {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Nondecreasing => f.write_str("nondecreasing"),
            Self::Arrival => f.write_str("arrival"),
            Self::StrictTicks => f.write_str("strict-ticks"),
        }
    }
}

/// 事件镜像与 pin 校验模式（默认生产网关模式：`Strict`）。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MirrorMode {
    /// 严格镜像规则，对应 `dogwood_language::MirrorRule::Strict`（默认）。
    #[default]
    Strict,
    /// 允许请求侧缺席时保留已记录镜像值，对应 `MirrorRule::Current`。
    Current,
    /// 跳过 pin 与镜像检查，对应 `MirrorRule::Unchecked`。
    Unchecked,
}

impl MirrorMode {
    /// 转换为原生 `dogwood_language::MirrorRule`。
    pub fn as_mirror_rule(self) -> MirrorRule {
        match self {
            Self::Strict => MirrorRule::Strict,
            Self::Current => MirrorRule::Current,
            Self::Unchecked => MirrorRule::Unchecked,
        }
    }
}

impl From<MirrorMode> for MirrorRule {
    fn from(value: MirrorMode) -> Self {
        value.as_mirror_rule()
    }
}

impl fmt::Display for MirrorMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Strict => f.write_str("strict"),
            Self::Current => f.write_str("current"),
            Self::Unchecked => f.write_str("unchecked"),
        }
    }
}

/// 裁决口径（默认生产网关模式：`HostStrict`）。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DecisionMode {
    /// 宿主 fail-closed 口径：$A_v^{\rm strict} = A_v^{\rm raw} \land \neg \mathrm{Err}_v$（默认）。
    #[default]
    HostStrict,
    /// 原生 Cedar 跳过报错规则口径：$A_v^{\rm raw} = G_v \land C_v$。
    CedarRaw,
}

impl fmt::Display for DecisionMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::HostStrict => f.write_str("host-strict"),
            Self::CedarRaw => f.write_str("cedar-raw"),
        }
    }
}

/// 时序引擎执行形态（默认 `Global`）。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum EngineMode {
    /// 全局迹 + 相对化叶 `temporal_fields()`（默认）。
    #[default]
    Global,
    /// 按 `partition_keys()` 物理分区 + 去序规范化后的 `nonrelativized_temporal_fields()`。
    Partitioned,
}

impl fmt::Display for EngineMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Global => f.write_str("global"),
            Self::Partitioned => f.write_str("partitioned"),
        }
    }
}

/// 形式化查询域 $\Omega$（对应数学规范 §1.1）。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum QueryDomain {
    /// 转换后的 Cedar 请求与实体处于符号编译的良构像内（默认）。
    #[default]
    TypedImageDomain,
    /// 当前事件、scope、未提升请求与原生实体构建通过检查。
    RequestDomain,
    /// 容纳全部最终决策提交，包含因坏数据触发 Deny 的提交。
    SubmitDomain,
}

impl fmt::Display for QueryDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TypedImageDomain => f.write_str("typed-image"),
            Self::RequestDomain => f.write_str("request"),
            Self::SubmitDomain => f.write_str("submit"),
        }
    }
}

/// 默认物理历史长度防回绕上界 $M_{\rm phys} = 2^{62} - 1$。
///
/// 在 64 位目标平台上，每条具体 `dogwood_language::Event` 至少占用 4 字节，
/// 因此 $2^{62}$ 条事件超出 64 位有符号分配空间（`isize::MAX`）。
pub const DEFAULT_MAX_PHYS_HISTORY: u64 = (1u64 << 62) - 1;

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<dogwood_language::Event>() >= 4);

/// Tier-2 扁平重数、可判定时序路由与 Provider 求解配置（落实 P0–P5 统一裁决）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Tier2Config {
    /// 启用 $1 \to d \to J$ 惰性重数槽加宽策略。
    pub lazy_slot_widening: bool,
    /// 物理历史长度防回绕上界 $M_{\rm phys}$（须满足 $M_{\rm phys} + 1 \le \mathrm{i64::MAX}$）。
    pub max_phys_history: u64,
    /// 历史配置字段（仅为兼容旧 JSON 配置保留；不再执行不健全的 `max_abs_literal + 1` 幅值收缩）。
    pub shrink_delta_from_literals: bool,
    /// 启用经完备化守卫核验的整数凸箱求和槽界快路径 $J_{\rm box} = \sum_C (s_C + 1)$。
    pub enable_convex_box_bound: bool,
    /// 无记忆左部片段 $\mathcal{F}_{\rm mem0}$ 自动升格 Tier-2 的完备历史长度上限（超出时安全回退 Tier-3）。
    pub mem0_complete_k_cap: usize,
    /// 启用扁平大阈值 `count_distinct_within` 的事件可具体化 BAPA 匿名值池后端。
    pub enable_bapa_distinct: bool,
    /// 启用单调时钟过去时序 `MTL[0, W]` 单锚时钟监视器与整数 DBM 区可达性后端（支持 24h 窗口与循环加速）。
    pub enable_clock_monitor: bool,
    /// 对无循环无递归纯 Rhai 子集执行静态 `(value, err)` SMT 编译（默认开启）。
    pub compile_pure_rhai: bool,
    /// 非纯 Rhai 确定性 Provider 的有界逐点 CEGAR 精化最大轮数（0 表示仅单次复核）。
    pub provider_cegar_max_rounds: usize,
    /// 可选平台事件录入契约公理（请求-响应同键配对、唯一请求键、单结果约束）。
    pub platform_contract: crate::session::PlatformContractConfig,
}

impl Default for Tier2Config {
    fn default() -> Self {
        Self {
            lazy_slot_widening: true,
            max_phys_history: DEFAULT_MAX_PHYS_HISTORY,
            shrink_delta_from_literals: false,
            enable_convex_box_bound: true,
            mem0_complete_k_cap: 64,
            enable_bapa_distinct: true,
            enable_clock_monitor: true,
            compile_pure_rhai: true,
            provider_cegar_max_rounds: 4,
            platform_contract: crate::session::PlatformContractConfig::default(),
        }
    }
}

/// 反例具体化与原生重放资源预算。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ReplayBudget {
    /// 允许物化并重放的最大事件总数 $M_{\rm replay}$。
    pub max_replay_events: usize,
    /// 允许物化的序列化载荷字节上限。
    pub max_materialized_bytes: usize,
}

impl Default for ReplayBudget {
    fn default() -> Self {
        Self {
            max_replay_events: 10_000,
            max_materialized_bytes: 16 * 1024 * 1024,
        }
    }
}

/// Dogwood 符号分析全局配置（默认锁定生产网关严格语义：方案 2A）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AnalysisConfig {
    pub clock: ClockDiscipline,
    pub mirror: MirrorMode,
    pub decision_mode: DecisionMode,
    pub engine_mode: EngineMode,
    pub domain: QueryDomain,
    pub tier2: Tier2Config,
    /// Tier-3 有界逐事件展开的最大历史槽数量 $K$。
    pub max_history_k: usize,
    pub replay_budget: ReplayBudget,
    /// 单次 cvc5 查询超时毫秒数（传给 `--tlimit-per`）。
    pub solver_timeout_ms: u64,
    /// 可选显式指定的 `cvc5` 可执行文件路径。
    pub cvc5_path: Option<PathBuf>,
}

impl Default for AnalysisConfig {
    fn default() -> Self {
        Self {
            clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict,
            decision_mode: DecisionMode::HostStrict,
            engine_mode: EngineMode::Global,
            domain: QueryDomain::TypedImageDomain,
            tier2: Tier2Config::default(),
            max_history_k: 8,
            replay_budget: ReplayBudget::default(),
            solver_timeout_ms: 60_000,
            cvc5_path: None,
        }
    }
}

impl AnalysisConfig {
    /// 校验配置参数的合法边界。
    pub fn validate(&self) -> Result<()> {
        if self.solver_timeout_ms == 0 {
            return Err(Error::ConfigParse("solver_timeout_ms 必须 >= 1".into()));
        }
        if self.tier2.max_phys_history >= i64::MAX as u64 {
            return Err(Error::ConfigParse(
                "tier2.max_phys_history 必须严格小于 i64::MAX 以防止计数回绕".into(),
            ));
        }
        if self.replay_budget.max_replay_events == 0 {
            return Err(Error::ConfigParse(
                "replay_budget.max_replay_events 必须 >= 1".into(),
            ));
        }
        Ok(())
    }
}

/// 可序列化的 Cedar `RequestEnv` 三元组摘要 `(principal_type, action, resource_type)`。
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RequestEnvSummary {
    pub principal: String,
    pub action: String,
    pub resource: String,
}

impl From<&RequestEnv> for RequestEnvSummary {
    fn from(env: &RequestEnv) -> Self {
        Self {
            principal: env.principal().to_string(),
            action: env.action().to_string(),
            resource: env.resource().to_string(),
        }
    }
}

impl fmt::Display for RequestEnvSummary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "({}, {}, {})",
            self.principal, self.action, self.resource
        )
    }
}
