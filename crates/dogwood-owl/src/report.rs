use std::collections::BTreeMap;
use std::fmt;

use dogwood_symcc::{CheckOutcome, ProofScope, RequestEnvSummary, TraceWitness};
use serde::{Deserialize, Serialize};

use crate::sa::AccessSummaryResult;

/// 静态缺陷严重级别（落实 M-3：区分规则级/全覆盖高危缺陷与单环境/部分豁免提示）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Severity {
    High,
    Medium,
    Info,
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::High => f.write_str("HIGH"),
            Self::Medium => f.write_str("MEDIUM"),
            Self::Info => f.write_str("INFO"),
        }
    }
}

/// 6 类 Dogwood 专属静态缺陷 + 前端校验错误（对应数学规范 §5.2）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DefectKind {
    ValidationError,
    UnsatisfiableTemporalGuard,
    RedundantTemporalGuard,
    CrossPartitionStateBleed,
    UnconditionalPermitBypassingTemporalGuard,
    ShadowedForbid,
    ResponseBasedRateLimitRace,
}

impl fmt::Display for DefectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::ValidationError => "ValidationError",
            Self::UnsatisfiableTemporalGuard => "UnsatisfiableTemporalGuard",
            Self::RedundantTemporalGuard => "RedundantTemporalGuard",
            Self::CrossPartitionStateBleed => "CrossPartitionStateBleed",
            Self::UnconditionalPermitBypassingTemporalGuard => {
                "UnconditionalPermitBypassingTemporalGuard"
            }
            Self::ShadowedForbid => "ShadowedForbid",
            Self::ResponseBasedRateLimitRace => "ResponseBasedRateLimitRace",
        };
        f.write_str(name)
    }
}

/// 单条静态缺陷发现。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DefectFinding {
    pub kind: DefectKind,
    pub severity: Severity,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub policy_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub leaf_id: Option<String>,
    /// 命中的 `RequestEnv` 列表；规则级跨环境缺陷汇总全部适用环境 [M-3]。
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub envs: Vec<RequestEnvSummary>,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witnesses: Vec<TraceWitness>,
}

impl fmt::Display for DefectFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}][{}]", self.severity, self.kind)?;
        if let Some(pid) = &self.policy_id {
            write!(f, " policy={pid}")?;
        }
        if let Some(lid) = &self.leaf_id {
            write!(f, " leaf={lid}")?;
        }
        writeln!(f, ": {}", self.message)?;
        for w in &self.witnesses {
            write!(f, "{w}")?;
        }
        Ok(())
    }
}

/// 四维 Agentic Data Perimeter 维度标识。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum PerimeterDimension {
    Identity,
    Resource,
    Network,
    Flow,
}

impl fmt::Display for PerimeterDimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Identity => f.write_str("identity"),
            Self::Resource => f.write_str("resource"),
            Self::Network => f.write_str("network"),
            Self::Flow => f.write_str("flow"),
        }
    }
}

/// 单条周界越界证据。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PerimeterViolation {
    pub dimension: PerimeterDimension,
    pub env: RequestEnvSummary,
    pub message: String,
    pub outcome: CheckOutcome,
}

/// 四维 Agentic Data Perimeter 检查报告。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PerimeterReport {
    pub clean: bool,
    pub violations: Vec<PerimeterViolation>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub dimension_scopes: BTreeMap<String, ProofScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

impl fmt::Display for PerimeterReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "PerimeterCheck: {} ({} violation(s))",
            if self.clean { "PASS" } else { "FAIL" },
            self.violations.len()
        )?;
        for v in &self.violations {
            writeln!(f, "  - [{}] {}: {}", v.dimension, v.env, v.message)?;
        }
        for w in &self.warnings {
            writeln!(f, "  ! {w}")?;
        }
        Ok(())
    }
}

/// `validate` 子命令输出报告。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidateReport {
    pub clean: bool,
    pub findings: Vec<DefectFinding>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

impl ValidateReport {
    /// 依据阻断级别（`High`/`Medium`）构造验证报告；仅有 `Info` 提示项时保持 `clean = true`。
    pub fn from_findings(findings: Vec<DefectFinding>, warnings: Vec<String>) -> Self {
        let clean = !findings
            .iter()
            .any(|f| matches!(f.severity, Severity::High | Severity::Medium));
        Self {
            clean,
            findings,
            warnings,
        }
    }
}

impl fmt::Display for ValidateReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.clean {
            if self.findings.is_empty() {
                writeln!(f, "Validate: PASS (0 findings)")?;
            } else {
                writeln!(
                    f,
                    "Validate: PASS (0 blocking findings, {} info)",
                    self.findings.len()
                )?;
                for finding in &self.findings {
                    write!(f, "- {finding}")?;
                }
            }
        } else {
            writeln!(f, "Validate: FAIL ({} finding(s))", self.findings.len())?;
            for finding in &self.findings {
                write!(f, "- {finding}")?;
            }
        }
        for w in &self.warnings {
            writeln!(f, "warning: {w}")?;
        }
        Ok(())
    }
}

/// `analyze` 子命令输出报告（含 $\Sigma_{\rm zero} / \Sigma_{\rm may} / \Sigma_{\rm cond}$ 及可选周界报告）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnalyzeReport {
    pub summaries: Vec<AccessSummaryResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub perimeter: Option<PerimeterReport>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

impl fmt::Display for AnalyzeReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for summary in &self.summaries {
            write!(f, "{summary}")?;
        }
        if let Some(p) = &self.perimeter {
            write!(f, "{p}")?;
        }
        for w in &self.warnings {
            writeln!(f, "warning: {w}")?;
        }
        Ok(())
    }
}

pub use dogwood_symcc::{ComparisonKind, ComparisonReport, EnvComparisonOutcome};
