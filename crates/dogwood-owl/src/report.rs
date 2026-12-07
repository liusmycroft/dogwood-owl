use std::collections::BTreeMap;
use std::fmt;

use dogwood_symcc::{
    CheckOutcome, ProofScope, ProviderModelTier, RequestEnvSummary, TraceWitness,
    map_to_greenlight_verdict,
};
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
        write_scope_narrowing_note(f, self.proof_scope.as_ref())?;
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
            let verdict = outcome_greenlight_verdict(&v.outcome, false, false);
            writeln!(
                f,
                "  - [{}] {} [{}]: {}",
                v.dimension, v.env, verdict, v.message
            )?;
        }
        for (dim, scope) in &self.dimension_scopes {
            if let Some(requested) = scope.requested_domain {
                writeln!(
                    f,
                    "  note: [{dim}] domain narrowed from {requested} to {}",
                    scope.domain
                )?;
            }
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
            write_scope_narrowing_note(f, summary.proof_scope.as_ref())?;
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

pub use dogwood_symcc::{
    ComparisonKind, ComparisonReport, EnvComparisonOutcome, GreenlightVerdict,
};

fn scope_has_assumptions(scope: &ProofScope) -> bool {
    scope.requested_domain.is_some()
        || matches!(
            scope.provider_tier,
            ProviderModelTier::UninterpretedCongruence
                | ProviderModelTier::PointRefined
                | ProviderModelTier::ContractOverApprox
        )
        || scope.platform_contract.is_any_enabled()
}

fn write_scope_narrowing_note(
    f: &mut fmt::Formatter<'_>,
    scope: Option<&ProofScope>,
) -> fmt::Result {
    if let Some(s) = scope
        && let Some(requested) = s.requested_domain
    {
        writeln!(
            f,
            "  note: domain narrowed from {requested} to {}",
            s.domain
        )?;
    }
    Ok(())
}

/// 将单条 [`CheckOutcome`] 映射为 AWS Greenlight 6 态验证结论。
///
/// 当证明域发生窄化（`scope.requested_domain.is_some()`）、Provider 使用过近似抽象
/// （`UninterpretedCongruence` / `PointRefined` / `ContractOverApprox`）或启用了平台事件契约公理
/// （`scope.platform_contract.is_any_enabled()`）时，自动标记 `has_assumptions = true`。
pub fn outcome_greenlight_verdict(
    outcome: &CheckOutcome,
    is_existential: bool,
    spelling_sensitive: bool,
) -> GreenlightVerdict {
    let has_assumptions = match outcome {
        CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
            scope_has_assumptions(scope)
        }
        CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => false,
    };
    map_to_greenlight_verdict(outcome, is_existential, has_assumptions, spelling_sensitive)
}

/// 为双策略比较报告中的每个 `RequestEnv` 计算 `(env_display, GreenlightVerdict)` 列表。
pub fn comparison_greenlight_verdicts(
    report: &ComparisonReport,
    spelling_sensitive: bool,
) -> Vec<(String, GreenlightVerdict)> {
    report
        .env_outcomes
        .iter()
        .map(|entry| {
            let verdict = outcome_greenlight_verdict(&entry.outcome, false, spelling_sensitive);
            (entry.env.to_string(), verdict)
        })
        .collect()
}

/// 将 [`ComparisonReport`] 格式化为包含 AWS Greenlight 结论与域窄化提示的人类可读文本。
pub fn format_comparison_text(report: &ComparisonReport, spelling_sensitive: bool) -> String {
    struct DisplayWrapper<'a> {
        report: &'a ComparisonReport,
        spelling_sensitive: bool,
    }
    impl fmt::Display for DisplayWrapper<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            writeln!(
                f,
                "{}: {}",
                self.report.kind,
                if self.report.passed { "PASS" } else { "FAIL" }
            )?;
            let verdicts = comparison_greenlight_verdicts(self.report, self.spelling_sensitive);
            for (entry, (env_label, verdict)) in self.report.env_outcomes.iter().zip(verdicts) {
                writeln!(f, "- {env_label} [{verdict}]: {:?}", entry.outcome)?;
                let scope = match &entry.outcome {
                    CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
                        Some(scope)
                    }
                    CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => None,
                };
                write_scope_narrowing_note(f, scope)?;
            }
            Ok(())
        }
    }
    DisplayWrapper {
        report,
        spelling_sensitive,
    }
    .to_string()
}

#[cfg(test)]
mod tests {
    use dogwood_symcc::{AnalysisConfig, PlatformContractConfig, TierLevel};

    use super::*;

    #[test]
    fn outcome_greenlight_verdict_marks_provider_tiers_and_platform_contract_as_assuming() {
        let cfg = AnalysisConfig::default();

        for exact_tier in [ProviderModelTier::None, ProviderModelTier::ExactKnown] {
            let scope = ProofScope::from_config(&cfg, exact_tier, TierLevel::Tier2ExactDecidable);
            assert_eq!(
                outcome_greenlight_verdict(&CheckOutcome::Proved { scope }, false, false),
                GreenlightVerdict::Verified
            );
        }

        for approx_tier in [
            ProviderModelTier::PointRefined,
            ProviderModelTier::ContractOverApprox,
            ProviderModelTier::UninterpretedCongruence,
        ] {
            let scope = ProofScope::from_config(&cfg, approx_tier, TierLevel::Tier2ExactDecidable);
            assert_eq!(
                outcome_greenlight_verdict(&CheckOutcome::Proved { scope }, false, false),
                GreenlightVerdict::VerifiedAssuming
            );
        }

        let mut contract_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        contract_scope.platform_contract = PlatformContractConfig {
            require_unique_request_key: true,
            ..PlatformContractConfig::default()
        };
        assert_eq!(
            outcome_greenlight_verdict(
                &CheckOutcome::Proved {
                    scope: contract_scope,
                },
                false,
                false,
            ),
            GreenlightVerdict::VerifiedAssuming
        );
    }
}
