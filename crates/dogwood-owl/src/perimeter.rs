use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::str::FromStr;
use std::sync::Arc;

use cedar_policy::{Effect, EntityUid, Policy, PolicySet};
use cedar_policy_core::ast::{
    EntityReference, Expr, ExprKind, Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::type_abbrevs::{Attr, ExtType};
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::ParsedPolicySet;
use dogwood_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, CompiledDogwoodBundle, CompiledEnvBundle,
    CustomEnvQuery, DecisionKind, DeploymentSchedule, EnvQueryMode, Error, FlowQuerySpec,
    ProofScope, ProviderModelTier, QuotaRaceQuerySpec, RequestEnvSummary, Result, TierLevel,
    check_always_denies, check_equivalent, solve_cross_partition_bleed, solve_env_custom_query,
    solve_flow_perimeter_query, solve_quota_race_query,
};
use serde::{Deserialize, Serialize};

use crate::report::{
    DefectFinding, DefectKind, PerimeterDimension, PerimeterReport, PerimeterViolation, Severity,
};
use crate::sa::DualOracle;

/// 身份与委托周界配置（$I_{\rm id}$）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct IdentityPerimeter {
    /// 受信任组织实体 UID 或组集合。
    pub trusted_orgs: Vec<String>,
    /// 平台认证的可信组织属性路径（满足规则 T1）。
    pub trusted_org_attr: Option<String>,
    /// 委托事件动作及可信撤销检查开关。
    pub delegation_actions: Vec<String>,
}

/// 工具与资源周界配置（$I_{\rm res}$）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ResourcePerimeter {
    /// 受信任资源所有者集合。
    pub trusted_owners: Vec<String>,
    /// 显式声明的只读公开白名单 `(action, resource)` 对。
    pub readonly_public_exemptions: Vec<(String, String)>,
}

/// 网络与 Provider 外联周界配置（$I_{\rm net}$）。
///
/// 当同时配置 `expected_vpcs` 与 `expected_cidrs` 时按合取（`vpc_ok && cidr_ok`）检验；
/// 省略 `vpc_attr` / `source_ip_attr` 且上下文存在多个候选字段路径时，同样对全部自动发现路径取合取，
/// 防止仅约束单一辅助字段（如 `proxyIp`）而放行未受限主字段（如 `sourceIp`）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NetworkPerimeter {
    pub expected_vpcs: Vec<String>,
    pub expected_cidrs: Vec<String>,
    /// 平台认证源 IP 上下文路径（遵循规则 T1，严禁指向 `context.input`）。
    #[serde(default)]
    pub source_ip_attr: Option<String>,
    /// 平台认证 VPC 上下文路径（遵循规则 T1，严禁指向 `context.input`）。
    #[serde(default)]
    pub vpc_attr: Option<String>,
    /// 允许外联的受信任 Provider 实现 ID 列表。
    pub trusted_providers: Vec<String>,
    /// 设为 `true` 时启用严格外联封禁（配合空 `trusted_providers` 拒绝全部外部 Provider）。
    #[serde(default)]
    pub block_all_providers: bool,
}

/// 时序信息流周界配置（$I_{\rm flow}$）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FlowPerimeter {
    /// 不可信外部输入源动作列表。
    pub untrusted_sources: Vec<String>,
    /// 高敏写操作 / 外发汇动作列表。
    pub sensitive_sinks: Vec<String>,
    /// 可信审批或受控清洗动作列表。
    pub trusted_approvals: Vec<String>,
    /// 按汇动作声明的关键绑定参数集 $\operatorname{Crit}(a)$（满足规则 T2）。
    pub critical_params: BTreeMap<String, Vec<String>>,
    /// 审批记录的最大有效时长（秒）。
    pub approval_lifetime_secs: Option<u64>,
}

/// 配额竞态检查声明（对应缺陷 #6 `ResponseBasedRateLimitRace`，落实 M-3）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuotaRuleConfig {
    pub request_action: String,
    pub completion_action: String,
    pub intended_limit: u64,
    pub window_secs: u64,
    #[serde(default)]
    pub weight_field: Option<String>,
}

/// 显式声明的静态豁免规则（落实 M-3：防止缺陷 #4 将合法小额/管理员静态豁免误判为高危旁路）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StaticExemptionDecl {
    pub guarded_policy_id: String,
    pub exempt_policy_ids: Vec<String>,
}

/// 四维 Agentic Data Perimeter 与专属静态缺陷检查的部署契约 $\Gamma$。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct PerimeterConfig {
    pub identity: IdentityPerimeter,
    pub resource: ResourcePerimeter,
    pub network: NetworkPerimeter,
    pub flow: FlowPerimeter,
    /// 业务期望隔离键路径列表 $J$（用于缺陷 #3 单迹双掩码检查 [m-4] 与信息流隔离）。
    pub expected_isolation_keys: Vec<Vec<String>>,
    /// 完成事件驱动的配额规则清单（用于缺陷 #6 混合重数+双并发在途槽检查 [M-3]）。
    pub quota_rules: Vec<QuotaRuleConfig>,
    /// 显式声明的静态豁免组合（用于缺陷 #4 分级判别 [M-3]）。
    pub static_exemptions: Vec<StaticExemptionDecl>,
}

/// 检查四维 Agentic Data Perimeter 越界：$\Theta_\Omega \land A \land \neg(I_{\rm id} \land I_{\rm res} \land I_{\rm net} \land I_{\rm flow})$。
pub async fn check_data_perimeter(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
) -> Result<PerimeterReport> {
    config.validate()?;
    let mut violations = Vec::new();
    let mut dimension_scopes: BTreeMap<String, ProofScope> = BTreeMap::new();

    if !perimeter.identity.trusted_orgs.is_empty()
        || !perimeter.identity.delegation_actions.is_empty()
    {
        check_identity_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }
    if !perimeter.resource.trusted_owners.is_empty() {
        check_resource_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }
    if !perimeter.network.trusted_providers.is_empty()
        || perimeter.network.block_all_providers
        || !perimeter.network.expected_vpcs.is_empty()
        || !perimeter.network.expected_cidrs.is_empty()
    {
        check_network_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }
    if !perimeter.flow.sensitive_sinks.is_empty()
        && (!perimeter.flow.trusted_approvals.is_empty()
            || !perimeter.flow.untrusted_sources.is_empty())
    {
        check_flow_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }

    let mut warnings = Vec::new();
    for (dim, scope) in &dimension_scopes {
        if let TierLevel::Tier3BoundedK(k) = scope.tier_used {
            warnings.push(format!(
                "有界证明告警：数据周界维度 `{dim}` 处于 {:?}（K={k}）有界检验作用域，仅证明长度 <= {k} 历史内无越界",
                scope.tier_used
            ));
        }
    }

    Ok(PerimeterReport {
        clean: violations.is_empty(),
        violations,
        dimension_scopes,
        warnings,
    })
}

/// 运行 6 类 Dogwood 专属静态缺陷全量诊断（落实 M-3、m-4）。
pub async fn run_static_defect_checks(
    bundle: &CompiledDogwoodBundle,
    perimeter: Option<&PerimeterConfig>,
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let (findings, _) = run_static_defect_checks_with_warnings(bundle, perimeter, config).await?;
    Ok(findings)
}

/// 运行 6 类 Dogwood 专属静态缺陷全量诊断，并收集求解 `Unknown` / 有界未决告警（落实 M-3、m-4、S30）。
pub async fn run_static_defect_checks_with_warnings(
    bundle: &CompiledDogwoodBundle,
    perimeter: Option<&PerimeterConfig>,
    config: &AnalysisConfig,
) -> Result<(Vec<DefectFinding>, Vec<String>)> {
    config.validate()?;
    let mut findings = Vec::new();
    let mut warnings = Vec::new();
    findings.extend(check_temporal_guard_degeneracy_into(bundle, config, &mut warnings).await?);

    if let Some(p) = perimeter
        && !p.expected_isolation_keys.is_empty()
    {
        findings.extend(
            check_cross_partition_state_bleed_into(
                bundle,
                &p.expected_isolation_keys,
                config,
                &mut warnings,
            )
            .await?,
        );
    }

    let exemptions = perimeter
        .map(|p| p.static_exemptions.as_slice())
        .unwrap_or(&[]);
    findings.extend(
        check_unconditional_permit_bypass_into(bundle, exemptions, config, &mut warnings).await?,
    );
    findings.extend(check_shadowed_forbid_into(bundle, config, &mut warnings).await?);

    if let Some(p) = perimeter
        && !p.quota_rules.is_empty()
    {
        findings.extend(
            check_response_based_rate_limit_race_with_keys(
                bundle,
                &p.quota_rules,
                &p.expected_isolation_keys,
                config,
                &mut warnings,
            )
            .await?,
        );
    }
    Ok((findings, warnings))
}

/// 缺陷 #1/#2：跨全部可达 `RequestEnv` 检查不可满足或恒真冗余时序守卫（落实 M-3）。
pub async fn check_temporal_guard_degeneracy(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_temporal_guard_degeneracy_into(bundle, config, &mut warnings).await
}

async fn check_temporal_guard_degeneracy_into(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if bundle.executable_leaves().is_empty() {
        return Ok(Vec::new());
    }
    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    let mut findings = Vec::new();

    for policy in bundle.lowered().as_cedar().policies() {
        let pid = policy.id().to_string();
        let referenced = collect_referenced_leaves(policy, &leaf_ids);
        if referenced.is_empty() {
            continue;
        }

        // 多叶规则先检验整体时序可满足性，捕获跨 when/unless 块同体异窗矛盾（落实 C-4）。
        if referenced.len() >= 2 {
            let mut static_reach_envs: Vec<RequestEnvSummary> = Vec::new();
            let mut rule_unsat_envs: Vec<RequestEnvSummary> = Vec::new();
            let mut has_unknown_env = false;
            let mut rule_scope: Option<ProofScope> = None;
            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                let Some(m_r) = env_bundle.rule_match_term(&pid) else {
                    continue;
                };
                if m_r == Term::from(false) {
                    continue;
                }
                let env_sum = env_bundle.env_summary().clone();
                let ctx_term = &env_bundle.symenv().request.context;
                let static_sat = if referenced.len() <= 8 {
                    let s_r = existential_project_leaves(&m_r, ctx_term, &referenced);
                    static_term_satisfiable(bundle, env_bundle, &s_r, config).await?
                } else {
                    match term_satisfiable_in_mode(
                        bundle,
                        env_bundle,
                        &m_r,
                        EnvQueryMode::OverApproxTier1,
                        config,
                    )
                    .await?
                    {
                        TermSat::Unknown(reason) if reason.contains("Tier-1 过近似可满足") => {
                            TermSat::Sat
                        }
                        other => other,
                    }
                };
                match static_sat {
                    TermSat::Unsat => continue,
                    TermSat::Unknown(reason) => {
                        has_unknown_env = true;
                        warnings.push(format!(
                            "缺陷检查未决 [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: 静态可达性检验返回 unknown: {reason}"
                        ));
                        continue;
                    }
                    TermSat::Sat => {}
                }
                static_reach_envs.push(env_sum.clone());
                let q_rule = CustomEnvQuery {
                    target_terms: vec![m_r],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: None,
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                match solve_env_custom_query(bundle, env_bundle, &q_rule, config).await {
                    Ok(CheckOutcome::Proved { scope }) if is_global_proof(&scope) => {
                        rule_unsat_envs.push(env_sum);
                        ProofScope::merge_into(&mut rule_scope, scope);
                    }
                    Ok(CheckOutcome::Proved { scope }) => {
                        has_unknown_env = true;
                        warnings.push(format!(
                            "缺陷检查未决 [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: {BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}），无法全局判定不可满足",
                            scope.tier_used, scope.history_bound
                        ));
                    }
                    Ok(CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }) => {}
                    Ok(CheckOutcome::Unknown { reason }) => {
                        has_unknown_env = true;
                        warnings.push(format!(
                            "缺陷检查未决 [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: {reason}"
                        ));
                    }
                    Err(Error::ReplayMismatch { step, detail }) => {
                        has_unknown_env = true;
                        warnings.push(format!(
                            "缺陷检查未决 [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: 重放失配（step={step}）: {detail}"
                        ));
                    }
                    Err(err) => return Err(err),
                }
            }
            if !rule_unsat_envs.is_empty() {
                let all_envs = !has_unknown_env && rule_unsat_envs.len() == static_reach_envs.len();
                findings.push(DefectFinding {
                    kind: DefectKind::UnsatisfiableTemporalGuard,
                    severity: if all_envs {
                        Severity::High
                    } else {
                        Severity::Info
                    },
                    policy_id: Some(pid.clone()),
                    leaf_id: None,
                    envs: rule_unsat_envs,
                    message: if all_envs {
                        format!("规则 `{pid}` 的多块时序守卫合取在全部可达环境均不可满足")
                    } else {
                        format!("规则 `{pid}` 的多块时序守卫合取在部分可达环境不可满足")
                    },
                    proof_scope: rule_scope,
                    witnesses: Vec::new(),
                });
                if all_envs {
                    continue;
                }
            }
        }

        for leaf_id in &referenced {
            let mut reachable_envs: Vec<RequestEnvSummary> = Vec::new();
            let mut unsat_true_envs: Vec<RequestEnvSummary> = Vec::new();
            let mut unsat_false_envs: Vec<RequestEnvSummary> = Vec::new();
            let mut has_unknown_reach_env = false;
            let mut true_scope: Option<ProofScope> = None;
            let mut false_scope: Option<ProofScope> = None;

            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() else {
                    continue;
                };
                if !rty.contains_key(leaf_id.as_str()) {
                    continue;
                }
                let Some(m_r) = env_bundle.rule_match_term(&pid) else {
                    continue;
                };
                if m_r == Term::from(false) {
                    continue;
                }
                // 在编译期 Term 上通过 Shannon 余因子求精确位置读取前件 Read_{r,l} = M_r[T] XOR M_r[F]。
                let ctx_term = &env_bundle.symenv().request.context;
                let read_term = leaf_pivot_read_term(&m_r, ctx_term, leaf_id);
                if read_term == Term::from(false) {
                    continue;
                }
                let env_sum = env_bundle.env_summary().clone();
                let read_sat = if referenced.len() == 1 {
                    static_term_satisfiable(bundle, env_bundle, &read_term, config).await?
                } else {
                    match term_satisfiable_in_mode(
                        bundle,
                        env_bundle,
                        &read_term,
                        EnvQueryMode::ZeroHistory,
                        config,
                    )
                    .await?
                    {
                        TermSat::Sat => TermSat::Sat,
                        TermSat::Unsat => TermSat::Unsat,
                        TermSat::Unknown(zero_reason)
                            if zero_reason.starts_with(BOUNDED_PROOF_REASON_PREFIX) =>
                        {
                            term_satisfiable_in_mode(
                                bundle,
                                env_bundle,
                                &read_term,
                                EnvQueryMode::ExactOrBounded,
                                config,
                            )
                            .await?
                        }
                        TermSat::Unknown(zero_reason) => TermSat::Unknown(zero_reason),
                    }
                };
                match read_sat {
                    TermSat::Unsat => continue,
                    TermSat::Unknown(reason) => {
                        has_unknown_reach_env = true;
                        warnings.push(format!(
                            "缺陷检查未决 [TemporalGuardDegeneracy] policy={pid} leaf={leaf_id} @ {env_sum}: 读取前件可达性检验返回 unknown: {reason}"
                        ));
                        continue;
                    }
                    TermSat::Sat => {}
                }

                reachable_envs.push(env_sum.clone());

                let leaf_term = term_factory::record_get(ctx_term.clone(), &Attr::new(leaf_id));
                let q_true = CustomEnvQuery {
                    target_terms: vec![read_term.clone(), leaf_term.clone()],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: None,
                    expect_error: false,
                    expected_leaves: BTreeMap::from([(leaf_id.clone(), true)]),
                };
                match solve_env_custom_query(bundle, env_bundle, &q_true, config).await? {
                    CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                        unsat_true_envs.push(env_sum.clone());
                        ProofScope::merge_into(&mut true_scope, scope);
                    }
                    CheckOutcome::Proved { scope } => {
                        warnings.push(format!(
                            "缺陷检查未决 [UnsatisfiableTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}），无法全局判定不可满足",
                            scope.tier_used, scope.history_bound
                        ));
                    }
                    CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. } => {}
                    CheckOutcome::Unknown { reason } => {
                        warnings.push(format!(
                            "缺陷检查未决 [UnsatisfiableTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {reason}"
                        ));
                    }
                }

                let q_false = CustomEnvQuery {
                    target_terms: vec![read_term, term_factory::not(leaf_term)],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: None,
                    expect_error: false,
                    expected_leaves: BTreeMap::from([(leaf_id.clone(), false)]),
                };
                match solve_env_custom_query(bundle, env_bundle, &q_false, config).await? {
                    CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                        unsat_false_envs.push(env_sum);
                        ProofScope::merge_into(&mut false_scope, scope);
                    }
                    CheckOutcome::Proved { scope } => {
                        warnings.push(format!(
                            "缺陷检查未决 [RedundantTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}），无法全局判定恒真",
                            scope.tier_used, scope.history_bound
                        ));
                    }
                    CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. } => {}
                    CheckOutcome::Unknown { reason } => {
                        warnings.push(format!(
                            "缺陷检查未决 [RedundantTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {reason}"
                        ));
                    }
                }
            }

            if !unsat_true_envs.is_empty() {
                let all_envs =
                    !has_unknown_reach_env && unsat_true_envs.len() == reachable_envs.len();
                findings.push(DefectFinding {
                    kind: DefectKind::UnsatisfiableTemporalGuard,
                    severity: if all_envs {
                        Severity::High
                    } else {
                        Severity::Info
                    },
                    policy_id: Some(pid.clone()),
                    leaf_id: Some(leaf_id.clone()),
                    envs: unsat_true_envs,
                    message: if all_envs {
                        format!("规则 `{pid}` 的时序叶 `{leaf_id}` 在全部可达环境均不可满足")
                    } else {
                        format!("规则 `{pid}` 的时序叶 `{leaf_id}` 在部分可达环境不可满足")
                    },
                    proof_scope: true_scope,
                    witnesses: Vec::new(),
                });
            }
            if !unsat_false_envs.is_empty() {
                let all_envs =
                    !has_unknown_reach_env && unsat_false_envs.len() == reachable_envs.len();
                findings.push(DefectFinding {
                    kind: DefectKind::RedundantTemporalGuard,
                    severity: if all_envs {
                        Severity::High
                    } else {
                        Severity::Info
                    },
                    policy_id: Some(pid.clone()),
                    leaf_id: Some(leaf_id.clone()),
                    envs: unsat_false_envs,
                    message: if all_envs {
                        format!(
                            "规则 `{pid}` 的时序叶 `{leaf_id}` 在全部可达环境恒为真（冗余守卫）"
                        )
                    } else {
                        format!("规则 `{pid}` 的时序叶 `{leaf_id}` 在部分可达环境恒为真")
                    },
                    proof_scope: false_scope,
                    witnesses: Vec::new(),
                });
            }
        }
    }
    Ok(findings)
}

/// 缺陷 #3：采用单迹双掩码差分编码检查跨分区状态泄漏（落实 m-4）。
pub async fn check_cross_partition_state_bleed(
    bundle: &CompiledDogwoodBundle,
    expected_keys: &[Vec<String>],
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_cross_partition_state_bleed_into(bundle, expected_keys, config, &mut warnings).await
}

async fn check_cross_partition_state_bleed_into(
    bundle: &CompiledDogwoodBundle,
    expected_keys: &[Vec<String>],
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if expected_keys.is_empty() || bundle.executable_leaves().is_empty() {
        return Ok(Vec::new());
    }
    let key_desc: Vec<String> = expected_keys.iter().map(|k| k.join(".")).collect();
    let mut findings = Vec::new();
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        match solve_cross_partition_bleed(bundle, env_bundle, expected_keys, config).await? {
            CheckOutcome::Proved { scope } if is_global_proof(&scope) => {}
            CheckOutcome::Proved { scope } => {
                warnings.push(format!(
                    "缺陷检查未决 [CrossPartitionStateBleed] @ {}（期望隔离键 [{}]）: {BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}），无法全局排除跨分区状态泄漏",
                    env_bundle.env_summary(),
                    key_desc.join(", "),
                    scope.tier_used,
                    scope.history_bound
                ));
            }
            CheckOutcome::Counterexample { witness } => {
                findings.push(DefectFinding {
                    kind: DefectKind::CrossPartitionStateBleed,
                    severity: Severity::High,
                    policy_id: None,
                    leaf_id: None,
                    envs: vec![env_bundle.env_summary().clone()],
                    message: format!(
                        "环境 {} 存在跨分区状态泄漏：历史事件跨越期望隔离键 [{}] 改变了最终授权裁决",
                        env_bundle.env_summary(),
                        key_desc.join(", ")
                    ),
                    proof_scope: None,
                    witnesses: vec![witness],
                });
            }
            CheckOutcome::SymbolicSat {
                scope,
                required_len,
                witness,
                ..
            } => {
                findings.push(DefectFinding {
                    kind: DefectKind::CrossPartitionStateBleed,
                    severity: Severity::High,
                    policy_id: None,
                    leaf_id: None,
                    envs: vec![env_bundle.env_summary().clone()],
                    message: format!(
                        "环境 {} 存在跨分区状态泄漏符号模型（期望隔离键 [{}]，所需迹长 {required_len}）",
                        env_bundle.env_summary(),
                        key_desc.join(", ")
                    ),
                    proof_scope: Some(scope),
                    witnesses: witness.into_iter().collect(),
                });
            }
            CheckOutcome::Unknown { reason } => {
                warnings.push(format!(
                    "缺陷检查未决 [CrossPartitionStateBleed] @ {}（期望隔离键 [{}]）: {reason}",
                    env_bundle.env_summary(),
                    key_desc.join(", ")
                ));
            }
        }
    }
    Ok(findings)
}

/// 缺陷 #4：检查无条件 `permit` 旁路时序护栏，区分全覆盖遮蔽与局部无状态旁路（落实 M-3）。
pub async fn check_unconditional_permit_bypass(
    bundle: &CompiledDogwoodBundle,
    exemptions: &[StaticExemptionDecl],
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_unconditional_permit_bypass_into(bundle, exemptions, config, &mut warnings).await
}

async fn check_unconditional_permit_bypass_into(
    bundle: &CompiledDogwoodBundle,
    exemptions: &[StaticExemptionDecl],
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if bundle.executable_leaves().is_empty() {
        return Ok(Vec::new());
    }
    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();

    let mut guarded_permits: Vec<&Policy> = Vec::new();
    let mut unconditional_permits: Vec<&Policy> = Vec::new();
    for p in bundle.lowered().as_cedar().policies() {
        if p.effect() != Effect::Permit {
            continue;
        }
        if collect_referenced_leaves(p, &leaf_ids).is_empty() {
            unconditional_permits.push(p);
        } else {
            guarded_permits.push(p);
        }
    }
    if guarded_permits.is_empty() || unconditional_permits.is_empty() {
        return Ok(Vec::new());
    }

    let oracle = DualOracle::new(bundle, config);
    let mut findings = Vec::new();

    for r_g in guarded_permits {
        let rg_id = r_g.id().to_string();
        let rg_leaves = collect_referenced_leaves(r_g, &leaf_ids);
        let scope_only_g = synthesize_scope_only_policy(r_g)?;
        let pset_without_rg = build_policyset_without(bundle.lowered().as_cedar(), &rg_id)?;

        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let Some(m_g) = env_bundle.rule_match_term(&rg_id) else {
                continue;
            };
            if m_g == Term::from(false) {
                continue;
            }
            // 用编译期 Term 布尔析取消元求精确静态投影 S_g = exists b. M_{r_g}（落实 C-4）。
            let s_g = if rg_leaves.len() <= 6 {
                existential_project_leaves(&m_g, &env_bundle.symenv().request.context, &rg_leaves)
            } else {
                bundle.compile_policy_match_term(&scope_only_g, env_bundle.env())?
            };
            if s_g == Term::from(false) {
                continue;
            }
            let applicable_uncond: Vec<&Policy> = unconditional_permits
                .iter()
                .copied()
                .filter(|p| env_bundle.rule_match_term(p.id().as_ref()) != Some(Term::from(false)))
                .collect();
            if applicable_uncond.is_empty() {
                continue;
            }

            let guard_failed = term_factory::and(s_g.clone(), term_factory::not(m_g));
            let a_rest = bundle.compile_pset_decision_term(
                &pset_without_rg,
                env_bundle.env(),
                config.decision_mode,
            )?;
            let env_sum = env_bundle.env_summary().clone();

            // 1. 检查全覆盖遮蔽：S_g && !T_g && !A_{P \ {r_g}} 全局 UNSAT，且 S_g && !T_g 可满足。
            let full_shadow_formula =
                term_factory::and(guard_failed.clone(), term_factory::not(a_rest.clone()));
            if let Some(scope) = oracle.over_unsat(&env_sum, &full_shadow_formula).await? {
                let fail_sat_q = CustomEnvQuery {
                    target_terms: vec![
                        guard_failed.clone(),
                        env_bundle.decision_term(config.decision_mode).clone(),
                    ],
                    mode: EnvQueryMode::ZeroHistory,
                    expected_decision: Some(DecisionKind::Allow),
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                let mut outcome =
                    solve_env_custom_query(bundle, env_bundle, &fail_sat_q, config).await?;
                if matches!(outcome, CheckOutcome::Proved { .. }) {
                    let q2 = CustomEnvQuery {
                        mode: EnvQueryMode::ExactOrBounded,
                        ..fail_sat_q
                    };
                    outcome = solve_env_custom_query(bundle, env_bundle, &q2, config).await?;
                }
                match classify_full_shadow_bypass_outcome(&rg_id, env_sum, scope, outcome) {
                    FullShadowOutcome::Bypass(finding) => {
                        findings.push(*finding);
                        continue;
                    }
                    FullShadowOutcome::Inconclusive(warning) => {
                        warnings.push(warning);
                        continue;
                    }
                    FullShadowOutcome::NoBypass => continue,
                }
            }

            // 2. 检查局部无状态旁路：逐条无条件 permit 检查 S_g && !T_g && M_bypass && A_P。
            for r_bypass in applicable_uncond {
                let rb_id = r_bypass.id().to_string();
                let m_bypass = env_bundle
                    .rule_match_term(&rb_id)
                    .unwrap_or_else(|| Term::from(false));
                let target_terms = vec![
                    guard_failed.clone(),
                    m_bypass,
                    a_rest.clone(),
                    env_bundle.decision_term(config.decision_mode).clone(),
                ];
                let q_zero = CustomEnvQuery {
                    target_terms: target_terms.clone(),
                    mode: EnvQueryMode::ZeroHistory,
                    expected_decision: Some(DecisionKind::Allow),
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                let mut outcome =
                    solve_env_custom_query(bundle, env_bundle, &q_zero, config).await?;
                if matches!(outcome, CheckOutcome::Proved { .. }) {
                    let q_full = CustomEnvQuery {
                        mode: EnvQueryMode::ExactOrBounded,
                        ..q_zero
                    };
                    outcome = solve_env_custom_query(bundle, env_bundle, &q_full, config).await?;
                }
                match outcome {
                    CheckOutcome::Counterexample { witness } => {
                        let exempted =
                            is_exemption_declared(exemptions, &rg_id, &rb_id, r_g, r_bypass);
                        findings.push(DefectFinding {
                            kind: DefectKind::UnconditionalPermitBypassingTemporalGuard,
                            severity: if exempted { Severity::Info } else { Severity::Medium },
                            policy_id: Some(rg_id.clone()),
                            leaf_id: None,
                            envs: vec![env_sum.clone()],
                            message: if exempted {
                                format!(
                                    "无条件规则 `{rb_id}` 在局部域绕过带时序护栏的规则 `{rg_id}`（已在 static_exemptions 显式声明豁免）"
                                )
                            } else {
                                format!(
                                    "无条件规则 `{rb_id}` 在局部域绕过带时序护栏的规则 `{rg_id}`，且未在 static_exemptions 显式声明豁免"
                                )
                            },
                            proof_scope: None,
                            witnesses: vec![witness],
                        });
                    }
                    CheckOutcome::SymbolicSat { scope, witness, .. } => {
                        let exempted =
                            is_exemption_declared(exemptions, &rg_id, &rb_id, r_g, r_bypass);
                        findings.push(DefectFinding {
                            kind: DefectKind::UnconditionalPermitBypassingTemporalGuard,
                            severity: if exempted { Severity::Info } else { Severity::Medium },
                            policy_id: Some(rg_id.clone()),
                            leaf_id: None,
                            envs: vec![env_sum.clone()],
                            message: format!(
                                "无条件规则 `{rb_id}` 存在绕过带时序护栏规则 `{rg_id}` 的符号旁路模型"
                            ),
                            proof_scope: Some(scope),
                            witnesses: witness.into_iter().collect(),
                        });
                    }
                    CheckOutcome::Proved { .. } => {}
                    CheckOutcome::Unknown { reason } => {
                        warnings.push(format!(
                            "缺陷检查未决 [UnconditionalPermitBypassingTemporalGuard] policy={rg_id} bypass={rb_id} @ {env_sum}: {reason}"
                        ));
                    }
                }
            }
        }
    }
    Ok(findings)
}

/// 缺陷 #5：重跑 lowering 得到 $P_{-f}$ 并双向验证被遮蔽 `forbid`。
pub async fn check_shadowed_forbid(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_shadowed_forbid_into(bundle, config, &mut warnings).await
}

async fn check_shadowed_forbid_into(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    let forbids: Vec<&Policy> = bundle
        .lowered()
        .as_cedar()
        .policies()
        .filter(|p| p.effect() == Effect::Forbid)
        .collect();
    if forbids.is_empty() {
        return Ok(Vec::new());
    }

    let mut findings = Vec::new();
    for f_pol in forbids {
        let f_id = f_pol.id().to_string();
        let shadowed_scope = check_single_forbid_shadowed(bundle, &f_id, config, warnings).await?;
        if let Some(scope) = shadowed_scope {
            let scope_only = synthesize_scope_only_policy(f_pol)?;
            let mut envs: Vec<RequestEnvSummary> = Vec::new();
            for e in bundle.envs() {
                if !bundle.env_has_decision_sig(e) {
                    continue;
                }
                if bundle.compile_policy_match_term(&scope_only, e.env())? != Term::from(false) {
                    envs.push(e.env_summary().clone());
                }
            }
            findings.push(DefectFinding {
                kind: DefectKind::ShadowedForbid,
                severity: Severity::Medium,
                policy_id: Some(f_id.clone()),
                leaf_id: None,
                envs,
                message: format!(
                    "forbid 规则 `{f_id}` 被遮蔽或不可达：移除该规则后策略集在全部适用环境上授权等价"
                ),
                proof_scope: Some(scope),
                witnesses: Vec::new(),
            });
        }
    }
    Ok(findings)
}

/// 缺陷 #6：以“Tier-2 闭合历史重数槽 + 末端双并发在途槽”检查完成事件配额竞态（落实 M-3）。
pub async fn check_response_based_rate_limit_race(
    bundle: &CompiledDogwoodBundle,
    quota_rules: &[QuotaRuleConfig],
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let default_keys: Vec<Vec<String>> = bundle
        .lowered()
        .partition_keys()
        .iter()
        .map(|pk| pk.field_path.clone())
        .collect();
    let mut warnings = Vec::new();
    check_response_based_rate_limit_race_with_keys(
        bundle,
        quota_rules,
        &default_keys,
        config,
        &mut warnings,
    )
    .await
}

async fn check_response_based_rate_limit_race_with_keys(
    bundle: &CompiledDogwoodBundle,
    quota_rules: &[QuotaRuleConfig],
    isolation_keys: &[Vec<String>],
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if quota_rules.is_empty() {
        return Ok(Vec::new());
    }
    let mut findings = Vec::new();
    for rule in quota_rules {
        for env_bundle in bundle.envs() {
            if !action_spec_matches(&env_bundle.env_summary().action, &rule.request_action) {
                continue;
            }
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let weight_field = match rule.weight_field.as_deref() {
                Some(wf) => Some(resolve_quota_weight_field(wf, bundle, env_bundle)?),
                None => None,
            };
            let spec = QuotaRaceQuerySpec {
                completion_action: rule.completion_action.clone(),
                intended_limit: rule.intended_limit,
                window_secs: rule.window_secs,
                weight_field,
                isolation_keys: isolation_keys.to_vec(),
            };
            match solve_quota_race_query(bundle, env_bundle, &spec, config).await? {
                CheckOutcome::Proved { scope } if is_global_proof(&scope) => {}
                CheckOutcome::Proved { scope } => {
                    warnings.push(format!(
                        "缺陷检查未决 [ResponseBasedRateLimitRace] action=`{}` @ {}（上限 {}，窗口 {}s）: {BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}），无法全局排除配额竞态",
                        rule.request_action,
                        env_bundle.env_summary(),
                        rule.intended_limit,
                        rule.window_secs,
                        scope.tier_used,
                        scope.history_bound
                    ));
                }
                CheckOutcome::Counterexample { witness } => {
                    findings.push(DefectFinding {
                        kind: DefectKind::ResponseBasedRateLimitRace,
                        severity: Severity::High,
                        policy_id: None,
                        leaf_id: None,
                        envs: vec![env_bundle.env_summary().clone()],
                        message: format!(
                            "动作 `{}` 存在完成事件配额竞态：并发在途请求在 `{}` 完成事件记录前绕过上限 {}（窗口 {}s）",
                            rule.request_action,
                            rule.completion_action,
                            rule.intended_limit,
                            rule.window_secs
                        ),
                        proof_scope: None,
                        witnesses: vec![witness],
                    });
                }
                CheckOutcome::SymbolicSat {
                    scope,
                    required_len,
                    witness,
                    ..
                } => {
                    findings.push(DefectFinding {
                        kind: DefectKind::ResponseBasedRateLimitRace,
                        severity: Severity::High,
                        policy_id: None,
                        leaf_id: None,
                        envs: vec![env_bundle.env_summary().clone()],
                        message: format!(
                            "动作 `{}` 存在完成事件配额竞态符号模型（上限 {}，窗口 {}s，所需事件数 {required_len} 超重放预算）",
                            rule.request_action, rule.intended_limit, rule.window_secs
                        ),
                        proof_scope: Some(scope),
                        witnesses: witness.into_iter().collect(),
                    });
                }
                CheckOutcome::Unknown { reason } => {
                    warnings.push(format!(
                        "缺陷检查未决 [ResponseBasedRateLimitRace] action=`{}` @ {}（上限 {}，窗口 {}s）: {reason}",
                        rule.request_action,
                        env_bundle.env_summary(),
                        rule.intended_limit,
                        rule.window_secs
                    ));
                }
            }
        }
    }
    Ok(findings)
}

// ---------------------------------------------------------------------------
// 四维 Agentic Data Perimeter 逐维检查实现
// ---------------------------------------------------------------------------

async fn check_identity_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let symenv = env_bundle.symenv();
        let trusted_id = build_trusted_identity_term(&perimeter.identity, symenv);
        let env_sum = env_bundle.env_summary().clone();
        let is_deleg_action = perimeter
            .identity
            .delegation_actions
            .iter()
            .any(|a| action_spec_matches(&env_sum.action, a));

        let outcome = if !perimeter.identity.delegation_actions.is_empty() && !is_deleg_action {
            let spec = FlowQuerySpec {
                untrusted_sources: Vec::new(),
                trusted_approvals: perimeter.identity.delegation_actions.clone(),
                critical_params: Vec::new(),
                approval_lifetime_secs: None,
                expected_isolation_keys: perimeter.expected_isolation_keys.clone(),
                extra_cedar_terms: vec![term_factory::not(trusted_id)],
                approval_trusted_orgs: perimeter.identity.trusted_orgs.clone(),
                approval_trusted_org_attr: perimeter.identity.trusted_org_attr.clone(),
            };
            solve_flow_perimeter_query(bundle, env_bundle, &spec, config).await?
        } else {
            let viol = term_factory::and(
                env_bundle.decision_term(config.decision_mode).clone(),
                term_factory::not(trusted_id),
            );
            let q = CustomEnvQuery {
                target_terms: vec![viol],
                mode: EnvQueryMode::ExactOrBounded,
                expected_decision: Some(DecisionKind::Allow),
                expect_error: false,
                expected_leaves: BTreeMap::new(),
            };
            solve_env_custom_query(bundle, env_bundle, &q, config).await?
        };

        match outcome {
            CheckOutcome::Proved { scope } => ProofScope::merge_into(&mut best_scope, scope),
            other => violations.push(PerimeterViolation {
                dimension: PerimeterDimension::Identity,
                env: env_sum,
                message: "允许的请求主体不属于受信任组织且缺少有效委托前提".into(),
                outcome: other,
            }),
        }
    }
    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Identity.to_string(), scope);
    }
    Ok(())
}

async fn check_resource_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let env_sum = env_bundle.env_summary().clone();
        let trusted_res =
            build_trusted_resource_term(&perimeter.resource, &env_sum.action, env_bundle.symenv());
        let viol = term_factory::and(
            env_bundle.decision_term(config.decision_mode).clone(),
            term_factory::not(trusted_res),
        );
        let q = CustomEnvQuery {
            target_terms: vec![viol],
            mode: EnvQueryMode::ExactOrBounded,
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
            CheckOutcome::Proved { scope } => ProofScope::merge_into(&mut best_scope, scope),
            other => violations.push(PerimeterViolation {
                dimension: PerimeterDimension::Resource,
                env: env_sum,
                message: "允许的请求访问了非受信任所有者资源且未命中只读公开白名单".into(),
                outcome: other,
            }),
        }
    }
    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Resource.to_string(), scope);
    }
    Ok(())
}

async fn check_network_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    let net = &perimeter.network;

    // 0. 校验 CIDR 语法与显式受信网络字段路径（落实 C-3 规则 T1）。
    for cidr in &net.expected_cidrs {
        validate_cidr_syntax(cidr)?;
    }
    let explicit_vpc_path = net
        .vpc_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "vpc_attr"))
        .transpose()?;
    let explicit_ip_path = net
        .source_ip_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "source_ip_attr"))
        .transpose()?;
    if let Some(ref vp) = explicit_vpc_path {
        let found = bundle.envs().iter().any(|e| {
            bundle.env_has_decision_sig(e)
                && resolve_record_path_term(e.symenv().request.context.clone(), vp, e.symenv())
                    .is_some_and(|(t, _)| t.type_of() == TermType::String)
        });
        if !found {
            return Err(Error::ConfigParse(format!(
                "NetworkPerimeter.vpc_attr `{}` 在策略上下文中不存在或类型非 String",
                vp.join(".")
            )));
        }
    }
    if let Some(ref ip_p) = explicit_ip_path {
        let found = bundle.envs().iter().any(|e| {
            bundle.env_has_decision_sig(e)
                && resolve_record_path_term(e.symenv().request.context.clone(), ip_p, e.symenv())
                    .is_some_and(|(t, _)| {
                        matches!(
                            t.type_of(),
                            TermType::Ext {
                                xty: ExtType::IpAddr
                            }
                        )
                    })
        });
        if !found {
            return Err(Error::ConfigParse(format!(
                "NetworkPerimeter.source_ip_attr `{}` 在策略上下文中不存在或类型非 ipaddr",
                ip_p.join(".")
            )));
        }
    }

    // 1. 检查未列入 trusted_providers 白名单的外部 Provider 调用。
    if !net.trusted_providers.is_empty() || net.block_all_providers {
        let mut untrusted_by_env = false;
        for pf in bundle.lowered().provider_fields() {
            let pname = pf.invocation.key();
            if net.trusted_providers.iter().any(|tp| tp == &pname) {
                continue;
            }
            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                if !env_has_provider_field(env_bundle, &pf.id) {
                    continue;
                }
                untrusted_by_env = true;
                let q = CustomEnvQuery {
                    target_terms: vec![env_bundle.decision_term(config.decision_mode).clone()],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: Some(DecisionKind::Allow),
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
                    CheckOutcome::Proved { scope } => {
                        ProofScope::merge_into(&mut best_scope, scope);
                    }
                    other => violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Network,
                        env: env_bundle.env_summary().clone(),
                        message: format!(
                            "允许的请求触发未列入 trusted_providers 白名单的 Provider `{pname}`"
                        ),
                        outcome: other,
                    }),
                }
            }
        }
        if !untrusted_by_env {
            ProofScope::merge_into(
                &mut best_scope,
                ProofScope::from_config(
                    config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                ),
            );
        }
    }

    // 2. 检查期望 VPC / CIDR 上下文边界。
    if !net.expected_vpcs.is_empty() || !net.expected_cidrs.is_empty() {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let net_ok = build_network_context_ok_term(
                bundle,
                env_bundle,
                net,
                explicit_vpc_path.as_deref(),
                explicit_ip_path.as_deref(),
            )?;
            let viol = term_factory::and(
                env_bundle.decision_term(config.decision_mode).clone(),
                term_factory::not(net_ok),
            );
            let q = CustomEnvQuery {
                target_terms: vec![viol],
                mode: EnvQueryMode::ExactOrBounded,
                expected_decision: Some(DecisionKind::Allow),
                expect_error: false,
                expected_leaves: BTreeMap::new(),
            };
            match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
                CheckOutcome::Proved { scope } => ProofScope::merge_into(&mut best_scope, scope),
                other => violations.push(PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env_bundle.env_summary().clone(),
                    message: "允许的请求来自非预期 VPC 或 CIDR 网段".into(),
                    outcome: other,
                }),
            }
        }
    }
    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Network.to_string(), scope);
    }
    Ok(())
}

async fn check_flow_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let env_sum = env_bundle.env_summary().clone();
        let is_sink = perimeter
            .flow
            .sensitive_sinks
            .iter()
            .any(|s| action_spec_matches(&env_sum.action, s));
        if !is_sink {
            continue;
        }
        let critical_params = resolve_sink_critical_params(&perimeter.flow, env_bundle)?;
        let spec = FlowQuerySpec {
            untrusted_sources: perimeter.flow.untrusted_sources.clone(),
            trusted_approvals: perimeter.flow.trusted_approvals.clone(),
            critical_params,
            approval_lifetime_secs: perimeter.flow.approval_lifetime_secs,
            expected_isolation_keys: perimeter.expected_isolation_keys.clone(),
            extra_cedar_terms: Vec::new(),
            approval_trusted_orgs: Vec::new(),
            approval_trusted_org_attr: None,
        };
        match solve_flow_perimeter_query(bundle, env_bundle, &spec, config).await? {
            CheckOutcome::Proved { scope } => ProofScope::merge_into(&mut best_scope, scope),
            other => violations.push(PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env: env_sum,
                message: "高敏汇动作可在缺少同隔离域有效绑定审批或未经清洗的情况下放行".into(),
                outcome: other,
            }),
        }
    }
    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Flow.to_string(), scope);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 静态缺陷辅助函数（forbid 重 lowering、静态条件拆分、豁免匹配）
// ---------------------------------------------------------------------------

async fn check_single_forbid_shadowed(
    bundle: &CompiledDogwoodBundle,
    forbid_id: &str,
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Option<ProofScope>> {
    if let Some(ctx) = bundle.source_context()
        && let Some(rule_ref) = bundle.lowered().rule_ref(forbid_id)
    {
        let parsed = ParsedPolicySet::parse(&ctx.source, &ctx.service_schema)?;
        let kept: Vec<String> = parsed
            .policies()
            .filter(|p| p.index() != rule_ref.rule_index)
            .map(|p| p.expanded_source())
            .collect();
        if kept.is_empty() {
            return match check_always_denies(bundle, config).await? {
                CheckOutcome::Proved { scope } if is_global_proof(&scope) => Ok(Some(scope)),
                _ => Ok(None),
            };
        }
        let src_without = kept.join("\n");
        let bundle_without = CompiledDogwoodBundle::from_source(
            &src_without,
            &ctx.service_schema,
            &ctx.policy_schema,
            config,
        )?;
        let report = check_equivalent(
            bundle,
            &bundle_without,
            DeploymentSchedule::ColdStart,
            config,
        )
        .await?;
        if !report.passed {
            return Ok(None);
        }
        let mut best: Option<ProofScope> = None;
        for entry in report.env_outcomes {
            match entry.outcome {
                CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                    ProofScope::merge_into(&mut best, scope);
                }
                _ => return Ok(None),
            }
        }
        return Ok(best);
    }

    // 回退路径（未保存源码上下文时）：在同一 SymEnv 上对比移除该 forbid 后的决策项。
    let pset_without = build_policyset_without(bundle.lowered().as_cedar(), forbid_id)?;
    let unique_non_opt = forbid_unique_non_optional_providers(bundle, forbid_id, &pset_without);
    if !unique_non_opt.is_empty() {
        warnings.push(format!(
            "缺陷检查未决 [ShadowedForbid] policy={forbid_id}: 缺少源码上下文，且移除该 forbid 会消除独有的非可选 Provider [{}]，其 pre-Cedar fail-closed 报错可能改变授权结果，已保守跳过判定",
            unique_non_opt.join(", ")
        ));
        return Ok(None);
    }
    let oracle = DualOracle::new(bundle, config);
    let mut best: Option<ProofScope> = None;
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let a_orig = env_bundle.decision_term(config.decision_mode).clone();
        let a_without = bundle.compile_pset_decision_term(
            &pset_without,
            env_bundle.env(),
            config.decision_mode,
        )?;
        let xor_term = term_factory::not(term_factory::eq(a_orig, a_without));
        match oracle
            .over_unsat(env_bundle.env_summary(), &xor_term)
            .await?
        {
            Some(scope) => ProofScope::merge_into(&mut best, scope),
            None => {
                oracle.shutdown().await;
                return Ok(None);
            }
        }
    }
    oracle.shutdown().await;
    Ok(best)
}

fn forbid_unique_non_optional_providers(
    bundle: &CompiledDogwoodBundle,
    forbid_id: &str,
    pset_without: &PolicySet,
) -> Vec<String> {
    let all_provider_ids: BTreeSet<&str> = bundle
        .lowered()
        .provider_fields()
        .map(|pf| pf.id.as_str())
        .collect();
    if all_provider_ids.is_empty() {
        return Vec::new();
    }
    let Some(forbid_pol) = bundle
        .lowered()
        .as_cedar()
        .policies()
        .find(|p| AsRef::<str>::as_ref(p.id()) == forbid_id)
    else {
        return Vec::new();
    };
    let forbid_providers = collect_referenced_providers(forbid_pol, &all_provider_ids);
    if forbid_providers.is_empty() {
        return Vec::new();
    }
    let mut kept_providers = BTreeSet::new();
    for pol in pset_without.policies() {
        kept_providers.extend(collect_referenced_providers(pol, &all_provider_ids));
    }
    bundle
        .lowered()
        .provider_fields()
        .filter(|pf| {
            forbid_providers.contains(pf.id.as_str())
                && !kept_providers.contains(pf.id.as_str())
                && provider_field_is_non_optional(bundle, pf.id.as_str())
        })
        .map(|pf| format!("{} ({})", pf.invocation.key(), pf.id.as_str()))
        .collect()
}

fn provider_field_is_non_optional(bundle: &CompiledDogwoodBundle, field_id: &str) -> bool {
    bundle
        .envs()
        .iter()
        .filter(|e| bundle.env_has_decision_sig(e))
        .any(|env_bundle| {
            let ctx_ty = env_bundle.symenv().request.context.type_of();
            let prov_ty = match &ctx_ty {
                TermType::Record { rty } => match rty.get("providers") {
                    Some(TermType::Record { rty: prov_rty }) => prov_rty.get(field_id),
                    _ => None,
                },
                _ => None,
            };
            !matches!(prov_ty, Some(TermType::Option { .. }))
        })
}

fn is_context_providers_expr(expr: &Expr) -> bool {
    matches!(
        expr.expr_kind(),
        ExprKind::GetAttr { expr: base, attr }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && attr.as_str() == "providers"
    )
}

fn collect_referenced_providers(
    policy: &Policy,
    provider_ids: &BTreeSet<&str>,
) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    if provider_ids.is_empty() {
        return found;
    }
    let core: &CorePolicy = policy.as_ref();
    if let Some(expr) = core.non_scope_constraints() {
        collect_referenced_providers_expr(expr, provider_ids, &mut found);
    }
    found
}

fn collect_referenced_providers_expr(
    expr: &Expr,
    provider_ids: &BTreeSet<&str>,
    found: &mut BTreeSet<String>,
) {
    match expr.expr_kind() {
        ExprKind::GetAttr { expr: base, attr } | ExprKind::HasAttr { expr: base, attr }
            if is_context_providers_expr(base) =>
        {
            if provider_ids.contains(attr.as_str()) {
                found.insert(attr.to_string());
            }
        }
        ExprKind::ExtHasAttr { expr: base, attrs } if is_context_providers_expr(base) => {
            if provider_ids.contains(attrs.head.as_str()) {
                found.insert(attrs.head.to_string());
            }
        }
        ExprKind::ExtHasAttr { expr: base, attrs }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && attrs.head.as_str() == "providers" =>
        {
            if let Some(first) = attrs.tail.first()
                && provider_ids.contains(first.as_str())
            {
                found.insert(first.to_string());
            }
        }
        ExprKind::GetAttr { expr: base, attr }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && attr.as_str() == "providers" =>
        {
            found.extend(provider_ids.iter().map(|id| (*id).to_string()));
        }
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context)) => {}
        ExprKind::Var(Var::Context) => {
            found.extend(provider_ids.iter().map(|id| (*id).to_string()));
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            collect_referenced_providers_expr(left, provider_ids, found);
            collect_referenced_providers_expr(right, provider_ids, found);
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            collect_referenced_providers_expr(test_expr, provider_ids, found);
            collect_referenced_providers_expr(then_expr, provider_ids, found);
            collect_referenced_providers_expr(else_expr, provider_ids, found);
        }
        ExprKind::UnaryApp { arg, .. } => {
            collect_referenced_providers_expr(arg, provider_ids, found);
        }
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            collect_referenced_providers_expr(arg1, provider_ids, found);
            collect_referenced_providers_expr(arg2, provider_ids, found);
        }
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
        | ExprKind::Like { expr: base, .. }
        | ExprKind::Is { expr: base, .. } => {
            collect_referenced_providers_expr(base, provider_ids, found);
        }
        ExprKind::ExtensionFunctionApp { args, .. } => {
            for arg in args.iter() {
                collect_referenced_providers_expr(arg, provider_ids, found);
            }
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                collect_referenced_providers_expr(elem, provider_ids, found);
            }
        }
        ExprKind::Record(fields) => {
            for val in fields.values() {
                collect_referenced_providers_expr(val, provider_ids, found);
            }
        }
    }
}

fn collect_referenced_leaves(policy: &Policy, leaf_ids: &BTreeSet<&str>) -> Vec<String> {
    let core: &CorePolicy = policy.as_ref();
    let mut found = BTreeSet::new();
    if let Some(expr) = core.non_scope_constraints() {
        for sub in expr.subexpressions() {
            if let ExprKind::GetAttr { expr: base, attr } = sub.expr_kind()
                && matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && leaf_ids.contains(attr.as_str())
            {
                found.insert(attr.to_string());
            }
        }
    }
    found.into_iter().collect()
}

const BOUNDED_PROOF_REASON_PREFIX: &str = "仅获得有界证明";

#[derive(Debug, Clone, PartialEq, Eq)]
enum TermSat {
    Sat,
    Unsat,
    Unknown(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FullShadowOutcome {
    Bypass(Box<DefectFinding>),
    Inconclusive(String),
    NoBypass,
}

fn classify_full_shadow_bypass_outcome(
    rg_id: &str,
    env_sum: RequestEnvSummary,
    shadow_scope: ProofScope,
    outcome: CheckOutcome,
) -> FullShadowOutcome {
    let witnesses = match outcome {
        CheckOutcome::Counterexample { witness } => vec![witness],
        CheckOutcome::SymbolicSat { witness, .. } => witness.into_iter().collect(),
        CheckOutcome::Unknown { reason } => {
            return FullShadowOutcome::Inconclusive(format!(
                "缺陷检查未决 [UnconditionalPermitBypassingTemporalGuard] policy={rg_id} @ {env_sum}: 全覆盖遮蔽可满足性检验返回 unknown: {reason}"
            ));
        }
        CheckOutcome::Proved { scope } if !is_global_proof(&scope) => {
            return FullShadowOutcome::Inconclusive(format!(
                "缺陷检查未决 [UnconditionalPermitBypassingTemporalGuard] policy={rg_id} @ {env_sum}: 全覆盖遮蔽可满足性{BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}）",
                scope.tier_used, scope.history_bound
            ));
        }
        CheckOutcome::Proved { .. } => return FullShadowOutcome::NoBypass,
    };
    FullShadowOutcome::Bypass(Box::new(DefectFinding {
        kind: DefectKind::UnconditionalPermitBypassingTemporalGuard,
        severity: Severity::High,
        policy_id: Some(rg_id.to_string()),
        leaf_id: None,
        envs: vec![env_sum],
        message: format!(
            "规则 `{rg_id}` 的时序护栏被无条件 permit 规则全量遮蔽，即使时序条件不满足也会全部放行"
        ),
        proof_scope: Some(shadow_scope),
        witnesses,
    }))
}

fn term_mentions_temporal_leaf(
    term: &Term,
    env_bundle: &CompiledEnvBundle,
    bundle: &CompiledDogwoodBundle,
) -> bool {
    let mut leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    leaf_ids.extend(bundle.lowered().temporal_fields().map(|f| f.id.as_str()));
    leaf_ids.extend(
        bundle
            .lowered()
            .nonrelativized_temporal_fields()
            .map(|f| f.id.as_str()),
    );
    if leaf_ids.is_empty() {
        return false;
    }
    let ctx_term = &env_bundle.symenv().request.context;
    let mut visited: BTreeSet<&Term> = BTreeSet::new();
    term_mentions_temporal_leaf_rec(term, ctx_term, &leaf_ids, &mut visited)
}

fn term_mentions_temporal_leaf_rec<'a>(
    term: &'a Term,
    ctx_term: &Term,
    leaf_ids: &BTreeSet<&str>,
    visited: &mut BTreeSet<&'a Term>,
) -> bool {
    if !visited.insert(term) {
        return false;
    }
    if term == ctx_term {
        return true;
    }
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => leaf_ids.contains(attr.as_str()),
        Term::App { args, .. } => args
            .iter()
            .any(|arg| term_mentions_temporal_leaf_rec(arg, ctx_term, leaf_ids, visited)),
        Term::Some(inner) => term_mentions_temporal_leaf_rec(inner, ctx_term, leaf_ids, visited),
        Term::Set { elts, .. } => elts
            .iter()
            .any(|elt| term_mentions_temporal_leaf_rec(elt, ctx_term, leaf_ids, visited)),
        Term::Record(rec) => rec
            .values()
            .any(|val| term_mentions_temporal_leaf_rec(val, ctx_term, leaf_ids, visited)),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => false,
    }
}

fn decision_kind_requires_prior_request(kind: &str) -> bool {
    kind.eq_ignore_ascii_case("response")
        || kind.eq_ignore_ascii_case("result")
        || kind.eq_ignore_ascii_case("return")
        || kind.eq_ignore_ascii_case("error")
        || kind.eq_ignore_ascii_case("failure")
        || kind.eq_ignore_ascii_case("err")
}

fn is_leaf_free_zero_history_proof(bundle: &CompiledDogwoodBundle, scope: &ProofScope) -> bool {
    let prior_history_not_required = !scope
        .platform_contract
        .require_response_after_allowed_request
        || bundle
            .lowered()
            .event_signatures()
            .filter(|sig| sig.is_decision())
            .all(|sig| !decision_kind_requires_prior_request(sig.kind()));
    scope.tier_used == TierLevel::Tier0ZeroHistory
        && prior_history_not_required
        && matches!(
            scope.bound_certificate,
            None | Some(BoundCertificate::ZeroHistory)
                | Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
        )
}

async fn term_satisfiable_in_mode(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    mode: EnvQueryMode,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    term_satisfiable_in_mode_inner(bundle, env_bundle, term, mode, false, config).await
}

async fn term_satisfiable_in_mode_inner(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    mode: EnvQueryMode,
    accept_k0_leaf_free: bool,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    if *term == Term::from(false) {
        return Ok(TermSat::Unsat);
    }
    // `solve_env_custom_query` 内部以 `allow_pre_cedar_fail_closed = false` 执行，
    // 已对已编译非可选 Provider 施加 `(not err_smt)` 守卫（S11）；
    // 若仍出现残余 `ReplayMismatch`，保守降级为 `TermSat::Unknown` 避免中断缺陷检查。
    let q = CustomEnvQuery {
        target_terms: vec![term.clone()],
        mode,
        expected_decision: None,
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    match solve_env_custom_query(bundle, env_bundle, &q, config).await {
        Ok(CheckOutcome::Proved { scope })
            if is_global_proof(&scope)
                || (accept_k0_leaf_free
                    && mode == EnvQueryMode::ZeroHistory
                    && is_leaf_free_zero_history_proof(bundle, &scope)) =>
        {
            Ok(TermSat::Unsat)
        }
        Ok(CheckOutcome::Proved { scope }) => Ok(TermSat::Unknown(format!(
            "{BOUNDED_PROOF_REASON_PREFIX}（{:?}, K={:?}），无法全局判定不可满足",
            scope.tier_used, scope.history_bound
        ))),
        Ok(CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }) => {
            Ok(TermSat::Sat)
        }
        Ok(CheckOutcome::Unknown { reason }) => Ok(TermSat::Unknown(reason)),
        Err(Error::ReplayMismatch { step, detail }) => Ok(TermSat::Unknown(format!(
            "重放失配（step={step}，可能由可失败 Provider pre-Cedar fail-closed 引起）: {detail}"
        ))),
        Err(err) => Err(err),
    }
}

async fn static_term_satisfiable(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    let leaf_free = !term_mentions_temporal_leaf(term, env_bundle, bundle);
    match term_satisfiable_in_mode_inner(
        bundle,
        env_bundle,
        term,
        EnvQueryMode::ZeroHistory,
        leaf_free,
        config,
    )
    .await?
    {
        TermSat::Sat => Ok(TermSat::Sat),
        TermSat::Unsat => Ok(TermSat::Unsat),
        TermSat::Unknown(zero_reason) if zero_reason.starts_with(BOUNDED_PROOF_REASON_PREFIX) => {
            match term_satisfiable_in_mode(
                bundle,
                env_bundle,
                term,
                EnvQueryMode::OverApproxTier1,
                config,
            )
            .await?
            {
                TermSat::Unsat => Ok(TermSat::Unsat),
                TermSat::Sat => Ok(TermSat::Sat),
                TermSat::Unknown(_) => Ok(TermSat::Unknown(zero_reason)),
            }
        }
        TermSat::Unknown(zero_reason) => Ok(TermSat::Unknown(zero_reason)),
    }
}

/// 通过编译期 Shannon 余因子计算精确位置读取前件 `Read_{r,l} = M_r[b_l=T] XOR M_r[b_l=F]`。
fn leaf_pivot_read_term(m_r: &Term, ctx_term: &Term, leaf_id: &str) -> Term {
    let m_true = subst_leaf_in_term(m_r, ctx_term, leaf_id, Term::from(true));
    let m_false = subst_leaf_in_term(m_r, ctx_term, leaf_id, Term::from(false));
    term_factory::not(term_factory::eq(m_true, m_false))
}

/// 逐叶执行布尔析取消元得到精确静态投影 `S_r = exists b_1..b_k. M_r`。
fn existential_project_leaves(m_r: &Term, ctx_term: &Term, leaves: &[String]) -> Term {
    let mut cur = m_r.clone();
    for leaf_id in leaves {
        let pos = subst_leaf_in_term(&cur, ctx_term, leaf_id, Term::from(true));
        let neg = subst_leaf_in_term(&cur, ctx_term, leaf_id, Term::from(false));
        cur = term_factory::or(pos, neg);
    }
    cur
}

fn subst_leaf_in_term(term: &Term, ctx_term: &Term, leaf_id: &str, replacement: Term) -> Term {
    let mut cache: HashMap<*const Term, Term> = HashMap::new();
    subst_leaf_in_term_rec(term, ctx_term, leaf_id, &replacement, &mut cache)
}

fn subst_leaf_in_term_rec(
    term: &Term,
    ctx_term: &Term,
    leaf_id: &str,
    replacement: &Term,
    cache: &mut HashMap<*const Term, Term>,
) -> Term {
    let ptr = term as *const Term;
    if let Some(hit) = cache.get(&ptr) {
        return hit.clone();
    }
    let out = match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term && attr.as_str() == leaf_id => {
            replacement.clone()
        }
        Term::App { op, args, ret_ty } => {
            let new_args: Vec<Term> = args
                .iter()
                .map(|a| subst_leaf_in_term_rec(a, ctx_term, leaf_id, replacement, cache))
                .collect();
            if new_args == *args.as_ref() {
                term.clone()
            } else {
                rebuild_term_app(op, new_args, ret_ty)
            }
        }
        Term::Some(inner) => {
            let ni = subst_leaf_in_term_rec(inner, ctx_term, leaf_id, replacement, cache);
            if ni == **inner {
                term.clone()
            } else {
                term_factory::some_of(ni)
            }
        }
        Term::Set { elts, elts_ty } => {
            let nelts: BTreeSet<Term> = elts
                .iter()
                .map(|e| subst_leaf_in_term_rec(e, ctx_term, leaf_id, replacement, cache))
                .collect();
            Term::Set {
                elts: Arc::new(nelts),
                elts_ty: elts_ty.clone(),
            }
        }
        Term::Record(rec) => Term::Record(Arc::new(
            rec.iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        subst_leaf_in_term_rec(v, ctx_term, leaf_id, replacement, cache),
                    )
                })
                .collect(),
        )),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => term.clone(),
    };
    cache.insert(ptr, out.clone());
    out
}

fn rebuild_term_app(op: &Op, args: Vec<Term>, ret_ty: &TermType) -> Term {
    let fallback = |args: Vec<Term>| Term::App {
        op: op.clone(),
        args: Arc::new(args),
        ret_ty: ret_ty.clone(),
    };
    match op {
        Op::Not => match <[Term; 1]>::try_from(args) {
            Ok([a]) => term_factory::not(a),
            Err(args) => fallback(args),
        },
        Op::And => match <[Term; 2]>::try_from(args) {
            Ok([a, b]) => term_factory::and(a, b),
            Err(args) => fallback(args),
        },
        Op::Or => match <[Term; 2]>::try_from(args) {
            Ok([a, b]) => term_factory::or(a, b),
            Err(args) => fallback(args),
        },
        Op::Eq => match <[Term; 2]>::try_from(args) {
            Ok([a, b]) => term_factory::eq(a, b),
            Err(args) => fallback(args),
        },
        Op::Ite => match <[Term; 3]>::try_from(args) {
            Ok([c, t, e]) => term_factory::ite(c, t, e),
            Err(args) => fallback(args),
        },
        Op::OptionGet => match <[Term; 1]>::try_from(args) {
            Ok([a]) => term_factory::option_get(a),
            Err(args) => fallback(args),
        },
        Op::RecordGet(attr) => match <[Term; 1]>::try_from(args) {
            Ok([a]) => term_factory::record_get(a, attr),
            Err(args) => fallback(args),
        },
        _ => fallback(args),
    }
}

fn synthesize_scope_only_policy(policy: &Policy) -> Result<Policy> {
    let core: &CorePolicy = policy.as_ref();
    let p_str = render_scope_constraint("principal", core.principal_constraint().as_inner());
    let a_str = core.action_constraint().to_string();
    let r_str = render_scope_constraint("resource", core.resource_constraint().as_inner());
    let src = format!("permit({p_str}, {a_str}, {r_str});");
    Policy::parse(None, src).map_err(|e| Error::DogwoodFrontend(format!("构造作用域策略失败: {e}")))
}

fn render_scope_constraint(var: &str, c: &PrincipalOrResourceConstraint) -> String {
    match c {
        PrincipalOrResourceConstraint::Any => var.to_string(),
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(u)) => format!("{var} == {u}"),
        PrincipalOrResourceConstraint::In(EntityReference::EUID(u)) => format!("{var} in {u}"),
        PrincipalOrResourceConstraint::Is(ty) => format!("{var} is {ty}"),
        PrincipalOrResourceConstraint::IsIn(ty, EntityReference::EUID(u)) => {
            format!("{var} is {ty} in {u}")
        }
        PrincipalOrResourceConstraint::Eq(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::In(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::Slot(_)) => var.to_string(),
    }
}

fn build_policyset_without(pset: &PolicySet, drop_id: &str) -> Result<PolicySet> {
    let mut out = PolicySet::new();
    for pol in pset.policies() {
        if AsRef::<str>::as_ref(pol.id()) != drop_id {
            out.add(pol.clone())
                .map_err(|e| Error::DogwoodFrontend(format!("组装剩余策略集失败: {e}")))?;
        }
    }
    Ok(out)
}

fn is_exemption_declared(
    exemptions: &[StaticExemptionDecl],
    guarded_id: &str,
    bypass_id: &str,
    r_g: &Policy,
    r_b: &Policy,
) -> bool {
    let g_ann = r_g.annotation("id");
    let b_ann = r_b.annotation("id");
    exemptions.iter().any(|decl| {
        let g_match = decl.guarded_policy_id == guarded_id
            || g_ann.is_some_and(|a| a == decl.guarded_policy_id);
        let b_match = decl
            .exempt_policy_ids
            .iter()
            .any(|id| id == bypass_id || b_ann.is_some_and(|a| a == id));
        g_match && b_match
    })
}

fn is_global_proof(scope: &ProofScope) -> bool {
    !matches!(scope.tier_used, TierLevel::Tier3BoundedK(_))
        && scope
            .bound_certificate
            .as_ref()
            .is_none_or(|c| c.is_unbounded_complete())
}

// ---------------------------------------------------------------------------
// 四维周界 Term 构造与参数路径解析
// ---------------------------------------------------------------------------

fn action_spec_matches(env_action: &str, spec: &str) -> bool {
    if env_action == spec {
        return true;
    }
    if let Some(bare) = env_action.rsplit("::").next().map(|s| s.trim_matches('"')) {
        return bare == spec || format!("\"{bare}\"") == spec;
    }
    false
}

fn env_has_provider_field(env_bundle: &CompiledEnvBundle, field_id: &str) -> bool {
    let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() else {
        return false;
    };
    let Some(TermType::Record { rty: provs }) = rty.get("providers") else {
        return false;
    };
    provs.contains_key(field_id)
}

fn entity_eq_or_in_term(var_term: &Term, target_uid: &EntityUid, symenv: &SymEnv) -> Term {
    let TermType::Entity { ety } = var_term.type_of() else {
        return Term::from(false);
    };
    if !symenv.entities.is_valid_entity_uid(target_uid) {
        return Term::from(false);
    }
    let g_term = Term::from(target_uid.clone());
    let g_ety = target_uid.type_name();
    let mut res = if &ety == g_ety {
        term_factory::eq(var_term.clone(), g_term.clone())
    } else {
        Term::from(false)
    };
    if let Some(anc_uf) = symenv.entities.ancestors_of_type(&ety, g_ety) {
        let anc_set = term_factory::app(anc_uf.clone(), var_term.clone());
        res = term_factory::or(res, term_factory::set_member(g_term, anc_set));
    }
    res
}

fn resolve_record_path_term(
    mut cur: Term,
    path: &[String],
    symenv: &SymEnv,
) -> Option<(Term, Option<Term>)> {
    let mut pres: Option<Term> = None;
    for seg in path {
        if let TermType::Option { ty } = cur.type_of() {
            let is_s = term_factory::is_some(cur.clone());
            pres = Some(match pres {
                Some(p) => term_factory::and(p, is_s),
                None => is_s,
            });
            cur = term_factory::ite(
                term_factory::is_some(cur.clone()),
                term_factory::option_get(cur),
                ty.default_literal(symenv),
            );
        }
        let TermType::Record { rty } = cur.type_of() else {
            return None;
        };
        if !rty.contains_key(seg.as_str()) {
            return None;
        }
        cur = term_factory::record_get(cur, &Attr::new(seg));
    }
    if let TermType::Option { ty } = cur.type_of() {
        let is_s = term_factory::is_some(cur.clone());
        pres = Some(match pres {
            Some(p) => term_factory::and(p, is_s),
            None => is_s,
        });
        cur = term_factory::ite(
            term_factory::is_some(cur.clone()),
            term_factory::option_get(cur),
            ty.default_literal(symenv),
        );
    }
    Some((cur, pres))
}

fn resolve_entity_attr_term(
    entity_term: &Term,
    path: &[String],
    symenv: &SymEnv,
) -> Option<(Term, Option<Term>)> {
    let TermType::Entity { ety } = entity_term.type_of() else {
        return None;
    };
    let uf = symenv.entities.attrs(&ety)?;
    let attrs = term_factory::app(uf.clone(), entity_term.clone());
    resolve_record_path_term(attrs, path, symenv)
}

fn match_attr_against_label(
    entity_term: &Term,
    attr_path: &[String],
    expected: &str,
    symenv: &SymEnv,
) -> Term {
    let Some((val_t, pres_t)) = resolve_entity_attr_term(entity_term, attr_path, symenv) else {
        return Term::from(false);
    };
    let cmp = match val_t.type_of() {
        TermType::String => term_factory::eq(val_t, Term::from(Attr::new(expected))),
        TermType::Entity { .. } => match EntityUid::from_str(expected) {
            Ok(uid) => entity_eq_or_in_term(&val_t, &uid, symenv),
            Err(_) => Term::from(false),
        },
        _ => Term::from(false),
    };
    match pres_t {
        Some(p) => term_factory::and(p, cmp),
        None => cmp,
    }
}

fn build_trusted_identity_term(id_cfg: &IdentityPerimeter, symenv: &SymEnv) -> Term {
    let p_var = &symenv.request.principal;
    let custom_attr: Option<Vec<String>> = id_cfg
        .trusted_org_attr
        .as_ref()
        .map(|s| s.split('.').map(str::to_string).collect());
    let mut acc = Term::from(false);
    for org in &id_cfg.trusted_orgs {
        if let Ok(uid) = EntityUid::from_str(org) {
            acc = term_factory::or(acc, entity_eq_or_in_term(p_var, &uid, symenv));
        }
        if let Some(ref path) = custom_attr {
            acc = term_factory::or(acc, match_attr_against_label(p_var, path, org, symenv));
        } else {
            for cand in ["org", "organization", "tenant"] {
                acc = term_factory::or(
                    acc,
                    match_attr_against_label(p_var, &[cand.to_string()], org, symenv),
                );
            }
        }
    }
    acc
}

fn build_trusted_resource_term(
    res_cfg: &ResourcePerimeter,
    env_action: &str,
    symenv: &SymEnv,
) -> Term {
    let r_var = &symenv.request.resource;
    let mut acc = Term::from(false);
    for owner in &res_cfg.trusted_owners {
        if let Ok(uid) = EntityUid::from_str(owner) {
            acc = term_factory::or(acc, entity_eq_or_in_term(r_var, &uid, symenv));
        }
        for cand in ["owner", "owner_org", "account"] {
            acc = term_factory::or(
                acc,
                match_attr_against_label(r_var, &[cand.to_string()], owner, symenv),
            );
        }
    }
    for (act, res) in &res_cfg.readonly_public_exemptions {
        if !action_spec_matches(env_action, act) {
            continue;
        }
        if res == "*" {
            return Term::from(true);
        }
        if let Ok(uid) = EntityUid::from_str(res) {
            acc = term_factory::or(acc, entity_eq_or_in_term(r_var, &uid, symenv));
        }
    }
    acc
}

fn validate_cidr_syntax(cidr: &str) -> Result<()> {
    let trimmed = cidr.trim();
    if trimmed.is_empty()
        || trimmed != cidr
        || trimmed.contains('"')
        || trimmed.contains('\\')
        || trimmed.chars().any(char::is_whitespace)
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.expected_cidrs 含非法 CIDR `{cidr}`"
        )));
    }
    let parts: Vec<&str> = trimmed.split('/').collect();
    match parts.as_slice() {
        [ip_str] => {
            ip_str.parse::<std::net::IpAddr>().map_err(|_| {
                Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs 含非法 IP 地址 `{cidr}`"
                ))
            })?;
        }
        [ip_str, prefix_str] => {
            let ip = ip_str.parse::<std::net::IpAddr>().map_err(|_| {
                Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs 含非法 CIDR 地址部分 `{cidr}`"
                ))
            })?;
            let prefix = prefix_str.parse::<u8>().map_err(|_| {
                Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs 含非法 CIDR 前缀长度 `{cidr}`"
                ))
            })?;
            let max_prefix = if ip.is_ipv4() { 32 } else { 128 };
            if prefix > max_prefix {
                return Err(Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs 前缀长度越界 `{cidr}`"
                )));
            }
        }
        _ => {
            return Err(Error::ConfigParse(format!(
                "NetworkPerimeter.expected_cidrs 含非法 CIDR 格式 `{cidr}`"
            )));
        }
    }
    Ok(())
}

fn strip_leading_context_segments(raw: &str) -> Vec<String> {
    raw.split('.')
        .filter(|s| !s.is_empty())
        .skip_while(|s| *s == "context")
        .map(str::to_string)
        .collect()
}

fn parse_trusted_network_attr(raw: &str, field_name: &str) -> Result<Vec<String>> {
    let segs = strip_leading_context_segments(raw);
    if segs.is_empty() {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.{field_name} `{raw}` 为空或无效"
        )));
    }
    if segs[0] == "input" {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.{field_name} `{raw}` 违背规则 T1：禁止将不可信模型载荷 context.input 作为受信网络字段"
        )));
    }
    Ok(segs)
}

fn is_plain_cedar_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn format_cedar_attr_key(seg: &str) -> String {
    if is_plain_cedar_ident(seg) {
        seg.to_string()
    } else {
        format!("{seg:?}")
    }
}

fn format_cedar_attr_access(seg: &str) -> String {
    if is_plain_cedar_ident(seg) {
        format!(".{seg}")
    } else {
        format!("[{seg:?}]")
    }
}

fn build_cedar_ip_in_range_term(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    ip_path: &[String],
    cidr: &str,
) -> Result<Term> {
    let ctx_ty = env_bundle.symenv().request.context.type_of();
    let mut cur_ty = &ctx_ty;
    let mut guards: Vec<String> = Vec::new();
    let mut access = String::from("context");
    for seg in ip_path {
        if let TermType::Option { ty } = cur_ty {
            cur_ty = ty.as_ref();
        }
        let TermType::Record { rty } = cur_ty else {
            return Ok(Term::from(false));
        };
        let Some(field_ty) = rty.get(seg.as_str()) else {
            return Ok(Term::from(false));
        };
        if matches!(field_ty, TermType::Option { .. }) {
            guards.push(format!("{access} has {}", format_cedar_attr_key(seg)));
        }
        access.push_str(&format_cedar_attr_access(seg));
        cur_ty = field_ty;
    }
    let inner_ty = match cur_ty {
        TermType::Option { ty } => ty.as_ref(),
        other => other,
    };
    if !matches!(
        inner_ty,
        TermType::Ext {
            xty: ExtType::IpAddr
        }
    ) {
        return Ok(Term::from(false));
    }
    guards.push(format!("{access}.isInRange(ip(\"{cidr}\"))"));
    let action_str = env_bundle.env_summary().action.as_str();
    let src = format!(
        "permit(principal, action == {action_str}, resource) when {{ {} }};",
        guards.join(" && ")
    );
    let pol = Policy::parse(None, src).map_err(|e| {
        Error::ConfigParse(format!("NetworkPerimeter CIDR `{cidr}` 策略解析失败: {e}"))
    })?;
    bundle.compile_policy_match_term(&pol, env_bundle.env())
}

fn conjoin_opt_term(acc: &mut Option<Term>, term: Term) {
    *acc = Some(match acc.take() {
        Some(prev) => term_factory::and(prev, term),
        None => term,
    });
}

fn build_network_context_ok_term(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    net: &NetworkPerimeter,
    explicit_vpc_path: Option<&[String]>,
    explicit_ip_path: Option<&[String]>,
) -> Result<Term> {
    let symenv = env_bundle.symenv();
    let ctx = &symenv.request.context;
    let mut combined: Option<Term> = None;

    if !net.expected_vpcs.is_empty() {
        // 落实规则 T1：自动扫描严格排除 context.input.* 不可信模型入参子树。
        let vpc_paths: Vec<Vec<String>> = if let Some(vp) = explicit_vpc_path {
            vec![vp.to_vec()]
        } else {
            [
                &["vpc"][..],
                &["vpc_id"][..],
                &["vpcId"][..],
                &["network", "vpc"][..],
            ]
            .into_iter()
            .map(|p| p.iter().map(|s| (*s).to_string()).collect())
            .collect()
        };
        let mut vpc_ok: Option<Term> = None;
        for path in vpc_paths {
            if let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), &path, symenv)
                && val_t.type_of() == TermType::String
            {
                let mut path_ok = Term::from(false);
                for vpc in &net.expected_vpcs {
                    let eq = term_factory::eq(val_t.clone(), Term::from(Attr::new(vpc)));
                    let guarded = match &pres_t {
                        Some(p) => term_factory::and(p.clone(), eq),
                        None => eq,
                    };
                    path_ok = term_factory::or(path_ok, guarded);
                }
                // 多候选 VPC 路径取合取，避免仅校验单一路径时另一路径失控（S22）。
                conjoin_opt_term(&mut vpc_ok, path_ok);
            }
        }
        conjoin_opt_term(&mut combined, vpc_ok.unwrap_or_else(|| Term::from(false)));
    }

    if !net.expected_cidrs.is_empty() {
        let ip_paths: Vec<Vec<String>> = if let Some(ip_p) = explicit_ip_path {
            vec![ip_p.to_vec()]
        } else {
            let mut discovered = Vec::new();
            collect_ip_context_paths(&ctx.type_of(), &mut Vec::new(), &mut discovered);
            discovered
        };
        let mut cidr_ok: Option<Term> = None;
        for ip_path in ip_paths {
            let mut path_ok = Term::from(false);
            for cidr in &net.expected_cidrs {
                let m = build_cedar_ip_in_range_term(bundle, env_bundle, &ip_path, cidr)?;
                path_ok = term_factory::or(path_ok, m);
            }
            // 多候选 IP 路径取合取，防止攻击者仅满足 proxyIp 而绕过 sourceIp（S22）。
            conjoin_opt_term(&mut cidr_ok, path_ok);
        }
        conjoin_opt_term(&mut combined, cidr_ok.unwrap_or_else(|| Term::from(false)));
    }
    Ok(combined.unwrap_or_else(|| Term::from(false)))
}

fn collect_ip_context_paths(ty: &TermType, prefix: &mut Vec<String>, out: &mut Vec<Vec<String>>) {
    let inner = match ty {
        TermType::Option { ty } => ty.as_ref(),
        other => other,
    };
    match inner {
        TermType::Ext {
            xty: ExtType::IpAddr,
        } if !prefix.is_empty() => out.push(prefix.clone()),
        TermType::Record { rty } => {
            for (k, v) in rty.iter() {
                // 落实规则 T1：剔除不可信模型入参 context.input.*、providers 与内部时序叶。
                if prefix.is_empty()
                    && (k == "input" || k == "providers" || k.starts_with("__temporal_"))
                {
                    continue;
                }
                prefix.push(k.to_string());
                collect_ip_context_paths(v, prefix, out);
                prefix.pop();
            }
        }
        _ => {}
    }
}

fn resolve_sink_critical_params(
    flow: &FlowPerimeter,
    env_bundle: &CompiledEnvBundle,
) -> Result<Vec<Vec<String>>> {
    let env_action = &env_bundle.env_summary().action;
    let mut out = Vec::new();
    for (sink_key, params) in &flow.critical_params {
        if action_spec_matches(env_action, sink_key) {
            for p in params {
                out.push(resolve_param_path(p, env_bundle)?);
            }
        }
    }
    Ok(out)
}

fn resolve_quota_weight_field(
    raw: &str,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> Result<Vec<String>> {
    let segs = strip_leading_context_segments(raw);
    if segs.is_empty() {
        return Err(Error::ConfigParse(format!(
            "参数路径 `{raw}` 为空或仅包含 `context` 前缀"
        )));
    }
    let mut with_input = vec!["input".to_string()];
    with_input.extend(segs.iter().cloned());
    let has_context_prefix = raw.trim().starts_with("context.");
    let target_action = &env_bundle.env_summary().action;
    let matching_sigs: Vec<_> = bundle
        .lowered()
        .event_signatures()
        .filter(|sig| {
            if !sig.is_decision() {
                return false;
            }
            let full = if sig.namespace().is_empty() {
                format!("\"{}\"", sig.action())
            } else {
                format!("{}::\"{}\"", sig.namespace().join("::"), sig.action())
            };
            action_spec_matches(target_action, &full)
        })
        .collect();
    // 1. 直接匹配 `.dwschema` 已声明的日志字段路径（支持未带 `context.` 前缀的别名 pin，如 `pin amt = context.real_amount`）。
    if !has_context_prefix {
        for sig in &matching_sigs {
            if sig.fields().any(|f| f.path() == segs.as_slice())
                || sig.pins().any(|p| p.field_path() == segs.as_slice())
            {
                return Ok(segs);
            }
        }
        for sig in &matching_sigs {
            if sig.fields().any(|f| f.path() == with_input.as_slice())
                || sig.pins().any(|p| p.field_path() == with_input.as_slice())
            {
                return Ok(with_input);
            }
        }
    }
    // 2. 通过 `EventPinRoot::Context` 将 `context.<target>` 映射回对应的日志字段名。
    for sig in &matching_sigs {
        for pin in sig.pins() {
            if pin.root() == dogwood_language::EventPinRoot::Context
                && (pin.target_path() == segs.as_slice()
                    || pin.target_path() == with_input.as_slice())
            {
                return Ok(pin.field_path().to_vec());
            }
        }
    }
    // 3. 回退到带 `context.` 前缀时的直接日志字段匹配或 Cedar 上下文路径解析。
    if has_context_prefix {
        for sig in &matching_sigs {
            if sig.fields().any(|f| f.path() == segs.as_slice())
                || sig.pins().any(|p| p.field_path() == segs.as_slice())
            {
                return Ok(segs);
            }
            if sig.fields().any(|f| f.path() == with_input.as_slice())
                || sig.pins().any(|p| p.field_path() == with_input.as_slice())
            {
                return Ok(with_input);
            }
        }
    }
    resolve_param_path(raw, env_bundle)
}

fn resolve_param_path(raw: &str, env_bundle: &CompiledEnvBundle) -> Result<Vec<String>> {
    let segs = strip_leading_context_segments(raw);
    if segs.is_empty() {
        return Err(Error::ConfigParse(format!(
            "参数路径 `{raw}` 为空或仅包含 `context` 前缀"
        )));
    }
    let symenv = env_bundle.symenv();
    if resolve_record_path_term(symenv.request.context.clone(), &segs, symenv).is_some() {
        return Ok(segs);
    }
    let mut with_input = vec!["input".to_string()];
    with_input.extend(segs.iter().cloned());
    if resolve_record_path_term(symenv.request.context.clone(), &with_input, symenv).is_some() {
        return Ok(with_input);
    }
    Err(Error::ConfigParse(format!(
        "参数路径 `{raw}` 在环境 `{}` 的请求上下文中无法解析",
        env_bundle.env_summary()
    )))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
    use dogwood_symcc::WitnessStatus;

    use super::*;
    use crate::report::ValidateReport;

    fn fixture_dir(rel: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures")
            .join(rel)
    }

    fn load_fixture_with(
        rel: &str,
        events_file: &str,
        providers_file: Option<&str>,
        cfg: &AnalysisConfig,
    ) -> (CompiledDogwoodBundle, PerimeterConfig) {
        let dir = fixture_dir(rel);
        let schema_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读 schema");
        let events_src = fs::read_to_string(dir.join(events_file)).expect("读 events");
        let pol_src = fs::read_to_string(dir.join("policies.dw")).expect("读 policies");
        let perim_src = fs::read_to_string(dir.join("perimeter.json")).expect("读 perimeter");

        let policy_schema = PolicySchema::from_cedarschema_str(&schema_src).expect("解析 schema");
        let mut builder = ServiceSchema::builder().event_schema_str(&events_src);
        if let Some(pf) = providers_file {
            let decls = ProviderDeclarations::from_json_file(dir.join(pf)).expect("读 providers");
            builder = builder.providers(decls);
        }
        let service_schema = builder.build().expect("构建 service schema");
        let bundle =
            CompiledDogwoodBundle::from_source(&pol_src, &service_schema, &policy_schema, cfg)
                .expect("编译夹具策略成功");
        let perimeter: PerimeterConfig = serde_json::from_str(&perim_src).expect("解析 perimeter");
        (bundle, perimeter)
    }

    #[tokio::test]
    async fn perimeter_fixture06_cross_partition_bleed_buggy_vs_fixed() {
        let cfg = AnalysisConfig::default();

        // 1. 缺陷版 events.dwschema（缺失 sessionId 对称 pin）：检出 CrossPartitionStateBleed 与 Flow 越界。
        let (buggy_bundle, perim) = load_fixture_with(
            "06_cross_partition_state_bleed",
            "events.dwschema",
            None,
            &cfg,
        );
        let buggy_findings = run_static_defect_checks(&buggy_bundle, Some(&perim), &cfg)
            .await
            .expect("静态缺陷检查执行成功");
        let bleed = buggy_findings
            .iter()
            .find(|f| f.kind == DefectKind::CrossPartitionStateBleed)
            .expect("缺陷版 06 必须检出 CrossPartitionStateBleed");
        assert_eq!(bleed.severity, Severity::High);
        assert!(
            bleed
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay && w.verdicts.len() == 2),
            "CrossPartitionStateBleed 必须附带实际迹与隔离迹双原生重放见证"
        );
        let buggy_perim = check_data_perimeter(&buggy_bundle, &perim, &cfg)
            .await
            .expect("周界检查执行成功");
        assert!(!buggy_perim.clean, "缺陷版 06 应触发 Flow 周界越界");
        assert!(
            buggy_perim
                .violations
                .iter()
                .any(|v| v.dimension == PerimeterDimension::Flow)
        );

        // 2. 修复版 events_fixed.dwschema（双对称 pin）：零误报通过。
        let (fixed_bundle, perim_fixed) = load_fixture_with(
            "06_cross_partition_state_bleed",
            "events_fixed.dwschema",
            None,
            &cfg,
        );
        let fixed_findings = run_static_defect_checks(&fixed_bundle, Some(&perim_fixed), &cfg)
            .await
            .expect("修复版 06 静态检查执行成功");
        assert!(
            fixed_findings.is_empty(),
            "修复版 06 必须零误报通过，实际得到: {fixed_findings:?}"
        );
        // Fixture 06 原始 policies.dw 未声明 Owl::Action::"Approve" 的 permit 规则，
        // 在 Observe-Before-Decide 下默认拒绝（Deny）的 Approve::request 仍会被记入同会话历史并放行 Transfer，
        // 因此 Flow 周界检查须如实产出 VerifiedReplay 反例而非假 Proved。
        let fixed_perim = check_data_perimeter(&fixed_bundle, &perim_fixed, &cfg)
            .await
            .expect("修复版 06 周界检查执行成功");
        assert!(
            !fixed_perim.clean
                && fixed_perim.violations.iter().any(|v| {
                    v.dimension == PerimeterDimension::Flow
                        && matches!(
                            &v.outcome,
                            CheckOutcome::Counterexample { witness }
                                if witness.status == WitnessStatus::VerifiedReplay
                        )
                }),
            "修复版 06 缺少 Approve permit 时 Flow 周界须检出默认拒绝审批反例: {fixed_perim}"
        );

        // 补齐 Approve 动作 permit 规则并固定 `callerResource`（阻止 `resource: None` 绕过
        // Strict 镜像后以 Deny 入库）后，配合双对称 pin 的修复版 schema 须干净通过 Flow 周界。
        let dir06 = fixture_dir("06_cross_partition_state_bleed");
        let schema06 = PolicySchema::from_cedarschema_str(
            &fs::read_to_string(dir06.join("actions.cedarschema")).expect("读 schema"),
        )
        .expect("解析 schema");
        let events06_fixed =
            fs::read_to_string(dir06.join("events_fixed.dwschema")).expect("读 events");
        let svc06 = ServiceSchema::builder()
            .event_schema_str(&events06_fixed)
            .build()
            .expect("构建 service schema");
        let pol06_with_approve = r#"
permit (
    principal,
    action == Owl::Action::"Approve",
    resource
);
permit (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m Owl::Action::"Approve"::request{ input.approver: _, callerResource: _ }
};
"#;
        let fixed_allowed_bundle =
            CompiledDogwoodBundle::from_source(pol06_with_approve, &svc06, &schema06, &cfg)
                .expect("编译带 Approve permit 的修复版夹具策略成功");
        let fixed_allowed_perim = check_data_perimeter(&fixed_allowed_bundle, &perim_fixed, &cfg)
            .await
            .expect("带 Approve permit 的修复版 06 周界检查执行成功");
        assert!(
            fixed_allowed_perim.clean,
            "带 Approve permit 与 callerResource 存在约束的修复版 06 Flow 周界必须干净通过: {fixed_allowed_perim:?}"
        );
    }

    #[tokio::test]
    async fn perimeter_fixture07_trifecta_flow_bypass_and_exemption() {
        let cfg = AnalysisConfig::default();
        let (bundle, mut perim) = load_fixture_with(
            "07_agentic_data_perimeter_trifecta",
            "events.dwschema",
            Some("providers.json"),
            &cfg,
        );

        // 1. 四维周界检查：Taint::Score 在 trusted_providers 内无 Network 越界；Exfil 检出 Flow 越界。
        let perim_rep = check_data_perimeter(&bundle, &perim, &cfg)
            .await
            .expect("07 周界检查成功");
        assert!(!perim_rep.clean);
        assert!(
            perim_rep
                .violations
                .iter()
                .all(|v| v.dimension != PerimeterDimension::Network),
            "Taint::Score 在白名单内不应报 Network 越界"
        );
        let flow_v = perim_rep
            .violations
            .iter()
            .find(|v| v.dimension == PerimeterDimension::Flow && v.env.action.contains("Exfil"))
            .expect("07 必须在 Exfil 上检出 Flow 越界");
        assert!(
            matches!(
                &flow_v.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "07 Flow 越界必须附带 VerifiedReplay 反例，实际为: {:?}",
            flow_v.outcome
        );

        // 2. 静态缺陷检查（未声明 static_exemptions）：报 Medium 级无状态旁路，且不误报 R5 ShadowedForbid。
        let findings = run_static_defect_checks(&bundle, Some(&perim), &cfg)
            .await
            .expect("07 静态缺陷检查成功");
        let bypass = findings
            .iter()
            .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
            .expect("07 必须检出 R4 绕过 R3 的 UnconditionalPermitBypassingTemporalGuard");
        assert_eq!(bypass.severity, Severity::Medium);
        assert!(
            bypass
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay)
        );
        assert!(
            findings
                .iter()
                .all(|f| f.kind != DefectKind::ShadowedForbid),
            "R5 Taint::Score forbid 不应被误报为 ShadowedForbid"
        );
        let val_rep = ValidateReport::from_findings(findings.clone(), Vec::new());
        assert!(
            !val_rep.clean,
            "未豁免的 Medium 缺陷应使 ValidateReport::clean = false"
        );

        // 3. 显式声明 static_exemptions 后降级为 Info，ValidateReport::clean = true。
        let guarded_pid = bypass.policy_id.clone().expect("含 guarded policy_id");
        let exempt_pid = bypass.witnesses[0].verdicts[0]
            .determining_rules
            .first()
            .cloned()
            .expect("含 determining rule");
        perim.static_exemptions.push(StaticExemptionDecl {
            guarded_policy_id: guarded_pid,
            exempt_policy_ids: vec![exempt_pid],
        });
        let findings_exempt = run_static_defect_checks(&bundle, Some(&perim), &cfg)
            .await
            .expect("带豁免声明的 07 静态检查成功");
        let bypass_info = findings_exempt
            .iter()
            .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
            .expect("豁免后仍保留 Info 提示项");
        assert_eq!(bypass_info.severity, Severity::Info);
        let val_exempt = ValidateReport::from_findings(findings_exempt, Vec::new());
        assert!(
            val_exempt.clean,
            "仅有 Info 豁免提示项时 ValidateReport::clean 应为 true"
        );
    }

    #[tokio::test]
    async fn perimeter_fixture08_quota_race_buggy_fixed_and_hybrid_large_limit() {
        let cfg = AnalysisConfig::default();
        let (buggy_bundle, perim) = load_fixture_with(
            "08_quota_race_and_invalid_window/race",
            "events.dwschema",
            None,
            &cfg,
        );

        // 1. 夹具 08/race（仅计 Call::response < 2）：必须检出 High 级 ResponseBasedRateLimitRace + VerifiedReplay。
        let findings = run_static_defect_checks(&buggy_bundle, Some(&perim), &cfg)
            .await
            .expect("08/race 静态检查成功");
        let race = findings
            .iter()
            .find(|f| f.kind == DefectKind::ResponseBasedRateLimitRace)
            .expect("08/race 必须检出 ResponseBasedRateLimitRace");
        assert_eq!(race.severity, Severity::High);
        let w = race.witnesses.first().expect("附带竞态见证");
        assert_eq!(w.status, WitnessStatus::VerifiedReplay);
        assert_eq!(w.events.len(), 3, "3 个并发在途 Call::request 绕过上限 2");

        // 2a. 未 pin `input.user` 时，按 `input.user: context.input.user` 计数存在真实镜像漂移绕过
        // （S20 修复后不再对未 pin 字段强加 Strict 镜像，原生重放 VerifiedReplay 确认 logged="A" != ctx=""）。
        let dir = fixture_dir("08_quota_race_and_invalid_window/race");
        let ps = PolicySchema::from_cedarschema_str(
            &fs::read_to_string(dir.join("actions.cedarschema")).unwrap(),
        )
        .unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(&fs::read_to_string(dir.join("events.dwschema")).unwrap())
            .build()
            .unwrap();
        let unpinned_user_src = r#"
            permit (principal, action == Owl::Action::"Call", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Owl::Action::"Call"::request{ input.user: context.input.user } && tp(t))
                    )) == n && n <= 2
                )
            };
        "#;
        let unpinned_bundle =
            CompiledDogwoodBundle::from_source(unpinned_user_src, &ss, &ps, &cfg).unwrap();
        let unpinned_findings = run_static_defect_checks(&unpinned_bundle, Some(&perim), &cfg)
            .await
            .expect("未 pin input.user 配额检查成功");
        let unpinned_race = unpinned_findings
            .iter()
            .find(|f| f.kind == DefectKind::ResponseBasedRateLimitRace)
            .expect("未 pin input.user 应检出真实 VerifiedReplay 绕过");
        assert_eq!(
            unpinned_race.witnesses[0].status,
            WitnessStatus::VerifiedReplay
        );

        // 2b. 真正修复版（按已 pin 的 callerPrincipal 统计 Call::request <= 2）：无界证明无竞态且零告警。
        let fixed_src = r#"
            permit (principal, action == Owl::Action::"Call", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Owl::Action::"Call"::request{} && tp(t))
                    )) == n && n <= 2
                )
            };
        "#;
        let fixed_bundle = CompiledDogwoodBundle::from_source(fixed_src, &ss, &ps, &cfg).unwrap();
        let (fixed_findings, fixed_warnings) =
            run_static_defect_checks_with_warnings(&fixed_bundle, Some(&perim), &cfg)
                .await
                .expect("修复版配额检查成功");
        assert!(
            fixed_findings
                .iter()
                .all(|f| f.kind != DefectKind::ResponseBasedRateLimitRace),
            "统计已 pin Call::request 的配额策略须证明无竞态: {fixed_findings:?}"
        );
        assert!(
            fixed_warnings
                .iter()
                .all(|w| !w.contains("ResponseBasedRateLimitRace")),
            "匹配 expected_isolation_keys=[callerPrincipal] 的修复版不应产生未决告警: {fixed_warnings:?}"
        );

        // 3. 大配额混合重数槽（intended_limit = 50）：验证闭合重数槽 m=49 + 双并发在途槽。
        let big_src = r#"
            permit (principal, action == Owl::Action::"Call", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Owl::Action::"Call"::response{ input.user: context.input.user } && tp(t))
                    )) == n && n < 50
                )
            };
        "#;
        let big_bundle = CompiledDogwoodBundle::from_source(big_src, &ss, &ps, &cfg).unwrap();
        let mut big_perim = perim.clone();
        big_perim.quota_rules[0].intended_limit = 50;
        let big_race =
            check_response_based_rate_limit_race(&big_bundle, &big_perim.quota_rules, &cfg)
                .await
                .expect("大上限混合配额检查成功");
        assert_eq!(big_race.len(), 1);
        assert_eq!(big_race[0].severity, Severity::High);
        assert_eq!(
            big_race[0].witnesses[0].status,
            WitnessStatus::VerifiedReplay
        );
    }

    #[tokio::test]
    async fn perimeter_all_remaining_defects_and_identity_resource_network_dimensions() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Corp {
                entity Org;
                entity Agent in [Org] = { org: String };
                entity Bucket = { owner: String };
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Bucket],
                    context: { vpc: String }
                };
                action "Write" appliesTo {
                    principal: [Agent],
                    resource: [Bucket],
                    context: { vpc: String }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();

        // 覆盖缺陷 #1（不可满足）、#2（自触发冗余）、#4（全覆盖 High 遮蔽）、#5（被遮蔽 forbid）。
        let defect_src = r#"
            // #1 UnsatisfiableTemporalGuard: Observe-Before-Decide 使当前 Read 计数 >= 1，故 < 1 永假。
            permit(principal, action == Corp::Action::"Read", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Corp::Action::"Read"::request{} && tp(t))
                    )) == n && n < 1
                )
            };
            // #2 RedundantTemporalGuard: 当前 Write 计数 >= 1 恒为真。
            permit(principal, action == Corp::Action::"Write", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Corp::Action::"Write"::request{} && tp(t))
                    )) == n && n >= 1
                )
            };
            // #4 全覆盖遮蔽：无条件放行 Write，遮蔽带审批护栏的 Write 规则。
            permit(principal, action == Corp::Action::"Write", resource)
            when temporal {
                formerly within 10m Corp::Action::"Read"::request{}
            };
            permit(principal, action == Corp::Action::"Write", resource);
            // #5 ShadowedForbid：永假 forbid（principal.org == "a" && principal.org == "b"）。
            forbid(principal, action == Corp::Action::"Write", resource)
            when { principal.org == "a" && principal.org == "b" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(defect_src, &ss, &ps, &cfg).unwrap();
        let findings = run_static_defect_checks(&bundle, None, &cfg)
            .await
            .expect("全量静态缺陷检测成功");
        assert!(
            findings
                .iter()
                .any(|f| f.kind == DefectKind::UnsatisfiableTemporalGuard
                    && f.severity == Severity::High),
            "应检出 High 级 UnsatisfiableTemporalGuard: {findings:?}"
        );
        assert!(
            findings
                .iter()
                .any(|f| f.kind == DefectKind::RedundantTemporalGuard
                    && f.severity == Severity::High),
            "应检出 High 级 RedundantTemporalGuard: {findings:?}"
        );
        assert!(
            findings.iter().any(|f| {
                f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard
                    && f.severity == Severity::High
            }),
            "应检出全覆盖 High 级 UnconditionalPermitBypassingTemporalGuard: {findings:?}"
        );
        assert!(
            findings
                .iter()
                .any(|f| f.kind == DefectKind::ShadowedForbid && f.severity == Severity::Medium),
            "应检出 Medium 级 ShadowedForbid: {findings:?}"
        );

        // 覆盖 Identity / Resource / Network 三维周界（严格放行策略应全通过，宽松策略应全检出）。
        let strict_src = r#"
            permit(principal in Corp::Org::"acme", action == Corp::Action::"Read", resource)
            when { resource.owner == "acme" && context.vpc == "vpc-1" };
        "#;
        let strict_bundle = CompiledDogwoodBundle::from_source(strict_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["Corp::Org::\"acme\"".into()],
                trusted_org_attr: None,
                delegation_actions: Vec::new(),
            },
            resource: ResourcePerimeter {
                trusted_owners: vec!["acme".into()],
                readonly_public_exemptions: Vec::new(),
            },
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-1".into()],
                expected_cidrs: Vec::new(),
                trusted_providers: Vec::new(),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let strict_rep = check_data_perimeter(&strict_bundle, &perim, &cfg)
            .await
            .expect("严格周界检查成功");
        assert!(
            strict_rep.clean,
            "严格策略应通过 Identity/Resource/Network 三维周界: {strict_rep}"
        );

        let loose_src = r#"
            permit(principal, action == Corp::Action::"Read", resource);
        "#;
        let loose_bundle = CompiledDogwoodBundle::from_source(loose_src, &ss, &ps, &cfg).unwrap();
        let loose_rep = check_data_perimeter(&loose_bundle, &perim, &cfg)
            .await
            .expect("宽松周界检查成功");
        assert!(!loose_rep.clean);
        for dim in [
            PerimeterDimension::Identity,
            PerimeterDimension::Resource,
            PerimeterDimension::Network,
        ] {
            assert!(
                loose_rep.violations.iter().any(|v| v.dimension == dim),
                "宽松策略必须检出 {dim} 越界"
            );
        }
    }

    #[tokio::test]
    async fn regression_c2_identity_delegation_approval_and_submit_domain_mask() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Corp {
                entity Org;
                entity Agent in [Org];
                entity Acc;
                action "Delegate" appliesTo { principal: [Agent], resource: [Acc] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Acc] };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();

        // 1. 复现 C-2：外部未授信主体先发被策略 Deny（Observe-Before-Decide 仍入库）的 Delegate，再发 Transfer。
        let buggy_src = r#"
            permit(principal in Corp::Org::"trusted", action == Corp::Action::"Delegate", resource);
            permit(principal, action == Corp::Action::"Transfer", resource)
            when temporal { formerly within 10m Corp::Action::"Delegate"::request{} };
        "#;
        let buggy_bundle = CompiledDogwoodBundle::from_source(buggy_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["Corp::Org::\"trusted\"".into()],
                trusted_org_attr: None,
                delegation_actions: vec!["Corp::Action::\"Delegate\"".into()],
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&buggy_bundle, &perim, &cfg)
            .await
            .expect("Identity 委托检查执行成功");
        assert!(
            !rep.clean,
            "外部未授信主体被拒 Delegate 后放行 Transfer 必须检出 Identity 越界"
        );
        let id_v = rep
            .violations
            .iter()
            .find(|v| {
                v.dimension == PerimeterDimension::Identity && v.env.action.contains("Transfer")
            })
            .expect("Transfer 必须检出 Identity 越界");
        assert!(
            matches!(
                &id_v.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "Identity 委托越界须附带 VerifiedReplay 反例，实际为: {:?}",
            id_v.outcome
        );

        // 2. 修复版委托策略：要求由受信任主体发起且绑定同资源（admin 在 trusted_orgs 内且获准 Allow）。
        let fixed_src = r#"
            permit(principal == Corp::Agent::"admin", action == Corp::Action::"Delegate", resource);
            permit(principal, action == Corp::Action::"Transfer", resource)
            when temporal {
                formerly within 10m Corp::Action::"Delegate"::request{
                    callerPrincipal: Corp::Agent::"admin",
                    callerResource: resource
                }
            };
        "#;
        let fixed_bundle = CompiledDogwoodBundle::from_source(fixed_src, &ss, &ps, &cfg).unwrap();
        let fixed_perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["Corp::Agent::\"admin\"".into()],
                trusted_org_attr: None,
                delegation_actions: vec!["Corp::Action::\"Delegate\"".into()],
            },
            ..PerimeterConfig::default()
        };
        let fixed_rep = check_data_perimeter(&fixed_bundle, &fixed_perim, &cfg)
            .await
            .expect("合规委托检查执行成功");
        assert!(fixed_rep.clean, "合规可信委托策略必须干净通过: {fixed_rep}");

        // 3. Flow 默认主体/资源绑定（expected_isolation_keys 为空）及获准状态检验。
        let flow_src = r#"
            permit(principal == Corp::Agent::"approver", action == Corp::Action::"Delegate", resource);
            permit(principal, action == Corp::Action::"Transfer", resource)
            when temporal { formerly within 10m Corp::Action::"Delegate"::request{} };
        "#;
        let flow_bundle = CompiledDogwoodBundle::from_source(flow_src, &ss, &ps, &cfg).unwrap();
        let flow_perim = PerimeterConfig {
            flow: FlowPerimeter {
                untrusted_sources: Vec::new(),
                sensitive_sinks: vec!["Corp::Action::\"Transfer\"".into()],
                trusted_approvals: vec!["Corp::Action::\"Delegate\"".into()],
                critical_params: BTreeMap::new(),
                approval_lifetime_secs: Some(600),
            },
            ..PerimeterConfig::default()
        };
        let flow_rep = check_data_perimeter(&flow_bundle, &flow_perim, &cfg)
            .await
            .expect("空隔离键 Flow 检查执行成功");
        assert!(
            !flow_rep.clean,
            "空隔离键下无主体/资源绑定或未获准审批须检出 Flow 越界"
        );

        // 4. SubmitDomain 模式下核验后置重放掩码过滤：拒收事件不触发误报 ReplayMismatch。
        let submit_cfg = AnalysisConfig {
            domain: dogwood_symcc::QueryDomain::SubmitDomain,
            ..AnalysisConfig::default()
        };
        let submit_rep = check_data_perimeter(&flow_bundle, &flow_perim, &submit_cfg)
            .await
            .expect("SubmitDomain Flow 检查不应误报 ReplayMismatch");
        assert!(!submit_rep.clean);
    }

    #[tokio::test]
    async fn regression_c3_network_optional_ip_has_guard_invalid_cidr_and_t1_exclusion() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Net {
                entity Agent;
                entity Doc;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: {
                        sourceIp?: ipaddr,
                        vpc?: String,
                        input: { targetIp: ipaddr, vpc: String }
                    }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();

        // 1. 可选 sourceIp?: ipaddr 必须自动补齐 has 守卫，合规策略零误报通过。
        let ok_src = r#"
            permit(principal, action == Net::Action::"Call", resource)
            when { context has sourceIp && context.sourceIp.isInRange(ip("10.0.0.0/8")) };
        "#;
        let ok_bundle = CompiledDogwoodBundle::from_source(ok_src, &ss, &ps, &cfg).unwrap();
        let cidr_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let ok_rep = check_data_perimeter(&ok_bundle, &cidr_perim, &cfg)
            .await
            .expect("可选 ipaddr 检查执行成功");
        assert!(
            ok_rep.clean,
            "合规可选 sourceIp 策略必须通过 Network 周界: {ok_rep}"
        );

        // 2. 非法 CIDR 必须显式返回 Error::ConfigParse，严禁静默吞错。
        let bad_cidr_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["999.0.0.1/40".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let err = check_data_perimeter(&ok_bundle, &bad_cidr_perim, &cfg)
            .await
            .expect_err("非法 CIDR 必须报错");
        assert!(
            matches!(err, Error::ConfigParse(_)),
            "期望 ConfigParse，实际得到: {err:?}"
        );

        // 3. 规则 T1：策略仅检查不可信模型入参 context.input.targetIp / context.input.vpc 必须检出 Network 越界。
        let spoof_src = r#"
            permit(principal, action == Net::Action::"Call", resource)
            when { context.input.targetIp.isInRange(ip("10.0.0.0/8")) && context.input.vpc == "vpc-prod" };
        "#;
        let spoof_bundle = CompiledDogwoodBundle::from_source(spoof_src, &ss, &ps, &cfg).unwrap();
        let spoof_ip_rep = check_data_perimeter(&spoof_bundle, &cidr_perim, &cfg)
            .await
            .expect("T1 CIDR 检查执行成功");
        assert!(
            !spoof_ip_rep.clean,
            "不可信 context.input.targetIp 严禁满足 Network CIDR 周界"
        );

        let vpc_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let spoof_vpc_rep = check_data_perimeter(&spoof_bundle, &vpc_perim, &cfg)
            .await
            .expect("T1 VPC 检查执行成功");
        assert!(
            !spoof_vpc_rep.clean,
            "不可信 context.input.vpc 严禁满足 Network VPC 周界"
        );

        // 显式将 source_ip_attr 指向 context.input.* 须返回 ConfigParse 违背 T1 错误。
        let bad_attr_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                source_ip_attr: Some("context.input.targetIp".into()),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(matches!(
            check_data_perimeter(&ok_bundle, &bad_attr_perim, &cfg).await,
            Err(Error::ConfigParse(_))
        ));
    }

    #[tokio::test]
    async fn regression_c4_cross_block_unsat_or_shortcircuit_and_exact_projection() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace C4 {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { mode: String, highRisk: Bool } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();

        // 场景 ①：跨 when/unless 双时序块同体异窗矛盾（5m && !1h）须检出 High 级 UnsatisfiableTemporalGuard。
        let cross_src = r#"
            permit(principal, action == C4::Action::"Call", resource)
            when temporal { formerly within 5m C4::Action::"Approve"::notice{} }
            unless temporal { formerly within 1h C4::Action::"Approve"::notice{} };
        "#;
        let cross_bundle = CompiledDogwoodBundle::from_source(cross_src, &ss, &ps, &cfg).unwrap();
        let cross_f = check_temporal_guard_degeneracy(&cross_bundle, &cfg)
            .await
            .expect("跨块矛盾检查成功");
        assert!(
            cross_f.iter().any(|f| {
                f.kind == DefectKind::UnsatisfiableTemporalGuard && f.severity == Severity::High
            }),
            "跨 when/unless 同体异窗矛盾必须检出 High 级 UnsatisfiableTemporalGuard: {cross_f:?}"
        );

        // 场景 ②：|| 短路条件下到达时序叶必满足 principal == admin，自匹配冗余须检出 High 级 RedundantTemporalGuard。
        let or_src = r#"
            permit(principal, action == C4::Action::"Call", resource)
            when {
                principal != C4::Agent::"admin"
                || temporal { formerly within 1h C4::Action::"Call"::request{ callerPrincipal: C4::Agent::"admin" } }
            };
        "#;
        let or_bundle = CompiledDogwoodBundle::from_source(or_src, &ss, &ps, &cfg).unwrap();
        let or_f = check_temporal_guard_degeneracy(&or_bundle, &cfg)
            .await
            .expect("|| 短路检查成功");
        assert!(
            or_f.iter().any(|f| {
                f.kind == DefectKind::RedundantTemporalGuard && f.severity == Severity::High
            }),
            "|| 短路后置自匹配时序守卫必须检出 High 级 RedundantTemporalGuard: {or_f:?}"
        );

        // 场景 ③：缺陷 #4 精确静态投影：when { highRisk && (mode == "fast" || temporal{...}) }，
        // 仅放行 !highRisk 的无条件规则与 S_g 互斥，严禁误报旁路。
        let proj_src = r#"
            permit(principal, action == C4::Action::"Call", resource)
            when {
                context.input.highRisk
                && (context.input.mode == "fast" || temporal { formerly within 10m C4::Action::"Approve"::notice{} })
            };
            permit(principal, action == C4::Action::"Call", resource)
            when { !context.input.highRisk };
        "#;
        let proj_bundle = CompiledDogwoodBundle::from_source(proj_src, &ss, &ps, &cfg).unwrap();
        let bypass_f = check_unconditional_permit_bypass(&proj_bundle, &[], &cfg)
            .await
            .expect("精确静态投影旁路检查成功");
        assert!(
            bypass_f.is_empty(),
            "与 S_g 互斥的低风险无条件规则严禁误报缺陷 #4: {bypass_f:?}"
        );
    }

    #[tokio::test]
    async fn regression_m1_weighted_3_inflight_zero_limit_and_strict_ticks() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Qr {
                entity Agent;
                entity Tool;
                action "Approve" appliesTo { principal: [Agent], resource: [Tool] };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                callerPrincipal: principalType(A),
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();

        // 场景 ①（兼测 M-3 context. 前缀）：单笔 amount <= 40，仅检 sum(response) <= 100 且 count(response) == 0。
        // 3 笔并发共 120 > 100，升级并发重数槽 m_inf 后须精确检出 High 级竞态与 VerifiedReplay。
        let buggy_w_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    exists (s: Long). (
                        (sum a for (t: Timepoint), (a: Long). where (
                            formerly within 1h (Qr::Action::"Call"::response{ input.amount: a } && tp(t))
                        )) == s && s <= 100
                    )
                }
                && temporal {
                    exists (c: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Qr::Action::"Call"::response{} && tp(t))
                        )) == c && c == 0
                    )
                }
            };
        "#;
        let buggy_w = CompiledDogwoodBundle::from_source(buggy_w_src, &ss, &ps, &cfg).unwrap();
        let rule_w = vec![QuotaRuleConfig {
            request_action: "Qr::Action::\"Call\"".into(),
            completion_action: "Qr::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some("context.input.amount".into()),
        }];
        let res_w = check_response_based_rate_limit_race(&buggy_w, &rule_w, &cfg)
            .await
            .expect("加权配额竞态检查成功");
        assert_eq!(
            res_w.len(),
            1,
            "3 笔并发加权越界必须检出 ResponseBasedRateLimitRace"
        );
        assert_eq!(res_w[0].witnesses[0].status, WitnessStatus::VerifiedReplay);
        assert!(res_w[0].witnesses[0].events.len() >= 3);

        // 修复版（统计 Call::request 权重 <= 100）须证明无竞态。
        let fixed_w_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    exists (s: Long). (
                        (sum a for (t: Timepoint), (a: Long). where (
                            formerly within 1h (Qr::Action::"Call"::request{ input.amount: a } && tp(t))
                        )) == s && s <= 100
                    )
                }
            };
        "#;
        let fixed_w = CompiledDogwoodBundle::from_source(fixed_w_src, &ss, &ps, &cfg).unwrap();
        let fixed_call_env = fixed_w
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("含 Call 环境");
        let fixed_raw = solve_quota_race_query(
            &fixed_w,
            fixed_call_env,
            &QuotaRaceQuerySpec {
                completion_action: "Qr::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["input".into(), "amount".into()]),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("修复版加权配额直查成功");
        assert!(
            matches!(fixed_raw, CheckOutcome::Unknown { .. }),
            "未守卫 `a > 0` 的 Call::request 有符号求和允许负权重抵消（S6），须保守返回 Unknown，实际: {fixed_raw:?}"
        );
        let res_fixed = check_response_based_rate_limit_race(&fixed_w, &rule_w, &cfg)
            .await
            .expect("修复版加权配额检查成功");
        assert!(
            res_fixed.is_empty(),
            "按 Call::request 求和的配额策略不应误报竞态: {res_fixed:?}"
        );

        // 正权重守卫（`a > 0`）排除了 Observe-Before-Decide 负权重抵消，须直接返回 Proved。
        let fixed_w_guarded_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qr::Action::"Call"::request{ input.amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let fixed_w_guarded =
            CompiledDogwoodBundle::from_source(fixed_w_guarded_src, &ss, &ps, &cfg).unwrap();
        let fixed_guarded_env = fixed_w_guarded
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("含 Call 环境");
        let fixed_guarded_raw = solve_quota_race_query(
            &fixed_w_guarded,
            fixed_guarded_env,
            &QuotaRaceQuerySpec {
                completion_action: "Qr::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["input".into(), "amount".into()]),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("正权重守卫加权配额直查成功");
        assert!(
            !matches!(fixed_guarded_raw, CheckOutcome::Proved { .. }),
            "未绑定 pin 的 ...inputs(A) 加权配额（C4）不得误报 Proved，实际: {fixed_guarded_raw:?}"
        );

        // 对称 pin `amount = context.amount` 且带正权重守卫（`a > 0`）的 Call::request 加权配额须直接返回 Proved。
        let pinned_schema_src = r#"
            namespace Qrp {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { amount: Long }
                };
            }
        "#;
        let pinned_events_src = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                pin amount: Long = context.amount,
            }
            event <A>::response {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let pinned_ps = PolicySchema::from_cedarschema_str(pinned_schema_src).unwrap();
        let pinned_ss = ServiceSchema::builder()
            .event_schema_str(pinned_events_src)
            .build()
            .unwrap();
        let fixed_w_pinned_src = r#"
            permit(principal, action == Qrp::Action::"Call", resource)
            when {
                context.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qrp::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let fixed_w_pinned =
            CompiledDogwoodBundle::from_source(fixed_w_pinned_src, &pinned_ss, &pinned_ps, &cfg)
                .unwrap();
        let fixed_pinned_env = fixed_w_pinned
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("含 Call 环境");
        let fixed_pinned_keys = vec![vec!["callerPrincipal".into()], vec!["amount".into()]];
        let fixed_pinned_raw = solve_quota_race_query(
            &fixed_w_pinned,
            fixed_pinned_env,
            &QuotaRaceQuerySpec {
                completion_action: "Qrp::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["amount".into()]),
                isolation_keys: fixed_pinned_keys.clone(),
            },
            &cfg,
        )
        .await
        .expect("对称 pin 正权重守卫加权配额直查成功");
        assert!(
            matches!(fixed_pinned_raw, CheckOutcome::Proved { .. }),
            "对称 pin 且带 `a > 0` 守卫的 Call::request 加权配额须直接 Proved，实际: {fixed_pinned_raw:?}"
        );
        let pinned_rule_w = vec![QuotaRuleConfig {
            request_action: "Qrp::Action::\"Call\"".into(),
            completion_action: "Qrp::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some("context.amount".into()),
        }];
        let mut guarded_warnings = Vec::new();
        let res_fixed_guarded = check_response_based_rate_limit_race_with_keys(
            &fixed_w_pinned,
            &pinned_rule_w,
            &fixed_pinned_keys,
            &cfg,
            &mut guarded_warnings,
        )
        .await
        .expect("正权重守卫加权配额检查成功");
        assert!(
            res_fixed_guarded.is_empty(),
            "正权重守卫配额策略须证明无竞态: {res_fixed_guarded:?}"
        );
        assert!(
            guarded_warnings.is_empty(),
            "已 Proved 的正权重守卫策略不应产生未决告警: {guarded_warnings:?}"
        );

        // 场景 ②：intended_limit == 0 且需前置 Approve 才放行，ExactOrBounded 须检出越界。
        let zero_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when temporal { formerly within 10m Qr::Action::"Approve"::notice{} };
        "#;
        let zero_b = CompiledDogwoodBundle::from_source(zero_src, &ss, &ps, &cfg).unwrap();
        let rule_zero = vec![QuotaRuleConfig {
            request_action: "Qr::Action::\"Call\"".into(),
            completion_action: "Qr::Action::\"Call\"::response".into(),
            intended_limit: 0,
            window_secs: 3600,
            weight_field: None,
        }];
        let res_zero = check_response_based_rate_limit_race(&zero_b, &rule_zero, &cfg)
            .await
            .expect("零上限检查成功");
        assert_eq!(
            res_zero.len(),
            1,
            "intended_limit=0 且前置 Approve 可放行必须检出越界"
        );

        // 场景 ③：StrictTicks + 前置 Approve + 仅计 Call::response < 2 须成功产出窗内全 Allow 竞态见证。
        let strict_cfg = AnalysisConfig {
            clock: dogwood_symcc::ClockDiscipline::StrictTicks,
            ..AnalysisConfig::default()
        };
        let approve_race_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when temporal {
                formerly within 10m Qr::Action::"Approve"::notice{}
                && exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Qr::Action::"Call"::response{} && tp(t))
                    )) == n && n < 2
                )
            };
        "#;
        let approve_b =
            CompiledDogwoodBundle::from_source(approve_race_src, &ss, &ps, &strict_cfg).unwrap();
        let rule_cnt = vec![QuotaRuleConfig {
            request_action: "Qr::Action::\"Call\"".into(),
            completion_action: "Qr::Action::\"Call\"::response".into(),
            intended_limit: 2,
            window_secs: 3600,
            weight_field: None,
        }];
        let res_st = check_response_based_rate_limit_race(&approve_b, &rule_cnt, &strict_cfg)
            .await
            .expect("StrictTicks 前置 Approve 竞态检查成功");
        assert_eq!(res_st.len(), 1, "带前置 Approve 的完成事件配额竞态必须检出");
        assert_eq!(res_st[0].witnesses[0].status, WitnessStatus::VerifiedReplay);
    }

    #[tokio::test]
    async fn regression_m2_tier2_tainted_two_segment_and_tier3_bounded_warning() {
        let cfg = AnalysisConfig {
            max_history_k: 4,
            ..AnalysisConfig::default()
        };
        let schema_src = r#"
            namespace Fl {
                entity Agent;
                entity Target;
                action "Audit" appliesTo { principal: [Agent], resource: [Target] };
                action "ExternalRead" appliesTo { principal: [Agent], resource: [Target] };
                action "Cleanse" appliesTo {
                    principal: [Agent],
                    resource: [Target],
                    context: { input: { docId: String } }
                };
                action "Exfil" appliesTo {
                    principal: [Agent],
                    resource: [Target],
                    context: { input: { docId: String } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();

        // 1. 复现 M-2：count(Audit) >= 5 且无清洗检查，max_history_k=4 下双段重数编码须精确检出 Flow 越界。
        let taint_src = r#"
            permit(principal, action == Fl::Action::"Exfil", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Fl::Action::"Audit"::notice{} && tp(t))
                    )) == n && n >= 5
                )
            };
        "#;
        let taint_b = CompiledDogwoodBundle::from_source(taint_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            expected_isolation_keys: vec![vec!["callerPrincipal".into()]],
            flow: FlowPerimeter {
                untrusted_sources: vec!["Fl::Action::\"ExternalRead\"::notice".into()],
                sensitive_sinks: vec!["Fl::Action::\"Exfil\"".into()],
                trusted_approvals: vec!["Fl::Action::\"Cleanse\"::notice".into()],
                critical_params: BTreeMap::from([(
                    "Fl::Action::\"Exfil\"".into(),
                    vec!["context.input.docId".into()],
                )]),
                approval_lifetime_secs: Some(3600),
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&taint_b, &perim, &cfg)
            .await
            .expect("双段重数 Flow 检查成功");
        assert!(!rep.clean, "双段重数编码须超越 K=4 限制检出未清洗污染流");
        let fv = rep
            .violations
            .iter()
            .find(|v| v.dimension == PerimeterDimension::Flow)
            .expect("含 Flow 越界");
        assert!(matches!(
            &fv.outcome,
            CheckOutcome::Counterexample { witness }
                if witness.status == WitnessStatus::VerifiedReplay && witness.events.len() >= 7
        ));

        // 2. 复现 M-3 无效 critical_params 路径返回显式 ConfigParse 错误。
        let mut bad_perim = perim.clone();
        bad_perim.flow.critical_params.insert(
            "Fl::Action::\"Exfil\"".into(),
            vec!["context.input.missingField".into()],
        );
        assert!(matches!(
            check_data_perimeter(&taint_b, &bad_perim, &cfg).await,
            Err(Error::ConfigParse(_))
        ));

        // 3. 真实 Tier-3 since 策略无越界时，须诚实记录 Tier3BoundedK 作用域与有界证明告警。
        let tier3_safe_src = r#"
            permit(principal, action == Fl::Action::"Exfil", resource)
            when temporal {
                !(Fl::Action::"ExternalRead"::notice{})
                since within 1h Fl::Action::"Cleanse"::notice{
                    callerPrincipal: principal,
                    input.docId: context.input.docId
                }
            };
        "#;
        // 3a. 默认配置下，`!ExternalRead since within 1h Cleanse` 命中 F_mem0 无界精确证明。
        let tier3_b = CompiledDogwoodBundle::from_source(tier3_safe_src, &ss, &ps, &cfg).unwrap();
        let exact_rep = check_data_perimeter(&tier3_b, &perim, &cfg)
            .await
            .expect("F_mem0 无界 Flow 检查成功");
        assert!(exact_rep.clean, "exact_rep = {exact_rep:?}");
        let exact_scope = exact_rep
            .dimension_scopes
            .get("flow")
            .expect("记录 flow 证明作用域");
        assert_eq!(exact_scope.history_bound, None, "F_mem0 应签发无界证明");

        // 3b. 回退 Tier-3 有界模式无越界时，须诚实记录 Tier3BoundedK 作用域与有界证明告警。
        let mut cfg_bounded = cfg.clone();
        cfg_bounded.tier2.mem0_complete_k_cap = 0;
        cfg_bounded.tier2.enable_clock_monitor = false;
        let tier3_rep = check_data_perimeter(&tier3_b, &perim, &cfg_bounded)
            .await
            .expect("Tier-3 Flow 检查成功");
        assert!(tier3_rep.clean, "tier3_rep = {tier3_rep:?}");
        let fscope = tier3_rep
            .dimension_scopes
            .get("flow")
            .expect("记录 flow 证明作用域");
        assert!(fscope.history_bound.is_some(), "Tier-3 必须记录有界深度 K");
        assert!(
            !tier3_rep.warnings.is_empty(),
            "Tier-3 有界证明必须在 PerimeterReport.warnings 中输出诚实告警"
        );
    }

    #[tokio::test]
    async fn regression_m2_minor_shadowed_forbid_envs_and_block_all_providers() {
        let cfg = AnalysisConfig::default();

        // 1. ShadowedForbid 的 envs 仅包含该 forbid 作用域适用的环境（不含无关动作 Read）。
        let schema_src = r#"
            namespace M2 {
                entity Agent = { org: String };
                entity Doc;
                action "Read" appliesTo { principal: [Agent], resource: [Doc] };
                action "Write" appliesTo { principal: [Agent], resource: [Doc] };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();
        let pol_src = r#"
            permit(principal, action == M2::Action::"Read", resource);
            permit(principal, action == M2::Action::"Write", resource);
            forbid(principal, action == M2::Action::"Write", resource)
            when { principal.org == "a" && principal.org == "b" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let sf = check_shadowed_forbid(&bundle, &cfg)
            .await
            .expect("ShadowedForbid 检查成功");
        assert_eq!(sf.len(), 1);
        assert_eq!(sf[0].envs.len(), 1, "仅应包含适用动作 Write 环境");
        assert!(sf[0].envs[0].action.contains("Write"));

        // 2. block_all_providers = true 且 trusted_providers = [] 时拒绝全部外部 Provider 调用。
        let (f07_bundle, mut f07_perim) = load_fixture_with(
            "07_agentic_data_perimeter_trifecta",
            "events.dwschema",
            Some("providers.json"),
            &cfg,
        );
        f07_perim.network.trusted_providers.clear();
        f07_perim.network.block_all_providers = true;
        let net_rep = check_data_perimeter(&f07_bundle, &f07_perim, &cfg)
            .await
            .expect("严格封禁全部 Provider 检查成功");
        assert!(
            net_rep
                .violations
                .iter()
                .any(|v| v.dimension == PerimeterDimension::Network),
            "block_all_providers=true 必须检出未授权 Taint::Score 外联越界"
        );
    }

    #[tokio::test]
    async fn regression_curve3_notice_sum_gt_1000_fast_no_false_defect() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Curve3 {
                entity Agent;
                entity Account;
                action "Pay0" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { user: String, amount: Long } }
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { user: String, amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                requestId: String,
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                requestId: String,
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Curve3::Action::"Transfer", resource);
            forbid(principal, action == Curve3::Action::"Transfer", resource)
            when temporal {
                exists (total: Long). (
                    (sum a for (a: Long), (t: Timepoint). where (
                        formerly within 1h (Curve3::Action::"Pay0"::notice{
                            input.user: context.input.user,
                            input.amount: a
                        } && tp(t))
                    )) == total && total > 1000
                )
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let start = std::time::Instant::now();
        let findings = run_static_defect_checks(&bundle, None, &cfg)
            .await
            .expect("Curve3 notice sum 缺陷检查成功");
        let elapsed = start.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(5),
            "Pure-history sum > 1000 静态缺陷检查耗时超限: {elapsed:?}"
        );
        assert!(
            findings.is_empty(),
            "有效 sum > 1000 forbid 不应产生虚假缺陷: {findings:?}"
        );
    }

    #[tokio::test]
    async fn s11_term_satisfiable_handles_fallible_compiled_rhai_provider() {
        let schema_src = r#"
            namespace S11 {
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Agent], resource: [Account] };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                            y: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");
        let cfg = AnalysisConfig::default();
        let pol_src = r#"
            permit(principal is S11::Agent, action == S11::Action::"Transfer", resource is S11::Account)
            when {
                Risk::Div(context.input.d) >= 1
                && context.input.y == 1
                && temporal { formerly within 10m S11::Action::"Approve"::request{} }
            };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let y_eq_1_pol = Policy::parse(
            None,
            r#"permit(principal is S11::Agent, action == S11::Action::"Transfer", resource is S11::Account) when { context.input.y == 1 };"#,
        )
        .expect("parse y==1");
        let y_eq_1 = bundle
            .compile_policy_match_term(&y_eq_1_pol, transfer_env.env())
            .expect("compile y==1");
        let sat = term_satisfiable_in_mode(
            &bundle,
            transfer_env,
            &y_eq_1,
            EnvQueryMode::ZeroHistory,
            &cfg,
        )
        .await
        .expect("term_satisfiable_in_mode 不得因 d=0 触发 ReplayMismatch");
        assert_eq!(sat, TermSat::Sat);

        let (findings, warnings) = run_static_defect_checks_with_warnings(&bundle, None, &cfg)
            .await
            .expect("可失败已编译 Rhai Provider 不得触发 ReplayMismatch 崩溃");
        assert!(findings.is_empty(), "合法规则不应报缺陷: {findings:?}");
        assert!(
            warnings.is_empty(),
            "可满足规则不应产生未决告警: {warnings:?}"
        );
    }

    #[tokio::test]
    async fn s22_network_perimeter_conjoins_vpc_and_cidr_and_multiple_ip_paths() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace S22 {
                entity Agent;
                entity Doc;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: {
                        vpc: String,
                        vpcId: String,
                        sourceIp: ipaddr,
                        proxyIp: ipaddr
                    }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();

        // 1. 同时声明 expected_vpcs 与 expected_cidrs 时必须合取；仅检 context.vpc 须报 Network 越界。
        let vpc_only_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when { context.vpc == "vpc-prod" };
        "#;
        let vpc_only = CompiledDogwoodBundle::from_source(vpc_only_src, &ss, &ps, &cfg).unwrap();
        let both_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                expected_cidrs: vec!["10.0.0.0/8".into()],
                vpc_attr: Some("vpc".into()),
                source_ip_attr: Some("sourceIp".into()),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&vpc_only, &both_perim, &cfg)
            .await
            .expect("VPC+CIDR 合取检查");
        assert!(!rep.clean, "仅检 vpc 未检 CIDR 必须判定越界: {rep}");
        let net_v = rep
            .violations
            .iter()
            .find(|v| v.dimension == PerimeterDimension::Network)
            .expect("应含 Network 越界");
        assert!(
            matches!(
                &net_v.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "应产出公网 IP 反例见证，实际: {:?}",
            net_v.outcome
        );

        let both_ok_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when { context.vpc == "vpc-prod" && context.sourceIp.isInRange(ip("10.0.0.0/8")) };
        "#;
        let both_ok = CompiledDogwoodBundle::from_source(both_ok_src, &ss, &ps, &cfg).unwrap();
        let ok_rep = check_data_perimeter(&both_ok, &both_perim, &cfg)
            .await
            .expect("合规 VPC+CIDR 检查");
        assert!(ok_rep.clean, "同时校验 vpc 与 sourceIp 应通过: {ok_rep}");

        // 2. source_ip_attr=None 且上下文存在 sourceIp/proxyIp 双路径时取合取；仅检 proxyIp 须报越界。
        let proxy_only_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when { context.proxyIp.isInRange(ip("10.0.0.0/8")) };
        "#;
        let proxy_only =
            CompiledDogwoodBundle::from_source(proxy_only_src, &ss, &ps, &cfg).unwrap();
        let auto_ip_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let proxy_rep = check_data_perimeter(&proxy_only, &auto_ip_perim, &cfg)
            .await
            .expect("自动发现双 IP 路径检查");
        assert!(
            !proxy_rep.clean
                && proxy_rep
                    .violations
                    .iter()
                    .any(|v| v.dimension == PerimeterDimension::Network
                        && matches!(v.outcome, CheckOutcome::Counterexample { .. })),
            "仅检 proxyIp 忽略 sourceIp 必须报 Network 越界: {proxy_rep}"
        );

        let both_ips_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when {
                context.sourceIp.isInRange(ip("10.0.0.0/8"))
                && context.proxyIp.isInRange(ip("10.0.0.0/8"))
            };
        "#;
        let both_ips = CompiledDogwoodBundle::from_source(both_ips_src, &ss, &ps, &cfg).unwrap();
        assert!(
            check_data_perimeter(&both_ips, &auto_ip_perim, &cfg)
                .await
                .expect("双 IP 合规检查")
                .clean
        );

        // 3. vpc_attr=None 且上下文存在 vpc/vpcId 双路径时同样取合取。
        let auto_vpc_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(
            !check_data_perimeter(&vpc_only, &auto_vpc_perim, &cfg)
                .await
                .expect("自动发现双 VPC 路径检查")
                .clean,
            "仅检 vpc 忽略 vpcId 必须报 Network 越界"
        );
    }

    #[tokio::test]
    async fn s29_pure_cedar_perimeter_has_no_bounded_warning_and_merge_scope_is_commutative() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace S29 {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { vpc: String }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();
        let src = r#"
            permit(principal, action == S29::Action::"Read", resource)
            when { context.vpc == "vpc-prod" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&bundle, &perim, &cfg)
            .await
            .expect("纯 Cedar 周界检查");
        assert!(rep.clean, "纯 Cedar 策略应 clean: {rep}");
        assert_eq!(
            rep.dimension_scopes.get("network").map(|s| s.tier_used),
            Some(TierLevel::Tier0ZeroHistory)
        );
        assert!(
            rep.warnings.is_empty(),
            "Tier0ZeroHistory 不得触发虚假有界证明告警: {:?}",
            rep.warnings
        );

        let tiers = [
            TierLevel::Tier0ZeroHistory,
            TierLevel::Tier1AbstractOver,
            TierLevel::Tier2ExactDecidable,
            TierLevel::Tier3BoundedK(2),
            TierLevel::Tier3BoundedK(5),
        ];
        let phys_opts = [None, Some(50u64), Some(200u64)];
        let provs = [
            ProviderModelTier::None,
            ProviderModelTier::ExactKnown,
            ProviderModelTier::UninterpretedCongruence,
        ];
        let mut samples = Vec::new();
        for &tier in &tiers {
            for &phys in &phys_opts {
                for &prov in &provs {
                    let mut s = ProofScope::from_config(&cfg, prov, tier);
                    s.max_phys_history = phys;
                    samples.push(s);
                }
            }
        }
        for a in &samples {
            for b in &samples {
                let mut ab = None;
                ProofScope::merge_into(&mut ab, a.clone());
                ProofScope::merge_into(&mut ab, b.clone());
                let mut ba = None;
                ProofScope::merge_into(&mut ba, b.clone());
                ProofScope::merge_into(&mut ba, a.clone());
                assert_eq!(ab, ba, "ProofScope::merge_into 必须满足交换律");
            }
        }

        let mut t1 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver);
        t1.max_phys_history = Some(50);
        let mut t2 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        t2.max_phys_history = Some(200);
        let merged = t1.merged(t2);
        assert_eq!(merged.tier_used, TierLevel::Tier2ExactDecidable);
        assert_eq!(merged.max_phys_history, Some(50));
    }

    #[tokio::test]
    async fn s30_unknown_does_not_promote_high_bypass_and_records_warnings() {
        let cfg = AnalysisConfig::default();
        let env_sum = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Write""#.into(),
            resource: "Demo::Doc".into(),
        };
        let shadow_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver);

        // 1. Unknown 不得提升为无见证 Severity::High 缺陷。
        let unk = classify_full_shadow_bypass_outcome(
            "policy_0",
            env_sum.clone(),
            shadow_scope.clone(),
            CheckOutcome::Unknown {
                reason: "solver timeout".into(),
            },
        );
        assert!(
            matches!(&unk, FullShadowOutcome::Inconclusive(msg) if msg.contains("solver timeout")),
            "Unknown 必须映射为 Inconclusive 告警，实际: {unk:?}"
        );

        // 2. 有界证明（Tier3BoundedK 与 ZeroHistory+BoundedFallback）不得视为全局证明。
        let tier3_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(4));
        assert!(!is_global_proof(&tier3_scope));
        let k0_fallback_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        assert!(!is_global_proof(&k0_fallback_scope));
        let k0_exact_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        assert!(is_global_proof(&k0_exact_scope));
        assert!(matches!(
            classify_full_shadow_bypass_outcome(
                "policy_0",
                env_sum.clone(),
                shadow_scope.clone(),
                CheckOutcome::Proved { scope: tier3_scope },
            ),
            FullShadowOutcome::Inconclusive(_)
        ));
        assert!(matches!(
            classify_full_shadow_bypass_outcome(
                "policy_0",
                env_sum.clone(),
                shadow_scope.clone(),
                CheckOutcome::Proved {
                    scope: k0_exact_scope,
                },
            ),
            FullShadowOutcome::NoBypass
        ));

        // 3. SymbolicSat 仍正常产出 Severity::High 旁路缺陷。
        let sat_out = classify_full_shadow_bypass_outcome(
            "policy_0",
            env_sum,
            shadow_scope.clone(),
            CheckOutcome::SymbolicSat {
                scope: shadow_scope,
                required_len: 120,
                reason: "over budget".into(),
                witness: None,
            },
        );
        assert!(matches!(
            sat_out,
            FullShadowOutcome::Bypass(finding)
                if finding.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard
                    && finding.severity == Severity::High
        ));

        // 4. run_static_defect_checks_with_warnings 在配额检查返回 Unknown 时记录告警而非静默吞掉。
        let schema_src = r#"
            namespace S30 {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::response {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("service schema");
        let unguarded_src = r#"
            permit(principal, action == S30::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h (S30::Action::"Call"::request{ input.amount: a } && tp(t))
                    )) <= 100
                }
            };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(unguarded_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            expected_isolation_keys: vec![vec!["callerPrincipal".into()]],
            quota_rules: vec![QuotaRuleConfig {
                request_action: r#"S30::Action::"Call""#.into(),
                completion_action: r#"S30::Action::"Call"::response"#.into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some("input.amount".into()),
            }],
            ..PerimeterConfig::default()
        };
        let (findings, warnings) =
            run_static_defect_checks_with_warnings(&bundle, Some(&perim), &cfg)
                .await
                .expect("带告警静态缺陷检查");
        assert!(
            findings
                .iter()
                .all(|f| f.kind != DefectKind::ResponseBasedRateLimitRace),
            "Unknown 不得伪造 ResponseBasedRateLimitRace 缺陷: {findings:?}"
        );
        assert!(
            warnings
                .iter()
                .any(|w| w.contains("ResponseBasedRateLimitRace")),
            "Unknown 必须记录到 warnings 中: {warnings:?}"
        );
    }

    #[tokio::test]
    async fn m4_static_term_satisfiable_accepts_k0_only_for_leaf_free_terms() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace M4 {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { x: Long } }
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { x: Long } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal is M4::Agent, action == M4::Action::"Transfer", resource is M4::Doc)
            when {
                context.input.x == 1
                && temporal { formerly within 10m M4::Action::"Approve"::request{} }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");

        let k0_fallback =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        let k0_exact =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        let t3_k0 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(0))
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        let t1_fallback =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        assert!(is_leaf_free_zero_history_proof(&bundle, &k0_fallback));
        assert!(is_leaf_free_zero_history_proof(&bundle, &k0_exact));
        assert!(!is_leaf_free_zero_history_proof(&bundle, &t3_k0));
        assert!(!is_leaf_free_zero_history_proof(&bundle, &t1_fallback));

        let unsat_static_pol = Policy::parse(
            None,
            r#"permit(principal is M4::Agent, action == M4::Action::"Transfer", resource is M4::Doc) when { context.input.x > 5 && context.input.x < 3 };"#,
        )
        .expect("parse unsat static");
        let unsat_static = bundle
            .compile_policy_match_term(&unsat_static_pol, transfer_env.env())
            .expect("compile unsat static");
        assert!(!term_mentions_temporal_leaf(
            &unsat_static,
            transfer_env,
            &bundle
        ));
        assert_eq!(
            static_term_satisfiable(&bundle, transfer_env, &unsat_static, &cfg)
                .await
                .expect("leaf-free static sat"),
            TermSat::Unsat
        );

        let leaf_id = &bundle.executable_leaves()[0].id;
        let ctx_term = &transfer_env.symenv().request.context;
        let leaf_term = term_factory::record_get(ctx_term.clone(), &Attr::new(leaf_id));
        assert!(term_mentions_temporal_leaf(
            &leaf_term,
            transfer_env,
            &bundle
        ));
        assert!(term_mentions_temporal_leaf(ctx_term, transfer_env, &bundle));
        let leaf_sat = static_term_satisfiable(&bundle, transfer_env, &leaf_term, &cfg)
            .await
            .expect("leaf static sat");
        assert_ne!(
            leaf_sat,
            TermSat::Unsat,
            "leaf-bearing term must never accept K=0 BoundedFallback as Unsat"
        );
    }

    #[tokio::test]
    async fn m7_from_lowered_shadowed_forbid_skips_unique_non_optional_provider() {
        use dogwood_language::LoweredPolicySet;

        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace M7 {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { d: Long } }
                };
                action "Write" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { d: Long } }
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");

        let pol_with_unique_provider = r#"
            permit(principal is M7::Agent, action == M7::Action::"Read", resource is M7::Doc);
            forbid(principal is M7::Agent, action == M7::Action::"Write", resource is M7::Doc)
            when { Risk::Div(context.input.d) >= 1 && context.input.d == 1 && context.input.d == 2 };
        "#;
        let lowered = LoweredPolicySet::from_str(pol_with_unique_provider, &ss, &ps)
            .expect("lower policy set");
        let bundle = CompiledDogwoodBundle::compile(lowered, &cfg).expect("compile from lowered");
        assert!(bundle.source_context().is_none());

        let (findings, warnings) = run_static_defect_checks_with_warnings(&bundle, None, &cfg)
            .await
            .expect("defect checks");
        assert!(
            findings
                .iter()
                .all(|f| f.kind != DefectKind::ShadowedForbid),
            "unique non-optional fallible provider must prevent false ShadowedForbid: {findings:?}"
        );
        assert!(
            warnings.iter().any(|w| w.contains("ShadowedForbid")),
            "expected conservative ShadowedForbid warning: {warnings:?}"
        );

        let pol_without_provider = r#"
            permit(principal is M7::Agent, action == M7::Action::"Read", resource is M7::Doc);
            forbid(principal is M7::Agent, action == M7::Action::"Write", resource is M7::Doc)
            when { context.input.d == 1 && context.input.d == 2 };
        "#;
        let lowered_plain =
            LoweredPolicySet::from_str(pol_without_provider, &ss, &ps).expect("lower plain");
        let plain_bundle = CompiledDogwoodBundle::compile(lowered_plain, &cfg).expect("compile");
        assert!(plain_bundle.source_context().is_none());
        let plain_sf = check_shadowed_forbid(&plain_bundle, &cfg)
            .await
            .expect("shadowed forbid plain");
        assert_eq!(plain_sf.len(), 1);
        assert_eq!(plain_sf[0].kind, DefectKind::ShadowedForbid);
    }

    #[test]
    fn r2_m4_zero_history_proof_rejects_response_and_error_decision_aliases_case_insensitively() {
        let schema_src = r#"
            namespace M4Alias {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { x: Long } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal is M4Alias::Agent, action == M4Alias::Action::"Read", resource is M4Alias::Doc)
            when { context.input.x == 1 };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");

        let mut cfg_contract = AnalysisConfig::default();
        cfg_contract
            .tier2
            .platform_contract
            .require_response_after_allowed_request = true;
        let scope_contract = ProofScope::from_config(
            &cfg_contract,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 0 }));

        let cfg_no_contract = AnalysisConfig::default();
        let scope_no_contract = ProofScope::from_config(
            &cfg_no_contract,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 0 }));

        for kind in [
            "response", "Response", "result", "Result", "return", "RETURN", "error", "Error",
            "failure", "Failure", "err", "ERR",
        ] {
            let events_src = format!(
                r#"
                decision event <A>::request {{
                    ...inputs(A),
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }}
                decision event <A>::{kind} {{
                    ...inputs(A),
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }}
                "#
            );
            let ss = ServiceSchema::builder()
                .event_schema_str(&events_src)
                .build()
                .expect("service schema");
            let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg_contract)
                .expect("bundle");
            assert!(
                !is_leaf_free_zero_history_proof(&bundle, &scope_contract),
                "decision kind `{kind}` must reject vacuous K=0 proof under require_response_after_allowed_request"
            );
            assert!(
                is_leaf_free_zero_history_proof(&bundle, &scope_no_contract),
                "decision kind `{kind}` remains accepted when require_response_after_allowed_request is false"
            );
        }

        // Non-decision response/result event must not block K=0 proof for request-only decision events.
        let non_decision_events = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::result {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let ss_ok = ServiceSchema::builder()
            .event_schema_str(non_decision_events)
            .build()
            .expect("service schema");
        let ok_bundle = CompiledDogwoodBundle::from_source(pol_src, &ss_ok, &ps, &cfg_contract)
            .expect("bundle");
        assert!(is_leaf_free_zero_history_proof(&ok_bundle, &scope_contract));
    }

    #[tokio::test]
    async fn r3_finding4_aliasing_quota_weight_field_resolves_logged_path() {
        let cfg = AnalysisConfig::default();
        let schema_a = PolicySchema::from_cedarschema_str(
            r#"
            namespace Qa {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { real_amount: Long },
                };
            }
            "#,
        )
        .expect("schema a");
        let svc_a = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                    pin amt: Long = context.real_amount,
                }
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("svc a");
        let pol_a = r#"
            permit(principal, action == Qa::Action::"Call", resource)
            when {
                context.real_amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qa::Action::"Call"::request{ amt: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_a = CompiledDogwoodBundle::from_source(pol_a, &svc_a, &schema_a, &cfg).expect("ba");
        let env_a = &b_a.envs()[0];
        assert_eq!(
            resolve_quota_weight_field("amt", &b_a, env_a).expect("resolve logged alias"),
            vec!["amt".to_string()]
        );
        assert_eq!(
            resolve_quota_weight_field("context.real_amount", &b_a, env_a)
                .expect("resolve context target back to alias pin"),
            vec!["amt".to_string()]
        );

        let schema_b = PolicySchema::from_cedarschema_str(
            r#"
            namespace Qb {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } },
                };
            }
            "#,
        )
        .expect("schema b");
        let svc_b = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                    pin amount: Long = context.input.amount,
                }
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("svc b");
        let pol_b = r#"
            permit(principal, action == Qb::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qb::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_b = CompiledDogwoodBundle::from_source(pol_b, &svc_b, &schema_b, &cfg).expect("bb");
        let env_b = &b_b.envs()[0];
        assert_eq!(
            resolve_quota_weight_field("amount", &b_b, env_b).expect("resolve top-level alias"),
            vec!["amount".to_string()]
        );
        let mut warnings = Vec::new();
        let rules = vec![QuotaRuleConfig {
            request_action: "Qa::Action::\"Call\"".into(),
            completion_action: "Qa::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some("amt".into()),
        }];
        let findings = check_response_based_rate_limit_race_with_keys(
            &b_a,
            &rules,
            &[vec!["callerPrincipal".into()], vec!["amt".into()]],
            &cfg,
            &mut warnings,
        )
        .await
        .expect("aliasing weight_field `amt` must not return ConfigParse");
        assert!(
            findings.is_empty() && warnings.is_empty(),
            "findings={findings:?} warnings={warnings:?}"
        );
    }
}
