use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::sync::{Arc, Mutex};

use cedar_policy_core::validator::types::{Attributes, EntityKind, OpenTag, Type as ValType};
use cedar_policy_core::validator::{ValidatorEntityTypeKind, ValidatorSchema};
use cedar_policy_symcc::op::{ExtOp, Op, Uuf};
use cedar_policy_symcc::term::{Term, TermPrim, TermVar};
use cedar_policy_symcc::{Env as SymccEnv, SymEnv, term_factory};
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, ArithOp, BinderSlot, Condition, ConditionKind, Term as TemporalTerm,
    Type as TemporalType,
};
use dogwood_language::{
    AuthorizationDecision, AuthorizationOutcome, AuthorizationRequest, Authorizer,
    CedarPolicyEngine, Decision, Event, EventPinRoot, InMemoryTemporalEngine, LoweredPolicySet,
    PartitionKey, PolicyEngine, Rejection, Response, TemporalBindings, TemporalEngine,
    TemporalField, Value,
};
use dogwood_ops::Verdict;
use serde::{Deserialize, Serialize};

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle, ExecutableTemporalLeaf};
use crate::config::{
    AnalysisConfig, ClockDiscipline, DecisionMode, EngineMode, Error, MirrorMode, Result,
};
use crate::encoder::bapa_distinct::{
    self, BapaEncodedMeta, BapaKeySort, BapaMaterializedResult, BapaNamedKey,
};
use crate::encoder::clock_monitor::{
    CompiledAtomDesc, CompiledClockMonitor, CompiledFieldMatcher, ConcreteTimedStep, FixedParamRef,
    MonitorLetter, MonitorNode, ScalarLiteral, ThresholdOp,
};
use crate::encoder::tier2::{Tier2Bucket, Tier2EncodedMeta};
use crate::encoder::tier3::Tier3EncodedMeta;
use crate::encoder::{
    CedarAnchorPlan, EventSigInfo, EventUniverse, SymEventSlot, TemporalSort,
    find_action_context_attrs, lookup_action_context_valtype,
};
use crate::sexpr::{
    CedarScriptIndex, SExpr, apply_validator_schema, entity_literal_smt, parse_single_sexpr,
};
use crate::tier::{match_let_bind, strip_formerly_tp};

/// 可序列化的授权裁决结果。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DecisionKind {
    Allow,
    Deny,
}

impl From<Decision> for DecisionKind {
    fn from(value: Decision) -> Self {
        match value {
            Decision::Allow => Self::Allow,
            Decision::Deny => Self::Deny,
        }
    }
}

impl From<Verdict> for DecisionKind {
    fn from(value: Verdict) -> Self {
        match value {
            Verdict::Allow => Self::Allow,
            Verdict::Deny => Self::Deny,
        }
    }
}

impl fmt::Display for DecisionKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allow => f.write_str("Allow"),
            Self::Deny => f.write_str("Deny"),
        }
    }
}

/// 按所选裁决口径归约原生 `dogwood_language::Response`。
///
/// `HostStrict` 复用 `dogwood_ops::fail_closed::fail_closed` 语义，保证与 `LiveAuthorizer` 一致。
pub fn apply_decision_mode(response: &Response, mode: DecisionMode) -> (DecisionKind, Vec<String>) {
    let errors: Vec<String> = response
        .diagnostics()
        .errors()
        .map(ToString::to_string)
        .collect();
    let mut verdict = match response.decision() {
        Decision::Allow => Verdict::Allow,
        Decision::Deny => Verdict::Deny,
    };
    let mut determining: Vec<usize> = response
        .diagnostics()
        .reason()
        .map(|r| r.rule_index)
        .collect();
    if mode == DecisionMode::HostStrict {
        dogwood_ops::fail_closed::fail_closed(&mut verdict, &mut determining, &errors);
    }
    (verdict.into(), errors)
}

/// Provider 符号建模层级（对应数学规范 §3.5 与决策 1A）。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProviderModelTier {
    /// 策略未调用任何 Provider。
    #[default]
    None,
    /// 常量实参、固定请求或已证有限表。
    ExactKnown,
    /// 按实现身份 $I_j$ 施加输出类型与 EUF 同余公理，单次原生 Rhai 复核（决策 1A）。
    UninterpretedCongruence,
    /// 按实现身份 $I_j$ 施加输出类型、失败位与同余上界。
    ContractOverApprox,
    /// 通过原生观测补入点级实参-结果精化约束。
    PointRefined,
}

/// 区分根作用域的结构化 Provider 参数路径（落实 M-1 / m-2）。
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "root", rename_all = "kebab-case")]
pub enum ProviderArgPath {
    /// 首段为 `"principal"`：访问请求 scope 的 principal 实体及其后续属性路径（`&path[1..]`）。
    Principal(Vec<String>),
    /// 首段为 `"resource"`：访问请求 scope 的 resource 实体及其后续属性路径（`&path[1..]`）。
    Resource(Vec<String>),
    /// 其余路径：剥离前导连续 `"context"` 段后读嵌套上下文；缺失时按 `fallback_top_key` 回退读顶层键。
    Context {
        nested: Vec<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        fallback_top_key: Option<String>,
    },
}

/// 解析 Provider 调用参数路径，区分 `principal`/`resource` 作用域与 `context` 嵌套/顶层回退。
pub fn normalize_provider_arg_path(raw_segments: &[String]) -> ProviderArgPath {
    match raw_segments.first().map(String::as_str) {
        Some("principal") => ProviderArgPath::Principal(raw_segments[1..].to_vec()),
        Some("resource") => ProviderArgPath::Resource(raw_segments[1..].to_vec()),
        _ => {
            let nested = raw_segments
                .iter()
                .skip_while(|seg| seg.as_str() == "context")
                .cloned()
                .collect();
            let fallback_top_key = raw_segments.last().cloned();
            ProviderArgPath::Context {
                nested,
                fallback_top_key,
            }
        }
    }
}

/// 双历史比较或热更新部署日程。
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum DeploymentSchedule {
    /// 两侧分别从第 0 步冷启动加载各自策略版本。
    #[default]
    ColdStart,
    /// 在 `switch_at` 步前两侧共享旧版，之后新侧原地热更新为新版。
    LiveUpdate { switch_at: usize },
}

/// 见证轨迹中的单条原始提交事件。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessEvent {
    pub index: usize,
    pub timestamp: i64,
    pub action: String,
    pub kind: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub principal: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub resource: Option<String>,
    pub logged: serde_json::Value,
    pub request_context: serde_json::Value,
}

/// 见证轨迹中的实体快照。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessEntity {
    pub uid: String,
    pub attrs: serde_json::Value,
    pub parents: Vec<String>,
    #[serde(default, skip_serializing_if = "serde_json::Map::is_empty")]
    pub tags: serde_json::Map<String, serde_json::Value>,
}

/// 单侧重放观测结论。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SideReplayVerdict {
    pub label: String,
    pub ingested_mask: Vec<bool>,
    pub decision: DecisionKind,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub determining_rules: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub errors: Vec<String>,
}

/// 反例见证的核验状态（强约束：超预算重数模型禁止标记为已验真反例）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum WitnessStatus {
    /// 已通过原生 `dogwood_language::Authorizer::submit` 逐步重放并核验一致。
    VerifiedReplay,
    /// 数学域精确重数求解 SAT，但所需事件数超过重放预算 $M_{\rm replay}$。
    SymbolicSatOverBudget {
        required_len: u128,
        max_replay: usize,
    },
}

/// 完整轨迹反例见证（支持单版本与双版本对比）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceWitness {
    pub status: WitnessStatus,
    pub schedule: DeploymentSchedule,
    pub events: Vec<WitnessEvent>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entities: Vec<WitnessEntity>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub provider_observations: BTreeMap<String, serde_json::Value>,
    pub verdicts: Vec<SideReplayVerdict>,
}

impl fmt::Display for TraceWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "  status: {:?}", self.status)?;
        writeln!(f, "  events ({}):", self.events.len())?;
        for ev in &self.events {
            writeln!(
                f,
                "    [{}] ts={} {}::{} principal={:?} resource={:?}",
                ev.index, ev.timestamp, ev.action, ev.kind, ev.principal, ev.resource
            )?;
        }
        for v in &self.verdicts {
            writeln!(
                f,
                "  replay[{}]: {} (errors={})",
                v.label,
                v.decision,
                v.errors.len()
            )?;
        }
        Ok(())
    }
}

/// 委托内置 `InMemoryTemporalEngine` 并在末步决策记录各时序叶真实求值结果。
struct RecordingTemporalEngine {
    inner: InMemoryTemporalEngine,
    last_bindings: Arc<Mutex<TemporalBindings>>,
}

impl RecordingTemporalEngine {
    fn new(shared: Arc<Mutex<TemporalBindings>>) -> Self {
        Self {
            inner: InMemoryTemporalEngine::new(),
            last_bindings: shared,
        }
    }
}

impl TemporalEngine for RecordingTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        schema: &dogwood_language::cedar::Schema,
        events: &[dogwood_language::EventSignature],
    ) -> std::result::Result<(), dogwood_language::Error> {
        self.inner.prepare(leaves, schema, events)
    }

    fn observe(&mut self, event: &Event) {
        self.inner.observe(event);
    }

    fn try_observe(&mut self, event: &Event) -> std::result::Result<(), Rejection> {
        self.inner.try_observe(event)
    }

    fn set_generation(&mut self, generation: u64) {
        self.inner.set_generation(generation);
    }

    fn evaluate(&mut self) -> std::result::Result<TemporalBindings, String> {
        let bindings = self.inner.evaluate()?;
        if let Ok(mut guard) = self.last_bindings.lock() {
            *guard = bindings.clone();
        }
        Ok(bindings)
    }

    fn supports_partitioning(&self) -> bool {
        self.inner.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        self.inner.set_partition_keys(keys);
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.inner.set_authored_leaves(authored);
    }

    fn supports_policy_update(&self) -> bool {
        self.inner.supports_policy_update()
    }
}

/// 委托内置 `CedarPolicyEngine` 并在决策点录制实际送入 Cedar 的 `(Request, Entities)`（含真实叶值与 Provider 输出）。
struct RecordingPolicyEngine {
    inner: CedarPolicyEngine,
    last_env: Arc<Mutex<Option<(cedar_policy::Request, cedar_policy::Entities)>>>,
}

impl RecordingPolicyEngine {
    fn new(shared: Arc<Mutex<Option<(cedar_policy::Request, cedar_policy::Entities)>>>) -> Self {
        Self {
            inner: CedarPolicyEngine::new(),
            last_env: shared,
        }
    }
}

impl PolicyEngine for RecordingPolicyEngine {
    fn prepare(
        &mut self,
        policies: &cedar_policy::PolicySet,
        schema: &cedar_policy::Schema,
    ) -> std::result::Result<(), dogwood_language::Error> {
        self.inner.prepare(policies, schema)
    }

    fn is_authorized(&self, request: AuthorizationRequest<'_>) -> AuthorizationDecision {
        let outcome = self.authorize(request);
        AuthorizationDecision {
            decision: outcome.decision,
            determining_policy_ids: outcome.determining_policy_ids,
            errors: outcome.errors,
        }
    }

    fn authorize(&self, request: AuthorizationRequest<'_>) -> AuthorizationOutcome {
        if let Ok(mut guard) = self.last_env.lock() {
            *guard = Some((request.request.clone(), request.entities.clone()));
        }
        self.inner.authorize(request)
    }

    fn supports_policy_update(&self) -> bool {
        true
    }
}

/// 单侧重放规格（支持各侧使用自身的 `EngineMode`，便于验证 Global vs Partitioned 分歧）。
pub struct ReplaySideSpec<'a> {
    pub label: &'a str,
    pub lowered: &'a LoweredPolicySet,
    pub engine_mode: EngineMode,
    pub expected_decision: Option<DecisionKind>,
    pub expect_error: bool,
    /// 期望末步各时序叶的布尔真值（同时覆盖正叶与负叶校验）。
    pub expected_leaves: &'a BTreeMap<String, bool>,
}

/// 单侧重放观测明细（含最后一步的时序叶求值快照、逐步裁决记录与实际 Cedar 请求/实体环境）。
#[derive(Debug)]
pub struct ReplayRunOutcome {
    pub witness: TraceWitness,
    pub last_leaf_bindings: Vec<TemporalBindings>,
    pub last_cedar_envs: Vec<Option<(cedar_policy::Request, cedar_policy::Entities)>>,
    pub step_decisions: Vec<Vec<Option<DecisionKind>>>,
}

/// Returns `true` when a native `dogwood-language` diagnostic string comes from
/// provider evaluation or provider output conformance rather than request scope,
/// request conformance, entity-store building, or temporal evaluation.
pub(crate) fn is_provider_eval_error(msg: &str) -> bool {
    msg.starts_with("provider `") || msg.starts_with("nonconforming provider output:")
}

/// 单次原生重放尝试的完整观测（即使触发 `ReplayMismatch` 也保留已采集的 Provider 输出）。
pub(crate) struct CapturedReplayAttempt {
    pub result: Result<ReplayRunOutcome>,
    pub provider_observations: BTreeMap<String, serde_json::Value>,
    pub entered_cedar: Vec<bool>,
    pub last_response_errors: Vec<Vec<String>>,
}

/// 原生重放门禁核验器：使用同配置 `dogwood_language::Authorizer::submit` 逐步核验候选轨迹。
#[derive(Debug, Clone)]
pub struct ReplayVerifier {
    config: AnalysisConfig,
}

impl ReplayVerifier {
    pub fn new(config: AnalysisConfig) -> Self {
        Self { config }
    }

    pub fn config(&self) -> &AnalysisConfig {
        &self.config
    }

    /// 按单策略或多策略日程逐步提交 `events` 并核验期望裁决与入库掩码。
    pub fn verify_trace(
        &self,
        sides: &[(&str, &LoweredPolicySet, DecisionKind)],
        schedule: DeploymentSchedule,
        events: &[Event],
    ) -> Result<TraceWitness> {
        let empty_leaves = BTreeMap::new();
        let specs: Vec<ReplaySideSpec<'_>> = sides
            .iter()
            .map(|&(label, lowered, expected)| ReplaySideSpec {
                label,
                lowered,
                engine_mode: self.config.engine_mode,
                expected_decision: Some(expected),
                expect_error: false,
                expected_leaves: &empty_leaves,
            })
            .collect();
        Ok(self.verify_sides(&specs, schedule, events)?.witness)
    }

    /// 完整原生重放核验入口：支持每侧独立 `EngineMode`、错误断言、多叶真值与 Provider 真实观测采集。
    pub fn verify_sides(
        &self,
        sides: &[ReplaySideSpec<'_>],
        schedule: DeploymentSchedule,
        events: &[Event],
    ) -> Result<ReplayRunOutcome> {
        self.verify_sides_capturing(sides, schedule, events).result
    }

    /// 同 [`Self::verify_sides`]，但在核验目标失配之前先采集真实 Provider 输出，供有界逐点 CEGAR 使用。
    pub(crate) fn verify_sides_capturing(
        &self,
        sides: &[ReplaySideSpec<'_>],
        schedule: DeploymentSchedule,
        events: &[Event],
    ) -> CapturedReplayAttempt {
        let mut provider_observations: BTreeMap<String, serde_json::Value> = BTreeMap::new();
        let mut entered_cedar = Vec::with_capacity(sides.len());
        let mut last_response_errors: Vec<Vec<String>> = Vec::with_capacity(sides.len());

        let result = (|| -> Result<ReplayRunOutcome> {
            if events.is_empty() {
                return Err(Error::ReplayMismatch {
                    step: 0,
                    detail: "待重放事件序列为空".into(),
                });
            }
            match self.config.clock {
                ClockDiscipline::Nondecreasing => {
                    for step in 1..events.len() {
                        let prev_ts = events[step - 1].timestamp();
                        let cur_ts = events[step].timestamp();
                        if cur_ts < prev_ts {
                            return Err(Error::ReplayMismatch {
                                step,
                                detail: format!(
                                    "事件时间戳违反 Nondecreasing 时钟纪律：step {} ({prev_ts}) > step {} ({cur_ts})",
                                    step - 1,
                                    step
                                ),
                            });
                        }
                    }
                }
                ClockDiscipline::StrictTicks => {
                    for step in 1..events.len() {
                        let prev_ts = events[step - 1].timestamp();
                        let cur_ts = events[step].timestamp();
                        if cur_ts <= prev_ts {
                            return Err(Error::ReplayMismatch {
                                step,
                                detail: format!(
                                    "事件时间戳违反 StrictTicks 时钟纪律：step {} ({prev_ts}) >= step {} ({cur_ts})",
                                    step - 1,
                                    step
                                ),
                            });
                        }
                    }
                }
                ClockDiscipline::Arrival => {}
            }
            let mirror_rule = self.config.mirror.as_mirror_rule();
            let mut verdicts = Vec::with_capacity(sides.len());
            let mut last_leaf_bindings = Vec::with_capacity(sides.len());
            let mut last_cedar_envs = Vec::with_capacity(sides.len());
            let mut step_decisions_all = Vec::with_capacity(sides.len());

            for (side_idx, spec) in sides.iter().enumerate() {
                let recorded = Arc::new(Mutex::new(TemporalBindings::new()));
                let captured_env: Arc<
                    Mutex<Option<(cedar_policy::Request, cedar_policy::Entities)>>,
                > = Arc::new(Mutex::new(None));
                let is_live_new = matches!(schedule, DeploymentSchedule::LiveUpdate { .. })
                    && sides.len() == 2
                    && side_idx == 0;
                let initial_lowered = if is_live_new {
                    sides[1].lowered.clone()
                } else {
                    spec.lowered.clone()
                };

                let mut builder = Authorizer::builder(initial_lowered.clone())
                    .mirror_rule(mirror_rule)
                    .policy_engine(RecordingPolicyEngine::new(Arc::clone(&captured_env)))
                    .temporal_engine(RecordingTemporalEngine::new(Arc::clone(&recorded)));
                let initial_engine_mode = if is_live_new {
                    if self.config.engine_mode == EngineMode::Partitioned
                        || sides[0].engine_mode == EngineMode::Partitioned
                        || sides[1].engine_mode == EngineMode::Partitioned
                    {
                        EngineMode::Partitioned
                    } else {
                        EngineMode::Global
                    }
                } else {
                    spec.engine_mode
                };
                if initial_engine_mode == EngineMode::Partitioned {
                    builder = builder.partition_temporal();
                }
                let mut authorizer = builder.build()?;

                let switch_point = match schedule {
                    DeploymentSchedule::ColdStart => None,
                    DeploymentSchedule::LiveUpdate { switch_at } if is_live_new => {
                        (switch_at < events.len()).then_some(switch_at)
                    }
                    DeploymentSchedule::LiveUpdate { .. } => None,
                };

                let mut active_lowered = initial_lowered;
                let mut ingested_mask = Vec::with_capacity(events.len());
                let mut step_decisions = Vec::with_capacity(events.len());
                let mut final_response: Option<Response> = None;

                for (step, ev) in events.iter().enumerate() {
                    if step == events.len() - 1
                        && let Ok(mut guard) = captured_env.lock()
                    {
                        *guard = None;
                    }
                    if switch_point == Some(step) {
                        authorizer.update_policies(spec.lowered.clone())?;
                        active_lowered = spec.lowered.clone();
                    }
                    match authorizer.submit(ev) {
                        Ok(None) => {
                            ingested_mask.push(true);
                            step_decisions.push(None);
                        }
                        Err(_) => {
                            ingested_mask.push(false);
                            step_decisions.push(None);
                        }
                        Ok(Some(resp)) => {
                            let conformed = active_lowered
                                .check_event_conformance(ev, mirror_rule)
                                .is_ok();
                            ingested_mask.push(conformed);
                            let (step_dec, _) =
                                apply_decision_mode(&resp, self.config.decision_mode);
                            step_decisions.push(Some(step_dec));
                            if step == events.len() - 1 {
                                final_response = Some(resp);
                            }
                        }
                    }
                }

                // 在检查裁决/错误/叶值失配之前先提取实际进入 Cedar 的 Provider 观测与末步诊断。
                let final_env = captured_env.lock().ok().and_then(|mut g| g.take());
                entered_cedar.push(final_env.is_some());
                let side_errors: Vec<String> = final_response
                    .as_ref()
                    .map(|r| r.diagnostics().errors().map(ToString::to_string).collect())
                    .unwrap_or_default();
                last_response_errors.push(side_errors);
                if let Some((ref req, _)) = final_env
                    && let Some(ctx) = req.context()
                    && let Ok(serde_json::Value::Object(ctx_map)) = ctx.to_json_value()
                    && let Some(serde_json::Value::Object(provs)) = ctx_map.get("providers")
                {
                    for (pid, pval) in provs {
                        let key = if sides.len() == 1 || !provider_observations.contains_key(pid) {
                            pid.clone()
                        } else if provider_observations.get(pid) == Some(pval) {
                            continue;
                        } else {
                            format!("{}:{pid}", spec.label)
                        };
                        provider_observations.insert(key, pval.clone());
                    }
                }

                let resp = final_response.ok_or_else(|| Error::ReplayMismatch {
                    step: events.len() - 1,
                    detail: format!("侧 `{}` 末端事件未产出授权裁决", spec.label),
                })?;

                let (actual_decision, errors) =
                    apply_decision_mode(&resp, self.config.decision_mode);
                let mut determining_rules: Vec<String> = resp
                    .diagnostics()
                    .reason()
                    .map(|r| r.cedar_policy_id.clone())
                    .collect();
                if self.config.decision_mode == DecisionMode::HostStrict && !errors.is_empty() {
                    determining_rules.clear();
                }

                if let Some(expected) = spec.expected_decision
                    && actual_decision != expected
                {
                    return Err(Error::ReplayMismatch {
                        step: events.len() - 1,
                        detail: format!(
                            "侧 `{}` 期望裁决 {expected}，实际原生重放为 {actual_decision}（errors={errors:?}）",
                            spec.label
                        ),
                    });
                }
                if spec.expect_error && errors.is_empty() {
                    return Err(Error::ReplayMismatch {
                        step: events.len() - 1,
                        detail: format!(
                            "侧 `{}` 期望触发运行时错误，但原生重放 0 错误",
                            spec.label
                        ),
                    });
                }

                let leaf_snap = recorded.lock().map(|g| g.clone()).unwrap_or_default();
                for (leaf_id, &expected_val) in spec.expected_leaves {
                    if leaf_snap.get(leaf_id).copied() != Some(expected_val) {
                        return Err(Error::ReplayMismatch {
                            step: events.len() - 1,
                            detail: format!(
                                "侧 `{}` 期望时序叶 `{leaf_id}` 为 {expected_val}，实际原生重放为 {:?}",
                                spec.label,
                                leaf_snap.get(leaf_id)
                            ),
                        });
                    }
                }

                last_cedar_envs.push(final_env);
                last_leaf_bindings.push(leaf_snap);
                step_decisions_all.push(step_decisions);
                verdicts.push(SideReplayVerdict {
                    label: spec.label.to_string(),
                    ingested_mask,
                    decision: actual_decision,
                    determining_rules,
                    errors,
                });
            }

            let entities = events
                .last()
                .map(extract_witness_entities)
                .unwrap_or_default();
            let witness = TraceWitness {
                status: WitnessStatus::VerifiedReplay,
                schedule,
                events: events_to_witness_events(events),
                entities,
                provider_observations: provider_observations.clone(),
                verdicts,
            };
            Ok(ReplayRunOutcome {
                witness,
                last_leaf_bindings,
                last_cedar_envs,
                step_decisions: step_decisions_all,
            })
        })();

        CapturedReplayAttempt {
            result,
            provider_observations,
            entered_cedar,
            last_response_errors,
        }
    }
}

type ConcreteUufMap = BTreeMap<Arc<Uuf>, Box<dyn Fn(Term) -> Term>>;

fn build_concrete_term_env(
    env_bundle: &CompiledEnvBundle,
    schema: &cedar_policy::Schema,
    request: &cedar_policy::Request,
    entities: &cedar_policy::Entities,
) -> std::result::Result<(SymEnv, BTreeMap<TermVar, Term>, ConcreteUufMap), String> {
    let concrete_env = SymccEnv {
        request: request.clone(),
        entities: entities.clone(),
    };
    let concrete_symenv = SymEnv::from_concrete_env(env_bundle.env(), schema, &concrete_env)
        .map_err(|e| e.to_string())?;

    let symenv = env_bundle.symenv();
    let mut var_map: BTreeMap<TermVar, Term> = BTreeMap::new();
    for (sym_t, conc_t) in [
        (
            &symenv.request.principal,
            &concrete_symenv.request.principal,
        ),
        (&symenv.request.action, &concrete_symenv.request.action),
        (&symenv.request.resource, &concrete_symenv.request.resource),
        (&symenv.request.context, &concrete_symenv.request.context),
    ] {
        if let Term::Var(v) = sym_t {
            var_map.insert(v.clone(), conc_t.clone());
        }
    }

    let mut uuf_map: ConcreteUufMap = BTreeMap::new();
    for (ety, sym_data) in symenv.entities.iter() {
        let Some(conc_data) = concrete_symenv.entities.get(ety) else {
            continue;
        };
        let dummy_ent = Term::Var(TermVar {
            id: smol_str::SmolStr::new_static("__dw_uuf_probe"),
            ty: cedar_policy_symcc::term_type::TermType::Entity { ety: ety.clone() },
        });
        if let Term::App {
            op: Op::Uuf(uuf), ..
        } = term_factory::app(sym_data.attrs.clone(), dummy_ent.clone())
        {
            let cf = conc_data.attrs.clone();
            uuf_map.insert(uuf, Box::new(move |arg| term_factory::app(cf.clone(), arg)));
        }
        for (anc_ty, sym_anc) in &sym_data.ancestors {
            if let Some(conc_anc) = conc_data.ancestors.get(anc_ty)
                && let Term::App {
                    op: Op::Uuf(uuf), ..
                } = term_factory::app(sym_anc.clone(), dummy_ent.clone())
            {
                let cf = conc_anc.clone();
                uuf_map.insert(uuf, Box::new(move |arg| term_factory::app(cf.clone(), arg)));
            }
        }
        if let (Some(st), Some(ct)) = (&sym_data.tags, &conc_data.tags) {
            if let Term::App {
                op: Op::Uuf(uuf), ..
            } = term_factory::app(st.keys.clone(), dummy_ent.clone())
            {
                let cf = ct.keys.clone();
                uuf_map.insert(uuf, Box::new(move |arg| term_factory::app(cf.clone(), arg)));
            }
            let dummy_tag = term_factory::tag_of(
                dummy_ent.clone(),
                Term::from(smol_str::SmolStr::new_static("")),
            );
            if let Term::App {
                op: Op::Uuf(uuf), ..
            } = term_factory::app(st.vals.clone(), dummy_tag)
            {
                let cf = ct.vals.clone();
                uuf_map.insert(uuf, Box::new(move |arg| term_factory::app(cf.clone(), arg)));
            }
        }
    }

    Ok((concrete_symenv, var_map, uuf_map))
}

fn term_uses_unmapped_symbol(
    term: &Term,
    var_map: &BTreeMap<TermVar, Term>,
    uuf_map: &ConcreteUufMap,
) -> bool {
    match term {
        Term::Prim(..) | Term::None(..) => false,
        Term::Var(v) => !var_map.contains_key(v),
        Term::Some(inner) => term_uses_unmapped_symbol(inner, var_map, uuf_map),
        Term::Set { elts, .. } => elts
            .iter()
            .any(|e| term_uses_unmapped_symbol(e, var_map, uuf_map)),
        Term::Record(rec) => rec
            .values()
            .any(|v| term_uses_unmapped_symbol(v, var_map, uuf_map)),
        Term::App { op, args, .. } => {
            if let Op::Uuf(uuf) = op
                && !uuf_map.contains_key(uuf)
            {
                return true;
            }
            args.iter()
                .any(|a| term_uses_unmapped_symbol(a, var_map, uuf_map))
        }
    }
}

/// Evaluates registered boolean `Term` probes against the concrete replayed Cedar `(Request, Entities)`
/// (including real temporal leaves and native Rhai provider outputs), returning `None` for any probe
/// that references unmapped symbols or fails to reduce to a boolean literal.
pub(crate) fn evaluate_bool_terms_on_concrete_env(
    env_bundle: &CompiledEnvBundle,
    schema: &cedar_policy::Schema,
    request: &cedar_policy::Request,
    entities: &cedar_policy::Entities,
    terms: &[Term],
) -> Vec<Option<bool>> {
    if terms.is_empty() {
        return Vec::new();
    }
    let Ok((concrete_symenv, var_map, uuf_map)) =
        build_concrete_term_env(env_bundle, schema, request, entities)
    else {
        return vec![None; terms.len()];
    };
    let mut out = Vec::with_capacity(terms.len());
    for term in terms {
        if *term == Term::from(true) {
            out.push(Some(true));
            continue;
        }
        if *term == Term::from(false) {
            out.push(Some(false));
            continue;
        }
        if term_uses_unmapped_symbol(term, &var_map, &uuf_map) {
            out.push(None);
            continue;
        }
        let mut cache: HashMap<*const Term, Term> = HashMap::new();
        match eval_term_concrete(term, &var_map, &uuf_map, &concrete_symenv, &mut cache) {
            Term::Prim(TermPrim::Bool(b)) => out.push(Some(b)),
            _ => out.push(None),
        }
    }
    out
}

/// 基于原生重放产出的真实 `(Request, Entities)`，将 `target_terms` 具体求值并核验全部为 `true`（落实 C-5 与决策 1A）。
pub(crate) fn verify_target_terms_on_concrete_env(
    env_bundle: &CompiledEnvBundle,
    schema: &cedar_policy::Schema,
    request: &cedar_policy::Request,
    entities: &cedar_policy::Entities,
    target_terms: &[Term],
    step: usize,
) -> Result<()> {
    if target_terms.is_empty() {
        return Ok(());
    }
    let (concrete_symenv, var_map, uuf_map) =
        build_concrete_term_env(env_bundle, schema, request, entities).map_err(|e| {
            Error::ReplayMismatch {
                step,
                detail: format!("构造具体符号环境以复核 target_terms 失败: {e}"),
            }
        })?;

    for (idx, term) in target_terms.iter().enumerate() {
        let mut cache: HashMap<*const Term, Term> = HashMap::new();
        let evaluated = eval_term_concrete(term, &var_map, &uuf_map, &concrete_symenv, &mut cache);
        if evaluated != Term::Prim(TermPrim::Bool(true)) {
            return Err(Error::ReplayMismatch {
                step,
                detail: format!(
                    "target_terms[{idx}] 在真实重放环境（含真实时序叶与 Rhai Provider 输出）上求值为 {evaluated:?}，未满足 true"
                ),
            });
        }
    }
    Ok(())
}

fn eval_term_concrete(
    term: &Term,
    var_map: &BTreeMap<TermVar, Term>,
    uuf_map: &ConcreteUufMap,
    conc_env: &SymEnv,
    cache: &mut HashMap<*const Term, Term>,
) -> Term {
    let ptr: *const Term = term;
    if let Some(hit) = cache.get(&ptr) {
        return hit.clone();
    }
    let out = match term {
        Term::Prim(..) | Term::None(..) => term.clone(),
        Term::Var(v) => var_map
            .get(v)
            .cloned()
            .unwrap_or_else(|| v.ty.default_literal(conc_env)),
        Term::Some(inner) => Term::Some(Arc::new(eval_term_concrete(
            inner, var_map, uuf_map, conc_env, cache,
        ))),
        Term::Set { elts, elts_ty } => Term::Set {
            elts: Arc::new(
                elts.iter()
                    .map(|e| eval_term_concrete(e, var_map, uuf_map, conc_env, cache))
                    .collect(),
            ),
            elts_ty: elts_ty.clone(),
        },
        Term::Record(rec) => Term::Record(Arc::new(
            rec.iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        eval_term_concrete(v, var_map, uuf_map, conc_env, cache),
                    )
                })
                .collect(),
        )),
        Term::App { op, args, ret_ty } => {
            let ev = |a: &Term, c: &mut HashMap<*const Term, Term>| {
                eval_term_concrete(a, var_map, uuf_map, conc_env, c)
            };
            match (op, args.as_slice()) {
                (Op::Not, [a]) => term_factory::not(ev(a, cache)),
                (Op::And, [a, b]) => {
                    let a1 = ev(a, cache);
                    let a2 = ev(b, cache);
                    term_factory::and(a1, a2)
                }
                (Op::Or, [a, b]) => {
                    let a1 = ev(a, cache);
                    let a2 = ev(b, cache);
                    term_factory::or(a1, a2)
                }
                (Op::Eq, [a, b]) => {
                    let a1 = ev(a, cache);
                    let a2 = ev(b, cache);
                    term_factory::eq(a1, a2)
                }
                (Op::Ite, [a, b, c]) => {
                    let a1 = ev(a, cache);
                    let a2 = ev(b, cache);
                    let a3 = ev(c, cache);
                    term_factory::ite(a1, a2, a3)
                }
                (Op::Uuf(uuf), [a]) => {
                    let a1 = ev(a, cache);
                    if let Some(func) = uuf_map.get(uuf) {
                        func(a1)
                    } else {
                        uuf.out.default_literal(conc_env)
                    }
                }
                (Op::Bvneg, [a]) => term_factory::bvneg(ev(a, cache)),
                (Op::Bvadd, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvadd(a1, a2)
                }
                (Op::Bvsub, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsub(a1, a2)
                }
                (Op::Bvmul, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvmul(a1, a2)
                }
                (Op::Bvsdiv, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsdiv(a1, a2)
                }
                (Op::Bvsrem, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsrem(a1, a2)
                }
                (Op::Bvudiv, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvudiv(a1, a2)
                }
                (Op::Bvsmod, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsmod(a1, a2)
                }
                (Op::Bvurem, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvurem(a1, a2)
                }
                (Op::Bvshl, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvshl(a1, a2)
                }
                (Op::Bvlshr, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvlshr(a1, a2)
                }
                (Op::Bvslt, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvslt(a1, a2)
                }
                (Op::Bvsle, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsle(a1, a2)
                }
                (Op::Bvult, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvult(a1, a2)
                }
                (Op::Bvule, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvule(a1, a2)
                }
                (Op::Bvnego, [a]) => term_factory::bvnego(ev(a, cache)),
                (Op::Bvsaddo, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsaddo(a1, a2)
                }
                (Op::Bvsmulo, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvsmulo(a1, a2)
                }
                (Op::Bvssubo, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::bvssubo(a1, a2)
                }
                (Op::ZeroExtend(n), [a]) => term_factory::zero_extend(*n, ev(a, cache)),
                (Op::SetMember, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::set_member(a1, a2)
                }
                (Op::SetSubset, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::set_subset(a1, a2)
                }
                (Op::SetInter, [a, b]) => {
                    let (a1, a2) = (ev(a, cache), ev(b, cache));
                    term_factory::set_inter(a1, a2)
                }
                (Op::OptionGet, [a]) => {
                    let a1 = ev(a, cache);
                    if let Term::None(ty) = a1 {
                        ty.default_literal(conc_env)
                    } else {
                        term_factory::option_get(a1)
                    }
                }
                (Op::RecordGet(attr), [a]) => term_factory::record_get(ev(a, cache), attr),
                (Op::StringLike(pat), [a]) => term_factory::string_like(ev(a, cache), pat.clone()),
                (Op::Ext(ext_op), [a]) => {
                    let a1 = ev(a, cache);
                    match ext_op {
                        ExtOp::DecimalVal => term_factory::ext_decimal_val(a1),
                        ExtOp::IpaddrIsV4 => term_factory::ext_ipaddr_is_v4(a1),
                        ExtOp::IpaddrAddrV4 => term_factory::ext_ipaddr_addr_v4(a1),
                        ExtOp::IpaddrPrefixV4 => term_factory::ext_ipaddr_prefix_v4(a1),
                        ExtOp::IpaddrAddrV6 => term_factory::ext_ipaddr_addr_v6(a1),
                        ExtOp::IpaddrPrefixV6 => term_factory::ext_ipaddr_prefix_v6(a1),
                        ExtOp::DatetimeVal => term_factory::ext_datetime_val(a1),
                        ExtOp::DatetimeOfBitVec => term_factory::ext_datetime_of_bitvec(a1),
                        ExtOp::DurationVal => term_factory::ext_duration_val(a1),
                        ExtOp::DurationOfBitVec => term_factory::ext_duration_of_bitvec(a1),
                    }
                }
                _ => Term::App {
                    op: op.clone(),
                    args: Arc::new(args.iter().map(|a| ev(a, cache)).collect()),
                    ret_ty: ret_ty.clone(),
                },
            }
        }
    };
    cache.insert(ptr, out.clone());
    out
}

pub(crate) fn events_to_witness_events(events: &[Event]) -> Vec<WitnessEvent> {
    events
        .iter()
        .enumerate()
        .map(|(index, ev)| {
            let action = if ev.namespace().is_empty() {
                ev.action().to_string()
            } else {
                format!("{}::\"{}\"", ev.namespace().join("::"), ev.action())
            };
            let mut logged_map = serde_json::Map::new();
            for (path, val) in ev.logged_leaves() {
                if path.len() == 1 {
                    logged_map.insert(path[0].clone(), value_to_json(val));
                }
            }
            let mut ctx_map = serde_json::Map::new();
            for (k, val) in ev.request_context_groups() {
                ctx_map.insert(k.to_string(), value_to_json(val));
            }
            WitnessEvent {
                index,
                timestamp: ev.timestamp(),
                action,
                kind: ev.kind().to_string(),
                principal: ev.principal(),
                resource: ev.resource(),
                logged: serde_json::Value::Object(logged_map),
                request_context: serde_json::Value::Object(ctx_map),
            }
        })
        .collect()
}

pub(crate) fn extract_witness_entities(ev: &Event) -> Vec<WitnessEntity> {
    ev.entity_uids()
        .map(|uid| {
            let mut attrs = serde_json::Map::new();
            for (k, v) in ev.entity_attributes(uid) {
                attrs.insert(k.to_string(), value_to_json(v));
            }
            let parents = ev
                .entity_parents(uid)
                .iter()
                .filter_map(|v| match v {
                    Value::Entity { ty, id } => Some(format!("{ty}::\"{id}\"")),
                    _ => None,
                })
                .collect();
            WitnessEntity {
                uid: uid.to_string(),
                attrs: serde_json::Value::Object(attrs),
                parents,
                tags: serde_json::Map::new(),
            }
        })
        .collect()
}

pub(crate) fn value_to_json(val: &Value) -> serde_json::Value {
    match val {
        Value::Null => serde_json::Value::Null,
        Value::Bool(b) => serde_json::Value::Bool(*b),
        Value::Int(n) => serde_json::json!(n),
        Value::Decimal(d) => serde_json::Value::String(d.clone()),
        Value::String(s) => serde_json::Value::String(s.clone()),
        Value::Entity { ty, id } => serde_json::Value::String(format!("{ty}::\"{id}\"")),
        Value::Array(items) => serde_json::Value::Array(items.iter().map(value_to_json).collect()),
        Value::Object(map) => serde_json::Value::Object(
            map.iter()
                .map(|(k, v)| (k.clone(), value_to_json(v)))
                .collect(),
        ),
    }
}

type EntityUidKey = (String, String);
type EntityRecordEntry = (BTreeMap<String, Value>, Vec<EntityUidKey>);

/// 从 cvc5 SAT 帧解码出的当前 Cedar 请求与实体图状态。
#[derive(Debug, Clone)]
pub(crate) struct DecodedCedarState {
    pub principal: EntityUidKey,
    pub resource: EntityUidKey,
    pub request_context: BTreeMap<String, Value>,
    /// `(entity_type, entity_id)` -> `(attrs_map, direct_parents)`。
    pub entities: BTreeMap<EntityUidKey, EntityRecordEntry>,
}

/// 从同帧 `get-value` 与原始 `get-model` 文本解码当前 Cedar 请求与 schema 合规实体集合（补齐全部策略字面实体）。
pub(crate) fn decode_cedar_state(
    raw_model: &str,
    extracted: &BTreeMap<String, String>,
    plan: &CedarAnchorPlan,
    index: &CedarScriptIndex,
    literal_entities: &BTreeSet<(String, String)>,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> Result<DecodedCedarState> {
    let model_defs = parse_model_defs(raw_model);
    let vs = bundle.augmented_schema().as_ref();
    let owned_index;
    let index = if index
        .entity_types_by_sort
        .values()
        .any(|info| info.enum_members.is_some())
        || !index.raw_record_comments.is_empty()
    {
        let mut cloned = index.clone();
        apply_validator_schema(&mut cloned, vs);
        owned_index = cloned;
        &owned_index
    } else {
        index
    };

    let p_val = lookup_anchor_sexpr(&plan.principal_var, extracted, &model_defs, index)
        .and_then(|sx| decode_entity_sexpr(&sx, index));
    let principal = p_val.unwrap_or_else(|| {
        let ety = env_bundle.env().principal().to_string();
        let eid = default_eid_for_entity(&ety, vs);
        (ety, eid)
    });

    let r_val = lookup_anchor_sexpr(&plan.resource_var, extracted, &model_defs, index)
        .and_then(|sx| decode_entity_sexpr(&sx, index));
    let resource = r_val.unwrap_or_else(|| {
        let ety = env_bundle.env().resource().to_string();
        let eid = default_eid_for_entity(&ety, vs);
        (ety, eid)
    });

    let hoisted: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .chain(std::iter::once("providers"))
        .collect();

    let mut request_context = BTreeMap::new();
    if let Some(ctx_sx) = lookup_anchor_sexpr(&plan.context_var, extracted, &model_defs, index)
        && let Some(Value::Object(map)) = decode_sexpr_to_value(&ctx_sx, index)
    {
        for (k, v) in map {
            if !hoisted.contains(k.as_str()) && !v.is_null() {
                request_context.insert(k, v);
            }
        }
    }

    // 收集所有已知实体 UID（principal、resource、策略字面实体、context 内实体与模型表中出现的实体）。
    let mut request_roots: Vec<EntityUidKey> = vec![principal.clone(), resource.clone()];
    for v in request_context.values() {
        collect_value_entities(v, &mut request_roots);
    }
    let mut seed_entities: BTreeSet<EntityUidKey> = request_roots.iter().cloned().collect();
    for ent in literal_entities {
        seed_entities.insert(ent.clone());
    }
    let mut worklist: Vec<(String, String)> = Vec::new();
    for def in model_defs.values() {
        collect_sexpr_entities(&def.body, index, &mut worklist);
    }
    for ent in literal_entities {
        worklist.push(ent.clone());
    }
    for ent in &request_roots {
        worklist.push(ent.clone());
    }
    let p_smt_var = index.var_smt(&plan.principal_var).map(|(s, _)| s);
    let r_smt_var = index.var_smt(&plan.resource_var).map(|(s, _)| s);

    // 构建允许的祖先类型关系表：child_type -> BTreeSet<ancestor_type>。
    let mut allowed_parents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for ve in vs.entity_types() {
        for desc in &ve.descendants {
            allowed_parents
                .entry(desc.to_string())
                .or_default()
                .insert(ve.name().to_string());
        }
    }

    let mut entities: BTreeMap<EntityUidKey, EntityRecordEntry> = BTreeMap::new();
    let mut evaluated_ancs: BTreeMap<EntityUidKey, BTreeMap<String, BTreeSet<String>>> =
        BTreeMap::new();
    let mut visited = BTreeSet::new();

    while let Some((ety, eid)) = worklist.pop() {
        if !visited.insert((ety.clone(), eid.clone())) {
            continue;
        }
        // 仅收集 schema 中声明的实体类型（跳过 Action 实体，由 Cedar 自动注入）。
        let Some(ve) = vs.entity_types().find(|e| e.name().to_string() == ety) else {
            continue;
        };

        let mut attrs = BTreeMap::new();
        let attrs_uuf_key = format!("attrs[{ety}]");
        if let Some(uuf) = index.uufs_by_id.get(&attrs_uuf_key) {
            let evaluated = lookup_uuf_app_extracted(
                &uuf.smt_name,
                &ety,
                &eid,
                &principal,
                &resource,
                p_smt_var,
                r_smt_var,
                extracted,
                index,
            )
            .or_else(|| {
                model_defs
                    .get(&uuf.smt_name)
                    .and_then(|def| eval_unary_model_fn(def, &ety, &eid, index))
            });
            if let Some(ev_sx) = evaluated
                && let Some(Value::Object(map)) = decode_sexpr_to_value(&ev_sx, index)
            {
                for (k, v) in map {
                    if !v.is_null() {
                        collect_value_entities(&v, &mut worklist);
                        attrs.insert(k, v);
                    }
                }
            }
        }

        // 补齐 schema 声明的必填属性，确保 native `build_entities` 校验必过。
        for (attr_name, attr_ty) in ve.attributes().iter() {
            if attr_ty.is_required() && !attrs.contains_key(attr_name.as_str()) {
                let def_v = default_value_for_valtype(&attr_ty.attr_type, vs);
                collect_value_entities(&def_v, &mut worklist);
                attrs.insert(attr_name.to_string(), def_v);
            }
        }

        // 提取合法直接父边（过滤非直接 memberOf 类型，避免 Cedar 层级校验报错）。
        let mut parents = Vec::new();
        let mut node_ancs_by_ty: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let direct_allowed = allowed_parents.get(&ety);
        let anc_prefix = format!("ancs[{ety}, ");
        for (uuf_id, uuf) in &index.uufs_by_id {
            let Some(target_ty) = uuf_id
                .strip_prefix(&anc_prefix)
                .and_then(|rest| rest.strip_suffix(']'))
                .map(str::trim)
            else {
                continue;
            };
            let evaluated = lookup_uuf_app_extracted(
                &uuf.smt_name,
                &ety,
                &eid,
                &principal,
                &resource,
                p_smt_var,
                r_smt_var,
                extracted,
                index,
            )
            .or_else(|| {
                model_defs
                    .get(&uuf.smt_name)
                    .and_then(|def| eval_unary_model_fn(def, &ety, &eid, index))
            });
            let Some(evaluated) = evaluated else {
                continue;
            };
            let ty_set = node_ancs_by_ty.entry(target_ty.to_string()).or_default();
            let mut set_ents = Vec::new();
            collect_sexpr_entities(&evaluated, index, &mut set_ents);
            for (pty, pid) in set_ents {
                if pty == target_ty {
                    ty_set.insert(pid.clone());
                }
                if pty == ety && pid == eid {
                    continue;
                }
                if direct_allowed.is_some_and(|s| s.contains(&pty))
                    && !parents.contains(&(pty.clone(), pid.clone()))
                {
                    worklist.push((pty.clone(), pid.clone()));
                    parents.push((pty, pid));
                }
            }
        }

        if !node_ancs_by_ty.is_empty() {
            evaluated_ancs.insert((ety.clone(), eid.clone()), node_ancs_by_ty);
        }
        entities.insert((ety, eid), (attrs, parents));
    }

    // Propagate footprint seeds transitively through entity-valued attributes.
    let mut seed_queue: Vec<EntityUidKey> = seed_entities.iter().cloned().collect();
    while let Some(key) = seed_queue.pop() {
        let Some((attrs, _)) = entities.get(&key) else {
            continue;
        };
        let mut attr_ents = Vec::new();
        for v in attrs.values() {
            collect_value_entities(v, &mut attr_ents);
        }
        for ent in attr_ents {
            if seed_entities.insert(ent.clone()) {
                seed_queue.push(ent);
            }
        }
    }

    // Drop spurious non-footprint parent edges `u -> v` that contradict an evaluated
    // transitive ancestor set of any footprint seed `s` (`u in ancs(s)` but `v not in ancs(s)`).
    for (node, (_, parents)) in entities.iter_mut() {
        if seed_entities.contains(node) || parents.is_empty() {
            continue;
        }
        parents.retain(|(vty, vid)| {
            !seed_entities.iter().any(|seed| {
                let Some(seed_ancs) = evaluated_ancs.get(seed) else {
                    return false;
                };
                let reaches_node = seed_ancs
                    .get(&node.0)
                    .is_some_and(|ids| ids.contains(&node.1));
                reaches_node && seed_ancs.get(vty).is_some_and(|v_ids| !v_ids.contains(vid))
            })
        });
    }

    // Break any remaining directed ancestor cycles (mirroring Cedar `Extractor.lean`),
    // prioritizing edges from request roots and footprint seeds.
    prune_ancestor_cycles(&mut entities, &request_roots, &seed_entities);

    Ok(DecodedCedarState {
        principal,
        resource,
        request_context,
        entities,
    })
}

/// Iterative 3-color DFS cycle filter guaranteeing the decoded entity parent graph is a DAG
/// without dropping acyclic edges reachable from request roots or footprint seeds.
fn prune_ancestor_cycles(
    entities: &mut BTreeMap<EntityUidKey, EntityRecordEntry>,
    request_roots: &[EntityUidKey],
    seed_entities: &BTreeSet<EntityUidKey>,
) {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        Visiting,
        Done,
    }

    let mut color: BTreeMap<EntityUidKey, Color> = BTreeMap::new();
    let mut roots: Vec<EntityUidKey> = Vec::with_capacity(entities.len());
    let mut queued: BTreeSet<EntityUidKey> = BTreeSet::new();
    for k in request_roots {
        if entities.contains_key(k) && queued.insert(k.clone()) {
            roots.push(k.clone());
        }
    }
    for k in seed_entities {
        if entities.contains_key(k) && queued.insert(k.clone()) {
            roots.push(k.clone());
        }
    }
    for k in entities.keys() {
        if queued.insert(k.clone()) {
            roots.push(k.clone());
        }
    }

    let mut pruned_parents: BTreeMap<EntityUidKey, Vec<EntityUidKey>> = BTreeMap::new();
    for root in roots {
        if color.contains_key(&root) {
            continue;
        }
        let mut init_parents = entities
            .get(&root)
            .map(|(_, ps)| ps.clone())
            .unwrap_or_default();
        init_parents.sort_by_key(|p| !seed_entities.contains(p));
        color.insert(root.clone(), Color::Visiting);
        let mut stack: Vec<(EntityUidKey, Vec<EntityUidKey>, usize, Vec<EntityUidKey>)> =
            vec![(root, init_parents, 0, Vec::new())];

        while !stack.is_empty() {
            let next_edge = if let Some(top) = stack.last_mut() {
                if top.2 < top.1.len() {
                    let parent = top.1[top.2].clone();
                    top.2 += 1;
                    let is_self = parent == top.0;
                    Some((parent, is_self))
                } else {
                    None
                }
            } else {
                None
            };
            match next_edge {
                Some((_, true)) => {}
                Some((parent, false)) => match color.get(&parent).copied() {
                    Some(Color::Visiting) => {
                        // Back-edge closes a directed cycle; prune it.
                    }
                    Some(Color::Done) => {
                        let top_idx = stack.len() - 1;
                        stack[top_idx].3.push(parent);
                    }
                    None => {
                        let top_idx = stack.len() - 1;
                        stack[top_idx].3.push(parent.clone());
                        if entities.contains_key(&parent) {
                            let mut next_parents = entities
                                .get(&parent)
                                .map(|(_, ps)| ps.clone())
                                .unwrap_or_default();
                            next_parents.sort_by_key(|p| !seed_entities.contains(p));
                            color.insert(parent.clone(), Color::Visiting);
                            stack.push((parent, next_parents, 0, Vec::new()));
                        }
                    }
                },
                None => {
                    if let Some((node, _, _, kept)) = stack.pop() {
                        color.insert(node.clone(), Color::Done);
                        pruned_parents.insert(node, kept);
                    }
                }
            }
        }
    }

    for (node, kept) in pruned_parents {
        if let Some((_, parents)) = entities.get_mut(&node) {
            *parents = kept;
        }
    }
}

#[derive(Debug, Clone)]
struct ModelFnDef {
    arg_name: Option<String>,
    body: SExpr,
}

fn parse_model_defs(raw_model: &str) -> BTreeMap<String, ModelFnDef> {
    let mut defs = BTreeMap::new();
    let Ok(parsed) = parse_single_sexpr(raw_model) else {
        return defs;
    };
    let Some(cmds) = parsed.as_list() else {
        return defs;
    };
    for cmd in cmds {
        let Some(parts) = cmd.as_list() else {
            continue;
        };
        if parts.len() != 5 || parts[0].as_symbol() != Some("define-fun") {
            continue;
        }
        let Some(name) = parts[1].as_symbol() else {
            continue;
        };
        let arg_name = parts[2]
            .as_list()
            .and_then(|args| args.first())
            .and_then(SExpr::as_list)
            .and_then(|pair| pair.first())
            .and_then(SExpr::as_symbol)
            .map(str::to_string);
        defs.insert(
            name.to_string(),
            ModelFnDef {
                arg_name,
                body: parts[4].clone(),
            },
        );
    }
    defs
}

const MAX_EXPANDED_LET_NODES: usize = 65_536;

/// 展开 cvc5 `get-value` / `get-model` 输出中的 SMT-LIB2 `(let ((v rhs) ...) body)` DAG 共享绑定。
///
/// 按 SMT-LIB2 同时绑定语义、词法遮蔽与避免变量捕获的 α-重命名规则展开，允许绑定变量出现在列表头位置
/// （例如 `(_let_1 "fin")` 展开为 `((as some (Option String)) "fin")`），超节点预算时返回 `None`。
fn try_expand_let_sexpr(sx: &SExpr) -> Option<SExpr> {
    let env = BTreeMap::new();
    let mut budget = MAX_EXPANDED_LET_NODES;
    let mut fresh_counter = 0usize;
    expand_let_sexpr_inner(sx, &env, &mut budget, &mut fresh_counter)
}

fn expand_let_sexpr(sx: SExpr) -> SExpr {
    try_expand_let_sexpr(&sx).unwrap_or(sx)
}

fn expand_let_sexpr_inner(
    sx: &SExpr,
    env: &BTreeMap<String, SExpr>,
    budget: &mut usize,
    fresh_counter: &mut usize,
) -> Option<SExpr> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    match sx {
        SExpr::Symbol(name) => {
            if let Some(bound) = env.get(name) {
                let cost = count_sexpr_nodes(bound, *budget)?;
                *budget = budget.saturating_sub(cost);
                Some(bound.clone())
            } else {
                Some(sx.clone())
            }
        }
        SExpr::StringLit(_) => Some(sx.clone()),
        SExpr::List(items) => {
            if let Some(head) = items.first().and_then(SExpr::as_symbol) {
                match head {
                    "let" if items.len() == 3 => {
                        let bindings = items[1].as_list()?;
                        let mut evaluated = Vec::with_capacity(bindings.len());
                        for pair in bindings {
                            let pair_items = pair.as_list()?;
                            if pair_items.len() != 2 {
                                return None;
                            }
                            let var_name = pair_items[0].as_symbol()?;
                            let rhs =
                                expand_let_sexpr_inner(&pair_items[1], env, budget, fresh_counter)?;
                            evaluated.push((var_name.to_string(), rhs));
                        }
                        let mut next_env = env.clone();
                        for (var_name, rhs) in evaluated {
                            next_env.insert(var_name, rhs);
                        }
                        return expand_let_sexpr_inner(&items[2], &next_env, budget, fresh_counter);
                    }
                    "forall" | "exists" if items.len() == 3 => {
                        let binders = items[1].as_list()?;
                        let mut binder_names = BTreeSet::new();
                        let mut next_env = env.clone();
                        for binder in binders {
                            if let Some(var_name) = binder
                                .as_list()
                                .and_then(|b| b.first())
                                .and_then(SExpr::as_symbol)
                            {
                                binder_names.insert(var_name.to_string());
                                next_env.remove(var_name);
                            }
                        }
                        let mut out_binders: Option<Vec<SExpr>> = None;
                        if !next_env.is_empty() {
                            let mut body_free = BTreeSet::new();
                            collect_free_symbols_sexpr(
                                &items[2],
                                &binder_names,
                                &mut body_free,
                                budget,
                            )?;
                            next_env.retain(|k, _| body_free.contains(k));
                            if !next_env.is_empty() {
                                let empty_bound = BTreeSet::new();
                                let mut env_free = BTreeSet::new();
                                for rhs in next_env.values() {
                                    collect_free_symbols_sexpr(
                                        rhs,
                                        &empty_bound,
                                        &mut env_free,
                                        budget,
                                    )?;
                                }
                                let needs_alpha =
                                    binder_names.iter().any(|name| env_free.contains(name));
                                if needs_alpha {
                                    let mut avoid = BTreeSet::new();
                                    collect_all_symbols_sexpr(&items[1], &mut avoid, budget)?;
                                    collect_all_symbols_sexpr(&items[2], &mut avoid, budget)?;
                                    for rhs in next_env.values() {
                                        collect_all_symbols_sexpr(rhs, &mut avoid, budget)?;
                                    }
                                    let mut renamed = Vec::with_capacity(binders.len());
                                    for binder in binders {
                                        if let Some(parts) = binder.as_list()
                                            && let Some(var_name) =
                                                parts.first().and_then(SExpr::as_symbol)
                                            && env_free.contains(var_name)
                                        {
                                            let fresh =
                                                alloc_fresh_smt_symbol(&mut avoid, fresh_counter)?;
                                            let mut new_parts = parts.to_vec();
                                            new_parts[0] = SExpr::Symbol(fresh.clone());
                                            renamed.push(SExpr::List(new_parts));
                                            next_env
                                                .insert(var_name.to_string(), SExpr::Symbol(fresh));
                                        } else {
                                            renamed.push(binder.clone());
                                        }
                                    }
                                    out_binders = Some(renamed);
                                }
                            }
                        }
                        let body =
                            expand_let_sexpr_inner(&items[2], &next_env, budget, fresh_counter)?;
                        let binder_expr = out_binders
                            .map(SExpr::List)
                            .unwrap_or_else(|| items[1].clone());
                        return Some(SExpr::List(vec![items[0].clone(), binder_expr, body]));
                    }
                    "as" => return Some(sx.clone()),
                    _ => {}
                }
            }
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(expand_let_sexpr_inner(item, env, budget, fresh_counter)?);
            }
            Some(SExpr::List(out))
        }
    }
}

fn collect_free_symbols_sexpr(
    sx: &SExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
    budget: &mut usize,
) -> Option<()> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    match sx {
        SExpr::Symbol(s) => {
            if !bound.contains(s) {
                out.insert(s.clone());
            }
            Some(())
        }
        SExpr::StringLit(_) => Some(()),
        SExpr::List(items) => {
            if let Some(head) = items.first().and_then(SExpr::as_symbol) {
                match head {
                    "let" if items.len() == 3 => {
                        let bindings = items[1].as_list()?;
                        let mut inner_bound = bound.clone();
                        for pair in bindings {
                            let pair_items = pair.as_list()?;
                            if pair_items.len() != 2 {
                                return None;
                            }
                            let var_name = pair_items[0].as_symbol()?;
                            collect_free_symbols_sexpr(&pair_items[1], bound, out, budget)?;
                            inner_bound.insert(var_name.to_string());
                        }
                        return collect_free_symbols_sexpr(&items[2], &inner_bound, out, budget);
                    }
                    "forall" | "exists" if items.len() == 3 => {
                        let binders = items[1].as_list()?;
                        let mut inner_bound = bound.clone();
                        for binder in binders {
                            if let Some(var_name) = binder
                                .as_list()
                                .and_then(|b| b.first())
                                .and_then(SExpr::as_symbol)
                            {
                                inner_bound.insert(var_name.to_string());
                            }
                        }
                        return collect_free_symbols_sexpr(&items[2], &inner_bound, out, budget);
                    }
                    "as" => return Some(()),
                    _ => {}
                }
            }
            for item in items {
                collect_free_symbols_sexpr(item, bound, out, budget)?;
            }
            Some(())
        }
    }
}

fn collect_all_symbols_sexpr(
    sx: &SExpr,
    out: &mut BTreeSet<String>,
    budget: &mut usize,
) -> Option<()> {
    let mut stack = vec![sx];
    while let Some(cur) = stack.pop() {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        match cur {
            SExpr::Symbol(s) => {
                out.insert(s.clone());
            }
            SExpr::StringLit(_) => {}
            SExpr::List(items) => stack.extend(items.iter()),
        }
    }
    Some(())
}

fn alloc_fresh_smt_symbol(avoid: &mut BTreeSet<String>, counter: &mut usize) -> Option<String> {
    loop {
        let cur = *counter;
        *counter = cur.checked_add(1)?;
        let cand = format!("__dw_alpha_{cur}");
        if avoid.insert(cand.clone()) {
            return Some(cand);
        }
    }
}

fn count_sexpr_nodes(sx: &SExpr, limit: usize) -> Option<usize> {
    let mut stack = vec![sx];
    let mut count = 0usize;
    while let Some(cur) = stack.pop() {
        count += 1;
        if count > limit {
            return None;
        }
        if let SExpr::List(items) = cur {
            stack.extend(items.iter());
        }
    }
    Some(count)
}

fn lookup_anchor_sexpr(
    anchor_id: &str,
    extracted: &BTreeMap<String, String>,
    model_defs: &BTreeMap<String, ModelFnDef>,
    index: &CedarScriptIndex,
) -> Option<SExpr> {
    let (smt_name, _) = index.var_smt(anchor_id)?;
    if let Some(raw) = extracted.get(smt_name) {
        return parse_single_sexpr(raw).ok().map(expand_let_sexpr);
    }
    model_defs
        .get(smt_name)
        .map(|d| expand_let_sexpr(d.body.clone()))
}

#[allow(clippy::too_many_arguments)]
fn lookup_uuf_app_extracted(
    uuf_smt: &str,
    ety: &str,
    eid: &str,
    principal: &EntityUidKey,
    resource: &EntityUidKey,
    p_smt_var: Option<&str>,
    r_smt_var: Option<&str>,
    extracted: &BTreeMap<String, String>,
    index: &CedarScriptIndex,
) -> Option<SExpr> {
    if let Some(lit) = entity_literal_smt(ety, eid, index) {
        let key = format!("({uuf_smt} {lit})");
        if let Some(raw) = extracted.get(&key)
            && let Ok(sx) = parse_single_sexpr(raw)
        {
            return Some(expand_let_sexpr(sx));
        }
    }
    if ety == principal.0
        && eid == principal.1
        && let Some(ps) = p_smt_var
    {
        let key = format!("({uuf_smt} {ps})");
        if let Some(raw) = extracted.get(&key)
            && let Ok(sx) = parse_single_sexpr(raw)
        {
            return Some(expand_let_sexpr(sx));
        }
    }
    if ety == resource.0
        && eid == resource.1
        && let Some(rs) = r_smt_var
    {
        let key = format!("({uuf_smt} {rs})");
        if let Some(raw) = extracted.get(&key)
            && let Ok(sx) = parse_single_sexpr(raw)
        {
            return Some(expand_let_sexpr(sx));
        }
    }
    None
}

fn eval_unary_model_fn(
    def: &ModelFnDef,
    ety: &str,
    eid: &str,
    index: &CedarScriptIndex,
) -> Option<SExpr> {
    let expanded_body = try_expand_let_sexpr(&def.body)?;
    let Some(arg_name) = &def.arg_name else {
        return Some(expanded_body);
    };
    let arg_lit = entity_literal_smt(ety, eid, index).and_then(|s| parse_single_sexpr(&s).ok());
    Some(subst_and_eval_unary(
        &expanded_body,
        arg_name,
        arg_lit.as_ref(),
        ety,
        eid,
        index,
    ))
}

fn subst_and_eval_unary(
    expr: &SExpr,
    arg_name: &str,
    arg_lit: Option<&SExpr>,
    ety: &str,
    eid: &str,
    index: &CedarScriptIndex,
) -> SExpr {
    match expr {
        SExpr::Symbol(s) if s == arg_name => arg_lit.cloned().unwrap_or_else(|| expr.clone()),
        SExpr::List(parts) => {
            if parts.len() == 2
                && let Some(sel) = parts[0].as_symbol()
                && let Some(sort) = sel.strip_suffix("_eid")
                && let Some(UnaryScalarVal::Entity(t, i)) =
                    eval_unary_scalar_term(&parts[1], arg_name, ety, eid, index)
                && index
                    .entity_types_by_sort
                    .get(sort)
                    .is_none_or(|info| info.cedar_type == t)
            {
                return SExpr::StringLit(i);
            }
            if parts.len() == 4 && parts[0].as_symbol() == Some("ite") {
                if let Some(cond_val) = eval_unary_bool(&parts[1], arg_name, ety, eid, index) {
                    let branch = if cond_val { &parts[2] } else { &parts[3] };
                    return subst_and_eval_unary(branch, arg_name, arg_lit, ety, eid, index);
                }
            }
            SExpr::List(
                parts
                    .iter()
                    .map(|p| subst_and_eval_unary(p, arg_name, arg_lit, ety, eid, index))
                    .collect(),
            )
        }
        _ => expr.clone(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum UnaryScalarVal {
    Entity(String, String),
    String(String),
    Bool(bool),
    Int(i128),
    BitVec(u32, u128),
}

fn eval_unary_scalar_term(
    expr: &SExpr,
    arg_name: &str,
    ety: &str,
    eid: &str,
    index: &CedarScriptIndex,
) -> Option<UnaryScalarVal> {
    match expr {
        SExpr::Symbol(s) if s == arg_name => {
            Some(UnaryScalarVal::Entity(ety.to_string(), eid.to_string()))
        }
        SExpr::Symbol(s) if s == "true" => Some(UnaryScalarVal::Bool(true)),
        SExpr::Symbol(s) if s == "false" => Some(UnaryScalarVal::Bool(false)),
        SExpr::StringLit(s) => Some(UnaryScalarVal::String(s.clone())),
        SExpr::List(parts)
            if parts.len() == 2
                && parts[0]
                    .as_symbol()
                    .is_some_and(|sel| sel.ends_with("_eid")) =>
        {
            let sort = parts[0].as_symbol()?.strip_suffix("_eid")?;
            let UnaryScalarVal::Entity(t, i) =
                eval_unary_scalar_term(&parts[1], arg_name, ety, eid, index)?
            else {
                return None;
            };
            if index
                .entity_types_by_sort
                .get(sort)
                .is_some_and(|info| info.cedar_type != t)
            {
                return None;
            }
            Some(UnaryScalarVal::String(i))
        }
        SExpr::List(parts) if parts.len() == 4 && parts[0].as_symbol() == Some("ite") => {
            let cond_val = eval_unary_bool(&parts[1], arg_name, ety, eid, index)?;
            let branch = if cond_val { &parts[2] } else { &parts[3] };
            eval_unary_scalar_term(branch, arg_name, ety, eid, index)
        }
        _ => {
            if let Some((t, i)) = decode_entity_sexpr(expr, index) {
                Some(UnaryScalarVal::Entity(t, i))
            } else if let Some(n) = decode_sexpr_int(expr) {
                Some(UnaryScalarVal::Int(n))
            } else if let Some((w, v)) = decode_bv_u128(expr) {
                Some(UnaryScalarVal::BitVec(w, v))
            } else {
                None
            }
        }
    }
}

fn eval_unary_comparable(
    expr: &SExpr,
    arg_name: &str,
    ety: &str,
    eid: &str,
    index: &CedarScriptIndex,
) -> Option<UnaryScalarVal> {
    eval_unary_scalar_term(expr, arg_name, ety, eid, index)
        .or_else(|| eval_unary_bool(expr, arg_name, ety, eid, index).map(UnaryScalarVal::Bool))
}

fn eval_unary_bool(
    cond: &SExpr,
    arg_name: &str,
    ety: &str,
    eid: &str,
    index: &CedarScriptIndex,
) -> Option<bool> {
    if let Some(s) = cond.as_symbol() {
        return match s {
            "true" => Some(true),
            "false" => Some(false),
            _ => None,
        };
    }
    let parts = cond.as_list()?;
    if parts.len() == 2
        && let Some(head_parts) = parts[0].as_list()
        && head_parts.len() == 3
        && head_parts[0].as_symbol() == Some("_")
        && head_parts[1].as_symbol() == Some("is")
        && let Some(ctor) = head_parts[2].as_symbol()
    {
        let UnaryScalarVal::Entity(t, i) =
            eval_unary_scalar_term(&parts[1], arg_name, ety, eid, index)?
        else {
            return None;
        };
        if let Some((ct, ci)) = decode_entity_sexpr(&SExpr::Symbol(ctor.to_string()), index) {
            return Some(t == ct && i == ci);
        }
        if let Some(info) = index.entity_types_by_sort.get(ctor)
            && info.enum_members.is_none()
        {
            return Some(info.cedar_type == t);
        }
        return None;
    }
    match parts.first().and_then(SExpr::as_symbol)? {
        "=" if parts.len() >= 3 => {
            let mut vals = Vec::with_capacity(parts.len() - 1);
            for p in &parts[1..] {
                vals.push(eval_unary_comparable(p, arg_name, ety, eid, index)?);
            }
            let first = &vals[0];
            let disc = std::mem::discriminant(first);
            if vals.iter().any(|v| std::mem::discriminant(v) != disc) {
                return None;
            }
            Some(vals.iter().all(|v| v == first))
        }
        "distinct" if parts.len() >= 2 => {
            let mut vals = Vec::with_capacity(parts.len() - 1);
            for p in &parts[1..] {
                vals.push(eval_unary_comparable(p, arg_name, ety, eid, index)?);
            }
            let disc = std::mem::discriminant(&vals[0]);
            if vals.iter().any(|v| std::mem::discriminant(v) != disc) {
                return None;
            }
            for i in 0..vals.len() {
                for j in (i + 1)..vals.len() {
                    if vals[i] == vals[j] {
                        return Some(false);
                    }
                }
            }
            Some(true)
        }
        "not" if parts.len() == 2 => {
            eval_unary_bool(&parts[1], arg_name, ety, eid, index).map(|b| !b)
        }
        "and" => {
            let mut saw_unknown = false;
            for p in &parts[1..] {
                match eval_unary_bool(p, arg_name, ety, eid, index) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => saw_unknown = true,
                }
            }
            if saw_unknown { None } else { Some(true) }
        }
        "or" => {
            let mut saw_unknown = false;
            for p in &parts[1..] {
                match eval_unary_bool(p, arg_name, ety, eid, index) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => saw_unknown = true,
                }
            }
            if saw_unknown { None } else { Some(false) }
        }
        "=>" if parts.len() == 3 => {
            let a = eval_unary_bool(&parts[1], arg_name, ety, eid, index);
            let b = eval_unary_bool(&parts[2], arg_name, ety, eid, index);
            match (a, b) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            }
        }
        "xor" if parts.len() >= 3 => {
            let mut acc = false;
            for p in &parts[1..] {
                acc ^= eval_unary_bool(p, arg_name, ety, eid, index)?;
            }
            Some(acc)
        }
        "ite" if parts.len() == 4 => {
            let c = eval_unary_bool(&parts[1], arg_name, ety, eid, index)?;
            let branch = if c { &parts[2] } else { &parts[3] };
            eval_unary_bool(branch, arg_name, ety, eid, index)
        }
        _ => None,
    }
}

pub(crate) fn decode_smt_int(s: &str) -> Option<i128> {
    let sx = parse_single_sexpr(s).ok()?;
    decode_sexpr_int(&sx)
}

fn decode_sexpr_int(sx: &SExpr) -> Option<i128> {
    match sx {
        SExpr::Symbol(s) => s.parse::<i128>().ok(),
        SExpr::List(items) if items.len() == 2 && items[0].as_symbol() == Some("-") => {
            decode_sexpr_int(&items[1]).map(|v| -v)
        }
        _ => None,
    }
}

fn decode_bv_u128(sx: &SExpr) -> Option<(u32, u128)> {
    match sx {
        SExpr::Symbol(s) => {
            if let Some(bits) = s.strip_prefix("#b") {
                let w = bits.len() as u32;
                let v = u128::from_str_radix(bits, 2).ok()?;
                Some((w, v))
            } else if let Some(hex) = s.strip_prefix("#x") {
                let w = (hex.len() as u32) * 4;
                let v = u128::from_str_radix(hex, 16).ok()?;
                Some((w, v))
            } else {
                None
            }
        }
        SExpr::List(items) if items.len() == 3 && items[0].as_symbol() == Some("_") => {
            let bv = items[1].as_symbol()?.strip_prefix("bv")?;
            let v = bv.parse::<u128>().ok()?;
            let w = items[2].as_symbol()?.parse::<u32>().ok()?;
            Some((w, v))
        }
        _ => None,
    }
}

fn decode_entity_sexpr(sx: &SExpr, index: &CedarScriptIndex) -> Option<(String, String)> {
    match sx {
        SExpr::Symbol(sym) => {
            for (sort, info) in &index.entity_types_by_sort {
                if let Some(members) = &info.enum_members
                    && let Some(rest) = sym.strip_prefix(&format!("{sort}_m"))
                    && let Ok(mi) = rest.parse::<usize>()
                    && let Some(m) = members.get(mi)
                {
                    return Some((info.cedar_type.clone(), m.clone()));
                }
            }
            None
        }
        SExpr::List(items) if items.len() == 2 => {
            let sort = items[0].as_symbol()?;
            let info = index.entity_types_by_sort.get(sort)?;
            if let SExpr::StringLit(eid) = &items[1] {
                Some((info.cedar_type.clone(), eid.clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn decode_sexpr_to_value(sx: &SExpr, index: &CedarScriptIndex) -> Option<Value> {
    if let Some((ty, id)) = decode_entity_sexpr(sx, index) {
        return Some(Value::Entity { ty, id });
    }
    if let Some((w, v)) = decode_bv_u128(sx) {
        let signed = if w == 64 { v as u64 as i64 } else { v as i64 };
        return Some(Value::Int(signed));
    }
    match sx {
        SExpr::Symbol(s) if s == "true" => Some(Value::Bool(true)),
        SExpr::Symbol(s) if s == "false" => Some(Value::Bool(false)),
        SExpr::Symbol(s) if s == "none" => Some(Value::Null),
        SExpr::Symbol(s) if index.record_types_by_sort.contains_key(s) => {
            Some(Value::Object(BTreeMap::new()))
        }
        SExpr::StringLit(s) => Some(Value::String(s.clone())),
        SExpr::List(items) => {
            let head = match items.first()? {
                SExpr::Symbol(s) => s.as_str(),
                SExpr::List(h) if h.len() == 3 && h[0].as_symbol() == Some("as") => {
                    h[1].as_symbol()?
                }
                _ => return None,
            };
            match head {
                "let" if items.len() == 3 => {
                    let expanded = expand_let_sexpr(sx.clone());
                    if expanded != *sx {
                        decode_sexpr_to_value(&expanded, index)
                    } else {
                        None
                    }
                }
                "some" if items.len() == 2 => decode_sexpr_to_value(&items[1], index),
                "as" if items.len() >= 2 && items[1].as_symbol() == Some("none") => {
                    Some(Value::Null)
                }
                "as" if items.len() >= 2 && items[1].as_symbol() == Some("set.empty") => {
                    Some(Value::Array(Vec::new()))
                }
                "set.singleton" if items.len() == 2 => {
                    let v = decode_sexpr_to_value(&items[1], index)?;
                    Some(Value::Array(vec![v]))
                }
                "set.insert" if items.len() >= 3 => {
                    let mut arr = match decode_sexpr_to_value(items.last()?, index)? {
                        Value::Array(v) => v,
                        _ => Vec::new(),
                    };
                    for item in &items[1..items.len() - 1] {
                        if let Some(v) = decode_sexpr_to_value(item, index) {
                            arr.push(v);
                        }
                    }
                    Some(Value::Array(arr))
                }
                "set.union" if items.len() == 3 => {
                    let mut a = match decode_sexpr_to_value(&items[1], index)? {
                        Value::Array(v) => v,
                        _ => Vec::new(),
                    };
                    if let Value::Array(b) = decode_sexpr_to_value(&items[2], index)? {
                        a.extend(b);
                    }
                    Some(Value::Array(a))
                }
                "Decimal" if items.len() == 2 => {
                    let (_, raw) = decode_bv_u128(&items[1])?;
                    Some(Value::Decimal(format_scaled_decimal(raw as u64 as i64)))
                }
                "Duration" if items.len() == 2 => {
                    let (_, raw) = decode_bv_u128(&items[1])?;
                    let ms = raw as u64 as i64;
                    Some(Value::extension("duration", &format!("{ms}ms")))
                }
                "Datetime" if items.len() == 2 => {
                    let ms = decode_bv_u128(&items[1])
                        .map(|(_, raw)| raw as u64 as i64)
                        .or_else(|| {
                            decode_sexpr_int(&items[1]).and_then(|v| i64::try_from(v).ok())
                        });
                    let text = ms
                        .and_then(format_datetime_millis)
                        .unwrap_or_else(|| "1970-01-01T00:00:00Z".to_string());
                    Some(Value::extension("datetime", &text))
                }
                "V4" if items.len() == 3 => {
                    let (_, addr) = decode_bv_u128(&items[1])?;
                    let ip = std::net::Ipv4Addr::from(addr as u32);
                    let text = match decode_cidr_prefix(&items[2], 32) {
                        Some(p) => format!("{ip}/{p}"),
                        None => ip.to_string(),
                    };
                    Some(Value::extension("ip", &text))
                }
                "V6" if items.len() == 3 => {
                    let (_, addr) = decode_bv_u128(&items[1])?;
                    let ip = std::net::Ipv6Addr::from(addr);
                    let text = match decode_cidr_prefix(&items[2], 128) {
                        Some(p) => format!("{ip}/{p}"),
                        None => ip.to_string(),
                    };
                    Some(Value::extension("ip", &text))
                }
                rec_sort => {
                    let rec_info = index.record_types_by_sort.get(rec_sort)?;
                    let mut map = BTreeMap::new();
                    for ((fname, _), arg) in rec_info.fields.iter().zip(items.iter().skip(1)) {
                        if let Some(v) = decode_sexpr_to_value(arg, index)
                            && !v.is_null()
                        {
                            map.insert(fname.clone(), v);
                        }
                    }
                    Some(Value::Object(map))
                }
            }
        }
        _ => None,
    }
}

fn format_datetime_millis(ms: i64) -> Option<String> {
    let secs = ms.div_euclid(1_000);
    let millis = ms.rem_euclid(1_000);
    let days = secs.div_euclid(86_400);
    let sod = secs.rem_euclid(86_400);
    let (hour, min, sec) = (sod / 3_600, (sod % 3_600) / 60, sod % 60);
    // Proleptic Gregorian civil_from_days (Hinnant).
    let z = i128::from(days) + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i128::from(month <= 2);
    if !(0..=9999).contains(&year) {
        return None;
    }
    if millis == 0 {
        Some(format!(
            "{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}Z"
        ))
    } else {
        Some(format!(
            "{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}.{millis:03}Z"
        ))
    }
}

fn decode_cidr_prefix(sx: &SExpr, host_bits: u32) -> Option<u32> {
    let inner = match sx {
        SExpr::Symbol(s) if s == "none" => return None,
        SExpr::List(items) => {
            if items.len() >= 2
                && items[0].as_symbol() == Some("as")
                && items[1].as_symbol() == Some("none")
            {
                return None;
            }
            let head = match items.first()? {
                SExpr::Symbol(s) => s.as_str(),
                SExpr::List(h) if h.len() == 3 && h[0].as_symbol() == Some("as") => {
                    h[1].as_symbol()?
                }
                _ => return None,
            };
            if head == "some" && items.len() == 2 {
                &items[1]
            } else {
                sx
            }
        }
        _ => sx,
    };
    let prefix = decode_bv_u128(inner)
        .and_then(|(_, v)| u32::try_from(v).ok())
        .or_else(|| decode_sexpr_int(inner).and_then(|v| u32::try_from(v).ok()))?;
    (prefix < host_bits).then_some(prefix)
}

pub(crate) fn lookup_entity_attr_path(
    cedar: &DecodedCedarState,
    root: &EntityUidKey,
    path: &[String],
) -> Option<Value> {
    let mut cur_attrs = &cedar.entities.get(root)?.0;
    let (last, mid) = path.split_last()?;
    for seg in mid {
        match cur_attrs.get(seg)? {
            Value::Object(sub) => cur_attrs = sub,
            Value::Entity { ty, id } => {
                cur_attrs = &cedar.entities.get(&(ty.clone(), id.clone()))?.0;
            }
            _ => return None,
        }
    }
    let val = cur_attrs.get(last)?;
    (!val.is_null()).then(|| val.clone())
}

pub(crate) fn format_scaled_decimal(scaled: i64) -> String {
    let v = i128::from(scaled);
    let sign = if v < 0 { "-" } else { "" };
    let mag = v.abs();
    let whole = mag / 10_000;
    let frac_raw = format!("{:04}", mag % 10_000);
    let frac = frac_raw.trim_end_matches('0');
    let frac = if frac.is_empty() { "0" } else { frac };
    format!("{sign}{whole}.{frac}")
}

fn collect_value_entities(val: &Value, out: &mut Vec<(String, String)>) {
    match val {
        Value::Entity { ty, id } => out.push((ty.clone(), id.clone())),
        Value::Array(items) => {
            for i in items {
                collect_value_entities(i, out);
            }
        }
        Value::Object(map) => {
            for v in map.values() {
                collect_value_entities(v, out);
            }
        }
        _ => {}
    }
}

fn collect_sexpr_entities(sx: &SExpr, index: &CedarScriptIndex, out: &mut Vec<(String, String)>) {
    if let Some(e) = decode_entity_sexpr(sx, index) {
        out.push(e);
        return;
    }
    if let SExpr::List(items) = sx {
        for item in items {
            collect_sexpr_entities(item, index, out);
        }
    }
}

fn default_eid_for_entity(ety: &str, vs: &ValidatorSchema) -> String {
    if let Some(ve) = vs.entity_types().find(|e| e.name().to_string() == ety)
        && let ValidatorEntityTypeKind::Enum(choices) = &ve.kind
    {
        return AsRef::<str>::as_ref(choices.first()).to_string();
    }
    "e0".to_string()
}

fn default_value_for_valtype(ty: &ValType, vs: &ValidatorSchema) -> Value {
    match ty {
        ValType::Bool(_) => Value::Bool(false),
        ValType::Long => Value::Int(0),
        ValType::String => Value::String(String::new()),
        ValType::Set { .. } => Value::Array(Vec::new()),
        ValType::Entity(cedar_policy_core::validator::types::EntityKind::Entity(lub)) => {
            if let Some(ety) = lub.get_single_entity() {
                let name = ety.to_string();
                let eid = default_eid_for_entity(&name, vs);
                Value::Entity { ty: name, id: eid }
            } else {
                Value::String(String::new())
            }
        }
        ValType::Record { attrs, .. } => {
            let mut m = BTreeMap::new();
            for (k, a) in attrs.iter() {
                if a.is_required() {
                    m.insert(k.to_string(), default_value_for_valtype(&a.attr_type, vs));
                }
            }
            Value::Object(m)
        }
        ValType::ExtensionType { name } => match name.basename().as_ref() {
            "decimal" => Value::Decimal("0.0".into()),
            "ipaddr" => Value::extension("ip", "127.0.0.1"),
            "datetime" => Value::extension("datetime", "1970-01-01T00:00:00Z"),
            "duration" => Value::extension("duration", "0ms"),
            _ => Value::String(String::new()),
        },
        _ => Value::String(String::new()),
    }
}

/// 符号模型反例的具象化产物（体现决策 2A 预算分流）。
#[derive(Debug, Clone)]
pub(crate) enum MaterializedTrace {
    /// 总历史事件数在 `max_replay_events` 预算内，已完整物化 `Vec<Event>`。
    Events(Vec<Event>),
    /// Tier-2 精确重数模型超出 `max_replay_events` 预算，跳过物理展开并签发 `SymbolicSatOverBudget`。
    OverBudget {
        required_len: u128,
        witness: TraceWitness,
    },
}

/// 无时序叶场景下，由解码的 Cedar 状态构造单步决策 `Event`。
pub(crate) fn materialize_pure_cedar_event(
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) -> Result<Vec<Event>> {
    materialize_pure_cedar_event_with_slot(None, cedar, universe, vs, mirror)
}

/// Like [`materialize_pure_cedar_event`], materializing from an evaluated terminal [`SymEventSlot`]
/// when the SMT query explicitly declared one (for example, dual queries with diverging decision-event
/// conformance or `QueryDomain::SubmitDomain`).
pub(crate) fn materialize_pure_cedar_event_with_slot(
    terminal_slot: Option<(&SymEventSlot, &BTreeMap<String, String>)>,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) -> Result<Vec<Event>> {
    if let Some((slot, extracted)) = terminal_slot {
        let ev =
            build_event_from_slot(0, slot, extracted, Some(cedar), universe, vs, mirror, true)?;
        return Ok(vec![ev]);
    }
    let sig_id = *universe
        .current_decision_sigs
        .first()
        .ok_or_else(|| Error::Serialization("缺少当前决策事件签名".into()))?;
    let sig = universe
        .signatures
        .get(sig_id)
        .ok_or_else(|| Error::Serialization("缺少当前决策事件签名".into()))?;
    let mut logged = build_current_logged_base(sig, cedar, mirror);
    fill_missing_required_logged(&mut logged, sig, vs);
    let ev = assemble_event_with_options(
        0,
        sig,
        logged,
        Some(cedar),
        None,
        Some(vs),
        mirror,
        true,
        &BTreeSet::new(),
        (false, false),
    );
    Ok(vec![ev])
}

/// 按决策 2A 将 Tier-2 重数模型物化为完整事件序列，或超预算直接签发 `SymbolicSatOverBudget`。
pub(crate) fn materialize_tier2_or_budget(
    meta: &Tier2EncodedMeta,
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<MaterializedTrace> {
    let current_ts = extracted
        .get(&meta.current_ts_var)
        .and_then(|s| decode_smt_int(s))
        .and_then(|v| i64::try_from(v).ok())
        .unwrap_or(0);

    let mut active_slots: Vec<(usize, u128, usize)> = Vec::new();
    let mut total_history: u128 = 0;
    for (idx, sv) in meta.slots.iter().enumerate() {
        let m = extracted
            .get(&sv.mult_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as u128)
            .unwrap_or(0);
        if m == 0 {
            continue;
        }
        let b = extracted
            .get(&sv.bucket_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as usize)
            .unwrap_or(0);
        total_history = total_history.saturating_add(m);
        active_slots.push((idx, m, b));
    }

    let required_len = total_history.saturating_add(1);
    let max_replay = config.replay_budget.max_replay_events;

    if total_history > max_replay as u128 {
        // 决策 2A：超预算跳过物理展开，保留代表槽符号见证并签发 SymbolicSatOverBudget。
        let mut rep_events = Vec::new();
        for (slot_idx, m, b_idx) in &active_slots {
            let sv = &meta.slots[*slot_idx];
            let ts = representative_ts(current_ts, meta.buckets[*b_idx], config.clock);
            let mut ev = build_event_from_slot(
                ts,
                &sv.event_slot,
                extracted,
                None,
                universe,
                vs,
                config.mirror,
                false,
            )?;
            // 在代表事件上下文中记录重数元数据，便于诊断展示。
            ev = ev
                .into_builder()
                .request_context_field(
                    "__symbolic_multiplicity",
                    Value::Int((*m).min(i64::MAX as u128) as i64),
                )
                .build();
            rep_events.push(ev);
        }
        let cur_ev = build_event_from_slot(
            current_ts,
            &meta.current_slot,
            extracted,
            Some(cedar),
            universe,
            vs,
            config.mirror,
            true,
        )?;
        rep_events.push(cur_ev);
        let witness = TraceWitness {
            status: WitnessStatus::SymbolicSatOverBudget {
                required_len,
                max_replay,
            },
            schedule,
            events: events_to_witness_events(&rep_events),
            entities: rep_events
                .last()
                .map(extract_witness_entities)
                .unwrap_or_default(),
            provider_observations: BTreeMap::new(),
            verdicts: Vec::new(),
        };
        return Ok(MaterializedTrace::OverBudget {
            required_len,
            witness,
        });
    }

    // 在预算内：按桶与时钟纪律分配精确时间戳并物化完整历史事件序列。
    let mut history_events: Vec<(i64, usize, Event)> = Vec::with_capacity(total_history as usize);
    let mut strict_cursor_by_bucket: BTreeMap<usize, i128> = BTreeMap::new();

    for (slot_idx, m, b_idx) in active_slots {
        let sv = &meta.slots[slot_idx];
        let bucket = meta.buckets[b_idx];
        let base_ev = build_event_from_slot(
            current_ts,
            &sv.event_slot,
            extracted,
            Some(cedar),
            universe,
            vs,
            config.mirror,
            false,
        )?;
        match config.clock {
            ClockDiscipline::StrictTicks => {
                let Tier2Bucket::AgeRange(r) = bucket else {
                    continue;
                };
                let min_valid_age = 1i128;
                let max_valid_age = (current_ts as i128) - (i64::MIN as i128);
                let lo = (r.min_age as i128).max(min_valid_age);
                let hi = (r.max_age as i128).min(max_valid_age);
                let cursor = strict_cursor_by_bucket.entry(b_idx).or_insert(lo);
                for _ in 0..m {
                    let age = (*cursor).min(hi);
                    *cursor += 1;
                    let ts = ((current_ts as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128)
                        as i64;
                    let ev = base_ev.clone().into_builder().timestamp(ts).build();
                    history_events.push((ts, slot_idx, ev));
                }
            }
            ClockDiscipline::Nondecreasing | ClockDiscipline::Arrival => {
                let ts = representative_ts(current_ts, bucket, config.clock);
                for _ in 0..m {
                    let ev = base_ev.clone().into_builder().timestamp(ts).build();
                    history_events.push((ts, slot_idx, ev));
                }
            }
        }
    }

    if config.clock != ClockDiscipline::Arrival {
        history_events.sort_by_key(|(ts, slot_idx, _)| (*ts, *slot_idx));
    }

    let mut events: Vec<Event> = history_events.into_iter().map(|(_, _, e)| e).collect();
    let cur_ev = build_event_from_slot(
        current_ts,
        &meta.current_slot,
        extracted,
        Some(cedar),
        universe,
        vs,
        config.mirror,
        true,
    )?;
    events.push(cur_ev);
    Ok(MaterializedTrace::Events(events))
}

fn representative_ts(current_ts: i64, bucket: Tier2Bucket, clock: ClockDiscipline) -> i64 {
    match bucket {
        Tier2Bucket::AgeRange(r) => {
            let min_valid = if clock == ClockDiscipline::StrictTicks {
                1
            } else {
                0
            };
            let max_valid = (current_ts as i128) - (i64::MIN as i128);
            let age = (r.min_age as i128).max(min_valid).min(max_valid);
            ((current_ts as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128) as i64
        }
        Tier2Bucket::FutureArrival => current_ts.saturating_add(1),
    }
}

/// 构造超重放预算的 `SymbolicSatOverBudget` 诊断见证（复用于 BAPA 与时钟监视器）。
pub(crate) fn make_over_budget_witness(
    required_len: u128,
    max_replay: usize,
    schedule: DeploymentSchedule,
    cedar: &DecodedCedarState,
) -> TraceWitness {
    let entities: Vec<WitnessEntity> = cedar
        .entities
        .iter()
        .map(|((ety, eid), (attrs, parents))| WitnessEntity {
            uid: format!("{ety}::\"{eid}\""),
            attrs: serde_json::Value::Object(
                attrs
                    .iter()
                    .map(|(k, v)| (k.clone(), value_to_json(v)))
                    .collect(),
            ),
            parents: parents
                .iter()
                .map(|(pt, pi)| format!("{pt}::\"{pi}\""))
                .collect(),
            tags: serde_json::Map::new(),
        })
        .collect();
    TraceWitness {
        status: WitnessStatus::SymbolicSatOverBudget {
            required_len,
            max_replay,
        },
        schedule,
        events: Vec::new(),
        entities,
        provider_observations: BTreeMap::new(),
        verdicts: Vec::new(),
    }
}

/// 将 `BapaDistinct` SMT 模型物化为原生 `Vec<Event>`，或在超出重放预算时签发 `SymbolicSatOverBudget`。
pub(crate) fn materialize_bapa_to_events(
    meta: &BapaEncodedMeta,
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    config: &AnalysisConfig,
) -> Result<MaterializedTrace> {
    let current_ts = extracted
        .get(&meta.current_ts_var)
        .and_then(|s| decode_smt_int(s))
        .and_then(|v| i64::try_from(v).ok())
        .unwrap_or(0);

    match bapa_distinct::materialize_bapa_events(
        meta,
        extracted,
        current_ts,
        config.replay_budget.max_replay_events,
    ) {
        BapaMaterializedResult::InvalidModel(reason) => {
            Err(Error::Serialization(format!("BAPA 模型解码失败: {reason}")))
        }
        BapaMaterializedResult::OverBudget { required_events } => {
            let required_len = required_events.saturating_add(1);
            let mut witness = make_over_budget_witness(
                required_len,
                config.replay_budget.max_replay_events,
                DeploymentSchedule::ColdStart,
                cedar,
            );
            if let Ok(cur_ev) = build_event_from_slot(
                current_ts,
                &meta.current_slot,
                extracted,
                Some(cedar),
                universe,
                vs,
                config.mirror,
                true,
            ) {
                witness.entities = extract_witness_entities(&cur_ev);
                witness.events = events_to_witness_events(&[cur_ev]);
            }
            Ok(MaterializedTrace::OverBudget {
                required_len,
                witness,
            })
        }
        BapaMaterializedResult::Events(abs_events) => {
            let mut remaining_named_entities: Vec<NamedEntityMult> = Vec::new();
            let mut cur_entity_key: Option<(String, String)> = None;
            if matches!(&meta.plan.key_sort, BapaKeySort::Entity(_)) {
                for nkv in &meta.named_key_vars {
                    if nkv.canon_var != "true"
                        && !extracted
                            .get(&nkv.canon_var)
                            .is_some_and(|s| s.trim() == "true")
                    {
                        continue;
                    }
                    let decoded_q = nkv
                        .val_query_var
                        .as_deref()
                        .and_then(|qv| extracted.get(qv))
                        .and_then(|raw| parse_single_sexpr(raw).ok())
                        .and_then(|sx| match sx {
                            SExpr::StringLit(s) | SExpr::Symbol(s) => Some(s),
                            SExpr::List(_) => None,
                        });
                    let (opt_ty, opt_id) = match &nkv.key {
                        BapaNamedKey::EntityLit { ty, id } => (Some(ty.clone()), Some(id.clone())),
                        BapaNamedKey::ContextPath(p) => {
                            match lookup_nested_path(&cedar.request_context, p) {
                                Some(Value::Entity { ty, id }) => {
                                    (Some(ty.clone()), Some(id.clone()))
                                }
                                _ => (None, decoded_q),
                            }
                        }
                        BapaNamedKey::ScopePath(p) => match resolve_scope_path_from_cedar(cedar, p)
                        {
                            Some(Value::Entity { ty, id }) => (Some(ty.clone()), Some(id.clone())),
                            _ => (None, decoded_q),
                        },
                        BapaNamedKey::StringLit(_) | BapaNamedKey::IntLit(_) => (None, None),
                    };
                    let Some(id_str) = opt_id else {
                        continue;
                    };
                    let mut counts = BTreeMap::new();
                    for (&cid, mv) in &nkv.class_mult_vars {
                        let cnt = extracted
                            .get(mv)
                            .and_then(|raw| decode_smt_int(raw))
                            .and_then(|v| usize::try_from(v).ok())
                            .unwrap_or(0);
                        if cnt > 0 {
                            counts.insert(cid, cnt);
                        }
                    }
                    if !counts.is_empty() {
                        remaining_named_entities.push(NamedEntityMult {
                            ty: opt_ty,
                            id: id_str,
                            counts,
                        });
                    }
                }
                if meta.cur_key_active_var == "true"
                    || extracted
                        .get(&meta.cur_key_active_var)
                        .is_some_and(|s| s.trim() == "true")
                {
                    let cur_sig_id = meta.current_slot.fixed_sig.or_else(|| {
                        extracted
                            .get(&meta.current_slot.sig_var)
                            .and_then(|s| decode_smt_int(s))
                            .and_then(|v| usize::try_from(v).ok())
                    });
                    if let Some(csid) = cur_sig_id
                        && let Some(ckpath) = meta.plan.key_field_by_sig.get(&csid)
                        && let Some(fv) = meta.current_slot.fields.get(ckpath)
                        && extracted
                            .get(&fv.pres_var)
                            .is_some_and(|s| s.trim() == "true")
                        && let Value::Entity { ty, id } = decode_tracked_field_value(
                            &fv.sort,
                            &fv.val_var,
                            fv.ty_var.as_deref(),
                            extracted,
                        )
                    {
                        cur_entity_key = Some((ty, id));
                    }
                }
            }

            let mut events = Vec::with_capacity(abs_events.len().saturating_add(1));
            for abs in abs_events {
                let bc = meta.plan.basic_classes.get(abs.class_idx).ok_or_else(|| {
                    Error::Serialization(format!("无效 BAPA 基本类编号 {}", abs.class_idx))
                })?;
                let sig = universe.signatures.get(abs.sig_idx).ok_or_else(|| {
                    Error::Serialization(format!("无效 BAPA 事件签名编号 {}", abs.sig_idx))
                })?;

                let mut logged: BTreeMap<String, Value> = BTreeMap::new();
                let tpl_opt = meta.template_slots.get(&(bc.sig_idx, bc.non_key_pred_bits));
                if let Some(tpl) = tpl_opt {
                    for (path, fv) in &tpl.fields {
                        let pres = extracted
                            .get(&fv.pres_var)
                            .is_some_and(|s| s.trim() == "true");
                        if !pres {
                            continue;
                        }
                        let val = decode_tracked_field_value(
                            &fv.sort,
                            &fv.val_var,
                            fv.ty_var.as_deref(),
                            extracted,
                        );
                        insert_nested_path(&mut logged, path, val);
                    }
                }

                let key_path = meta.plan.key_field_by_sig.get(&bc.sig_idx);
                let tpl_key_ty = key_path.and_then(|kp| match lookup_nested_path(&logged, kp) {
                    Some(Value::Entity { ty, .. }) => Some(ty.clone()),
                    _ => None,
                });
                if let Some(kpath) = key_path {
                    if bc.has_key_field {
                        let key_val = match &meta.plan.key_sort {
                            BapaKeySort::String => Value::String(abs.key_value.clone()),
                            BapaKeySort::Int => {
                                Value::Int(abs.key_value.parse::<i64>().unwrap_or(0))
                            }
                            BapaKeySort::Entity(binder_ty) => {
                                let resolved_ty = resolve_bapa_entity_key_ty(
                                    sig,
                                    kpath,
                                    binder_ty,
                                    abs.class_idx,
                                    &abs.key_value,
                                    abs.entity_ty.as_deref(),
                                    tpl_key_ty.as_deref(),
                                    cur_entity_key.as_ref(),
                                    &mut remaining_named_entities,
                                    vs,
                                );
                                Value::Entity {
                                    ty: resolved_ty,
                                    id: abs.key_value.clone(),
                                }
                            }
                        };
                        insert_nested_path(&mut logged, kpath, key_val);
                    } else {
                        remove_nested_path(&mut logged, kpath);
                    }
                }

                // 仅补齐未被 `template_slots` 追踪的 pin 字段；若 SMT 模型已显式将某追踪 pin 置为缺席
                // （`side_event_ok = false`），绝不强行回填以免破坏模型一致性。
                let tracked_pin_absent = tpl_opt.is_some_and(|tpl| {
                    sig.side_pins.iter().flatten().any(|p| {
                        tpl.fields.get(p.field_path()).is_some_and(|fv| {
                            extracted
                                .get(&fv.pres_var)
                                .is_none_or(|s| s.trim() != "true")
                        })
                    })
                });
                if !tracked_pin_absent {
                    for pins in &sig.side_pins {
                        for pin in pins {
                            let ppath = pin.field_path();
                            if !bc.has_key_field
                                && key_path.is_some_and(|kp| kp.as_slice() == ppath)
                            {
                                continue;
                            }
                            if tpl_opt.is_some_and(|tpl| tpl.fields.contains_key(ppath)) {
                                continue;
                            }
                            if lookup_nested_path(&logged, ppath).is_some() {
                                continue;
                            }
                            if let Some(val) = resolve_mirrored_pin_value(pin, cedar) {
                                insert_nested_path(&mut logged, ppath, val);
                            }
                        }
                    }
                }

                fill_missing_required_logged(&mut logged, sig, vs);
                let cp_path = vec!["callerPrincipal".to_string()];
                let cr_path = vec!["callerResource".to_string()];
                let field_explicitly_absent = |path: &Vec<String>| -> bool {
                    (!bc.has_key_field && key_path.is_some_and(|kp| kp == path))
                        || tpl_opt.is_some_and(|tpl| {
                            tpl.fields.get(path).is_some_and(|fv| {
                                fv.pres_var == "false"
                                    || extracted
                                        .get(&fv.pres_var)
                                        .is_some_and(|s| s.trim() == "false")
                            })
                        })
                };
                let cp_absent = field_explicitly_absent(&cp_path);
                let cr_absent = field_explicitly_absent(&cr_path);
                if config.mirror != MirrorMode::Unchecked && !tracked_pin_absent {
                    for (field_name, fpath, scope_root, is_absent) in [
                        ("callerPrincipal", &cp_path, "principal", cp_absent),
                        ("callerResource", &cr_path, "resource", cr_absent),
                    ] {
                        if !is_absent
                            && !logged.contains_key(field_name)
                            && tpl_opt.is_none_or(|tpl| !tpl.fields.contains_key(fpath))
                            && sig.fields.contains_key(fpath)
                            && sig_field_uses_default_scope_mirror(sig, field_name)
                            && let Some(val) =
                                find_logged_scope_pin_entity(sig, &logged, scope_root, None)
                        {
                            logged.insert(field_name.to_string(), val);
                        }
                    }
                }
                events.push(assemble_event_with_options(
                    abs.timestamp,
                    sig,
                    logged,
                    Some(cedar),
                    None,
                    Some(vs),
                    config.mirror,
                    false,
                    &BTreeSet::new(),
                    (cp_absent, cr_absent),
                ));
            }

            let cur_ev = build_event_from_slot(
                current_ts,
                &meta.current_slot,
                extracted,
                Some(cedar),
                universe,
                vs,
                config.mirror,
                true,
            )?;
            events.push(cur_ev);
            Ok(MaterializedTrace::Events(events))
        }
    }
}

fn qualify_entity_ty(raw: &str, allowed_types: &[String], vs: &ValidatorSchema) -> Option<String> {
    let suffix = format!("::{raw}");
    if !allowed_types.is_empty() {
        if let Some(exact) = allowed_types.iter().find(|a| a.as_str() == raw) {
            return Some(exact.clone());
        }
        return allowed_types.iter().find(|a| a.ends_with(&suffix)).cloned();
    }
    let mut suffix_match: Option<String> = None;
    for ve in vs.entity_types() {
        let full = ve.name().to_string();
        if full == raw {
            return Some(full);
        }
        if suffix_match.is_none() && full.ends_with(&suffix) {
            suffix_match = Some(full);
        }
    }
    suffix_match.or_else(|| Some(raw.to_string()))
}

struct NamedEntityMult {
    ty: Option<String>,
    id: String,
    counts: BTreeMap<usize, usize>,
}

type LruAssignedMap = BTreeMap<(usize, Vec<String>), BTreeMap<usize, Value>>;

#[allow(clippy::too_many_arguments)]
fn resolve_bapa_entity_key_ty(
    sig: &EventSigInfo,
    kpath: &[String],
    binder_ty: &str,
    class_idx: usize,
    key_id: &str,
    pool_entity_ty: Option<&str>,
    tpl_key_ty: Option<&str>,
    cur_entity_key: Option<&(String, String)>,
    remaining_named: &mut [NamedEntityMult],
    vs: &ValidatorSchema,
) -> String {
    let allowed_types: &[String] = match sig.fields.get(kpath) {
        Some((TemporalSort::Entity { allowed_types }, _)) => allowed_types.as_slice(),
        _ => &[],
    };
    if let Some(raw_ty) = pool_entity_ty.filter(|s| !s.is_empty()) {
        return qualify_entity_ty(raw_ty, allowed_types, vs)
            .or_else(|| qualify_entity_ty(raw_ty, &[], vs))
            .unwrap_or_else(|| raw_ty.to_string());
    }
    for entry in remaining_named.iter_mut() {
        if entry.id != key_id {
            continue;
        }
        let Some(rem) = entry.counts.get_mut(&class_idx) else {
            continue;
        };
        if *rem == 0 {
            continue;
        }
        if let Some(raw_ty) = entry.ty.as_deref()
            && let Some(qualified) = qualify_entity_ty(raw_ty, allowed_types, vs)
        {
            *rem -= 1;
            return qualified;
        }
    }
    if let Some((cur_ty, cur_id)) = cur_entity_key
        && cur_id == key_id
        && let Some(qualified) = qualify_entity_ty(cur_ty, allowed_types, vs)
    {
        return qualified;
    }
    let binder_suffix = format!("::{binder_ty}");
    if let Some(t_ty) = tpl_key_ty
        && let Some(qualified) = qualify_entity_ty(t_ty, allowed_types, vs)
        && (qualified == binder_ty || qualified.ends_with(&binder_suffix))
    {
        return qualified;
    }
    if let Some(qualified) = qualify_entity_ty(binder_ty, allowed_types, vs) {
        return qualified;
    }
    if let Some(t_ty) = tpl_key_ty
        && let Some(qualified) = qualify_entity_ty(t_ty, allowed_types, vs)
    {
        return qualified;
    }
    if let Some(first) = allowed_types.first() {
        return first.clone();
    }
    qualify_entity_ty(binder_ty, &[], vs).unwrap_or_else(|| binder_ty.to_string())
}

type WeightBoundList = Vec<(ThresholdOp, i64)>;
type ActiveWeightSpec<'a> = (u64, Option<u64>, &'a [(ThresholdOp, i64)]);

#[derive(Default)]
struct FieldWeightGroup {
    active: Vec<(usize, u64, Option<u64>)>,
    inactive: Vec<usize>,
}

/// 从时钟监视器源时序叶提取的精确物化提示：`LruDistinct` 键字段路径与按 `weight_atom_id` 索引的 `RecencyNonNegSum` 整数权重约束。
#[derive(Debug, Default, Clone)]
pub(crate) struct MonitorLeafHints {
    pub lru_key_paths: BTreeMap<usize, Vec<Vec<String>>>,
    pub sum_weight_constraints: BTreeMap<usize, WeightBoundList>,
}

pub(crate) fn extract_monitor_leaf_hints(
    side_leaves: &[&[ExecutableTemporalLeaf]],
    universe: &EventUniverse,
) -> MonitorLeafHints {
    let mut hints = MonitorLeafHints::default();
    let mut next_weight_atom_id = 0usize;
    let empty_lets = BTreeMap::new();
    for leaves in side_leaves {
        for leaf in *leaves {
            collect_hints_from_cond(
                &leaf.condition,
                universe,
                &empty_lets,
                &mut next_weight_atom_id,
                &mut hints,
            );
        }
    }
    hints
}

fn resolve_hint_let_term<'a>(
    mut term: &'a TemporalTerm,
    lets: &BTreeMap<String, &'a TemporalTerm>,
) -> &'a TemporalTerm {
    let mut steps = 0usize;
    while let TemporalTerm::Var(name) = term {
        if steps >= lets.len() {
            break;
        }
        let Some(&bound) = lets.get(name) else {
            break;
        };
        term = bound;
        steps += 1;
    }
    term
}

fn collect_hints_from_cond<'a>(
    cond: &'a Condition,
    universe: &EventUniverse,
    lets: &BTreeMap<String, &'a TemporalTerm>,
    next_weight_atom_id: &mut usize,
    hints: &mut MonitorLeafHints,
) {
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            collect_hints_from_cond(left, universe, lets, next_weight_atom_id, hints);
            collect_hints_from_cond(right, universe, lets, next_weight_atom_id, hints);
        }
        ConditionKind::Since { left, right, .. } => {
            let empty_lets = BTreeMap::new();
            collect_hints_from_cond(left, universe, &empty_lets, next_weight_atom_id, hints);
            collect_hints_from_cond(right, universe, &empty_lets, next_weight_atom_id, hints);
        }
        ConditionKind::Not { inner } => {
            collect_hints_from_cond(inner, universe, lets, next_weight_atom_id, hints);
        }
        ConditionKind::Formerly { body: inner, .. }
        | ConditionKind::Previous { body: inner, .. } => {
            let empty_lets = BTreeMap::new();
            collect_hints_from_cond(inner, universe, &empty_lets, next_weight_atom_id, hints);
        }
        ConditionKind::Exists { var, body } => {
            if let BinderSlot::Name(var_name) = &var.slot
                && let Some((bound_expr, rest)) = match_let_bind(var_name, body)
            {
                let mut next_lets = lets.clone();
                let resolved = resolve_hint_let_term(bound_expr, lets);
                next_lets.insert(var_name.clone(), resolved);
                for c in rest {
                    collect_hints_from_cond(c, universe, &next_lets, next_weight_atom_id, hints);
                }
            } else {
                collect_hints_from_cond(body, universe, lets, next_weight_atom_id, hints);
            }
        }
        ConditionKind::Comparison { op, left, right } => {
            let l = resolve_hint_let_term(left, lets);
            let r = resolve_hint_let_term(right, lets);
            let top = ThresholdOp::from_cmp_op(*op);
            match (l, r) {
                (TemporalTerm::Agg(agg), other) => {
                    collect_hints_from_agg(
                        agg,
                        eval_const_i64_term(other).map(|th| (top, th)),
                        universe,
                        next_weight_atom_id,
                        hints,
                    );
                }
                (other, TemporalTerm::Agg(agg)) => {
                    collect_hints_from_agg(
                        agg,
                        eval_const_i64_term(other).map(|th| (top.flip(), th)),
                        universe,
                        next_weight_atom_id,
                        hints,
                    );
                }
                _ => {
                    collect_hints_from_term(l, universe, next_weight_atom_id, hints);
                    collect_hints_from_term(r, universe, next_weight_atom_id, hints);
                }
            }
        }
        _ => {}
    }
}

fn collect_hints_from_term(
    term: &TemporalTerm,
    universe: &EventUniverse,
    next_weight_atom_id: &mut usize,
    hints: &mut MonitorLeafHints,
) {
    match term {
        TemporalTerm::Agg(agg) => {
            collect_hints_from_agg(agg, None, universe, next_weight_atom_id, hints);
        }
        TemporalTerm::Arith { left, right, .. } => {
            collect_hints_from_term(left, universe, next_weight_atom_id, hints);
            collect_hints_from_term(right, universe, next_weight_atom_id, hints);
        }
        _ => {}
    }
}

fn collect_hints_from_agg(
    agg: &AggExpr,
    cmp_threshold: Option<(ThresholdOp, i64)>,
    universe: &EventUniverse,
    next_weight_atom_id: &mut usize,
    hints: &mut MonitorLeafHints,
) {
    let empty_lets = BTreeMap::new();
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            if for_vars.len() == 1
                && for_vars[0].ty != TemporalType::Timepoint
                && let BinderSlot::Name(var_name) = &for_vars[0].slot
                && let ConditionKind::Formerly { body: inner, .. } = &body.kind
                && let Some((sig_id, fpath)) =
                    find_unique_positive_var_binding(inner, var_name, universe)
            {
                let entry = hints.lru_key_paths.entry(sig_id).or_default();
                if !entry.contains(&fpath) {
                    entry.push(fpath);
                }
            }
            collect_hints_from_cond(body, universe, &empty_lets, next_weight_atom_id, hints);
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            if for_vars.len() == 2
                && let BinderSlot::Name(bound_name) = bound_var
                && let Some(tp_name) = for_vars.iter().find_map(|b| {
                    if b.ty == TemporalType::Timepoint
                        && let BinderSlot::Name(n) = &b.slot
                    {
                        Some(n.as_str())
                    } else {
                        None
                    }
                })
                && let Some((_, inner)) = strip_formerly_tp(body, tp_name)
                && find_unique_positive_var_binding(inner, bound_name, universe).is_some()
            {
                let mut cs = Vec::new();
                collect_const_int_var_cmps(inner, bound_name, &mut cs);
                let const_folded = cmp_threshold.is_some_and(|(op, th)| {
                    th < 0
                        || usize::try_from(th)
                            .ok()
                            .is_some_and(|t| op.required_slots(t) == 0)
                        || !nonneg_int_constraints_satisfiable(&cs)
                });
                if const_folded {
                    return;
                }
                let wid = *next_weight_atom_id;
                *next_weight_atom_id += 1;
                if !cs.is_empty() {
                    let mut deduped = Vec::with_capacity(cs.len());
                    for item in cs {
                        if !deduped.contains(&item) {
                            deduped.push(item);
                        }
                    }
                    hints.sum_weight_constraints.insert(wid, deduped);
                }
            }
            collect_hints_from_cond(body, universe, &empty_lets, next_weight_atom_id, hints);
        }
        AggExprKind::Call(_) => {}
    }
}

fn find_unique_positive_var_binding(
    cond: &Condition,
    var: &str,
    universe: &EventUniverse,
) -> Option<(usize, Vec<String>)> {
    let mut found: Option<(usize, Vec<String>)> = None;
    let mut count = 0usize;
    collect_positive_var_bindings(cond, var, universe, &mut found, &mut count);
    if count == 1 { found } else { None }
}

fn collect_positive_var_bindings(
    cond: &Condition,
    var: &str,
    universe: &EventUniverse,
    found: &mut Option<(usize, Vec<String>)>,
    count: &mut usize,
) {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            collect_positive_var_bindings(left, var, universe, found, count);
            collect_positive_var_bindings(right, var, universe, found, count);
        }
        ConditionKind::Predicate(pred) => {
            let Some(sig) = universe.find_sig(&pred.namespace, &pred.action, &pred.kind) else {
                return;
            };
            for arg in &pred.args {
                if matches!(&arg.value, TemporalTerm::Var(v) if v == var) {
                    *count += 1;
                    *found = Some((sig.id, arg.field_path()));
                }
            }
        }
        _ => {}
    }
}

fn eval_const_i64_term(term: &TemporalTerm) -> Option<i64> {
    match term {
        TemporalTerm::Integer(n) => Some(*n),
        TemporalTerm::Arith { op, left, right } => {
            let l = eval_const_i64_term(left)?;
            let r = eval_const_i64_term(right)?;
            match op {
                ArithOp::Add => l.checked_add(r),
                ArithOp::Sub => l.checked_sub(r),
                ArithOp::Mul => l.checked_mul(r),
            }
        }
        _ => None,
    }
}

fn collect_const_int_var_cmps(cond: &Condition, var: &str, out: &mut Vec<(ThresholdOp, i64)>) {
    match &cond.kind {
        ConditionKind::And { left, right } => {
            collect_const_int_var_cmps(left, var, out);
            collect_const_int_var_cmps(right, var, out);
        }
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TemporalTerm::Var(v), other) if v == var => {
                if let Some(c) = eval_const_i64_term(other) {
                    out.push((ThresholdOp::from_cmp_op(*op), c));
                }
            }
            (other, TemporalTerm::Var(v)) if v == var => {
                if let Some(c) = eval_const_i64_term(other) {
                    out.push((ThresholdOp::from_cmp_op(*op).flip(), c));
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn eval_threshold_i128(op: ThresholdOp, x: i128, c: i128) -> bool {
    match op {
        ThresholdOp::Ge => x >= c,
        ThresholdOp::Gt => x > c,
        ThresholdOp::Le => x <= c,
        ThresholdOp::Lt => x < c,
        ThresholdOp::Eq => x == c,
        ThresholdOp::Ne => x != c,
    }
}

fn satisfies_int_constraints(x: i128, constraints: &[(ThresholdOp, i64)]) -> bool {
    constraints
        .iter()
        .all(|&(op, c)| eval_threshold_i128(op, x, i128::from(c)))
}

fn max_slots_for_weight_atom(
    compiled: &CompiledClockMonitor,
    weight_atom_id: usize,
) -> Option<u64> {
    compiled
        .program
        .nodes
        .iter()
        .filter_map(|node| match node {
            MonitorNode::RecencyNonNegSum {
                weight_atom_id: wid,
                slot_clocks,
                ..
            } if *wid == weight_atom_id => u64::try_from(slot_clocks.len()).ok(),
            _ => None,
        })
        .max()
}

fn nonneg_int_constraints_satisfiable(constraints: &[(ThresholdOp, i64)]) -> bool {
    pick_joint_satisfying_weight(&[(0, None, constraints)], &[]).is_some()
}

fn pick_joint_satisfying_weight(
    active: &[ActiveWeightSpec<'_>],
    inactive: &[&[(ThresholdOp, i64)]],
) -> Option<i64> {
    let mut cur_lo = 0i128;
    let mut cur_hi = i128::from(i64::MAX);
    let mut excluded = BTreeSet::new();
    for &(truncated_w, k_slots, constraints) in active {
        let w128 = i128::from(truncated_w);
        cur_lo = cur_lo.max(w128);
        if k_slots.is_some_and(|ks| truncated_w < ks) {
            cur_hi = cur_hi.min(w128);
        }
        for &(op, c) in constraints {
            let c128 = i128::from(c);
            match op {
                ThresholdOp::Ge => cur_lo = cur_lo.max(c128),
                ThresholdOp::Gt => cur_lo = cur_lo.max(c128 + 1),
                ThresholdOp::Le => cur_hi = cur_hi.min(c128),
                ThresholdOp::Lt => cur_hi = cur_hi.min(c128 - 1),
                ThresholdOp::Eq => {
                    cur_lo = cur_lo.max(c128);
                    cur_hi = cur_hi.min(c128);
                }
                ThresholdOp::Ne => {
                    excluded.insert(c128);
                }
            }
        }
    }
    if cur_lo > cur_hi {
        return None;
    }
    let mut seeds = BTreeSet::new();
    seeds.insert(cur_lo);
    for cs in inactive {
        for &(op, c) in *cs {
            let c128 = i128::from(c);
            match op {
                ThresholdOp::Le | ThresholdOp::Eq => {
                    seeds.insert(c128 + 1);
                }
                ThresholdOp::Lt | ThresholdOp::Ne => {
                    seeds.insert(c128);
                }
                ThresholdOp::Ge | ThresholdOp::Gt => {}
            }
        }
    }
    for seed in seeds {
        if seed > cur_hi {
            break;
        }
        let mut cand = seed.max(cur_lo);
        while cand <= cur_hi && excluded.contains(&cand) {
            cand += 1;
        }
        if cand <= cur_hi
            && inactive
                .iter()
                .all(|cs| !satisfies_int_constraints(cand, cs))
        {
            return i64::try_from(cand).ok();
        }
    }
    None
}

fn pick_joint_failing_weight(inactive: &[&[(ThresholdOp, i64)]]) -> Option<i64> {
    let non_empty: Vec<&[(ThresholdOp, i64)]> = inactive
        .iter()
        .copied()
        .filter(|cs| !cs.is_empty())
        .collect();
    if non_empty.is_empty() {
        return Some(-1);
    }
    let fails_all = |x: i128| non_empty.iter().all(|cs| !satisfies_int_constraints(x, cs));
    for cand in [-1i64, 0, i64::MIN, i64::MAX] {
        if fails_all(i128::from(cand)) {
            return Some(cand);
        }
    }
    let mut seeds = BTreeSet::new();
    for cs in &non_empty {
        for &(op, c) in *cs {
            let c128 = i128::from(c);
            match op {
                ThresholdOp::Le | ThresholdOp::Eq => {
                    seeds.insert(c128 + 1);
                    seeds.insert(c128 - 1);
                }
                ThresholdOp::Lt | ThresholdOp::Ne | ThresholdOp::Gt => {
                    seeds.insert(c128);
                }
                ThresholdOp::Ge => {
                    seeds.insert(c128 - 1);
                }
            }
        }
    }
    for cand in seeds {
        if let Ok(v) = i64::try_from(cand)
            && fails_all(cand)
        {
            return Some(v);
        }
    }
    None
}

/// 检查时钟监视器的末端字母是否与已解码的当前 `DecodedCedarState` 镜像字段一致（用于优先择取直接可重放的末端见证）。
#[cfg(test)]
pub(crate) fn terminal_letter_matches_cedar(
    letter: &MonitorLetter,
    compiled: &CompiledClockMonitor,
    hints: &MonitorLeafHints,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
) -> bool {
    terminal_letter_matches_cedar_with_mirror(
        letter,
        compiled,
        hints,
        cedar,
        universe,
        vs,
        MirrorMode::Strict,
    )
}

pub(crate) fn terminal_letter_matches_cedar_with_mirror(
    letter: &MonitorLetter,
    compiled: &CompiledClockMonitor,
    hints: &MonitorLeafHints,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) -> bool {
    let Some(sig_id) = letter.sig_id else {
        return false;
    };
    if !universe.current_decision_sigs.contains(&sig_id) {
        return false;
    }
    let Some(sig) = universe.signatures.get(sig_id) else {
        return false;
    };
    let mut logged = build_current_logged_base(sig, cedar, mirror);
    fill_missing_required_logged(&mut logged, sig, vs);

    for (atom_id, desc) in compiled.atoms.iter().enumerate() {
        let want = letter.atom_val(atom_id);
        match desc {
            CompiledAtomDesc::Predicate {
                sig_id: atom_sig,
                field_matchers,
            } => {
                if *atom_sig != sig.id {
                    if want {
                        return false;
                    }
                    continue;
                }
                let actual = predicate_matches_logged(field_matchers, &logged, cedar);
                if actual != want {
                    return false;
                }
            }
            CompiledAtomDesc::WeightFilter {
                weight_atom_id,
                sig_id: atom_sig,
                field_path,
            } => {
                if *atom_sig != sig.id {
                    if want {
                        return false;
                    }
                    continue;
                }
                let constraints = hints
                    .sum_weight_constraints
                    .get(weight_atom_id)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let cur_weight = lookup_nested_path(&logged, field_path).and_then(|v| match v {
                    Value::Int(n)
                        if *n >= 0 && satisfies_int_constraints(i128::from(*n), constraints) =>
                    {
                        Some(*n as u64)
                    }
                    _ => None,
                });
                match (want, cur_weight) {
                    (true, Some(w)) => {
                        let expected_w = letter.weight_val(*weight_atom_id);
                        let cap = max_slots_for_weight_atom(compiled, *weight_atom_id)
                            .or_else(|| {
                                compiled
                                    .weight_atoms
                                    .get(*weight_atom_id)
                                    .and_then(|wd| wd.allowed_weights.iter().copied().max())
                            })
                            .unwrap_or(expected_w);
                        if w.min(cap) != expected_w {
                            return false;
                        }
                    }
                    (true, None) | (false, Some(_)) => return false,
                    (false, None) => {}
                }
            }
        }
    }
    true
}

/// 将 `ClockMonitor` 展开后的具体定时步骤序列 `ConcreteTimedStep` 物化为原生 `Vec<Event>`。
pub(crate) fn materialize_clock_monitor_to_events(
    compiled: &CompiledClockMonitor,
    hints: &MonitorLeafHints,
    steps: &[ConcreteTimedStep],
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    config: &AnalysisConfig,
) -> Result<Vec<Event>> {
    let Some(term_step) = steps.last() else {
        return Err(Error::Serialization("时钟监视器见证步骤为空".into()));
    };
    let term_letter = compiled.alphabet.get(term_step.letter_id).ok_or_else(|| {
        Error::Serialization(format!("无效时钟监视器字母编号 {}", term_step.letter_id))
    })?;
    let term_sig_id = term_letter
        .sig_id
        .filter(|id| universe.current_decision_sigs.contains(id))
        .or_else(|| universe.current_decision_sigs.first().copied())
        .ok_or_else(|| Error::Serialization("缺少当前决策事件签名".into()))?;
    let term_sig = universe
        .signatures
        .get(term_sig_id)
        .ok_or_else(|| Error::Serialization(format!("无效当前决策签名编号 {term_sig_id}")))?;
    let mut lru_assigned: LruAssignedMap = BTreeMap::new();
    let mut term_logged = build_current_logged_base(term_sig, cedar, config.mirror);
    let term_forbidden = collect_forbidden_by_path(term_letter, compiled, term_sig, cedar);
    apply_positive_letter_fields(
        term_letter,
        term_step.key_choice,
        compiled,
        hints,
        term_sig,
        cedar,
        universe,
        vs,
        &term_forbidden,
        &mut lru_assigned,
        &mut term_logged,
        false,
    )?;
    fill_missing_required_logged(&mut term_logged, term_sig, vs);

    let mut events = Vec::with_capacity(steps.len());
    for (idx, step) in steps.iter().enumerate() {
        let is_current = idx + 1 == steps.len();
        if is_current {
            events.push(assemble_event_with_options(
                step.timestamp,
                term_sig,
                term_logged.clone(),
                Some(cedar),
                None,
                Some(vs),
                config.mirror,
                true,
                &BTreeSet::new(),
                (false, false),
            ));
            continue;
        }

        let letter = compiled.alphabet.get(step.letter_id).ok_or_else(|| {
            Error::Serialization(format!("无效时钟监视器字母编号 {}", step.letter_id))
        })?;
        let sig_id = match letter.sig_id {
            Some(id) => id,
            None => pick_background_sig_id(universe, term_sig_id),
        };
        let sig = universe
            .signatures
            .get(sig_id)
            .ok_or_else(|| Error::Serialization(format!("无效事件签名编号 {sig_id}")))?;

        // 先收集所有假谓词原子中针对本签名的禁忌值，确保 `LruDistinct` 选键与后续默认/分区键填充均避开假原子。
        let forbidden_by_path = collect_forbidden_by_path(letter, compiled, sig, cedar);

        let mut logged: BTreeMap<String, Value> = BTreeMap::new();
        let forced_paths = apply_positive_letter_fields(
            letter,
            step.key_choice,
            compiled,
            hints,
            sig,
            cedar,
            universe,
            vs,
            &forbidden_by_path,
            &mut lru_assigned,
            &mut logged,
            true,
        )?;

        // 按 `vis_mask` 写入匹配或外键分区字段，确保不可见背景步被真实过滤。
        let num_streams = compiled.program.num_streams;
        let mut visible_pk_paths: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut broken_absent_paths: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut broken_mirror_paths: BTreeSet<Vec<String>> = BTreeSet::new();
        if step.vis_mask == 0 {
            let needs_broken_mirror = config.mirror != MirrorMode::Unchecked
                && (config.engine_mode == EngineMode::Global
                    || (0..num_streams).any(|s| {
                        sig.side_valid.get(s).copied().unwrap_or(false)
                            && universe
                                .side_partition_keys
                                .get(s)
                                .is_none_or(Vec::is_empty)
                    }));
            let candidate_pks = collect_partition_or_pin_paths(sig, universe, num_streams);
            for pk in candidate_pks {
                if forced_paths.contains(&pk) {
                    continue;
                }
                let Some((sort, required)) = sig.fields.get(&pk) else {
                    continue;
                };
                let mut avoid = forbidden_by_path.get(&pk).cloned().unwrap_or_default();
                if let Some(cur_val) = lookup_nested_path(&term_logged, &pk).cloned() {
                    avoid.push(cur_val);
                }
                if let Some(ctx_val) = lookup_nested_path(&cedar.request_context, &pk).cloned() {
                    avoid.push(ctx_val);
                }
                for pin in sig.side_pins.iter().flatten() {
                    if pin.field_path() == pk.as_slice()
                        && let Some(mv) = resolve_mirrored_pin_value(pin, cedar)
                    {
                        avoid.push(mv);
                    }
                }
                if let Some(foreign) = pick_distinct_value(sort, &avoid, universe, vs) {
                    insert_nested_path(&mut logged, &pk, foreign);
                    if needs_broken_mirror {
                        broken_mirror_paths.insert(pk);
                    }
                } else if !*required
                    && config.mirror != MirrorMode::Unchecked
                    && sig
                        .side_pins
                        .iter()
                        .flatten()
                        .any(|p| p.field_path() == pk.as_slice())
                {
                    remove_nested_path(&mut logged, &pk);
                    broken_absent_paths.insert(pk);
                }
            }
        } else {
            for s in 0..num_streams {
                if (step.vis_mask & (1u8 << s)) == 0 {
                    continue;
                }
                let side_pks = universe
                    .side_partition_keys
                    .get(s)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                for pk in side_pks {
                    visible_pk_paths.insert(pk.clone());
                    if forced_paths.contains(pk) || !sig.fields.contains_key(pk) {
                        continue;
                    }
                    if let Some(cur_val) = lookup_nested_path(&term_logged, pk).cloned() {
                        insert_nested_path(&mut logged, pk, cur_val);
                    }
                }
                if side_pks.is_empty() && compiled.has_background_step {
                    for pk in collect_side_pin_paths(sig, s) {
                        visible_pk_paths.insert(pk.clone());
                        if forced_paths.contains(&pk) || !sig.fields.contains_key(&pk) {
                            continue;
                        }
                        if let Some(cur_val) = lookup_nested_path(&term_logged, &pk).cloned() {
                            insert_nested_path(&mut logged, &pk, cur_val);
                        }
                    }
                }
            }
            for s in 0..num_streams {
                if (step.vis_mask & (1u8 << s)) != 0 {
                    continue;
                }
                if !sig.side_valid.get(s).copied().unwrap_or(false) {
                    continue;
                }
                let side_pks = universe
                    .side_partition_keys
                    .get(s)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let mut broke_side = false;
                if side_pks.is_empty()
                    && config.mirror != MirrorMode::Unchecked
                    && let Some(pins) = sig.side_pins.get(s)
                {
                    for pin in pins {
                        let ppath = pin.field_path();
                        let pvec = ppath.to_vec();
                        if visible_pk_paths.contains(&pvec) || forced_paths.contains(&pvec) {
                            continue;
                        }
                        let pinned_on_visible = (0..num_streams).any(|vs_idx| {
                            (step.vis_mask & (1u8 << vs_idx)) != 0
                                && sig.side_pins.get(vs_idx).is_some_and(|vpins| {
                                    vpins.iter().any(|vp| vp.field_path() == ppath)
                                })
                        });
                        if pinned_on_visible {
                            continue;
                        }
                        if sig.fields.get(&pvec).is_some_and(|(_, req)| !*req) {
                            remove_nested_path(&mut logged, ppath);
                            broken_absent_paths.insert(pvec);
                            broke_side = true;
                            break;
                        }
                    }
                }
                if broke_side {
                    continue;
                }
                let candidates: Vec<Vec<String>> = if !side_pks.is_empty() {
                    side_pks.to_vec()
                } else {
                    collect_side_pin_paths(sig, s)
                };
                for pk in &candidates {
                    if visible_pk_paths.contains(pk) || forced_paths.contains(pk) {
                        continue;
                    }
                    let Some((sort, _)) = sig.fields.get(pk) else {
                        continue;
                    };
                    let mut avoid = forbidden_by_path.get(pk).cloned().unwrap_or_default();
                    if let Some(cur_val) = lookup_nested_path(&term_logged, pk).cloned() {
                        avoid.push(cur_val);
                    }
                    if let Some(ctx_val) = lookup_nested_path(&cedar.request_context, pk).cloned() {
                        avoid.push(ctx_val);
                    }
                    if let Some(pins) = sig.side_pins.get(s) {
                        for pin in pins {
                            if pin.field_path() == pk.as_slice()
                                && let Some(mv) = resolve_mirrored_pin_value(pin, cedar)
                            {
                                avoid.push(mv);
                            }
                        }
                    }
                    if let Some(foreign) = pick_distinct_value(sort, &avoid, universe, vs) {
                        insert_nested_path(&mut logged, pk, foreign);
                        if config.mirror != MirrorMode::Unchecked
                            && (config.engine_mode == EngineMode::Global || side_pks.is_empty())
                        {
                            let pinned_on_visible = (0..num_streams).any(|vs_idx| {
                                (step.vis_mask & (1u8 << vs_idx)) != 0
                                    && sig.side_pins.get(vs_idx).is_some_and(|vpins| {
                                        vpins.iter().any(|vp| vp.field_path() == pk.as_slice())
                                    })
                            });
                            if !pinned_on_visible {
                                broken_mirror_paths.insert(pk.clone());
                            }
                        }
                        break;
                    }
                }
            }
        }

        // 确保未出现的假谓词原子被实际证伪，然后补齐必填字段并二次检查。
        falsify_false_predicates(
            letter,
            compiled,
            sig,
            cedar,
            &forced_paths,
            &visible_pk_paths,
            &forbidden_by_path,
            universe,
            vs,
            &mut logged,
        );
        fill_missing_required_logged(&mut logged, sig, vs);
        falsify_false_predicates(
            letter,
            compiled,
            sig,
            cedar,
            &forced_paths,
            &visible_pk_paths,
            &forbidden_by_path,
            universe,
            vs,
            &mut logged,
        );

        // 在 Strict/Current 模式下为历史事件补全缺失的 pin 字段（保留不可见侧刻意省略或异化的 pin）。
        if config.mirror != MirrorMode::Unchecked {
            for (s, pins) in sig.side_pins.iter().enumerate() {
                let side_visible = (step.vis_mask & (1u8 << s)) != 0;
                for pin in pins {
                    let ppath = pin.field_path();
                    if lookup_nested_path(&logged, ppath).is_some() {
                        continue;
                    }
                    if !side_visible && broken_absent_paths.contains(ppath) {
                        continue;
                    }
                    if let Some((sort, _)) = sig.fields.get(ppath) {
                        let mut avoid = forbidden_by_path.get(ppath).cloned().unwrap_or_default();
                        let cur_opt = resolve_mirrored_pin_value(pin, cedar);
                        if side_visible
                            && let Some(ref cur_val) = cur_opt
                            && !avoid.iter().any(|a| a.dom_eq(cur_val))
                        {
                            insert_nested_path(&mut logged, ppath, cur_val.clone());
                        } else {
                            if !side_visible && let Some(cur_val) = cur_opt {
                                avoid.push(cur_val);
                            }
                            if let Some(v) = pick_distinct_value(sort, &avoid, universe, vs) {
                                insert_nested_path(&mut logged, ppath, v);
                                if !side_visible
                                    && (config.engine_mode == EngineMode::Global
                                        || universe
                                            .side_partition_keys
                                            .get(s)
                                            .is_none_or(Vec::is_empty))
                                {
                                    let pinned_on_visible = (0..num_streams).any(|vs_idx| {
                                        (step.vis_mask & (1u8 << vs_idx)) != 0
                                            && sig.side_pins.get(vs_idx).is_some_and(|vpins| {
                                                vpins.iter().any(|vp| vp.field_path() == ppath)
                                            })
                                    });
                                    if !pinned_on_visible {
                                        broken_mirror_paths.insert(ppath.to_vec());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        let cp_path = vec!["callerPrincipal".to_string()];
        let cr_path = vec!["callerResource".to_string()];
        let cp_absent = broken_absent_paths.contains(&cp_path);
        let cr_absent = broken_absent_paths.contains(&cr_path);
        if config.mirror != MirrorMode::Unchecked {
            for (field_name, fpath, scope_root, is_absent) in [
                ("callerPrincipal", &cp_path, "principal", cp_absent),
                ("callerResource", &cr_path, "resource", cr_absent),
            ] {
                if is_absent
                    || logged.contains_key(field_name)
                    || broken_mirror_paths.contains(fpath)
                {
                    continue;
                }
                let visible_needs_default = (0..num_streams).any(|s| {
                    (step.vis_mask & (1u8 << s)) != 0
                        && side_uses_default_scope_mirror(sig, s, field_name)
                });
                if !visible_needs_default {
                    continue;
                }
                let Some(val) = find_logged_scope_pin_entity(
                    sig,
                    &logged,
                    scope_root,
                    Some(&broken_mirror_paths),
                ) else {
                    continue;
                };
                if forbidden_by_path
                    .get(fpath)
                    .is_some_and(|forb| forb.iter().any(|a| a.dom_eq(&val)))
                {
                    continue;
                }
                logged.insert(field_name.to_string(), val);
                let breaks_false_atom = compiled.atoms.iter().enumerate().any(|(atom_id, desc)| {
                    !letter.atom_val(atom_id)
                        && matches!(
                            desc,
                            CompiledAtomDesc::Predicate {
                                sig_id: atom_sig,
                                field_matchers,
                            } if *atom_sig == sig.id
                                && predicate_matches_logged(field_matchers, &logged, cedar)
                        )
                });
                if breaks_false_atom {
                    logged.remove(field_name);
                }
            }
        }

        events.push(assemble_event_with_options(
            step.timestamp,
            sig,
            logged,
            Some(cedar),
            None,
            Some(vs),
            config.mirror,
            false,
            &broken_mirror_paths,
            (cp_absent, cr_absent),
        ));
    }

    Ok(events)
}

fn build_current_logged_base(
    sig: &EventSigInfo,
    cedar: &DecodedCedarState,
    mirror: MirrorMode,
) -> BTreeMap<String, Value> {
    let mut logged = BTreeMap::new();
    if let Some(inp) = cedar.request_context.get("input") {
        logged.insert("input".to_string(), inp.clone());
    }
    if mirror != MirrorMode::Unchecked {
        let mut applied_pins: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut explicit_pin_paths: BTreeSet<Vec<String>> = BTreeSet::new();
        for (s_idx, pins) in sig.side_pins.iter().enumerate() {
            if !sig.side_valid.get(s_idx).copied().unwrap_or(true) {
                continue;
            }
            for pin in pins {
                let fpath = pin.field_path();
                explicit_pin_paths.insert(fpath.to_vec());
                if applied_pins.contains(fpath) {
                    continue;
                }
                if let Some(val) = resolve_mirrored_pin_value(pin, cedar) {
                    insert_nested_path(&mut logged, fpath, val);
                    applied_pins.insert(fpath.to_vec());
                }
            }
        }
        let cp = vec!["callerPrincipal".to_string()];
        if sig.fields.contains_key(&cp)
            && !explicit_pin_paths.contains(&cp)
            && lookup_nested_path(&logged, &cp).is_none()
        {
            insert_nested_path(
                &mut logged,
                &cp,
                Value::Entity {
                    ty: cedar.principal.0.clone(),
                    id: cedar.principal.1.clone(),
                },
            );
        }
        let cr = vec!["callerResource".to_string()];
        if sig.fields.contains_key(&cr)
            && !explicit_pin_paths.contains(&cr)
            && lookup_nested_path(&logged, &cr).is_none()
        {
            insert_nested_path(
                &mut logged,
                &cr,
                Value::Entity {
                    ty: cedar.resource.0.clone(),
                    id: cedar.resource.1.clone(),
                },
            );
        }
    }
    logged
}

fn resolve_mirrored_pin_value(
    pin: &dogwood_language::EventPin,
    cedar: &DecodedCedarState,
) -> Option<Value> {
    match pin.root() {
        EventPinRoot::Scope => resolve_scope_path_from_cedar(cedar, pin.target_path()),
        EventPinRoot::Context => {
            lookup_nested_path(&cedar.request_context, pin.target_path()).cloned()
        }
    }
}

fn resolve_scope_path_from_cedar(cedar: &DecodedCedarState, path: &[String]) -> Option<Value> {
    match path {
        [r] if r == "principal" => Some(Value::Entity {
            ty: cedar.principal.0.clone(),
            id: cedar.principal.1.clone(),
        }),
        [r] if r == "resource" => Some(Value::Entity {
            ty: cedar.resource.0.clone(),
            id: cedar.resource.1.clone(),
        }),
        [r, tail @ ..] if r == "principal" && !tail.is_empty() => {
            lookup_entity_attr_path(cedar, &cedar.principal, tail)
        }
        [r, tail @ ..] if r == "resource" && !tail.is_empty() => {
            lookup_entity_attr_path(cedar, &cedar.resource, tail)
        }
        _ => None,
    }
}

fn scalar_literal_to_value(lit: &ScalarLiteral) -> Value {
    match lit {
        ScalarLiteral::Bool(b) => Value::Bool(*b),
        ScalarLiteral::Int(n) => Value::Int(*n),
        ScalarLiteral::DecimalScaled(scaled) => Value::Decimal(format_scaled_decimal(*scaled)),
        ScalarLiteral::String(s) => Value::String(s.clone()),
        ScalarLiteral::Entity { ty, id } => Value::Entity {
            ty: ty.clone(),
            id: id.clone(),
        },
    }
}

fn matcher_target_value(
    matcher: &CompiledFieldMatcher,
    cedar: &DecodedCedarState,
) -> Option<Value> {
    match matcher {
        CompiledFieldMatcher::Present => None,
        CompiledFieldMatcher::EqLiteral(lit) => Some(scalar_literal_to_value(lit)),
        CompiledFieldMatcher::EqParam(FixedParamRef::Context(p)) => {
            lookup_nested_path(&cedar.request_context, p).cloned()
        }
        CompiledFieldMatcher::EqParam(FixedParamRef::Scope(p)) => {
            resolve_scope_path_from_cedar(cedar, p)
        }
    }
}

fn predicate_matches_logged(
    field_matchers: &BTreeMap<Vec<String>, CompiledFieldMatcher>,
    logged: &BTreeMap<String, Value>,
    cedar: &DecodedCedarState,
) -> bool {
    field_matchers.iter().all(|(path, matcher)| {
        let Some(actual) = lookup_nested_path(logged, path) else {
            return false;
        };
        match matcher {
            CompiledFieldMatcher::Present => true,
            _ => matcher_target_value(matcher, cedar).is_some_and(|exp| actual.dom_eq(&exp)),
        }
    })
}

fn key_choice_value(
    choice: usize,
    sort: &TemporalSort,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
) -> Value {
    match sort {
        TemporalSort::Bool => Value::Bool((choice & 1) == 1),
        TemporalSort::Int => Value::Int(i64::try_from(choice).unwrap_or(i64::MAX)),
        TemporalSort::Decimal => {
            let scaled = i64::try_from(choice).unwrap_or(0).saturating_mul(10_000);
            Value::Decimal(format_scaled_decimal(scaled))
        }
        TemporalSort::String => Value::String(format!("__dw_cm_k{choice}")),
        TemporalSort::Entity { allowed_types } => {
            let mut remaining = choice;
            for ty in allowed_types {
                if let Some(members) = universe.enum_entities.get(ty) {
                    if remaining < members.len() {
                        return Value::Entity {
                            ty: ty.clone(),
                            id: members[remaining].clone(),
                        };
                    }
                    remaining -= members.len();
                } else {
                    let id = if remaining == 0 {
                        default_eid_for_entity(ty, vs)
                    } else {
                        format!("__dw_cm_k{remaining}")
                    };
                    return Value::Entity { ty: ty.clone(), id };
                }
            }
            let ty = allowed_types
                .first()
                .cloned()
                .unwrap_or_else(|| "Entity".to_string());
            if let Some(members) = universe.enum_entities.get(&ty)
                && !members.is_empty()
            {
                let id = members[choice % members.len()].clone();
                Value::Entity { ty, id }
            } else {
                let id = if choice == 0 {
                    default_eid_for_entity(&ty, vs)
                } else {
                    format!("__dw_cm_k{choice}")
                };
                Value::Entity { ty, id }
            }
        }
    }
}

fn collect_forbidden_by_path(
    letter: &MonitorLetter,
    compiled: &CompiledClockMonitor,
    sig: &EventSigInfo,
    cedar: &DecodedCedarState,
) -> BTreeMap<Vec<String>, Vec<Value>> {
    let mut forbidden_by_path: BTreeMap<Vec<String>, Vec<Value>> = BTreeMap::new();
    for (atom_id, desc) in compiled.atoms.iter().enumerate() {
        if letter.atom_val(atom_id) {
            continue;
        }
        if let CompiledAtomDesc::Predicate {
            sig_id: atom_sig,
            field_matchers,
        } = desc
            && *atom_sig == sig.id
        {
            for (path, matcher) in field_matchers {
                if let Some(val) = matcher_target_value(matcher, cedar) {
                    forbidden_by_path.entry(path.clone()).or_default().push(val);
                }
            }
        }
    }
    forbidden_by_path
}

#[allow(clippy::too_many_arguments)]
fn resolve_lru_key_value(
    sig_id: usize,
    path: &[String],
    choice: usize,
    sort: &TemporalSort,
    forbidden_by_path: &BTreeMap<Vec<String>, Vec<Value>>,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    lru_assigned: &mut LruAssignedMap,
) -> Value {
    let key_map = lru_assigned.entry((sig_id, path.to_vec())).or_default();
    if let Some(existing) = key_map.get(&choice) {
        return existing.clone();
    }
    let used: Vec<Value> = key_map.values().cloned().collect();
    let mut avoid = used.clone();
    if let Some(forbidden) = forbidden_by_path.get(path) {
        for fv in forbidden {
            if !avoid.iter().any(|a| a.dom_eq(fv)) {
                avoid.push(fv.clone());
            }
        }
    }
    let base = key_choice_value(choice, sort, universe, vs);
    let chosen = if !avoid.iter().any(|u| u.dom_eq(&base)) {
        base
    } else {
        pick_distinct_value(sort, &avoid, universe, vs).unwrap_or_else(|| {
            if !used.iter().any(|u| u.dom_eq(&base)) {
                base
            } else {
                pick_distinct_value(sort, &used, universe, vs).unwrap_or(base)
            }
        })
    };
    key_map.insert(choice, chosen.clone());
    chosen
}

#[allow(clippy::too_many_arguments)]
fn apply_positive_letter_fields(
    letter: &MonitorLetter,
    key_choice: Option<usize>,
    compiled: &CompiledClockMonitor,
    hints: &MonitorLeafHints,
    sig: &EventSigInfo,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    forbidden_by_path: &BTreeMap<Vec<String>, Vec<Value>>,
    lru_assigned: &mut LruAssignedMap,
    logged: &mut BTreeMap<String, Value>,
    overwrite_existing: bool,
) -> Result<BTreeSet<Vec<String>>> {
    let mut forced = BTreeSet::new();
    let mut used_key_choice = false;
    if let Some(kc) = key_choice
        && let Some(kpaths) = hints.lru_key_paths.get(&sig.id)
    {
        for kpath in kpaths {
            let Some((sort, _)) = sig.fields.get(kpath) else {
                continue;
            };
            forced.insert(kpath.clone());
            if !overwrite_existing
                && let Some(existing) = lookup_nested_path(logged, kpath).cloned()
            {
                lru_assigned
                    .entry((sig.id, kpath.clone()))
                    .or_default()
                    .entry(kc)
                    .or_insert(existing);
                used_key_choice = true;
                continue;
            }
            let val = resolve_lru_key_value(
                sig.id,
                kpath,
                kc,
                sort,
                forbidden_by_path,
                universe,
                vs,
                lru_assigned,
            );
            insert_nested_path(logged, kpath, val);
            used_key_choice = true;
        }
    }
    let mut weight_groups: BTreeMap<Vec<String>, FieldWeightGroup> = BTreeMap::new();
    let mut seen_weight_atoms: BTreeSet<usize> = BTreeSet::new();
    for (atom_id, desc) in compiled.atoms.iter().enumerate() {
        let want = letter.atom_val(atom_id);
        match desc {
            CompiledAtomDesc::Predicate {
                sig_id: atom_sig,
                field_matchers,
            } if *atom_sig == sig.id && want => {
                for (path, matcher) in field_matchers {
                    let already_filled_lru =
                        forced.contains(path) && lookup_nested_path(logged, path).is_some();
                    forced.insert(path.clone());
                    if already_filled_lru && matches!(matcher, CompiledFieldMatcher::Present) {
                        continue;
                    }
                    if !overwrite_existing && lookup_nested_path(logged, path).is_some() {
                        continue;
                    }
                    match matcher {
                        CompiledFieldMatcher::EqLiteral(_) | CompiledFieldMatcher::EqParam(_) => {
                            if let Some(val) = matcher_target_value(matcher, cedar) {
                                insert_nested_path(logged, path, val);
                            }
                        }
                        CompiledFieldMatcher::Present => {
                            if let Some((sort, _)) = sig.fields.get(path) {
                                let val = if let Some(kc) = key_choice
                                    && !used_key_choice
                                {
                                    used_key_choice = true;
                                    resolve_lru_key_value(
                                        sig.id,
                                        path,
                                        kc,
                                        sort,
                                        forbidden_by_path,
                                        universe,
                                        vs,
                                        lru_assigned,
                                    )
                                } else {
                                    let def_v = default_value_for_sort(sort, vs);
                                    if let Some(forbidden) = forbidden_by_path.get(path)
                                        && forbidden.iter().any(|f| f.dom_eq(&def_v))
                                    {
                                        pick_distinct_value(sort, forbidden, universe, vs)
                                            .unwrap_or(def_v)
                                    } else {
                                        def_v
                                    }
                                };
                                insert_nested_path(logged, path, val);
                            }
                        }
                    }
                }
            }
            CompiledAtomDesc::WeightFilter {
                weight_atom_id,
                sig_id: atom_sig,
                field_path,
            } if *atom_sig == sig.id => {
                seen_weight_atoms.insert(*weight_atom_id);
                let group = weight_groups.entry(field_path.clone()).or_default();
                if want {
                    let k_slots = max_slots_for_weight_atom(compiled, *weight_atom_id);
                    group.active.push((
                        *weight_atom_id,
                        letter.weight_val(*weight_atom_id),
                        k_slots,
                    ));
                } else {
                    group.inactive.push(*weight_atom_id);
                }
            }
            _ => {}
        }
    }
    for (wid, wdesc) in compiled.weight_atoms.iter().enumerate() {
        if wdesc.sig_id != sig.id
            || seen_weight_atoms.contains(&wid)
            || forced.contains(&wdesc.field_path)
        {
            continue;
        }
        let w = letter.weight_val(wid);
        if w > 0 {
            let k_slots = max_slots_for_weight_atom(compiled, wid);
            weight_groups
                .entry(wdesc.field_path.clone())
                .or_default()
                .active
                .push((wid, w, k_slots));
        }
    }
    for (field_path, group) in weight_groups {
        forced.insert(field_path.clone());
        if !overwrite_existing && lookup_nested_path(logged, &field_path).is_some() {
            continue;
        }
        if !group.active.is_empty() {
            let active_specs: Vec<ActiveWeightSpec<'_>> = group
                .active
                .iter()
                .map(|&(wid, tw, ks)| {
                    let cs = hints
                        .sum_weight_constraints
                        .get(&wid)
                        .map(Vec::as_slice)
                        .unwrap_or(&[]);
                    (tw, ks, cs)
                })
                .collect();
            let inactive_cs: Vec<&[(ThresholdOp, i64)]> = group
                .inactive
                .iter()
                .filter_map(|wid| {
                    hints
                        .sum_weight_constraints
                        .get(wid)
                        .map(Vec::as_slice)
                        .filter(|cs| !cs.is_empty())
                })
                .collect();
            let w = pick_joint_satisfying_weight(&active_specs, &inactive_cs).ok_or_else(|| {
                Error::Serialization(format!(
                    "无法为时钟监视器求和字段 `{}` 构造满足约束的非负整数权重",
                    field_path.join(".")
                ))
            })?;
            insert_nested_path(logged, &field_path, Value::Int(w));
        } else {
            let required = sig.fields.get(&field_path).is_some_and(|(_, r)| *r);
            if required {
                let inactive_cs: Vec<&[(ThresholdOp, i64)]> = group
                    .inactive
                    .iter()
                    .map(|wid| {
                        hints
                            .sum_weight_constraints
                            .get(wid)
                            .map(Vec::as_slice)
                            .unwrap_or(&[])
                    })
                    .collect();
                let w = pick_joint_failing_weight(&inactive_cs).ok_or_else(|| {
                    Error::Serialization(format!(
                        "无法为时钟监视器求和字段 `{}` 构造违背过滤约束的整数权重",
                        field_path.join(".")
                    ))
                })?;
                insert_nested_path(logged, &field_path, Value::Int(w));
            } else {
                remove_nested_path(logged, &field_path);
            }
        }
    }
    Ok(forced)
}

#[allow(clippy::too_many_arguments)]
fn falsify_false_predicates(
    letter: &MonitorLetter,
    compiled: &CompiledClockMonitor,
    sig: &EventSigInfo,
    cedar: &DecodedCedarState,
    forced_paths: &BTreeSet<Vec<String>>,
    visible_pk_paths: &BTreeSet<Vec<String>>,
    forbidden_by_path: &BTreeMap<Vec<String>, Vec<Value>>,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    logged: &mut BTreeMap<String, Value>,
) {
    for (atom_id, desc) in compiled.atoms.iter().enumerate() {
        if letter.atom_val(atom_id) {
            continue;
        }
        let CompiledAtomDesc::Predicate {
            sig_id: atom_sig,
            field_matchers,
        } = desc
        else {
            continue;
        };
        if *atom_sig != sig.id || !predicate_matches_logged(field_matchers, logged, cedar) {
            continue;
        }
        for (path, matcher) in field_matchers {
            if forced_paths.contains(path) || visible_pk_paths.contains(path) {
                continue;
            }
            let Some((sort, required)) = sig.fields.get(path) else {
                continue;
            };
            if matches!(matcher, CompiledFieldMatcher::Present) {
                if !*required {
                    remove_nested_path(logged, path);
                    break;
                }
                continue;
            }
            let mut avoid = forbidden_by_path.get(path).cloned().unwrap_or_default();
            if let Some(target) = matcher_target_value(matcher, cedar)
                && !avoid.iter().any(|a| a.dom_eq(&target))
            {
                avoid.push(target);
            }
            if let Some(alt) = pick_distinct_value(sort, &avoid, universe, vs) {
                insert_nested_path(logged, path, alt);
                break;
            }
            if !*required {
                remove_nested_path(logged, path);
                break;
            }
        }
    }
}

fn pick_background_sig_id(universe: &EventUniverse, fallback_sig_id: usize) -> usize {
    for sig in &universe.signatures {
        if !sig.side_valid.is_empty() && sig.side_valid.iter().all(|&v| !v) {
            return sig.id;
        }
    }
    for sig in &universe.signatures {
        let has_pk = universe
            .side_partition_keys
            .iter()
            .flatten()
            .any(|pk| sig.fields.contains_key(pk));
        if has_pk || sig.side_pins.iter().any(|pins| !pins.is_empty()) {
            return sig.id;
        }
    }
    fallback_sig_id
}

fn collect_partition_or_pin_paths(
    sig: &EventSigInfo,
    universe: &EventUniverse,
    num_streams: usize,
) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    for s in 0..num_streams {
        if let Some(pks) = universe.side_partition_keys.get(s) {
            for pk in pks {
                if sig.fields.contains_key(pk) && !out.contains(pk) {
                    out.push(pk.clone());
                }
            }
        }
    }
    for s in 0..num_streams {
        for p in collect_side_pin_paths(sig, s) {
            if !out.contains(&p) {
                out.push(p);
            }
        }
    }
    out
}

fn collect_side_pin_paths(sig: &EventSigInfo, side: usize) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    if let Some(pins) = sig.side_pins.get(side) {
        for pin in pins {
            let p = pin.field_path().to_vec();
            if sig.fields.contains_key(&p) && !out.contains(&p) {
                out.push(p);
            }
        }
    }
    for implicit in ["callerPrincipal", "callerResource"] {
        let p = vec![implicit.to_string()];
        if sig.fields.contains_key(&p) && !out.contains(&p) {
            out.push(p);
        }
    }
    out
}

fn default_value_for_sort(sort: &TemporalSort, vs: &ValidatorSchema) -> Value {
    match sort {
        TemporalSort::Bool => Value::Bool(false),
        TemporalSort::Int => Value::Int(0),
        TemporalSort::Decimal => Value::Decimal("0.0".into()),
        TemporalSort::String => Value::String(String::new()),
        TemporalSort::Entity { allowed_types } => {
            let ty = allowed_types
                .first()
                .cloned()
                .unwrap_or_else(|| "Entity".to_string());
            let id = default_eid_for_entity(&ty, vs);
            Value::Entity { ty, id }
        }
    }
}

fn pick_distinct_value(
    sort: &TemporalSort,
    avoid: &[Value],
    universe: &EventUniverse,
    vs: &ValidatorSchema,
) -> Option<Value> {
    let is_avoided = |v: &Value| avoid.iter().any(|a| a.dom_eq(v));
    match sort {
        TemporalSort::Bool => [false, true]
            .into_iter()
            .map(Value::Bool)
            .find(|v| !is_avoided(v)),
        TemporalSort::Int => {
            for n in [1i64, -1, 0, 2, -2, 3, 4, 5, 100, 1000] {
                let v = Value::Int(n);
                if !is_avoided(&v) {
                    return Some(v);
                }
            }
            for step in 0..=avoid.len().saturating_add(4) {
                let n = i64::try_from(step).unwrap_or(0).saturating_add(10_000);
                let v = Value::Int(n);
                if !is_avoided(&v) {
                    return Some(v);
                }
            }
            None
        }
        TemporalSort::Decimal => {
            for step in 0..=avoid.len().saturating_add(4) {
                let scaled = i64::try_from(step)
                    .unwrap_or(0)
                    .saturating_add(1)
                    .saturating_mul(10_000);
                let v = Value::Decimal(format_scaled_decimal(scaled));
                if !is_avoided(&v) {
                    return Some(v);
                }
            }
            None
        }
        TemporalSort::String => {
            for step in 0..=avoid.len().saturating_add(4) {
                let v = Value::String(format!("__dw_foreign_{step}"));
                if !is_avoided(&v) {
                    return Some(v);
                }
            }
            None
        }
        TemporalSort::Entity { allowed_types } => {
            let fallback = ["Entity".to_string()];
            let tys: &[String] = if allowed_types.is_empty() {
                &fallback
            } else {
                allowed_types.as_slice()
            };
            for ty in tys {
                if let Some(members) = universe.enum_entities.get(ty) {
                    if let Some(found) = members
                        .iter()
                        .map(|m| Value::Entity {
                            ty: ty.clone(),
                            id: m.clone(),
                        })
                        .find(|v| !is_avoided(v))
                    {
                        return Some(found);
                    }
                    continue;
                }
                let def_v = Value::Entity {
                    ty: ty.clone(),
                    id: default_eid_for_entity(ty, vs),
                };
                if !is_avoided(&def_v) {
                    return Some(def_v);
                }
                for step in 0..=avoid.len().saturating_add(4) {
                    let v = Value::Entity {
                        ty: ty.clone(),
                        id: format!("__dw_foreign_{step}"),
                    };
                    if !is_avoided(&v) {
                        return Some(v);
                    }
                }
            }
            None
        }
    }
}

fn remove_nested_path(map: &mut BTreeMap<String, Value>, path: &[String]) {
    let Some((head, tail)) = path.split_first() else {
        return;
    };
    if tail.is_empty() {
        map.remove(head);
        return;
    }
    if let Some(Value::Object(sub)) = map.get_mut(head) {
        remove_nested_path(sub, tail);
        if sub.is_empty() {
            map.remove(head);
        }
    }
}

/// 将 Tier-3（或 Tier-0 $K=0$）逐事件模型还原为有序 `Vec<Event>`。
pub(crate) fn materialize_tier3_trace(
    meta: &Tier3EncodedMeta,
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) -> Result<Vec<Event>> {
    materialize_tier3_trace_with_hist_cedar(
        meta,
        extracted,
        cedar,
        &BTreeMap::new(),
        universe,
        vs,
        mirror,
    )
}

/// Like [`materialize_tier3_trace`], supplying optional decoded per-slot historical request states
/// (e.g., from platform-contract or approval Cedar blocks) so historical decision events carry their
/// exact SMT-decoded scope, context, and entity store.
pub(crate) fn materialize_tier3_trace_with_hist_cedar(
    meta: &Tier3EncodedMeta,
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    hist_cedars: &BTreeMap<usize, DecodedCedarState>,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) -> Result<Vec<Event>> {
    let last_idx = meta.slots.len().saturating_sub(1);
    let mut events = Vec::with_capacity(meta.slots.len());
    for (idx, sv) in meta.slots.iter().enumerate() {
        let is_cur = idx == last_idx;
        if !is_cur {
            let active = extracted
                .get(&sv.active_var)
                .map(|s| s.trim() == "true")
                .unwrap_or(false);
            if !active {
                continue;
            }
        }
        let ts = extracted
            .get(&sv.ts_var)
            .and_then(|s| decode_smt_int(s))
            .and_then(|v| i64::try_from(v).ok())
            .unwrap_or(0);
        let hist_cedar = (!is_cur).then(|| hist_cedars.get(&idx)).flatten();
        let ev = build_event_from_slot_with_hist_cedar(
            ts,
            &sv.event_slot,
            extracted,
            Some(cedar),
            hist_cedar,
            universe,
            vs,
            mirror,
            is_cur,
        )?;
        events.push(ev);
    }
    Ok(events)
}

/// Materializes a Tier-3 trace while keeping each active historical decision slot's decoded
/// entity store strictly isolated from the terminal `cedar.entities` store (matching native
/// per-event `decide_at` `build_entities` semantics and avoiding cross-slot ancestor cycles).
#[allow(clippy::too_many_arguments)]
pub(crate) fn materialize_tier3_trace_with_isolated_hist_entities(
    meta: &Tier3EncodedMeta,
    extracted: &BTreeMap<String, String>,
    cedar: &DecodedCedarState,
    hist_cedars: &BTreeMap<usize, DecodedCedarState>,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) -> Result<Vec<Event>> {
    materialize_tier3_trace_with_hist_cedar(
        meta,
        extracted,
        cedar,
        hist_cedars,
        universe,
        vs,
        mirror,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_event_from_slot(
    ts: i64,
    slot: &SymEventSlot,
    extracted: &BTreeMap<String, String>,
    cedar: Option<&DecodedCedarState>,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
    is_current: bool,
) -> Result<Event> {
    build_event_from_slot_with_hist_cedar(
        ts, slot, extracted, cedar, None, universe, vs, mirror, is_current,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_event_from_slot_with_hist_cedar(
    ts: i64,
    slot: &SymEventSlot,
    extracted: &BTreeMap<String, String>,
    cedar: Option<&DecodedCedarState>,
    hist_cedar: Option<&DecodedCedarState>,
    universe: &EventUniverse,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
    is_current: bool,
) -> Result<Event> {
    let sig_id = match slot.fixed_sig {
        Some(id) => id,
        None => extracted
            .get(&slot.sig_var)
            .and_then(|s| decode_smt_int(s))
            .map(|v| v.max(0) as usize)
            .unwrap_or(0),
    };
    let sig = universe
        .signatures
        .get(sig_id)
        .ok_or_else(|| Error::Serialization(format!("无效事件签名编号 {sig_id}")))?;

    let mut logged: BTreeMap<String, Value> = BTreeMap::new();
    for (path, fv) in &slot.fields {
        let pres = extracted
            .get(&fv.pres_var)
            .map(|s| s.trim() == "true")
            .unwrap_or(false);
        if !pres {
            continue;
        }
        let val =
            decode_tracked_field_value(&fv.sort, &fv.val_var, fv.ty_var.as_deref(), extracted);
        insert_nested_path(&mut logged, path, val);
    }
    let cp_path = vec!["callerPrincipal".to_string()];
    let cr_path = vec!["callerResource".to_string()];
    let cp_explicitly_absent = slot.fields.get(&cp_path).is_some_and(|fv| {
        fv.pres_var == "false"
            || extracted
                .get(&fv.pres_var)
                .is_some_and(|s| s.trim() == "false")
    });
    let cr_explicitly_absent = slot.fields.get(&cr_path).is_some_and(|fv| {
        fv.pres_var == "false"
            || extracted
                .get(&fv.pres_var)
                .is_some_and(|s| s.trim() == "false")
    });
    // 当前决策步先从未被 tracked_fields 覆盖的 request_context 复制缺失的 required 输入字段，保持与上下文一致。
    if is_current && let Some(c) = cedar {
        for (path, (_, required)) in &sig.fields {
            if *required
                && lookup_nested_path(&logged, path).is_none()
                && let Some(ctx_val) = lookup_nested_path(&c.request_context, path)
            {
                insert_nested_path(&mut logged, path, ctx_val.clone());
            }
        }
    }
    fill_missing_required_logged(&mut logged, sig, vs);
    let scope_cedar = if is_current { cedar } else { hist_cedar };
    backfill_untracked_caller_field(
        &mut logged,
        slot,
        sig,
        "callerPrincipal",
        "principal",
        scope_cedar,
        vs,
        mirror,
    );
    backfill_untracked_caller_field(
        &mut logged,
        slot,
        sig,
        "callerResource",
        "resource",
        scope_cedar,
        vs,
        mirror,
    );
    Ok(assemble_event_with_options(
        ts,
        sig,
        logged,
        cedar,
        hist_cedar,
        Some(vs),
        mirror,
        is_current,
        &BTreeSet::new(),
        (cp_explicitly_absent, cr_explicitly_absent),
    ))
}

fn decode_tracked_field_value(
    sort: &TemporalSort,
    val_var: &str,
    ty_var: Option<&str>,
    extracted: &BTreeMap<String, String>,
) -> Value {
    let raw = extracted.get(val_var).map(String::as_str).unwrap_or("");
    match sort {
        TemporalSort::Bool => Value::Bool(raw.trim() == "true"),
        TemporalSort::Int => Value::Int(
            decode_smt_int(raw)
                .and_then(|v| i64::try_from(v).ok())
                .unwrap_or(0),
        ),
        TemporalSort::Decimal => {
            let scaled = decode_smt_int(raw)
                .and_then(|v| i64::try_from(v).ok())
                .unwrap_or(0);
            Value::Decimal(format_scaled_decimal(scaled))
        }
        TemporalSort::String => parse_single_sexpr(raw)
            .ok()
            .and_then(|sx| match sx {
                SExpr::StringLit(s) => Some(Value::String(s)),
                _ => None,
            })
            .unwrap_or_else(|| Value::String(String::new())),
        TemporalSort::Entity { allowed_types } => {
            let ty = ty_var
                .and_then(|tv| extracted.get(tv))
                .and_then(|s| parse_single_sexpr(s).ok())
                .and_then(|sx| match sx {
                    SExpr::StringLit(s) => Some(s),
                    _ => None,
                })
                .filter(|s| !s.is_empty())
                .or_else(|| allowed_types.first().cloned())
                .unwrap_or_else(|| "Entity".to_string());
            let id = parse_single_sexpr(raw)
                .ok()
                .and_then(|sx| match sx {
                    SExpr::StringLit(s) => Some(s),
                    _ => None,
                })
                .unwrap_or_default();
            Value::Entity { ty, id }
        }
    }
}

fn fill_missing_required_logged(
    logged: &mut BTreeMap<String, Value>,
    sig: &EventSigInfo,
    vs: &ValidatorSchema,
) {
    for (path, (sort, required)) in &sig.fields {
        if !*required || lookup_nested_path(logged, path).is_some() {
            continue;
        }
        let default_v = if let Some(vty) =
            lookup_action_context_valtype(vs, &sig.namespace, &sig.action, path)
        {
            default_value_for_valtype(vty, vs)
        } else {
            match sort {
                TemporalSort::Bool => Value::Bool(false),
                TemporalSort::Int => Value::Int(0),
                TemporalSort::Decimal => Value::Decimal("0.0".into()),
                TemporalSort::String => Value::String(String::new()),
                TemporalSort::Entity { allowed_types } => {
                    let ty = allowed_types
                        .first()
                        .cloned()
                        .unwrap_or_else(|| "Entity".into());
                    let id = default_eid_for_entity(&ty, vs);
                    Value::Entity { ty, id }
                }
            }
        };
        insert_nested_path(logged, path, default_v);
    }
}

pub(crate) fn is_hoisted_context_attr(name: &str) -> bool {
    name == "providers"
        || name.rsplit_once("__temporal_").is_some_and(|(_, suffix)| {
            !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
        })
}

fn is_valid_enum_entity(ety: &str, id: &str, vs: &ValidatorSchema) -> bool {
    if let Some(ve) = vs.entity_types().find(|e| e.name().to_string() == ety)
        && let ValidatorEntityTypeKind::Enum(choices) = &ve.kind
    {
        return choices.iter().any(|c| AsRef::<str>::as_ref(c) == id);
    }
    true
}

fn value_matches_valtype(val: &Value, ty: &ValType, vs: &ValidatorSchema) -> bool {
    match ty {
        ValType::Bool(_) => matches!(val, Value::Bool(_)),
        ValType::Long => matches!(val, Value::Int(_)),
        ValType::String => matches!(val, Value::String(_)),
        ValType::Set {
            element_type: Some(elem),
        } => matches!(
            val,
            Value::Array(items) if items.iter().all(|it| !it.is_null() && value_matches_valtype(it, elem.as_ref(), vs))
        ),
        ValType::Set { element_type: None } => matches!(val, Value::Array(_)),
        ValType::Entity(EntityKind::Entity(lub)) => matches!(
            val,
            Value::Entity { ty: ety, id }
                if lub.get_single_entity().is_none_or(|e| e.to_string() == *ety)
                    && is_valid_enum_entity(ety, id, vs)
        ),
        ValType::Entity(EntityKind::AnyEntity) => matches!(val, Value::Entity { .. }),
        ValType::Record {
            attrs,
            open_attributes,
        } => {
            let Value::Object(map) = val else {
                return false;
            };
            let is_open = *open_attributes == OpenTag::OpenAttributes;
            let entries_ok = map.iter().all(|(k, v)| {
                !v.is_null()
                    && match attrs.get_attr(k) {
                        Some(a) => value_matches_valtype(v, a.attr_type.as_ref(), vs),
                        None => is_open,
                    }
            });
            let required_ok = attrs.iter().all(|(k, a)| {
                !a.is_required() || map.get(k.as_str()).is_some_and(|v| !v.is_null())
            });
            entries_ok && required_ok
        }
        ValType::ExtensionType { name } => match name.basename().as_ref() {
            "decimal" => match val {
                Value::Decimal(text) => cedar_policy::Context::from_pairs([(
                    "value".to_string(),
                    cedar_policy::RestrictedExpression::new_decimal(text.as_str()),
                )])
                .is_ok(),
                _ => false,
            },
            ext @ ("ipaddr" | "datetime" | "duration") => {
                let expected_fn = match ext {
                    "ipaddr" => "ip",
                    "datetime" => "datetime",
                    "duration" => "duration",
                    _ => return false,
                };
                let Value::Object(outer) = val else {
                    return false;
                };
                if outer.len() != 1 {
                    return false;
                }
                let Some(Value::Object(inner)) = outer.get("__extn") else {
                    return false;
                };
                if inner.len() != 2 {
                    return false;
                }
                match (inner.get("fn"), inner.get("arg")) {
                    (Some(Value::String(func)), Some(Value::String(arg)))
                        if func == expected_fn =>
                    {
                        let expr = match expected_fn {
                            "ip" => cedar_policy::RestrictedExpression::new_ip(arg.as_str()),
                            "datetime" => {
                                cedar_policy::RestrictedExpression::new_datetime(arg.as_str())
                            }
                            "duration" => {
                                cedar_policy::RestrictedExpression::new_duration(arg.as_str())
                            }
                            _ => return false,
                        };
                        cedar_policy::Context::from_pairs([("value".to_string(), expr)]).is_ok()
                    }
                    _ => false,
                }
            }
            _ => false,
        },
        _ => false,
    }
}

fn merge_context_defaults_untyped(
    target: &mut BTreeMap<String, Value>,
    source: &BTreeMap<String, Value>,
    prefix: &mut Vec<String>,
    skip_paths: &BTreeSet<Vec<String>>,
) {
    for (k, v) in source {
        if v.is_null() {
            continue;
        }
        prefix.push(k.clone());
        if !skip_paths.contains(prefix) {
            match (target.get_mut(k), v) {
                (Some(Value::Object(dst_sub)), Value::Object(src_sub)) => {
                    merge_context_defaults_untyped(dst_sub, src_sub, prefix, skip_paths);
                }
                (Some(_), _) => {}
                (None, Value::Object(src_sub)) => {
                    let mut dst_sub = BTreeMap::new();
                    merge_context_defaults_untyped(&mut dst_sub, src_sub, prefix, skip_paths);
                    target.insert(k.clone(), Value::Object(dst_sub));
                }
                (None, leaf) => {
                    target.insert(k.clone(), leaf.clone());
                }
            }
        }
        prefix.pop();
    }
}

fn merge_logged_record_into_ctx(
    target: &mut BTreeMap<String, Value>,
    source: &BTreeMap<String, Value>,
    attrs: &Attributes,
    vs: &ValidatorSchema,
    prefix: &mut Vec<String>,
    skip_paths: &BTreeSet<Vec<String>>,
) {
    for (k, v) in source {
        if v.is_null() {
            continue;
        }
        let Some(attr) = attrs.get_attr(k) else {
            continue;
        };
        prefix.push(k.clone());
        if !skip_paths.contains(prefix) {
            match (target.get_mut(k), v, attr.attr_type.as_ref()) {
                (
                    Some(Value::Object(dst_sub)),
                    Value::Object(src_sub),
                    ValType::Record {
                        attrs: sub_attrs, ..
                    },
                ) => {
                    merge_logged_record_into_ctx(
                        dst_sub, src_sub, sub_attrs, vs, prefix, skip_paths,
                    );
                }
                (Some(_), _, _) => {}
                (
                    None,
                    Value::Object(src_sub),
                    ValType::Record {
                        attrs: sub_attrs, ..
                    },
                ) => {
                    let mut dst_sub = BTreeMap::new();
                    merge_logged_record_into_ctx(
                        &mut dst_sub,
                        src_sub,
                        sub_attrs,
                        vs,
                        prefix,
                        skip_paths,
                    );
                    target.insert(k.clone(), Value::Object(dst_sub));
                }
                (None, leaf, ty) if value_matches_valtype(leaf, ty, vs) => {
                    target.insert(k.clone(), leaf.clone());
                }
                (None, _, _) => {}
            }
        }
        prefix.pop();
    }
}

fn backfill_required_record_attrs(
    target: &mut BTreeMap<String, Value>,
    attrs: &Attributes,
    vs: &ValidatorSchema,
    prefix: &mut Vec<String>,
    skip_paths: &BTreeSet<Vec<String>>,
    skip_hoisted_top: bool,
) {
    for (k, attr) in attrs.iter() {
        let key_str = k.as_str();
        if skip_hoisted_top && is_hoisted_context_attr(key_str) {
            continue;
        }
        prefix.push(key_str.to_string());
        if !skip_paths.contains(prefix) {
            if let Some(existing) = target.get_mut(key_str) {
                if let (
                    Value::Object(sub_map),
                    ValType::Record {
                        attrs: sub_attrs, ..
                    },
                ) = (existing, attr.attr_type.as_ref())
                {
                    backfill_required_record_attrs(
                        sub_map, sub_attrs, vs, prefix, skip_paths, false,
                    );
                }
            } else if attr.is_required() {
                if let ValType::Record {
                    attrs: sub_attrs, ..
                } = attr.attr_type.as_ref()
                {
                    let mut sub_map = BTreeMap::new();
                    backfill_required_record_attrs(
                        &mut sub_map,
                        sub_attrs,
                        vs,
                        prefix,
                        skip_paths,
                        false,
                    );
                    target.insert(key_str.to_string(), Value::Object(sub_map));
                } else {
                    target.insert(
                        key_str.to_string(),
                        default_value_for_valtype(&attr.attr_type, vs),
                    );
                }
            }
        }
        prefix.pop();
    }
}

fn sig_field_uses_default_scope_mirror(sig: &EventSigInfo, field_name: &str) -> bool {
    (0..sig.side_valid.len()).any(|s| {
        sig.side_valid[s]
            && !sig.side_pins.get(s).is_some_and(|pins| {
                pins.iter()
                    .any(|p| p.field_path().len() == 1 && p.field_path()[0] == field_name)
            })
    })
}

fn side_uses_default_scope_mirror(sig: &EventSigInfo, side_idx: usize, field_name: &str) -> bool {
    if !sig.side_valid.get(side_idx).copied().unwrap_or(false) {
        return false;
    }
    let path = vec![field_name.to_string()];
    let declared = match sig.side_field_sorts.get(&side_idx) {
        Some(m) => m.contains_key(&path),
        None => sig.fields.contains_key(&path),
    };
    declared
        && !sig.side_pins.get(side_idx).is_some_and(|pins| {
            pins.iter()
                .any(|p| p.field_path().len() == 1 && p.field_path()[0] == field_name)
        })
}

fn find_logged_scope_pin_entity(
    sig: &EventSigInfo,
    logged: &BTreeMap<String, Value>,
    scope_root_name: &str,
    broken_mirror_paths: Option<&BTreeSet<Vec<String>>>,
) -> Option<Value> {
    for pins in &sig.side_pins {
        for pin in pins {
            if broken_mirror_paths.is_some_and(|b| b.contains(pin.field_path())) {
                continue;
            }
            if pin.root() == EventPinRoot::Scope
                && matches!(pin.target_path(), [r] if r == scope_root_name)
                && let Some(val @ Value::Entity { .. }) =
                    lookup_nested_path(logged, pin.field_path())
            {
                return Some(val.clone());
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn backfill_untracked_caller_field(
    logged: &mut BTreeMap<String, Value>,
    slot: &SymEventSlot,
    sig: &EventSigInfo,
    field_name: &str,
    scope_root_name: &str,
    scope_cedar: Option<&DecodedCedarState>,
    vs: &ValidatorSchema,
    mirror: MirrorMode,
) {
    if mirror == MirrorMode::Unchecked || logged.contains_key(field_name) {
        return;
    }
    let path = vec![field_name.to_string()];
    if slot.fields.contains_key(&path) || !sig.fields.contains_key(&path) {
        return;
    }
    let has_explicit_pin = (0..sig.side_valid.len()).any(|s| {
        sig.side_valid[s]
            && sig
                .side_pins
                .get(s)
                .is_some_and(|pins| pins.iter().any(|p| p.field_path() == path.as_slice()))
    });
    if has_explicit_pin {
        if let Some(c) = scope_cedar {
            for (s, pins) in sig.side_pins.iter().enumerate() {
                if !sig.side_valid.get(s).copied().unwrap_or(true) {
                    continue;
                }
                for pin in pins {
                    if pin.field_path() == path.as_slice()
                        && let Some(v) = resolve_mirrored_pin_value(pin, c)
                    {
                        logged.insert(field_name.to_string(), v);
                        return;
                    }
                }
            }
        }
        let pinned_on_all_valid = (0..sig.side_valid.len()).all(|s| {
            !sig.side_valid[s]
                || sig
                    .side_pins
                    .get(s)
                    .is_some_and(|pins| pins.iter().any(|p| p.field_path() == path.as_slice()))
        });
        if pinned_on_all_valid
            && scope_cedar.is_some()
            && let Some((sort, _)) = sig.fields.get(&path)
        {
            logged.insert(field_name.to_string(), default_value_for_sort(sort, vs));
        }
        return;
    }
    if let Some(c) = scope_cedar {
        let (ty, id) = if scope_root_name == "principal" {
            (&c.principal.0, &c.principal.1)
        } else {
            (&c.resource.0, &c.resource.1)
        };
        logged.insert(
            field_name.to_string(),
            Value::Entity {
                ty: ty.clone(),
                id: id.clone(),
            },
        );
    } else if let Some(val) = find_logged_scope_pin_entity(sig, logged, scope_root_name, None) {
        logged.insert(field_name.to_string(), val);
    }
}

#[cfg(test)]
fn assemble_event(
    ts: i64,
    sig: &EventSigInfo,
    logged: BTreeMap<String, Value>,
    cedar: Option<&DecodedCedarState>,
    mirror: MirrorMode,
    is_current: bool,
    broken_mirror_paths: &BTreeSet<Vec<String>>,
) -> Event {
    assemble_event_with_options(
        ts,
        sig,
        logged,
        cedar,
        None,
        None,
        mirror,
        is_current,
        broken_mirror_paths,
        (false, false),
    )
}

#[allow(clippy::too_many_arguments)]
fn assemble_event_with_options(
    ts: i64,
    sig: &EventSigInfo,
    logged: BTreeMap<String, Value>,
    cedar: Option<&DecodedCedarState>,
    hist_cedar: Option<&DecodedCedarState>,
    vs: Option<&ValidatorSchema>,
    mirror: MirrorMode,
    is_current: bool,
    broken_mirror_paths: &BTreeSet<Vec<String>>,
    absent_scope: (bool, bool),
) -> Event {
    let ns_refs: Vec<&str> = sig.namespace.iter().map(String::as_str).collect();
    let mut b = Event::builder_for(&ns_refs, &sig.action, &sig.kind).timestamp(ts);
    let called_principal_for;
    let called_resource_for;

    if is_current && let Some(c) = cedar {
        b = b
            .principal_for(&c.principal.0, &c.principal.1)
            .resource_for(&c.resource.0, &c.resource.1);
        called_principal_for = true;
        called_resource_for = true;
        for (k, v) in &c.request_context {
            b = b.request_context_field(k, v.clone());
        }
        for ((ety, eid), (attrs, parents)) in &c.entities {
            b = b.entity_for(ety, eid, attrs.iter().map(|(k, v)| (k.as_str(), v.clone())));
            if !parents.is_empty() {
                b = b.parents_for(
                    ety,
                    eid,
                    parents.iter().map(|(pt, pi)| (pt.as_str(), pi.as_str())),
                );
            }
        }
    } else {
        let mut set_principal = false;
        let mut set_resource = false;
        let mut hist_ctx: BTreeMap<String, Value> = BTreeMap::new();
        let mut broken_ctx_targets: BTreeSet<Vec<String>> = BTreeSet::new();
        for pins in &sig.side_pins {
            for pin in pins {
                if pin.root() == EventPinRoot::Context
                    && broken_mirror_paths.contains(pin.field_path())
                {
                    broken_ctx_targets.insert(pin.target_path().to_vec());
                }
            }
        }

        if let Some(hc) = hist_cedar {
            b = b
                .principal_for(&hc.principal.0, &hc.principal.1)
                .resource_for(&hc.resource.0, &hc.resource.1);
            set_principal = true;
            set_resource = true;
        }

        if mirror != MirrorMode::Unchecked {
            // 历史事件在 Strict/Current 镜像模式下同步设置对应的 scope 与对称 context pin，
            // 跳过 `broken_mirror_paths` 中刻意破坏镜像的字段，防止将外键值回显到请求侧重新通过校验。
            let cp_broken = broken_mirror_paths
                .iter()
                .any(|p| p.len() == 1 && p[0] == "callerPrincipal");
            let cr_broken = broken_mirror_paths
                .iter()
                .any(|p| p.len() == 1 && p[0] == "callerResource");
            if !set_principal
                && !cp_broken
                && sig_field_uses_default_scope_mirror(sig, "callerPrincipal")
                && let Some(Value::Entity { ty, id }) = logged.get("callerPrincipal")
            {
                b = b.principal_for(ty, id);
                set_principal = true;
            }
            if !set_resource
                && !cr_broken
                && sig_field_uses_default_scope_mirror(sig, "callerResource")
                && let Some(Value::Entity { ty, id }) = logged.get("callerResource")
            {
                b = b.resource_for(ty, id);
                set_resource = true;
            }
            for pins in &sig.side_pins {
                for pin in pins {
                    if broken_mirror_paths.contains(pin.field_path()) {
                        continue;
                    }
                    if let Some(val) = lookup_nested_path(&logged, pin.field_path()) {
                        match pin.root() {
                            EventPinRoot::Scope => match pin.target_path() {
                                [r] if r == "principal" => {
                                    if !set_principal && let Value::Entity { ty, id } = val {
                                        b = b.principal_for(ty, id);
                                        set_principal = true;
                                    }
                                }
                                [r] if r == "resource" => {
                                    if !set_resource && let Value::Entity { ty, id } = val {
                                        b = b.resource_for(ty, id);
                                        set_resource = true;
                                    }
                                }
                                _ => {}
                            },
                            EventPinRoot::Context => {
                                insert_nested_path(&mut hist_ctx, pin.target_path(), val.clone());
                            }
                        }
                    }
                }
            }
            if mirror == MirrorMode::Current
                && let Some(c) = cedar
            {
                if cp_broken
                    && !set_principal
                    && logged.get("callerPrincipal").is_some_and(|v| {
                        !v.dom_eq(&Value::Entity {
                            ty: c.principal.0.clone(),
                            id: c.principal.1.clone(),
                        })
                    })
                {
                    b = b.principal_for(&c.principal.0, &c.principal.1);
                    set_principal = true;
                }
                if cr_broken
                    && !set_resource
                    && logged.get("callerResource").is_some_and(|v| {
                        !v.dom_eq(&Value::Entity {
                            ty: c.resource.0.clone(),
                            id: c.resource.1.clone(),
                        })
                    })
                {
                    b = b.resource_for(&c.resource.0, &c.resource.1);
                    set_resource = true;
                }
                for pins in &sig.side_pins {
                    for pin in pins {
                        if !broken_mirror_paths.contains(pin.field_path()) {
                            continue;
                        }
                        let Some(logged_val) = lookup_nested_path(&logged, pin.field_path()) else {
                            continue;
                        };
                        let Some(cedar_val) = resolve_mirrored_pin_value(pin, c) else {
                            continue;
                        };
                        if logged_val.dom_eq(&cedar_val) {
                            continue;
                        }
                        match pin.root() {
                            EventPinRoot::Scope => match pin.target_path() {
                                [r] if r == "principal" && !set_principal => {
                                    if let Value::Entity { ty, id } = cedar_val {
                                        b = b.principal_for(&ty, &id);
                                        set_principal = true;
                                    }
                                }
                                [r] if r == "resource" && !set_resource => {
                                    if let Value::Entity { ty, id } = cedar_val {
                                        b = b.resource_for(&ty, &id);
                                        set_resource = true;
                                    }
                                }
                                _ => {}
                            },
                            EventPinRoot::Context => {
                                if lookup_nested_path(&hist_ctx, pin.target_path()).is_none() {
                                    insert_nested_path(&mut hist_ctx, pin.target_path(), cedar_val);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Priority for historical `request_context`:
        // 1. Explicit non-broken `EventPinRoot::Context` pins from `logged` (already populated above)
        // 2. Explicit decoded historical `DecodedCedarState` (`hist_cedar`) if captured
        // 3. `logged["input"]` backfill for decision events (when `hist_cedar` is absent)
        // 4. Schema defaults for any remaining required non-hoisted Cedar context attributes
        if let Some(hc) = hist_cedar {
            merge_context_defaults_untyped(
                &mut hist_ctx,
                &hc.request_context,
                &mut Vec::new(),
                &broken_ctx_targets,
            );
        } else if sig.is_decision
            && let Some(logged_input) = logged.get("input")
        {
            let input_key = "input".to_string();
            let input_path = vec![input_key.clone()];
            if !broken_ctx_targets.contains(&input_path) {
                let schema_input_ty = vs
                    .and_then(|s| find_action_context_attrs(s, &sig.namespace, &sig.action))
                    .and_then(|attrs| attrs.get_attr("input"))
                    .map(|a| a.attr_type.as_ref());
                match (logged_input, schema_input_ty, vs) {
                    (
                        Value::Object(inp_map),
                        Some(ValType::Record {
                            attrs: inp_attrs, ..
                        }),
                        Some(schema),
                    ) => {
                        let entry = hist_ctx
                            .entry(input_key)
                            .or_insert_with(|| Value::Object(BTreeMap::new()));
                        if let Value::Object(dst_map) = entry {
                            let mut prefix = input_path;
                            merge_logged_record_into_ctx(
                                dst_map,
                                inp_map,
                                inp_attrs,
                                schema,
                                &mut prefix,
                                &broken_ctx_targets,
                            );
                        }
                    }
                    (Value::Object(inp_map), None, None) => {
                        let entry = hist_ctx
                            .entry(input_key)
                            .or_insert_with(|| Value::Object(BTreeMap::new()));
                        if let Value::Object(dst_map) = entry {
                            let mut prefix = input_path;
                            merge_context_defaults_untyped(
                                dst_map,
                                inp_map,
                                &mut prefix,
                                &broken_ctx_targets,
                            );
                        }
                    }
                    (val, Some(ty), Some(schema))
                        if !hist_ctx.contains_key("input")
                            && !val.is_null()
                            && value_matches_valtype(val, ty, schema) =>
                    {
                        hist_ctx.insert(input_key, val.clone());
                    }
                    _ => {}
                }
            }
        }
        if sig.is_decision
            && let Some(schema) = vs
            && let Some(action_attrs) =
                find_action_context_attrs(schema, &sig.namespace, &sig.action)
        {
            backfill_required_record_attrs(
                &mut hist_ctx,
                action_attrs,
                schema,
                &mut Vec::new(),
                &broken_ctx_targets,
                true,
            );
        }

        for (k, v) in hist_ctx {
            b = b.request_context_field(&k, v);
        }
        if sig.is_decision {
            let entity_store = hist_cedar.or(cedar);
            if let Some(store) = entity_store {
                for ((ety, eid), (attrs, parents)) in &store.entities {
                    b = b.entity_for(ety, eid, attrs.iter().map(|(k, v)| (k.as_str(), v.clone())));
                    if !parents.is_empty() {
                        b = b.parents_for(
                            ety,
                            eid,
                            parents.iter().map(|(pt, pi)| (pt.as_str(), pi.as_str())),
                        );
                    }
                }
            }
        }
        called_principal_for = set_principal;
        called_resource_for = set_resource;
    }

    let strip_cp =
        (called_principal_for || absent_scope.0) && !logged.contains_key("callerPrincipal");
    let strip_cr =
        (called_resource_for || absent_scope.1) && !logged.contains_key("callerResource");

    // 写入精确的 logged 字段（在 principal_for/resource_for 之后执行以兼容 Unchecked 覆盖）。
    for (k, v) in logged {
        b = b.logged_field(&k, v);
    }
    if strip_cp {
        b = b.logged_field("callerPrincipal", Value::Null);
    }
    if strip_cr {
        b = b.logged_field("callerResource", Value::Null);
    }
    let ev = b.build();
    if strip_cp || strip_cr {
        ev.canonical()
    } else {
        ev
    }
}

fn insert_nested_path(map: &mut BTreeMap<String, Value>, path: &[String], val: Value) {
    let Some((head, tail)) = path.split_first() else {
        return;
    };
    if tail.is_empty() {
        map.insert(head.clone(), val);
        return;
    }
    let entry = map
        .entry(head.clone())
        .or_insert_with(|| Value::Object(BTreeMap::new()));
    if let Value::Object(sub) = entry {
        insert_nested_path(sub, tail, val);
    }
}

pub(crate) fn lookup_nested_path<'a>(
    map: &'a BTreeMap<String, Value>,
    path: &[String],
) -> Option<&'a Value> {
    let (head, tail) = path.split_first()?;
    let mut cur = map.get(head)?;
    for seg in tail {
        match cur {
            Value::Object(sub) => cur = sub.get(seg)?,
            _ => return None,
        }
    }
    (!cur.is_null()).then_some(cur)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn segs(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn m1_provider_arg_path_disambiguates_scope_and_preserves_fallback() {
        let p_scope = normalize_provider_arg_path(&segs(&["principal", "org"]));
        let p_ctx = normalize_provider_arg_path(&segs(&["context", "principal", "org"]));
        assert_eq!(p_scope, ProviderArgPath::Principal(segs(&["org"])));
        assert_eq!(
            p_ctx,
            ProviderArgPath::Context {
                nested: segs(&["principal", "org"]),
                fallback_top_key: Some("org".into()),
            }
        );
        assert_ne!(p_scope, p_ctx);

        let r_scope = normalize_provider_arg_path(&segs(&["resource", "owner"]));
        let r_ctx = normalize_provider_arg_path(&segs(&["context", "resource", "owner"]));
        assert_eq!(r_scope, ProviderArgPath::Resource(segs(&["owner"])));
        assert_ne!(r_scope, r_ctx);

        let ctx_only = normalize_provider_arg_path(&segs(&["context", "context"]));
        assert_eq!(
            ctx_only,
            ProviderArgPath::Context {
                nested: Vec::new(),
                fallback_top_key: Some("context".into()),
            }
        );

        let bare = normalize_provider_arg_path(&segs(&["amount"]));
        assert_eq!(
            bare,
            ProviderArgPath::Context {
                nested: segs(&["amount"]),
                fallback_top_key: Some("amount".into()),
            }
        );

        let empty = normalize_provider_arg_path(&[]);
        assert_eq!(
            empty,
            ProviderArgPath::Context {
                nested: Vec::new(),
                fallback_top_key: None,
            }
        );
    }

    #[test]
    fn minor4_decode_datetime_cidr_and_materialize_entity_attr_pin() {
        let idx = CedarScriptIndex::default();
        let decode = |s: &str| decode_sexpr_to_value(&parse_single_sexpr(s).unwrap(), &idx);

        // Datetime: 整秒、毫秒、负偏移与超 4 位年份回退 epoch(0)。
        assert_eq!(
            decode("(Datetime (_ bv1704067200000 64))"),
            Some(Value::extension("datetime", "2024-01-01T00:00:00Z"))
        );
        assert_eq!(
            decode("(Datetime (_ bv1704067200123 64))"),
            Some(Value::extension("datetime", "2024-01-01T00:00:00.123Z"))
        );
        assert_eq!(
            decode("(Datetime (_ bv1709210096000 64))"),
            Some(Value::extension("datetime", "2024-02-29T12:34:56Z"))
        );
        assert_eq!(
            decode("(Datetime (_ bv18446744073709551116 64))"),
            Some(Value::extension("datetime", "1969-12-31T23:59:59.500Z"))
        );
        assert_eq!(
            decode("(Datetime (_ bv9223372036854775807 64))"),
            Some(Value::extension("datetime", "1970-01-01T00:00:00Z"))
        );

        // IPv4 / IPv6: 含 CIDR 前缀、限定构造子、none 与满位主机宽度省略后缀。
        assert_eq!(
            decode("(V4 #x0a000000 ((as some (Option (_ BitVec 5))) #b01000))"),
            Some(Value::extension("ip", "10.0.0.0/8"))
        );
        assert_eq!(
            decode("(V4 #x0a000001 (as none (Option (_ BitVec 5))))"),
            Some(Value::extension("ip", "10.0.0.1"))
        );
        assert_eq!(
            decode("(V4 #x0a000001 (some (_ bv32 6)))"),
            Some(Value::extension("ip", "10.0.0.1"))
        );
        assert_eq!(
            decode("(V6 #x20010db8000000000000000000000000 (some (_ bv32 7)))"),
            Some(Value::extension("ip", "2001:db8::/32"))
        );
        assert_eq!(
            decode("(V6 #x00000000000000000000000000000001 (some (_ bv128 8)))"),
            Some(Value::extension("ip", "::1"))
        );

        // 非对称实体属性 pin（principal.dept、resource.owner、缺失可选属性跳过）。
        let schema_src = r#"
            namespace P4 {
                entity Agent = { dept: String, nick?: String };
                entity Doc = { owner: String };
                action "Read" appliesTo { principal: [Agent], resource: [Doc] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
                pin dept: String = principal.dept,
                pin owner: String = resource.owner,
                pin nick: String = principal.nick,
            }
        "#;
        let pol_src = r#"permit(principal, action == P4::Action::"Read", resource);"#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let env_b = &bundle.envs()[0];
        let universe = EventUniverse::build(&[&bundle], env_b.env());
        let p_key = ("P4::Agent".to_string(), "alice".to_string());
        let r_key = ("P4::Doc".to_string(), "d1".to_string());
        let mut entities = BTreeMap::new();
        entities.insert(
            p_key.clone(),
            (
                BTreeMap::from([("dept".to_string(), Value::String("eng".into()))]),
                Vec::new(),
            ),
        );
        entities.insert(
            r_key.clone(),
            (
                BTreeMap::from([("owner".to_string(), Value::String("sec".into()))]),
                Vec::new(),
            ),
        );
        let cedar = DecodedCedarState {
            principal: p_key,
            resource: r_key,
            request_context: BTreeMap::new(),
            entities,
        };
        let evs = materialize_pure_cedar_event(
            &cedar,
            &universe,
            bundle.augmented_schema().as_ref(),
            MirrorMode::Strict,
        )
        .unwrap();
        let logged: BTreeMap<Vec<String>, Value> = evs[0]
            .logged_leaves()
            .into_iter()
            .map(|(p, v)| (p, v.clone()))
            .collect();
        assert_eq!(
            logged.get(&segs(&["dept"])),
            Some(&Value::String("eng".into()))
        );
        assert_eq!(
            logged.get(&segs(&["owner"])),
            Some(&Value::String("sec".into()))
        );
        assert!(!logged.contains_key(&segs(&["nick"])));
    }

    #[test]
    fn expand_let_sexpr_handles_head_position_and_simultaneous_shadowing() {
        let raw = r#"(let ((_let_1 (as some (Option String)))) (R4 ((as some (Option R3)) (R3 (_let_1 "fin") ((as some (Option R2)) (R2 (_let_1 "pub")))))))"#;
        let parsed = parse_single_sexpr(raw).expect("解析含 let 的 get-value SExpr");
        let expanded = expand_let_sexpr(parsed);
        let rendered = expanded.render();
        assert!(
            !rendered.contains("_let_1"),
            "应完全展开 _let_1: {rendered}"
        );
        assert!(rendered.contains(r#"((as some (Option String)) "fin")"#));
        assert!(rendered.contains(r#"((as some (Option String)) "pub")"#));

        // 同时绑定与遮蔽：内层 (let ((x y) (y x)) (pair x y)) 必须交换而非顺序覆盖。
        let swap_raw = r#"(let ((x "a") (y "b")) (let ((x y) (y x)) (pair x y)))"#;
        let swap_expanded = expand_let_sexpr(parse_single_sexpr(swap_raw).unwrap());
        assert_eq!(swap_expanded.render(), r#"(pair "b" "a")"#);
    }

    #[test]
    fn s32a_bapa_entity_key_ty_stays_unified_across_union_events() {
        let schema_src = r#"
            namespace Ns1 { entity User; }
            namespace Ns2 { entity User; }
            namespace App {
                entity Res;
                action "Go" appliesTo { principal: [Ns1::User], resource: [Res] };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let pol_src = r#"permit(principal, action == App::Action::"Go", resource);"#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let bundle =
            CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &AnalysisConfig::default())
                .unwrap();
        let vs = bundle.augmented_schema().as_ref();

        let kpath = segs(&["input", "actor"]);
        let make_sig = |id: usize, allowed: &[&str]| EventSigInfo {
            id,
            namespace: segs(&["App"]),
            action: format!("Act{id}"),
            kind: "request".to_string(),
            is_decision: false,
            fields: BTreeMap::from([(
                kpath.clone(),
                (
                    TemporalSort::Entity {
                        allowed_types: segs(allowed),
                    },
                    true,
                ),
            )]),
            side_valid: vec![true],
            side_pins: vec![Vec::new()],
            dynamic_any_fields: BTreeSet::new(),
            side_required_fields: BTreeMap::new(),
            side_field_sorts: BTreeMap::new(),
        };
        let sig0 = make_sig(0, &["Ns1::User", "Ns2::User"]);
        let sig1 = make_sig(1, &["Ns2::User", "Ns1::User"]);

        let abs0 = bapa_distinct::BapaAbstractEvent {
            timestamp: 1,
            sig_idx: 0,
            key_value: "__dw_anon_0".to_string(),
            entity_ty: Some("Ns1::User".to_string()),
            bucket_idx: 0,
            class_idx: 0,
        };
        let abs1 = bapa_distinct::BapaAbstractEvent {
            timestamp: 2,
            sig_idx: 1,
            key_value: "__dw_anon_0".to_string(),
            entity_ty: Some("Ns1::User".to_string()),
            bucket_idx: 0,
            class_idx: 1,
        };

        let ty0 = resolve_bapa_entity_key_ty(
            &sig0,
            &kpath,
            "User",
            abs0.class_idx,
            &abs0.key_value,
            abs0.entity_ty.as_deref(),
            Some("Ns1::User"),
            None,
            &mut [],
            vs,
        );
        let ty1 = resolve_bapa_entity_key_ty(
            &sig1,
            &kpath,
            "User",
            abs1.class_idx,
            &abs1.key_value,
            abs1.entity_ty.as_deref(),
            Some("Ns2::User"),
            None,
            &mut [],
            vs,
        );
        assert_eq!(ty0, "Ns1::User");
        assert_eq!(ty1, "Ns1::User");

        // `entity_ty: None` falls back to the existing resolution order.
        let fallback_ty = resolve_bapa_entity_key_ty(
            &sig1,
            &kpath,
            "User",
            abs1.class_idx,
            &abs1.key_value,
            None,
            Some("Ns2::User"),
            None,
            &mut [],
            vs,
        );
        assert_eq!(fallback_ty, "Ns2::User");
    }

    #[test]
    fn s32b_lru_distinct_skips_forbidden_literal_zero() {
        let schema_src = r#"
            namespace S32B {
                entity User;
                entity Doc;
                action "Op" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: { input: { k: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
            }
        "#;
        let pol_src = r#"permit(principal, action == S32B::Action::"Op", resource);"#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let vs = bundle.augmented_schema().as_ref();
        let universe = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let sig_id = universe.current_decision_sigs[0];
        let kpath = segs(&["input", "k"]);

        // Direct `resolve_lru_key_value` skips forbidden literal `0` for `choice = 0`.
        let forbidden = BTreeMap::from([(kpath.clone(), vec![Value::Int(0)])]);
        let mut assigned: LruAssignedMap = BTreeMap::new();
        let picked = resolve_lru_key_value(
            sig_id,
            &kpath,
            0,
            &TemporalSort::Int,
            &forbidden,
            &universe,
            vs,
            &mut assigned,
        );
        assert_ne!(picked, Value::Int(0));

        // Full `materialize_clock_monitor_to_events` builds `forbidden_by_path` before `LruDistinct`.
        let mut builder = crate::encoder::clock_monitor::ClockMonitorBuilder::new(
            1,
            ClockDiscipline::Nondecreasing,
        )
        .unwrap();
        let _a0 = builder.declare_atom();
        let program = builder.build();
        let stats = program.stats();

        let mut hist_letter = MonitorLetter::new(0, "hist_no_zero", vec![false], vec![1]);
        hist_letter.sig_id = Some(sig_id);
        let mut term_letter = MonitorLetter::new(1, "term_no_zero", vec![false], vec![1]);
        term_letter.sig_id = Some(sig_id);

        let compiled = CompiledClockMonitor {
            program,
            alphabet: vec![hist_letter, term_letter],
            leaf_node_map: vec![BTreeMap::new()],
            stats,
            has_background_step: false,
            atoms: vec![CompiledAtomDesc::Predicate {
                sig_id,
                field_matchers: BTreeMap::from([(
                    kpath.clone(),
                    CompiledFieldMatcher::EqLiteral(ScalarLiteral::Int(0)),
                )]),
            }],
            weight_atoms: Vec::new(),
            lru_key_fields: BTreeMap::from([(sig_id, kpath.clone())]),
        };
        let hints = MonitorLeafHints {
            lru_key_paths: BTreeMap::from([(sig_id, vec![kpath.clone()])]),
            sum_weight_constraints: BTreeMap::new(),
        };
        let cedar = DecodedCedarState {
            principal: ("S32B::User".to_string(), "alice".to_string()),
            resource: ("S32B::Doc".to_string(), "d1".to_string()),
            request_context: BTreeMap::new(),
            entities: BTreeMap::new(),
        };
        let steps = vec![
            ConcreteTimedStep {
                timestamp: 1,
                letter_id: 0,
                vis_mask: 1,
                key_choice: Some(0),
            },
            ConcreteTimedStep {
                timestamp: 2,
                letter_id: 1,
                vis_mask: 1,
                key_choice: Some(1),
            },
        ];
        let events = materialize_clock_monitor_to_events(
            &compiled, &hints, &steps, &cedar, &universe, vs, &cfg,
        )
        .unwrap();
        let k0 = events[0].field_path(&kpath).unwrap();
        let k1 = events[1].field_path(&kpath).unwrap();
        assert_ne!(k0, &Value::Int(0));
        assert_ne!(k1, &Value::Int(0));
        assert_ne!(k0, k1);
    }

    #[test]
    fn s32c_disjoint_sum_weight_constraints_do_not_collide() {
        let schema_src = r#"
            namespace S32C {
                entity User;
                entity Doc;
                action "Pay" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: { input: { a: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
            }
        "#;
        let pol_src = r#"
            permit(principal, action == S32C::Action::"Pay", resource)
            when {
                temporal {
                    (sum a for (a: Long), (t: Timepoint). where (formerly within 1h ((S32C::Action::"Pay"::request{ input.a: a } && a >= 0 && a <= 5) && tp(t)))) >= 5
                    && (sum a for (a: Long), (t: Timepoint). where (formerly within 1h ((S32C::Action::"Pay"::request{ input.a: a } && a > 10) && tp(t)))) >= 5
                }
            };
        "#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let vs = bundle.augmented_schema().as_ref();
        let universe = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let sig_id = universe.current_decision_sigs[0];
        let sig = &universe.signatures[sig_id];
        let fpath = segs(&["input", "a"]);

        let hints = extract_monitor_leaf_hints(&[bundle.executable_leaves()], &universe);
        assert_eq!(
            hints.sum_weight_constraints.get(&0),
            Some(&vec![(ThresholdOp::Ge, 0), (ThresholdOp::Le, 5)])
        );
        assert_eq!(
            hints.sum_weight_constraints.get(&1),
            Some(&vec![(ThresholdOp::Gt, 10)])
        );

        let mut builder = crate::encoder::clock_monitor::ClockMonitorBuilder::new(
            1,
            ClockDiscipline::Nondecreasing,
        )
        .unwrap();
        let a0 = builder.declare_atom();
        let a1 = builder.declare_atom();
        let w0 = builder.declare_weight_atom();
        let w1 = builder.declare_weight_atom();
        let n0 = builder.atom(a0);
        let n1 = builder.atom(a1);
        builder
            .recency_nonneg_sum(0, 3600, n0, ThresholdOp::Ge, 5, w0)
            .unwrap();
        builder
            .recency_nonneg_sum(0, 3600, n1, ThresholdOp::Ge, 5, w1)
            .unwrap();
        let program = builder.build();
        let stats = program.stats();

        let mut letter_low =
            MonitorLetter::new(0, "low", vec![true, false], vec![1]).with_weights(vec![3, 0]);
        letter_low.sig_id = Some(sig_id);
        let mut letter_high =
            MonitorLetter::new(1, "high", vec![false, true], vec![1]).with_weights(vec![0, 5]);
        letter_high.sig_id = Some(sig_id);
        let mut letter_both =
            MonitorLetter::new(2, "both", vec![true, true], vec![1]).with_weights(vec![5, 5]);
        letter_both.sig_id = Some(sig_id);

        let compiled = CompiledClockMonitor {
            program,
            alphabet: vec![letter_low.clone(), letter_high.clone(), letter_both.clone()],
            leaf_node_map: vec![BTreeMap::new()],
            stats,
            has_background_step: false,
            atoms: vec![
                CompiledAtomDesc::WeightFilter {
                    weight_atom_id: w0,
                    sig_id,
                    field_path: fpath.clone(),
                },
                CompiledAtomDesc::WeightFilter {
                    weight_atom_id: w1,
                    sig_id,
                    field_path: fpath.clone(),
                },
            ],
            weight_atoms: vec![
                crate::encoder::clock_monitor::CompiledWeightDesc {
                    sig_id,
                    field_path: fpath.clone(),
                    allowed_weights: vec![0, 1, 2, 3, 4, 5],
                    can_fail_filter: true,
                },
                crate::encoder::clock_monitor::CompiledWeightDesc {
                    sig_id,
                    field_path: fpath.clone(),
                    allowed_weights: vec![5],
                    can_fail_filter: true,
                },
            ],
            lru_key_fields: BTreeMap::new(),
        };
        let empty_cedar = DecodedCedarState {
            principal: ("S32C::User".to_string(), "alice".to_string()),
            resource: ("S32C::Doc".to_string(), "d1".to_string()),
            request_context: BTreeMap::new(),
            entities: BTreeMap::new(),
        };
        let empty_forbidden = BTreeMap::new();
        let mut lru_assigned = BTreeMap::new();

        let mut logged_low = BTreeMap::new();
        apply_positive_letter_fields(
            &letter_low,
            None,
            &compiled,
            &hints,
            sig,
            &empty_cedar,
            &universe,
            vs,
            &empty_forbidden,
            &mut lru_assigned,
            &mut logged_low,
            true,
        )
        .unwrap();
        assert_eq!(
            lookup_nested_path(&logged_low, &fpath),
            Some(&Value::Int(3))
        );

        let mut logged_high = BTreeMap::new();
        apply_positive_letter_fields(
            &letter_high,
            None,
            &compiled,
            &hints,
            sig,
            &empty_cedar,
            &universe,
            vs,
            &empty_forbidden,
            &mut lru_assigned,
            &mut logged_high,
            true,
        )
        .unwrap();
        assert_eq!(
            lookup_nested_path(&logged_high, &fpath),
            Some(&Value::Int(11))
        );

        // When both disjoint atoms are simultaneously active, their intersection is empty.
        let mut logged_both = BTreeMap::new();
        assert!(
            apply_positive_letter_fields(
                &letter_both,
                None,
                &compiled,
                &hints,
                sig,
                &empty_cedar,
                &universe,
                vs,
                &empty_forbidden,
                &mut lru_assigned,
                &mut logged_both,
                true,
            )
            .is_err()
        );

        // When two overlapping atoms are both active, intersect only those active constraints.
        let overlap_hints = MonitorLeafHints {
            lru_key_paths: BTreeMap::new(),
            sum_weight_constraints: BTreeMap::from([
                (0, vec![(ThresholdOp::Ge, 2), (ThresholdOp::Le, 6)]),
                (1, vec![(ThresholdOp::Ge, 4), (ThresholdOp::Le, 10)]),
            ]),
        };
        let mut letter_overlap =
            MonitorLetter::new(3, "overlap", vec![true, true], vec![1]).with_weights(vec![4, 4]);
        letter_overlap.sig_id = Some(sig_id);
        let mut logged_overlap = BTreeMap::new();
        apply_positive_letter_fields(
            &letter_overlap,
            None,
            &compiled,
            &overlap_hints,
            sig,
            &empty_cedar,
            &universe,
            vs,
            &empty_forbidden,
            &mut lru_assigned,
            &mut logged_overlap,
            true,
        )
        .unwrap();
        assert_eq!(
            lookup_nested_path(&logged_overlap, &fpath),
            Some(&Value::Int(4))
        );

        // `terminal_letter_matches_cedar` checks each `weight_atom_id` independently.
        let make_cedar_a = |n: i64| DecodedCedarState {
            principal: ("S32C::User".to_string(), "alice".to_string()),
            resource: ("S32C::Doc".to_string(), "d1".to_string()),
            request_context: BTreeMap::from([(
                "input".to_string(),
                Value::Object(BTreeMap::from([("a".to_string(), Value::Int(n))])),
            )]),
            entities: BTreeMap::new(),
        };
        let cedar_3 = make_cedar_a(3);
        let cedar_12 = make_cedar_a(12);
        assert!(terminal_letter_matches_cedar(
            &letter_low,
            &compiled,
            &hints,
            &cedar_3,
            &universe,
            vs
        ));
        assert!(!terminal_letter_matches_cedar(
            &letter_high,
            &compiled,
            &hints,
            &cedar_3,
            &universe,
            vs
        ));
        assert!(terminal_letter_matches_cedar(
            &letter_high,
            &compiled,
            &hints,
            &cedar_12,
            &universe,
            vs
        ));
        assert!(!terminal_letter_matches_cedar(
            &letter_low,
            &compiled,
            &hints,
            &cedar_12,
            &universe,
            vs
        ));
    }

    #[test]
    fn s32d_global_assemble_event_preserves_broken_mirror_path() {
        let schema_src = r#"
            namespace S32D {
                entity User;
                entity Doc;
                action "Read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: { sessionId: String }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
                pin sessionId: String = context.sessionId,
            }
        "#;
        let pol_src = r#"permit(principal, action == S32D::Action::"Read", resource);"#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let cfg = AnalysisConfig {
            engine_mode: EngineMode::Global,
            mirror: MirrorMode::Strict,
            ..AnalysisConfig::default()
        };
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let vs = bundle.augmented_schema().as_ref();
        let universe = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let sig_id = universe.current_decision_sigs[0];
        let sig = &universe.signatures[sig_id];

        let cedar = DecodedCedarState {
            principal: ("S32D::User".to_string(), "alice".to_string()),
            resource: ("S32D::Doc".to_string(), "d1".to_string()),
            request_context: BTreeMap::from([(
                "sessionId".to_string(),
                Value::String("s_cur".to_string()),
            )]),
            entities: BTreeMap::new(),
        };
        let logged = BTreeMap::from([
            (
                "callerPrincipal".to_string(),
                Value::Entity {
                    ty: "S32D::User".to_string(),
                    id: "foreign_u".to_string(),
                },
            ),
            (
                "sessionId".to_string(),
                Value::String("foreign_s".to_string()),
            ),
        ]);
        let broken = BTreeSet::from([segs(&["callerPrincipal"]), segs(&["sessionId"])]);

        let ev_strict = assemble_event(
            1,
            sig,
            logged.clone(),
            Some(&cedar),
            MirrorMode::Strict,
            false,
            &broken,
        );
        assert_eq!(ev_strict.principal(), None);
        assert_eq!(ev_strict.request_context_path(&segs(&["sessionId"])), None);
        assert_eq!(
            ev_strict.field_path(&segs(&["callerPrincipal"])),
            Some(&Value::Entity {
                ty: "S32D::User".to_string(),
                id: "foreign_u".to_string(),
            })
        );
        assert!(
            bundle
                .lowered()
                .check_event_conformance(&ev_strict, MirrorMode::Strict.as_mirror_rule())
                .is_err()
        );

        let ev_current = assemble_event(
            1,
            sig,
            logged,
            Some(&cedar),
            MirrorMode::Current,
            false,
            &broken,
        );
        assert!(ev_current.principal().is_some());
        assert_ne!(
            ev_current.principal().as_deref(),
            Some(r#"S32D::User::"foreign_u""#)
        );
        assert_eq!(
            ev_current.request_context_path(&segs(&["sessionId"])),
            Some(&Value::String("s_cur".to_string()))
        );
        assert!(
            bundle
                .lowered()
                .check_event_conformance(&ev_current, MirrorMode::Current.as_mirror_rule())
                .is_err()
        );

        // End-to-end `Global` `vis_mask == 0` step via `materialize_clock_monitor_to_events`.
        let program = crate::encoder::clock_monitor::ClockMonitorBuilder::new(
            1,
            ClockDiscipline::Nondecreasing,
        )
        .unwrap()
        .build();
        let stats = program.stats();
        let mut bg_letter = MonitorLetter::new(0, "bg", Vec::new(), vec![0]);
        bg_letter.sig_id = Some(sig_id);
        let mut cur_letter = MonitorLetter::new(1, "cur", Vec::new(), vec![1]);
        cur_letter.sig_id = Some(sig_id);
        let compiled = CompiledClockMonitor {
            program,
            alphabet: vec![bg_letter, cur_letter],
            leaf_node_map: vec![BTreeMap::new()],
            stats,
            has_background_step: true,
            atoms: Vec::new(),
            weight_atoms: Vec::new(),
            lru_key_fields: BTreeMap::new(),
        };
        let steps = vec![
            ConcreteTimedStep {
                timestamp: 1,
                letter_id: 0,
                vis_mask: 0,
                key_choice: None,
            },
            ConcreteTimedStep {
                timestamp: 2,
                letter_id: 1,
                vis_mask: 1,
                key_choice: None,
            },
        ];
        let events = materialize_clock_monitor_to_events(
            &compiled,
            &MonitorLeafHints::default(),
            &steps,
            &cedar,
            &universe,
            vs,
            &cfg,
        )
        .unwrap();
        assert_eq!(events[0].principal(), None);
        assert_eq!(events[0].request_context_path(&segs(&["sessionId"])), None);
        assert!(
            bundle
                .lowered()
                .check_event_conformance(&events[0], MirrorMode::Strict.as_mirror_rule())
                .is_err()
        );
        assert!(
            bundle
                .lowered()
                .check_event_conformance(&events[1], MirrorMode::Strict.as_mirror_rule())
                .is_ok()
        );
    }

    #[test]
    fn s32e_expand_let_avoids_quantifier_capture_and_eval_unary_expands_let() {
        for quant in ["forall", "exists"] {
            let raw = format!("(let ((y x)) ({quant} ((x Int)) (= x y)))");
            let expanded = expand_let_sexpr(parse_single_sexpr(&raw).unwrap());
            let items = expanded.as_list().expect("quantifier list");
            assert_eq!(items.len(), 3);
            assert_eq!(items[0].as_symbol(), Some(quant));
            let binder_list = items[1].as_list().expect("binders");
            assert_eq!(binder_list.len(), 1);
            let binder_pair = binder_list[0].as_list().expect("binder pair");
            let renamed = binder_pair[0].as_symbol().expect("renamed binder");
            assert_ne!(renamed, "x");
            assert_eq!(binder_pair[1].as_symbol(), Some("Int"));
            let body = items[2].as_list().expect("equality body");
            assert_eq!(body[0].as_symbol(), Some("="));
            assert_eq!(body[1].as_symbol(), Some(renamed));
            assert_eq!(body[2].as_symbol(), Some("x"));
        }

        // Fresh symbol avoids colliding with an existing `__dw_alpha_0` binder/body symbol.
        let collide_raw =
            "(let ((y x)) (forall ((x Int) (__dw_alpha_0 Int)) (= (+ x __dw_alpha_0) y)))";
        let collide_exp = expand_let_sexpr(parse_single_sexpr(collide_raw).unwrap());
        let c_items = collide_exp.as_list().unwrap();
        let c_binders = c_items[1].as_list().unwrap();
        let renamed_x = c_binders[0].as_list().unwrap()[0].as_symbol().unwrap();
        assert_ne!(renamed_x, "x");
        assert_ne!(renamed_x, "__dw_alpha_0");
        assert_eq!(
            c_binders[1].as_list().unwrap()[0].as_symbol(),
            Some("__dw_alpha_0")
        );
        assert_eq!(
            c_items[2].render(),
            format!("(= (+ {renamed_x} __dw_alpha_0) x)")
        );

        // Parallel `let`: sibling binder `x` must not capture outer free `x` inside `y`'s RHS.
        let par_raw = "(let ((y x) (x 1)) (pair x y))";
        let par_exp = expand_let_sexpr(parse_single_sexpr(par_raw).unwrap());
        assert_eq!(par_exp.render(), "(pair 1 x)");

        // `eval_unary_model_fn` expands `let`-bindings inside `def.body`.
        let mut idx = CedarScriptIndex::default();
        idx.entity_types_by_sort.insert(
            "E0".to_string(),
            crate::sexpr::EntityTypeDeclInfo {
                cedar_type: "Demo::User".to_string(),
                smt_sort: "E0".to_string(),
                enum_members: None,
            },
        );
        idx.entity_sort_by_name
            .insert("Demo::User".to_string(), "E0".to_string());
        let def = ModelFnDef {
            arg_name: Some("x".to_string()),
            body: parse_single_sexpr(r#"(let ((hit (= x (E0 "alice")))) (ite hit "yes" "no"))"#)
                .unwrap(),
        };
        assert_eq!(
            eval_unary_model_fn(&def, "Demo::User", "alice", &idx),
            Some(SExpr::StringLit("yes".to_string()))
        );
        assert_eq!(
            eval_unary_model_fn(&def, "Demo::User", "bob", &idx),
            Some(SExpr::StringLit("no".to_string()))
        );

        // Oversized `let` DAG exceeding the 65,536-node budget returns `None` gracefully.
        let mut dag = "(let ((v0 x)) ".to_string();
        for i in 1..=18 {
            dag.push_str(&format!("(let ((v{i} (p v{} v{}))) ", i - 1, i - 1));
        }
        dag.push_str("v18");
        for _ in 0..=18 {
            dag.push(')');
        }
        let huge_def = ModelFnDef {
            arg_name: Some("x".to_string()),
            body: parse_single_sexpr(&dag).unwrap(),
        };
        assert_eq!(
            eval_unary_model_fn(&huge_def, "Demo::User", "alice", &idx),
            None
        );
    }

    #[test]
    fn c3_m8_assemble_event_backfills_historical_context_and_respects_unchecked_absent_scope() {
        let schema_src = r#"
            namespace C3M8 {
                entity Agent;
                entity Account;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        pin_tag: String,
                        extra_req: Long,
                        input: {
                            amount: Long,
                            reason: String,
                        },
                    },
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                pin tag: String = context.pin_tag,
                requestId: String,
            }
        "#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(
            r#"permit(principal is C3M8::Agent, action == C3M8::Action::"Approve", resource is C3M8::Account);"#,
            &ss,
            &ps,
            &cfg,
        )
        .unwrap();
        let vs = bundle.augmented_schema().as_ref();
        let universe = EventUniverse::build(&[&bundle], bundle.envs()[0].env());
        let sig = &universe.signatures[universe.current_decision_sigs[0]];

        // C3: historical decision event gets pinned `pin_tag`, `logged["input"]["amount"]`,
        // and required schema defaults (`input.reason`, `extra_req`) without hoisted attrs.
        let mut logged = BTreeMap::new();
        logged.insert(
            "callerPrincipal".to_string(),
            Value::Entity {
                ty: "C3M8::Agent".to_string(),
                id: "alice".to_string(),
            },
        );
        logged.insert(
            "callerResource".to_string(),
            Value::Entity {
                ty: "C3M8::Account".to_string(),
                id: "acct1".to_string(),
            },
        );
        logged.insert("tag".to_string(), Value::String("pinned".to_string()));
        logged.insert(
            "input".to_string(),
            Value::Object(BTreeMap::from([("amount".to_string(), Value::Int(42))])),
        );
        let mut logged_full = logged.clone();
        let hist_ev = assemble_event_with_options(
            1,
            sig,
            logged,
            None,
            None,
            Some(vs),
            MirrorMode::Strict,
            false,
            &BTreeSet::new(),
            (false, false),
        );
        assert_eq!(
            hist_ev.request_context_path(&segs(&["pin_tag"])),
            Some(&Value::String("pinned".to_string()))
        );
        assert_eq!(
            hist_ev.request_context_path(&segs(&["input", "amount"])),
            Some(&Value::Int(42))
        );
        assert_eq!(
            hist_ev.request_context_path(&segs(&["input", "reason"])),
            Some(&Value::String(String::new()))
        );
        assert_eq!(
            hist_ev.request_context_path(&segs(&["extra_req"])),
            Some(&Value::Int(0))
        );
        assert_eq!(hist_ev.request_context_path(&segs(&["providers"])), None);
        fill_missing_required_logged(&mut logged_full, sig, vs);
        let hist_ev_full = assemble_event_with_options(
            1,
            sig,
            logged_full,
            None,
            None,
            Some(vs),
            MirrorMode::Strict,
            false,
            &BTreeSet::new(),
            (false, false),
        );
        let mut auth = Authorizer::builder(bundle.lowered().clone())
            .build()
            .unwrap();
        let resp = auth.submit(&hist_ev_full).unwrap().unwrap();
        assert_eq!(resp.decision(), Decision::Allow);

        // C3: explicit `hist_cedar` overrides unpinned `logged["input"]`, while explicit pin stays highest priority.
        let hist_cedar = DecodedCedarState {
            principal: ("C3M8::Agent".to_string(), "alice".to_string()),
            resource: ("C3M8::Account".to_string(), "acct1".to_string()),
            request_context: BTreeMap::from([
                ("pin_tag".to_string(), Value::String("stale".to_string())),
                ("extra_req".to_string(), Value::Int(7)),
                (
                    "input".to_string(),
                    Value::Object(BTreeMap::from([
                        ("amount".to_string(), Value::Int(5)),
                        ("reason".to_string(), Value::String("ok".to_string())),
                    ])),
                ),
            ]),
            entities: BTreeMap::new(),
        };
        let hist_ev_override = assemble_event_with_options(
            2,
            sig,
            BTreeMap::from([
                (
                    "callerPrincipal".to_string(),
                    Value::Entity {
                        ty: "C3M8::Agent".to_string(),
                        id: "alice".to_string(),
                    },
                ),
                (
                    "callerResource".to_string(),
                    Value::Entity {
                        ty: "C3M8::Account".to_string(),
                        id: "acct1".to_string(),
                    },
                ),
                ("tag".to_string(), Value::String("pinned".to_string())),
                (
                    "input".to_string(),
                    Value::Object(BTreeMap::from([("amount".to_string(), Value::Int(99))])),
                ),
            ]),
            None,
            Some(&hist_cedar),
            Some(vs),
            MirrorMode::Strict,
            false,
            &BTreeSet::new(),
            (false, false),
        );
        assert_eq!(
            hist_ev_override.request_context_path(&segs(&["pin_tag"])),
            Some(&Value::String("pinned".to_string()))
        );
        assert_eq!(
            hist_ev_override.request_context_path(&segs(&["input", "amount"])),
            Some(&Value::Int(5))
        );
        assert_eq!(
            hist_ev_override.request_context_path(&segs(&["extra_req"])),
            Some(&Value::Int(7))
        );

        // M8: under `MirrorMode::Unchecked`, `principal_for` / `resource_for` must not inject
        // `callerPrincipal` / `callerResource` into `logged` when absent in SMT.
        let cur_cedar = DecodedCedarState {
            principal: ("C3M8::Agent".to_string(), "alice".to_string()),
            resource: ("C3M8::Account".to_string(), "acct1".to_string()),
            request_context: BTreeMap::new(),
            entities: BTreeMap::new(),
        };
        let unchecked_ev = assemble_event_with_options(
            3,
            sig,
            BTreeMap::new(),
            Some(&cur_cedar),
            None,
            Some(vs),
            MirrorMode::Unchecked,
            true,
            &BTreeSet::new(),
            (false, false),
        );
        assert_eq!(
            unchecked_ev.principal().as_deref(),
            Some(r#"C3M8::Agent::"alice""#)
        );
        assert_eq!(
            unchecked_ev.resource().as_deref(),
            Some(r#"C3M8::Account::"acct1""#)
        );
        assert_eq!(unchecked_ev.field_path(&segs(&["callerPrincipal"])), None);
        assert_eq!(unchecked_ev.field_path(&segs(&["callerResource"])), None);

        let base_unchecked = build_current_logged_base(sig, &cur_cedar, MirrorMode::Unchecked);
        assert!(!base_unchecked.contains_key("callerPrincipal"));
        assert!(!base_unchecked.contains_key("callerResource"));
    }

    #[test]
    fn c9_live_update_replay_uses_pre_update_engine_mode() {
        let schema_src = r#"
            namespace C9W {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                };
            }
        "#;
        let old_events = r#"
            decision event <A>::request {
                pin actor: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let new_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let old_ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(old_events)
            .build()
            .unwrap();
        let new_ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(new_events)
            .build()
            .unwrap();
        let cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let pol = r#"permit(principal is C9W::Agent, action == C9W::Action::"Transfer", resource is C9W::Account);"#;
        let old_b = CompiledDogwoodBundle::from_source(pol, &old_ss, &ps, &cfg).unwrap();
        let new_b = CompiledDogwoodBundle::from_source(pol, &new_ss, &ps, &cfg).unwrap();
        assert_eq!(old_b.engine_mode(), EngineMode::Partitioned);
        assert_eq!(new_b.engine_mode(), EngineMode::Global);
        let ev = Event::builder_for(&["C9W", "Action"], "Transfer", "request")
            .timestamp(0)
            .principal_for("C9W::Agent", "a")
            .resource_for("C9W::Account", "r")
            .logged_field(
                "actor",
                Value::Entity {
                    ty: "C9W::Agent".to_string(),
                    id: "a".to_string(),
                },
            )
            .build();
        let empty = BTreeMap::new();
        let specs = [
            ReplaySideSpec {
                label: "lhs",
                lowered: new_b.lowered(),
                engine_mode: new_b.engine_mode(),
                expected_decision: None,
                expect_error: false,
                expected_leaves: &empty,
            },
            ReplaySideSpec {
                label: "rhs",
                lowered: old_b.lowered(),
                engine_mode: old_b.engine_mode(),
                expected_decision: None,
                expect_error: false,
                expected_leaves: &empty,
            },
        ];
        let verifier = ReplayVerifier::new(AnalysisConfig::default());
        let err = verifier
            .verify_sides(
                &specs,
                DeploymentSchedule::LiveUpdate { switch_at: 0 },
                &[ev],
            )
            .expect_err(
                "switching Partitioned rhs to unpinned lhs must fail with PartitionKeysChanged",
            );
        assert!(
            err.to_string().contains("partition"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn r2_item6_isolated_hist_entities_avoid_ancestor_cycle() {
        let schema_src = r#"
            namespace R2C6 {
                entity Group in [Group];
                entity Agent in [Group];
                entity Account;
                action "Call" appliesTo { principal: [Agent], resource: [Account] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Account] };
            }
        "#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let pol = r#"
            permit(principal is R2C6::Agent, action == R2C6::Action::"Call", resource is R2C6::Account)
            when { principal in R2C6::Group::"g2" };
            permit(principal is R2C6::Agent, action == R2C6::Action::"Transfer", resource is R2C6::Account)
            when { principal in R2C6::Group::"g1" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(pol, &ss, &ps, &cfg).unwrap();
        let vs = bundle.augmented_schema().as_ref();
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .unwrap();
        let universe = EventUniverse::build(&[&bundle], transfer_env.env());
        let call_sig = universe
            .signatures
            .iter()
            .find(|s| s.action == "Call" && s.kind == "request")
            .unwrap();
        let transfer_sig = universe
            .signatures
            .iter()
            .find(|s| s.action == "Transfer" && s.kind == "request")
            .unwrap();

        // Slot 0 has g1 in g2 (and alice in g1); terminal has g2 in g1 (and alice in g2).
        // Merging them would create a cycle g1 <-> g2 and fail `build_entities`.
        let hist_cedar = DecodedCedarState {
            principal: ("R2C6::Agent".to_string(), "alice".to_string()),
            resource: ("R2C6::Account".to_string(), "acct".to_string()),
            request_context: BTreeMap::new(),
            entities: BTreeMap::from([
                (
                    ("R2C6::Agent".to_string(), "alice".to_string()),
                    (
                        BTreeMap::new(),
                        vec![("R2C6::Group".to_string(), "g1".to_string())],
                    ),
                ),
                (
                    ("R2C6::Group".to_string(), "g1".to_string()),
                    (
                        BTreeMap::new(),
                        vec![("R2C6::Group".to_string(), "g2".to_string())],
                    ),
                ),
                (
                    ("R2C6::Group".to_string(), "g2".to_string()),
                    (BTreeMap::new(), Vec::new()),
                ),
            ]),
        };
        let term_cedar = DecodedCedarState {
            principal: ("R2C6::Agent".to_string(), "alice".to_string()),
            resource: ("R2C6::Account".to_string(), "acct".to_string()),
            request_context: BTreeMap::new(),
            entities: BTreeMap::from([
                (
                    ("R2C6::Agent".to_string(), "alice".to_string()),
                    (
                        BTreeMap::new(),
                        vec![("R2C6::Group".to_string(), "g2".to_string())],
                    ),
                ),
                (
                    ("R2C6::Group".to_string(), "g2".to_string()),
                    (
                        BTreeMap::new(),
                        vec![("R2C6::Group".to_string(), "g1".to_string())],
                    ),
                ),
                (
                    ("R2C6::Group".to_string(), "g1".to_string()),
                    (BTreeMap::new(), Vec::new()),
                ),
            ]),
        };

        let meta = Tier3EncodedMeta {
            slots: vec![
                crate::encoder::tier3::Tier3SlotVars {
                    active_var: "h0".to_string(),
                    ts_var: "s0".to_string(),
                    event_slot: SymEventSlot {
                        sig_var: call_sig.id.to_string(),
                        fixed_sig: Some(call_sig.id),
                        fields: BTreeMap::new(),
                    },
                },
                crate::encoder::tier3::Tier3SlotVars {
                    active_var: "true".to_string(),
                    ts_var: "s1".to_string(),
                    event_slot: SymEventSlot {
                        sig_var: transfer_sig.id.to_string(),
                        fixed_sig: Some(transfer_sig.id),
                        fields: BTreeMap::new(),
                    },
                },
            ],
        };
        let extracted = BTreeMap::from([
            ("h0".to_string(), "true".to_string()),
            ("s0".to_string(), "0".to_string()),
            ("s1".to_string(), "1".to_string()),
        ]);
        let hist_map = BTreeMap::from([(0usize, hist_cedar)]);
        let events = materialize_tier3_trace_with_isolated_hist_entities(
            &meta,
            &extracted,
            &term_cedar,
            &hist_map,
            &universe,
            vs,
            MirrorMode::Strict,
        )
        .unwrap();
        assert_eq!(events.len(), 2);

        let e0_ents = extract_witness_entities(&events[0]);
        let e0_g2 = e0_ents
            .iter()
            .find(|e| e.uid == r#"R2C6::Group::"g2""#)
            .unwrap();
        assert!(e0_g2.parents.is_empty());

        let e1_ents = extract_witness_entities(&events[1]);
        let e1_g1 = e1_ents
            .iter()
            .find(|e| e.uid == r#"R2C6::Group::"g1""#)
            .unwrap();
        assert!(e1_g1.parents.is_empty());

        let mut auth = Authorizer::builder(bundle.lowered().clone())
            .build()
            .unwrap();
        let r0 = auth.submit(&events[0]).unwrap().unwrap();
        assert_eq!(r0.decision(), Decision::Allow);
        let r1 = auth.submit(&events[1]).unwrap().unwrap();
        assert_eq!(r1.decision(), Decision::Allow);
    }

    #[test]
    fn r2_item8_live_update_replay_uses_partitioned_when_lhs_is_partitioned() {
        let schema_src = r#"
            namespace R2C8W {
                entity Agent;
                entity Account;
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                };
            }
        "#;
        let old_events = r#"
            decision event <A>::request {
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let new_events = r#"
            decision event <A>::request {
                pin actor: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let old_ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(old_events)
            .build()
            .unwrap();
        let new_ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(new_events)
            .build()
            .unwrap();
        let part_cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let pol = r#"permit(principal is R2C8W::Agent, action == R2C8W::Action::"Transfer", resource is R2C8W::Account);"#;
        let rhs_old = CompiledDogwoodBundle::from_source(pol, &old_ss, &ps, &part_cfg).unwrap();
        let lhs_new = CompiledDogwoodBundle::from_source(pol, &new_ss, &ps, &part_cfg).unwrap();
        assert_eq!(rhs_old.engine_mode(), EngineMode::Global);
        assert_eq!(lhs_new.engine_mode(), EngineMode::Partitioned);

        let ev = Event::builder_for(&["R2C8W", "Action"], "Transfer", "request")
            .timestamp(0)
            .principal_for("R2C8W::Agent", "a")
            .resource_for("R2C8W::Account", "r")
            .logged_field(
                "actor",
                Value::Entity {
                    ty: "R2C8W::Agent".to_string(),
                    id: "a".to_string(),
                },
            )
            .build();
        let empty = BTreeMap::new();
        let specs = [
            ReplaySideSpec {
                label: "lhs",
                lowered: lhs_new.lowered(),
                engine_mode: lhs_new.engine_mode(),
                expected_decision: None,
                expect_error: false,
                expected_leaves: &empty,
            },
            ReplaySideSpec {
                label: "rhs",
                lowered: rhs_old.lowered(),
                engine_mode: rhs_old.engine_mode(),
                expected_decision: None,
                expect_error: false,
                expected_leaves: &empty,
            },
        ];
        // Caller passes Global config, yet lhs was compiled Partitioned.
        let verifier = ReplayVerifier::new(AnalysisConfig::default());
        let err = verifier
            .verify_sides(
                &specs,
                DeploymentSchedule::LiveUpdate { switch_at: 0 },
                &[ev],
            )
            .expect_err("switching Global rhs to Partitioned lhs must raise PartitionKeysChanged");
        assert!(
            err.to_string().contains("partition"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn r2_item9_logged_base_pin_precedence_strip_cp_and_valtype_checks() {
        let schema_src = r#"
            namespace R2C9 {
                entity User = {
                    delegate?: User,
                };
                entity Doc;
                action "Edit" appliesTo {
                    principal: [User],
                    resource: [Doc],
                    context: {
                        input: {
                            x: Long,
                            y: Long,
                            rec: {
                                req: Long,
                                opt?: String,
                            },
                            dec: decimal,
                            ip: ipaddr,
                            dt: datetime,
                            dur: duration,
                        },
                        real_x: Long,
                    },
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                input: {
                    pin x: Long = context.real_x,
                    y: Long,
                },
                pin callerPrincipal: principalType(A) = principal.delegate,
                callerResource: resourceType(A),
            }
        "#;
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let cfg = AnalysisConfig::default();
        let pol = r#"permit(principal is R2C9::User, action == R2C9::Action::"Edit", resource is R2C9::Doc);"#;
        let bundle = CompiledDogwoodBundle::from_source(pol, &ss, &ps, &cfg).unwrap();
        let vs = bundle.augmented_schema().as_ref();
        let env_b = &bundle.envs()[0];
        let universe = EventUniverse::build(&[&bundle], env_b.env());
        let sig = universe
            .signatures
            .iter()
            .find(|s| s.action == "Edit" && s.kind == "request")
            .unwrap();

        // 1. Explicit pin nested under `input` overrides `request_context["input"]["x"]`,
        //    and asymmetric `callerPrincipal = principal.delegate` is NOT overwritten from scope when absent.
        let cedar_no_delegate = DecodedCedarState {
            principal: ("R2C9::User".to_string(), "alice".to_string()),
            resource: ("R2C9::Doc".to_string(), "d1".to_string()),
            request_context: BTreeMap::from([
                (
                    "input".to_string(),
                    Value::Object(BTreeMap::from([
                        ("x".to_string(), Value::Int(1)),
                        ("y".to_string(), Value::Int(2)),
                    ])),
                ),
                ("real_x".to_string(), Value::Int(99)),
            ]),
            entities: BTreeMap::new(),
        };
        let base_no_del = build_current_logged_base(sig, &cedar_no_delegate, MirrorMode::Strict);
        assert_eq!(
            lookup_nested_path(&base_no_del, &segs(&["input", "x"])),
            Some(&Value::Int(99))
        );
        assert_eq!(
            lookup_nested_path(&base_no_del, &segs(&["input", "y"])),
            Some(&Value::Int(2))
        );
        assert!(
            !base_no_del.contains_key("callerPrincipal"),
            "absent asymmetric callerPrincipal pin must not fall back to scope principal"
        );
        assert_eq!(
            base_no_del.get("callerResource"),
            Some(&Value::Entity {
                ty: "R2C9::Doc".to_string(),
                id: "d1".to_string(),
            })
        );

        let mut cedar_with_delegate = cedar_no_delegate.clone();
        cedar_with_delegate.entities.insert(
            ("R2C9::User".to_string(), "alice".to_string()),
            (
                BTreeMap::from([(
                    "delegate".to_string(),
                    Value::Entity {
                        ty: "R2C9::User".to_string(),
                        id: "boss".to_string(),
                    },
                )]),
                Vec::new(),
            ),
        );
        let base_with_del =
            build_current_logged_base(sig, &cedar_with_delegate, MirrorMode::Strict);
        assert_eq!(
            base_with_del.get("callerPrincipal"),
            Some(&Value::Entity {
                ty: "R2C9::User".to_string(),
                id: "boss".to_string(),
            })
        );

        // 2. `strip_cp` strips auto-inserted `logged["callerPrincipal"]` under Strict/Current
        //    when the caller intentionally omits `callerPrincipal` while `pin actor = principal` sets scope.
        let strip_events_src = r#"
            decision event <A>::request {
                pin actor: principalType(A) = principal,
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let strip_ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str(strip_events_src)
            .build()
            .unwrap();
        let strip_bundle = CompiledDogwoodBundle::from_source(pol, &strip_ss, &ps, &cfg).unwrap();
        let strip_u = EventUniverse::build(&[&strip_bundle], strip_bundle.envs()[0].env());
        let strip_sig = &strip_u.signatures[0];
        let logged_no_cp = BTreeMap::from([(
            "actor".to_string(),
            Value::Entity {
                ty: "R2C9::User".to_string(),
                id: "alice".to_string(),
            },
        )]);
        for mode in [MirrorMode::Strict, MirrorMode::Current] {
            let ev = assemble_event_with_options(
                1,
                strip_sig,
                logged_no_cp.clone(),
                None,
                None,
                Some(strip_bundle.augmented_schema().as_ref()),
                mode,
                false,
                &BTreeSet::new(),
                (false, false),
            );
            assert_eq!(ev.principal().as_deref(), Some(r#"R2C9::User::"alice""#));
            assert_eq!(
                ev.field_path(&segs(&["callerPrincipal"])),
                None,
                "omitted callerPrincipal must stay stripped under {mode:?}"
            );
        }

        // 3. `value_matches_valtype`: required record attrs, closed vs open extra attrs, and `__extn.fn`.
        let ns = segs(&["R2C9", "Action"]);
        let rec_ty = lookup_action_context_valtype(vs, &ns, "Edit", &segs(&["input", "rec"]))
            .expect("rec valtype");
        assert!(value_matches_valtype(
            &Value::Object(BTreeMap::from([("req".to_string(), Value::Int(1))])),
            rec_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::Object(BTreeMap::from([(
                "opt".to_string(),
                Value::String("only-opt".to_string())
            )])),
            rec_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::Object(BTreeMap::from([
                ("req".to_string(), Value::Int(1)),
                ("extra".to_string(), Value::Int(2)),
            ])),
            rec_ty,
            vs
        ));
        if let ValType::Record { attrs, .. } = rec_ty {
            let open_rec = ValType::Record {
                attrs: attrs.clone(),
                open_attributes: OpenTag::OpenAttributes,
            };
            assert!(value_matches_valtype(
                &Value::Object(BTreeMap::from([
                    ("req".to_string(), Value::Int(1)),
                    ("extra".to_string(), Value::Int(2)),
                ])),
                &open_rec,
                vs
            ));
            assert!(!value_matches_valtype(
                &Value::Object(BTreeMap::from([("extra".to_string(), Value::Int(2))])),
                &open_rec,
                vs
            ));
        } else {
            panic!("expected Record ValType");
        }

        let dec_ty =
            lookup_action_context_valtype(vs, &ns, "Edit", &segs(&["input", "dec"])).unwrap();
        let ip_ty =
            lookup_action_context_valtype(vs, &ns, "Edit", &segs(&["input", "ip"])).unwrap();
        let dt_ty =
            lookup_action_context_valtype(vs, &ns, "Edit", &segs(&["input", "dt"])).unwrap();
        let dur_ty =
            lookup_action_context_valtype(vs, &ns, "Edit", &segs(&["input", "dur"])).unwrap();

        assert!(value_matches_valtype(
            &Value::Decimal("1.25".to_string()),
            dec_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::Decimal("not-a-decimal".to_string()),
            dec_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::extension("ip", "127.0.0.1"),
            dec_ty,
            vs
        ));
        assert!(value_matches_valtype(
            &Value::extension("ip", "127.0.0.1"),
            ip_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::extension("datetime", "1970-01-01T00:00:00Z"),
            ip_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::extension("ip", "999.999.999.999"),
            ip_ty,
            vs
        ));
        assert!(value_matches_valtype(
            &Value::extension("datetime", "1970-01-01T00:00:00Z"),
            dt_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::extension("duration", "5s"),
            dt_ty,
            vs
        ));
        assert!(value_matches_valtype(
            &Value::extension("duration", "5s"),
            dur_ty,
            vs
        ));
        assert!(!value_matches_valtype(
            &Value::extension("ip", "127.0.0.1"),
            dur_ty,
            vs
        ));
    }

    #[test]
    fn p0_9_decode_cedar_state_prunes_cyclic_non_footprint_group_ancestors() {
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(
            r#"
            namespace Org {
                entity Group in [Group];
                entity User in [Group];
                entity Doc;
                action "Read" appliesTo {
                    principal: [User],
                    resource: [Doc],
                };
            }
            "#,
        )
        .expect("schema");
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str("decision event <A>::request {}")
            .build()
            .expect("service schema");
        let cfg = AnalysisConfig::default();
        let pol = r#"
            permit(principal is Org::User, action == Org::Action::"Read", resource is Org::Doc)
            when { principal in Org::Group::"g1" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(pol, &ss, &ps, &cfg).expect("bundle");
        let env_b = &bundle.envs()[0];
        let plan = crate::encoder::build_cedar_anchor_plan(
            &bundle,
            env_b,
            &BTreeSet::new(),
            &BTreeSet::new(),
            false,
        );
        let raw_smt = format!(
            "; Org::Group\n\
             (declare-datatype E0 ((E0 (E0_eid String))))\n\
             ; Org::User\n\
             (declare-datatype E1 ((E1 (E1_eid String))))\n\
             ; Org::Doc\n\
             (declare-datatype E2 ((E2 (E2_eid String))))\n\
             ; {}\n\
             (declare-const t0 E1)\n\
             ; {}\n\
             (declare-const t1 E2)\n\
             ; ancs[Org::User, Org::Group]\n\
             (declare-fun f0 (E1) (Set E0))\n\
             ; ancs[Org::Group, Org::Group]\n\
             (declare-fun f1 (E0) (Set E0))\n",
            plan.principal_var, plan.resource_var
        );
        let items = crate::sexpr::parse_smt_items(&raw_smt).expect("parse smt");
        let index = crate::sexpr::index_cedar_items(&items);
        let raw_model = r#"(
            (define-fun t0 () E1 (E1 "u1"))
            (define-fun t1 () E2 (E2 "d1"))
            (define-fun f0 ((_arg_1 E1)) (Set E0)
              (ite (= _arg_1 (E1 "u1"))
                (set.union (set.singleton (E0 "g1")) (set.singleton (E0 "g2")))
                (as set.empty (Set E0))))
            (define-fun f1 ((_arg_1 E0)) (Set E0)
              (ite (= (E0_eid _arg_1) "g1")
                (set.singleton (E0 "g2"))
                (ite (= (E0_eid _arg_1) "g2")
                  (set.singleton (E0 "g1"))
                  (ite (= (E0_eid _arg_1) "g3")
                    (set.singleton (E0 "g4"))
                    (ite (= (E0_eid _arg_1) "g4")
                      (set.singleton (E0 "g3"))
                      (as set.empty (Set E0)))))))
        )"#;
        let literals = BTreeSet::from([("Org::Group".to_string(), "g1".to_string())]);
        let decoded = decode_cedar_state(
            raw_model,
            &BTreeMap::new(),
            &plan,
            &index,
            &literals,
            &bundle,
            env_b,
        )
        .expect("decode_cedar_state must succeed on cyclic non-footprint ancestors");

        // Verify the parent graph is a strict DAG (zero directed cycles).
        for start in decoded.entities.keys() {
            let mut stack: Vec<EntityUidKey> = decoded
                .entities
                .get(start)
                .map(|(_, ps)| ps.clone())
                .unwrap_or_default();
            let mut seen = BTreeSet::new();
            while let Some(cur) = stack.pop() {
                assert_ne!(&cur, start, "cycle detected starting at {start:?}");
                if seen.insert(cur.clone())
                    && let Some((_, ps)) = decoded.entities.get(&cur)
                {
                    stack.extend(ps.iter().cloned());
                }
            }
        }

        // Native replay constructs cedar_policy::Entities without cycle error and evaluates Allow.
        let universe = EventUniverse::build(&[&bundle], env_b.env());
        let events = materialize_pure_cedar_event(
            &decoded,
            &universe,
            bundle.augmented_schema().as_ref(),
            cfg.mirror,
        )
        .expect("materialize event");
        let empty = BTreeMap::new();
        let spec = ReplaySideSpec {
            label: "policy",
            lowered: bundle.lowered(),
            engine_mode: bundle.engine_mode(),
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: &empty,
        };
        let run = ReplayVerifier::new(cfg)
            .verify_sides(&[spec], DeploymentSchedule::ColdStart, &events)
            .expect("native replay must accept pruned acyclic entities");
        assert_eq!(run.witness.status, WitnessStatus::VerifiedReplay);
    }

    #[test]
    fn p0_9_eval_unary_bool_handles_eid_selector_and_distinct() {
        let raw_smt = "; Demo::Owner\n(declare-datatype E0 ((E0 (E0_eid String))))\n";
        let items = crate::sexpr::parse_smt_items(raw_smt).expect("parse smt");
        let idx = crate::sexpr::index_cedar_items(&items);

        let sel_eq = parse_single_sexpr(r#"(= (E0_eid _arg_1) "mgr")"#).expect("parse");
        let sel_eq_sym = parse_single_sexpr(r#"(= "mgr" (E0_eid _arg_1))"#).expect("parse");
        assert_eq!(
            eval_unary_bool(&sel_eq, "_arg_1", "Demo::Owner", "mgr", &idx),
            Some(true)
        );
        assert_eq!(
            eval_unary_bool(&sel_eq, "_arg_1", "Demo::Owner", "dev", &idx),
            Some(false)
        );
        assert_eq!(
            eval_unary_bool(&sel_eq_sym, "_arg_1", "Demo::Owner", "mgr", &idx),
            Some(true)
        );

        let dist_ent = parse_single_sexpr(r#"(distinct _arg_1 (E0 "a") (E0 "b"))"#).expect("parse");
        assert_eq!(
            eval_unary_bool(&dist_ent, "_arg_1", "Demo::Owner", "c", &idx),
            Some(true)
        );
        assert_eq!(
            eval_unary_bool(&dist_ent, "_arg_1", "Demo::Owner", "a", &idx),
            Some(false)
        );

        let dist_str =
            parse_single_sexpr(r#"(distinct (E0_eid _arg_1) "a" "mgr")"#).expect("parse");
        assert_eq!(
            eval_unary_bool(&dist_str, "_arg_1", "Demo::Owner", "mgr", &idx),
            Some(false)
        );
        assert_eq!(
            eval_unary_bool(&dist_str, "_arg_1", "Demo::Owner", "ops", &idx),
            Some(true)
        );

        let def = ModelFnDef {
            arg_name: Some("_arg_1".to_string()),
            body: parse_single_sexpr(r#"(ite (= (E0_eid _arg_1) "mgr") "eng" "ops")"#)
                .expect("parse ite"),
        };
        assert_eq!(
            eval_unary_model_fn(&def, "Demo::Owner", "mgr", &idx),
            Some(SExpr::StringLit("eng".to_string()))
        );
        assert_eq!(
            eval_unary_model_fn(&def, "Demo::Owner", "other", &idx),
            Some(SExpr::StringLit("ops".to_string()))
        );
    }

    #[test]
    fn p0_10_replay_verifier_enforces_clock_discipline_and_host_strict_rules() {
        let ps = dogwood_language::PolicySchema::from_cedarschema_str(
            r#"
            namespace Clk {
                entity User;
                entity Res;
                action "Go" appliesTo {
                    principal: [User],
                    resource: [Res],
                    context: { input: { x: Long } },
                };
            }
            "#,
        )
        .expect("schema");
        let ss = dogwood_language::ServiceSchema::builder()
            .event_schema_str("decision event <A>::request {}")
            .build()
            .expect("service schema");
        let base_cfg = AnalysisConfig::default();
        let allow_b = CompiledDogwoodBundle::from_source(
            r#"permit(principal is Clk::User, action == Clk::Action::"Go", resource is Clk::Res);"#,
            &ss,
            &ps,
            &base_cfg,
        )
        .expect("allow bundle");
        let deny_b = CompiledDogwoodBundle::from_source(
            r#"forbid(principal is Clk::User, action == Clk::Action::"Go", resource is Clk::Res);"#,
            &ss,
            &ps,
            &base_cfg,
        )
        .expect("deny bundle");

        let mk_ev = |ts: i64, x: i64| {
            Event::builder_for(&["Clk", "Action"], "Go", "request")
                .timestamp(ts)
                .principal_for("Clk::User", "u")
                .resource_for("Clk::Res", "r")
                .request_context_field(
                    "input",
                    Value::Object(BTreeMap::from([("x".to_string(), Value::Int(x))])),
                )
                .build()
        };
        let empty = BTreeMap::new();
        let mk_spec = || ReplaySideSpec {
            label: "policy",
            lowered: allow_b.lowered(),
            engine_mode: allow_b.engine_mode(),
            expected_decision: Some(DecisionKind::Allow),
            expect_error: false,
            expected_leaves: &empty,
        };

        // Out-of-order timestamps rejected under Nondecreasing.
        let err_nd = ReplayVerifier::new(AnalysisConfig {
            clock: ClockDiscipline::Nondecreasing,
            ..AnalysisConfig::default()
        })
        .verify_sides(
            &[mk_spec()],
            DeploymentSchedule::ColdStart,
            &[mk_ev(10, 0), mk_ev(5, 0)],
        )
        .expect_err("Nondecreasing must reject decreasing timestamps");
        assert!(matches!(err_nd, Error::ReplayMismatch { step: 1, .. }));

        // Equal timestamps accepted under Nondecreasing, rejected under StrictTicks.
        ReplayVerifier::new(AnalysisConfig {
            clock: ClockDiscipline::Nondecreasing,
            ..AnalysisConfig::default()
        })
        .verify_sides(
            &[mk_spec()],
            DeploymentSchedule::ColdStart,
            &[mk_ev(10, 0), mk_ev(10, 0)],
        )
        .expect("Nondecreasing accepts equal timestamps");

        let err_st = ReplayVerifier::new(AnalysisConfig {
            clock: ClockDiscipline::StrictTicks,
            ..AnalysisConfig::default()
        })
        .verify_sides(
            &[mk_spec()],
            DeploymentSchedule::ColdStart,
            &[mk_ev(10, 0), mk_ev(10, 0)],
        )
        .expect_err("StrictTicks must reject equal timestamps");
        assert!(matches!(err_st, Error::ReplayMismatch { step: 1, .. }));

        // Decreasing timestamps allowed under Arrival.
        ReplayVerifier::new(AnalysisConfig {
            clock: ClockDiscipline::Arrival,
            ..AnalysisConfig::default()
        })
        .verify_sides(
            &[mk_spec()],
            DeploymentSchedule::ColdStart,
            &[mk_ev(10, 0), mk_ev(5, 0)],
        )
        .expect("Arrival permits out-of-order timestamps");

        // P0-4: LiveUpdate { switch_at: 1 } must NOT prematurely switch on a 1-step trace.
        let dual_specs = [
            ReplaySideSpec {
                label: "lhs",
                lowered: allow_b.lowered(),
                engine_mode: allow_b.engine_mode(),
                expected_decision: Some(DecisionKind::Deny),
                expect_error: false,
                expected_leaves: &empty,
            },
            ReplaySideSpec {
                label: "rhs",
                lowered: deny_b.lowered(),
                engine_mode: deny_b.engine_mode(),
                expected_decision: Some(DecisionKind::Deny),
                expect_error: false,
                expected_leaves: &empty,
            },
        ];
        ReplayVerifier::new(AnalysisConfig::default())
            .verify_sides(
                &dual_specs,
                DeploymentSchedule::LiveUpdate { switch_at: 1 },
                &[mk_ev(0, 0)],
            )
            .expect("1-step trace under switch_at=1 must stay on rhs (Deny) for both sides");

        // P4-4: Under HostStrict, runtime error forcing Deny clears determining_rules.
        let err_b = CompiledDogwoodBundle::from_source(
            r#"
            permit(principal is Clk::User, action == Clk::Action::"Go", resource is Clk::Res);
            permit(principal is Clk::User, action == Clk::Action::"Go", resource is Clk::Res)
            when { context.input.x + 1 > 0 };
            "#,
            &ss,
            &ps,
            &base_cfg,
        )
        .expect("err bundle");
        let err_spec = ReplaySideSpec {
            label: "policy",
            lowered: err_b.lowered(),
            engine_mode: err_b.engine_mode(),
            expected_decision: Some(DecisionKind::Deny),
            expect_error: true,
            expected_leaves: &empty,
        };
        let strict_run = ReplayVerifier::new(AnalysisConfig {
            decision_mode: DecisionMode::HostStrict,
            ..AnalysisConfig::default()
        })
        .verify_sides(
            &[err_spec],
            DeploymentSchedule::ColdStart,
            &[mk_ev(0, i64::MAX)],
        )
        .expect("HostStrict fail-closed replay");
        assert!(
            strict_run.witness.verdicts[0].determining_rules.is_empty(),
            "HostStrict fail-closed Deny must clear determining_rules, got {:?}",
            strict_run.witness.verdicts[0].determining_rules
        );
    }
}
