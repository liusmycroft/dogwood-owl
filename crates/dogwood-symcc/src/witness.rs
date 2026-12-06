use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::sync::{Arc, Mutex};

use cedar_policy_core::validator::types::Type as ValType;
use cedar_policy_core::validator::{ValidatorEntityTypeKind, ValidatorSchema};
use cedar_policy_symcc::op::{ExtOp, Op, Uuf};
use cedar_policy_symcc::term::{Term, TermPrim, TermVar};
use cedar_policy_symcc::{Env as SymccEnv, SymEnv, term_factory};
use dogwood_language::{
    AuthorizationDecision, AuthorizationOutcome, AuthorizationRequest, Authorizer,
    CedarPolicyEngine, Decision, Event, EventPinRoot, InMemoryTemporalEngine, LoweredPolicySet,
    PartitionKey, PolicyEngine, Rejection, Response, TemporalBindings, TemporalEngine,
    TemporalField, Value,
};
use dogwood_ops::Verdict;
use serde::{Deserialize, Serialize};

use crate::bundle::{CompiledDogwoodBundle, CompiledEnvBundle};
use crate::config::{
    AnalysisConfig, ClockDiscipline, DecisionMode, EngineMode, Error, MirrorMode, Result,
};
use crate::encoder::tier2::{Tier2Bucket, Tier2EncodedMeta};
use crate::encoder::tier3::Tier3EncodedMeta;
use crate::encoder::{
    CedarAnchorPlan, EventSigInfo, EventUniverse, SymEventSlot, TemporalSort,
    lookup_action_context_valtype,
};
use crate::sexpr::{CedarScriptIndex, SExpr, entity_literal_smt, parse_single_sexpr};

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
pub struct ReplayRunOutcome {
    pub witness: TraceWitness,
    pub last_leaf_bindings: Vec<TemporalBindings>,
    pub last_cedar_envs: Vec<Option<(cedar_policy::Request, cedar_policy::Entities)>>,
    pub step_decisions: Vec<Vec<Option<DecisionKind>>>,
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
        if events.is_empty() {
            return Err(Error::ReplayMismatch {
                step: 0,
                detail: "待重放事件序列为空".into(),
            });
        }
        let mirror_rule = self.config.mirror.as_mirror_rule();
        let mut verdicts = Vec::with_capacity(sides.len());
        let mut last_leaf_bindings = Vec::with_capacity(sides.len());
        let mut last_cedar_envs = Vec::with_capacity(sides.len());
        let mut step_decisions_all = Vec::with_capacity(sides.len());
        let mut provider_observations: BTreeMap<String, serde_json::Value> = BTreeMap::new();

        for (side_idx, spec) in sides.iter().enumerate() {
            let recorded = Arc::new(Mutex::new(TemporalBindings::new()));
            let captured_env: Arc<Mutex<Option<(cedar_policy::Request, cedar_policy::Entities)>>> =
                Arc::new(Mutex::new(None));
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
            if spec.engine_mode == EngineMode::Partitioned {
                builder = builder.partition_temporal();
            }
            let mut authorizer = builder.build()?;

            let switch_point = match schedule {
                DeploymentSchedule::ColdStart => None,
                DeploymentSchedule::LiveUpdate { switch_at } if is_live_new => {
                    Some(switch_at.min(events.len() - 1))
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
                        let (step_dec, _) = apply_decision_mode(&resp, self.config.decision_mode);
                        step_decisions.push(Some(step_dec));
                        if step == events.len() - 1 {
                            final_response = Some(resp);
                        }
                    }
                }
            }

            let resp = final_response.ok_or_else(|| Error::ReplayMismatch {
                step: events.len() - 1,
                detail: format!("侧 `{}` 末端事件未产出授权裁决", spec.label),
            })?;

            let (actual_decision, errors) = apply_decision_mode(&resp, self.config.decision_mode);
            let determining_rules: Vec<String> = resp
                .diagnostics()
                .reason()
                .map(|r| r.cedar_policy_id.clone())
                .collect();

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
                    detail: format!("侧 `{}` 期望触发运行时错误，但原生重放 0 错误", spec.label),
                });
            }

            let leaf_snap = recorded
                .lock()
                .map(|g| g.clone())
                .unwrap_or_default();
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

            let final_env = captured_env.lock().ok().and_then(|mut g| g.take());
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

        let witness = TraceWitness {
            status: WitnessStatus::VerifiedReplay,
            schedule,
            events: events_to_witness_events(events),
            entities: extract_witness_entities(events.last().expect("非空事件列表")),
            provider_observations,
            verdicts,
        };
        Ok(ReplayRunOutcome {
            witness,
            last_leaf_bindings,
            last_cedar_envs,
            step_decisions: step_decisions_all,
        })
    }
}

type ConcreteUufMap = BTreeMap<Arc<Uuf>, Box<dyn Fn(Term) -> Term>>;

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
    let concrete_env = SymccEnv {
        request: request.clone(),
        entities: entities.clone(),
    };
    let concrete_symenv = SymEnv::from_concrete_env(env_bundle.env(), schema, &concrete_env)
        .map_err(|e| Error::ReplayMismatch {
            step,
            detail: format!("构造具体符号环境以复核 target_terms 失败: {e}"),
        })?;

    let symenv = env_bundle.symenv();
    let mut var_map: BTreeMap<TermVar, Term> = BTreeMap::new();
    for (sym_t, conc_t) in [
        (&symenv.request.principal, &concrete_symenv.request.principal),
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
        Value::Array(items) => {
            serde_json::Value::Array(items.iter().map(value_to_json).collect())
        }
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
    let mut worklist: Vec<(String, String)> = vec![principal.clone(), resource.clone()];
    for ent in literal_entities {
        worklist.push(ent.clone());
    }
    for v in request_context.values() {
        collect_value_entities(v, &mut worklist);
    }
    for def in model_defs.values() {
        collect_sexpr_entities(&def.body, index, &mut worklist);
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
    let mut visited = BTreeSet::new();

    while let Some((ety, eid)) = worklist.pop() {
        if !visited.insert((ety.clone(), eid.clone())) {
            continue;
        }
        // 仅收集 schema 中声明的实体类型（跳过 Action 实体，由 Cedar 自动注入）。
        let Some(ve) = vs
            .entity_types()
            .find(|e| e.name().to_string() == ety)
        else {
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
        let direct_allowed = allowed_parents.get(&ety);
        let anc_prefix = format!("ancs[{ety}, ");
        for (uuf_id, uuf) in &index.uufs_by_id {
            if !uuf_id.starts_with(&anc_prefix) {
                continue;
            }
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
            let mut set_ents = Vec::new();
            collect_sexpr_entities(&evaluated, index, &mut set_ents);
            for (pty, pid) in set_ents {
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

        entities.insert((ety, eid), (attrs, parents));
    }

    Ok(DecodedCedarState {
        principal,
        resource,
        request_context,
        entities,
    })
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

fn lookup_anchor_sexpr(
    anchor_id: &str,
    extracted: &BTreeMap<String, String>,
    model_defs: &BTreeMap<String, ModelFnDef>,
    index: &CedarScriptIndex,
) -> Option<SExpr> {
    let (smt_name, _) = index.var_smt(anchor_id)?;
    if let Some(raw) = extracted.get(smt_name) {
        return parse_single_sexpr(raw).ok();
    }
    model_defs.get(smt_name).map(|d| d.body.clone())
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
            return Some(sx);
        }
    }
    if ety == principal.0 && eid == principal.1
        && let Some(ps) = p_smt_var
    {
        let key = format!("({uuf_smt} {ps})");
        if let Some(raw) = extracted.get(&key)
            && let Ok(sx) = parse_single_sexpr(raw)
        {
            return Some(sx);
        }
    }
    if ety == resource.0 && eid == resource.1
        && let Some(rs) = r_smt_var
    {
        let key = format!("({uuf_smt} {rs})");
        if let Some(raw) = extracted.get(&key)
            && let Ok(sx) = parse_single_sexpr(raw)
        {
            return Some(sx);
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
    let Some(arg_name) = &def.arg_name else {
        return Some(def.body.clone());
    };
    let arg_lit = entity_literal_smt(ety, eid, index)
        .and_then(|s| parse_single_sexpr(&s).ok());
    Some(subst_and_eval_unary(
        &def.body,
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
    match parts.first().and_then(SExpr::as_symbol)? {
        "=" if parts.len() == 3 => {
            let lit = if parts[1].as_symbol() == Some(arg_name) {
                &parts[2]
            } else if parts[2].as_symbol() == Some(arg_name) {
                &parts[1]
            } else {
                return None;
            };
            decode_entity_sexpr(lit, index).map(|(t, i)| t == ety && i == eid)
        }
        "not" if parts.len() == 2 => {
            eval_unary_bool(&parts[1], arg_name, ety, eid, index).map(|b| !b)
        }
        "and" => {
            let mut acc = true;
            for p in &parts[1..] {
                acc &= eval_unary_bool(p, arg_name, ety, eid, index)?;
            }
            Some(acc)
        }
        "or" => {
            let mut acc = false;
            for p in &parts[1..] {
                acc |= eval_unary_bool(p, arg_name, ety, eid, index)?;
            }
            Some(acc)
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
                        .or_else(|| decode_sexpr_int(&items[1]).and_then(|v| i64::try_from(v).ok()));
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
        Some(format!("{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}Z"))
    } else {
        Some(format!("{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}.{millis:03}Z"))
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

fn lookup_entity_attr_path(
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
    let sig_id = *universe
        .current_decision_sigs
        .first()
        .ok_or_else(|| Error::Serialization("缺少当前决策事件签名".into()))?;
    let sig = universe
        .signatures
        .get(sig_id)
        .ok_or_else(|| Error::Serialization("缺少当前决策事件签名".into()))?;
    let mut logged = BTreeMap::new();
    // 拷贝基础 input 与全部对称 pin 字段（scope 与 context）到 logged，满足 Strict/Current 镜像一致性。
    if let Some(inp) = cedar.request_context.get("input") {
        logged.insert("input".to_string(), inp.clone());
    }
    for pins in &sig.side_pins {
        for pin in pins {
            if lookup_nested_path(&logged, pin.field_path()).is_some() {
                continue;
            }
            let mirrored = match pin.root() {
                EventPinRoot::Scope => match pin.target_path() {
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
                },
                EventPinRoot::Context => {
                    lookup_nested_path(&cedar.request_context, pin.target_path()).cloned()
                }
            };
            if let Some(val) = mirrored {
                insert_nested_path(&mut logged, pin.field_path(), val);
            }
        }
    }
    fill_missing_required_logged(&mut logged, sig, vs);
    let ev = assemble_event(
        0,
        sig,
        logged,
        Some(cedar),
        mirror,
        true,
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
                .request_context_field("__symbolic_multiplicity", Value::Int((*m).min(i64::MAX as u128) as i64))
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
            entities: extract_witness_entities(rep_events.last().expect("末端决策事件存在")),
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
            let min_valid = if clock == ClockDiscipline::StrictTicks { 1 } else { 0 };
            let max_valid = (current_ts as i128) - (i64::MIN as i128);
            let age = (r.min_age as i128).max(min_valid).min(max_valid);
            ((current_ts as i128) - age).clamp(i64::MIN as i128, i64::MAX as i128) as i64
        }
        Tier2Bucket::FutureArrival => current_ts.saturating_add(1),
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
        let ev = build_event_from_slot(
            ts,
            &sv.event_slot,
            extracted,
            Some(cedar),
            universe,
            vs,
            mirror,
            is_cur,
        )?;
        events.push(ev);
    }
    Ok(events)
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
        let val = decode_tracked_field_value(&fv.sort, &fv.val_var, fv.ty_var.as_deref(), extracted);
        insert_nested_path(&mut logged, path, val);
    }
    // 当前决策步先从未被 tracked_fields 覆盖的 request_context 复制缺失的 required 输入字段，保持与上下文一致。
    if is_current
        && let Some(c) = cedar
    {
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
    Ok(assemble_event(ts, sig, logged, cedar, mirror, is_current))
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

fn assemble_event(
    ts: i64,
    sig: &EventSigInfo,
    logged: BTreeMap<String, Value>,
    cedar: Option<&DecodedCedarState>,
    mirror: MirrorMode,
    is_current: bool,
) -> Event {
    let ns_refs: Vec<&str> = sig.namespace.iter().map(String::as_str).collect();
    let mut b = Event::builder_for(&ns_refs, &sig.action, &sig.kind).timestamp(ts);

    if is_current
        && let Some(c) = cedar
    {
        b = b
            .principal_for(&c.principal.0, &c.principal.1)
            .resource_for(&c.resource.0, &c.resource.1);
        for (k, v) in &c.request_context {
            b = b.request_context_field(k, v.clone());
        }
        for ((ety, eid), (attrs, parents)) in &c.entities {
            b = b.entity_for(
                ety,
                eid,
                attrs.iter().map(|(k, v)| (k.as_str(), v.clone())),
            );
            if !parents.is_empty() {
                b = b.parents_for(
                    ety,
                    eid,
                    parents.iter().map(|(pt, pi)| (pt.as_str(), pi.as_str())),
                );
            }
        }
    } else if mirror != MirrorMode::Unchecked {
        // 历史事件在 Strict/Current 镜像模式下同步设置对应的 scope 与对称 context pin。
        if let Some(Value::Entity { ty, id }) = logged.get("callerPrincipal") {
            b = b.principal_for(ty, id);
        }
        if let Some(Value::Entity { ty, id }) = logged.get("callerResource") {
            b = b.resource_for(ty, id);
        }
        let mut hist_ctx: BTreeMap<String, Value> = BTreeMap::new();
        for pins in &sig.side_pins {
            for pin in pins {
                if let Some(val) = lookup_nested_path(&logged, pin.field_path()) {
                    match pin.root() {
                        EventPinRoot::Scope => match pin.target_path() {
                            [r] if r == "principal" => {
                                if let Value::Entity { ty, id } = val {
                                    b = b.principal_for(ty, id);
                                }
                            }
                            [r] if r == "resource" => {
                                if let Value::Entity { ty, id } = val {
                                    b = b.resource_for(ty, id);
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
        for (k, v) in hist_ctx {
            b = b.request_context_field(&k, v);
        }
        if sig.is_decision
            && let Some(c) = cedar
        {
            for ((ety, eid), (attrs, parents)) in &c.entities {
                b = b.entity_for(
                    ety,
                    eid,
                    attrs.iter().map(|(k, v)| (k.as_str(), v.clone())),
                );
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

    // 写入精确的 logged 字段（在 principal_for/resource_for 之后执行以兼容 Unchecked 覆盖）。
    for (k, v) in logged {
        b = b.logged_field(&k, v);
    }
    b.build()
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

pub(crate) fn lookup_nested_path<'a>(map: &'a BTreeMap<String, Value>, path: &[String]) -> Option<&'a Value> {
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
            (BTreeMap::from([("dept".to_string(), Value::String("eng".into()))]), Vec::new()),
        );
        entities.insert(
            r_key.clone(),
            (BTreeMap::from([("owner".to_string(), Value::String("sec".into()))]), Vec::new()),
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
        assert_eq!(logged.get(&segs(&["dept"])), Some(&Value::String("eng".into())));
        assert_eq!(logged.get(&segs(&["owner"])), Some(&Value::String("sec".into())));
        assert!(!logged.contains_key(&segs(&["nick"])));
    }
}
