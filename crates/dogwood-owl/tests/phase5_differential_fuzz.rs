//! Phase 5 双层差分模糊压测与四重健全性验真套件（F1–F8 全片段覆盖）。
//!
//! - 第一层：默认 `cargo test` 执行的快速全片段回归套件（F1–F8 共 ~720 条随机对抗迹）。
//! - 第二层：`#[ignore]` 标记的发布级 **6,400 条** 可复现固定种子差分压测（F1–F8 各 800 条），
//!   自动导出 `docs/benchmarks/phase5-fuzz-summary.json`（含 `fragment_hits`、四重神谕计数、git commit 与 cvc5 版本）。
//!
//! 四重端到端健全性神谕：
//! 1. 无界 `Proved` 健全性：对抗随机迹上原生 `dogwood_language::Authorizer` 零违例；
//! 2. `Counterexample` 回放精确性：`WitnessStatus::VerifiedReplay` 独立重放零失配；
//! 3. 跨引擎 Cedar 红线过近似：仅从 `SigmaKind::Cond` / `SigmaKind::May` 导出（严禁 `SigmaKind::Zero`），
//!    经原生 `cedar_policy::Authorizer` 在完整实体存储与 `Entities::empty()` 上双向核验；
//! 4. 跨层一致性：强制 `Tier3BoundedK(6)` 若检出原生 `VerifiedReplay` 反例，全栈 Tier-1/Tier-2 绝不可返回无界 `Proved`。

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::Instant;

use cedar_policy::{
    Authorizer as CedarAuthorizer, Decision as CedarDecision, Entities as CedarEntities, EntityUid,
    PolicySet as CedarPolicySet,
};
use dogwood_language::{
    Authorizer, Event, LoweredPolicySet, PolicySchema, ProviderDeclarations, ServiceSchema, Value,
};
use dogwood_owl::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, QuotaRuleConfig,
    ResourcePerimeter, StaticExemptionDecl, check_data_perimeter, run_static_defect_checks,
};
use dogwood_owl::report::{DefectKind, PerimeterDimension, Severity};
use dogwood_owl::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SigmaKind, SummaryCube, export_ceiling,
    export_static_projection_ceiling, summarize_access,
};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, ComparisonReport, CompiledDogwoodBundle,
    DecidableFragment, DecisionKind, DecisionMode, DeploymentSchedule, EngineMode, MirrorMode,
    ProofScope, ProviderModelTier, QueryDomain, Tier2Config, TierLevel, TraceWitness,
    WitnessStatus, apply_decision_mode, check_always_denies, check_disjoint, check_equivalent,
    check_implies, check_never_errors, classify_bundle, solve_cross_partition_bleed,
};
use serde::Serialize;

const MASTER_SEED: u64 = 0x5A5E_2026_D060_0F05;
const FUZZ_SOLVER_TIMEOUT_MS: u64 = 60_000;

const ENTITY_TYPE_WHITELIST: [&str; 19] = [
    "Fuzz::Agent",
    "Fuzz::Account",
    "Fuzz::Org",
    "Perim::Agent",
    "Perim::Resource",
    "Perim::Org",
    "Cm::Agent",
    "Cm::Gateway",
    "Bapa::Agent",
    "Bapa::Gateway",
    "Rhai::Agent",
    "Rhai::Gateway",
    "Rhai::User",
    "Rhai::Doc",
    "Hier::User",
    "Hier::Team",
    "Hier::Org",
    "Hier::Role",
    "Hier::Resource",
];

fn fuzz_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: FUZZ_SOLVER_TIMEOUT_MS,
        ..AnalysisConfig::default()
    }
}

/// 固定种子 SplitMix64 伪随机数发生器（确定性可复现，零额外依赖）。
#[derive(Clone)]
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n
    }

    fn range_usize(&mut self, lo: usize, hi_inclusive: usize) -> usize {
        lo + self.below((hi_inclusive - lo + 1) as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len() as u64) as usize]
    }
}

#[derive(Debug, Default, Serialize)]
struct FamilyReport {
    id: String,
    name: String,
    traces: usize,
    submitted_events: usize,
    solver_invocations: usize,
    counterexamples_detected: usize,
    verified_witnesses_checked: usize,
    soundness_mismatches: usize,
    sa_coverage_misses: usize,
    unreproducible_witnesses: usize,
    ceiling_oracle_checks: usize,
    ceiling_oracle_mismatches: usize,
    cross_tier_checks: usize,
    cross_tier_mismatches: usize,
    fragment_hits: BTreeMap<String, usize>,
    elapsed_ms: u64,
}

impl FamilyReport {
    fn bump_fragment(&mut self, key: &str) {
        *self.fragment_hits.entry(key.to_string()).or_default() += 1;
    }

    fn record_classification(&mut self, bundle: &CompiledDogwoodBundle, cfg: &AnalysisConfig) {
        if let Ok(cert) = classify_bundle(bundle, cfg) {
            let label = match cert.fragment {
                Some(DecidableFragment::FlatMultiplicity) => "FlatMultiplicity",
                Some(DecidableFragment::BapaDistinct { .. }) => "BapaDistinct",
                Some(DecidableFragment::SmallTraceMem0 { .. }) => "SmallTraceMem0",
                Some(DecidableFragment::PropositionalClockMonitor { .. }) => {
                    "PropositionalClockMonitor"
                }
                Some(DecidableFragment::ParikhTerminal { .. }) => "ParikhTerminal",
                Some(DecidableFragment::PropositionalAutomaton) => "PropositionalAutomaton",
                Some(DecidableFragment::HorizonDensityBounded { .. }) => "HorizonDensityBounded",
                None => match cert.tier {
                    TierLevel::Tier0ZeroHistory => "Tier0ZeroHistory",
                    TierLevel::Tier1AbstractOver => "Tier1AbstractOver",
                    TierLevel::Tier2ExactDecidable => "Tier2Other",
                    TierLevel::Tier3BoundedK(_) => "Tier3BoundedK",
                },
            };
            self.bump_fragment(label);
        }
    }
}

#[derive(Debug, Serialize)]
struct FuzzSummary {
    seed: u64,
    git_commit: String,
    solver_version: String,
    rustc_version: String,
    os: String,
    arch: String,
    timestamp_utc: String,
    total_traces: usize,
    total_submitted_events: usize,
    total_solver_invocations: usize,
    soundness_mismatches: usize,
    sa_coverage_misses: usize,
    unreproducible_witnesses: usize,
    verified_witnesses_checked: usize,
    ceiling_oracle_checks: usize,
    ceiling_oracle_mismatches: usize,
    cross_tier_checks: usize,
    cross_tier_mismatches: usize,
    f5_clock_monitor_hits: usize,
    f6_bapa_hits: usize,
    f7_pure_rhai_hits: usize,
    f8_live_update_hits: usize,
    fragment_hits: BTreeMap<String, usize>,
    elapsed_ms: u64,
    families: Vec<FamilyReport>,
}

fn command_stdout(cmd: &mut Command) -> String {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "unavailable".into())
}

// ---------------------------------------------------------------------------
// 通用编译、见证重放与四重神谕辅助函数
// ---------------------------------------------------------------------------

fn compile_inline(
    schema_src: &str,
    events_src: &str,
    policy_src: &str,
    providers_json: Option<&str>,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let pol = PolicySchema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("PolicySchema 解析失败: {e}\n{schema_src}"));
    let mut b = ServiceSchema::builder().event_schema_str(events_src);
    if let Some(raw) = providers_json {
        let decls = ProviderDeclarations::from_json(raw)
            .unwrap_or_else(|e| panic!("Provider JSON 解析失败: {e}\n{raw}"));
        b = b.providers(decls);
    }
    let svc = b
        .build()
        .unwrap_or_else(|e| panic!("ServiceSchema 构建失败: {e}\n{events_src}"));
    CompiledDogwoodBundle::from_source(policy_src, &svc, &pol, cfg)
        .unwrap_or_else(|e| panic!("策略编译失败: {e}\n{policy_src}"))
}

const CORE_EVENTS_PINNED: &str = r#"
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

const CORE_EVENTS_UNPINNED_SESSION: &str = r#"
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    sessionId: String,
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    sessionId: String,
}
event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    sessionId: String,
}
"#;

const UNPINNED_NOTICE_EVENTS: &str = r#"max_window = 24h
decision event <A>::request {
    ...inputs(A),
}
event <A>::notice {
    ...inputs(A),
}
"#;

const PINNED_PRINCIPAL_EVENTS: &str = r#"max_window = 24h
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}
event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}
"#;

const SAME_MIRROR_SOURCE_EVENTS: &str = r#"max_window = 24h
decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin actor: principalType(A) = principal,
}
event <A>::notice {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin actor: principalType(A) = principal,
}
"#;

const CORE_SCHEMA: &str = r#"
namespace Fuzz {
    entity Agent;
    entity Account;
    action "Login" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { sessionId: String, input: { user: String } },
    };
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { sessionId: String, input: { user: String, limit: Long } },
    };
    action "Revoke" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { sessionId: String, input: { user: String } },
    };
    action "Transfer" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: {
            sessionId: String,
            input: { user: String, amount: Long, tier: String, bonus?: Long },
            output?: { status: String },
        },
    };
    action "Scan" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: {
            sessionId: String,
            input: { payload: String, amount: Long },
            output?: { flagged: Bool },
        },
    };
}
"#;

const RHAI_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Risk::Score": {
      "argumentTypes": [{ "paramType": "string" }],
      "outputType": {
        "paramType": "record",
        "fields": { "score": { "paramType": "decimal" } },
        "required": ["score"]
      },
      "availableMethods": {
        "at": {
          "argumentTypes": [{ "paramType": "decimal" }],
          "outputType": { "paramType": "bool" }
        }
      },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(payload) {\n  if type_of(payload) == \"()\" { return #{ score: parse_decimal(\"-1.0\") }; }\n  let score = if payload.contains(\"SECRET\") { parse_decimal(\"0.90\") } else if payload.contains(\"WARN\") { parse_decimal(\"0.50\") } else { parse_decimal(\"0.10\") };\n  #{ score: score }\n}\nfn at(o, target) {\n  if type_of(target) == \"()\" { return false; }\n  o.score == target\n}"
      }
    }
  }
}"#;

fn compile_core(
    policy_src: &str,
    pinned_session: bool,
    with_rhai: bool,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let ev_src = if pinned_session {
        CORE_EVENTS_PINNED
    } else {
        CORE_EVENTS_UNPINNED_SESSION
    };
    compile_inline(
        CORE_SCHEMA,
        ev_src,
        policy_src,
        with_rhai.then_some(RHAI_PROVIDERS_JSON),
        cfg,
    )
}

fn split_uid(raw: &str) -> (String, String) {
    let uid = EntityUid::from_str(raw).unwrap_or_else(|e| panic!("非法 EntityUid `{raw}`: {e}"));
    (
        uid.type_name().to_string(),
        uid.id().unescaped().to_string(),
    )
}

fn json_to_value(j: &serde_json::Value) -> Value {
    match j {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => Value::Int(n.as_i64().expect("见证整数在 i64 范围")),
        serde_json::Value::String(s) => {
            if let Ok(uid) = EntityUid::from_str(s) {
                let ty = uid.type_name().to_string();
                if ENTITY_TYPE_WHITELIST.contains(&ty.as_str()) {
                    return Value::Entity {
                        ty,
                        id: uid.id().unescaped().to_string(),
                    };
                }
            }
            Value::String(s.clone())
        }
        serde_json::Value::Array(xs) => Value::Array(xs.iter().map(json_to_value).collect()),
        serde_json::Value::Object(map) => Value::Object(
            map.iter()
                .map(|(k, v)| (k.clone(), json_to_value(v)))
                .collect(),
        ),
    }
}

fn rebuild_witness_events(witness: &TraceWitness) -> Vec<Event> {
    let last_idx = witness.events.len().saturating_sub(1);
    witness
        .events
        .iter()
        .enumerate()
        .map(|(idx, we)| {
            let (act_ty, act_id) = split_uid(&we.action);
            let ns: Vec<&str> = act_ty.split("::").collect();
            let mut b = Event::builder_for(&ns, &act_id, &we.kind).timestamp(we.timestamp);
            if let Some(p) = &we.principal {
                let (pty, pid) = split_uid(p);
                b = b.principal_for(&pty, &pid);
            }
            if let Some(r) = &we.resource {
                let (rty, rid) = split_uid(r);
                b = b.resource_for(&rty, &rid);
            }
            if let Some(map) = we.request_context.as_object() {
                for (k, v) in map {
                    b = b.request_context_field(k, json_to_value(v));
                }
            }
            if idx == last_idx || we.kind == "request" {
                for ent in &witness.entities {
                    let (ety, eid) = split_uid(&ent.uid);
                    let attrs: Vec<(String, Value)> = ent
                        .attrs
                        .as_object()
                        .map(|m| {
                            m.iter()
                                .map(|(k, v)| (k.clone(), json_to_value(v)))
                                .collect()
                        })
                        .unwrap_or_default();
                    b = b.entity_for(
                        &ety,
                        &eid,
                        attrs.iter().map(|(k, v)| (k.as_str(), v.clone())),
                    );
                    if !ent.parents.is_empty() {
                        let ps: Vec<(String, String)> =
                            ent.parents.iter().map(|p| split_uid(p)).collect();
                        b = b.parents_for(
                            &ety,
                            &eid,
                            ps.iter().map(|(t, i)| (t.as_str(), i.as_str())),
                        );
                    }
                }
            }
            if let Some(map) = we.logged.as_object() {
                for (k, v) in map {
                    b = b.logged_field(k, json_to_value(v));
                }
            }
            b.build()
        })
        .collect()
}

struct ReplayOutcome {
    decision: DecisionKind,
    rules: Vec<String>,
    errors: Vec<String>,
    mask: Vec<bool>,
}

fn replay_side_with_update(
    initial: &LoweredPolicySet,
    switch_to: Option<(&LoweredPolicySet, usize)>,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Option<ReplayOutcome> {
    let mirror = cfg.mirror.as_mirror_rule();
    let mut b = Authorizer::builder(initial.clone()).mirror_rule(mirror);
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建独立 Authorizer");
    let mut active = initial;
    let switch_point = switch_to.and_then(|(_, t)| (t < events.len()).then_some(t));
    let mut mask = Vec::with_capacity(events.len());
    let mut last_resp = None;
    for (step, ev) in events.iter().enumerate() {
        if switch_point == Some(step)
            && let Some((new_pol, _)) = switch_to
        {
            az.update_policies(new_pol.clone()).ok()?;
            active = new_pol;
        }
        match az.submit(ev) {
            Ok(None) => mask.push(true),
            Err(_) => mask.push(false),
            Ok(Some(resp)) => {
                mask.push(active.check_event_conformance(ev, mirror).is_ok());
                if step == events.len() - 1 {
                    last_resp = Some(resp);
                }
            }
        }
    }
    let resp = last_resp?;
    let (decision, errors) = apply_decision_mode(&resp, cfg.decision_mode);
    let mut rules: Vec<String> = resp
        .diagnostics()
        .reason()
        .map(|r| r.cedar_policy_id.clone())
        .collect();
    if cfg.decision_mode == DecisionMode::HostStrict && !errors.is_empty() {
        rules.clear();
    }
    Some(ReplayOutcome {
        decision,
        rules,
        errors,
        mask,
    })
}

fn replay_side(
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Option<ReplayOutcome> {
    replay_side_with_update(lowered, None, events, partitioned, cfg)
}

fn clock_ok(events: &[Event], clock: ClockDiscipline) -> bool {
    events.windows(2).all(|w| match clock {
        ClockDiscipline::Arrival => true,
        ClockDiscipline::Nondecreasing => w[0].timestamp() <= w[1].timestamp(),
        ClockDiscipline::StrictTicks => w[0].timestamp() < w[1].timestamp(),
    })
}

fn verify_witness(
    witness: &TraceWitness,
    sides: &[(&LoweredPolicySet, bool)],
    cfg: &AnalysisConfig,
) -> bool {
    if witness.status != WitnessStatus::VerifiedReplay || sides.len() != witness.verdicts.len() {
        return false;
    }
    let events = rebuild_witness_events(witness);
    if !clock_ok(&events, cfg.clock) {
        return false;
    }
    sides.iter().enumerate().all(|(i, (lowered, part))| {
        let Some(actual) = replay_side(lowered, &events, *part, cfg) else {
            return false;
        };
        let exp = &witness.verdicts[i];
        let (mut ar, mut er) = (actual.rules, exp.determining_rules.clone());
        ar.sort();
        er.sort();
        let (mut ae, mut ee) = (actual.errors, exp.errors.clone());
        ae.sort();
        ee.sort();
        actual.decision == exp.decision && ar == er && ae == ee && actual.mask == exp.ingested_mask
    })
}

fn verify_live_update_witness(
    witness: &TraceWitness,
    new_lowered: &LoweredPolicySet,
    old_lowered: &LoweredPolicySet,
    partitioned: bool,
    switch_at: usize,
    cfg: &AnalysisConfig,
) -> bool {
    if witness.status != WitnessStatus::VerifiedReplay || witness.verdicts.len() != 2 {
        return false;
    }
    let events = rebuild_witness_events(witness);
    if !clock_ok(&events, cfg.clock) {
        return false;
    }
    let Some(live) = replay_side_with_update(
        old_lowered,
        Some((new_lowered, switch_at)),
        &events,
        partitioned,
        cfg,
    ) else {
        return false;
    };
    let Some(base) = replay_side(old_lowered, &events, partitioned, cfg) else {
        return false;
    };
    live.decision == witness.verdicts[0].decision
        && base.decision == witness.verdicts[1].decision
        && live.mask == witness.verdicts[0].ingested_mask
        && base.mask == witness.verdicts[1].ingested_mask
}

fn logged_field_val<'a>(ev: &'a Event, path: &[&str]) -> Option<&'a Value> {
    ev.logged_leaves().into_iter().find_map(|(p, v)| {
        (p.len() == path.len() && p.iter().zip(path).all(|(a, b)| a == b) && !v.is_null())
            .then_some(v)
    })
}

fn verify_bleed_witness(
    witness: &TraceWitness,
    lowered: &LoweredPolicySet,
    keys: &[&[&str]],
    cfg: &AnalysisConfig,
) -> bool {
    if witness.status != WitnessStatus::VerifiedReplay || witness.verdicts.len() != 2 {
        return false;
    }
    let events = rebuild_witness_events(witness);
    let Some(cur) = events.last() else {
        return false;
    };
    let mut iso: Vec<Event> = events[..events.len() - 1]
        .iter()
        .filter(|ev| {
            keys.iter()
                .all(|k| logged_field_val(ev, k) == logged_field_val(cur, k))
        })
        .cloned()
        .collect();
    iso.push(cur.clone());
    let part = cfg.engine_mode == EngineMode::Partitioned;
    let (Some(r_full), Some(r_iso)) = (
        replay_side(lowered, &events, part, cfg),
        replay_side(lowered, &iso, part, cfg),
    ) else {
        return false;
    };
    r_full.decision == witness.verdicts[0].decision
        && r_iso.decision == witness.verdicts[1].decision
        && r_full.decision != r_iso.decision
}

fn submit_all_steps(
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Vec<Option<(DecisionKind, Vec<String>)>> {
    let mut b = Authorizer::builder(lowered.clone()).mirror_rule(cfg.mirror.as_mirror_rule());
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建逐事件 Authorizer");
    events
        .iter()
        .map(|ev| match az.submit(ev) {
            Ok(Some(resp)) => Some(apply_decision_mode(&resp, cfg.decision_mode)),
            _ => None,
        })
        .collect()
}

fn submit_live_update_steps(
    new_lowered: &LoweredPolicySet,
    old_lowered: &LoweredPolicySet,
    switch_at: usize,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Vec<Option<(DecisionKind, Vec<String>)>> {
    let mut b = Authorizer::builder(old_lowered.clone()).mirror_rule(cfg.mirror.as_mirror_rule());
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建 LiveUpdate Authorizer");
    let switch_point = (switch_at < events.len()).then_some(switch_at);
    events
        .iter()
        .enumerate()
        .map(|(step, ev)| {
            if switch_point == Some(step) {
                az.update_policies(new_lowered.clone())
                    .expect("LiveUpdate update_policies 成功");
            }
            match az.submit(ev) {
                Ok(Some(resp)) => Some(apply_decision_mode(&resp, cfg.decision_mode)),
                _ => None,
            }
        })
        .collect()
}

fn check_witness_recorded(
    rep: &mut FamilyReport,
    w: &TraceWitness,
    sides: &[(&LoweredPolicySet, bool)],
    cfg: &AnalysisConfig,
) {
    rep.counterexamples_detected += 1;
    if w.status == WitnessStatus::VerifiedReplay {
        rep.verified_witnesses_checked += 1;
        if !verify_witness(w, sides, cfg) {
            rep.unreproducible_witnesses += 1;
        }
    }
}

/// 校验 frozen contract #2：`passed` 仅在全部环境为无界全局证明时为 `true`；
/// 若全部环境为 `Proved` 但存在有界/域收窄/ContractOverApprox，须满足 `!passed && inconclusive`。
fn assert_comparison_contract(rep: &ComparisonReport, label: &str) {
    let all_unbounded_global = !rep.env_outcomes.is_empty()
        && rep.env_outcomes.iter().all(|e| {
            matches!(
                &e.outcome,
                CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
            )
        });
    assert_eq!(
        rep.passed, all_unbounded_global,
        "{label}: passed 必须严格等价于全环境无界全局证明: {rep}"
    );
    if rep.all_proved_allowing_bounded() && !all_unbounded_global {
        assert!(
            !rep.passed && rep.inconclusive,
            "{label}: 有界/域收窄/契约上界比较须置 passed=false, inconclusive=true: {rep}"
        );
    }
}

/// Oracle 3 辅助：仅从无界 `SigmaKind::May` / `SigmaKind::Cond`（严禁 `SigmaKind::Zero`）导出 Cedar 红线策略集。
fn export_sound_ceiling_pset(results: &[AccessSummaryResult]) -> Option<CedarPolicySet> {
    if results.is_empty() {
        return None;
    }
    let all_ok = results.iter().all(|r| {
        matches!(r.sigma_kind, SigmaKind::May | SigmaKind::Cond)
            && r.single_parent_axioms.is_empty()
            && r.proof_scope
                .as_ref()
                .is_none_or(ProofScope::is_unbounded_global_proof)
    });
    if !all_ok {
        return None;
    }
    let src = if results.iter().all(|r| r.sigma_kind == SigmaKind::May) {
        export_ceiling(results).expect("无界 Sigma_may 红线导出必须成功")
    } else {
        export_static_projection_ceiling(results).expect("无界 Sigma_cond 静态投影红线导出必须成功")
    };
    Some(CedarPolicySet::from_str(&src).expect("导出红线必须可解析为 Cedar PolicySet"))
}

/// Oracle 3 核验：对原生 Dogwood 返回 `Allow` 的决策步，验证 Cedar 红线在相同实体存储（以及可选 `Entities::empty()`）上同样返回 `Allow`。
fn check_ceiling_oracle_step(
    rep: &mut FamilyReport,
    lowered: &LoweredPolicySet,
    ev: &Event,
    dogwood_decision: DecisionKind,
    ceiling_pset: &CedarPolicySet,
    also_check_empty_entities: bool,
) {
    if dogwood_decision != DecisionKind::Allow {
        return;
    }
    let Ok((req, entities)) = lowered.decision_request(ev) else {
        return;
    };
    let auth = CedarAuthorizer::new();
    rep.ceiling_oracle_checks += 1;
    if auth.is_authorized(&req, ceiling_pset, &entities).decision() != CedarDecision::Allow {
        rep.ceiling_oracle_mismatches += 1;
        rep.soundness_mismatches += 1;
    }
    if also_check_empty_entities {
        rep.ceiling_oracle_checks += 1;
        if auth
            .is_authorized(&req, ceiling_pset, &CedarEntities::empty())
            .decision()
            != CedarDecision::Allow
        {
            rep.ceiling_oracle_mismatches += 1;
            rep.soundness_mismatches += 1;
        }
    }
}

/// Oracle 4 辅助：强制 `Tier3BoundedK(6)` 若找到 `VerifiedReplay` 反例，全栈 Tier-1/2 绝不可返回无界 `Proved`。
async fn check_cross_tier_always_denies(
    rep: &mut FamilyReport,
    bundle: &CompiledDogwoodBundle,
    full_outcome: &CheckOutcome,
    full_cfg: &AnalysisConfig,
) {
    let bmc_cfg = AnalysisConfig {
        max_history_k: 6,
        tier2: Tier2Config {
            enable_bapa_distinct: false,
            enable_clock_monitor: false,
            mem0_complete_k_cap: 0,
            ..full_cfg.tier2.clone()
        },
        ..full_cfg.clone()
    };
    rep.cross_tier_checks += 1;
    rep.solver_invocations += 1;
    if let Ok(CheckOutcome::Counterexample { witness }) =
        check_always_denies(bundle, &bmc_cfg).await
        && witness.status == WitnessStatus::VerifiedReplay
        && matches!(full_outcome, CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof())
    {
        rep.cross_tier_mismatches += 1;
        rep.soundness_mismatches += 1;
    }
}

/// Oracle 4 辅助（双策略 `implies`）。
async fn check_cross_tier_implies(
    rep: &mut FamilyReport,
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    full_report: &ComparisonReport,
    full_cfg: &AnalysisConfig,
) {
    let bmc_cfg = AnalysisConfig {
        max_history_k: 6,
        tier2: Tier2Config {
            enable_bapa_distinct: false,
            enable_clock_monitor: false,
            mem0_complete_k_cap: 0,
            ..full_cfg.tier2.clone()
        },
        ..full_cfg.clone()
    };
    rep.cross_tier_checks += 1;
    rep.solver_invocations += 1;
    if let Ok(bmc_rep) = check_implies(lhs, rhs, schedule, &bmc_cfg).await {
        let bmc_has_real_ce = bmc_rep.env_outcomes.iter().any(|e| {
            matches!(
                &e.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            )
        });
        if bmc_has_real_ce && full_report.passed {
            rep.cross_tier_mismatches += 1;
            rep.soundness_mismatches += 1;
        }
    }
}

const PRINCIPALS: [&str; 4] = ["alice", "bob", "carol", "vip"];
const RESOURCES: [&str; 2] = ["acct-a", "acct-b"];
const SESSIONS: [&str; 3] = ["s0", "s1", "s2"];
const TIERS: [&str; 3] = ["gold", "silver", "guest"];
const PAYLOADS: [&str; 5] = [
    "SECRET token",
    "WARN draft",
    "benign note",
    "SECRET report",
    "",
];
const AMOUNTS: [i64; 8] = [0, 100, 250, 499, 500, 999, 1000, 5000];
const EXTREME_AMOUNTS: [i64; 5] = [i64::MAX, i64::MIN, i64::MAX - 5, -17, 1];

#[derive(Clone, Copy)]
struct TraceGenOpts {
    min_len: usize,
    max_len: usize,
    clock: ClockDiscipline,
    mirror: MirrorMode,
    extreme_amounts: bool,
    end_action: &'static str,
    step_span: u64,
    include_scan: bool,
}

#[allow(clippy::too_many_arguments)]
fn make_core_event(
    ts: i64,
    action: &str,
    kind: &str,
    principal: &str,
    logged_principal: &str,
    resource: &str,
    session: &str,
    input: Value,
    output: Option<Value>,
    omit_ctx_session: bool,
    seq: usize,
) -> Event {
    let mut b = Event::builder_for(&["Fuzz", "Action"], action, kind)
        .timestamp(ts)
        .principal_for("Fuzz::Agent", principal)
        .resource_for("Fuzz::Account", resource);
    if !omit_ctx_session || kind == "request" {
        b = b.request_context_field("sessionId", Value::String(session.into()));
    }
    if kind == "request" {
        b = b.request_context_field("input", input.clone());
    }
    b = b
        .logged_field("input", input)
        .logged_field(
            "callerPrincipal",
            Value::Entity {
                ty: "Fuzz::Agent".into(),
                id: logged_principal.into(),
            },
        )
        .logged_field(
            "callerResource",
            Value::Entity {
                ty: "Fuzz::Account".into(),
                id: resource.into(),
            },
        )
        .logged_field("requestId", Value::String(format!("req-{seq}")))
        .logged_field("sessionId", Value::String(session.into()));
    if let Some(out) = output {
        b = b.logged_field("output", out);
    }
    b.build()
}

fn next_timestamp(rng: &mut Rng, prev: i64, idx: usize, clock: ClockDiscipline, span: u64) -> i64 {
    match clock {
        ClockDiscipline::Arrival => rng.below(span.saturating_mul(4).max(10)) as i64,
        ClockDiscipline::Nondecreasing => {
            if idx == 0 {
                rng.below(50) as i64
            } else {
                prev + rng.below(span + 1) as i64
            }
        }
        ClockDiscipline::StrictTicks => {
            if idx == 0 {
                rng.below(50) as i64
            } else {
                prev + 1 + rng.below(span.max(1)) as i64
            }
        }
    }
}

fn gen_core_trace(rng: &mut Rng, opts: TraceGenOpts) -> Vec<Event> {
    let len = rng.range_usize(opts.min_len, opts.max_len);
    let mut events = Vec::with_capacity(len);
    let mut ts = 0i64;
    let mut seq = 0usize;
    while events.len() < len {
        let is_last = events.len() + 1 == len;
        ts = next_timestamp(rng, ts, events.len(), opts.clock, opts.step_span);
        let p = *rng.pick(&PRINCIPALS);
        let lp = if !is_last && opts.mirror == MirrorMode::Unchecked && rng.below(3) == 0 {
            *rng.pick(&PRINCIPALS)
        } else {
            p
        };
        let r = *rng.pick(&RESOURCES);
        let s = *rng.pick(&SESSIONS);
        let omit_sess = opts.mirror == MirrorMode::Current && rng.below(3) == 0;
        let amt = if opts.extreme_amounts && rng.below(3) == 0 {
            *rng.pick(&EXTREME_AMOUNTS)
        } else {
            *rng.pick(&AMOUNTS)
        };
        let (action, kind, input, emit_resp) = if is_last {
            if opts.end_action == "Scan" {
                let pl = *rng.pick(&PAYLOADS);
                let inp = Value::Object(BTreeMap::from([
                    ("payload".into(), Value::String(pl.into())),
                    ("amount".into(), Value::Int(amt)),
                ]));
                ("Scan", "request", inp, false)
            } else {
                let mut m = BTreeMap::from([
                    ("user".into(), Value::String(p.into())),
                    ("amount".into(), Value::Int(amt)),
                    ("tier".into(), Value::String((*rng.pick(&TIERS)).into())),
                ]);
                if rng.below(2) == 0 {
                    m.insert("bonus".into(), Value::Int(amt));
                }
                ("Transfer", "request", Value::Object(m), false)
            }
        } else {
            let pick = rng.below(if opts.include_scan { 6 } else { 5 });
            match pick {
                0 => (
                    "Login",
                    "notice",
                    Value::Object(BTreeMap::from([("user".into(), Value::String(p.into()))])),
                    false,
                ),
                1 => (
                    "Approve",
                    "notice",
                    Value::Object(BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("limit".into(), Value::Int(*rng.pick(&AMOUNTS))),
                    ])),
                    false,
                ),
                2 => (
                    "Revoke",
                    "notice",
                    Value::Object(BTreeMap::from([("user".into(), Value::String(p.into()))])),
                    false,
                ),
                3 => (
                    "Approve",
                    "request",
                    Value::Object(BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("limit".into(), Value::Int(*rng.pick(&AMOUNTS))),
                    ])),
                    false,
                ),
                4 => {
                    let mut m = BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("amount".into(), Value::Int(amt)),
                        ("tier".into(), Value::String((*rng.pick(&TIERS)).into())),
                    ]);
                    if rng.below(2) == 0 {
                        m.insert("bonus".into(), Value::Int(amt));
                    }
                    (
                        "Transfer",
                        "request",
                        Value::Object(m),
                        events.len() + 2 < len && rng.below(2) == 0,
                    )
                }
                _ => {
                    let pl = *rng.pick(&PAYLOADS);
                    (
                        "Scan",
                        "request",
                        Value::Object(BTreeMap::from([
                            ("payload".into(), Value::String(pl.into())),
                            ("amount".into(), Value::Int(amt)),
                        ])),
                        events.len() + 2 < len && rng.below(2) == 0,
                    )
                }
            }
        };
        events.push(make_core_event(
            ts,
            action,
            kind,
            p,
            lp,
            r,
            s,
            input.clone(),
            None,
            omit_sess,
            seq,
        ));
        if emit_resp {
            ts = next_timestamp(rng, ts, events.len(), opts.clock, opts.step_span.min(10));
            let out = if action == "Scan" {
                Value::Object(BTreeMap::from([("flagged".into(), Value::Bool(false))]))
            } else {
                Value::Object(BTreeMap::from([(
                    "status".into(),
                    Value::String("ok".into()),
                )]))
            };
            events.push(make_core_event(
                ts,
                action,
                "response",
                p,
                lp,
                r,
                s,
                input,
                Some(out),
                omit_sess,
                seq,
            ));
        }
        seq += 1;
    }
    events
}

// ---------------------------------------------------------------------------
// 分层抽象覆盖判定与 M1 反链校验
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum StaticAttr {
    Int(i64),
    Str(String),
}

#[derive(Debug, Clone)]
struct StaticCoord {
    action: String,
    principal: String,
    resource: String,
    attrs: BTreeMap<String, StaticAttr>,
}

fn static_coord_from_event(ev: &Event) -> StaticCoord {
    let mut attrs = BTreeMap::new();
    for (path, val) in ev.logged_leaves() {
        if path.first().map(String::as_str) == Some("input") && !val.is_null() {
            let key = format!("context.{}", path.join("."));
            match val {
                Value::Int(n) => {
                    attrs.insert(key, StaticAttr::Int(*n));
                }
                Value::String(s) => {
                    attrs.insert(key, StaticAttr::Str(s.clone()));
                }
                _ => {}
            }
        }
    }
    let principal = logged_field_val(ev, &["callerPrincipal"])
        .and_then(|v| match v {
            Value::Entity { ty, id } => Some(format!("{ty}::\"{id}\"")),
            _ => None,
        })
        .unwrap_or_default();
    let resource = logged_field_val(ev, &["callerResource"])
        .and_then(|v| match v {
            Value::Entity { ty, id } => Some(format!("{ty}::\"{id}\"")),
            _ => None,
        })
        .unwrap_or_default();
    let action = if ev.namespace().is_empty() {
        ev.action().to_string()
    } else {
        format!("{}::\"{}\"", ev.namespace().join("::"), ev.action())
    };
    StaticCoord {
        action,
        principal,
        resource,
        attrs,
    }
}

fn label_matches(key: &str, label: &str, req: &StaticCoord, eqs: &BTreeSet<String>) -> bool {
    if label == "any" {
        return true;
    }
    if key == "action" {
        return label == req.action;
    }
    if key == "principal" || key == "resource" {
        let val = if key == "principal" {
            &req.principal
        } else {
            &req.resource
        };
        if let Some(uid) = label.strip_prefix("== ") {
            return uid == val;
        }
        return label == "other" && !eqs.contains(val);
    }
    let Some(attr) = req.attrs.get(key) else {
        return label == "absent";
    };
    match attr {
        StaticAttr::Int(v) => {
            if let Some(n) = label.strip_prefix("< ") {
                return *v < n.parse::<i64>().expect("整数上界");
            }
            if let Some(n) = label.strip_prefix(">= ") {
                return *v >= n.parse::<i64>().expect("整数下界");
            }
            if let Some(n) = label.strip_prefix("== ") {
                return *v == n.parse::<i64>().expect("整数等值");
            }
            if let Some(body) = label.strip_prefix('[').and_then(|s| s.strip_suffix(')')) {
                let (lo, hi) = body.split_once(", ").expect("区间标签");
                return *v >= lo.parse::<i64>().expect("lo") && *v < hi.parse::<i64>().expect("hi");
            }
            panic!("未识别整数标签: {key} -> {label}");
        }
        StaticAttr::Str(s) => {
            if let Some(q) = label.strip_prefix("== ") {
                return q.strip_prefix('"').and_then(|t| t.strip_suffix('"')) == Some(s.as_str());
            }
            if label == "other" {
                return !eqs.contains(&format!("\"{s}\""));
            }
            panic!("未识别字符串标签: {key} -> {label}");
        }
    }
}

fn cube_covers_static(
    cube: &SummaryCube,
    req: &StaticCoord,
    eqs: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    let empty = BTreeSet::new();
    cube.static_predicates
        .iter()
        .all(|(k, l)| label_matches(k, l, req, eqs.get(k).unwrap_or(&empty)))
}

fn summary_covers(
    results: &[AccessSummaryResult],
    req: &StaticCoord,
    eqs: &BTreeMap<String, BTreeSet<String>>,
) -> bool {
    results
        .iter()
        .filter(|r| r.env.action == req.action)
        .flat_map(|r| r.cubes.iter())
        .any(|c| cube_covers_static(c, req, eqs))
}

fn collect_eqs(
    seed_eqs: &[(&str, &[&str])],
    groups: &[&[AccessSummaryResult]],
) -> BTreeMap<String, BTreeSet<String>> {
    let mut eqs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (k, vs) in seed_eqs {
        eqs.insert(
            (*k).to_string(),
            vs.iter().map(|s| (*s).to_string()).collect(),
        );
    }
    for res_list in groups {
        for r in *res_list {
            for c in &r.cubes {
                for (k, l) in &c.static_predicates {
                    if let Some(v) = l.strip_prefix("== ")
                        && k != "action"
                        && c.status != CubeStatus::BudgetCappedOverApprox
                    {
                        eqs.entry(k.clone()).or_default().insert(v.to_string());
                    }
                }
            }
        }
    }
    eqs
}

fn has_duplicate_cubes(results: &[AccessSummaryResult]) -> bool {
    for r in results {
        let mut seen = BTreeSet::new();
        for c in &r.cubes {
            if !seen.insert((c.static_predicates.clone(), c.temporal_predicates.clone())) {
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// F1–F8 核心族群实现（支持日常快速 80–90 迹与发布级 800 迹 × 8 = 6,400 迹）
// ---------------------------------------------------------------------------

async fn run_f1_formerly_clocks_mirrors_and_sa(
    seed: u64,
    total_budget: usize,
    full_matrix: bool,
) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F1".into(),
        name: "Tier-0/1 静态 + 多窗口 formerly + forbid 遮蔽（3x3 时钟×镜像）+ SA 红线神谕".into(),
        ..FamilyReport::default()
    };
    let tight_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 1000 };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 5000 };
    "#;
    let loose_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 15m Fuzz::Action::"Approve"::notice{} };
    "#;
    let equiv_a = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            formerly within 5m Fuzz::Action::"Approve"::notice{}
            && formerly within 15m Fuzz::Action::"Approve"::notice{}
        };
    "#;
    let equiv_b = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} };
    "#;
    let disj_rhs = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 1000 };
    "#;
    let ovf_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount + 9223372036854775807 > 0 };
    "#;
    let combos: Vec<(ClockDiscipline, MirrorMode)> = if full_matrix {
        vec![
            (ClockDiscipline::Nondecreasing, MirrorMode::Strict),
            (ClockDiscipline::Nondecreasing, MirrorMode::Current),
            (ClockDiscipline::Nondecreasing, MirrorMode::Unchecked),
            (ClockDiscipline::Arrival, MirrorMode::Strict),
            (ClockDiscipline::Arrival, MirrorMode::Current),
            (ClockDiscipline::Arrival, MirrorMode::Unchecked),
            (ClockDiscipline::StrictTicks, MirrorMode::Strict),
            (ClockDiscipline::StrictTicks, MirrorMode::Current),
            (ClockDiscipline::StrictTicks, MirrorMode::Unchecked),
        ]
    } else {
        vec![
            (ClockDiscipline::Nondecreasing, MirrorMode::Strict),
            (ClockDiscipline::Arrival, MirrorMode::Current),
            (ClockDiscipline::StrictTicks, MirrorMode::Unchecked),
        ]
    };
    let mut rng = Rng(seed);

    let sa_traces = total_budget / 4;
    let matrix_traces = total_budget - sa_traces;
    let base_per_combo = matrix_traces / combos.len();
    let rem = matrix_traces % combos.len();

    for (combo_idx, (clock, mirror)) in combos.into_iter().enumerate() {
        let cfg = AnalysisConfig {
            clock,
            mirror,
            ..fuzz_config()
        };
        let tight = compile_core(tight_src, true, false, &cfg);
        let loose = compile_core(loose_src, true, false, &cfg);
        let ea = compile_core(equiv_a, true, false, &cfg);
        let eb = compile_core(equiv_b, true, false, &cfg);
        let dr = compile_core(disj_rhs, true, false, &cfg);
        let ovf = compile_core(ovf_src, true, false, &cfg);
        rep.record_classification(&tight, &cfg);

        let (r_imp, r_rev, r_eq, r_disj, r_safe, r_err) = tokio::join!(
            check_implies(&tight, &loose, DeploymentSchedule::ColdStart, &cfg),
            check_implies(&loose, &tight, DeploymentSchedule::ColdStart, &cfg),
            check_equivalent(&ea, &eb, DeploymentSchedule::ColdStart, &cfg),
            check_disjoint(&tight, &dr, DeploymentSchedule::ColdStart, &cfg),
            check_never_errors(&tight, &cfg),
            check_never_errors(&ovf, &cfg),
        );
        rep.solver_invocations += 6;
        let (r_imp, r_rev, r_eq, r_disj, r_safe, r_err) = (
            r_imp.expect("F1 imp"),
            r_rev.expect("F1 rev"),
            r_eq.expect("F1 eq"),
            r_disj.expect("F1 disj"),
            r_safe.expect("F1 safe"),
            r_err.expect("F1 err"),
        );
        assert_comparison_contract(&r_imp, "F1 imp");
        assert_comparison_contract(&r_eq, "F1 eq");
        assert_comparison_contract(&r_disj, "F1 disj");
        assert!(
            r_imp.passed && r_eq.passed && r_disj.passed,
            "F1 ({clock},{mirror}) 应无界 Proved"
        );
        assert!(!r_rev.passed, "F1 ({clock},{mirror}) 反向应产反例");
        assert!(matches!(r_safe, CheckOutcome::Proved { .. }));
        for e in &r_rev.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(loose.lowered(), false), (tight.lowered(), false)],
                    &cfg,
                );
            }
        }
        if let CheckOutcome::Counterexample { witness } = r_err {
            check_witness_recorded(&mut rep, &witness, &[(ovf.lowered(), false)], &cfg);
        } else {
            panic!("F1 ovf 应产出错误反例");
        }
        if combo_idx == 0 {
            check_cross_tier_implies(
                &mut rep,
                &tight,
                &loose,
                DeploymentSchedule::ColdStart,
                &r_imp,
                &cfg,
            )
            .await;
        }
        let n_traces = base_per_combo + usize::from(combo_idx < rem);
        for _ in 0..n_traces {
            let evs = gen_core_trace(
                &mut rng,
                TraceGenOpts {
                    min_len: 3,
                    max_len: 16,
                    clock,
                    mirror,
                    extreme_amounts: false,
                    end_action: "Transfer",
                    step_span: 240,
                    include_scan: false,
                },
            );
            rep.traces += 1;
            rep.submitted_events += evs.len();
            let st = submit_all_steps(tight.lowered(), &evs, false, &cfg);
            let sl = submit_all_steps(loose.lowered(), &evs, false, &cfg);
            let sea = submit_all_steps(ea.lowered(), &evs, false, &cfg);
            let seb = submit_all_steps(eb.lowered(), &evs, false, &cfg);
            let sdr = submit_all_steps(dr.lowered(), &evs, false, &cfg);
            for i in 0..evs.len() {
                if let (Some((dt, et)), Some((dl, _))) = (&st[i], &sl[i])
                    && (!et.is_empty()
                        || (*dt == DecisionKind::Allow && *dl != DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((da, _)), Some((db, _))) = (&sea[i], &seb[i])
                    && da != db
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((dt, _)), Some((dd, _))) = (&st[i], &sdr[i])
                    && *dt == DecisionKind::Allow
                    && *dd == DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
    }

    // 保留 SA 分层抽象 + BudgetCappedOverApprox + P0-2 SigmaKind::Zero 拒绝 + Oracle 3 红线跨引擎核验。
    let sa_cfg = fuzz_config();
    let full = AccessSummaryBudget {
        max_dims: 6,
        max_queries: 128,
        ..AccessSummaryBudget::default()
    };
    let capped = AccessSummaryBudget {
        max_dims: 6,
        max_queries: 3,
        ..AccessSummaryBudget::default()
    };
    let sa_pol = r#"
        permit(principal == Fuzz::Agent::"vip", action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.tier == "gold" && context.input.amount < 1000 };
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.tier == "silver" }
        when temporal { formerly within 10m Fuzz::Action::"Approve"::notice{} };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 500 && principal != Fuzz::Agent::"vip" };
    "#;
    let sa_bundle = compile_core(sa_pol, true, false, &sa_cfg);
    let (z, m, c, mc) = tokio::join!(
        summarize_access(&sa_bundle, SigmaKind::Zero, &full, &sa_cfg),
        summarize_access(&sa_bundle, SigmaKind::May, &full, &sa_cfg),
        summarize_access(&sa_bundle, SigmaKind::Cond, &full, &sa_cfg),
        summarize_access(&sa_bundle, SigmaKind::May, &capped, &sa_cfg),
    );
    let (z, m, c, mc) = (
        z.expect("F1 SA zero"),
        m.expect("F1 SA may"),
        c.expect("F1 SA cond"),
        mc.expect("F1 SA may_cap"),
    );
    // 契约检查 (P0-2): export_ceiling 严禁接受 SigmaKind::Zero。
    assert!(
        export_ceiling(&z).is_err(),
        "export_ceiling 必须拒绝 SigmaKind::Zero"
    );
    assert!(
        export_static_projection_ceiling(&z).is_err(),
        "export_static_projection_ceiling 必须拒绝 SigmaKind::Zero"
    );
    for grp in [&z, &m, &c, &mc] {
        rep.solver_invocations += grp.iter().map(|r| r.queries_used).sum::<usize>();
        if has_duplicate_cubes(grp) {
            rep.soundness_mismatches += 1;
        }
    }
    assert!(
        mc.iter().any(|r| r.truncated
            && r.cubes
                .iter()
                .any(|cb| cb.status == CubeStatus::BudgetCappedOverApprox)),
        "F1 max_queries=3 必须触发 BudgetCappedOverApprox"
    );
    let may_ceil = export_sound_ceiling_pset(&m).expect("Sigma_may 导出红线");
    let cond_ceil = export_sound_ceiling_pset(&c).expect("Sigma_cond 导出静态投影红线");
    let cap_ceil = export_sound_ceiling_pset(&mc).expect("BudgetCapped Sigma_may 导出红线");
    let eqs = collect_eqs(
        &[
            ("principal", &[r#"Fuzz::Agent::"vip""#]),
            ("context.input.tier", &[r#""gold""#, r#""silver""#]),
        ],
        &[&z, &m, &c, &mc],
    );
    for _ in 0..sa_traces {
        let evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len: 3,
                max_len: 16,
                clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict,
                extreme_amounts: false,
                end_action: "Transfer",
                step_span: 360,
                include_scan: false,
            },
        );
        rep.traces += 1;
        rep.submitted_events += evs.len();
        for (idx, dec_opt) in submit_all_steps(sa_bundle.lowered(), &evs, false, &sa_cfg)
            .into_iter()
            .enumerate()
        {
            if let Some((dec, _)) = dec_opt {
                if dec == DecisionKind::Allow {
                    let coord = static_coord_from_event(&evs[idx]);
                    if !summary_covers(&m, &coord, &eqs)
                        || !summary_covers(&mc, &coord, &eqs)
                        || !summary_covers(&c, &coord, &eqs)
                    {
                        rep.sa_coverage_misses += 1;
                    }
                    if idx == 0 && !summary_covers(&z, &coord, &eqs) {
                        rep.sa_coverage_misses += 1;
                    }
                }
                check_ceiling_oracle_step(
                    &mut rep,
                    sa_bundle.lowered(),
                    &evs[idx],
                    dec,
                    &may_ceil,
                    true,
                );
                check_ceiling_oracle_step(
                    &mut rep,
                    sa_bundle.lowered(),
                    &evs[idx],
                    dec,
                    &cond_ceil,
                    true,
                );
                check_ceiling_oracle_step(
                    &mut rep,
                    sa_bundle.lowered(),
                    &evs[idx],
                    dec,
                    &cap_ceil,
                    true,
                );
            }
        }
    }

    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f2_tier2_count_sum_partition(
    seed: u64,
    total_budget: usize,
    full_matrix: bool,
) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F2".into(),
        name: "Tier-2 FlatMultiplicity (ConvexBox/IntegerCone) + Global/Partitioned + 跨分区串扰"
            .into(),
        ..FamilyReport::default()
    };
    let cnt4 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{} && tp(t))
                )) == n && n >= 4
            )
        };
    "#;
    let cnt2 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{} && tp(t))
                )) == n && n >= 2
            )
        };
    "#;
    let sum_le500 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total <= 500
            )
        };
    "#;
    let sum_le1000 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total <= 1000
            )
        };
    "#;
    let sum_ge1000 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total >= 1000
            )
        };
    "#;
    let bleed_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 1h Fuzz::Action::"Approve"::notice{} };
    "#;
    let def_cfg = fuzz_config();
    let buggy = compile_core(bleed_src, false, false, &def_cfg);
    let fixed = compile_core(bleed_src, true, false, &def_cfg);
    let iso_keys = vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]];
    let buggy_env = buggy
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Transfer"))
        .unwrap();
    let fixed_env = fixed
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Transfer"))
        .unwrap();
    let (rb_bad, rb_ok) = tokio::join!(
        solve_cross_partition_bleed(&buggy, buggy_env, &iso_keys, &def_cfg),
        solve_cross_partition_bleed(&fixed, fixed_env, &iso_keys, &def_cfg),
    );
    rep.solver_invocations += 2;
    match rb_bad.expect("F2 bleed bad") {
        CheckOutcome::Counterexample { witness } => {
            rep.counterexamples_detected += 1;
            rep.verified_witnesses_checked += 1;
            if !verify_bleed_witness(
                &witness,
                buggy.lowered(),
                &[&["callerPrincipal"], &["sessionId"]],
                &def_cfg,
            ) {
                rep.unreproducible_witnesses += 1;
            }
        }
        other => panic!("F2 未 pin sessionId 应检出跨分区泄漏: {other:?}"),
    }
    assert!(matches!(
        rb_ok.expect("F2 bleed ok"),
        CheckOutcome::Proved { .. }
    ));

    let sum_b_ceil = compile_core(sum_le500, true, false, &def_cfg);
    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };
    let sum_cond = summarize_access(&sum_b_ceil, SigmaKind::Cond, &sa_bud, &def_cfg)
        .await
        .expect("F2 sum cond");
    rep.solver_invocations += sum_cond.iter().map(|r| r.queries_used).sum::<usize>();
    let sum_ceil_pset = export_sound_ceiling_pset(&sum_cond);

    let mut rng = Rng(seed);
    let clock_list: &[ClockDiscipline] = if full_matrix {
        &[
            ClockDiscipline::Nondecreasing,
            ClockDiscipline::StrictTicks,
            ClockDiscipline::Arrival,
        ]
    } else {
        &[ClockDiscipline::Nondecreasing, ClockDiscipline::StrictTicks]
    };
    let per_clock = total_budget / clock_list.len();
    let rem = total_budget % clock_list.len();
    let clocks: Vec<(ClockDiscipline, usize)> = clock_list
        .iter()
        .enumerate()
        .map(|(i, &c)| (c, per_clock + usize::from(i < rem)))
        .collect();
    for (ci, (clock, n_traces)) in clocks.into_iter().enumerate() {
        let g_cfg = AnalysisConfig {
            clock,
            engine_mode: EngineMode::Global,
            ..fuzz_config()
        };
        let p_cfg = AnalysisConfig {
            clock,
            engine_mode: EngineMode::Partitioned,
            ..fuzz_config()
        };
        let (c4g, c2g) = (
            compile_core(cnt4, true, false, &g_cfg),
            compile_core(cnt2, true, false, &g_cfg),
        );
        let c4p = compile_core(cnt4, true, false, &p_cfg);
        let (s5g, s10g, sg10) = (
            compile_core(sum_le500, true, false, &g_cfg),
            compile_core(sum_le1000, true, false, &g_cfg),
            compile_core(sum_ge1000, true, false, &g_cfg),
        );
        let (s5p, s10p) = (
            compile_core(sum_le500, true, false, &p_cfg),
            compile_core(sum_le1000, true, false, &p_cfg),
        );
        assert_eq!(
            classify_bundle(&s5g, &g_cfg).unwrap().tier,
            TierLevel::Tier2ExactDecidable
        );
        rep.record_classification(&c4g, &g_cfg);
        rep.record_classification(&s5g, &g_cfg);

        let (rc_ok, rc_rev, rc_eq, rs_ok, rs_ok_p, rs_rev, rs_disj) = tokio::join!(
            check_implies(&c4g, &c2g, DeploymentSchedule::ColdStart, &g_cfg),
            check_implies(&c2g, &c4g, DeploymentSchedule::ColdStart, &g_cfg),
            check_equivalent(&c4g, &c4p, DeploymentSchedule::ColdStart, &g_cfg),
            check_implies(&s5g, &s10g, DeploymentSchedule::ColdStart, &g_cfg),
            check_implies(&s5p, &s10p, DeploymentSchedule::ColdStart, &p_cfg),
            check_implies(&s10g, &s5g, DeploymentSchedule::ColdStart, &g_cfg),
            check_disjoint(&s5g, &sg10, DeploymentSchedule::ColdStart, &g_cfg),
        );
        rep.solver_invocations += 7;
        let (rc_ok, rc_eq, rs_ok, rs_ok_p, rs_disj) = (
            rc_ok.unwrap(),
            rc_eq.unwrap(),
            rs_ok.unwrap(),
            rs_ok_p.unwrap(),
            rs_disj.unwrap(),
        );
        assert!(
            rc_ok.passed && rc_eq.passed,
            "F2 clock={clock:?} rc_ok={rc_ok}\nrc_eq={rc_eq}"
        );
        assert!(rs_ok.passed && rs_ok_p.passed && rs_disj.passed);
        if ci == 0 {
            check_cross_tier_implies(
                &mut rep,
                &s5g,
                &s10g,
                DeploymentSchedule::ColdStart,
                &rs_ok,
                &g_cfg,
            )
            .await;
        }
        for e in &rc_rev.unwrap().env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(c2g.lowered(), false), (c4g.lowered(), false)],
                    &g_cfg,
                );
            }
        }
        for e in &rs_rev.unwrap().env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(s10g.lowered(), false), (s5g.lowered(), false)],
                    &g_cfg,
                );
            }
        }
        for _ in 0..n_traces {
            let evs = gen_core_trace(
                &mut rng,
                TraceGenOpts {
                    min_len: 3,
                    max_len: 16,
                    clock,
                    mirror: MirrorMode::Strict,
                    extreme_amounts: false,
                    end_action: "Transfer",
                    step_span: 900,
                    include_scan: false,
                },
            );
            rep.traces += 1;
            rep.submitted_events += evs.len();
            let a_c4g = submit_all_steps(c4g.lowered(), &evs, false, &g_cfg);
            let a_c4p = submit_all_steps(c4p.lowered(), &evs, true, &p_cfg);
            let a_c2g = submit_all_steps(c2g.lowered(), &evs, false, &g_cfg);
            let a_s5g = submit_all_steps(s5g.lowered(), &evs, false, &g_cfg);
            let a_s5p = submit_all_steps(s5p.lowered(), &evs, true, &p_cfg);
            let a_s10 = submit_all_steps(s10g.lowered(), &evs, false, &g_cfg);
            let a_sg10 = submit_all_steps(sg10.lowered(), &evs, false, &g_cfg);
            for i in 0..evs.len() {
                if let (Some((d4g, _)), Some((d4p, _)), Some((d2, _))) =
                    (&a_c4g[i], &a_c4p[i], &a_c2g[i])
                    && (d4g != d4p || (*d4g == DecisionKind::Allow && *d2 != DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((d5g, _)), Some((d5p, _)), Some((d10, _)), Some((dg, _))) =
                    (&a_s5g[i], &a_s5p[i], &a_s10[i], &a_sg10[i])
                {
                    if d5g != d5p
                        || (*d5g == DecisionKind::Allow && *d10 != DecisionKind::Allow)
                        || (*d5g == DecisionKind::Allow && *dg == DecisionKind::Allow)
                    {
                        rep.soundness_mismatches += 1;
                    }
                    if ci == 0
                        && let Some(ref cpset) = sum_ceil_pset
                    {
                        check_ceiling_oracle_step(
                            &mut rep,
                            s5g.lowered(),
                            &evs[i],
                            *d5g,
                            cpset,
                            true,
                        );
                    }
                }
            }
            let cur = evs.last().unwrap();
            let iso: Vec<Event> = evs
                .iter()
                .filter(|ev| {
                    logged_field_val(ev, &["callerPrincipal"])
                        == logged_field_val(cur, &["callerPrincipal"])
                        && logged_field_val(ev, &["sessionId"])
                            == logged_field_val(cur, &["sessionId"])
                })
                .cloned()
                .collect();
            let full_d = replay_side(fixed.lowered(), &evs, false, &def_cfg).map(|r| r.decision);
            let iso_d = replay_side(fixed.lowered(), &iso, false, &def_cfg).map(|r| r.decision);
            if full_d != iso_d {
                rep.soundness_mismatches += 1;
            }
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f3_mem0_previous_since_binder(seed: u64, total_budget: usize) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F3".into(),
        name: "SmallTraceMem0 浅层 previous/since + exists 值绑定 + 有界 K 诚实门禁".into(),
        ..FamilyReport::default()
    };
    let reopen_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). exists (lim: Long). (
                formerly within 1h Fuzz::Action::"Login"::notice{ input.user: u }
                && formerly within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim }
                && formerly within 1h Fuzz::Action::"Revoke"::notice{ input.user: u }
                && context.input.user == u && context.input.amount <= lim
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim })
            )
        };
    "#;
    let guarded_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). exists (lim: Long). (
                formerly within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim }
                && context.input.user == u && context.input.amount <= lim
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim })
            )
        };
    "#;
    let plain_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            formerly within 1h Fuzz::Action::"Approve"::notice{ input.user: context.input.user }
        };
    "#;
    let prev_app = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { previous within 30s Fuzz::Action::"Approve"::notice{} };
    "#;
    let form_app = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 1m Fuzz::Action::"Approve"::notice{} };
    "#;
    let prev_tx = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            previous within 30s Fuzz::Action::"Transfer"::request{ input.amount: context.input.amount }
        };
    "#;

    let k2 = AnalysisConfig {
        max_history_k: 2,
        ..fuzz_config()
    };
    let k4 = AnalysisConfig {
        max_history_k: 4,
        ..fuzz_config()
    };
    let k4_part = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..k4.clone()
    };
    let arr_k3 = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        max_history_k: 3,
        ..fuzz_config()
    };
    let arr_k3_part = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..arr_k3.clone()
    };

    let b_re2 = compile_core(reopen_src, true, false, &k2);
    let b_re4 = compile_core(reopen_src, true, false, &k4);
    let b_grd = compile_core(guarded_src, true, false, &k4);
    let b_pln = compile_core(plain_src, true, false, &k4);
    let b_pa = compile_core(prev_app, true, false, &k4);
    let b_fa = compile_core(form_app, true, false, &k4);
    let b_ptg = compile_core(prev_tx, true, false, &k4);
    let b_ptp = compile_core(prev_tx, true, false, &k4_part);
    let b_atg = compile_core(prev_tx, true, false, &arr_k3);
    let b_atp = compile_core(prev_tx, true, false, &arr_k3_part);
    rep.record_classification(&b_pa, &k4);
    rep.record_classification(&b_re2, &k2);

    let (r_k2, r_k4, r_gp, r_pg, r_pf, r_fp, r_eq_nd, r_eq_arr) = tokio::join!(
        check_always_denies(&b_re2, &k2),
        check_always_denies(&b_re4, &k4),
        check_implies(&b_grd, &b_pln, DeploymentSchedule::ColdStart, &k4),
        check_implies(&b_pln, &b_grd, DeploymentSchedule::ColdStart, &k4),
        check_implies(&b_pa, &b_fa, DeploymentSchedule::ColdStart, &k4),
        check_implies(&b_fa, &b_pa, DeploymentSchedule::ColdStart, &k4),
        check_equivalent(&b_ptg, &b_ptp, DeploymentSchedule::ColdStart, &k4),
        check_equivalent(&b_atg, &b_atp, DeploymentSchedule::ColdStart, &arr_k3),
    );
    rep.solver_invocations += 8;
    let r_k2 = r_k2.unwrap();
    if let CheckOutcome::Proved { ref scope } = r_k2 {
        assert_eq!(scope.tier_used, TierLevel::Tier3BoundedK(2));
        assert!(!scope.is_unbounded_global_proof());
    }
    match r_k4.unwrap() {
        CheckOutcome::Counterexample { witness } => {
            assert!(witness.events.len() >= 4, "重开 since 至少需 4 事件");
            check_witness_recorded(&mut rep, &witness, &[(b_re4.lowered(), false)], &k4);
        }
        other => panic!("F3 reopen k=4 应产反例: {other:?}"),
    }
    let (r_gp, r_pf, r_eq_nd) = (r_gp.unwrap(), r_pf.unwrap(), r_eq_nd.unwrap());
    assert_comparison_contract(&r_gp, "F3 guarded => plain");
    assert_comparison_contract(&r_pf, "F3 previous => formerly");
    assert_comparison_contract(&r_eq_nd, "F3 prev_tx global == part");
    assert!(
        r_gp.all_proved_allowing_bounded()
            && r_pf.all_proved_allowing_bounded()
            && r_eq_nd.all_proved_allowing_bounded(),
        "F3 蕴含/等价须全部在声明或有界范围内成立"
    );
    assert!(
        r_pf.passed,
        "F3 previous within 30s => formerly within 1m 须无界成立"
    );

    // 跨层一致性 (Oracle 4)：b_re4 有 4 步反例，k2 仅是有界证明（非无界）
    check_cross_tier_always_denies(&mut rep, &b_re2, &r_k2, &k4).await;

    for e in &r_pg.unwrap().env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(
                &mut rep,
                witness,
                &[(b_pln.lowered(), false), (b_grd.lowered(), false)],
                &k4,
            );
        }
    }
    for e in &r_fp.unwrap().env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(
                &mut rep,
                witness,
                &[(b_fa.lowered(), false), (b_pa.lowered(), false)],
                &k4,
            );
        }
    }
    let r_eq_arr = r_eq_arr.unwrap();
    assert!(
        !r_eq_arr.passed,
        "Arrival 乱序下 previous 双引擎必须检出分歧"
    );
    for e in &r_eq_arr.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(
                &mut rep,
                witness,
                &[(b_atg.lowered(), false), (b_atp.lowered(), true)],
                &arr_k3,
            );
        }
    }

    let mut rng = Rng(seed);
    for t in 0..total_budget {
        let (min_len, max_len) = if t * 3 < total_budget {
            (3, 3)
        } else if t * 3 < total_budget * 2 {
            (4, 6)
        } else {
            (7, 16)
        };
        let evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len,
                max_len,
                clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict,
                extreme_amounts: false,
                end_action: "Transfer",
                step_span: 25,
                include_scan: false,
            },
        );
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let sre = submit_all_steps(b_re2.lowered(), &evs, false, &k2);
        let sgr = submit_all_steps(b_grd.lowered(), &evs, false, &k4);
        let spl = submit_all_steps(b_pln.lowered(), &evs, false, &k4);
        let spa = submit_all_steps(b_pa.lowered(), &evs, false, &k4);
        let sfa = submit_all_steps(b_fa.lowered(), &evs, false, &k4);
        let stg = submit_all_steps(b_ptg.lowered(), &evs, false, &k4);
        let stp = submit_all_steps(b_ptp.lowered(), &evs, true, &k4_part);
        for i in 0..evs.len() {
            if i <= 2 && matches!(sre[i], Some((DecisionKind::Allow, _))) {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dg, _)), Some((dp, _))) = (&sgr[i], &spl[i])
                && *dg == DecisionKind::Allow
                && *dp != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dpa, _)), Some((dfa, _))) = (&spa[i], &sfa[i])
                && *dpa == DecisionKind::Allow
                && *dfa != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dg, _)), Some((dp, _))) = (&stg[i], &stp[i])
                && dg != dp
            {
                rep.soundness_mismatches += 1;
            }
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const PERIM_SCHEMA: &str = r#"
namespace Perim {
    entity Agent = { org: String };
    entity Resource = { owner: String };
    action "Read" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { doc: String },
        },
    };
    action "ExternalRead" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { url: String },
        },
    };
    action "Cleanse" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { doc: String },
        },
    };
    action "Exfil" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { doc: String, amount: Long },
            output?: { ok: Bool },
        },
    };
}
"#;

fn compile_perim(
    src: &str,
    pinned_session: bool,
    with_rhai: bool,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let ev_src = if pinned_session {
        CORE_EVENTS_PINNED
    } else {
        CORE_EVENTS_UNPINNED_SESSION
    };
    compile_inline(
        PERIM_SCHEMA,
        ev_src,
        src,
        with_rhai.then_some(RHAI_PROVIDERS_JSON),
        cfg,
    )
}

fn hardened_perimeter_cfg() -> PerimeterConfig {
    PerimeterConfig {
        identity: IdentityPerimeter {
            trusted_orgs: vec!["acme".into()],
            trusted_org_attr: Some("org".into()),
            delegation_actions: Vec::new(),
        },
        resource: ResourcePerimeter {
            trusted_owners: vec!["acme".into()],
            readonly_public_exemptions: vec![(
                r#"Perim::Action::"Read""#.into(),
                r#"Perim::Resource::"pub""#.into(),
            )],
        },
        network: NetworkPerimeter {
            expected_vpcs: vec!["vpc-prod".into()],
            expected_cidrs: vec!["10.0.0.0/8".into()],
            source_ip_attr: Some("sourceIp".into()),
            vpc_attr: Some("vpc".into()),
            trusted_providers: Vec::new(),
            block_all_providers: true,
        },
        flow: FlowPerimeter {
            untrusted_sources: vec![r#"Perim::Action::"ExternalRead"::notice"#.into()],
            sensitive_sinks: vec![r#"Perim::Action::"Exfil""#.into()],
            trusted_approvals: vec![r#"Perim::Action::"Cleanse"::notice"#.into()],
            critical_params: BTreeMap::from([(
                r#"Perim::Action::"Exfil""#.into(),
                vec!["context.input.doc".into()],
            )]),
            approval_lifetime_secs: Some(600),
        },
        expected_isolation_keys: vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]],
        quota_rules: vec![QuotaRuleConfig {
            request_action: r#"Perim::Action::"Exfil""#.into(),
            completion_action: r#"Perim::Action::"Exfil"::response"#.into(),
            intended_limit: 2,
            window_secs: 3600,
            weight_field: None,
        }],
        static_exemptions: Vec::new(),
    }
}

async fn run_f4_decision_mode_decimal_rhai_and_perimeter(
    seed: u64,
    total_budget: usize,
) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F4".into(),
        name: "HostStrict/CedarRaw 溢出 + Decimal Rhai CEGAR + 四维周界/6 类缺陷 + P0-3 空实体红线"
            .into(),
        ..FamilyReport::default()
    };
    let old_perm_ovf = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount + 9223372036854775807 > 0 };
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
    "#;
    let opt_forbid_ovf = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input has bonus && context.input.bonus * 2 == 9999999 };
    "#;
    let new_safe = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
    "#;
    let rhai_euf_contra = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when guardrails {
            Risk::Score(context.input.payload).at(decimal("0.90")) == true
            && Risk::Score(context.input.payload).at(decimal("0.90")) == false
        };
    "#;
    let rhai_tight = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload == "SECRET token" }
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;
    let rhai_loose = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload like "*SECRET*" }
        when temporal { formerly within 15m Fuzz::Action::"Approve"::notice{} }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;
    let rhai_blocked = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload == "benign note" }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;

    let strict = fuzz_config();
    let raw = AnalysisConfig {
        decision_mode: DecisionMode::CedarRaw,
        ..fuzz_config()
    };
    let (bo_s, bf_s, bn_s) = (
        compile_core(old_perm_ovf, true, false, &strict),
        compile_core(opt_forbid_ovf, true, false, &strict),
        compile_core(new_safe, true, false, &strict),
    );
    let (bo_r, bf_r, bn_r) = (
        compile_core(old_perm_ovf, true, false, &raw),
        compile_core(opt_forbid_ovf, true, false, &raw),
        compile_core(new_safe, true, false, &raw),
    );
    let (bc, bt, bl, bblk) = (
        compile_core(rhai_euf_contra, true, true, &strict),
        compile_core(rhai_tight, true, true, &strict),
        compile_core(rhai_loose, true, true, &strict),
        compile_core(rhai_blocked, true, true, &strict),
    );

    let (e_old, e_new, imp_s, imp_r, f_imp_s, f_imp_r, p_contra, p_imp, p_sat, p_blk) = tokio::join!(
        check_never_errors(&bo_s, &strict),
        check_never_errors(&bn_s, &strict),
        check_implies(&bn_s, &bo_s, DeploymentSchedule::ColdStart, &strict),
        check_implies(&bn_r, &bo_r, DeploymentSchedule::ColdStart, &raw),
        check_implies(&bn_s, &bf_s, DeploymentSchedule::ColdStart, &strict),
        check_implies(&bn_r, &bf_r, DeploymentSchedule::ColdStart, &raw),
        check_always_denies(&bc, &strict),
        check_implies(&bt, &bl, DeploymentSchedule::ColdStart, &strict),
        check_always_denies(&bl, &strict),
        check_always_denies(&bblk, &strict),
    );
    rep.solver_invocations += 10;

    if let CheckOutcome::Counterexample { witness } = e_old.unwrap() {
        assert!(!witness.verdicts[0].errors.is_empty());
        check_witness_recorded(&mut rep, &witness, &[(bo_s.lowered(), false)], &strict);
    } else {
        panic!("F4 old_perm_ovf 应产出溢出反例");
    }
    assert!(matches!(e_new.unwrap(), CheckOutcome::Proved { .. }));
    let imp_s = imp_s.unwrap();
    assert!(!imp_s.passed);
    for e in &imp_s.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(
                &mut rep,
                witness,
                &[(bn_s.lowered(), false), (bo_s.lowered(), false)],
                &strict,
            );
        }
    }
    assert!(imp_r.unwrap().passed);
    let f_imp_s = f_imp_s.unwrap();
    assert!(!f_imp_s.passed);
    for e in &f_imp_s.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(
                &mut rep,
                witness,
                &[(bn_s.lowered(), false), (bf_s.lowered(), false)],
                &strict,
            );
        }
    }
    assert!(f_imp_r.unwrap().passed);

    assert!(matches!(
        p_contra.unwrap(),
        CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::UninterpretedCongruence
    ));
    rep.bump_fragment("DecimalProviderEUF");
    assert!(p_imp.unwrap().passed);
    match p_sat.unwrap() {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, &witness, &[(bl.lowered(), false)], &strict);
        }
        other => panic!("F4 rhai_loose 应产出 VerifiedReplay: {other:?}"),
    }
    // P1-2 #4 接入 Decimal PointRefined CEGAR 后可证毕，否则保守返回 Unknown，严禁产出伪反例。
    match p_blk.unwrap() {
        CheckOutcome::Proved { scope }
            if matches!(
                scope.provider_tier,
                ProviderModelTier::PointRefined | ProviderModelTier::ExactKnown
            ) =>
        {
            rep.bump_fragment("DecimalPointRefinedProved");
        }
        CheckOutcome::Unknown { .. } => {
            rep.bump_fragment("DecimalProviderUnknown");
        }
        other => panic!("F4 rhai_blocked 不可产出伪反例: {other:?}"),
    }

    // P0-3 负极性 `has` 守卫红线导出对拍（完整实体存储 + `Entities::empty()`）。
    let banned_schema = r#"
        namespace Rhai {
            entity User = { is_banned: Bool };
            entity Doc;
            action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: {} } };
        }
    "#;
    let banned_pol = r#"
        permit(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc);
        forbid(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc)
        when { principal has is_banned && principal.is_banned };
    "#;
    let b_banned = compile_inline(
        banned_schema,
        UNPINNED_NOTICE_EVENTS,
        banned_pol,
        None,
        &strict,
    );
    let ban_may = summarize_access(
        &b_banned,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &strict,
    )
    .await
    .expect("P0-3 banned Sigma_may");
    rep.solver_invocations += ban_may.iter().map(|r| r.queries_used).sum::<usize>();
    let ban_ceil = export_sound_ceiling_pset(&ban_may).expect("P0-3 banned ceiling");
    // 裸作用域实体（无 event.entities）上原生 Dogwood(HostStrict) 放行，红线在 Entities::empty() 亦须放行！
    let ghost_ev = Event::builder_for(&["Rhai", "Action"], "Read", "request")
        .timestamp(1)
        .principal_for("Rhai::User", "ghost")
        .resource_for("Rhai::Doc", "d1")
        .request_context_field("input", Value::Object(BTreeMap::new()))
        .logged_field("input", Value::Object(BTreeMap::new()))
        .build();
    let ghost_dec = replay_side(
        b_banned.lowered(),
        std::slice::from_ref(&ghost_ev),
        false,
        &strict,
    )
    .expect("ghost replay")
    .decision;
    assert_eq!(ghost_dec, DecisionKind::Allow);
    check_ceiling_oracle_step(
        &mut rep,
        b_banned.lowered(),
        &ghost_ev,
        ghost_dec,
        &ban_ceil,
        true,
    );

    // 保留四维周界与 6 类静态缺陷正负样本校验。
    let p_cfg = AnalysisConfig {
        max_history_k: 4,
        ..fuzz_config()
    };
    let perim = hardened_perimeter_cfg();
    let bad_perim = compile_perim(
        r#"
            permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when { context.input.doc like "*SECRET*" }
            when guardrails { Risk::Score(context.input.doc).at(decimal("0.90")) == true };
        "#,
        true,
        true,
        &p_cfg,
    );
    let bad_rep = check_data_perimeter(&bad_perim, &perim, &p_cfg)
        .await
        .expect("F4 bad perimeter");
    rep.solver_invocations += 4;
    assert!(!bad_rep.clean);
    let hit_dims: Vec<PerimeterDimension> =
        bad_rep.violations.iter().map(|v| v.dimension).collect();
    for d in [
        PerimeterDimension::Identity,
        PerimeterDimension::Resource,
        PerimeterDimension::Network,
        PerimeterDimension::Flow,
    ] {
        assert!(hit_dims.contains(&d), "F4 周界正样本缺 {d:?}: {hit_dims:?}");
    }
    let defect_src = r#"
        @id("unsat_r")
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when temporal {
            formerly within 5m Perim::Action::"Cleanse"::notice{}
            && !(formerly within 1h Perim::Action::"Cleanse"::notice{})
        };
        @id("red_r")
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when temporal { formerly within 10m Perim::Action::"Exfil"::request{} };
        @id("bypass_r")
        permit(principal == Perim::Agent::"a1", action == Perim::Action::"Exfil", resource is Perim::Resource);
        @id("f_outer")
        forbid(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when { context.input.amount >= 1000 };
        @id("f_shadow")
        forbid(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when { context.input.amount >= 2000 };
    "#;
    let bleed_race_src = r#"
        @id("guarded_quota")
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Perim::Action::"Exfil"::response{} && tp(t))
                )) == n && n < 2
            )
        };
        @id("admin_bypass")
        permit(principal == Perim::Agent::"a1", action == Perim::Action::"Exfil", resource is Perim::Resource);
    "#;
    let b_dg = compile_perim(defect_src, true, false, &p_cfg);
    let b_br = compile_perim(bleed_race_src, false, false, &p_cfg);
    let (fd_g, fd_br) = tokio::join!(
        run_static_defect_checks(&b_dg, None, &p_cfg),
        run_static_defect_checks(&b_br, Some(&perim), &p_cfg),
    );
    rep.solver_invocations += 10;
    let found_kinds: Vec<DefectKind> = fd_g
        .expect("F4 defects g")
        .into_iter()
        .chain(fd_br.expect("F4 defects br"))
        .map(|f| f.kind)
        .collect();
    for expected in [
        DefectKind::UnsatisfiableTemporalGuard,
        DefectKind::RedundantTemporalGuard,
        DefectKind::CrossPartitionStateBleed,
        DefectKind::UnconditionalPermitBypassingTemporalGuard,
        DefectKind::ShadowedForbid,
        DefectKind::ResponseBasedRateLimitRace,
    ] {
        assert!(
            found_kinds.contains(&expected),
            "F4 缺少静态缺陷 {expected:?}"
        );
    }
    let exempt_src = r#"
        @id("req_quota")
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Perim::Action::"Exfil"::request{} && tp(t))
                )) == n && n <= 2
            )
        };
        @id("vip_exempt")
        permit(principal == Perim::Agent::"a1", action == Perim::Action::"Exfil", resource is Perim::Resource)
        when { context.input.amount < 100 };
    "#;
    let b_ex = compile_perim(exempt_src, true, false, &p_cfg);
    let mut ex_perim = perim.clone();
    ex_perim.quota_rules.clear();
    ex_perim.static_exemptions.push(StaticExemptionDecl {
        guarded_policy_id: "req_quota".into(),
        exempt_policy_ids: vec!["vip_exempt".into()],
    });
    let fd_ex = run_static_defect_checks(&b_ex, Some(&ex_perim), &p_cfg)
        .await
        .expect("F4 exempt");
    rep.solver_invocations += 4;
    assert!(fd_ex.iter().all(|f| f.severity == Severity::Info));

    let mut rng = Rng(seed);
    for t in 0..total_budget {
        let evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len: 3,
                max_len: 16,
                clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict,
                extreme_amounts: true,
                end_action: if t % 2 == 0 { "Transfer" } else { "Scan" },
                step_span: 240,
                include_scan: true,
            },
        );
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let so_s = submit_all_steps(bo_s.lowered(), &evs, false, &strict);
        let so_r = submit_all_steps(bo_r.lowered(), &evs, false, &raw);
        let sf_s = submit_all_steps(bf_s.lowered(), &evs, false, &strict);
        let sf_r = submit_all_steps(bf_r.lowered(), &evs, false, &raw);
        let sn_s = submit_all_steps(bn_s.lowered(), &evs, false, &strict);
        let sc = submit_all_steps(bc.lowered(), &evs, false, &strict);
        let st = submit_all_steps(bt.lowered(), &evs, false, &strict);
        let sl = submit_all_steps(bl.lowered(), &evs, false, &strict);
        for i in 0..evs.len() {
            if let Some((d, e)) = &so_s[i]
                && !e.is_empty()
                && *d != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let Some((d, e)) = &sf_s[i]
                && !e.is_empty()
                && *d != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dn, en)), Some((dor, _)), Some((dfr, _))) = (&sn_s[i], &so_r[i], &sf_r[i])
                && (!en.is_empty()
                    || (*dn == DecisionKind::Allow
                        && (*dor != DecisionKind::Allow || *dfr != DecisionKind::Allow)))
            {
                rep.soundness_mismatches += 1;
            }
            if let Some((dc, _)) = &sc[i]
                && *dc != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((dl, _))) = (&st[i], &sl[i])
                && *dt == DecisionKind::Allow
                && *dl != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
        }
        // 同步抽检 P0-3 满实体 vs 裸实体红线覆盖
        let banned_val = rng.below(2) == 0;
        let is_bare = rng.below(3) == 0;
        let mut eb = Event::builder_for(&["Rhai", "Action"], "Read", "request")
            .timestamp(t as i64)
            .principal_for("Rhai::User", if is_bare { "ghost" } else { "u1" })
            .resource_for("Rhai::Doc", "d1")
            .request_context_field("input", Value::Object(BTreeMap::new()))
            .logged_field("input", Value::Object(BTreeMap::new()));
        if !is_bare {
            eb = eb.entity_for("Rhai::User", "u1", [("is_banned", Value::Bool(banned_val))]);
        }
        let rev = eb.build();
        if let Some(r) = replay_side(
            b_banned.lowered(),
            std::slice::from_ref(&rev),
            false,
            &strict,
        ) {
            check_ceiling_oracle_step(
                &mut rep,
                b_banned.lowered(),
                &rev,
                r.decision,
                &ban_ceil,
                is_bare,
            );
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const CM_SCHEMA: &str = r#"
namespace Cm {
    entity Agent;
    entity Gateway;
    action "MfaVerify" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Heartbeat" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Revoke" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "SignOff" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { reviewer: String } },
    };
    action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Deploy" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

async fn run_f5_clock_monitor(seed: u64, total_budget: usize) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F5".into(),
        name: "PropositionalClockMonitor (since within W + nested previous + K-LRU + P0-7 CM-1)"
            .into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();

    let cm_sat_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            (previous within 10s (!(!(Cm::Action::"Heartbeat"::notice{}) && !(Cm::Action::"MfaVerify"::notice{}))))
            since within 120s
            Cm::Action::"MfaVerify"::notice{}
        };
    "#;
    let cm_tight_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            (previous within 10s (!(!(Cm::Action::"Heartbeat"::notice{}) && !(Cm::Action::"MfaVerify"::notice{}))))
            since within 60s
            Cm::Action::"MfaVerify"::notice{}
        };
    "#;
    let cm_unsat_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            ((previous within 10s (!(!(Cm::Action::"Heartbeat"::notice{}) && !(Cm::Action::"MfaVerify"::notice{}))))
                since within 120s
                Cm::Action::"MfaVerify"::notice{})
            && !(formerly within 120s Cm::Action::"MfaVerify"::notice{})
        };
    "#;
    let cm_klru_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Deploy", resource is Cm::Gateway)
        when temporal {
            (!(Cm::Action::"Revoke"::notice{}) since within 300s Cm::Action::"MfaVerify"::notice{})
            && (exists (d: Long). (
                (count_distinct_within(r, 60s, Cm::Action::"SignOff"::notice{ input.reviewer: r })) == d
                && d >= 3
            ))
        };
    "#;

    let b_sat = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_sat_src, None, &cfg);
    let b_tight = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_tight_src, None, &cfg);
    let b_unsat = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_unsat_src, None, &cfg);
    let b_klru = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_klru_src, None, &cfg);

    for (label, b) in [
        ("cm_sat", &b_sat),
        ("cm_tight", &b_tight),
        ("cm_unsat", &b_unsat),
        ("cm_klru", &b_klru),
    ] {
        let cert = classify_bundle(b, &cfg).expect("F5 classify");
        assert!(
            matches!(
                cert.fragment,
                Some(DecidableFragment::PropositionalClockMonitor { .. })
            ),
            "F5 {label} 必须命中 PropositionalClockMonitor，实际: {cert:?}"
        );
        rep.record_classification(b, &cfg);
    }

    let (o_sat, o_unsat, o_klru, o_imp) = tokio::join!(
        check_always_denies(&b_sat, &cfg),
        check_always_denies(&b_unsat, &cfg),
        check_always_denies(&b_klru, &cfg),
        check_implies(&b_tight, &b_sat, DeploymentSchedule::ColdStart, &cfg),
    );
    rep.solver_invocations += 4;
    let (o_sat, o_unsat, o_klru, o_imp) = (
        o_sat.expect("F5 sat"),
        o_unsat.expect("F5 unsat"),
        o_klru.expect("F5 klru"),
        o_imp.expect("F5 imp"),
    );
    match &o_sat {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, witness, &[(b_sat.lowered(), false)], &cfg);
        }
        other => panic!("F5 cm_sat 应产 VerifiedReplay: {other:?}"),
    }
    match &o_unsat {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert!(scope.is_unbounded_global_proof());
        }
        other => panic!("F5 cm_unsat 应产无界 Proved: {other:?}"),
    }
    match &o_klru {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, witness, &[(b_klru.lowered(), false)], &cfg);
        }
        other => panic!("F5 cm_klru 应产 VerifiedReplay: {other:?}"),
    }
    assert_comparison_contract(&o_imp, "F5 tight => sat");
    assert!(o_imp.passed, "F5 60s 应无界蕴含 120s: {o_imp}");

    // Oracle 4: 跨层 BMC 一致性核验
    check_cross_tier_always_denies(&mut rep, &b_unsat, &o_unsat, &cfg).await;
    check_cross_tier_implies(
        &mut rep,
        &b_tight,
        &b_sat,
        DeploymentSchedule::ColdStart,
        &o_imp,
        &cfg,
    )
    .await;

    // P0-7 (CM-1) 回归：Partitioned + Strict 同源 callerPrincipal + pin actor = principal
    let part_cfg = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        mirror: MirrorMode::Strict,
        ..fuzz_config()
    };
    let cm_single_schema = r#"
        namespace Cm {
            entity Agent;
            entity Gateway;
            action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        }
    "#;
    let cm_same_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            ((previous within 1s Cm::Action::"Trade"::request{})
                since within 60s
                Cm::Action::"Trade"::request{})
            && (exists (d: Long). (
                (count for (u: Cm::Agent). where (formerly within 60s Cm::Action::"Trade"::request{ callerPrincipal: u })) == d
                && d >= 2
            ))
        };
    "#;
    let b_cm1 = compile_inline(
        cm_single_schema,
        SAME_MIRROR_SOURCE_EVENTS,
        cm_same_src,
        None,
        &part_cfg,
    );
    rep.record_classification(&b_cm1, &part_cfg);
    let o_cm1 = check_always_denies(&b_cm1, &part_cfg)
        .await
        .expect("F5 CM-1");
    rep.solver_invocations += 1;
    assert!(
        !matches!(
            o_cm1,
            CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
        ),
        "P0-7 CM-1: 同源严格镜像分区下 callerPrincipal 去数 >= 2 绝不可为 SAT/SymbolicSat: {o_cm1:?}"
    );

    // Oracle 3: 从 SigmaKind::May 导出红线（严禁 Zero）
    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 32,
        ..AccessSummaryBudget::default()
    };
    let cm_may = summarize_access(&b_sat, SigmaKind::May, &sa_bud, &cfg)
        .await
        .expect("F5 SA may");
    rep.solver_invocations += cm_may.iter().map(|r| r.queries_used).sum::<usize>();
    let cm_ceil = export_sound_ceiling_pset(&cm_may);

    // 对抗时间跳变：同秒突发 (0) + 窗口边界 ±1s (9,10,11,59,60,61,119,120,121)
    const BOUNDARY_DELTAS: [i64; 12] = [0, 1, 5, 9, 10, 11, 20, 59, 60, 61, 119, 121];
    const REVIEWERS: [&str; 5] = ["r0", "r1", "r2", "r3", "r4"];
    let mut rng = Rng(seed);
    for _ in 0..total_budget {
        let len = rng.range_usize(3, 18);
        let mut evs = Vec::with_capacity(len);
        let mut ts = rng.below(100) as i64;
        for idx in 0..len {
            if idx > 0 {
                ts += *rng.pick(&BOUNDARY_DELTAS);
            }
            let p = *rng.pick(&PRINCIPALS);
            let is_last = idx + 1 == len;
            let (act, kind, inp) = if is_last {
                if rng.below(2) == 0 {
                    ("Trade", "request", Value::Object(BTreeMap::new()))
                } else {
                    ("Deploy", "request", Value::Object(BTreeMap::new()))
                }
            } else {
                match rng.below(5) {
                    0 => ("MfaVerify", "notice", Value::Object(BTreeMap::new())),
                    1 => ("Heartbeat", "notice", Value::Object(BTreeMap::new())),
                    2 => ("Revoke", "notice", Value::Object(BTreeMap::new())),
                    3 => (
                        "SignOff",
                        "notice",
                        Value::Object(BTreeMap::from([(
                            "reviewer".into(),
                            Value::String((*rng.pick(&REVIEWERS)).into()),
                        )])),
                    ),
                    _ => ("Trade", "request", Value::Object(BTreeMap::new())),
                }
            };
            let mut b = Event::builder_for(&["Cm", "Action"], act, kind)
                .timestamp(ts)
                .principal_for("Cm::Agent", p)
                .resource_for("Cm::Gateway", "gw")
                .logged_field("input", inp.clone());
            if kind == "request" {
                b = b.request_context_field("input", inp);
            }
            evs.push(b.build());
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let s_sat = submit_all_steps(b_sat.lowered(), &evs, false, &cfg);
        let s_tight = submit_all_steps(b_tight.lowered(), &evs, false, &cfg);
        let s_unsat = submit_all_steps(b_unsat.lowered(), &evs, false, &cfg);
        for i in 0..evs.len() {
            if let Some((du, _)) = &s_unsat[i]
                && *du != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((ds, _))) = (&s_tight[i], &s_sat[i]) {
                if *dt == DecisionKind::Allow && *ds != DecisionKind::Allow {
                    rep.soundness_mismatches += 1;
                }
                if let Some(ref cpset) = cm_ceil {
                    check_ceiling_oracle_step(&mut rep, b_sat.lowered(), &evs[i], *ds, cpset, true);
                }
            }
        }
    }
    assert!(
        rep.fragment_hits
            .get("PropositionalClockMonitor")
            .copied()
            .unwrap_or(0)
            > 0,
        "F5 PropositionalClockMonitor 触发计数必须 > 0"
    );
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const BAPA_SCHEMA: &str = r#"
namespace Bapa {
    entity Agent;
    entity Gateway;
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { approver: String, badge?: String } },
    };
    action "Release" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: {} },
    };
}
"#;

async fn run_f6_bapa_distinct_and_strict_mirror(seed: u64, total_budget: usize) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F6".into(),
        name: "BapaDistinct + Partitioned + Strict + 可选键字段 (BAPA-2) + 同源多 pin (BAPA-1)"
            .into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();
    let part_cfg = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        mirror: MirrorMode::Strict,
        ..fuzz_config()
    };

    let sat5_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Bapa::Action::"Approve"::notice{ input.approver: u })) == d
                && d >= 5
            )
        };
    "#;
    let unsat6_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            (exists (d: Long). (
                (count_distinct_within(u, 1h, Bapa::Action::"Approve"::notice{ input.approver: u })) == d
                && d >= 6
            ))
            && (exists (c: Long). (
                (count_within(1h, Bapa::Action::"Approve"::notice{})) == c
                && c <= 5
            ))
        };
    "#;
    let opt_zero_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            (exists (d: Long). (
                (count_distinct_within(b, 1h, Bapa::Action::"Approve"::notice{ input.badge: b })) == d
                && d == 0
            ))
            && (exists (c: Long). (
                (count_within(1h, Bapa::Action::"Approve"::notice{})) == c
                && c >= 2
            ))
        };
    "#;
    let opt_unsat_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            (exists (d: Long). (
                (count_distinct_within(b, 1h, Bapa::Action::"Approve"::notice{ input.badge: b })) == d
                && d >= 3
            ))
            && (exists (c: Long). (
                (count_within(1h, Bapa::Action::"Approve"::notice{})) == c
                && c <= 2
            ))
        };
    "#;
    let b_sat5 = compile_inline(BAPA_SCHEMA, UNPINNED_NOTICE_EVENTS, sat5_src, None, &cfg);
    let b_unsat6 = compile_inline(BAPA_SCHEMA, UNPINNED_NOTICE_EVENTS, unsat6_src, None, &cfg);
    let b_part_unsat = compile_inline(
        BAPA_SCHEMA,
        PINNED_PRINCIPAL_EVENTS,
        unsat6_src,
        None,
        &part_cfg,
    );
    let b_opt_zero = compile_inline(
        BAPA_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        opt_zero_src,
        None,
        &cfg,
    );
    let b_opt_unsat = compile_inline(
        BAPA_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        opt_unsat_src,
        None,
        &cfg,
    );

    for (label, b, c) in [
        ("sat5", &b_sat5, &cfg),
        ("unsat6", &b_unsat6, &cfg),
        ("part_unsat", &b_part_unsat, &part_cfg),
        ("opt_zero", &b_opt_zero, &cfg),
        ("opt_unsat", &b_opt_unsat, &cfg),
    ] {
        let cert = classify_bundle(b, c).expect("F6 classify");
        assert!(
            matches!(cert.fragment, Some(DecidableFragment::BapaDistinct { .. })),
            "F6 {label} 必须命中 BapaDistinct，实际: {cert:?}"
        );
        rep.record_classification(b, c);
    }

    let (o_sat5, o_unsat6, o_part_u, o_opt_z, o_opt_u) = tokio::join!(
        check_always_denies(&b_sat5, &cfg),
        check_always_denies(&b_unsat6, &cfg),
        check_always_denies(&b_part_unsat, &part_cfg),
        check_always_denies(&b_opt_zero, &cfg),
        check_always_denies(&b_opt_unsat, &cfg),
    );
    rep.solver_invocations += 5;
    let (o_sat5, o_unsat6, o_part_u, o_opt_z, o_opt_u) = (
        o_sat5.expect("F6 sat5"),
        o_unsat6.expect("F6 unsat6"),
        o_part_u.expect("F6 part_unsat"),
        o_opt_z.expect("F6 opt_zero"),
        o_opt_u.expect("F6 opt_unsat"),
    );

    match &o_sat5 {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, witness, &[(b_sat5.lowered(), false)], &cfg);
        }
        other => panic!("F6 sat5 应产 VerifiedReplay: {other:?}"),
    }
    assert!(
        matches!(&o_unsat6, CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof())
    );
    assert!(
        matches!(&o_part_u, CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof())
    );
    // P0-6 (BAPA-2): 缺省可选键字段 `badge` 时 `count_distinct == 0 && count >= 2` 必须可满足且零 ReplayMismatch！
    match &o_opt_z {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, witness, &[(b_opt_zero.lowered(), false)], &cfg);
        }
        other => panic!("F6 BAPA-2 opt_zero 应产 VerifiedReplay: {other:?}"),
    }
    assert!(
        matches!(&o_opt_u, CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof())
    );

    // P0-6 (BAPA-1): Partitioned + Strict 同源多 pin（callerPrincipal + pin actor = principal）
    for threshold in [2u64, 10_005] {
        let same_src = format!(
            r#"
            permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
            when temporal {{
                exists (d: Long). (
                    (count for (u: Bapa::Agent). where (formerly within 1h Bapa::Action::"Release"::request{{ callerPrincipal: u }})) == d
                    && d >= {threshold}
                )
            }};
            "#
        );
        let b_same = compile_inline(
            BAPA_SCHEMA,
            SAME_MIRROR_SOURCE_EVENTS,
            &same_src,
            None,
            &part_cfg,
        );
        let o_same = check_always_denies(&b_same, &part_cfg)
            .await
            .expect("F6 BAPA-1 不得因 ReplayMismatch 崩溃");
        rep.solver_invocations += 1;
        assert!(
            !matches!(
                o_same,
                CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            ),
            "F6 BAPA-1 (N={threshold}): 同源严格镜像分区下 callerPrincipal 去数 >= 2 不可为 SAT/SymbolicSat: {o_same:?}"
        );
    }

    // Oracle 4: 跨层 BMC 一致性核验
    check_cross_tier_always_denies(&mut rep, &b_unsat6, &o_unsat6, &cfg).await;
    check_cross_tier_always_denies(&mut rep, &b_opt_unsat, &o_opt_u, &cfg).await;

    // Oracle 3: 从 SigmaKind::May 导出红线
    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 32,
        ..AccessSummaryBudget::default()
    };
    let bapa_may = summarize_access(&b_sat5, SigmaKind::May, &sa_bud, &cfg)
        .await
        .expect("F6 SA may");
    rep.solver_invocations += bapa_may.iter().map(|r| r.queries_used).sum::<usize>();
    let bapa_ceil = export_sound_ceiling_pset(&bapa_may);

    const APPROVERS: [&str; 8] = ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"];
    const BADGES: [&str; 4] = ["gold", "sec", "ops", "lead"];
    const DELTAS: [i64; 8] = [0, 1, 10, 600, 1800, 3599, 3600, 3601];
    let mut rng = Rng(seed);
    for _ in 0..total_budget {
        let len = rng.range_usize(3, 18);
        let mut evs = Vec::with_capacity(len);
        let mut pinned_evs = Vec::with_capacity(len);
        let mut ts = 0i64;
        for idx in 0..len {
            if idx > 0 {
                ts += *rng.pick(&DELTAS);
            }
            let p = *rng.pick(&PRINCIPALS);
            let is_last = idx + 1 == len;
            let (act, kind, inp) = if is_last || rng.below(5) == 0 {
                ("Release", "request", Value::Object(BTreeMap::new()))
            } else {
                let mut m = BTreeMap::from([(
                    "approver".into(),
                    Value::String((*rng.pick(&APPROVERS)).into()),
                )]);
                if rng.below(2) == 0 {
                    m.insert("badge".into(), Value::String((*rng.pick(&BADGES)).into()));
                }
                ("Approve", "notice", Value::Object(m))
            };
            let mut b1 = Event::builder_for(&["Bapa", "Action"], act, kind)
                .timestamp(ts)
                .principal_for("Bapa::Agent", p)
                .resource_for("Bapa::Gateway", "gw")
                .logged_field("input", inp.clone());
            if kind == "request" {
                b1 = b1.request_context_field("input", inp.clone());
            }
            evs.push(b1.build());

            let mut b2 = Event::builder_for(&["Bapa", "Action"], act, kind)
                .timestamp(ts)
                .principal_for("Bapa::Agent", p)
                .resource_for("Bapa::Gateway", "gw")
                .logged_field("input", inp.clone())
                .logged_field(
                    "callerPrincipal",
                    Value::Entity {
                        ty: "Bapa::Agent".into(),
                        id: p.into(),
                    },
                );
            if kind == "request" {
                b2 = b2.request_context_field("input", inp);
            }
            pinned_evs.push(b2.build());
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let s_sat5 = submit_all_steps(b_sat5.lowered(), &evs, false, &cfg);
        let s_u6 = submit_all_steps(b_unsat6.lowered(), &evs, false, &cfg);
        let s_ou = submit_all_steps(b_opt_unsat.lowered(), &evs, false, &cfg);
        let s_pu = submit_all_steps(b_part_unsat.lowered(), &pinned_evs, true, &part_cfg);
        for i in 0..evs.len() {
            if matches!(s_u6[i], Some((DecisionKind::Allow, _)))
                || matches!(s_ou[i], Some((DecisionKind::Allow, _)))
                || matches!(s_pu[i], Some((DecisionKind::Allow, _)))
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((ds, _)), Some(cpset)) = (&s_sat5[i], &bapa_ceil) {
                check_ceiling_oracle_step(&mut rep, b_sat5.lowered(), &evs[i], *ds, cpset, true);
            }
        }
    }
    assert!(
        rep.fragment_hits.get("BapaDistinct").copied().unwrap_or(0) > 0,
        "F6 BapaDistinct 触发计数必须 > 0"
    );
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const RHAI_PURE_SCHEMA: &str = r#"
namespace Rhai {
    entity Agent;
    entity Gateway;
    action "Check" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { x: Long, prompt: String } },
    };
}
"#;

async fn run_f7_pure_rhai_and_bare_scope(seed: u64, total_budget: usize) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F7".into(),
        name:
            "PureCompiledSmt Rhai (i64 边界/短路除零/StrMethod 65536B P0-11) + 裸作用域实体 P0-12"
                .into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();

    let cap_unsat_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::Cap(context.input.x) >= 20 };
    "#;
    let short_div_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::ShortDiv(context.input.x) == true };
    "#;
    let neg_ovf_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::Neg(context.input.x) > 0 };
    "#;
    let alert_sat_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::AlertLen(context.input.prompt) >= 5 };
    "#;
    let alert_unsat_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::AlertLen(context.input.prompt) < 0 };
    "#;
    let safelen_allow_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::SafeLen(context.input.prompt) == true };
    "#;
    let safelen_deny_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::SafeLen(context.input.prompt) == false };
    "#;

    let prov_cap = r#"{"availableProviders":{"Pure::Cap":{"argumentTypes":[{"paramType":"integer"}],"outputType":{"paramType":"integer"},"implementation":{"kind":"rhai","script":"fn evaluate(x) { if x > 0 { 10 } else { 5 } }"}}}}"#;
    let prov_sdiv = r#"{"availableProviders":{"Pure::ShortDiv":{"argumentTypes":[{"paramType":"integer"}],"outputType":{"paramType":"bool"},"implementation":{"kind":"rhai","script":"fn evaluate(x) { false && (1 / x == 0) }"}}}}"#;
    let prov_neg = r#"{"availableProviders":{"Pure::Neg":{"argumentTypes":[{"paramType":"integer"}],"outputType":{"paramType":"integer"},"implementation":{"kind":"rhai","script":"fn evaluate(x) { -x }"}}}}"#;
    let prov_alert = r#"{"availableProviders":{"Pure::AlertLen":{"argumentTypes":[{"paramType":"string"}],"outputType":{"paramType":"integer"},"implementation":{"kind":"rhai","script":"fn evaluate(s) { if s.contains(\"ALERT\") { s.len() } else { 0 } }"}}}}"#;
    let prov_slen = r#"{"availableProviders":{"Pure::SafeLen":{"argumentTypes":[{"paramType":"string"}],"outputType":{"paramType":"bool"},"implementation":{"kind":"rhai","script":"fn evaluate(s) { s.len() >= 0 }"}}}}"#;
    let slen_cfg = AnalysisConfig {
        solver_timeout_ms: 4_000,
        ..fuzz_config()
    };

    let b_cap = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        cap_unsat_src,
        Some(prov_cap),
        &cfg,
    );
    let b_sdiv = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        short_div_src,
        Some(prov_sdiv),
        &cfg,
    );
    let b_neg = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        neg_ovf_src,
        Some(prov_neg),
        &cfg,
    );
    let b_asat = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        alert_sat_src,
        Some(prov_alert),
        &cfg,
    );
    let b_aunsat = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        alert_unsat_src,
        Some(prov_alert),
        &cfg,
    );
    let b_sallow = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        safelen_allow_src,
        Some(prov_slen),
        &slen_cfg,
    );
    let b_sdeny = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        safelen_deny_src,
        Some(prov_slen),
        &cfg,
    );

    let (o_cap, o_sdiv_ne, o_sdiv_d, o_neg_ne, o_asat, o_aunsat, o_slen_ne, o_sdeny) = tokio::join!(
        check_always_denies(&b_cap, &cfg),
        check_never_errors(&b_sdiv, &cfg),
        check_always_denies(&b_sdiv, &cfg),
        check_never_errors(&b_neg, &cfg),
        check_always_denies(&b_asat, &cfg),
        check_always_denies(&b_aunsat, &cfg),
        check_never_errors(&b_sallow, &slen_cfg),
        check_always_denies(&b_sdeny, &cfg),
    );
    rep.solver_invocations += 8;

    let o_cap = o_cap.expect("F7 cap");
    assert!(
        matches!(&o_cap, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
        "F7 cap 须以 ExactKnown 证明: {o_cap:?}"
    );
    rep.bump_fragment("PureCompiledSmt");

    let o_sdiv_ne = o_sdiv_ne.expect("F7 sdiv ne");
    assert!(
        matches!(&o_sdiv_ne, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
        "F7 短路除零 check_never_errors 须以 ExactKnown 证明: {o_sdiv_ne:?}"
    );
    rep.bump_fragment("PureCompiledSmt");

    let o_sdiv_d = o_sdiv_d.expect("F7 sdiv deny");
    assert!(
        matches!(&o_sdiv_d, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown)
    );
    rep.bump_fragment("PureCompiledSmt");

    if let CheckOutcome::Counterexample { witness } = o_neg_ne.expect("F7 neg ne") {
        check_witness_recorded(&mut rep, &witness, &[(b_neg.lowered(), false)], &cfg);
    } else {
        panic!("F7 -i64::MIN 溢出必须产出 Counterexample");
    }

    match o_asat.expect("F7 alert sat") {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, &witness, &[(b_asat.lowered(), false)], &cfg);
        }
        other => panic!("F7 alert_sat 应产出 VerifiedReplay: {other:?}"),
    }
    let o_aunsat = o_aunsat.expect("F7 alert unsat");
    assert!(
        matches!(&o_aunsat, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown)
    );
    rep.bump_fragment("PureCompiledSmt");

    // P0-11 实证门禁：经 `rhai 1.27.0` (`func_call.rs:580-656`) + `rhai_codegen 3.3.0`
    // (`core::mem::take(args[0])`) 与原生 `Authorizer` 交叉核验，`len`/`contains`/`starts_with`/
    // `ends_with` 在 `> 65536` UTF-8 字节输入上均不抛 `ErrorDataTooLarge`，故 `check_never_errors`
    // 与原生执行一致返回 `Proved { ExactKnown }`。
    let o_slen_ne = o_slen_ne.expect("P0-11 slen ne");
    assert!(
        matches!(&o_slen_ne, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
        "P0-11 实证：`s.len() >= 0` 在 rhai 1.27.0 上对任意输入无错，应证得 ExactKnown Proved: {o_slen_ne:?}"
    );
    // 而 `s.len() >= 0 == false` 恒拒绝。
    let o_sdeny = o_sdeny.expect("F7 sdeny");
    assert!(
        matches!(&o_sdeny, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown)
    );
    rep.bump_fragment("PureCompiledSmt");

    // Oracle 4: 跨层一致性
    check_cross_tier_always_denies(&mut rep, &b_cap, &o_cap, &cfg).await;
    check_cross_tier_always_denies(&mut rep, &b_aunsat, &o_aunsat, &cfg).await;

    // P0-11 原生对抗样本：实测全部只读字符串方法（len()/contains/starts_with/ends_with）在 > 65536 UTF-8 字节输入上的真实行为
    let prov_all_str = r#"{"availableProviders":{"Pure::AllStr":{"argumentTypes":[{"paramType":"string"}],"outputType":{"paramType":"bool"},"implementation":{"kind":"rhai","script":"fn evaluate(s) { s.len() >= 0 && (s.contains(\"a\") || s.starts_with(\"中\") || s.ends_with(\"😀\")) }"}}}}"#;
    let all_str_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::AllStr(context.input.prompt) == true };
    "#;
    let b_all_str = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        all_str_src,
        Some(prov_all_str),
        &cfg,
    );
    let make_check_ev = |ts: i64, x: i64, prompt: String| {
        let inp = Value::Object(BTreeMap::from([
            ("x".into(), Value::Int(x)),
            ("prompt".into(), Value::String(prompt)),
        ]));
        Event::builder_for(&["Rhai", "Action"], "Check", "request")
            .timestamp(ts)
            .principal_for("Rhai::Agent", "alice")
            .resource_for("Rhai::Gateway", "gw")
            .request_context_field("input", inp.clone())
            .logged_field("input", inp)
            .build()
    };
    let boundary_cases = [
        ("ascii_65536_ok", "a".repeat(65_536)),
        ("ascii_65537_ok", "a".repeat(65_537)),
        ("cjk_21845_65535b_ok", "中".repeat(21_845)),
        ("cjk_21846_65538b_ok", "中".repeat(21_846)),
        ("emoji_16384_65536b_ok", "😀".repeat(16_384)),
        ("emoji_16385_65540b_ok", "😀".repeat(16_385)),
    ];
    for (tag, payload) in boundary_cases {
        let ev = make_check_ev(1, 0, payload);
        let out = replay_side(b_sallow.lowered(), std::slice::from_ref(&ev), false, &cfg)
            .expect("P0-11 原生重放");
        assert_eq!(
            out.decision,
            DecisionKind::Allow,
            "P0-11 {tag} s.len() 裁决不符"
        );
        assert!(
            out.errors.is_empty(),
            "P0-11 {tag} s.len() 意外报错: {:?}",
            out.errors
        );
        let all_out = replay_side(b_all_str.lowered(), std::slice::from_ref(&ev), false, &cfg)
            .expect("P0-11 all_str 原生重放");
        assert_eq!(
            all_out.decision,
            DecisionKind::Allow,
            "P0-11 {tag} all_str 裁决不符"
        );
        assert!(
            all_out.errors.is_empty(),
            "P0-11 {tag} all_str 意外报错: {:?}",
            all_out.errors
        );
        let deny_out = replay_side(b_sdeny.lowered(), std::slice::from_ref(&ev), false, &cfg)
            .expect("P0-11 sdeny 重放");
        assert_eq!(
            deny_out.decision,
            DecisionKind::Deny,
            "P0-11 {tag} sdeny 恒拒绝"
        );
    }

    // P0-12 裸作用域实体对抗与 RequestDomain 域收窄门禁
    let bare_schema = r#"
        namespace Rhai {
            entity User = { clearance: Long };
            entity Doc;
            action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: {} } };
        }
    "#;
    let bare_old_src = r#"
        forbid(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc)
        when { principal.clearance > 5 };
        permit(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc);
    "#;
    let bare_new_src = r#"
        permit(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc)
        when { principal.clearance <= 5 };
    "#;
    let req_raw_cfg = AnalysisConfig {
        domain: QueryDomain::RequestDomain,
        decision_mode: DecisionMode::CedarRaw,
        ..fuzz_config()
    };
    let b_bare_old = compile_inline(
        bare_schema,
        UNPINNED_NOTICE_EVENTS,
        bare_old_src,
        None,
        &req_raw_cfg,
    );
    let b_bare_new = compile_inline(
        bare_schema,
        UNPINNED_NOTICE_EVENTS,
        bare_new_src,
        None,
        &req_raw_cfg,
    );
    let bare_eq = check_equivalent(
        &b_bare_new,
        &b_bare_old,
        DeploymentSchedule::ColdStart,
        &req_raw_cfg,
    )
    .await
    .expect("P0-12 RequestDomain eq");
    rep.solver_invocations += 1;
    assert_comparison_contract(&bare_eq, "P0-12 RequestDomain bare scope");
    assert!(
        !bare_eq.passed && bare_eq.inconclusive,
        "P0-12: RequestDomain 收窄至 TypedImageDomain 后严禁置 passed=true: {bare_eq}"
    );
    assert!(bare_eq.env_outcomes.iter().any(|e| matches!(
        &e.outcome,
        CheckOutcome::Proved { scope } if scope.is_domain_narrowed()
    )));
    // 原生裸作用域实体（未调用 entity_for("Rhai::User", ...)）：CedarRaw 下 old=Allow, new=Deny；HostStrict 下双 Deny。
    let bare_ev = Event::builder_for(&["Rhai", "Action"], "Read", "request")
        .timestamp(1)
        .principal_for("Rhai::User", "bare_user")
        .resource_for("Rhai::Doc", "doc1")
        .request_context_field("input", Value::Object(BTreeMap::new()))
        .logged_field("input", Value::Object(BTreeMap::new()))
        .build();
    let old_raw_d = replay_side(
        b_bare_old.lowered(),
        std::slice::from_ref(&bare_ev),
        false,
        &req_raw_cfg,
    )
    .expect("bare old raw")
    .decision;
    let new_raw_d = replay_side(
        b_bare_new.lowered(),
        std::slice::from_ref(&bare_ev),
        false,
        &req_raw_cfg,
    )
    .expect("bare new raw")
    .decision;
    assert_eq!(old_raw_d, DecisionKind::Allow);
    assert_eq!(new_raw_d, DecisionKind::Deny);
    let old_strict_d = replay_side(
        b_bare_old.lowered(),
        std::slice::from_ref(&bare_ev),
        false,
        &cfg,
    )
    .expect("bare old strict")
    .decision;
    assert_eq!(old_strict_d, DecisionKind::Deny);

    // 随机迹压测（含 i64 极值、0、短/多字节/超 65536B 字符串）
    let long_ascii = "a".repeat(65_537);
    let long_cjk = "中".repeat(21_846);
    const XS: [i64; 9] = [
        i64::MIN,
        i64::MIN + 1,
        -100,
        -1,
        0,
        1,
        42,
        i64::MAX - 1,
        i64::MAX,
    ];
    const PROMPTS: [&str; 6] = ["", "ok", "ALERT", "prefix-ALERT-中文", "中中中", "SAFE"];
    let mut rng = Rng(seed);
    for t in 0..total_budget {
        let len = rng.range_usize(1, 5);
        let mut evs = Vec::with_capacity(len);
        for s in 0..len {
            let x = *rng.pick(&XS);
            let prompt = if t % 40 == 0 && s == 0 {
                long_cjk.clone()
            } else if t % 40 == 20 && s == 0 {
                long_ascii.clone()
            } else {
                (*rng.pick(&PROMPTS)).to_string()
            };
            evs.push(make_check_ev((t * 10 + s) as i64, x, prompt));
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        for r in submit_all_steps(b_cap.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
        }
        for r in submit_all_steps(b_sdiv.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny || !r.1.is_empty() {
                rep.soundness_mismatches += 1;
            }
        }
        for r in submit_all_steps(b_aunsat.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
        }
        for r in submit_all_steps(b_sdeny.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
        }
    }
    assert!(
        rep.fragment_hits
            .get("PureCompiledSmt")
            .copied()
            .unwrap_or(0)
            > 0,
        "F7 PureCompiledSmt 触发计数必须 > 0"
    );
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const HIER_SCHEMA: &str = r#"
namespace Hier {
    entity Org;
    entity Team in [Org];
    entity User in [Team];
    entity Role enum ["admin", "ops", "viewer"];
    entity Resource;
    action "Ping" appliesTo {
        principal: [User],
        resource: [Resource],
        context: { input: { tag: Long } },
    };
    action "Go" appliesTo {
        principal: [User],
        resource: [Resource],
        context: { input: { role: Role, tag: Long, amount: Long } },
    };
}
"#;

async fn run_f8_hierarchy_enum_live_update_neg_ts_let(
    seed: u64,
    total_budget: usize,
    max_switch_at: usize,
) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F8".into(),
        name:
            "实体层级 in + 封闭 enum + LiveUpdate{1..=4} (P0-4) + 负 i64 时间戳 + 多叶 let (P0-1)"
                .into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();

    // 8a. 实体层级 `in` + 封闭 `enum` 实体穷尽
    let h_tight_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when {
            principal in Hier::Team::"core"
            && principal in Hier::Org::"acme"
            && context.input.role == Hier::Role::"admin"
            && context.input.amount <= 500
        }
        when temporal { formerly within 60s Hier::Action::"Ping"::notice{} };
    "#;
    let h_loose_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when {
            principal in Hier::Org::"acme"
            && (context.input.role == Hier::Role::"admin" || context.input.role == Hier::Role::"ops")
        }
        when temporal { formerly within 120s Hier::Action::"Ping"::notice{} };
    "#;
    let enum_unsat_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource);
        forbid(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when {
            context.input.role == Hier::Role::"admin"
            || context.input.role == Hier::Role::"ops"
            || context.input.role == Hier::Role::"viewer"
        };
    "#;
    let b_ht = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, h_tight_src, None, &cfg);
    let b_hl = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, h_loose_src, None, &cfg);
    let b_eu = compile_inline(
        HIER_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        enum_unsat_src,
        None,
        &cfg,
    );
    let (r_himp, r_eu) = tokio::join!(
        check_implies(&b_ht, &b_hl, DeploymentSchedule::ColdStart, &cfg),
        check_always_denies(&b_eu, &cfg),
    );
    rep.solver_invocations += 2;
    let r_himp = r_himp.expect("F8 hierarchy imp");
    assert!(
        r_himp.passed,
        "F8 层级 + enum 紧策略须无界蕴含宽策略: {r_himp}"
    );
    assert!(matches!(
        r_eu.expect("F8 enum unsat"),
        CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
    ));
    rep.bump_fragment("ClosedEnumExhaustive");

    // 8b. P0-1 多叶 `let` 绑定回归：5 条独立 `when temporal { exists (x: Long). (x == k && ...) }`
    // 不得因局部 `let#0` 坍缩为 d=1 / J=4 而签发伪无界 Proved！
    let multi_let_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when temporal { exists (x: Long). (x == 1 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 2 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 3 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 4 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 5 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) };
    "#;
    let b_let = compile_inline(
        HIER_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        multi_let_src,
        None,
        &cfg,
    );
    rep.record_classification(&b_let, &cfg);
    let o_let = check_always_denies(&b_let, &cfg)
        .await
        .expect("F8 multi-let");
    rep.solver_invocations += 1;
    match &o_let {
        CheckOutcome::Counterexample { witness } => {
            assert!(
                witness.events.len() >= 6,
                "P0-1: 5 个互异 tag 至少需 6 个事件: len={}",
                witness.events.len()
            );
            check_witness_recorded(&mut rep, witness, &[(b_let.lowered(), false)], &cfg);
        }
        other => panic!("P0-1 回归：5 叶 let 绑定策略必须可满足，禁止伪 Proved: {other:?}"),
    }
    check_cross_tier_always_denies(&mut rep, &b_let, &o_let, &cfg).await;

    // 8c. P0-4 LiveUpdate { switch_at: 1..=4 }（紧缩、放宽无提前切换、切换前 Disjoint）
    let lu_deny_src = r#"
        forbid(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource);
    "#;
    let lu_allow_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource);
    "#;
    let b_deny = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, lu_deny_src, None, &cfg);
    let b_allow = compile_inline(
        HIER_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        lu_allow_src,
        None,
        &cfg,
    );
    let mut lu_pairs = Vec::new();
    for switch_at in 1usize..=max_switch_at {
        let sched = DeploymentSchedule::LiveUpdate { switch_at };
        let lcfg = AnalysisConfig {
            max_history_k: switch_at + 2,
            ..fuzz_config()
        };
        let (r_tight, r_loosen, r_disj) = tokio::join!(
            check_implies(&b_ht, &b_hl, sched, &lcfg),
            check_implies(&b_allow, &b_deny, sched, &lcfg),
            check_disjoint(&b_deny, &b_allow, sched, &lcfg),
        );
        rep.solver_invocations += 3;
        rep.bump_fragment("LiveUpdate");
        let r_tight = r_tight.expect("F8 lu tight");
        assert_comparison_contract(&r_tight, "F8 LiveUpdate tight => loose");
        assert!(
            r_tight.all_proved_allowing_bounded(),
            "F8 LiveUpdate switch_at={switch_at} 紧缩应成立: {r_tight}"
        );
        // P0-4: 放宽（old=deny, new=allow）在 switch_at >= 1 时的任何反例必须长度 > switch_at（禁止短迹提前切换！）
        let r_loosen = r_loosen.expect("F8 lu loosen");
        assert!(!r_loosen.passed);
        for e in &r_loosen.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                assert!(
                    witness.events.len() > switch_at,
                    "P0-4 违例：LiveUpdate switch_at={switch_at} 出现短迹提前切换 len={}",
                    witness.events.len()
                );
                rep.counterexamples_detected += 1;
                rep.verified_witnesses_checked += 1;
                if !verify_live_update_witness(
                    witness,
                    b_allow.lowered(),
                    b_deny.lowered(),
                    false,
                    switch_at,
                    &lcfg,
                ) {
                    rep.unreproducible_witnesses += 1;
                }
            }
        }
        // P0-4: 切换前 Disjoint（old=allow, new=deny），步 0 < switch_at 两流均跑 old(Allow)，必须 !passed！
        let r_disj = r_disj.expect("F8 lu disj");
        assert!(
            !r_disj.passed,
            "P0-4 回归：LiveUpdate switch_at={switch_at} 切换前 old 放行，Disjoint 不可为 passed=true: {r_disj}"
        );
        for e in &r_disj.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                rep.counterexamples_detected += 1;
                rep.verified_witnesses_checked += 1;
                if !verify_live_update_witness(
                    witness,
                    b_deny.lowered(),
                    b_allow.lowered(),
                    false,
                    switch_at,
                    &lcfg,
                ) {
                    rep.unreproducible_witnesses += 1;
                }
            }
        }
        lu_pairs.push(switch_at);
    }

    // Oracle 3: 从 SigmaKind::May 导出实体层级红线（不传 single_parent_types，确保 single_parent_axioms 为空）
    let sa_bud = AccessSummaryBudget {
        max_dims: 6,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };
    let hl_may = summarize_access(&b_hl, SigmaKind::May, &sa_bud, &cfg)
        .await
        .expect("F8 SA may");
    rep.solver_invocations += hl_may.iter().map(|r| r.queries_used).sum::<usize>();
    let hl_ceil = export_sound_ceiling_pset(&hl_may);

    // 负 i64 时间戳（跨越 0）+ 层级 DAG + enum + LiveUpdate{1..=4} 对抗随机迹
    const ROLES: [&str; 3] = ["admin", "ops", "viewer"];
    const TEAMS: [(&str, &str); 3] = [("core", "acme"), ("sec", "acme"), ("ext", "other")];
    let mut rng = Rng(seed);
    for t in 0..total_budget {
        let len = rng.range_usize(1, 12);
        let mut evs = Vec::with_capacity(len);
        // 混合负 i64 时间戳（如 [-50000, -10] 跨 0）与常规非负时间戳
        let mut ts = if t % 2 == 0 {
            -(rng.below(50_000) as i64) - 10
        } else {
            -(rng.below(150) as i64)
        };
        for idx in 0..len {
            if idx > 0 {
                ts += *rng.pick(&[0i64, 1, 15, 59, 60, 61, 119, 120, 121]);
            }
            let u = *rng.pick(&PRINCIPALS);
            let (team, org) = *rng.pick(&TEAMS);
            let role = *rng.pick(&ROLES);
            let tag = rng.range_usize(1, 6) as i64;
            let amt = *rng.pick(&AMOUNTS);
            let is_ping = idx + 1 < len && rng.below(2) == 0;
            let (act, kind, inp) = if is_ping {
                (
                    "Ping",
                    "notice",
                    Value::Object(BTreeMap::from([("tag".into(), Value::Int(tag))])),
                )
            } else {
                (
                    "Go",
                    "request",
                    Value::Object(BTreeMap::from([
                        (
                            "role".into(),
                            Value::Entity {
                                ty: "Hier::Role".into(),
                                id: role.into(),
                            },
                        ),
                        ("tag".into(), Value::Int(tag)),
                        ("amount".into(), Value::Int(amt)),
                    ])),
                )
            };
            let mut b = Event::builder_for(&["Hier", "Action"], act, kind)
                .timestamp(ts)
                .principal_for("Hier::User", u)
                .resource_for("Hier::Resource", "r0")
                .entity_for("Hier::Org", org, std::iter::empty::<(&str, Value)>())
                .entity_for("Hier::Team", team, std::iter::empty::<(&str, Value)>())
                .parents_for("Hier::Team", team, [("Hier::Org", org)])
                .entity_for("Hier::User", u, std::iter::empty::<(&str, Value)>())
                .parents_for("Hier::User", u, [("Hier::Team", team)])
                .logged_field("input", inp.clone());
            if kind == "request" {
                b = b.request_context_field("input", inp);
            }
            evs.push(b.build());
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let st = submit_all_steps(b_ht.lowered(), &evs, false, &cfg);
        let sl = submit_all_steps(b_hl.lowered(), &evs, false, &cfg);
        let se = submit_all_steps(b_eu.lowered(), &evs, false, &cfg);
        let sw = lu_pairs[t % lu_pairs.len()];
        let slu = submit_live_update_steps(b_ht.lowered(), b_hl.lowered(), sw, &evs, false, &cfg);
        for i in 0..evs.len() {
            if matches!(se[i], Some((DecisionKind::Allow, _))) {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((dl, _))) = (&st[i], &sl[i]) {
                if *dt == DecisionKind::Allow && *dl != DecisionKind::Allow {
                    rep.soundness_mismatches += 1;
                }
                if let Some(ref cpset) = hl_ceil {
                    // 注意：Hier 含 `principal in Org::"acme"`，仅在与 Dogwood 相同实体存储上检查；
                    // 裸实体下 Dogwood 恒 Deny，空实体亦平凡满足蕴含。
                    check_ceiling_oracle_step(&mut rep, b_hl.lowered(), &evs[i], *dl, cpset, false);
                }
            }
            if let (Some((dlu, _)), Some((dl, _))) = (&slu[i], &sl[i]) {
                if i < sw && dlu != dl {
                    rep.soundness_mismatches += 1;
                }
                if *dlu == DecisionKind::Allow && *dl != DecisionKind::Allow {
                    rep.soundness_mismatches += 1;
                }
            }
        }
    }
    assert!(
        rep.fragment_hits.get("LiveUpdate").copied().unwrap_or(0) > 0,
        "F8 LiveUpdate 触发计数必须 > 0"
    );
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

// ---------------------------------------------------------------------------
// 第一层：日常快速全片段回归套件（默认 cargo test 执行，F1–F8 共 ~720 条迹）
// ---------------------------------------------------------------------------

#[tokio::test]
async fn daily_matrix_formerly_clocks_and_mirrors() {
    let rep = run_f1_formerly_clocks_mirrors_and_sa(MASTER_SEED ^ 0xD101, 90, false).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.sa_coverage_misses, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_oracle_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_matrix_count_sum_and_engine_modes() {
    let rep = run_f2_tier2_count_sum_partition(MASTER_SEED ^ 0xD102, 90, false).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_oracle_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_matrix_previous_since_and_exists_binder() {
    let rep = run_f3_mem0_previous_since_binder(MASTER_SEED ^ 0xD103, 90).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_matrix_decision_modes_and_rhai_provider() {
    let rep = run_f4_decision_mode_decimal_rhai_and_perimeter(MASTER_SEED ^ 0xD104, 90).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_oracle_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_f5_clock_monitor_and_klru() {
    let rep = run_f5_clock_monitor(MASTER_SEED ^ 0xD105, 90).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_oracle_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_f6_bapa_distinct_strict_mirror() {
    let rep = run_f6_bapa_distinct_and_strict_mirror(MASTER_SEED ^ 0xD106, 90).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_oracle_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_f7_pure_rhai_str_cap_and_bare_scope() {
    let rep = run_f7_pure_rhai_and_bare_scope(MASTER_SEED ^ 0xD107, 90).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_f8_hierarchy_enum_live_update_neg_ts_let() {
    let rep = run_f8_hierarchy_enum_live_update_neg_ts_let(MASTER_SEED ^ 0xD108, 90, 2).await;
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_oracle_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
}

// ---------------------------------------------------------------------------
// 第二层：发布级 6,400 条固定种子全片段差分模糊压测（F1–F8 各 800 条）
// ---------------------------------------------------------------------------

fn run_family_thread<F, Fut>(f: F) -> FamilyReport
where
    F: FnOnce() -> Fut,
    Fut: std::future::Future<Output = FamilyReport>,
{
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("创建 tokio 运行时")
        .block_on(f())
}

#[test]
#[ignore]
fn release_campaign_6400_traces_and_export_summary() {
    const TRACES_PER_FAMILY: usize = 800;
    let total_t0 = Instant::now();
    let families = std::thread::scope(|s| {
        let h1 = s.spawn(|| {
            run_family_thread(|| {
                run_f1_formerly_clocks_mirrors_and_sa(MASTER_SEED ^ 0xF100, TRACES_PER_FAMILY, true)
            })
        });
        let h2 = s.spawn(|| {
            run_family_thread(|| {
                run_f2_tier2_count_sum_partition(MASTER_SEED ^ 0xF200, TRACES_PER_FAMILY, true)
            })
        });
        let h3 = s.spawn(|| {
            run_family_thread(|| {
                run_f3_mem0_previous_since_binder(MASTER_SEED ^ 0xF300, TRACES_PER_FAMILY)
            })
        });
        let h4 = s.spawn(|| {
            run_family_thread(|| {
                run_f4_decision_mode_decimal_rhai_and_perimeter(
                    MASTER_SEED ^ 0xF400,
                    TRACES_PER_FAMILY,
                )
            })
        });
        let h5 = s.spawn(|| {
            run_family_thread(|| run_f5_clock_monitor(MASTER_SEED ^ 0xF500, TRACES_PER_FAMILY))
        });
        let h6 = s.spawn(|| {
            run_family_thread(|| {
                run_f6_bapa_distinct_and_strict_mirror(MASTER_SEED ^ 0xF600, TRACES_PER_FAMILY)
            })
        });
        let h7 = s.spawn(|| {
            run_family_thread(|| {
                run_f7_pure_rhai_and_bare_scope(MASTER_SEED ^ 0xF700, TRACES_PER_FAMILY)
            })
        });
        let h8 = s.spawn(|| {
            run_family_thread(|| {
                run_f8_hierarchy_enum_live_update_neg_ts_let(
                    MASTER_SEED ^ 0xF800,
                    TRACES_PER_FAMILY,
                    4,
                )
            })
        });
        vec![
            h1.join().expect("F1 线程"),
            h2.join().expect("F2 线程"),
            h3.join().expect("F3 线程"),
            h4.join().expect("F4 线程"),
            h5.join().expect("F5 线程"),
            h6.join().expect("F6 线程"),
            h7.join().expect("F7 线程"),
            h8.join().expect("F8 线程"),
        ]
    });
    let elapsed_ms = total_t0.elapsed().as_millis() as u64;

    let total_traces: usize = families.iter().map(|f| f.traces).sum();
    let total_submitted_events: usize = families.iter().map(|f| f.submitted_events).sum();
    let total_solver_invocations: usize = families.iter().map(|f| f.solver_invocations).sum();
    let soundness_mismatches: usize = families.iter().map(|f| f.soundness_mismatches).sum();
    let sa_coverage_misses: usize = families.iter().map(|f| f.sa_coverage_misses).sum();
    let unreproducible_witnesses: usize = families.iter().map(|f| f.unreproducible_witnesses).sum();
    let verified_witnesses_checked: usize =
        families.iter().map(|f| f.verified_witnesses_checked).sum();
    let ceiling_oracle_checks: usize = families.iter().map(|f| f.ceiling_oracle_checks).sum();
    let ceiling_oracle_mismatches: usize =
        families.iter().map(|f| f.ceiling_oracle_mismatches).sum();
    let cross_tier_checks: usize = families.iter().map(|f| f.cross_tier_checks).sum();
    let cross_tier_mismatches: usize = families.iter().map(|f| f.cross_tier_mismatches).sum();

    let mut fragment_hits: BTreeMap<String, usize> = BTreeMap::new();
    for f in &families {
        for (k, v) in &f.fragment_hits {
            *fragment_hits.entry(k.clone()).or_default() += v;
        }
    }
    let f5_clock_monitor_hits = families[4]
        .fragment_hits
        .get("PropositionalClockMonitor")
        .copied()
        .unwrap_or(0);
    let f6_bapa_hits = families[5]
        .fragment_hits
        .get("BapaDistinct")
        .copied()
        .unwrap_or(0);
    let f7_pure_rhai_hits = families[6]
        .fragment_hits
        .get("PureCompiledSmt")
        .copied()
        .unwrap_or(0);
    let f8_live_update_hits = families[7]
        .fragment_hits
        .get("LiveUpdate")
        .copied()
        .unwrap_or(0);

    for f in &families {
        println!(
            "[{}] traces={} events={} solver={} ce={} wit={} ceil={}({}) xtier={}({}) mis={} sa_miss={} unrepro={} frags={:?} elapsed_ms={}",
            f.id,
            f.traces,
            f.submitted_events,
            f.solver_invocations,
            f.counterexamples_detected,
            f.verified_witnesses_checked,
            f.ceiling_oracle_checks,
            f.ceiling_oracle_mismatches,
            f.cross_tier_checks,
            f.cross_tier_mismatches,
            f.soundness_mismatches,
            f.sa_coverage_misses,
            f.unreproducible_witnesses,
            f.fragment_hits,
            f.elapsed_ms,
        );
    }
    println!(
        "[TOTAL] seed={MASTER_SEED:#018x} traces={total_traces} events={total_submitted_events} solver={total_solver_invocations} wit={verified_witnesses_checked} ceil={ceiling_oracle_checks} xtier={cross_tier_checks} mis={soundness_mismatches} elapsed_ms={elapsed_ms}"
    );

    assert_eq!(total_traces, 6_400, "发布级压测必须覆盖 6,400 条迹");
    assert_eq!(soundness_mismatches, 0, "发现健全性违例: {families:#?}");
    assert_eq!(sa_coverage_misses, 0, "发现分层抽象覆盖漏报: {families:#?}");
    assert_eq!(
        unreproducible_witnesses, 0,
        "发现无法独立重放的见证: {families:#?}"
    );
    assert_eq!(
        ceiling_oracle_mismatches, 0,
        "发现红线过近似违例: {families:#?}"
    );
    assert_eq!(
        cross_tier_mismatches, 0,
        "发现跨层一致性违例: {families:#?}"
    );
    assert!(f5_clock_monitor_hits > 0, "F5 ClockMonitor 命中数须 > 0");
    assert!(f6_bapa_hits > 0, "F6 BapaDistinct 命中数须 > 0");
    assert!(f7_pure_rhai_hits > 0, "F7 PureCompiledSmt 命中数须 > 0");
    assert!(f8_live_update_hits > 0, "F8 LiveUpdate 命中数须 > 0");
    assert!(ceiling_oracle_checks > 0, "红线跨引擎神谕检查数须 > 0");
    assert!(cross_tier_checks > 0, "跨层神谕检查数须 > 0");

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_full = command_stdout(Command::new("cvc5").arg("--version"));
    let summary = FuzzSummary {
        seed: MASTER_SEED,
        git_commit: command_stdout(
            Command::new("git")
                .current_dir(&repo_root)
                .args(["rev-parse", "HEAD"]),
        ),
        solver_version: cvc5_full
            .lines()
            .next()
            .unwrap_or("unavailable")
            .to_string(),
        rustc_version: command_stdout(Command::new(rustc_path).arg("--version")),
        os: std::env::consts::OS.to_string(),
        arch: std::env::consts::ARCH.to_string(),
        timestamp_utc: command_stdout(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ")),
        total_traces,
        total_submitted_events,
        total_solver_invocations,
        soundness_mismatches,
        sa_coverage_misses,
        unreproducible_witnesses,
        verified_witnesses_checked,
        ceiling_oracle_checks,
        ceiling_oracle_mismatches,
        cross_tier_checks,
        cross_tier_mismatches,
        f5_clock_monitor_hits,
        f6_bapa_hits,
        f7_pure_rhai_hits,
        f8_live_update_hits,
        fragment_hits,
        elapsed_ms,
        families,
    };
    let out_path = repo_root.join("docs/benchmarks/phase5-fuzz-summary.json");
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("创建 docs/benchmarks 目录");
    }
    let json = serde_json::to_string_pretty(&summary).expect("序列化 JSON 摘要");
    fs::write(&out_path, format!("{json}\n")).expect("写入 phase5-fuzz-summary.json");
    println!("[EXPORTED] {}", out_path.display());
}
