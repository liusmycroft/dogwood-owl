//! Phase 5 双层差分模糊压测与健全性验真套件（决策 1A）。
//! 第一层：默认 `cargo test` 执行的极速多矩阵回归套件（约 320 条随机多事件迹，目标耗时 <= 2.5s）。
//! 第二层：`#[ignore]` 标记的发布级 5,500 条随机多事件迹压力验真，覆盖 F1–F6 六大策略族群并导出 JSON 摘要。

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::str::FromStr;
use std::time::Instant;

use cedar_policy::EntityUid;
use dogwood_language::{
    Authorizer, Event, LoweredPolicySet, PolicySchema, ProviderDeclarations, ServiceSchema, Value,
};
use dogwood_owl::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, QuotaRuleConfig,
    ResourcePerimeter, StaticExemptionDecl, check_data_perimeter, run_static_defect_checks,
};
use dogwood_owl::report::{DefectKind, PerimeterDimension, Severity};
use dogwood_owl::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SigmaKind, SummaryCube, summarize_access,
};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle, DecisionKind,
    DecisionMode, DeploymentSchedule, EngineMode, MirrorMode, ProviderModelTier, TierLevel,
    TraceWitness, WitnessStatus, apply_decision_mode, check_always_denies, check_disjoint,
    check_equivalent, check_implies, check_never_errors, classify_bundle,
    solve_cross_partition_bleed,
};
use serde::Serialize;

const MASTER_SEED: u64 = 0x5A5E_2026_D060_0F05;

const ENTITY_TYPE_WHITELIST: [&str; 6] = [
    "Fuzz::Agent",
    "Fuzz::Account",
    "Fuzz::Org",
    "Perim::Agent",
    "Perim::Resource",
    "Perim::Org",
];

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
    elapsed_ms: u64,
}

#[derive(Debug, Serialize)]
struct FuzzSummary {
    seed: u64,
    total_traces: usize,
    total_submitted_events: usize,
    total_solver_invocations: usize,
    soundness_mismatches: usize,
    sa_coverage_misses: usize,
    unreproducible_witnesses: usize,
    verified_witnesses_checked: usize,
    elapsed_ms: u64,
    families: Vec<FamilyReport>,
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

fn build_service(events_src: &str, with_rhai: bool) -> ServiceSchema {
    let mut b = ServiceSchema::builder().event_schema_str(events_src);
    if with_rhai {
        let decls = ProviderDeclarations::from_json(RHAI_PROVIDERS_JSON).expect("解析 Rhai provider");
        b = b.providers(decls);
    }
    b.build().expect("构建 ServiceSchema")
}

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
    let svc = build_service(ev_src, with_rhai);
    let pol = PolicySchema::from_cedarschema_str(CORE_SCHEMA).expect("解析 CORE_SCHEMA");
    CompiledDogwoodBundle::from_source(policy_src, &svc, &pol, cfg).expect("编译核心策略")
}

fn split_uid(raw: &str) -> (String, String) {
    let uid = EntityUid::from_str(raw).unwrap_or_else(|e| panic!("非法 EntityUid `{raw}`: {e}"));
    (uid.type_name().to_string(), uid.id().unescaped().to_string())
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
            map.iter().map(|(k, v)| (k.clone(), json_to_value(v))).collect(),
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
                        .map(|m| m.iter().map(|(k, v)| (k.clone(), json_to_value(v))).collect())
                        .unwrap_or_default();
                    b = b.entity_for(&ety, &eid, attrs.iter().map(|(k, v)| (k.as_str(), v.clone())));
                    if !ent.parents.is_empty() {
                        let ps: Vec<(String, String)> =
                            ent.parents.iter().map(|p| split_uid(p)).collect();
                        b = b.parents_for(&ety, &eid, ps.iter().map(|(t, i)| (t.as_str(), i.as_str())));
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

fn replay_side(
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Option<ReplayOutcome> {
    let mirror = cfg.mirror.as_mirror_rule();
    let mut b = Authorizer::builder(lowered.clone()).mirror_rule(mirror);
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建独立 Authorizer");
    let mut mask = Vec::with_capacity(events.len());
    let mut last_resp = None;
    for (step, ev) in events.iter().enumerate() {
        match az.submit(ev) {
            Ok(None) => mask.push(true),
            Err(_) => mask.push(false),
            Ok(Some(resp)) => {
                mask.push(lowered.check_event_conformance(ev, mirror).is_ok());
                if step == events.len() - 1 {
                    last_resp = Some(resp);
                }
            }
        }
    }
    let resp = last_resp?;
    let (decision, errors) = apply_decision_mode(&resp, cfg.decision_mode);
    let rules = resp.diagnostics().reason().map(|r| r.cedar_policy_id.clone()).collect();
    Some(ReplayOutcome { decision, rules, errors, mask })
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

fn logged_field_val<'a>(ev: &'a Event, path: &[&str]) -> Option<&'a Value> {
    ev.logged_leaves().into_iter().find_map(|(p, v)| {
        (p.len() == path.len()
            && p.iter().zip(path).all(|(a, b)| a == b)
            && !v.is_null())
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
        .filter(|ev| keys.iter().all(|k| logged_field_val(ev, k) == logged_field_val(cur, k)))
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

const PRINCIPALS: [&str; 4] = ["alice", "bob", "carol", "vip"];
const RESOURCES: [&str; 2] = ["acct-a", "acct-b"];
const SESSIONS: [&str; 3] = ["s0", "s1", "s2"];
const TIERS: [&str; 3] = ["gold", "silver", "guest"];
const PAYLOADS: [&str; 5] = ["SECRET token", "WARN draft", "benign note", "SECRET report", ""];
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
            Value::Entity { ty: "Fuzz::Agent".into(), id: logged_principal.into() },
        )
        .logged_field(
            "callerResource",
            Value::Entity { ty: "Fuzz::Account".into(), id: resource.into() },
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
            if idx == 0 { rng.below(50) as i64 } else { prev + rng.below(span + 1) as i64 }
        }
        ClockDiscipline::StrictTicks => {
            if idx == 0 { rng.below(50) as i64 } else { prev + 1 + rng.below(span.max(1)) as i64 }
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
                0 => ("Login", "notice", Value::Object(BTreeMap::from([("user".into(), Value::String(p.into()))])), false),
                1 => ("Approve", "notice", Value::Object(BTreeMap::from([("user".into(), Value::String(p.into())), ("limit".into(), Value::Int(*rng.pick(&AMOUNTS)))])), false),
                2 => ("Revoke", "notice", Value::Object(BTreeMap::from([("user".into(), Value::String(p.into()))])), false),
                3 => ("Approve", "request", Value::Object(BTreeMap::from([("user".into(), Value::String(p.into())), ("limit".into(), Value::Int(*rng.pick(&AMOUNTS)))])), false),
                4 => {
                    let mut m = BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("amount".into(), Value::Int(amt)),
                        ("tier".into(), Value::String((*rng.pick(&TIERS)).into())),
                    ]);
                    if rng.below(2) == 0 {
                        m.insert("bonus".into(), Value::Int(amt));
                    }
                    ("Transfer", "request", Value::Object(m), events.len() + 2 < len && rng.below(2) == 0)
                }
                _ => {
                    let pl = *rng.pick(&PAYLOADS);
                    ("Scan", "request", Value::Object(BTreeMap::from([("payload".into(), Value::String(pl.into())), ("amount".into(), Value::Int(amt))])), events.len() + 2 < len && rng.below(2) == 0)
                }
            }
        };
        events.push(make_core_event(ts, action, kind, p, lp, r, s, input.clone(), None, omit_sess, seq));
        if emit_resp {
            ts = next_timestamp(rng, ts, events.len(), opts.clock, opts.step_span.min(10));
            let out = if action == "Scan" {
                Value::Object(BTreeMap::from([("flagged".into(), Value::Bool(false))]))
            } else {
                Value::Object(BTreeMap::from([("status".into(), Value::String("ok".into()))]))
            };
            events.push(make_core_event(ts, action, "response", p, lp, r, s, input, Some(out), omit_sess, seq));
        }
        seq += 1;
    }
    events
}

// ---------------------------------------------------------------------------
// 分层抽象（Sigma_zero / Sigma_may / Sigma_cond）覆盖判定与 M1 反链校验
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
        let val = if key == "principal" { &req.principal } else { &req.resource };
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
        eqs.insert((*k).to_string(), vs.iter().map(|s| (*s).to_string()).collect());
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
// 第一层：日常极速回归套件（默认 cargo test 执行，合计 320 条随机迹，目标 <= 2.5s）
// ---------------------------------------------------------------------------

#[tokio::test]
async fn daily_matrix_formerly_clocks_and_mirrors() {
    let tight_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount < 5000 }
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} };
    "#;
    let loose_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 15m Fuzz::Action::"Approve"::notice{} };
    "#;
    let pairs = [
        (ClockDiscipline::Nondecreasing, MirrorMode::Strict),
        (ClockDiscipline::Arrival, MirrorMode::Current),
        (ClockDiscipline::StrictTicks, MirrorMode::Unchecked),
    ];
    let mut rng = Rng(MASTER_SEED ^ 0xD101);
    for (clock, mirror) in pairs {
        let cfg = AnalysisConfig { clock, mirror, ..AnalysisConfig::default() };
        let lhs = compile_core(tight_src, true, false, &cfg);
        let rhs = compile_core(loose_src, true, false, &cfg);
        let rep = check_implies(&lhs, &rhs, DeploymentSchedule::ColdStart, &cfg)
            .await
            .expect("formerly check_implies");
        assert!(rep.passed, "({clock}, {mirror}) 紧窗口应蕴含宽窗口: {rep}");
        for _ in 0..24 {
            let evs = gen_core_trace(&mut rng, TraceGenOpts {
                min_len: 3, max_len: 10, clock, mirror, extreme_amounts: false,
                end_action: "Transfer", step_span: 220, include_scan: false,
            });
            let ls = submit_all_steps(lhs.lowered(), &evs, false, &cfg);
            let rs = submit_all_steps(rhs.lowered(), &evs, false, &cfg);
            for (l, r) in ls.into_iter().zip(rs) {
                if let (Some((ld, _)), Some((rd, _))) = (l, r) {
                    assert!(ld != DecisionKind::Allow || rd == DecisionKind::Allow);
                }
            }
        }
    }
}

#[tokio::test]
async fn daily_matrix_count_sum_and_engine_modes() {
    let cnt_hi = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { temporal { count_within(1h, Fuzz::Action::"Transfer"::request{}) >= 4 } };
    "#;
    let cnt_lo = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { temporal { count_within(1h, Fuzz::Action::"Transfer"::request{}) >= 2 } };
    "#;
    let sum_tight = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total <= 500
            )
        };
    "#;
    let sum_loose = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total <= 1000
            )
        };
    "#;
    let mut rng = Rng(MASTER_SEED ^ 0xD102);
    for (engine_mode, clock) in [
        (EngineMode::Global, ClockDiscipline::Nondecreasing),
        (EngineMode::Partitioned, ClockDiscipline::StrictTicks),
    ] {
        let cfg = AnalysisConfig { engine_mode, clock, ..AnalysisConfig::default() };
        let part = engine_mode == EngineMode::Partitioned;
        let (c_hi, c_lo) = (compile_core(cnt_hi, true, false, &cfg), compile_core(cnt_lo, true, false, &cfg));
        let (s_hi, s_lo) = (compile_core(sum_tight, true, false, &cfg), compile_core(sum_loose, true, false, &cfg));
        let (rc, rs) = tokio::join!(
            check_implies(&c_hi, &c_lo, DeploymentSchedule::ColdStart, &cfg),
            check_implies(&s_hi, &s_lo, DeploymentSchedule::ColdStart, &cfg),
        );
        assert!(rc.expect("count implies").passed);
        assert!(rs.expect("sum implies").passed);
        for _ in 0..32 {
            let evs = gen_core_trace(&mut rng, TraceGenOpts {
                min_len: 3, max_len: 10, clock, mirror: MirrorMode::Strict,
                extreme_amounts: false, end_action: "Transfer", step_span: 600, include_scan: false,
            });
            for (l, r) in submit_all_steps(c_hi.lowered(), &evs, part, &cfg)
                .into_iter()
                .zip(submit_all_steps(c_lo.lowered(), &evs, part, &cfg))
            {
                if let (Some((ld, _)), Some((rd, _))) = (l, r) {
                    assert!(ld != DecisionKind::Allow || rd == DecisionKind::Allow);
                }
            }
            for (l, r) in submit_all_steps(s_hi.lowered(), &evs, part, &cfg)
                .into_iter()
                .zip(submit_all_steps(s_lo.lowered(), &evs, part, &cfg))
            {
                if let (Some((ld, _)), Some((rd, _))) = (l, r) {
                    assert!(ld != DecisionKind::Allow || rd == DecisionKind::Allow);
                }
            }
        }
    }
}

#[tokio::test]
async fn daily_matrix_previous_since_and_exists_binder() {
    let prev_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { previous within 30s Fuzz::Action::"Approve"::notice{} };
    "#;
    let form_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 1m Fuzz::Action::"Approve"::notice{} };
    "#;
    let binder_src = r#"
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
    let cfg = AnalysisConfig { max_history_k: 4, ..AnalysisConfig::default() };
    let b_prev = compile_core(prev_src, true, false, &cfg);
    let b_form = compile_core(form_src, true, false, &cfg);
    let b_bind = compile_core(binder_src, true, false, &cfg);
    let (r_pf, r_bd) = tokio::join!(
        check_implies(&b_prev, &b_form, DeploymentSchedule::ColdStart, &cfg),
        check_always_denies(&b_bind, &cfg),
    );
    assert!(r_pf.expect("previous => formerly").passed);
    if let CheckOutcome::Counterexample { witness } = r_bd.expect("binder sat") {
        assert!(verify_witness(&witness, &[(b_bind.lowered(), false)], &cfg));
    } else {
        panic!("exists + since 策略应产出 VerifiedReplay 放行见证");
    }
    let mut rng = Rng(MASTER_SEED ^ 0xD103);
    for _ in 0..64 {
        let evs = gen_core_trace(&mut rng, TraceGenOpts {
            min_len: 3, max_len: 5, clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict, extreme_amounts: false,
            end_action: "Transfer", step_span: 25, include_scan: false,
        });
        for (l, r) in submit_all_steps(b_prev.lowered(), &evs, false, &cfg)
            .into_iter()
            .zip(submit_all_steps(b_form.lowered(), &evs, false, &cfg))
        {
            if let (Some((ld, _)), Some((rd, _))) = (l, r) {
                assert!(ld != DecisionKind::Allow || rd == DecisionKind::Allow);
            }
        }
    }
}

#[tokio::test]
async fn daily_matrix_decision_modes_and_rhai_provider() {
    let old_ovf = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount + 9223372036854775807 > 0 };
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
    "#;
    let new_safe = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
    "#;
    let rhai_sat = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload like "*SECRET*" }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;
    let rhai_euf_unsat = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when guardrails {
            Risk::Score(context.input.payload).at(decimal("0.90")) == true
            && Risk::Score(context.input.payload).at(decimal("0.90")) == false
        };
    "#;
    let strict = AnalysisConfig::default();
    let raw = AnalysisConfig { decision_mode: DecisionMode::CedarRaw, ..AnalysisConfig::default() };
    let (bo_s, bn_s) = (compile_core(old_ovf, true, false, &strict), compile_core(new_safe, true, false, &strict));
    let (bo_r, bn_r) = (compile_core(old_ovf, true, false, &raw), compile_core(new_safe, true, false, &raw));
    let (bsat, bunsat) = (compile_core(rhai_sat, true, true, &strict), compile_core(rhai_euf_unsat, true, true, &strict));
    let (rs, rr, r_prov, r_euf) = tokio::join!(
        check_implies(&bn_s, &bo_s, DeploymentSchedule::ColdStart, &strict),
        check_implies(&bn_r, &bo_r, DeploymentSchedule::ColdStart, &raw),
        check_always_denies(&bsat, &strict),
        check_always_denies(&bunsat, &strict),
    );
    let rs = rs.expect("HostStrict implies");
    assert!(!rs.passed);
    for e in &rs.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            assert!(verify_witness(witness, &[(bn_s.lowered(), false), (bo_s.lowered(), false)], &strict));
        }
    }
    assert!(rr.expect("CedarRaw implies").passed);
    if let CheckOutcome::Counterexample { witness } = r_prov.expect("rhai sat") {
        assert!(verify_witness(&witness, &[(bsat.lowered(), false)], &strict));
    } else {
        panic!("Rhai 满足分支应产出 VerifiedReplay");
    }
    assert!(matches!(r_euf.expect("rhai euf unsat"), CheckOutcome::Proved { .. }));

    let mut rng = Rng(MASTER_SEED ^ 0xD104);
    for i in 0..60 {
        let evs = gen_core_trace(&mut rng, TraceGenOpts {
            min_len: 3, max_len: 10, clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict, extreme_amounts: true,
            end_action: if i % 2 == 0 { "Transfer" } else { "Scan" },
            step_span: 60, include_scan: true,
        });
        for (l, r) in submit_all_steps(bn_r.lowered(), &evs, false, &raw)
            .into_iter()
            .zip(submit_all_steps(bo_r.lowered(), &evs, false, &raw))
        {
            if let (Some((ld, _)), Some((rd, _))) = (l, r) {
                assert!(ld != DecisionKind::Allow || rd == DecisionKind::Allow);
            }
        }
        for s in submit_all_steps(bunsat.lowered(), &evs, false, &strict).into_iter().flatten() {
            assert_eq!(s.0, DecisionKind::Deny);
        }
    }
}

#[tokio::test]
async fn daily_matrix_sa_zero_may_and_budget_cap() {
    let pol = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.tier == "gold" };
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.tier == "silver" }
        when temporal { formerly within 10m Fuzz::Action::"Approve"::notice{} };
    "#;
    let cfg = AnalysisConfig::default();
    let full = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };
    let cap = AccessSummaryBudget {
        max_queries: 3,
        max_dims: 4,
        ..AccessSummaryBudget::default()
    };
    let bundle = compile_core(pol, true, false, &cfg);
    let (z, m, mc) = tokio::join!(
        summarize_access(&bundle, SigmaKind::Zero, &full, &cfg),
        summarize_access(&bundle, SigmaKind::May, &full, &cfg),
        summarize_access(&bundle, SigmaKind::May, &cap, &cfg),
    );
    let (z, m, mc) = (z.expect("zero"), m.expect("may"), mc.expect("may_cap"));
    assert!(!has_duplicate_cubes(&z) && !has_duplicate_cubes(&m) && !has_duplicate_cubes(&mc));
    let eqs = collect_eqs(&[("context.input.tier", &[r#""gold""#, r#""silver""#])], &[&z, &m, &mc]);
    let mut rng = Rng(MASTER_SEED ^ 0xD105);
    for _ in 0..60 {
        let evs = gen_core_trace(&mut rng, TraceGenOpts {
            min_len: 3, max_len: 10, clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict, extreme_amounts: false,
            end_action: "Transfer", step_span: 300, include_scan: false,
        });
        for (idx, dec_opt) in submit_all_steps(bundle.lowered(), &evs, false, &cfg).into_iter().enumerate() {
            if let Some((DecisionKind::Allow, _)) = dec_opt {
                let c = static_coord_from_event(&evs[idx]);
                assert!(summary_covers(&m, &c, &eqs));
                assert!(summary_covers(&mc, &c, &eqs));
                if idx == 0 {
                    assert!(summary_covers(&z, &c, &eqs));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 第二层：发布级 5,500 条随机多事件迹压力验真套件（F1–F6）
// ---------------------------------------------------------------------------

async fn run_f1_formerly_clocks_mirrors(seed: u64) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F1".into(),
        name: "Tier-0/1 静态 + 多窗口 formerly + forbid 遮蔽（3x3 时钟×镜像矩阵）".into(),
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
    let clocks = [ClockDiscipline::Nondecreasing, ClockDiscipline::Arrival, ClockDiscipline::StrictTicks];
    let mirrors = [MirrorMode::Strict, MirrorMode::Current, MirrorMode::Unchecked];
    let mut rng = Rng(seed);
    let mut combo_idx = 0usize;
    for &clock in &clocks {
        for &mirror in &mirrors {
            let cfg = AnalysisConfig { clock, mirror, ..AnalysisConfig::default() };
            let tight = compile_core(tight_src, true, false, &cfg);
            let loose = compile_core(loose_src, true, false, &cfg);
            let ea = compile_core(equiv_a, true, false, &cfg);
            let eb = compile_core(equiv_b, true, false, &cfg);
            let dr = compile_core(disj_rhs, true, false, &cfg);
            let ovf = compile_core(ovf_src, true, false, &cfg);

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
                r_imp.expect("F1 imp"), r_rev.expect("F1 rev"), r_eq.expect("F1 eq"),
                r_disj.expect("F1 disj"), r_safe.expect("F1 safe"), r_err.expect("F1 err"),
            );
            assert!(r_imp.passed && r_eq.passed && r_disj.passed, "F1 ({clock},{mirror}) 应 Proved");
            assert!(!r_rev.passed, "F1 ({clock},{mirror}) 反向应产反例");
            assert!(matches!(r_safe, CheckOutcome::Proved { .. }));
            for e in &r_rev.env_outcomes {
                if let CheckOutcome::Counterexample { witness } = &e.outcome {
                    check_witness_recorded(&mut rep, witness, &[(loose.lowered(), false), (tight.lowered(), false)], &cfg);
                }
            }
            if let CheckOutcome::Counterexample { witness } = r_err {
                check_witness_recorded(&mut rep, &witness, &[(ovf.lowered(), false)], &cfg);
            } else {
                panic!("F1 ovf 应产出错误反例");
            }
            let n_traces = if combo_idx < 5 { 106 } else { 105 };
            combo_idx += 1;
            for _ in 0..n_traces {
                let evs = gen_core_trace(&mut rng, TraceGenOpts {
                    min_len: 3, max_len: 18, clock, mirror, extreme_amounts: false,
                    end_action: "Transfer", step_span: 240, include_scan: false,
                });
                rep.traces += 1;
                rep.submitted_events += evs.len();
                let st = submit_all_steps(tight.lowered(), &evs, false, &cfg);
                let sl = submit_all_steps(loose.lowered(), &evs, false, &cfg);
                let sea = submit_all_steps(ea.lowered(), &evs, false, &cfg);
                let seb = submit_all_steps(eb.lowered(), &evs, false, &cfg);
                let sdr = submit_all_steps(dr.lowered(), &evs, false, &cfg);
                for i in 0..evs.len() {
                    if let (Some((dt, et)), Some((dl, _))) = (&st[i], &sl[i])
                        && (!et.is_empty() || (*dt == DecisionKind::Allow && *dl != DecisionKind::Allow))
                    {
                        rep.soundness_mismatches += 1;
                    }
                    if let (Some((da, _)), Some((db, _))) = (&sea[i], &seb[i]) && da != db {
                        rep.soundness_mismatches += 1;
                    }
                    if let (Some((dt, _)), Some((dd, _))) = (&st[i], &sdr[i])
                        && *dt == DecisionKind::Allow && *dd == DecisionKind::Allow
                    {
                        rep.soundness_mismatches += 1;
                    }
                }
            }
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f2_tier2_count_sum_partition(seed: u64) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F2".into(),
        name: "Tier-2 count/sum 线性重数 + Global vs Partitioned + 跨分区串扰 (#3)".into(),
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
    let sum_eq_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{} && tp(t)) && a == 25
                )) == total && total <= 100
            )
        };
    "#;
    let bleed_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 1h Fuzz::Action::"Approve"::notice{} };
    "#;
    let def_cfg = AnalysisConfig::default();
    let buggy = compile_core(bleed_src, false, false, &def_cfg);
    let fixed = compile_core(bleed_src, true, false, &def_cfg);
    let iso_keys = vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]];
    let buggy_env = buggy.envs().iter().find(|e| e.env_summary().action.contains("Transfer")).unwrap();
    let fixed_env = fixed.envs().iter().find(|e| e.env_summary().action.contains("Transfer")).unwrap();
    let (rb_bad, rb_ok) = tokio::join!(
        solve_cross_partition_bleed(&buggy, buggy_env, &iso_keys, &def_cfg),
        solve_cross_partition_bleed(&fixed, fixed_env, &iso_keys, &def_cfg),
    );
    rep.solver_invocations += 2;
    match rb_bad.expect("F2 bleed bad") {
        CheckOutcome::Counterexample { witness } => {
            rep.counterexamples_detected += 1;
            rep.verified_witnesses_checked += 1;
            if !verify_bleed_witness(&witness, buggy.lowered(), &[&["callerPrincipal"], &["sessionId"]], &def_cfg) {
                rep.unreproducible_witnesses += 1;
            }
        }
        other => panic!("F2 未 pin sessionId 应检出跨分区泄漏: {other:?}"),
    }
    assert!(matches!(rb_ok.expect("F2 bleed ok"), CheckOutcome::Proved { .. }));

    let mut rng = Rng(seed);
    let clocks = [
        (ClockDiscipline::Nondecreasing, 320usize),
        (ClockDiscipline::StrictTicks, 315usize),
        (ClockDiscipline::Arrival, 315usize),
    ];
    for (clock, n_traces) in clocks {
        let g_cfg = AnalysisConfig { clock, engine_mode: EngineMode::Global, ..AnalysisConfig::default() };
        let p_cfg = AnalysisConfig { clock, engine_mode: EngineMode::Partitioned, ..AnalysisConfig::default() };
        let (c4g, c2g) = (compile_core(cnt4, true, false, &g_cfg), compile_core(cnt2, true, false, &g_cfg));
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
        let (seq_g, seq_p) = (
            compile_core(sum_eq_src, true, false, &g_cfg),
            compile_core(sum_eq_src, true, false, &p_cfg),
        );
        assert_eq!(classify_bundle(&s5g, &g_cfg).unwrap().tier, TierLevel::Tier2ExactDecidable);

        let (rc_ok, rc_rev, rc_eq, rs_ok, rs_ok_p, rs_rev, rs_eq, rs_disj) = tokio::join!(
            check_implies(&c4g, &c2g, DeploymentSchedule::ColdStart, &g_cfg),
            check_implies(&c2g, &c4g, DeploymentSchedule::ColdStart, &g_cfg),
            check_equivalent(&c4g, &c4p, DeploymentSchedule::ColdStart, &g_cfg),
            check_implies(&s5g, &s10g, DeploymentSchedule::ColdStart, &g_cfg),
            check_implies(&s5p, &s10p, DeploymentSchedule::ColdStart, &p_cfg),
            check_implies(&s10g, &s5g, DeploymentSchedule::ColdStart, &g_cfg),
            check_equivalent(&seq_g, &seq_p, DeploymentSchedule::ColdStart, &g_cfg),
            check_disjoint(&s5g, &sg10, DeploymentSchedule::ColdStart, &g_cfg),
        );
        rep.solver_invocations += 8;
        assert!(rc_ok.unwrap().passed && rc_eq.unwrap().passed);
        let (rs_ok, rs_ok_p, rs_eq, rs_disj) =
            (rs_ok.unwrap(), rs_ok_p.unwrap(), rs_eq.unwrap(), rs_disj.unwrap());
        assert!(rs_ok.passed && rs_ok_p.passed, "F2 ({clock}) sum_le500 => sum_le1000 失败");
        assert!(rs_eq.passed, "F2 ({clock}) 加权 sum global == part 失败: {rs_eq:?}");
        assert!(rs_disj.passed, "F2 ({clock}) sum_le500 disjoint sum_ge1000 失败: {rs_disj:?}");
        for e in &rc_rev.unwrap().env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(&mut rep, witness, &[(c2g.lowered(), false), (c4g.lowered(), false)], &g_cfg);
            }
        }
        for e in &rs_rev.unwrap().env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(&mut rep, witness, &[(s10g.lowered(), false), (s5g.lowered(), false)], &g_cfg);
            }
        }
        for _ in 0..n_traces {
            let evs = gen_core_trace(&mut rng, TraceGenOpts {
                min_len: 3, max_len: 18, clock, mirror: MirrorMode::Strict,
                extreme_amounts: false, end_action: "Transfer", step_span: 900, include_scan: false,
            });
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
                if let (Some((d4g, _)), Some((d4p, _)), Some((d2, _))) = (&a_c4g[i], &a_c4p[i], &a_c2g[i])
                    && (d4g != d4p || (*d4g == DecisionKind::Allow && *d2 != DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((d5g, _)), Some((d5p, _)), Some((d10, _)), Some((dg, _))) =
                    (&a_s5g[i], &a_s5p[i], &a_s10[i], &a_sg10[i])
                    && (d5g != d5p
                        || (*d5g == DecisionKind::Allow && *d10 != DecisionKind::Allow)
                        || (*d5g == DecisionKind::Allow && *dg == DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
            }
            let cur = evs.last().unwrap();
            let iso: Vec<Event> = evs
                .iter()
                .filter(|ev| {
                    logged_field_val(ev, &["callerPrincipal"]) == logged_field_val(cur, &["callerPrincipal"])
                        && logged_field_val(ev, &["sessionId"]) == logged_field_val(cur, &["sessionId"])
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

async fn run_f3_tier3_previous_since_binder(seed: u64) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F3".into(),
        name: "Tier-3 previous/since + exists 值绑定变量 + 有界 K 精确性".into(),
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

    let k2 = AnalysisConfig { max_history_k: 2, ..AnalysisConfig::default() };
    let k4 = AnalysisConfig { max_history_k: 4, ..AnalysisConfig::default() };
    let k4_part = AnalysisConfig { engine_mode: EngineMode::Partitioned, ..k4.clone() };
    let arr_k3 = AnalysisConfig { clock: ClockDiscipline::Arrival, max_history_k: 3, ..AnalysisConfig::default() };
    let arr_k3_part = AnalysisConfig { engine_mode: EngineMode::Partitioned, ..arr_k3.clone() };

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
    assert_eq!(classify_bundle(&b_re2, &k2).unwrap().tier, TierLevel::Tier3BoundedK(2));
    assert_eq!(classify_bundle(&b_re4, &k4).unwrap().tier, TierLevel::Tier3BoundedK(4));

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
    assert!(matches!(
        r_k2.unwrap(),
        CheckOutcome::Proved { scope } if scope.tier_used == TierLevel::Tier3BoundedK(2)
    ));
    match r_k4.unwrap() {
        CheckOutcome::Counterexample { witness } => {
            assert!(witness.events.len() >= 4, "重开 since 至少需 4 事件");
            check_witness_recorded(&mut rep, &witness, &[(b_re4.lowered(), false)], &k4);
        }
        other => panic!("F3 reopen k=4 应产反例: {other:?}"),
    }
    assert!(r_gp.unwrap().passed && r_pf.unwrap().passed && r_eq_nd.unwrap().passed);
    for e in &r_pg.unwrap().env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(&mut rep, witness, &[(b_pln.lowered(), false), (b_grd.lowered(), false)], &k4);
        }
    }
    for e in &r_fp.unwrap().env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(&mut rep, witness, &[(b_fa.lowered(), false), (b_pa.lowered(), false)], &k4);
        }
    }
    let r_eq_arr = r_eq_arr.unwrap();
    assert!(!r_eq_arr.passed, "Arrival 乱序下 previous 双引擎必须检出分歧");
    for e in &r_eq_arr.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(&mut rep, witness, &[(b_atg.lowered(), false), (b_atp.lowered(), true)], &arr_k3);
        }
    }

    let mut rng = Rng(seed);
    for t in 0..900 {
        let (min_len, max_len) = if t < 300 { (3, 3) } else if t < 550 { (4, 6) } else { (7, 18) };
        let evs = gen_core_trace(&mut rng, TraceGenOpts {
            min_len, max_len, clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict, extreme_amounts: false,
            end_action: "Transfer", step_span: 25, include_scan: false,
        });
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
                && *dg == DecisionKind::Allow && *dp != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dpa, _)), Some((dfa, _))) = (&spa[i], &sfa[i])
                && *dpa == DecisionKind::Allow && *dfa != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dg, _)), Some((dp, _))) = (&stg[i], &stp[i]) && dg != dp {
                rep.soundness_mismatches += 1;
            }
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f4_decision_mode_and_rhai(seed: u64) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F4".into(),
        name: "HostStrict vs CedarRaw 报错短路 + 可选属性 + Rhai Provider 决策 1A".into(),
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

    let strict = AnalysisConfig::default();
    let raw = AnalysisConfig { decision_mode: DecisionMode::CedarRaw, ..AnalysisConfig::default() };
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
            check_witness_recorded(&mut rep, witness, &[(bn_s.lowered(), false), (bo_s.lowered(), false)], &strict);
        }
    }
    assert!(imp_r.unwrap().passed, "CedarRaw 下 new 应蕴含 old");
    let f_imp_s = f_imp_s.unwrap();
    assert!(!f_imp_s.passed, "HostStrict 下 optional bonus 溢出应触发 Deny");
    for e in &f_imp_s.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            check_witness_recorded(&mut rep, witness, &[(bn_s.lowered(), false), (bf_s.lowered(), false)], &strict);
        }
    }
    assert!(f_imp_r.unwrap().passed, "CedarRaw 下 *2==9999999(奇数) forbid 永不命中且溢出被跳过");

    assert!(matches!(
        p_contra.unwrap(),
        CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::UninterpretedCongruence
    ));
    let p_imp = p_imp.unwrap();
    assert!(p_imp.passed, "Rhai + temporal 紧策略应蕴含宽策略: {p_imp}");
    match p_sat.unwrap() {
        CheckOutcome::Counterexample { witness } => {
            check_witness_recorded(&mut rep, &witness, &[(bl.lowered(), false)], &strict);
        }
        other => panic!("F4 rhai_loose 应产出 VerifiedReplay: {other:?}"),
    }
    match p_blk.unwrap() {
        CheckOutcome::Unknown { reason } => assert!(reason.contains("UninterpretedCongruence")),
        other => panic!("F4 rhai_blocked 应按决策 1A 降级为 Unknown: {other:?}"),
    }

    let mut rng = Rng(seed);
    for t in 0..900 {
        let evs = gen_core_trace(&mut rng, TraceGenOpts {
            min_len: 3, max_len: 18, clock: ClockDiscipline::Nondecreasing,
            mirror: MirrorMode::Strict, extreme_amounts: true,
            end_action: if t % 2 == 0 { "Transfer" } else { "Scan" },
            step_span: 240, include_scan: true,
        });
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
            if let Some((d, e)) = &so_s[i] && !e.is_empty() && *d != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
            if let Some((d, e)) = &sf_s[i] && !e.is_empty() && *d != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dn, en)), Some((dor, _)), Some((dfr, _))) = (&sn_s[i], &so_r[i], &sf_r[i])
                && (!en.is_empty() || (*dn == DecisionKind::Allow && (*dor != DecisionKind::Allow || *dfr != DecisionKind::Allow)))
            {
                rep.soundness_mismatches += 1;
            }
            if let Some((dc, _)) = &sc[i] && *dc != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((dl, _))) = (&st[i], &sl[i])
                && *dt == DecisionKind::Allow && *dl != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f5_sa_five_dim_and_budget_cap(seed: u64) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F5".into(),
        name: "五维分层抽象 Sigma_zero/may/cond 完备性 + 预算封顶 (决策 2A) + M1 反链".into(),
        ..FamilyReport::default()
    };
    type EqSeeds = &'static [(&'static str, &'static [&'static str])];
    let specs: &[(&str, EqSeeds)] = &[
        (
            r#"
                permit(principal == Fuzz::Agent::"vip", action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.amount < 1000 };
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when temporal { formerly within 10m Fuzz::Action::"Approve"::notice{} };
                forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.amount >= 500 && principal != Fuzz::Agent::"vip" };
            "#,
            &[("principal", &[r#"Fuzz::Agent::"vip""#])],
        ),
        (
            r#"
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.tier == "gold" };
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.tier == "silver" }
                when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} };
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.tier == "guest" && context.input.amount < 250 }
                when temporal { formerly within 15m Fuzz::Action::"Approve"::notice{} };
            "#,
            &[("context.input.tier", &[r#""gold""#, r#""silver""#, r#""guest""#])],
        ),
        (
            r#"
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.tier != "guest" }
                when temporal {
                    exists (n: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Fuzz::Action::"Transfer"::request{} && tp(t))
                        )) == n && n < 3
                    )
                };
                permit(principal == Fuzz::Agent::"vip", action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
            "#,
            &[
                ("principal", &[r#"Fuzz::Agent::"vip""#]),
                ("context.input.tier", &[r#""guest""#]),
            ],
        ),
        (
            r#"
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when temporal {
                    exists (total: Long). (
                        (sum a for (a: Long), (t: Timepoint). where (
                            formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                        )) == total && total <= 1000
                    )
                };
                forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when { context.input.amount >= 1000 && context.input.tier == "guest" };
            "#,
            &[("context.input.tier", &[r#""guest""#])],
        ),
    ];

    let cfg = AnalysisConfig::default();
    let full = AccessSummaryBudget::default();
    let capped = AccessSummaryBudget {
        max_queries: 3,
        max_dims: 8,
        ..AccessSummaryBudget::default()
    };
    let mut rng = Rng(seed);
    let mut saw_budget_capped = false;
    let mut zero_allows = 0usize;
    let mut may_allows = 0usize;

    for (pol, seed_eqs) in specs {
        let bundle = compile_core(pol, true, false, &cfg);
        let (z, m, c, zc, mc, cc) = tokio::join!(
            summarize_access(&bundle, SigmaKind::Zero, &full, &cfg),
            summarize_access(&bundle, SigmaKind::May, &full, &cfg),
            summarize_access(&bundle, SigmaKind::Cond, &full, &cfg),
            summarize_access(&bundle, SigmaKind::Zero, &capped, &cfg),
            summarize_access(&bundle, SigmaKind::May, &capped, &cfg),
            summarize_access(&bundle, SigmaKind::Cond, &capped, &cfg),
        );
        let all = [
            z.expect("F5 zero"), m.expect("F5 may"), c.expect("F5 cond"),
            zc.expect("F5 zero_cap"), mc.expect("F5 may_cap"), cc.expect("F5 cond_cap"),
        ];
        for grp in &all {
            rep.solver_invocations += grp.iter().map(|r| r.queries_used).sum::<usize>();
            if has_duplicate_cubes(grp) {
                rep.soundness_mismatches += 1;
            }
            for r in grp {
                if r.truncated && r.cubes.iter().any(|cb| cb.status == CubeStatus::BudgetCappedOverApprox) {
                    saw_budget_capped = true;
                }
                for cb in &r.cubes {
                    for w in &cb.witnesses {
                        rep.verified_witnesses_checked += 1;
                        let ok = verify_witness(w, &[(bundle.lowered(), false)], &cfg)
                            && w.verdicts.first().is_some_and(|v| v.decision == DecisionKind::Allow);
                        if !ok {
                            rep.unreproducible_witnesses += 1;
                        }
                    }
                }
            }
        }
        let refs: Vec<&[AccessSummaryResult]> = all.iter().map(Vec::as_slice).collect();
        let eqs = collect_eqs(seed_eqs, &refs);
        for _ in 0..250 {
            let evs = gen_core_trace(&mut rng, TraceGenOpts {
                min_len: 3, max_len: 18, clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict, extreme_amounts: false,
                end_action: "Transfer", step_span: 360, include_scan: false,
            });
            rep.traces += 1;
            rep.submitted_events += evs.len();
            for (idx, dec_opt) in submit_all_steps(bundle.lowered(), &evs, false, &cfg).into_iter().enumerate() {
                if let Some((DecisionKind::Allow, _)) = dec_opt {
                    may_allows += 1;
                    let coord = static_coord_from_event(&evs[idx]);
                    if !summary_covers(&all[1], &coord, &eqs)
                        || !summary_covers(&all[4], &coord, &eqs)
                        || !summary_covers(&all[2], &coord, &eqs)
                        || !summary_covers(&all[5], &coord, &eqs)
                    {
                        rep.sa_coverage_misses += 1;
                    }
                    if idx == 0 {
                        zero_allows += 1;
                        if !summary_covers(&all[0], &coord, &eqs) || !summary_covers(&all[3], &coord, &eqs) {
                            rep.sa_coverage_misses += 1;
                        }
                    }
                }
            }
            let last = evs.last().unwrap();
            if replay_side(bundle.lowered(), std::slice::from_ref(last), false, &cfg)
                .is_some_and(|r| r.decision == DecisionKind::Allow)
            {
                zero_allows += 1;
                let coord = static_coord_from_event(last);
                if !summary_covers(&all[0], &coord, &eqs) || !summary_covers(&all[3], &coord, &eqs) {
                    rep.sa_coverage_misses += 1;
                }
            }
        }
    }
    assert!(saw_budget_capped, "F5 max_queries=3 必须触发 BudgetCappedOverApprox");
    assert!(zero_allows >= 100 && may_allows >= 400, "F5 放行样本不足: zero={zero_allows}, may={may_allows}");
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
    let svc = build_service(ev_src, with_rhai);
    let pol = PolicySchema::from_cedarschema_str(PERIM_SCHEMA).expect("解析 PERIM_SCHEMA");
    CompiledDogwoodBundle::from_source(src, &svc, &pol, cfg).expect("编译周界策略")
}

struct PerimEventMeta {
    action: &'static str,
    kind: &'static str,
    ts: i64,
    principal: &'static str,
    org: &'static str,
    owner: &'static str,
    session: &'static str,
    vpc: &'static str,
    ip: &'static str,
    doc: &'static str,
}

fn gen_perim_trace(rng: &mut Rng) -> (Vec<Event>, Vec<PerimEventMeta>) {
    const AGENTS: [(&str, &str); 3] = [("a1", "acme"), ("a2", "acme"), ("ext", "evil")];
    const RES: [(&str, &str); 3] = [("r1", "acme"), ("pub", "public-org"), ("r2", "other")];
    const VPCS: [&str; 2] = ["vpc-prod", "vpc-guest"];
    const IPS: [&str; 2] = ["10.1.2.3", "192.168.1.9"];
    const DOCS: [&str; 3] = ["d0", "d1", "SECRET-d2"];
    let len = rng.range_usize(3, 18);
    let mut events = Vec::with_capacity(len);
    let mut metas = Vec::with_capacity(len);
    let mut ts = 0i64;
    let mut seq = 0usize;
    while events.len() < len {
        let is_last = events.len() + 1 == len;
        if !events.is_empty() {
            ts += rng.below(200) as i64;
        }
        let (p, org) = *rng.pick(&AGENTS);
        let (r, owner) = *rng.pick(&RES);
        let s = *rng.pick(&SESSIONS);
        let vpc = *rng.pick(&VPCS);
        let ip = *rng.pick(&IPS);
        let doc = *rng.pick(&DOCS);
        let (act, kind, input, emit_resp) = if is_last {
            let amt = *rng.pick(&AMOUNTS);
            ("Exfil", "request", Value::Object(BTreeMap::from([("doc".into(), Value::String(doc.into())), ("amount".into(), Value::Int(amt))])), false)
        } else {
            match rng.below(4) {
                0 => ("ExternalRead", "notice", Value::Object(BTreeMap::from([("url".into(), Value::String("https://x".into()))])), false),
                1 => ("Cleanse", "notice", Value::Object(BTreeMap::from([("doc".into(), Value::String(doc.into()))])), false),
                2 => ("Read", "request", Value::Object(BTreeMap::from([("doc".into(), Value::String(doc.into()))])), false),
                _ => {
                    let amt = *rng.pick(&AMOUNTS);
                    ("Exfil", "request", Value::Object(BTreeMap::from([("doc".into(), Value::String(doc.into())), ("amount".into(), Value::Int(amt))])), events.len() + 2 < len && rng.below(2) == 0)
                }
            }
        };
        let build_one = |t: i64, k: &str, out: Option<Value>, q: usize| {
            let mut b = Event::builder_for(&["Perim", "Action"], act, k)
                .timestamp(t)
                .principal_for("Perim::Agent", p)
                .resource_for("Perim::Resource", r)
                .request_context_field("sessionId", Value::String(s.into()))
                .request_context_field("vpc", Value::String(vpc.into()))
                .request_context_field("sourceIp", Value::extension("ip", ip))
                .entity_for("Perim::Agent", p, [("org", Value::String(org.into()))])
                .entity_for("Perim::Resource", r, [("owner", Value::String(owner.into()))])
                .logged_field("input", input.clone())
                .logged_field("callerPrincipal", Value::Entity { ty: "Perim::Agent".into(), id: p.into() })
                .logged_field("callerResource", Value::Entity { ty: "Perim::Resource".into(), id: r.into() })
                .logged_field("requestId", Value::String(format!("p-{q}")))
                .logged_field("sessionId", Value::String(s.into()));
            if k == "request" {
                b = b.request_context_field("input", input.clone());
            }
            if let Some(ov) = out {
                b = b.logged_field("output", ov);
            }
            b.build()
        };
        events.push(build_one(ts, kind, None, seq));
        metas.push(PerimEventMeta { action: act, kind, ts, principal: p, org, owner, session: s, vpc, ip, doc });
        if emit_resp {
            ts += rng.below(5) as i64;
            events.push(build_one(ts, "response", Some(Value::Object(BTreeMap::from([("ok".into(), Value::Bool(true))]))), seq));
            metas.push(PerimEventMeta { action: act, kind: "response", ts, principal: p, org, owner, session: s, vpc, ip, doc });
        }
        seq += 1;
    }
    (events, metas)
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

async fn run_f6_perimeter_and_six_defects(seed: u64) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F6".into(),
        name: "四维 Data Perimeter + 全部 6 类静态缺陷正负样本对拍".into(),
        ..FamilyReport::default()
    };
    let cfg = AnalysisConfig { max_history_k: 4, ..AnalysisConfig::default() };
    let perim = hardened_perimeter_cfg();

    // 1. 四维周界正样本（同时违背 Identity/Resource/Network/Flow）
    let bad_perim_src = r#"
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when { context.input.doc like "*SECRET*" }
        when guardrails { Risk::Score(context.input.doc).at(decimal("0.90")) == true };
    "#;
    let bad_perim = compile_perim(bad_perim_src, true, true, &cfg);
    let bad_rep = check_data_perimeter(&bad_perim, &perim, &cfg).await.expect("F6 bad perimeter");
    rep.solver_invocations += 4;
    assert!(!bad_rep.clean);
    let hit_dims: Vec<PerimeterDimension> = bad_rep.violations.iter().map(|v| v.dimension).collect();
    for d in [
        PerimeterDimension::Identity,
        PerimeterDimension::Resource,
        PerimeterDimension::Network,
        PerimeterDimension::Flow,
    ] {
        assert!(hit_dims.contains(&d), "F6 正样本须检出 {d:?} 越界，实际: {hit_dims:?}");
    }
    for v in &bad_rep.violations {
        if let CheckOutcome::Counterexample { witness } = &v.outcome {
            check_witness_recorded(&mut rep, witness, &[(bad_perim.lowered(), false)], &cfg);
        }
    }

    // 2. 四维周界加固负样本（含只读公开白名单 + since 绑定审批 + VPC/CIDR + 无外联 Provider）
    let good_perim_src = r#"
        permit(principal is Perim::Agent, action == Perim::Action::"Read", resource is Perim::Resource)
        when {
            principal.org == "acme"
            && (resource.owner == "acme" || resource == Perim::Resource::"pub")
            && context.vpc == "vpc-prod"
            && context.sourceIp.isInRange(ip("10.0.0.0/8"))
        };
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when {
            principal.org == "acme"
            && resource.owner == "acme"
            && context.vpc == "vpc-prod"
            && context.sourceIp.isInRange(ip("10.0.0.0/8"))
        }
        when temporal {
            !(Perim::Action::"ExternalRead"::notice{})
            since within 10m Perim::Action::"Cleanse"::notice{ input.doc: context.input.doc }
        };
    "#;
    let good_perim = compile_perim(good_perim_src, true, false, &cfg);
    let good_rep = check_data_perimeter(&good_perim, &perim, &cfg).await.expect("F6 good perimeter");
    rep.solver_invocations += 4;
    assert!(good_rep.clean, "F6 加固周界应零误报 clean: {good_rep}");

    // 3. 全部 6 类静态缺陷正样本对拍
    let defect_guards_src = r#"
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
    let defect_bleed_race_src = r#"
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
    let b_dg = compile_perim(defect_guards_src, true, false, &cfg);
    let b_br = compile_perim(defect_bleed_race_src, false, false, &cfg);
    let (fd_g, fd_br) = tokio::join!(
        run_static_defect_checks(&b_dg, None, &cfg),
        run_static_defect_checks(&b_br, Some(&perim), &cfg),
    );
    rep.solver_invocations += 10;
    let (fd_g, fd_br) = (fd_g.expect("F6 defects g"), fd_br.expect("F6 defects br"));
    let mut found_kinds: Vec<DefectKind> = Vec::new();
    for f in &fd_g {
        found_kinds.push(f.kind);
        for w in &f.witnesses {
            check_witness_recorded(&mut rep, w, &[(b_dg.lowered(), false)], &cfg);
        }
    }
    for f in &fd_br {
        found_kinds.push(f.kind);
        for w in &f.witnesses {
            if f.kind == DefectKind::CrossPartitionStateBleed {
                rep.counterexamples_detected += 1;
                rep.verified_witnesses_checked += 1;
                if !verify_bleed_witness(w, b_br.lowered(), &[&["callerPrincipal"], &["sessionId"]], &cfg) {
                    rep.unreproducible_witnesses += 1;
                }
            } else {
                check_witness_recorded(&mut rep, w, &[(b_br.lowered(), false)], &cfg);
            }
        }
    }
    for expected in [
        DefectKind::UnsatisfiableTemporalGuard,
        DefectKind::RedundantTemporalGuard,
        DefectKind::CrossPartitionStateBleed,
        DefectKind::UnconditionalPermitBypassingTemporalGuard,
        DefectKind::ShadowedForbid,
        DefectKind::ResponseBasedRateLimitRace,
    ] {
        assert!(found_kinds.contains(&expected), "F6 缺少静态缺陷 {expected:?}，实际: {found_kinds:?}");
    }

    // 4. 加固负样本（零缺陷 + 显式 StaticExemptionDecl 降级 Info）
    let clean_quota_src = r#"
        @id("req_quota")
        permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Perim::Action::"Exfil"::request{} && tp(t))
                )) == n && n <= 2
            )
        };
        @id("active_forbid")
        forbid(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
        when { context.input.amount >= 5000 };
    "#;
    let exempt_src = format!(
        "{clean_quota_src}\n@id(\"vip_exempt\")\npermit(principal == Perim::Agent::\"a1\", action == Perim::Action::\"Exfil\", resource is Perim::Resource) when {{ context.input.amount < 100 }};"
    );
    let b_clean = compile_perim(clean_quota_src, true, false, &cfg);
    let b_ex = compile_perim(&exempt_src, true, false, &cfg);
    let mut ex_perim = perim.clone();
    ex_perim.quota_rules.clear();
    ex_perim.static_exemptions.push(StaticExemptionDecl {
        guarded_policy_id: "req_quota".into(),
        exempt_policy_ids: vec!["vip_exempt".into()],
    });
    let (fd_clean, fd_ex) = tokio::join!(
        run_static_defect_checks(&b_clean, Some(&perim), &cfg),
        run_static_defect_checks(&b_ex, Some(&ex_perim), &cfg),
    );
    rep.solver_invocations += 8;
    assert!(fd_clean.expect("F6 clean").is_empty(), "F6 加固配额策略应零缺陷");
    let fd_ex = fd_ex.expect("F6 exempt");
    assert!(fd_ex.iter().all(|f| f.severity == Severity::Info), "显式豁免应全部降级 Info: {fd_ex:?}");

    // 5. 800 条随机多事件迹对拍加固周界、请求计数配额与跨分区隔离
    let mut rng = Rng(seed);
    for _ in 0..800 {
        let (evs, metas) = gen_perim_trace(&mut rng);
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let sp = submit_all_steps(good_perim.lowered(), &evs, false, &cfg);
        let sq = submit_all_steps(b_clean.lowered(), &evs, false, &cfg);
        for (i, meta) in metas.iter().enumerate() {
            if matches!(sp[i], Some((DecisionKind::Allow, _))) {
                let id_ok = meta.org == "acme";
                let res_ok = meta.owner == "acme"
                    || (meta.action == "Read" && meta.owner == "public-org");
                let net_ok = meta.vpc == "vpc-prod" && meta.ip.starts_with("10.");
                let flow_ok = if meta.action == "Exfil" {
                    let mut ok = false;
                    for j in (0..i).rev() {
                        let mj = &metas[j];
                        if mj.principal != meta.principal || mj.session != meta.session {
                            continue;
                        }
                        if mj.action == "ExternalRead" && mj.kind == "notice" {
                            break;
                        }
                        if mj.action == "Cleanse" && mj.kind == "notice" && mj.doc == meta.doc
                            && meta.ts - mj.ts <= 600
                        {
                            ok = true;
                            break;
                        }
                    }
                    ok
                } else {
                    true
                };
                if !(id_ok && res_ok && net_ok && flow_ok) {
                    rep.soundness_mismatches += 1;
                }
            }
            if meta.action == "Exfil" && matches!(sq[i], Some((DecisionKind::Allow, _))) {
                let win_allowed = (0..=i)
                    .filter(|&j| {
                        metas[j].action == "Exfil"
                            && metas[j].kind == "request"
                            && metas[j].principal == meta.principal
                            && metas[j].session == meta.session
                            && meta.ts - metas[j].ts <= 3600
                            && matches!(sq[j], Some((DecisionKind::Allow, _)))
                    })
                    .count();
                if win_allowed > 2 {
                    rep.soundness_mismatches += 1;
                }
            }
        }
    }
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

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
fn release_campaign_5000_traces_and_export_summary() {
    let total_t0 = Instant::now();
    let families = std::thread::scope(|s| {
        let h1 = s.spawn(|| run_family_thread(|| run_f1_formerly_clocks_mirrors(MASTER_SEED ^ 0xF100)));
        let h2 = s.spawn(|| run_family_thread(|| run_f2_tier2_count_sum_partition(MASTER_SEED ^ 0xF200)));
        let h3 = s.spawn(|| run_family_thread(|| run_f3_tier3_previous_since_binder(MASTER_SEED ^ 0xF300)));
        let h4 = s.spawn(|| run_family_thread(|| run_f4_decision_mode_and_rhai(MASTER_SEED ^ 0xF400)));
        let h5 = s.spawn(|| run_family_thread(|| run_f5_sa_five_dim_and_budget_cap(MASTER_SEED ^ 0xF500)));
        let h6 = s.spawn(|| run_family_thread(|| run_f6_perimeter_and_six_defects(MASTER_SEED ^ 0xF600)));
        vec![
            h1.join().expect("F1 线程"),
            h2.join().expect("F2 线程"),
            h3.join().expect("F3 线程"),
            h4.join().expect("F4 线程"),
            h5.join().expect("F5 线程"),
            h6.join().expect("F6 线程"),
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

    for f in &families {
        println!(
            "[{}] traces={} events={} solver_calls={} counterexamples={} witnesses={} mismatches={} sa_misses={} unrepro={} elapsed_ms={}",
            f.id,
            f.traces,
            f.submitted_events,
            f.solver_invocations,
            f.counterexamples_detected,
            f.verified_witnesses_checked,
            f.soundness_mismatches,
            f.sa_coverage_misses,
            f.unreproducible_witnesses,
            f.elapsed_ms
        );
    }
    println!(
        "[TOTAL] seed={MASTER_SEED:#018x} traces={total_traces} events={total_submitted_events} solver_calls={total_solver_invocations} witnesses={verified_witnesses_checked} mismatches={soundness_mismatches} sa_misses={sa_coverage_misses} unrepro={unreproducible_witnesses} elapsed_ms={elapsed_ms}"
    );

    assert!(total_traces >= 5_400, "发布级压测迹数须 >= 5400，实际: {total_traces}");
    assert_eq!(soundness_mismatches, 0, "发现健全性违例: {families:#?}");
    assert_eq!(sa_coverage_misses, 0, "发现分层抽象覆盖漏报: {families:#?}");
    assert_eq!(unreproducible_witnesses, 0, "发现无法独立重放的见证: {families:#?}");
    assert!(verified_witnesses_checked >= 20, "已验真见证复核样本过少: {verified_witnesses_checked}");

    let summary = FuzzSummary {
        seed: MASTER_SEED,
        total_traces,
        total_submitted_events,
        total_solver_invocations,
        soundness_mismatches,
        sa_coverage_misses,
        unreproducible_witnesses,
        verified_witnesses_checked,
        elapsed_ms,
        families,
    };
    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/benchmarks/phase5-fuzz-summary.json");
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("创建 docs/benchmarks 目录");
    }
    let json = serde_json::to_string_pretty(&summary).expect("序列化 JSON 摘要");
    fs::write(&out_path, format!("{json}\n")).expect("写入 phase5-fuzz-summary.json");
    println!("[EXPORTED] {}", out_path.display());
}
