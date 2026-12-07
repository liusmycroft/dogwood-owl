//! Stratified Abstraction（CAV 2020 + `cedar-owl` 全量对齐）集成验收测试套件。
//!
//! 覆盖 13 项核心验收场景（含独立时序嵌套窗口链早停与 R2-07/R2-04 门禁测试，共 14 个 `#[tokio::test]` 用例）：
//! 1. CAV 2020 Fig. 1 精确 3 条重叠立方体、无 `other`、强引理查询界与形式化 `check_implies` 覆盖证明；
//! 2. IPv4/IPv6 嵌套 CIDR 前缀树（深度 >= 2）与边界 IP 原生重放探测；
//! 3. 多组 DAG 成员未声明单亲时的 Option A 单子节点退化与无漏报覆盖；
//! 4. 严格 1-hop 无环单亲层级核验，以及多跳/自递归不安全 schema 的保守拒绝；
//! 5. 负极性 `forbid` 布尔原子（`Bool` 与 `like`）挂载否定子节点，不粗化为 `TOP`；
//! 6. `if-then-else` 静态类型折叠、半常量化简与双未知分支双极性健全性；
//! 7. 可选属性与嵌套可选属性在 `HostStrict` 下的严格 `has` 守卫与合法 ceiling 导出；
//! 8. 富 Cedar 布尔原子（`like`、`Set::contains`、`decimal` 比较、跨路径相等）；
//! 9. 整数区间非穷举隐式残余早停（`alice` 单条无 `level` 条件，`bob` 保留 `level >= 10`）；
//! 10. `focus_dims` 白名单、`max_dims` 优先级截断与 `max_queries` 超预算安全过近似；
//! 11. `SaTraceReport` 完整记录 `bfs_query`、`finding_accepted`、`disjoint_refined` 与 `dequeue_pruned`；
//! 12. 基于确定性 `xorshift64*` 的 1,200 随机请求健全性与单立方体不可约性采样，以及时序嵌套窗口链早停与双出口 ceiling 导出；
//! 13. R2-07 必填实体属性 `has` 存在性检查的局部存储导出门禁与 R2-04 受限 `max_phys_history` 全局门禁。

use std::collections::BTreeMap;
use std::str::FromStr;

use cedar_policy::{
    Authorizer, Context, Decision, Entities, EntityUid, PolicySet, Request, Schema, ValidationMode,
    Validator,
};
use dogwood_language::{Authorizer as DogwoodAuthorizer, Event, PolicySchema, ServiceSchema};
use dogwood_owl::sa::{
    AccessSummaryBudget, AccessSummaryResult, BfsStepTrace, CeilingExportOptions, CubeStatus,
    DimensionTrace, EnvTrace, LatticeNodeTrace, SaTraceReport, SigmaKind, SummaryCube,
    export_ceiling, export_ceiling_with_options, export_static_projection_ceiling,
    summarize_access, summarize_access_with_trace,
};
use dogwood_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, DecisionKind, DecisionMode,
    DeploymentSchedule, ProofScope, WitnessStatus, apply_decision_mode, check_implies,
};

// ---------------------------------------------------------------------------
// 通用辅助函数
// ---------------------------------------------------------------------------

/// 去除空白并剥离成对最外层括号，用于无视格式微差的谓词规范化比对。
fn canon(pred: &str) -> String {
    let mut s: String = pred.chars().filter(|c| !c.is_whitespace()).collect();
    loop {
        if !s.starts_with('(') || !s.ends_with(')') {
            break;
        }
        let mut depth = 0i32;
        let mut wraps = true;
        for (i, c) in s.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && i != s.len() - 1 {
                        wraps = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps {
            s = s[1..s.len() - 1].to_string();
        } else {
            break;
        }
    }
    s
}

fn is_top_label(v: &str) -> bool {
    let trimmed = v.trim();
    trimmed == "TOP" || trimmed == "any"
}

fn is_other_label(v: &str) -> bool {
    v.trim().eq_ignore_ascii_case("other")
}

/// 提取立方体中所有非 `TOP`、非 `action` 的静态约束表达式（优先读取 `static_cedar_exprs`）。
fn constrained_exprs(cube: &SummaryCube) -> BTreeMap<String, String> {
    let source = if !cube.static_cedar_exprs.is_empty() {
        &cube.static_cedar_exprs
    } else {
        &cube.static_predicates
    };
    source
        .iter()
        .filter(|(k, v)| k.as_str() != "action" && !is_top_label(v))
        .map(|(k, v)| (k.clone(), canon(v)))
        .collect()
}

fn has_verified_replay(cube: &SummaryCube) -> bool {
    cube.witnesses
        .iter()
        .any(|w| w.status == WitnessStatus::VerifiedReplay)
}

fn cube_has_other_label(cube: &SummaryCube) -> bool {
    cube.static_predicates
        .values()
        .chain(cube.static_cedar_exprs.values())
        .any(|v| is_other_label(v))
}

fn dim_has_other_node(dim: &DimensionTrace) -> bool {
    dim.nodes
        .iter()
        .any(|n| is_other_label(&n.short_label) || is_other_label(&n.label))
}

fn node_contains_any(node: &LatticeNodeTrace, needles: &[&str]) -> bool {
    let label = node.label.to_ascii_lowercase();
    let short = node.short_label.to_ascii_lowercase();
    needles
        .iter()
        .any(|needle| label.contains(needle) || short.contains(needle))
}

fn find_node<'a>(dim: &'a DimensionTrace, needles: &[&str]) -> &'a LatticeNodeTrace {
    dim.nodes
        .iter()
        .find(|n| n.id != 0 && node_contains_any(n, needles))
        .unwrap_or_else(|| {
            panic!(
                "维度 `{}` 缺少匹配 {needles:?} 的节点，实际节点: {:?}",
                dim.key, dim.nodes
            )
        })
}

fn parse_cedar_schema(schema_src: &str) -> Schema {
    let (schema, _warnings) = Schema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("Cedar Schema 解析失败: {e}\n{schema_src}"));
    schema
}

#[track_caller]
fn validate_cedar_strict(schema: &Schema, pset: &PolicySet, src_hint: &str) {
    let res = Validator::new(schema.clone()).validate(pset, ValidationMode::Strict);
    assert!(
        res.validation_passed(),
        "Cedar 严格校验失败: {:?}\n策略:\n{src_hint}",
        res.validation_errors()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
    );
}

#[track_caller]
fn compile_bundle(
    schema_src: &str,
    policy_src: &str,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let ps = PolicySchema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("PolicySchema 解析失败: {e}\n{schema_src}"));
    let ss = ServiceSchema::defaults();
    CompiledDogwoodBundle::from_source(policy_src, &ss, &ps, cfg)
        .unwrap_or_else(|e| panic!("CompiledDogwoodBundle 编译失败: {e}\n{policy_src}"))
}

#[track_caller]
fn export_and_validate_ceiling(
    schema_src: &str,
    results: &[AccessSummaryResult],
) -> (String, PolicySet) {
    let has_sp = results.iter().any(|r| !r.single_parent_axioms.is_empty());
    let ceiling_src = if has_sp {
        assert!(
            export_ceiling(results).is_err(),
            "P0-2: 默认 export_ceiling 必须拒绝未显式授权的 single_parent_axioms"
        );
        export_ceiling_with_options(
            results,
            None,
            CeilingExportOptions {
                project_temporal: false,
                allow_single_parent_axioms: true,
                require_partial_store_soundness: false,
            },
        )
        .expect("显式授权单亲前提时 export_ceiling_with_options 必须成功")
    } else {
        export_ceiling(results).expect("export_ceiling 必须成功")
    };
    let ceiling_pset = PolicySet::from_str(&ceiling_src)
        .unwrap_or_else(|e| panic!("导出 ceiling 无法解析为 Cedar PolicySet: {e}\n{ceiling_src}"));
    let schema = parse_cedar_schema(schema_src);
    validate_cedar_strict(&schema, &ceiling_pset, &ceiling_src);
    (ceiling_src, ceiling_pset)
}

async fn assert_ceiling_implies_proved(
    schema_src: &str,
    orig_bundle: &CompiledDogwoodBundle,
    results: &[AccessSummaryResult],
    cfg: &AnalysisConfig,
) -> (String, PolicySet) {
    let (ceiling_src, ceiling_pset) = export_and_validate_ceiling(schema_src, results);
    let ceiling_bundle = compile_bundle(schema_src, &ceiling_src, cfg);
    let report = check_implies(
        orig_bundle,
        &ceiling_bundle,
        DeploymentSchedule::ColdStart,
        cfg,
    )
    .await
    .expect("check_implies 执行成功");
    assert!(
        report.passed,
        "覆盖性证明失败（原策略不蕴含导出 ceiling）:\n{report}\nceiling:\n{ceiling_src}"
    );
    assert!(
        !report.env_outcomes.is_empty()
            && report
                .env_outcomes
                .iter()
                .all(|e| matches!(e.outcome, CheckOutcome::Proved { .. })),
        "所有 RequestEnv 必须证得 Proved:\n{report}"
    );
    (ceiling_src, ceiling_pset)
}

fn eval_cedar(
    schema: &Schema,
    pset: &PolicySet,
    scope: (&str, &str, &str),
    ctx_json: serde_json::Value,
    entities_json: serde_json::Value,
) -> Decision {
    let p_uid: EntityUid = scope.0.parse().expect("解析 principal UID");
    let a_uid: EntityUid = scope.1.parse().expect("解析 action UID");
    let r_uid: EntityUid = scope.2.parse().expect("解析 resource UID");
    let entities = Entities::from_json_value(entities_json, Some(schema))
        .unwrap_or_else(|e| panic!("构造 Entities 失败: {e}"));
    let ctx = Context::from_json_value(ctx_json, Some((schema, &a_uid)))
        .unwrap_or_else(|e| panic!("构造 Context 失败: {e}"));
    let req = Request::new(p_uid, a_uid, r_uid, ctx, Some(schema))
        .unwrap_or_else(|e| panic!("构造 Request 失败: {e}"));
    Authorizer::new()
        .is_authorized(&req, pset, &entities)
        .decision()
}

fn state_matches_pair(state: &BTreeMap<String, String>, needle_a: &str, needle_b: &str) -> bool {
    state.values().any(|v| v.contains(needle_a)) && state.values().any(|v| v.contains(needle_b))
}

fn is_negated_node(node: &LatticeNodeTrace) -> bool {
    let l = canon(&node.label);
    let s = canon(&node.short_label);
    l.starts_with('!') || l.contains("==false") || s.starts_with('!') || s.contains("==false")
}

// ---------------------------------------------------------------------------
// 共享夹具：Backes et al. CAV 2020 Fig. 1
// ---------------------------------------------------------------------------

const CAV2020_SCHEMA: &str = r#"
namespace Demo {
    entity User = {
        org_id: String,
    };
    entity Resource;
    action "read" appliesTo {
        principal: [User],
        resource: [Resource],
        context: {
            src_vpc: String,
        },
    };
}
"#;

const CAV2020_POLICY: &str = r#"
permit(principal, action == Demo::Action::"read", resource)
when { context.src_vpc == "vpc-a" || context.src_vpc == "vpc-b" };

permit(principal, action == Demo::Action::"read", resource)
when { principal.org_id == "o-2" };

forbid(principal, action == Demo::Action::"read", resource)
when { context.src_vpc == "vpc-b" && principal.org_id != "o-1" };
"#;

// ---------------------------------------------------------------------------
// 1. CAV 2020 Fig. 1：精确 3 条重叠立方体、无 other、查询界与 ceiling 证明
// ---------------------------------------------------------------------------

#[tokio::test]
async fn cav2020_fig1_exact_three_overlapping_findings_and_ceiling() {
    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(CAV2020_SCHEMA, CAV2020_POLICY, &cfg);
    let budget = AccessSummaryBudget::default();

    let results = summarize_access(&bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("CAV 2020 Fig. 1 摘要成功");
    assert_eq!(results.len(), 1, "CAV 2020 Fig. 1 应恰好含 1 个 RequestEnv");

    let summary = &results[0];
    assert!(!summary.truncated, "默认预算不得截断 CAV 2020 Fig. 1");
    assert!(
        summary.global_minimality_certified,
        "CAV 2020 Fig. 1 应通过全局极小性认证: {summary}"
    );
    assert!(
        summary.queries_used <= 8,
        "查询数应 <= 8（1 次预检 + 至多 7 次 BFS Reduce，M2 由强引理 0 查询），实际: {}",
        summary.queries_used
    );

    let mut dims = summary.dimensions.clone();
    dims.sort();
    assert_eq!(dims, ["context.src_vpc", "principal.org_id"]);

    assert_eq!(
        summary.cubes.len(),
        3,
        "CAV 2020 Fig. 1 必须恰好产出 3 条立方体，实际:\n{summary}"
    );

    for cube in &summary.cubes {
        assert!(
            !cube_has_other_label(cube),
            "立方体不得出现 other 标签: {cube:?}"
        );
        assert_eq!(
            cube.status,
            CubeStatus::VerifiedIrreducible,
            "立方体必须为 VerifiedIrreducible: {cube:?}"
        );
        assert!(
            cube.semantically_minimal,
            "立方体必须满足 semantically_minimal == true: {cube:?}"
        );
        assert!(
            has_verified_replay(cube),
            "立方体必须携带 VerifiedReplay 原生重放见证: {cube:?}"
        );
        assert!(
            !cube.static_cedar_exprs.is_empty(),
            "受约束立方体必须填充 static_cedar_exprs: {cube:?}"
        );
    }

    let expected: [BTreeMap<String, String>; 3] = [
        BTreeMap::from([(
            "context.src_vpc".to_string(),
            canon(r#"context.src_vpc == "vpc-a""#),
        )]),
        BTreeMap::from([(
            "principal.org_id".to_string(),
            canon(r#"principal.org_id == "o-2""#),
        )]),
        BTreeMap::from([
            (
                "context.src_vpc".to_string(),
                canon(r#"context.src_vpc == "vpc-b""#),
            ),
            (
                "principal.org_id".to_string(),
                canon(r#"principal.org_id == "o-1""#),
            ),
        ]),
    ];
    for want in &expected {
        let count = summary
            .cubes
            .iter()
            .filter(|c| &constrained_exprs(c) == want)
            .count();
        assert_eq!(
            count, 1,
            "期望精确匹配 1 条立方体 {want:?}，实际命中 {count} 条:\n{summary}"
        );
    }

    // 导出红线策略并经 check_implies 证得全环境 Proved。
    let (_ceiling_src, ceiling_pset) =
        assert_ceiling_implies_proved(CAV2020_SCHEMA, &bundle, &results, &cfg).await;

    // 原生 Cedar Authorizer 验证过近似点 (vpc-b, o-2) 与真实允许/拒绝点。
    let schema = parse_cedar_schema(CAV2020_SCHEMA);
    let orig_pset = PolicySet::from_str(CAV2020_POLICY).expect("解析原策略");
    let eval_pair = |vpc: &str, org: &str| -> (Decision, Decision) {
        let entities = serde_json::json!([
            { "uid": { "type": "Demo::User", "id": "u1" }, "attrs": { "org_id": org }, "parents": [] },
            { "uid": { "type": "Demo::Resource", "id": "r1" }, "attrs": {}, "parents": [] },
        ]);
        let ctx = serde_json::json!({ "src_vpc": vpc });
        let scope = (
            r#"Demo::User::"u1""#,
            r#"Demo::Action::"read""#,
            r#"Demo::Resource::"r1""#,
        );
        let d_orig = eval_cedar(&schema, &orig_pset, scope, ctx.clone(), entities.clone());
        let d_ceil = eval_cedar(&schema, &ceiling_pset, scope, ctx, entities);
        (d_orig, d_ceil)
    };

    assert_eq!(
        eval_pair("vpc-b", "o-2"),
        (Decision::Deny, Decision::Allow),
        "过近似点 (vpc-b, o-2) 须被原策略拒绝且被 ceiling 允许"
    );
    assert_eq!(
        eval_pair("vpc-b", "o-1"),
        (Decision::Allow, Decision::Allow),
        "真实放行点 (vpc-b, o-1) 须同时被原策略与 ceiling 允许"
    );
    assert_eq!(
        eval_pair("vpc-c", "o-1"),
        (Decision::Deny, Decision::Deny),
        "域外拒绝点 (vpc-c, o-1) 须同时被原策略与 ceiling 拒绝"
    );
}

// ---------------------------------------------------------------------------
// 2. IPv4 / IPv6 嵌套 CIDR 前缀树与边界 IP 原生探测
// ---------------------------------------------------------------------------

#[tokio::test]
async fn cidr_v4_v6_prefix_tree_and_boundary_probes() {
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity User;
        entity Resource;
        action "read" appliesTo {
            principal: [User],
            resource: [Resource],
            context: {
                src_ip: ipaddr,
            },
        };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("10.0.0.0/8")) };

    forbid(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("10.1.0.0/16")) };

    permit(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("10.1.2.3/32")) };

    permit(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("2001:db8::/32")) };

    forbid(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("2001:db8:1::/48")) };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);
    let (results, trace) = summarize_access_with_trace(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("CIDR 摘要与 trace 成功");

    assert_eq!(results.len(), 1);
    assert_eq!(trace.envs.len(), 1);
    let summary = &results[0];
    let env_t = &trace.envs[0];
    assert!(!summary.truncated);
    assert!(summary.global_minimality_certified);

    let cidr_dim = env_t
        .dimensions
        .iter()
        .find(|d| d.key == "context.src_ip")
        .unwrap_or_else(|| panic!("缺少 context.src_ip 维度: {:?}", env_t.dimensions));
    assert_eq!(cidr_dim.kind, "cidr", "src_ip 维度必须为 cidr 形态");
    assert!(!dim_has_other_node(cidr_dim));

    let n_v4_8 = find_node(cidr_dim, &["10.0.0.0/8"]);
    let n_v4_16 = find_node(cidr_dim, &["10.1.0.0/16"]);
    let n_v4_32 = find_node(cidr_dim, &["10.1.2.3"]);
    let n_v6_32 = find_node(cidr_dim, &["2001:db8::/32", "2001:db8:0:0:0:0:0:0/32"]);
    let n_v6_48 = find_node(cidr_dim, &["2001:db8:1::/48", "2001:db8:1:0:0:0:0:0/48"]);

    assert_eq!(n_v4_8.parent_id, Some(0), "/8 的父节点必须为 TOP(0)");
    assert_eq!(
        n_v4_16.parent_id,
        Some(n_v4_8.id),
        "/16 的直接父节点必须为 /8"
    );
    assert_eq!(
        n_v4_32.parent_id,
        Some(n_v4_16.id),
        "/32 的直接父节点必须为 /16（嵌套深度 >= 2）"
    );
    assert_eq!(n_v6_32.parent_id, Some(0), "IPv6 /32 的父节点必须为 TOP(0)");
    assert_eq!(
        n_v6_48.parent_id,
        Some(n_v6_32.id),
        "IPv6 /48 的直接父节点必须为 IPv6 /32"
    );

    assert_eq!(
        summary.cubes.len(),
        2,
        "BFS 应在 10.0.0.0/8 与 2001:db8::/32 处直接接受，实际:\n{summary}"
    );
    assert!(
        summary
            .cubes
            .iter()
            .all(|c| c.status == CubeStatus::VerifiedIrreducible && c.semantically_minimal)
    );

    let (_ceiling_src, ceiling_pset) =
        assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &results, &cfg).await;

    let schema = parse_cedar_schema(SCHEMA_SRC);
    let orig_pset = PolicySet::from_str(POLICY_SRC).expect("解析原 CIDR 策略");
    let entities = serde_json::json!([
        { "uid": { "type": "Demo::User", "id": "u1" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "Demo::Resource", "id": "r1" }, "attrs": {}, "parents": [] },
    ]);

    let probes: [(&str, Decision, Decision); 12] = [
        ("10.0.0.1", Decision::Allow, Decision::Allow),
        ("10.1.0.0", Decision::Deny, Decision::Allow),
        ("10.1.2.3", Decision::Deny, Decision::Allow),
        ("10.1.255.255", Decision::Deny, Decision::Allow),
        ("10.2.0.0", Decision::Allow, Decision::Allow),
        ("10.255.255.255", Decision::Allow, Decision::Allow),
        ("11.0.0.1", Decision::Deny, Decision::Deny),
        ("192.168.1.1", Decision::Deny, Decision::Deny),
        ("2001:db8::1", Decision::Allow, Decision::Allow),
        ("2001:db8:1::1", Decision::Deny, Decision::Allow),
        ("2001:db8:2::1", Decision::Allow, Decision::Allow),
        ("2001:db9::1", Decision::Deny, Decision::Deny),
    ];
    let scope = (
        r#"Demo::User::"u1""#,
        r#"Demo::Action::"read""#,
        r#"Demo::Resource::"r1""#,
    );
    for (ip, want_orig, want_ceil) in probes {
        let ctx = serde_json::json!({ "src_ip": ip });
        let d_orig = eval_cedar(&schema, &orig_pset, scope, ctx.clone(), entities.clone());
        let d_ceil = eval_cedar(&schema, &ceiling_pset, scope, ctx, entities.clone());
        assert_eq!(d_orig, want_orig, "边界 IP {ip} 原策略裁决不符");
        assert_eq!(d_ceil, want_ceil, "边界 IP {ip} ceiling 裁决不符");
        if d_orig == Decision::Allow {
            assert_eq!(d_ceil, Decision::Allow, "边界 IP {ip} 覆盖性违背");
        }
    }
}

// ---------------------------------------------------------------------------
// 3. 多组 DAG 成员：未声明 single_parent_types 退化为 Option A 布尔原子
// ---------------------------------------------------------------------------

#[tokio::test]
async fn dag_multi_group_option_a_degradation() {
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity Group;
        entity User in [Group];
        entity Doc;
        action "read" appliesTo {
            principal: [User],
            resource: [Doc],
        };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal in Demo::Group::"eng", action == Demo::Action::"read", resource);

    permit(principal in Demo::Group::"partner", action == Demo::Action::"read", resource);

    forbid(principal in Demo::Group::"partner", action == Demo::Action::"read", resource)
    unless { principal in Demo::Group::"nda_signed" };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);
    let (results, trace) = summarize_access_with_trace(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("DAG 多组摘要成功");

    assert_eq!(results.len(), 1);
    let summary = &results[0];
    let env_t = &trace.envs[0];

    assert!(!summary.truncated);
    assert!(summary.global_minimality_certified);
    assert!(
        summary.single_parent_axioms.is_empty(),
        "未声明 single_parent_types 时不得注入单亲互斥公理"
    );
    assert!(env_t.single_parent_axioms.is_empty());
    assert_eq!(env_t.dimensions.len(), 3, "每个组应独立为一个极性感知维度");
    for dim in &env_t.dimensions {
        assert_eq!(dim.kind, "boolean", "DAG 组维度必须退化为 boolean: {dim:?}");
        assert_eq!(
            dim.nodes.len(),
            2,
            "Option A 维度必须仅含 TOP 与 1 个子节点: {dim:?}"
        );
    }

    assert_eq!(
        summary.cubes.len(),
        2,
        "多组 DAG 应精确产出 2 条立方体，实际:\n{summary}"
    );
    assert!(
        summary.queries_used <= 8,
        "Option A 下不应发生 2^3 全叶爆炸，实际 queries_used={}",
        summary.queries_used
    );

    let eng = canon(r#"principal in Demo::Group::"eng""#);
    let partner = canon(r#"principal in Demo::Group::"partner""#);
    let nda = canon(r#"principal in Demo::Group::"nda_signed""#);

    let has_eng_only = summary.cubes.iter().any(|c| {
        let vals: Vec<String> = constrained_exprs(c).into_values().collect();
        vals == [eng.as_str()]
    });
    assert!(has_eng_only, "缺少仅约束 eng 的立方体:\n{summary}");

    let mut want_partner_nda = vec![partner, nda];
    want_partner_nda.sort();
    let has_partner_nda = summary.cubes.iter().any(|c| {
        let mut vals: Vec<String> = constrained_exprs(c).into_values().collect();
        vals.sort();
        vals == want_partner_nda
    });
    assert!(
        has_partner_nda,
        "缺少 partner && nda_signed 立方体:\n{summary}"
    );

    let (_ceiling_src, ceiling_pset) =
        assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &results, &cfg).await;

    // 核验多组 DAG 成员 Carol（同时属于 eng 与 partner，未签 NDA）等主体裁决。
    let schema = parse_cedar_schema(SCHEMA_SRC);
    let orig_pset = PolicySet::from_str(POLICY_SRC).expect("解析原 DAG 策略");
    let eval_groups = |user: &str, groups: &[&str]| -> (Decision, Decision) {
        let parents: Vec<serde_json::Value> = groups
            .iter()
            .map(|g| serde_json::json!({ "type": "Demo::Group", "id": g }))
            .collect();
        let entities = serde_json::json!([
            { "uid": { "type": "Demo::Group", "id": "eng" }, "attrs": {}, "parents": [] },
            { "uid": { "type": "Demo::Group", "id": "partner" }, "attrs": {}, "parents": [] },
            { "uid": { "type": "Demo::Group", "id": "nda_signed" }, "attrs": {}, "parents": [] },
            { "uid": { "type": "Demo::User", "id": user }, "attrs": {}, "parents": parents },
            { "uid": { "type": "Demo::Doc", "id": "d1" }, "attrs": {}, "parents": [] },
        ]);
        let p = format!("Demo::User::\"{user}\"");
        let scope = (p.as_str(), r#"Demo::Action::"read""#, r#"Demo::Doc::"d1""#);
        let d_orig = eval_cedar(
            &schema,
            &orig_pset,
            scope,
            serde_json::json!({}),
            entities.clone(),
        );
        let d_ceil = eval_cedar(
            &schema,
            &ceiling_pset,
            scope,
            serde_json::json!({}),
            entities,
        );
        (d_orig, d_ceil)
    };

    assert_eq!(
        eval_groups("carol", &["eng", "partner"]),
        (Decision::Deny, Decision::Allow),
        "Carol 同属 eng 与 partner 且无 NDA，原策略拒绝、ceiling 过近似允许"
    );
    assert_eq!(
        eval_groups("alice", &["eng"]),
        (Decision::Allow, Decision::Allow)
    );
    assert_eq!(
        eval_groups("dave", &["partner", "nda_signed"]),
        (Decision::Allow, Decision::Allow)
    );
    assert_eq!(
        eval_groups("grace", &["eng", "partner", "nda_signed"]),
        (Decision::Allow, Decision::Allow)
    );
    assert_eq!(
        eval_groups("eve", &["partner"]),
        (Decision::Deny, Decision::Deny)
    );
    assert_eq!(eval_groups("frank", &[]), (Decision::Deny, Decision::Deny));
}

// ---------------------------------------------------------------------------
// 4. 严格 1-hop 无环单亲核验与多跳/自递归不安全 schema 拒绝
// ---------------------------------------------------------------------------

#[tokio::test]
async fn verified_single_parent_hierarchy_and_rejection_of_unsafe_schemas() {
    let cfg = AnalysisConfig::default();

    // (a) 严格 1-hop 无环单亲：Demo::User in [Demo::Org]
    const SAFE_SCHEMA: &str = r#"
    namespace Demo {
        entity Org;
        entity User in [Org];
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
        };
    }
    "#;
    const SAFE_POLICY: &str = r#"
    permit(principal in Demo::Org::"o-1", action == Demo::Action::"Read", resource);
    forbid(principal in Demo::Org::"o-2", action == Demo::Action::"Read", resource);
    "#;
    let org_budget = AccessSummaryBudget {
        single_parent_types: vec!["Demo::Org".into()],
        ..AccessSummaryBudget::default()
    };
    let safe_bundle = compile_bundle(SAFE_SCHEMA, SAFE_POLICY, &cfg);
    let (safe_res, safe_trace) =
        summarize_access_with_trace(&safe_bundle, SigmaKind::Cond, &org_budget, &cfg)
            .await
            .expect("1-hop 单亲摘要成功");
    assert_eq!(safe_res.len(), 1);
    let sp_sum = &safe_res[0];
    let sp_env = &safe_trace.envs[0];
    assert!(
        !sp_sum.single_parent_axioms.is_empty(),
        "严格 1-hop 单亲必须生成互斥公理"
    );
    assert!(!sp_env.single_parent_axioms.is_empty());

    let sp_dim = sp_env
        .dimensions
        .iter()
        .find(|d| d.kind == "single_parent")
        .unwrap_or_else(|| panic!("应升级为 single_parent 维度: {:?}", sp_env.dimensions));
    assert_eq!(
        sp_dim.nodes.len(),
        3,
        "single_parent 维度应含 TOP、o-1、o-2 共 3 个节点: {sp_dim:?}"
    );
    for node in sp_dim.nodes.iter().filter(|n| n.id != 0) {
        let lower_label = node.label.to_ascii_lowercase();
        let lower_short = node.short_label.to_ascii_lowercase();
        assert!(
            !lower_label.contains("not in")
                && !lower_short.contains("not in")
                && !is_negated_node(node),
            "single_parent 维度不得包含 not in 或否定子节点: {node:?}"
        );
    }
    assert_eq!(sp_sum.cubes.len(), 1, "仅应保留 o-1 立方体:\n{sp_sum}");
    assert_ceiling_implies_proved(SAFE_SCHEMA, &safe_bundle, &safe_res, &cfg).await;

    // 互斥公理生效验证：同主体同时属于两个 Org 在单亲假设下应返回 0 条立方体。
    const DUAL_ORG_POLICY: &str = r#"
    permit(principal in Demo::Org::"o-1", action == Demo::Action::"Read", resource)
    when { principal in Demo::Org::"o-2" };
    "#;
    let dual_safe_bundle = compile_bundle(SAFE_SCHEMA, DUAL_ORG_POLICY, &cfg);
    let dual_safe_res = summarize_access(&dual_safe_bundle, SigmaKind::Cond, &org_budget, &cfg)
        .await
        .expect("双 Org 不可满足策略摘要成功");
    assert!(!dual_safe_res[0].single_parent_axioms.is_empty());
    assert!(
        dual_safe_res[0].cubes.is_empty(),
        "单亲互斥公理下双 Org 策略必须产出 0 条立方体:\n{}",
        dual_safe_res[0]
    );

    // (b) 多跳层级（User in [Team], Team in [Org], User in [Org]）：必须保守拒绝升级。
    const MULTIHOP_SCHEMA: &str = r#"
    namespace Demo {
        entity Org;
        entity Team in [Org];
        entity User in [Team, Org];
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
        };
    }
    "#;
    const TWO_ORG_PERMITS: &str = r#"
    permit(principal in Demo::Org::"o-1", action == Demo::Action::"Read", resource);
    permit(principal in Demo::Org::"o-2", action == Demo::Action::"Read", resource);
    "#;
    let mh_bundle = compile_bundle(MULTIHOP_SCHEMA, TWO_ORG_PERMITS, &cfg);
    let (mh_res, mh_trace) =
        summarize_access_with_trace(&mh_bundle, SigmaKind::Cond, &org_budget, &cfg)
            .await
            .expect("多跳层级摘要成功");
    assert!(
        mh_res[0].single_parent_axioms.is_empty(),
        "多跳层级禁止注入单亲互斥公理: {:?}",
        mh_res[0].single_parent_axioms
    );
    assert!(!mh_trace.envs[0].dimensions.is_empty());
    assert!(
        mh_trace.envs[0]
            .dimensions
            .iter()
            .all(|d| d.kind == "boolean"),
        "多跳层级必须退化为 boolean 维度: {:?}",
        mh_trace.envs[0].dimensions
    );
    assert_ceiling_implies_proved(MULTIHOP_SCHEMA, &mh_bundle, &mh_res, &cfg).await;

    let mh_dual_bundle = compile_bundle(MULTIHOP_SCHEMA, DUAL_ORG_POLICY, &cfg);
    let mh_dual_res = summarize_access(&mh_dual_bundle, SigmaKind::Cond, &org_budget, &cfg)
        .await
        .expect("多跳双 Org 摘要成功");
    assert!(mh_dual_res[0].single_parent_axioms.is_empty());
    assert_eq!(
        mh_dual_res[0].cubes.len(),
        1,
        "多跳层级未注入错误互斥公理，双 Org 策略仍应保留 1 条立方体"
    );

    // (c) 自递归层级（Folder in [Folder]，含直连 Folder 与子类型 Doc）：必须保守拒绝升级。
    const RECURSIVE_SCHEMA: &str = r#"
    namespace Demo {
        entity User;
        entity Folder in [Folder];
        entity Doc in [Folder];
        action "Read" appliesTo {
            principal: [User],
            resource: [Folder, Doc],
        };
    }
    "#;
    const RECURSIVE_POLICY: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource in Demo::Folder::"f-1");
    permit(principal, action == Demo::Action::"Read", resource in Demo::Folder::"f-2");
    "#;
    let folder_budget = AccessSummaryBudget {
        single_parent_types: vec!["Demo::Folder".into()],
        ..AccessSummaryBudget::default()
    };
    let rec_bundle = compile_bundle(RECURSIVE_SCHEMA, RECURSIVE_POLICY, &cfg);
    let (rec_res, rec_trace) =
        summarize_access_with_trace(&rec_bundle, SigmaKind::Cond, &folder_budget, &cfg)
            .await
            .expect("自递归层级摘要成功");
    assert_eq!(rec_res.len(), 2);
    assert_eq!(rec_trace.envs.len(), 2);
    for (sum, env_t) in rec_res.iter().zip(rec_trace.envs.iter()) {
        assert!(
            sum.single_parent_axioms.is_empty(),
            "自递归层级禁止注入单亲互斥公理 ({}): {:?}",
            sum.env,
            sum.single_parent_axioms
        );
        assert!(!env_t.dimensions.is_empty());
        assert!(
            env_t.dimensions.iter().all(|d| d.kind == "boolean"),
            "自递归层级必须退化为 boolean 维度 ({}): {:?}",
            env_t.env,
            env_t.dimensions
        );
    }
    assert_ceiling_implies_proved(RECURSIVE_SCHEMA, &rec_bundle, &rec_res, &cfg).await;
}

// ---------------------------------------------------------------------------
// 5. 负极性 forbid 布尔原子（Bool 与 like）
// ---------------------------------------------------------------------------

#[tokio::test]
async fn negative_polarity_forbid_boolean_atom() {
    let cfg = AnalysisConfig::default();
    let budget = AccessSummaryBudget::default();

    // (a) Bool 属性 forbid
    const BOOL_SCHEMA: &str = r#"
    namespace Demo {
        entity User;
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
            context: {
                input: {
                    blocked: Bool,
                },
            },
        };
    }
    "#;
    const BOOL_POLICY: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource);
    forbid(principal, action == Demo::Action::"Read", resource)
    when { context.input.blocked };
    "#;
    let b_bundle = compile_bundle(BOOL_SCHEMA, BOOL_POLICY, &cfg);
    let (b_res, b_trace) = summarize_access_with_trace(&b_bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("负极性 Bool 摘要成功");
    let b_sum = &b_res[0];
    let b_env = &b_trace.envs[0];
    assert_eq!(b_env.dimensions.len(), 1);
    assert_eq!(b_env.dimensions[0].nodes.len(), 2);
    assert!(
        is_negated_node(&b_env.dimensions[0].nodes[1]),
        "仅负极性 Bool 原子必须挂否定子节点: {:?}",
        b_env.dimensions[0]
    );
    assert_eq!(b_sum.cubes.len(), 1, "应精确产出 1 条立方体:\n{b_sum}");
    assert_eq!(b_sum.cubes[0].status, CubeStatus::VerifiedIrreducible);
    assert!(b_sum.cubes[0].semantically_minimal);
    assert_eq!(
        constrained_exprs(&b_sum.cubes[0]).len(),
        1,
        "不得粗化为无约束 TOP 立方体: {:?}",
        b_sum.cubes[0]
    );
    let (_b_src, b_ceil) =
        assert_ceiling_implies_proved(BOOL_SCHEMA, &b_bundle, &b_res, &cfg).await;

    let b_schema = parse_cedar_schema(BOOL_SCHEMA);
    let b_orig = PolicySet::from_str(BOOL_POLICY).expect("解析 Bool 原策略");
    let entities = serde_json::json!([
        { "uid": { "type": "Demo::User", "id": "u1" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "Demo::Doc", "id": "d1" }, "attrs": {}, "parents": [] },
    ]);
    let scope = (
        r#"Demo::User::"u1""#,
        r#"Demo::Action::"Read""#,
        r#"Demo::Doc::"d1""#,
    );
    assert_eq!(
        eval_cedar(
            &b_schema,
            &b_orig,
            scope,
            serde_json::json!({ "input": { "blocked": true } }),
            entities.clone(),
        ),
        Decision::Deny
    );
    assert_eq!(
        eval_cedar(
            &b_schema,
            &b_ceil,
            scope,
            serde_json::json!({ "input": { "blocked": true } }),
            entities.clone(),
        ),
        Decision::Deny,
        "blocked == true 须被精确 ceiling 拒绝（未粗化为 TOP）"
    );
    assert_eq!(
        eval_cedar(
            &b_schema,
            &b_ceil,
            scope,
            serde_json::json!({ "input": { "blocked": false } }),
            entities.clone(),
        ),
        Decision::Allow
    );

    // (b) like 模式 forbid
    const LIKE_SCHEMA: &str = r#"
    namespace Demo {
        entity User;
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
            context: {
                input: {
                    path: String,
                },
            },
        };
    }
    "#;
    const LIKE_POLICY: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource);
    forbid(principal, action == Demo::Action::"Read", resource)
    when { context.input.path like "/secret/*" };
    "#;
    let l_bundle = compile_bundle(LIKE_SCHEMA, LIKE_POLICY, &cfg);
    let (l_res, l_trace) = summarize_access_with_trace(&l_bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("负极性 like 摘要成功");
    let l_sum = &l_res[0];
    let l_env = &l_trace.envs[0];
    assert_eq!(l_env.dimensions.len(), 1);
    assert_eq!(l_env.dimensions[0].kind, "boolean");
    assert_eq!(l_env.dimensions[0].nodes.len(), 2);
    assert!(
        is_negated_node(&l_env.dimensions[0].nodes[1]),
        "仅负极性 like 原子必须挂否定子节点: {:?}",
        l_env.dimensions[0]
    );
    assert_eq!(l_sum.cubes.len(), 1);
    assert_eq!(l_sum.cubes[0].status, CubeStatus::VerifiedIrreducible);
    assert!(l_sum.cubes[0].semantically_minimal);
    assert_eq!(constrained_exprs(&l_sum.cubes[0]).len(), 1);
    let (_l_src, l_ceil) =
        assert_ceiling_implies_proved(LIKE_SCHEMA, &l_bundle, &l_res, &cfg).await;

    let l_schema = parse_cedar_schema(LIKE_SCHEMA);
    assert_eq!(
        eval_cedar(
            &l_schema,
            &l_ceil,
            scope,
            serde_json::json!({ "input": { "path": "/secret/token" } }),
            entities.clone(),
        ),
        Decision::Deny
    );
    assert_eq!(
        eval_cedar(
            &l_schema,
            &l_ceil,
            scope,
            serde_json::json!({ "input": { "path": "/public/index" } }),
            entities,
        ),
        Decision::Allow
    );
}

// ---------------------------------------------------------------------------
// 6. if-then-else 静态折叠与双未知分支双极性
// ---------------------------------------------------------------------------

#[tokio::test]
async fn if_then_else_static_folding_and_dual_polarity() {
    let cfg = AnalysisConfig::default();
    let budget = AccessSummaryBudget::default();

    // (a) if principal is ... then ... else ... 按 RequestEnv 静态折叠。
    const TYPE_FOLD_SCHEMA: &str = r#"
    namespace Demo {
        entity Admin = { clearance: String };
        entity Guest = { region: String };
        entity Doc;
        action "Read" appliesTo {
            principal: [Admin, Guest],
            resource: [Doc],
        };
    }
    "#;
    const TYPE_FOLD_POLICY: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when {
        if principal is Demo::Admin
        then principal.clearance == "top"
        else principal.region == "us"
    };
    "#;
    let tf_bundle = compile_bundle(TYPE_FOLD_SCHEMA, TYPE_FOLD_POLICY, &cfg);
    let tf_res = summarize_access(&tf_bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("is 类型静态折叠摘要成功");
    assert_eq!(tf_res.len(), 2);

    let admin_sum = tf_res
        .iter()
        .find(|r| r.env.principal == "Demo::Admin")
        .expect("含 Admin 环境");
    assert!(!admin_sum.truncated);
    assert_eq!(admin_sum.cubes.len(), 1);
    assert!(admin_sum.dimensions.iter().any(|d| d.contains("clearance")));
    assert!(!admin_sum.dimensions.iter().any(|d| d.contains("region")));

    let guest_sum = tf_res
        .iter()
        .find(|r| r.env.principal == "Demo::Guest")
        .expect("含 Guest 环境");
    assert!(!guest_sum.truncated);
    assert_eq!(guest_sum.cubes.len(), 1);
    assert!(guest_sum.dimensions.iter().any(|d| d.contains("region")));
    assert!(!guest_sum.dimensions.iter().any(|d| d.contains("clearance")));

    assert_ceiling_implies_proved(TYPE_FOLD_SCHEMA, &tf_bundle, &tf_res, &cfg).await;

    // 共享单主体 schema 验证 (b) if c then e else false、(c) if c then true else e、(d) if c then e1 else e2。
    const ITE_SCHEMA: &str = r#"
    namespace Demo {
        entity User;
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
            context: {
                cond: Bool,
                e1: Bool,
                e2: Bool,
                tag: String,
            },
        };
    }
    "#;
    let ite_schema = parse_cedar_schema(ITE_SCHEMA);
    let entities = serde_json::json!([
        { "uid": { "type": "Demo::User", "id": "u1" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "Demo::Doc", "id": "d1" }, "attrs": {}, "parents": [] },
    ]);

    // (b) if c then e else false
    const ITE_ELSE_FALSE: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when { if context.cond then context.tag == "alpha" else false };
    "#;
    let b_bundle = compile_bundle(ITE_SCHEMA, ITE_ELSE_FALSE, &cfg);
    let b_res = summarize_access(&b_bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("if-else-false 摘要成功");
    assert!(!b_res[0].truncated);
    assert!(b_res[0].global_minimality_certified);
    assert_eq!(b_res[0].cubes.len(), 1);
    assert_eq!(b_res[0].cubes[0].status, CubeStatus::VerifiedIrreducible);
    let (_b_src, b_ceil) = assert_ceiling_implies_proved(ITE_SCHEMA, &b_bundle, &b_res, &cfg).await;
    let ite_scope = (
        r#"Demo::User::"u1""#,
        r#"Demo::Action::"Read""#,
        r#"Demo::Doc::"d1""#,
    );
    assert_eq!(
        eval_cedar(
            &ite_schema,
            &b_ceil,
            ite_scope,
            serde_json::json!({ "cond": false, "e1": false, "e2": false, "tag": "alpha" }),
            entities.clone(),
        ),
        Decision::Deny
    );

    // (c) if c then true else e
    const ITE_THEN_TRUE: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when { if context.cond then true else context.e1 };
    "#;
    let c_bundle = compile_bundle(ITE_SCHEMA, ITE_THEN_TRUE, &cfg);
    let c_res = summarize_access(&c_bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("if-then-true 摘要成功");
    assert!(!c_res[0].truncated);
    assert!(c_res[0].global_minimality_certified);
    assert_eq!(c_res[0].cubes.len(), 2);
    assert!(
        c_res[0]
            .cubes
            .iter()
            .all(|c| c.status == CubeStatus::VerifiedIrreducible)
    );
    let (_c_src, c_ceil) = assert_ceiling_implies_proved(ITE_SCHEMA, &c_bundle, &c_res, &cfg).await;
    assert_eq!(
        eval_cedar(
            &ite_schema,
            &c_ceil,
            ite_scope,
            serde_json::json!({ "cond": false, "e1": false, "e2": false, "tag": "x" }),
            entities.clone(),
        ),
        Decision::Deny
    );

    // (d) if c then e1 else e2 双未知分支（cond 兼具正负极性）。
    const ITE_DUAL: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when { if context.cond then context.e1 else context.e2 };
    "#;
    let d_bundle = compile_bundle(ITE_SCHEMA, ITE_DUAL, &cfg);
    let d_res = summarize_access(&d_bundle, SigmaKind::Cond, &budget, &cfg)
        .await
        .expect("if-dual 摘要成功");
    assert!(!d_res[0].truncated);
    assert!(d_res[0].global_minimality_certified);
    assert!(!d_res[0].cubes.is_empty());
    assert!(
        d_res[0]
            .cubes
            .iter()
            .all(|c| c.status == CubeStatus::VerifiedIrreducible)
    );
    let (_d_src, d_ceil) = assert_ceiling_implies_proved(ITE_SCHEMA, &d_bundle, &d_res, &cfg).await;

    let d_orig = PolicySet::from_str(ITE_DUAL).expect("解析 if-dual 原策略");
    for cond in [false, true] {
        for e1 in [false, true] {
            for e2 in [false, true] {
                let ctx = serde_json::json!({ "cond": cond, "e1": e1, "e2": e2, "tag": "x" });
                let orig = eval_cedar(
                    &ite_schema,
                    &d_orig,
                    ite_scope,
                    ctx.clone(),
                    entities.clone(),
                );
                let ceil = eval_cedar(&ite_schema, &d_ceil, ite_scope, ctx, entities.clone());
                if orig == Decision::Allow {
                    assert_eq!(
                        ceil,
                        Decision::Allow,
                        "双未知分支 ({cond}, {e1}, {e2}) 覆盖性违背"
                    );
                }
                if !e1 && !e2 {
                    assert_eq!(
                        ceil,
                        Decision::Deny,
                        "({cond}, false, false) 不应被粗化放行"
                    );
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 7. 可选属性与嵌套可选属性的 HostStrict 严格 has 守卫
// ---------------------------------------------------------------------------

#[tokio::test]
async fn optional_has_and_tag_strict_guards() {
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity User = {
            badge?: String,
        };
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
            context: {
                input?: {
                    dept?: String,
                    meta?: {
                        tag?: String,
                    },
                },
            },
        };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when {
        context has input
        && context.input has dept
        && context.input.dept == "fin"
    };

    permit(principal, action == Demo::Action::"Read", resource)
    when {
        context has input
        && context.input has meta
        && context.input.meta has tag
        && context.input.meta.tag == "pub"
    };

    permit(principal, action == Demo::Action::"Read", resource)
    when {
        principal has badge
        && principal.badge == "gold"
    };
    "#;

    let cfg = AnalysisConfig::default();
    assert_eq!(cfg.decision_mode, DecisionMode::HostStrict);
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);
    let results = summarize_access(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("可选属性摘要成功");
    assert_eq!(results.len(), 1);
    let summary = &results[0];
    assert!(!summary.truncated);
    assert!(summary.global_minimality_certified);
    assert_eq!(
        summary.cubes.len(),
        3,
        "应精确产出 3 条带严格 has 守卫的立方体:\n{summary}"
    );
    for cube in &summary.cubes {
        assert_eq!(cube.status, CubeStatus::VerifiedIrreducible);
        assert!(cube.semantically_minimal);
        assert!(
            !constrained_exprs(cube).is_empty(),
            "HostStrict 下不得因缺属性触发误报而接受 TOP: {cube:?}"
        );
    }

    // export_ceiling 必须经 PolicySet::from_str 严格解析、通过 Cedar strict 校验并证得 check_implies Proved。
    let (ceiling_src, ceiling_pset) =
        assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &results, &cfg).await;
    assert!(
        PolicySet::from_str(&ceiling_src).is_ok(),
        "export_ceiling 输出必须通过 PolicySet::from_str 解析"
    );

    let schema = parse_cedar_schema(SCHEMA_SRC);
    let orig_pset = PolicySet::from_str(POLICY_SRC).expect("解析可选属性原策略");
    let check_case = |badge: Option<&str>, ctx: serde_json::Value, want: Decision| {
        let user_attrs = match badge {
            Some(b) => serde_json::json!({ "badge": b }),
            None => serde_json::json!({}),
        };
        let entities = serde_json::json!([
            { "uid": { "type": "Demo::User", "id": "u1" }, "attrs": user_attrs, "parents": [] },
            { "uid": { "type": "Demo::Doc", "id": "d1" }, "attrs": {}, "parents": [] },
        ]);
        let scope = (
            r#"Demo::User::"u1""#,
            r#"Demo::Action::"Read""#,
            r#"Demo::Doc::"d1""#,
        );
        let d_orig = eval_cedar(&schema, &orig_pset, scope, ctx.clone(), entities.clone());
        let d_ceil = eval_cedar(&schema, &ceiling_pset, scope, ctx.clone(), entities);
        assert_eq!(d_orig, want, "原策略裁决不符 badge={badge:?} ctx={ctx}");
        assert_eq!(d_ceil, want, "ceiling 裁决不符 badge={badge:?} ctx={ctx}");
    };

    check_case(None, serde_json::json!({}), Decision::Deny);
    check_case(None, serde_json::json!({ "input": {} }), Decision::Deny);
    check_case(
        Some("silver"),
        serde_json::json!({ "input": { "dept": "eng", "meta": {} } }),
        Decision::Deny,
    );
    check_case(
        None,
        serde_json::json!({ "input": { "dept": "fin" } }),
        Decision::Allow,
    );
    check_case(
        None,
        serde_json::json!({ "input": { "meta": { "tag": "pub" } } }),
        Decision::Allow,
    );
    check_case(Some("gold"), serde_json::json!({}), Decision::Allow);
}

// ---------------------------------------------------------------------------
// 8. 富 Cedar 布尔原子：like、Set::contains、decimal 比较、跨路径相等
// ---------------------------------------------------------------------------

#[tokio::test]
async fn rich_cedar_boolean_atoms_like_contains_decimal_cross_eq() {
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity User = {
            owner: String,
        };
        entity Object = {
            key: String,
            owner: String,
        };
        action "Read" appliesTo {
            principal: [User],
            resource: [Object],
            context: {
                roles: Set<String>,
                score: decimal,
            },
        };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when { resource.key like "cs240/*" };

    permit(principal, action == Demo::Action::"Read", resource)
    when { context.roles.contains("auditor") };

    permit(principal, action == Demo::Action::"Read", resource)
    when { context.score.greaterThan(decimal("10.50")) };

    permit(principal, action == Demo::Action::"Read", resource)
    when { principal.owner == resource.owner };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);
    let (results, trace) = summarize_access_with_trace(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("富 Cedar 布尔原子摘要成功");

    assert_eq!(results.len(), 1);
    let summary = &results[0];
    let env_t = &trace.envs[0];
    assert!(!summary.truncated);
    assert!(summary.global_minimality_certified);
    assert_eq!(
        env_t.dimensions.len(),
        4,
        "4 类富 Cedar 布尔原子必须各自提取为有效维度: {:?}",
        env_t.dimensions
    );

    let dim_matches = |pred: fn(&str) -> bool| -> bool {
        env_t.dimensions.iter().any(|d| {
            pred(&d.key)
                || d.nodes
                    .iter()
                    .filter(|n| n.id != 0)
                    .any(|n| pred(&n.label) || pred(&n.short_label))
        })
    };
    assert!(
        dim_matches(|s| s.contains("like") && s.contains("cs240/*")),
        "缺少 like 通配符维度: {:?}",
        env_t.dimensions
    );
    assert!(
        dim_matches(|s| s.contains("contains") && s.contains("auditor")),
        "缺少 Set::contains 维度: {:?}",
        env_t.dimensions
    );
    assert!(
        dim_matches(|s| s.contains("score") && (s.contains("greaterThan") || s.contains("10.5"))),
        "缺少 decimal 比较维度: {:?}",
        env_t.dimensions
    );
    assert!(
        dim_matches(|s| s.contains("principal.owner") && s.contains("resource.owner")),
        "缺少跨路径相等维度: {:?}",
        env_t.dimensions
    );

    assert_eq!(summary.cubes.len(), 4, "应精确产出 4 条立方体:\n{summary}");
    assert!(
        summary
            .cubes
            .iter()
            .all(|c| c.status == CubeStatus::VerifiedIrreducible && c.semantically_minimal)
    );

    assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &results, &cfg).await;
}

// ---------------------------------------------------------------------------
// 9. 整数区间非穷举隐式残余早停
// ---------------------------------------------------------------------------

#[tokio::test]
async fn integer_interval_non_exhaustive_residual_early_stop() {
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity Agent;
        entity Doc;
        action "Read" appliesTo {
            principal: [Agent],
            resource: [Doc],
            context: {
                input: {
                    level: Long,
                },
            },
        };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource);

    permit(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource)
    when { context.input.level >= 10 };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);
    let (results, trace) = summarize_access_with_trace(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("整数区间早停摘要成功");

    assert_eq!(results.len(), 1);
    let summary = &results[0];
    let env_t = &trace.envs[0];
    assert!(!summary.truncated);
    assert!(summary.global_minimality_certified);

    let level_dim = env_t
        .dimensions
        .iter()
        .find(|d| d.key == "context.input.level" || d.key.contains("level"))
        .unwrap_or_else(|| panic!("缺少 level 维度: {:?}", env_t.dimensions));
    assert!(
        !level_dim.nodes.iter().any(|n| {
            n.id != 0 && (canon(&n.label).contains("<10") || canon(&n.short_label).contains("<10"))
        }),
        "level 维应保留 < 10 作为隐式 Reduce 残余，不得物化为穷举子节点: {level_dim:?}"
    );

    assert_eq!(
        summary.cubes.len(),
        2,
        "alice 不得塌缩为 2 条 level 切片，总计必须恰好 2 条立方体:\n{summary}"
    );
    assert!(
        summary
            .cubes
            .iter()
            .all(|c| c.status == CubeStatus::VerifiedIrreducible && c.semantically_minimal)
    );

    let alice_cube = summary
        .cubes
        .iter()
        .find(|c| {
            constrained_exprs(c)
                .values()
                .any(|v| v.contains(r#"Demo::Agent::"alice""#))
        })
        .unwrap_or_else(|| panic!("缺少 alice 立方体:\n{summary}"));
    let alice_exprs = constrained_exprs(alice_cube);
    assert_eq!(
        alice_exprs.len(),
        1,
        "alice 必须提前接受为单条无 level 条件的立方体: {alice_cube:?}"
    );
    assert!(
        !alice_exprs.keys().any(|k| k.contains("level")),
        "alice 立方体不得携带 level 约束: {alice_cube:?}"
    );

    let bob_cube = summary
        .cubes
        .iter()
        .find(|c| {
            constrained_exprs(c)
                .values()
                .any(|v| v.contains(r#"Demo::Agent::"bob""#))
        })
        .unwrap_or_else(|| panic!("缺少 bob 立方体:\n{summary}"));
    let bob_exprs = constrained_exprs(bob_cube);
    assert_eq!(
        bob_exprs.len(),
        2,
        "bob 必须同时约束 principal 与 level >= 10: {bob_cube:?}"
    );
    assert!(
        bob_exprs
            .values()
            .any(|v| v.contains("10") && (v.contains(">=") || v.contains("<="))),
        "bob 立方体缺少 level >= 10 约束: {bob_cube:?}"
    );

    assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &results, &cfg).await;
}

// ---------------------------------------------------------------------------
// 10. focus_dims 白名单、max_dims 优先级截断与 max_queries 预算封顶
// ---------------------------------------------------------------------------

#[tokio::test]
async fn focus_dims_max_dims_and_max_queries_guardrails() {
    // 故意令 Normal 优先级布尔原子键名字典序（context.aaa_flag / context.bbb_path）
    // 排在 High 优先级标量维度（principal.org_id）之前，以验证 max_dims 确按优先级裁剪。
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity User = {
            org_id: String,
        };
        entity Doc;
        action "Read" appliesTo {
            principal: [User],
            resource: [Doc],
            context: {
                aaa_flag: Bool,
                bbb_path: String,
            },
        };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal, action == Demo::Action::"Read", resource)
    when { principal.org_id == "o-1" && context.aaa_flag };

    permit(principal, action == Demo::Action::"Read", resource)
    when { principal.org_id == "o-2" && context.bbb_path like "pub/*" };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);

    // (a) focus_dims 白名单精确过滤。
    let focus_budget = AccessSummaryBudget {
        focus_dims: Some(vec!["principal.org_id".into()]),
        ..AccessSummaryBudget::default()
    };
    let focus_res = summarize_access(&bundle, SigmaKind::Cond, &focus_budget, &cfg)
        .await
        .expect("focus_dims 摘要成功");
    assert_eq!(focus_res.len(), 1);
    assert_eq!(focus_res[0].dimensions, ["principal.org_id"]);
    assert!(!focus_res[0].truncated);
    assert_eq!(focus_res[0].cubes.len(), 2);
    assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &focus_res, &cfg).await;

    // (b) max_dims = 1：置 truncated == true，并优先保留 High 优先级维度 principal.org_id。
    let dim_cap_budget = AccessSummaryBudget {
        max_dims: 1,
        ..AccessSummaryBudget::default()
    };
    let (dim_res, dim_trace) =
        summarize_access_with_trace(&bundle, SigmaKind::Cond, &dim_cap_budget, &cfg)
            .await
            .expect("max_dims 截断摘要成功");
    assert_eq!(dim_res.len(), 1);
    assert!(dim_res[0].truncated, "max_dims=1 截断必须置 truncated=true");
    assert_eq!(dim_res[0].dimensions, ["principal.org_id"]);
    assert_eq!(dim_trace.envs[0].dimensions.len(), 1);
    assert_eq!(
        dim_trace.envs[0].dimensions[0].priority, "high",
        "max_dims 裁剪必须优先保留 High 优先级维度"
    );
    assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &dim_res, &cfg).await;

    // (c) max_queries = 1：不报错，置 truncated=true、global_minimality_certified=false，
    //     产出 BudgetCappedOverApprox 且覆盖原策略。
    let query_cap_budget = AccessSummaryBudget {
        max_dims: 8,
        max_queries: 1,
        ..AccessSummaryBudget::default()
    };
    let q_res = summarize_access(&bundle, SigmaKind::Cond, &query_cap_budget, &cfg)
        .await
        .expect("max_queries=1 预算耗尽严禁返回错误");
    assert_eq!(q_res.len(), 1);
    let q_sum = &q_res[0];
    assert!(q_sum.truncated, "预算耗尽必须置 truncated=true");
    assert!(
        !q_sum.global_minimality_certified,
        "预算耗尽必须置 global_minimality_certified=false"
    );
    assert!(
        q_sum.queries_used <= 1,
        "queries_used 不得超过 max_queries=1，实际: {}",
        q_sum.queries_used
    );
    assert!(!q_sum.cubes.is_empty(), "预算封顶必须保留安全过近似立方体");
    assert!(
        q_sum
            .cubes
            .iter()
            .any(|c| c.status == CubeStatus::BudgetCappedOverApprox),
        "预算封顶必须产出 BudgetCappedOverApprox 立方体:\n{q_sum}"
    );
    let json = serde_json::to_string(q_sum).expect("序列化封顶摘要 JSON");
    assert!(
        json.contains("\"budget-capped-over-approx\""),
        "JSON 必须包含 budget-capped-over-approx: {json}"
    );
    assert_ceiling_implies_proved(SCHEMA_SRC, &bundle, &q_res, &cfg).await;
}

// ---------------------------------------------------------------------------
// 11. BFS Trace 完整记录 bfs_query / finding_accepted / disjoint_refined / dequeue_pruned
// ---------------------------------------------------------------------------

#[tokio::test]
async fn bfs_trace_records_pruning_and_refinement_steps() {
    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(CAV2020_SCHEMA, CAV2020_POLICY, &cfg);
    let (results, trace) = summarize_access_with_trace(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("CAV 2020 Fig. 1 trace 成功");

    assert_eq!(results.len(), 1);
    assert_eq!(trace.envs.len(), 1);
    let summary = &results[0];
    let env_t: &EnvTrace = &trace.envs[0];

    assert_eq!(env_t.dimensions.len(), 2);
    assert_eq!(env_t.total_state_space, 9, "(1+2)*(1+2) = 9");
    assert_eq!(env_t.cubes.len(), 3);
    assert_eq!(env_t.queries_used, summary.queries_used);
    assert!(!env_t.truncated);
    assert!(env_t.dimensions.iter().all(|d| !dim_has_other_node(d)));

    let bfs_steps: Vec<&BfsStepTrace> = env_t
        .steps
        .iter()
        .filter(|s| s.kind == "bfs_query")
        .collect();
    assert!(!bfs_steps.is_empty(), "steps 必须包含 bfs_query");
    assert!(
        bfs_steps.iter().all(|s| s.reduce_expr.is_some()),
        "每条 bfs_query 步骤都必须记录 reduce_expr"
    );

    let accepted_count = bfs_steps
        .iter()
        .filter(|s| s.outcome == "finding_accepted")
        .count();
    assert_eq!(
        accepted_count, 3,
        "CAV 2020 Fig. 1 应有恰好 3 次 finding_accepted，实际: {:?}",
        env_t.steps
    );

    assert!(
        bfs_steps
            .iter()
            .any(|s| s.outcome == "disjoint_refined" && !s.enqueued_children.is_empty()),
        "steps 必须包含带入队子节点的 disjoint_refined 步骤: {:?}",
        env_t.steps
    );

    let dequeue_pruned: Vec<&BfsStepTrace> = env_t
        .steps
        .iter()
        .filter(|s| s.kind == "dequeue_pruned")
        .collect();
    assert!(
        !dequeue_pruned.is_empty(),
        "steps 必须包含 dequeue_pruned 步骤: {:?}",
        env_t.steps
    );

    // 核验 (vpc-b, o-2) 从未被送入 SMT bfs_query，且被 q_2 剪除。
    assert!(
        !bfs_steps
            .iter()
            .any(|s| state_matches_pair(&s.state, "vpc-b", "o-2")),
        "(vpc-b, o-2) 已被 (TOP, o-2) 覆盖，不得触发 bfs_query: {:?}",
        env_t.steps
    );
    if env_t.dimensions[0].key == "context.src_vpc" {
        assert!(
            dequeue_pruned
                .iter()
                .any(|s| state_matches_pair(&s.state, "vpc-b", "o-2")),
            "字典序维度排列下 (vpc-b, o-2) 必须出现在 dequeue_pruned 中: {:?}",
            env_t.steps
        );
    } else {
        let pruned_on_enqueue = bfs_steps.iter().any(|s| {
            s.outcome == "disjoint_refined"
                && s.pruned_children
                    .iter()
                    .any(|child| state_matches_pair(child, "vpc-b", "o-2"))
        });
        assert!(
            pruned_on_enqueue
                || dequeue_pruned
                    .iter()
                    .any(|s| state_matches_pair(&s.state, "vpc-b", "o-2")),
            "(vpc-b, o-2) 必须被剪除并记录于 trace: {:?}",
            env_t.steps
        );
    }

    // 验证 SaTraceReport 可无损 JSON 往返序列化。
    let encoded = serde_json::to_string(&trace).expect("SaTraceReport 序列化");
    let decoded: SaTraceReport = serde_json::from_str(&encoded).expect("SaTraceReport 反序列化");
    assert_eq!(decoded, trace);
}

// ---------------------------------------------------------------------------
// 12a. 基于 xorshift64* 的 1,200 随机请求健全性与不可约性采样
// ---------------------------------------------------------------------------

/// 确定性 `xorshift64*` 伪随机数发生器（零外部依赖）。
struct XorShift64Star(u64);

impl XorShift64Star {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len())]
    }
}

fn single_cube_ceiling(res: &AccessSummaryResult, cube: &SummaryCube) -> (String, PolicySet) {
    assert!(
        res.proof_scope
            .as_ref()
            .is_some_and(ProofScope::is_unbounded_global_proof),
        "单立方体导出要求来源摘要携带无界全局 proof_scope: {:?}",
        res.proof_scope
    );
    let mini = AccessSummaryResult {
        env: res.env.clone(),
        sigma_kind: res.sigma_kind,
        dimensions: res.dimensions.clone(),
        cubes: vec![cube.clone()],
        queries_used: 0,
        truncated: false,
        global_minimality_certified: true,
        proof_scope: res.proof_scope.clone(),
        single_parent_axioms: res.single_parent_axioms.clone(),
        minimality_cert: None,
        required_entity_attr_has_tests: Vec::new(),
    };
    let src = export_ceiling(&[mini]).expect("单立方体 export_ceiling 必须成功");
    let pset = PolicySet::from_str(&src)
        .unwrap_or_else(|e| panic!("单立方体 ceiling 解析失败: {e}\n{src}"));
    (src, pset)
}

#[tokio::test]
async fn property_based_1000_random_requests_soundness_and_irreducibility() {
    const COMBINED_SCHEMA: &str = r#"
    namespace Demo {
        entity Group;
        entity User in [Group] = {
            org_id: String,
            blocked: Bool,
        };
        entity Resource;
        action "read" appliesTo {
            principal: [User],
            resource: [Resource],
            context: {
                src_vpc: String,
                src_ip: ipaddr,
            },
        };
    }
    "#;
    // 组合标量等值（CAV 2020 Fig. 1）、多组 DAG（Option A）、CIDR 前缀树与负极性 Bool 拒绝。
    const COMBINED_POLICY: &str = r#"
    permit(principal, action == Demo::Action::"read", resource)
    when { context.src_vpc == "vpc-a" || context.src_vpc == "vpc-b" };

    permit(principal, action == Demo::Action::"read", resource)
    when { principal.org_id == "o-2" };

    forbid(principal, action == Demo::Action::"read", resource)
    when { context.src_vpc == "vpc-b" && principal.org_id != "o-1" };

    permit(principal in Demo::Group::"eng", action == Demo::Action::"read", resource);

    permit(principal in Demo::Group::"partner", action == Demo::Action::"read", resource);

    forbid(principal in Demo::Group::"partner", action == Demo::Action::"read", resource)
    unless { principal in Demo::Group::"nda_signed" };

    permit(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("10.0.0.0/8")) };

    forbid(principal, action == Demo::Action::"read", resource)
    when { context.src_ip.isInRange(ip("10.1.0.0/16")) };

    forbid(principal, action == Demo::Action::"read", resource)
    when { principal.blocked && context.src_ip.isInRange(ip("10.0.0.0/8")) };
    "#;
    const GROUPS: [&str; 3] = ["eng", "partner", "nda_signed"];
    const ORGS: [&str; 4] = ["o-1", "o-2", "o-7", "o-42"];
    const VPCS: [&str; 5] = ["vpc-a", "vpc-b", "vpc-x", "vpc-y", "vpc-z"];
    const BOUNDARY_IPS: [&str; 9] = [
        "10.0.0.1",
        "10.1.0.0",
        "10.1.2.3",
        "10.1.255.255",
        "10.2.0.0",
        "10.255.255.255",
        "11.0.0.1",
        "192.168.1.1",
        "203.0.113.5",
    ];
    const SAMPLE_COUNT: usize = 1200;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(COMBINED_SCHEMA, COMBINED_POLICY, &cfg);
    let results = summarize_access(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("组合策略摘要成功");
    assert_eq!(results.len(), 1);
    assert!(!results[0].truncated, "组合策略默认预算不应截断");

    let (_ceiling_src, ceiling_pset) =
        assert_ceiling_implies_proved(COMBINED_SCHEMA, &bundle, &results, &cfg).await;

    let schema = parse_cedar_schema(COMBINED_SCHEMA);
    let orig_pset = PolicySet::from_str(COMBINED_POLICY).expect("解析组合原策略");
    let auth = Authorizer::new();
    let a_uid: EntityUid = r#"Demo::Action::"read""#.parse().expect("解析 action UID");

    let mut rng = XorShift64Star(0x9E37_79B9_7F4A_7C15);
    let mut samples: Vec<(Request, Entities, Decision)> = Vec::with_capacity(SAMPLE_COUNT);
    for i in 0..SAMPLE_COUNT {
        let mask = if i < 8 {
            i
        } else if rng.below(10) < 4 {
            0
        } else {
            rng.below(8)
        };
        let parents: Vec<serde_json::Value> = GROUPS
            .iter()
            .enumerate()
            .filter(|&(gi, _)| mask & (1usize << gi) != 0)
            .map(|(_, g)| serde_json::json!({ "type": "Demo::Group", "id": g }))
            .collect();

        let org = if i % 6 == 0 {
            format!("o-{}", rng.below(1000))
        } else {
            rng.pick(&ORGS).to_string()
        };
        let blocked = rng.below(3) == 0;
        let vpc = rng.pick(&VPCS);
        let ip = if let Some(boundary) = BOUNDARY_IPS.get(i) {
            (*boundary).to_string()
        } else if rng.below(2) == 0 {
            rng.pick(&BOUNDARY_IPS).to_string()
        } else {
            let first = [10u32, 11, 172, 192, 203][rng.below(5)];
            format!(
                "{first}.{}.{}.{}",
                rng.below(256),
                rng.below(256),
                rng.below(256)
            )
        };

        let user_id = format!("u{i}");
        let res_id = format!("r{i}");
        let entities_json = serde_json::json!([
            { "uid": { "type": "Demo::Group", "id": "eng" }, "attrs": {}, "parents": [] },
            { "uid": { "type": "Demo::Group", "id": "partner" }, "attrs": {}, "parents": [] },
            { "uid": { "type": "Demo::Group", "id": "nda_signed" }, "attrs": {}, "parents": [] },
            {
                "uid": { "type": "Demo::User", "id": user_id },
                "attrs": { "org_id": org, "blocked": blocked },
                "parents": parents,
            },
            { "uid": { "type": "Demo::Resource", "id": res_id }, "attrs": {}, "parents": [] },
        ]);
        let entities = Entities::from_json_value(entities_json, Some(&schema))
            .unwrap_or_else(|e| panic!("样本 {i} Entities 非法: {e}"));
        let ctx = Context::from_json_value(
            serde_json::json!({ "src_vpc": vpc, "src_ip": ip }),
            Some((&schema, &a_uid)),
        )
        .unwrap_or_else(|e| panic!("样本 {i} Context 非法: {e}"));
        let req = Request::new(
            format!("Demo::User::\"{user_id}\"").parse().expect("p UID"),
            a_uid.clone(),
            format!("Demo::Resource::\"{res_id}\"")
                .parse()
                .expect("r UID"),
            ctx,
            Some(&schema),
        )
        .unwrap_or_else(|e| panic!("样本 {i} Request 非法: {e}"));

        let d_orig = auth.is_authorized(&req, &orig_pset, &entities).decision();
        samples.push((req, entities, d_orig));
    }

    // 覆盖性核验：Allow(orig) => Allow(ceiling)。
    let mut allow_count = 0usize;
    let mut deny_count = 0usize;
    for (i, (req, entities, d_orig)) in samples.iter().enumerate() {
        let d_ceil = auth.is_authorized(req, &ceiling_pset, entities).decision();
        match d_orig {
            Decision::Allow => {
                allow_count += 1;
                assert_eq!(
                    d_ceil,
                    Decision::Allow,
                    "样本 {i} 违背覆盖性（原策略 Allow，ceiling Deny）: {req:?}"
                );
            }
            Decision::Deny => deny_count += 1,
        }
    }
    assert!(
        allow_count >= 100,
        "Allow 样本不足（防空转要求 >= 100），实际: {allow_count}/{SAMPLE_COUNT}"
    );
    assert!(
        deny_count >= 100,
        "Deny 样本不足（防空转要求 >= 100），实际: {deny_count}/{SAMPLE_COUNT}"
    );

    // 不可约性采样：每条 VerifiedIrreducible 立方体单独导出 ceiling 至少命中 1 个真实 Allow 样本。
    let mut verified_cubes = 0usize;
    for res in &results {
        for cube in res
            .cubes
            .iter()
            .filter(|c| c.status == CubeStatus::VerifiedIrreducible)
        {
            verified_cubes += 1;
            let (single_src, single_pset) = single_cube_ceiling(res, cube);
            validate_cedar_strict(&schema, &single_pset, &single_src);
            let hits = samples
                .iter()
                .filter(|(_, _, d)| *d == Decision::Allow)
                .filter(|(req, entities, _)| {
                    auth.is_authorized(req, &single_pset, entities).decision() == Decision::Allow
                })
                .count();
            assert!(
                hits >= 1,
                "VerifiedIrreducible 立方体在 {SAMPLE_COUNT} 个样本中未命中任何真实 Allow: {cube:?}\n{single_src}"
            );
        }
    }
    assert!(
        verified_cubes >= 1,
        "组合策略摘要必须包含 VerifiedIrreducible 立方体"
    );
}

// ---------------------------------------------------------------------------
// 12b. 时序嵌套窗口链早停与双出口 ceiling 导出
// ---------------------------------------------------------------------------

#[tokio::test]
async fn nested_temporal_window_chain_early_stop() {
    const SCHEMA_SRC: &str = r#"
    namespace Demo {
        entity Agent;
        entity Acc;
        action "Approve" appliesTo { principal: [Agent], resource: [Acc] };
        action "Transfer" appliesTo { principal: [Agent], resource: [Acc] };
    }
    "#;
    const POLICY_SRC: &str = r#"
    permit(principal, action == Demo::Action::"Transfer", resource)
    when {
        temporal { formerly within 5m Demo::Action::"Approve"::request{} }
        || temporal { formerly within 1h Demo::Action::"Approve"::request{} }
    };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(SCHEMA_SRC, POLICY_SRC, &cfg);
    let (results, trace) = summarize_access_with_trace(
        &bundle,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("嵌套窗口链摘要成功");

    let transfer_res = results
        .iter()
        .find(|r| r.env.action.contains("Transfer"))
        .expect("结果包含 Transfer 环境");
    let transfer_trace = trace
        .envs
        .iter()
        .find(|e| e.env.action.contains("Transfer"))
        .expect("trace 包含 Transfer 环境");

    let wc = transfer_trace
        .dimensions
        .iter()
        .find(|d| d.kind == "window_chain")
        .unwrap_or_else(|| {
            panic!(
                "Transfer 应构造 window_chain 维度: {:?}",
                transfer_trace.dimensions
            )
        });
    assert_eq!(
        wc.nodes.len(),
        3,
        "嵌套窗口链应为深度 2（TOP -> within 3600s -> within 300s，共 3 节点）: {wc:?}"
    );
    let n_3600 = find_node(wc, &["3600s", "within 1h", "3600", "1h"]);
    let n_300 = find_node(wc, &["300s", "within 5m", "300", "5m"]);
    assert_eq!(
        n_3600.parent_id,
        Some(0),
        "within 3600s 父节点必须为 TOP(0)"
    );
    assert_eq!(
        n_300.parent_id,
        Some(n_3600.id),
        "within 300s 直接父节点必须为 within 3600s"
    );
    assert_eq!(wc.nodes[0].children_ids, [n_3600.id]);
    assert_eq!(n_3600.children_ids, [n_300.id]);
    assert!(n_300.children_ids.is_empty());

    // BFS 应在 within 3600s 处即不可约接受，不继续下钻 within 300s。
    assert!(!transfer_res.truncated);
    assert!(transfer_res.global_minimality_certified);
    assert_eq!(
        transfer_res.cubes.len(),
        1,
        "应在 within 3600s 处早停产出单条立方体:\n{transfer_res}"
    );
    let cube = &transfer_res.cubes[0];
    assert_eq!(cube.status, CubeStatus::VerifiedIrreducible);
    assert!(cube.semantically_minimal);
    assert!(has_verified_replay(cube));
    assert!(!cube.temporal_predicates.is_empty());
    assert!(
        cube.temporal_predicates.values().any(|v| {
            v == &n_3600.label
                || v == &n_3600.short_label
                || ((v.contains("3600s") || v.contains("1h"))
                    && !v.contains("300s")
                    && !v.contains("5m"))
        }),
        "接受的立方体时序谓词应停留在 within 3600s: {:?}",
        cube.temporal_predicates
    );
    assert!(
        !transfer_trace.steps.iter().any(|s| {
            s.kind == "bfs_query"
                && s.state.values().any(|v| {
                    v == &n_300.label
                        || v == &n_300.short_label
                        || v.contains("within 300s")
                        || v.contains("within 5m")
                })
        }),
        "BFS 不应下钻查询 within 300s 状态: {:?}",
        transfer_trace.steps
    );

    // export_ceiling 拒绝含时序谓词的立方体；export_static_projection_ceiling 返回合法且覆盖原策略的 Cedar。
    assert!(
        export_ceiling(&results).is_err(),
        "export_ceiling 必须拒绝包含时序谓词的立方体"
    );
    let proj_src = export_static_projection_ceiling(&results)
        .expect("export_static_projection_ceiling 必须成功");
    let proj_pset = PolicySet::from_str(&proj_src)
        .unwrap_or_else(|e| panic!("静态投影 ceiling 不是合法 Cedar PolicySet: {e}\n{proj_src}"));
    let schema = parse_cedar_schema(SCHEMA_SRC);
    validate_cedar_strict(&schema, &proj_pset, &proj_src);

    let proj_bundle = compile_bundle(SCHEMA_SRC, &proj_src, &cfg);
    let implies = check_implies(&bundle, &proj_bundle, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("静态投影 check_implies 执行成功");
    assert!(
        implies.passed,
        "原时序策略必须蕴含静态投影 ceiling:\n{implies}\n{proj_src}"
    );
}

// ---------------------------------------------------------------------------
// 13. R2-07 & R2-04：必填属性 has 局部存储门禁与受限 max_phys_history 门禁
// ---------------------------------------------------------------------------

#[tokio::test]
async fn r2_required_attr_has_partial_store_and_restricted_max_phys_history_gates() {
    // (a) R2-07：Schema 声明必填属性 User.level: Long，策略测试 `!(principal has level)`。
    const R2_07_SCHEMA: &str = r#"
    entity User { level: Long };
    entity Doc;
    action "Read" appliesTo { principal: [User], resource: [Doc], context: {} };
    "#;
    const R2_07_POLICY: &str = r#"
    permit(principal is User, action == Action::"Read", resource is Doc)
    when { !(principal has level) };
    "#;

    let cfg = AnalysisConfig::default();
    let bundle = compile_bundle(R2_07_SCHEMA, R2_07_POLICY, &cfg);

    // 原生 Dogwood 在无实体记录（裸作用域实体 / 空实体存储）下无错误返回 Allow。
    let bare_event = Event::builder_for(&["Action"], "Read", "request")
        .timestamp(1)
        .principal_for("User", "u")
        .resource_for("Doc", "d")
        .build();
    let mut dogwood_az = DogwoodAuthorizer::builder(bundle.lowered().clone())
        .mirror_rule(cfg.mirror.as_mirror_rule())
        .build()
        .expect("原生 Dogwood Authorizer 构建成功");
    let resp = dogwood_az
        .submit(&bare_event)
        .expect("裸作用域 Read 事件应通过事件符合性检查")
        .expect("Read 决策事件必须返回 Response");
    let (native_decision, native_errors) = apply_decision_mode(&resp, cfg.decision_mode);
    assert!(
        native_errors.is_empty(),
        "!(principal has level) 在裸作用域实体上不应产生错误: {native_errors:?}"
    );
    assert_eq!(
        native_decision,
        DecisionKind::Allow,
        "R2-07: 原生 Dogwood 在裸作用域实体（空实体存储）下必须 Allow"
    );

    // SA 摘要在 TypedImageDomain 下证明 UNSAT（0 条立方体），并记录 required_entity_attr_has_tests。
    let results = summarize_access(
        &bundle,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("R2-07 策略摘要成功");
    assert_eq!(results.len(), 1);
    let summary = &results[0];
    assert!(
        summary.cubes.is_empty(),
        "TypedImageDomain 下 !(principal has level) 应为 UNSAT（0 条立方体）: {summary}"
    );
    assert!(
        !summary.required_entity_attr_has_tests.is_empty(),
        "R2-07: 摘要必须记录对 Schema 必填实体属性的 has 存在性检查"
    );

    // 开启 require_partial_store_soundness 时必须拒绝导出。
    let strict_export = export_ceiling_with_options(
        &results,
        None,
        CeilingExportOptions {
            project_temporal: false,
            allow_single_parent_axioms: false,
            require_partial_store_soundness: true,
        },
    );
    assert!(
        strict_export.is_err(),
        "R2-07: require_partial_store_soundness=true 必须拒绝含必填属性 has 检查的摘要: {strict_export:?}"
    );

    // 默认 export_ceiling 成功导出并附带 DOMAIN-NOTE (TypedImageDomain only) 注释。
    let default_ceiling =
        export_ceiling(&results).expect("默认 export_ceiling 应成功导出并附域提示注释");
    assert!(
        default_ceiling.contains("DOMAIN-NOTE (TypedImageDomain only)"),
        "R2-07: 默认导出的 ceiling 必须包含 `DOMAIN-NOTE (TypedImageDomain only)` 注释:\n{default_ceiling}"
    );
    let default_pset = PolicySet::from_str(&default_ceiling)
        .unwrap_or_else(|e| panic!("默认导出 ceiling 解析失败: {e}\n{default_ceiling}"));
    let r2_07_schema = parse_cedar_schema(R2_07_SCHEMA);
    validate_cedar_strict(&r2_07_schema, &default_pset, &default_ceiling);

    // (b) R2-04：下调 max_phys_history = 0 产出的受限 proof_scope 严禁通过全局门禁与红线导出。
    const R2_04_SCHEMA: &str = r#"
    namespace Demo {
        entity Agent;
        entity Acc;
        action "Approve" appliesTo { principal: [Agent], resource: [Acc] };
        action "Transfer" appliesTo { principal: [Agent], resource: [Acc] };
    }
    "#;
    const R2_04_POLICY: &str = r#"
    permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Acc)
    when temporal {
        exists (c: Long). (
            (count_within(1h, Demo::Action::"Approve"::request{})) == c
            && c >= 2
        )
    };
    "#;

    let mut cfg_zero = AnalysisConfig::default();
    cfg_zero.tier2.max_phys_history = 0;
    let temporal_bundle = compile_bundle(R2_04_SCHEMA, R2_04_POLICY, &cfg_zero);
    let restricted_results = summarize_access(
        &temporal_bundle,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &cfg_zero,
    )
    .await
    .expect("max_phys_history=0 摘要执行成功");
    let transfer_res = restricted_results
        .iter()
        .find(|r| r.env.action.contains("Transfer"))
        .expect("结果应包含 Transfer 环境");
    let scope = transfer_res
        .proof_scope
        .as_ref()
        .expect("R2-04: Transfer 摘要必须携带 proof_scope");
    assert_eq!(scope.max_phys_history, Some(0));
    assert!(
        scope.is_phys_history_restricted(),
        "R2-04: max_phys_history=0 必须置 is_phys_history_restricted() == true: {scope:?}"
    );
    assert!(
        !scope.is_unbounded_global_proof(),
        "R2-04: max_phys_history=0 必须置 is_unbounded_global_proof() == false: {scope:?}"
    );
    assert!(
        export_ceiling(&restricted_results).is_err(),
        "R2-04: export_ceiling 必须拒绝 max_phys_history=0 产出的受限摘要"
    );
}
