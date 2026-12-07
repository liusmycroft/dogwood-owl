//! 五维时序分层抽象（CAV 2020 Stratified Abstraction + `cedar-owl` 全量对齐）。
//!
//! 本模块实现：
//! - 静态四族树格（标量等值、IPv4/IPv6 CIDR 前缀树、严格 1-hop 无环单亲层级树、非穷举整数区间树、极性感知单子节点布尔原子树）；
//! - 时序轴树格（多级嵌套 `WindowChain`、极性感知非穷举 `IntegerIntervalTree`、单子节点 `ShannonBranch`，含 α-归一化与 `Arrival` 乱序护栏）；
//! - CAV 2020 Fig. 4 广度优先搜索引擎（`Reduce` 隐式残余、多轴逐点 `Refine`、`is_covered` 出队与入队覆盖剪枝、双轨预言机 `DualOracle`、`SaTraceReport` 追踪、超预算 `BudgetCappedOverApprox` 安全过近似）；
//! - M1 结构极大反链归约与 M2 串行语义冗余消除（含强引理零查询快路径与禁止盲目迁移见证保护）；
//! - 标准 Cedar `permit` 红线策略导出（`CeilingExportOptions`、`export_ceiling`、`export_ceiling_with_options`、`export_ceiling_with_schema`、`export_static_projection_ceiling` 与 `export_static_projection_ceiling_with_schema`）。

mod ceiling;
mod cidr;
mod engine;
mod enhancements;
mod single_parent;
mod static_lattice;
mod temporal_lattice;
mod types;

pub use ceiling::{
    CeilingExportOptions, export_ceiling, export_ceiling_with_options, export_ceiling_with_schema,
    export_static_projection_ceiling, export_static_projection_ceiling_with_schema,
};
pub use engine::{
    DualOracle, m1_keep_maximal_antichain, m2_serial_prune_redundant, m2_serial_prune_with_bundle,
    m2_serial_prune_with_mode, summarize_access, summarize_access_with_trace, summarize_all_tiers,
    summarize_all_tiers_with_trace,
};
pub use enhancements::{
    MinimalityCertificate, MinimalityDeletionGuarantee, MinimalityIrredundancyCert, MinimalityMode,
    ProjectionReport, RefineDecision, ancestor_lift_candidates, build_dim_exclusion_assumptions,
    compute_deepest_coords, compute_dual_mode_cube_exclusivity_term, deepest_node_in_dim,
    project_cond_to_may, select_refine_dims_from_core,
};
pub use types::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, BfsStepTrace, CompiledPredicateTerm,
    CubeStatus, DimPriority, DimensionTrace, EnvLatticeBundle, EnvTrace, LatticeNode,
    LatticeNodeTrace, SaTraceReport, SigmaKind, SummaryCube, TOP_LABEL, TemporalLattice,
    TemporalLatticeKind,
};

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use cedar_policy_symcc::term_factory;
    use dogwood_language::{PolicySchema, ServiceSchema};
    use dogwood_symcc::{
        AnalysisConfig, ClockDiscipline, CompiledDogwoodBundle, CompiledEnvBundle, WitnessStatus,
    };

    use super::engine::{build_env_lattice_bundle, build_summary_cube, cube_conjunction_term};
    use super::*;

    fn build_env_lattices(
        bundle: &CompiledDogwoodBundle,
        env_bundle: &CompiledEnvBundle,
        sigma_kind: SigmaKind,
        max_dims: usize,
        cfg: &AnalysisConfig,
    ) -> Vec<TemporalLattice> {
        let budget = AccessSummaryBudget {
            max_dims,
            ..AccessSummaryBudget::default()
        };
        build_env_lattice_bundle(bundle, env_bundle, sigma_kind, &budget, cfg).dims
    }

    fn fixture_dir(rel: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures")
            .join(rel)
    }

    fn load_fixture_bundle(rel: &str, cfg: &AnalysisConfig) -> CompiledDogwoodBundle {
        let dir = fixture_dir(rel);
        let schema_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读 schema");
        let events_src = fs::read_to_string(dir.join("events.dwschema")).expect("读 events");
        let pol_src = fs::read_to_string(dir.join("policies.dw")).expect("读 policies");
        let policy_schema = PolicySchema::from_cedarschema_str(&schema_src).expect("解析 schema");
        let service_schema = ServiceSchema::builder()
            .event_schema_str(&events_src)
            .build()
            .expect("构建 service schema");
        CompiledDogwoodBundle::from_source(&pol_src, &service_schema, &policy_schema, cfg)
            .expect("编译夹具策略成功")
    }

    #[tokio::test]
    async fn sa_fixture01_zero_may_cond_separation() {
        let cfg = AnalysisConfig::default();
        let bundle = load_fixture_bundle("01_zero_history_cold_start", &cfg);
        let budget = AccessSummaryBudget::default();

        // Sigma_zero：Read 放行，Transfer 因空历史审批叶为假被剪枝。
        let zero = summarize_access(&bundle, SigmaKind::Zero, &budget, &cfg)
            .await
            .expect("Sigma_zero 求解成功");
        let z_read = zero
            .iter()
            .find(|r| r.env.action.contains("Read"))
            .expect("含 Read 环境");
        let z_transfer = zero
            .iter()
            .find(|r| r.env.action.contains("Transfer"))
            .expect("含 Transfer 环境");
        assert_eq!(z_read.cubes.len(), 1);
        assert_eq!(z_read.cubes[0].status, CubeStatus::VerifiedIrreducible);
        assert!(z_read.global_minimality_certified);
        assert!(z_transfer.cubes.is_empty(), "Transfer 在空历史下必须为空");

        // Sigma_may：Transfer 在存在历史下可达。
        let may = summarize_access(&bundle, SigmaKind::May, &budget, &cfg)
            .await
            .expect("Sigma_may 求解成功");
        let m_transfer = may
            .iter()
            .find(|r| r.env.action.contains("Transfer"))
            .expect("含 Transfer 环境");
        assert_eq!(m_transfer.cubes.len(), 1);
        assert!(
            m_transfer.cubes[0]
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay),
            "Sigma_may 的 Transfer 应带原生重放见证"
        );

        // Sigma_cond：Transfer 保留完整五维条件立方体并剪除负分支。
        let cond = summarize_access(&bundle, SigmaKind::Cond, &budget, &cfg)
            .await
            .expect("Sigma_cond 求解成功");
        let c_transfer = cond
            .iter()
            .find(|r| r.env.action.contains("Transfer"))
            .expect("含 Transfer 环境");
        assert_eq!(c_transfer.cubes.len(), 1);
        assert_eq!(c_transfer.cubes[0].status, CubeStatus::VerifiedIrreducible);
        assert!(!c_transfer.cubes[0].temporal_predicates.is_empty());
        assert!(c_transfer.global_minimality_certified);
    }

    #[tokio::test]
    async fn sa_decision_2a_budget_capped_over_approx_zero_fn() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { level: Long } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.level >= 10 };
            permit(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource)
            when { context.input.level < 5 };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");

        // 预算极小（max_queries = 1）：必须不报错，置 truncated = true，保留 budget-capped-over-approx。
        let tight_budget = AccessSummaryBudget {
            max_dims: 8,
            max_queries: 1,
            ..AccessSummaryBudget::default()
        };
        let res = summarize_access(&bundle, SigmaKind::Cond, &tight_budget, &cfg)
            .await
            .expect("超预算严禁返回错误");
        assert_eq!(res.len(), 1);
        let summary = &res[0];
        assert!(summary.truncated, "触顶必须置 truncated = true");
        assert!(!summary.global_minimality_certified);
        assert!(
            !summary.cubes.is_empty(),
            "预算封顶必须保留未拆细立方体实现零漏报"
        );
        assert!(
            summary
                .cubes
                .iter()
                .all(|c| c.status == CubeStatus::BudgetCappedOverApprox)
        );
        let json = serde_json::to_string(summary).expect("JSON 序列化成功");
        assert!(
            json.contains("\"budget-capped-over-approx\""),
            "CubeStatus::BudgetCappedOverApprox 必须序列化为 budget-capped-over-approx: {json}"
        );
    }

    #[tokio::test]
    async fn sa_m1_antichain_folding_and_m2_serial_pruning_preserves_coverage() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { tag: String } }
                };
            }
        "#;
        // 仅允许 principal == alice && tag == "a"：
        // 立方体 c1 = (principal == alice, TOP) 与 c2 = (TOP, tag == "a") 构成结构反链，
        // 但允许交集完全重合；串行 M2 删去 c1 后必须保留 c2（若并行批量删减会错删二者丢失覆盖性）。
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.tag == "a" };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");
        let env_bundle = &bundle.envs()[0];
        let dims = build_env_lattices(&bundle, env_bundle, SigmaKind::Cond, 8, &cfg);
        assert_eq!(dims.len(), 2, "应提取 principal 与 context.input.tag 两维");

        let env_sum = env_bundle.env_summary().clone();
        // M1 测试：构造重复坐标 + 被覆盖子立方体，验证仅保留结构极大元。
        let c1 = build_summary_cube(&dims, &env_sum, &[1, 0], CubeStatus::May, vec![], None);
        let c2 = build_summary_cube(&dims, &env_sum, &[0, 1], CubeStatus::May, vec![], None);
        let c_sub = build_summary_cube(&dims, &env_sum, &[1, 1], CubeStatus::May, vec![], None);
        let antichain = m1_keep_maximal_antichain(
            &dims,
            vec![(vec![1, 0], c1), (vec![0, 1], c2), (vec![1, 1], c_sub)],
        );
        assert_eq!(
            antichain.len(),
            2,
            "M1 应吸收 [1,1] 并保留极大反链 [1,0] 与 [0,1]"
        );

        // M2 串行测试：语义重合的 [1,0] 与 [0,1] 只能删去其一，必须保留另一条以确保覆盖性。
        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let (pruned, certified) = m2_serial_prune_redundant(&oracle, env_bundle, &dims, antichain)
            .await
            .expect("串行 M2 执行成功");
        assert_eq!(
            pruned.len(),
            1,
            "串行 M2 删去冗余立方体后必须保留 1 条以保持覆盖"
        );
        assert!(certified, "剩余唯一立方体具备真实独占见证，全局极小性成立");
    }

    #[test]
    fn sa_temporal_interval_tree_window_chain_and_arrival_guardrail() {
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Acc;
                action "Approve" appliesTo { principal: [Agent], resource: [Acc] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Acc] };
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Demo::Action::"Transfer", resource)
            when {
                temporal { formerly within 5m Demo::Action::"Approve"::request{} }
                || temporal { formerly within 1h Demo::Action::"Approve"::request{} }
            };
            forbid(principal, action == Demo::Action::"Transfer", resource)
            when {
                temporal {
                    exists (n: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Demo::Action::"Transfer"::request{} && tp(t))
                        )) == n && n >= 100
                    )
                }
                || temporal {
                    exists (n: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Demo::Action::"Transfer"::request{} && tp(t))
                        )) == n && n >= 500
                    )
                }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let cfg = AnalysisConfig::default();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("含 Transfer 环境");
        let dims = build_env_lattices(&bundle, transfer_env, SigmaKind::Cond, 8, &cfg);

        // 真多级嵌套 WindowChain：TOP(0) -> within 3600s(1) -> within 300s(2)，深度为 2。
        let win_dim = dims
            .iter()
            .find(|d| d.kind == TemporalLatticeKind::WindowChain)
            .expect("同体双窗 formerly 应构造嵌套 WindowChain");
        assert_eq!(
            win_dim.nodes.len(),
            3,
            "正极性双窗 WindowChain 应包含 TOP -> within 3600s -> within 300s 共 3 节点"
        );
        assert_eq!(win_dim.nodes[0].children, vec![1]);
        assert_eq!(win_dim.nodes[1].parent, Some(0));
        assert_eq!(win_dim.nodes[1].children, vec![2]);
        assert_eq!(win_dim.nodes[2].parent, Some(1));
        assert!(win_dim.nodes[2].children.is_empty());
        assert!(win_dim.refines(2, 1));
        assert!(win_dim.refines(1, 0));

        // 极性感知非穷举 IntegerIntervalTree：forbid(>=100 || >=500) 保留 `< 100` 与 `[100, 500)`，`>= 500` 留作 TOP 隐式残余。
        let agg_dim = dims
            .iter()
            .find(|d| d.kind == TemporalLatticeKind::IntegerIntervalTree)
            .expect("同体同窗双阈值 count 应构造 IntegerIntervalTree");
        assert_eq!(
            agg_dim.nodes.len(),
            3,
            "负极性双阈值 count 应省略被禁止的 `>= 500` 留作隐式残余，含 TOP 共 3 节点"
        );
        assert!(agg_dim.nodes.iter().any(|n| n.label == "< 100"));
        assert!(agg_dim.nodes.iter().any(|n| n.label == "[100, 500)"));

        // Arrival 乱序模式下 relativized previous 严禁按窗长串链为 WindowChain。
        let prev_pol = r#"
            permit(principal, action == Demo::Action::"Transfer", resource)
            when {
                temporal { previous within 5s Demo::Action::"Approve"::request{} }
                || temporal { previous within 10s Demo::Action::"Approve"::request{} }
            };
        "#;
        let arr_cfg = AnalysisConfig {
            clock: ClockDiscipline::Arrival,
            ..AnalysisConfig::default()
        };
        let arr_bundle =
            CompiledDogwoodBundle::from_source(prev_pol, &ss, &ps, &arr_cfg).expect("编译成功");
        let arr_env = arr_bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("含 Transfer 环境");
        let arr_dims = build_env_lattices(&arr_bundle, arr_env, SigmaKind::Cond, 8, &arr_cfg);
        assert!(
            arr_dims
                .iter()
                .all(|d| d.kind != TemporalLatticeKind::WindowChain),
            "Arrival 乱序模式相对化 previous 禁止默认串链为 WindowChain"
        );
    }

    #[tokio::test]
    async fn regression_c1_m2_no_blind_witness_migration_forging_minimality() {
        // `!(Read) since Approve` 现已可由 F_mem0 / ClockMonitor 精确判定，此处显式关闭两项
        // Tier-2 路由以专门验证 Tier-3 有界 Unknown 下的禁止盲目见证迁移护栏。
        let mut cfg = AnalysisConfig::default();
        cfg.tier2.mem0_complete_k_cap = 0;
        cfg.tier2.enable_clock_monitor = false;
        let schema_src = r#"
            namespace Demo {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { tag: String } }
                };
            }
        "#;
        // 规则 1 仅放行 alice && tag=="a"；规则 2 含 Tier-3 since 永假条件（Observe-Before-Decide 使当前步为 Read）。
        // 构造反链 [c0=(alice,TOP), c1=(bob,"b"), c2=(TOP,"a")]：c0 被 c2 覆盖且持 alice 的已重放见证；
        // M2 删去 c0 后严禁将其见证盲目迁入与 c2 互斥的空立方体 c1，避免 c1 逃逸或伪造全局极小性证书。
        let pol_src = r#"
            permit(principal == Demo::Agent::"alice", action == Demo::Action::"Read", resource)
            when { context.input.tag == "a" };
            permit(principal == Demo::Agent::"bob", action == Demo::Action::"Read", resource)
            when {
                context.input.tag == "b"
                && temporal {
                    !(Demo::Action::"Read"::request{}) since within 10s Demo::Action::"Approve"::request{}
                }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");
        let read_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Read"))
            .expect("含 Read 环境");
        let dims = build_env_lattices(&bundle, read_env, SigmaKind::May, 8, &cfg);
        let p_dim = dims
            .iter()
            .position(|d| d.family == AxisFamily::Principal)
            .expect("含 principal 维");
        let c_dim = dims
            .iter()
            .position(|d| d.family == AxisFamily::Context)
            .expect("含 tag 维");
        let alice_node = dims[p_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("alice"))
            .expect("含 alice 节点")
            .id;
        let bob_node = dims[p_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("bob"))
            .expect("含 bob 节点")
            .id;
        let tag_a = dims[c_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("\"a\""))
            .expect("含 tag=a 节点")
            .id;
        let tag_b = dims[c_dim]
            .nodes
            .iter()
            .find(|n| n.label.contains("\"b\""))
            .expect("含 tag=b 节点")
            .id;

        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::May);
        let env_sum = read_env.env_summary();
        let mut c0_coords = vec![0usize; dims.len()];
        c0_coords[p_dim] = alice_node;
        let mut c1_coords = vec![0usize; dims.len()];
        c1_coords[p_dim] = bob_node;
        c1_coords[c_dim] = tag_b;
        let mut c2_coords = vec![0usize; dims.len()];
        c2_coords[c_dim] = tag_a;

        let allow_c0 = term_factory::and(
            read_env.decision_term(cfg.decision_mode).clone(),
            cube_conjunction_term(&dims, &c0_coords),
        );
        let w0 = oracle
            .under_sat_replayed(env_sum, &allow_c0)
            .await
            .expect("求见证成功")
            .expect("c0 具备真实重放见证");
        assert_eq!(w0.status, WitnessStatus::VerifiedReplay);

        let c0 = build_summary_cube(&dims, env_sum, &c0_coords, CubeStatus::May, vec![w0], None);
        let c1 = build_summary_cube(&dims, env_sum, &c1_coords, CubeStatus::May, vec![], None);
        let c2 = build_summary_cube(&dims, env_sum, &c2_coords, CubeStatus::May, vec![], None);

        let (pruned, certified) = m2_serial_prune_redundant(
            &oracle,
            read_env,
            &dims,
            vec![(c0_coords, c0), (c1_coords, c1), (c2_coords, c2)],
        )
        .await
        .expect("M2 执行成功");

        assert!(
            !certified,
            "未证空的 Tier-3 立方体 c1 不可签发全局极小性证书"
        );
        let c1_after = pruned
            .iter()
            .find(|c| c.static_predicates.values().any(|v| v.contains("bob")))
            .expect("Tier-3 保守保留 c1");
        assert!(
            !c1_after.semantically_minimal,
            "c1 不应因错误迁移见证而短路置 semantically_minimal = true"
        );
        assert!(
            c1_after.witnesses.is_empty(),
            "严禁向不匹配的 c1 迁移 c0 的 alice 见证"
        );
    }

    #[tokio::test]
    async fn regression_m1_alpha_norm_binders_and_explicit_m2_env() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Demo {
                entity AgentA;
                entity AgentB;
                entity Doc;
                action "Read" appliesTo {
                    principal: [AgentA, AgentB],
                    resource: [Doc]
                };
            }
        "#;
        // 两条规则使用不同局部绑定变量名 (t1,n1) vs (t2,n2)：α-归一化须合并为单一非穷举 IntegerIntervalTree。
        let pol_src = r#"
            permit(principal is Demo::AgentA, action == Demo::Action::"Read", resource)
            when temporal {
                exists (n1: Long). (
                    (count for (t1: Timepoint). where (
                        formerly within 1h (Demo::Action::"Read"::request{} && tp(t1))
                    )) == n1 && n1 >= 10
                )
            };
            forbid(principal is Demo::AgentA, action == Demo::Action::"Read", resource)
            when temporal {
                exists (n2: Long). (
                    (count for (t2: Timepoint). where (
                        formerly within 1h (Demo::Action::"Read"::request{} && tp(t2))
                    )) == n2 && n2 >= 50
                )
            };
            permit(principal == Demo::AgentB::"b1", action == Demo::Action::"Read", resource);
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("解析 schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("编译成功");

        let env_a = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().principal.contains("AgentA"))
            .expect("含 AgentA 环境");
        let dims_a = build_env_lattices(&bundle, env_a, SigmaKind::Cond, 8, &cfg);
        let interval_dims: Vec<&TemporalLattice> = dims_a
            .iter()
            .filter(|d| d.kind == TemporalLatticeKind::IntegerIntervalTree)
            .collect();
        assert_eq!(
            interval_dims.len(),
            1,
            "不同局部绑定变量名 t1/t2 的同体聚合须经 α-归一化合并为单一 IntegerIntervalTree"
        );
        assert_eq!(
            interval_dims[0].nodes.len(),
            3,
            "合并后的双阈值区间树保留 2 个显式区间并留 1 个隐式残余（含 TOP 共 3 节点）"
        );

        // 同动作多主体类型场景：显式向 M2 传入 AgentB 环境，验证不串用 AgentA 环境。
        let env_b = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().principal.contains("AgentB"))
            .expect("含 AgentB 环境");
        let dims_b = build_env_lattices(&bundle, env_b, SigmaKind::Cond, 8, &cfg);
        let oracle = DualOracle::with_sigma_kind(&bundle, &cfg, SigmaKind::Cond);
        let top_cube = build_summary_cube(
            &dims_b,
            env_b.env_summary(),
            &vec![0usize; dims_b.len()],
            CubeStatus::May,
            vec![],
            None,
        );
        let (pruned, certified) = m2_serial_prune_redundant(
            &oracle,
            env_b,
            &dims_b,
            vec![(vec![0usize; dims_b.len()], top_cube)],
        )
        .await
        .expect("显式 env_bundle M2 执行成功");
        assert_eq!(pruned.len(), 1);
        assert!(certified);
        assert!(
            pruned[0].witnesses[0]
                .events
                .last()
                .and_then(|e| e.principal.as_deref())
                .is_some_and(|p| p.contains("AgentB::\"b1\"")),
            "显式传入 AgentB 环境必须产出 AgentB::\"b1\" 见证"
        );
    }
}
