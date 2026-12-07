# dogwood-owl 时序逻辑策略分析器工作日志

记录日期：2026-12-06
记录范围：项目基线、SA 算法实现阶段、教授委员会两轮交叉审阅、Wave 1 并行 Worker 分派。

## 1. 项目基线与环境事实

| 项目 | 记录 |
| --- | --- |
| 目标仓库 | [dogwood-owl](file:///home/lius/Desktop/code/agent-safety/dogwood-owl)，基线提交 `957834d` |
| 目标仓库远端状态 | `master` 与 `origin/master` 均指向 `957834d`；当前工作区含 SA 阶段未提交改动 |
| 参考仓库 | [cedar-owl](file:///home/lius/Desktop/code/agent-safety/cedar-owl)，提交 `42d2aaa`，工作区无改动 |
| 本地依赖仓库 | [dogwood](file:///home/lius/Desktop/code/agent-safety/dogwood)，官方 `dogwood-policy/dogwood` v1.2.0 提交 `c7124710`，工作区无改动 |
| 本地求解器 | `cvc5 1.4.2`，路径 `/home/lius/.local/bin/cvc5` |
| Rust 工具链 | `rustc 1.98.0`，`cargo 1.98.0` |

## 2. 已完成阶段：SA 算法全量实现

### 2.1 代码产物

旧单文件 `crates/dogwood-owl/src/sa.rs` 已删除，替换为模块化目录 `crates/dogwood-owl/src/sa/`，并新增集成测试 `crates/dogwood-owl/tests/sa_stratified_abstraction.rs`。

| 文件 | 行数 |
| --- | ---: |
| `crates/dogwood-owl/src/sa/types.rs` | 473 |
| `crates/dogwood-owl/src/sa/cidr.rs` | 230 |
| `crates/dogwood-owl/src/sa/single_parent.rs` | 392 |
| `crates/dogwood-owl/src/sa/static_lattice.rs` | 1,881 |
| `crates/dogwood-owl/src/sa/temporal_lattice.rs` | 1,006 |
| `crates/dogwood-owl/src/sa/engine.rs` | 1,515 |
| `crates/dogwood-owl/src/sa/ceiling.rs` | 108 |
| `crates/dogwood-owl/src/sa/mod.rs` | 561 |
| `crates/dogwood-owl/tests/sa_stratified_abstraction.rs` | 2,169 |
| 合计 | 8,335 |

同步更新的文件：

- `crates/dogwood-owl/src/lib.rs`
- `crates/dogwood-owl/src/cli.rs`：新增 `--export-ceiling`、`--export-static-ceiling`、`--single-parent`、`--focus-dim`、`--trace`
- `crates/dogwood-owl/tests/phase5_differential_fuzz.rs`

### 2.2 关键发现记录

1. `optional_has_and_tag_strict_guards` 用例暴露 `crates/dogwood-symcc/src/witness.rs` 未展开 `cvc5 1.4.2` `get-value` 返回中的 SMT-LIB2 `let` 共享绑定，包括列表头位置绑定如 `(_let_1 "fin")`。该文件已补全 `expand_let_sexpr`，节点上限为 65,536，并加入回归单测。
2. Worker 4 记录 `DecodedCedarState` 尚未解码 Cedar v4 实体 `tags` 字段；`crates/dogwood-owl/src/sa/static_lattice.rs` 已包含 `hasTag`/`getTag` 守卫逻辑。

### 2.3 验证记录

| 命令 | 结果 |
| --- | --- |
| `cargo clippy --workspace --all-targets --locked -- -D warnings` | 零告警通过 |
| `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked` | 101 项通过，0 项失败，2 项忽略 |

测试分组记录：

| 测试目标 | 通过数 |
| --- | ---: |
| `dogwood-owl` lib | 24 |
| `phase4_e2e_and_properties` | 13 |
| `phase5_benchmarks` | 1 |
| `phase5_differential_fuzz` | 5 |
| `sa_stratified_abstraction` | 13 |
| `dogwood-symcc` lib | 30 |
| `integration_and_diff` | 15 |

## 3. 已完成阶段：教授委员会两轮交叉审阅关键记录

### 3.1 原稿

| 轮次 | 原稿 |
| --- | --- |
| 第一轮 | [professor_r1.md](file:///home/lius/.gemini/antigravity-cli/brain/be540beb-1f31-450f-a6af-cb1f69f55613/scratch/professor_r1.md) |
| 第一轮 | [assoc_prof_r1.md](file:///home/lius/.gemini/antigravity-cli/brain/be540beb-1f31-450f-a6af-cb1f69f55613/scratch/assoc_prof_r1.md) |
| 第二轮 | [professor_r2.md](file:///home/lius/.gemini/antigravity-cli/brain/be540beb-1f31-450f-a6af-cb1f69f55613/scratch/professor_r2.md) |
| 第二轮 | [assoc_prof_r2.md](file:///home/lius/.gemini/antigravity-cli/brain/be540beb-1f31-450f-a6af-cb1f69f55613/scratch/assoc_prof_r2.md) |

### 3.2 六项核心反例与条目

1. **P0 `shrink_delta_from_literals` 槽数与幅值**：原稿记录 61/51 幂次反例，即实际需要 61 个代表槽、当前公式只提供 50 槽；另记录 `i64::MIN` 的幅值为 `2^63`。
2. **`ProofScope` 证书缺口**：记录查询域直接写入证书、物理历史长度上限未记录、部署日程未记录三项缺口。
3. **AWS Greenlight 结果与公开边界**：记录官方六态结果为 `Verified`、`Verified, assuming`、`Verified, not replayed`、`Holds only for these spellings`、`Not verified`、`Inconclusive`；公开资料未识别具体求解器、时钟表示、完整可判定语法、完备迹长界与 CEGAR 实现。副教授二轮记录撤回“有界轨迹验证属于官方公开披露”的表述，并将其归入外部推断。
4. **核制导 `Refine` 与 M2/`Sigma_may`**：记录核制导 `Refine`、零元素核与核解析失败的区分、M2 双模式，以及 `Sigma_may` 投影。
5. **`F_mem0` 历史界与 `LiveUpdate` 偏移**：记录 `K_history <= m`；记录 24 个 DAG 节点需要 72 个历史点的反例；记录 `LiveUpdate` 的 `switch_at` 偏移。
6. **时钟、聚合、后端与 Provider 条目**：
   - 记录单时钟监视器与 `((Y_1 ⊤) S_H A) ∧ ¬F_{H-1} A` 在 86,401 个事件下的下界，以及 `T_accel` 端点守卫。
   - 记录凸箱 `s_C + 1` 与三签名反例、BAPA 值池、`b`-LRU、Parikh 像。
   - 记录增量 SMT 会话与纯 Rhai 静态编译。

## 4. Wave 1 并行 Worker 分派登记表

| Worker | agentId | 任务标识 | 目标文件（Wave 1 完工登记行数） | 登记状态 |
| --- | --- | --- | --- | --- |
| Worker A | `cbbd040c-f2f0-41e8-84d1-8bbedd62de1a` | `[Worker A] P0 Bounds, ProofScope & Mem0 Classifier` | `crates/dogwood-symcc/src/classifier.rs`（3,278） | 已完工（通过 `rustfmt --edition 2024 --check`） |
| Worker B | `33f47478-435c-4190-b1cd-1424910876b7` | `[Worker B] 24h Clock Monitor, DBM Zones & T_accel` | `crates/dogwood-symcc/src/encoder/clock_monitor.rs`（6,145） | 已完工（通过 `rustfmt --edition 2024 --check`） |
| Worker C | `61eee394-8717-44ee-b32b-a933749f0c10` | `[Worker C] BAPA Distinct, Rhai Compiler & Parikh` | `crates/dogwood-symcc/src/encoder/bapa_distinct.rs`（3,175）、`crates/dogwood-symcc/src/encoder/rhai_compiler.rs`（2,898）、`crates/dogwood-symcc/src/encoder/parikh.rs`（843） | 已完工（通过 `rustfmt --edition 2024 --check`） |
| Worker D | `bf739b00-f928-45e0-b578-9436fb5e8e23` | `[Worker D] Incremental Session, Cores & SA Upgrades` | `crates/dogwood-symcc/src/session.rs`（1,524）、`crates/dogwood-owl/src/sa/enhancements.rs`（969） | 已完工（通过 `rustfmt --edition 2024 --check`） |

登记：四名 Worker 均已完工并通过 `rustfmt --edition 2024 --check`；Wave 1 新增代码总计 18,832 行。目标文件均已出现在工作区。上表为 Wave 1 完工登记快照，2026-12-07 当前实际行数见 5.3。

## 5. Wave 1 / Wave 2 交付与接入记录

### 5.1 Wave 1 交付清单与核心导出条目（完工登记）

登记时点：Wave 1 完工。以下行号与行数为当时记录；当前实际行数见 5.3。

#### Worker A：`crates/dogwood-symcc/src/classifier.rs`（3,278 行）

- 常量：`I64_MIN_ABS_U64`（L40）、`MAX_CONVEX_BOX_Q_CELL`（L46）、`MAX_EXISTS_COUNT_TIGHTEN_FEATURES`（L50）、`DEFAULT_MEM0_COMPLETE_K_CAP`（L53）。
- 枚举：`BoundCertificate`（L63）、`Mem0RejectReason`（L2045）、`GreenlightVerdict`（L2499）。
- 结构体：`QueryContributionSpec`（L129）、`SoundFlatBound`（L152）、`SumFieldKey`（L167）、`ConvexBoxAnalysis`（L204）、`LeafPolarity`（L1695）、`Mem0Classification`（L2020）。
- 函数：`compute_integer_cone_j`（L239）、`derive_proven_sum_field_bounds`（L267）、`derive_proven_sum_field_bounds_with_universe`（L275）、`compute_sound_flat_bound`（L1423）、`build_sound_slot_schedule`（L1663）、`scan_bundle_leaf_polarities`（L1761）、`scan_comparison_leaf_polarities`（L1785）、`all_leaves_bipolar`（L1811）、`mem0_condition_cost`（L2090）、`mem0_ast_occurrence_count`（L2101）、`classify_mem0_single`（L2408）、`classify_mem0_pair`（L2445）、`effective_symbolic_domain`（L2487）、`domain_was_narrowed`（L2492）、`detect_policy_spelling_sensitivity`（L2538）、`map_to_greenlight_verdict`（L2587）。

#### Worker B：`crates/dogwood-symcc/src/encoder/clock_monitor.rs`（6,145 行）

- 常量：`MAX_NESTED_THRESHOLD_B`（L27）、`MAX_COMPILED_ALPHABET`（L30）。
- 枚举：`ClockMonitorReject`（L42）、`ThresholdOp`（L108）、`ClockRole`（L186）、`MonitorNode`（L223）、`ScalarLiteral`（L1040）、`FixedParamRef`（L1050）、`CompiledFieldMatcher`（L1057）、`CompiledAtomDesc`（L1065）、`Bound`（L2831）、`LruKeyChoice`（L3339）、`TraceEdge`（L3397）、`ExpandedPath`（L3444）、`TargetEvalMode`（L3469）、`MonitorSearchResult`（L3490）。
- 结构体：`ClockMeta`（L196）、`LruRegisterMeta`（L208）、`MonitorLetter`（L281）、`MonitorStats`（L343）、`ClockMonitorProgram`（L356）、`ClockMonitorBuilder`（L628）、`CompiledWeightDesc`（L1079）、`CompiledClockMonitor`（L1088）、`IntDbm`（L2866）、`LruStepAction`（L3350）、`LruControlState`（L3363）、`MonitorControlState`（L3374）、`ResolvedPathSegment`（L3424）、`ConcreteTimedStep`（L3435）、`MonitorSearchConfig`（L3451）。
- 函数：`has_foreign_key_background`（L1101）、`compile_conditions_to_monitor`（L1143）、`compile_conditions_to_monitor_with_partition_keys`（L1164）、`is_valid_delay_set_convex`（L3269）、`frobenius_contiguous_threshold`（L3295）、`check_monitor_target`（L4493）、`check_monitor_reachability`（L4511）、`verify_zone_invariant`（L4979）、`expand_witness_path`（L5059）、`eval_monitor_on_concrete_trace`（L5198）、`eval_monitor_on_concrete_trace_with_alphabet`（L5206）。

#### Worker C：BAPA、Rhai 与 Parikh

`crates/dogwood-symcc/src/encoder/bapa_distinct.rs`（3,175 行）

- 常量：`MAX_BAPA_BASIC_CLASSES`（L44）、`ANON_KEY_PREFIX`（L47）。
- 枚举：`BapaKeySort`（L54）、`BapaNamedKey`（L63）、`BapaConstTerm`（L73）、`BapaArithOp`（L94）、`BapaNonKeyAtom`（L112）、`BapaMaterializedResult`（L217）。
- 结构体：`BapaBasicClass`（L122）、`BapaDistinctPlan`（L136）、`BapaVennPoolVars`（L154）、`BapaNamedKeyVars`（L167）、`BapaEncodedMeta`（L182）、`BapaAbstractEvent`（L207）。
- 函数：`analyze_bapa_distinct_leaves`（L265）、`encode_bapa_distinct`（L1491）、`materialize_bapa_events`（L2923）。

`crates/dogwood-symcc/src/encoder/rhai_compiler.rs`（2,898 行）

- 常量：`RHAI_SMT_COMPILER_VERSION`（L26）、`RHAI_RUNTIME_VERSION`（L29）、`RHAI_MAX_OPERATIONS`（L32）、`RHAI_MAX_CALL_LEVELS`（L35）、`MAX_COMPILED_EXPR_NODES`（L39）。
- 枚举：`RhaiTy`（L46）、`RhaiCompileOutcome`（L161）、`RhaiUnOp`（L178）、`RhaiBinOp`（L185）、`RhaiStrMethod`（L203）、`RhaiExpr`（L212）、`RhaiSmtArg`（L1895）、`RhaiConcreteVal`（L2543）、`PointwiseResult`（L2767）。
- 结构体：`CompiledRhaiFn`（L168）、`CompiledRhaiSmt`（L1906）、`PointwiseObservation`（L2776）、`PointwiseProviderCache`（L2784）。
- 函数：`param_type_to_rhai_ty`（L84）、`compute_script_identity`（L104）、`compile_rhai_fn`（L352）、`try_compile_provider_field`（L376）、`emit_rhai_fn_smt`（L1923）、`eval_rhai_ir_concrete`（L2552）。

`crates/dogwood-symcc/src/encoder/parikh.rs`（843 行）

- 枚举：`ParikhTrailResult`（L79）。
- 结构体：`ParikhEdge`（L30）、`ParikhAutomaton`（L54）、`ParikhEncodedMeta`（L66）。
- 函数：`encode_parikh_image`（L95）、`stratify_by_buckets`（L503）、`reconstruct_eulerian_trail`（L588）、`compute_trail_weights`（L799）。

#### Worker D：增量会话与 SA 增强

`crates/dogwood-symcc/src/session.rs`（1,524 行）

- 枚举：`UnsatCoreStatus`（L100）、`CoreValidity`（L337）、`IncrementalCheckResult`（L538）。
- 结构体：`CoreScopeKey`（L230）、`LearnedCore`（L362）、`ScopedCoreCache`（L384）、`SessionMetrics`（L527）、`EnvIncrementalSession`（L819）、`PlatformContractConfig`（L1186）、`StepPlatformVars`（L1216）。
- 函数：`parse_unsat_assumptions_strict`（L115）、`compute_fingerprint`（L503）、`emit_platform_contract_axioms`（L1243）。

`crates/dogwood-owl/src/sa/enhancements.rs`（969 行）

- 枚举：`MinimalityMode`（L33）、`MinimalityDeletionGuarantee`（L46）、`MinimalityIrredundancyCert`（L58）、`RefineDecision`（L126）。
- 结构体：`MinimalityCertificate`（L75）、`ProjectionReport`（L220）。
- 函数：`build_dim_exclusion_assumptions`（L140）、`select_refine_dims_from_core`（L178）、`project_cond_to_may`（L236）、`deepest_node_in_dim`（L508）、`compute_deepest_coords`（L526）、`ancestor_lift_candidates`（L538）、`compute_dual_mode_cube_exclusivity_term`（L573）。

### 5.2 Wave 2 主路径接入

接入状态记录：Wave 2 主路径接入完成。全量验证结果见第 6 节。

#### 5.2.1 Coordinator 接入

Coordinator 更新以下文件：

- `crates/dogwood-symcc/src/config.rs`
- `crates/dogwood-symcc/src/solver.rs`
- `crates/dogwood-symcc/src/tier.rs`
- `crates/dogwood-symcc/src/lib.rs`

记录条目：

- 新增 `Tier2Config` 开关：新引擎默认开启；保留 `shrink_delta_from_literals` 配置项，但默认禁用其对 `delta` 的缩窄。
- `ProxyCheckResult::Unsat` 新增 `core_status: UnsatCoreStatus`。
- 更新 `DecidableFragment`、`TierCertificate`、`ProofScope`，记录字段 `domain = TypedImageDomain`、`requested_domain`、`max_phys_history`、`schedule`、`bound_certificate`。
- 接入 4 级分类路由。

#### 5.2.2 Worker E：时序层级接入 dogwood-symcc

Worker E：agentId `170937ea-e418-4436-bc59-e914d2a4f1cd`，任务标识 `[Worker E] Wire Temporal Tiers into dogwood-symcc`。

更新文件：

- `crates/dogwood-symcc/src/encoder/mod.rs`
- `crates/dogwood-symcc/src/witness.rs`
- `crates/dogwood-symcc/src/verifier.rs`
- `crates/dogwood-symcc/src/queries.rs`
- `crates/dogwood-symcc/src/lib.rs`

接入条目：纯 Rhai 静态编译（`ExactKnown`）、`PointwiseProviderCache` CEGAR 循环、BAPA 与时钟监视器物化、`EnvIncrementalSession` CEGAR 循环、`solve_env_custom_query_with_core`、Tier-3 `PlatformContractConfig`、`queries.rs` 联合 `compute_extended_flat_schedule`。

#### 5.2.3 Worker F：owl 主路径接入

Worker F：agentId `cb9e928c-68f1-4e13-b967-dec7158a2b5f`，任务标识 `[Worker F] Wire Core-Refine, Dual-M2 & CLI in owl`。

更新文件：

- `crates/dogwood-owl/src/sa/types.rs`
- `crates/dogwood-owl/src/sa/engine.rs`
- `crates/dogwood-owl/src/sa/mod.rs`
- `crates/dogwood-owl/src/lib.rs`
- `crates/dogwood-owl/src/report.rs`
- `crates/dogwood-owl/src/cli.rs`

接入条目：核制导 `Refine`；`m2_serial_prune_with_mode`（默认 `Domain` 模式，不把 `Deny` 见证写入 `SummaryCube::witnesses`）；`summarize_all_tiers` 零查询 `Sigma_may` 投影；`GreenlightVerdict` 辅助函数；CLI 参数 `--minimality-mode`、`--no-core-refine`、`--no-may-projection`、`--platform-contract`。

#### 5.2.4 Worker G：对抗验收测试

Worker G：agentId `b66fe5bb-da61-4de4-87e1-908cf8abe703`，任务标识 `[Worker G] Temporal Adversarial Acceptance Tests`。

新增 `crates/dogwood-owl/tests/temporal_analyzer_acceptance.rs`：当前 3,655 行，10 项 `#[tokio::test]`，0 项 `#[ignore]`。

#### 5.2.5 Parikh 模块接入状态

`crates/dogwood-symcc/src/encoder/parikh.rs`（843 行）当前已导出为公共模块，并由 `temporal_analyzer_acceptance.rs` 第 7 项测试覆盖；尚未接入 `tier.rs`/`verifier.rs` 自动 AST 路由。

### 5.3 Wave 2 时点新增文件行数与仓库状态

2026-12-07 Wave 2 接入时点实际行数；Wave 3 后最终行数见 8.3。

| 文件 | 行数 |
| --- | ---: |
| `crates/dogwood-symcc/src/classifier.rs` | 3,320 |
| `crates/dogwood-symcc/src/encoder/clock_monitor.rs` | 6,156 |
| `crates/dogwood-symcc/src/encoder/bapa_distinct.rs` | 3,184 |
| `crates/dogwood-symcc/src/encoder/rhai_compiler.rs` | 2,898 |
| `crates/dogwood-symcc/src/encoder/parikh.rs` | 843 |
| `crates/dogwood-symcc/src/session.rs` | 1,524 |
| `crates/dogwood-owl/src/sa/enhancements.rs` | 978 |
| `crates/dogwood-owl/tests/temporal_analyzer_acceptance.rs` | 3,655 |
| 合计 | 22,558 |

SA 目录与 `crates/dogwood-owl/tests/sa_stratified_abstraction.rs` 合计 9,865 行（含 `enhancements.rs` 978 行；其中 SA 目录 7,695 行，`sa_stratified_abstraction.rs` 2,170 行）。

仓库状态：`Cargo.toml`、`Cargo.lock`、`../cedar-owl`、`../dogwood` 均无改动。

### 5.4 后续计划登记

登记时间：2026-12-06 23:53。
状态：已创建（ID `60820b57`）。创建详情见 8.4。

计划内容：在本轮 Worker 与 Reviewer 循环全部完成后，利用 Paseo 计划功能在 3 小时后自动调度 Professor Agent 审阅当前算法实现的正确性与性能优化点，并按审阅结果并行分派多个 Worker Agent 完成对应改动与验证。

## 6. 对抗验收测试与全量验证记录

### 6.1 联调阶段发现并记录的改动条目

1. `crates/dogwood-symcc/src/tier.rs` 及 5 个调用文件（`classifier.rs`、`encoder/tier01.rs`、`encoder/tier2.rs`、`encoder/bapa_distinct.rs`、`encoder/clock_monitor.rs`）：扩展 `match_let_bind` 展平 Dogwood 右延伸 `exists` 产生的左结合 `And` 链，并拒绝被绑定项自引用绑定变量。
2. `crates/dogwood-symcc/src/encoder/mod.rs` 与 `crates/dogwood-symcc/src/verifier.rs`：保留 `bridge_bv64_to_int` 默认 `sbv_to_int`（`regression_curve3_notice_sum_gt_1000_fast_no_false_defect` 64ms vs 12,907ms）；新增 `SmtEmitter::prefer_int2bv_bridge`，仅在纯 Rhai 静态编译入参上切换为等价 `((_ int2bv 64) iv)`，并在 `bind_compiled_rhai_output` 使用顶层 `ite` `int2bv` 绑定；同时将 `PointwiseProviderCache` 逐点 CEGAR 64 位整数出入参改为直接 `(_ BitVec 64)` 字面量等式，并在 `sym_arg_eq_prefer_bv` 优先比较位向量。
3. `crates/dogwood-symcc/src/queries.rs`：`solve_flow_perimeter_query` 的 `SmallTraceMem0` 分支补充 `!approval_has_temporal_decision` 条件。
4. 既有测试与新验收测试语法同步：
   - `crates/dogwood-symcc/src/tests.rs` 更新 `test_05` 与 `test_08`，同时断言默认升级结果与关闭开关后的回退结果。
   - `crates/dogwood-owl/src/perimeter.rs` 更新 `regression_m2_tier2_tainted_two_segment_and_tier3_bounded_warning`。
   - `temporal_analyzer_acceptance.rs` 替换 `temporal { ... }` 内的 `||` 与不支持的比较算术写法，以符合 Dogwood `grammar.pest`。

### 6.2 全量验证

验证时间：2026-12-07 01:21+08:00。

| 命令 | 结果 |
| --- | --- |
| `CVC5=/home/lius/.local/bin/cvc5 cargo clippy --workspace --all-targets --locked -- -D warnings` | 零告警通过（2.29s） |
| `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked` | 退出码 0；141 项通过，0 项失败，2 项既有用例忽略（总耗时 3m18s） |

分组结果：

| 测试目标 | 结果 |
| --- | --- |
| `dogwood-owl` lib | 28 通过（122.93s；含 `perimeter_fixture08_quota_race_buggy_fixed_and_hybrid_large_limit` >60s） |
| `dogwood-owl` main | 0 项 |
| `phase4_e2e_and_properties` | 13 通过（60.94s；含 `part_a_08_quota_race_and_invalid_window` >60s） |
| `phase5_benchmarks` | 1 通过 / 1 忽略（0.08s） |
| `phase5_differential_fuzz` | 5 通过 / 1 忽略（0.91s） |
| `sa_stratified_abstraction` | 13 通过（0.83s） |
| `temporal_analyzer_acceptance` | 10 通过（1.19s） |
| `dogwood-symcc` lib | 56 通过（0.40s） |
| `integration_and_diff` | 15 通过（1.37s） |
| doc-tests | 0 项 |

## 7. 独立 Reviewer 复核记录

### 7.1 Reviewer 调度与回退

1. 首个 Reviewer Agent：`a9d450f4-64ac-4833-b59f-56f919e50bc3`，`codex/gpt-6.2-sol`，`auto-review`，`xhigh`。2026-12-07 01:25:58 出错中止，平台返回内容拦截提示；其活动记录显示运行了 `bwrap` 与 `strace` 包装命令。
2. 第二个 Reviewer Agent：`a8b5c690-c677-4947-8c2f-1ed0fa421e8e`，`codex/gpt-6.2-sol`，`auto-review`，`xhigh`。2026-12-07 01:27:07 出错中止，返回 Codex 额度上限提示，恢复时间为凌晨 02:32。
3. 按用户既定回退规则，于 2026-12-07 01:27 派出全新 Worker Agent：`8a8eed23-4dfe-4ffb-8229-5a66ad84f18a`，`antigravity/gemini-4-neon-xhigh`，`full-access`，任务标识 `[Reviewer-Fallback] Audit Temporal & SA`。该 Agent 于 01:54:03 完成独立只读复核。

复核报告归档：[reviewer_r1.md](file:///home/lius/.gemini/antigravity-cli/brain/be540beb-1f31-450f-a6af-cb1f69f55613/scratch/reviewer_r1.md)（132 行，36,651 字节）。

### 7.2 复核结论与条目统计

- 复核结论：`NEEDS FIXES`。
- 条目统计：Critical 10 项、Major 10 项、Minor 14 项、Verified 8 组。

### 7.3 Critical 条目

1. `--platform-contract` breaks `SmallTraceMem0` and `HorizonDensityBounded` soundness (live-reproduced).
2. `F_mem0` Cedar polarity scanner misses short-circuit error guards on `Forbid` (`HostStrict`) and all rules (`CedarRaw`).
3. `IntegerCone` `dimension_d` under-counts dual-side shared features when visibility differs.
4. Shadowed aggregate binder variables are not shed from `let_env` in Tier-2 `Sum` and BAPA `Count`.
5. Unescaped canonical AST keys collide in Tier-1 and Tier-2.
6. Clock monitor AST compiler has five false-`Proved` bugs.
7. Dual-side `EventUniverse` merging and `CType::Any -> String` collapse drop valid traces.
8. BAPA `Decimal` literal inequality pruning drops satisfiable classes.
9. Rhai static compiler and provider encoding have critical semantic mismatches against `dogwood` and `rhai 1.27.0`.
10. SA `export_ceiling` is unsound under default `DecisionMode::HostStrict`.

### 7.4 Major 条目

1. `perimeter_fixture08` (~122s) and `part_a_08` (~60s) exact bottleneck diagnosed.
   - 记录：上述两项定位至 `solve_cross_partition_bleed`（`queries.rs:88-193`）。
2. `parikh.rs` is completely unwired and has unstratified/step-delay soundness bugs.
   - 记录：`parikh.rs` 尚未接入自动 AST 路由。
3. SA `DualOracle` skips compiled Rhai error guards and crashes on erroring inputs.
4. Unchecked `OverBudget -> CheckOutcome::SymbolicSat` in clock-monitor CEGAR.
5. Clock monitor and BAPA completely ignore `config.tier2.platform_contract`.
6. Clock monitor witness materialization defects (`LruDistinct`, `RecencyNonNegSum`, dual `vis_mask`).
7. BAPA typed named-key inhabitation, pin backfill, and `Entity` materialization bugs.
8. Rhai compile-time & constant-folding divergences (accepting inputs Rhai rejects or promotes to `f64`).
9. Public direct-API soundness holes (`classify_bundle`, `project_cond_to_may`, `m2_serial_prune_with_mode`, `match_let_bind`).
10. Scope/verdict reporting, missing `unsupported_reasons` checks, and `LiveUpdate` / Tier-1 gaps.

### 7.5 Wave 3 修复分派

Wave 3 已派出 5 个并行修复 Worker：`Fix-1`、`Fix-2`、`Fix-3a`、`Fix-3b`、`Fix-4`，按互不重叠文件修复上述缺陷。状态：已派出；完成登记见 8.1。

## 8. 缺陷修复与最终状态

### 8.1 Wave 3 并行修复完成登记

2026-12-07：5 个任务完成，文件互不重叠，均通过 `rustfmt --edition 2024 --check`。

#### Fix-1

Agent：`3ee0cc82-083c-421c-a341-8b6ef492c7c1`。
文件：`crates/dogwood-symcc/src/classifier.rs`、`crates/dogwood-symcc/src/tier.rs`、`crates/dogwood-symcc/src/session.rs`、`crates/dogwood-symcc/src/sexpr.rs`、`crates/dogwood-symcc/src/encoder/tier01.rs`、`crates/dogwood-symcc/src/encoder/tier2.rs`。
修复条目：C1/M5 `--platform-contract` 回退及 `ProofScope`/`CoreScopeKey` 扩展、C2 `F_mem0` `Permit`/`Forbid` 与 `HostStrict`/`CedarRaw` 极性扫描、C3 双侧 `IntegerCone` `dimension_d` 维度、C4 `tier2.rs` 聚合绑定遮蔽清除、C5 `tier01.rs` 长度前缀规范键、C9 `sexpr.rs` Unicode 范围与代理项检查、M9 `match_let_bind` 护栏、M10 多变量 `Count` 上界。

#### Fix-2

Agent：`d35777d3-ef8b-4d21-8b32-7451b0ae7d4b`。
文件：`crates/dogwood-symcc/src/encoder/clock_monitor.rs`、`crates/dogwood-symcc/src/encoder/bapa_distinct.rs`、`crates/dogwood-symcc/src/encoder/parikh.rs`。
修复条目：C4 `bapa_distinct.rs` 绑定遮蔽清除、C6 时钟监视器 5 项编译器缺陷与 `dynamic_any_fields` 拒绝、C8 BAPA `Decimal` 数值等值比较、M2 `parikh.rs` 分桶交接与步延迟及单调性检查、M4 非 `Int` 求和与伪 `OtherPresent` 剪枝、M6 `lru_key_fields` 记录、M7 BAPA 命名键与 Venn 池类型兼容检查。

#### Fix-3a

Agent：`9d35cbc2-530e-4368-a6f2-9939f74a7d19`。
文件：`crates/dogwood-symcc/src/encoder/rhai_compiler.rs`、`crates/dogwood-symcc/src/encoder/mod.rs`。
修复条目：C7 双侧 `EventUniverse` 枚举并集、`required` 交集、`side_required_fields`/`side_field_sorts`/`side_enum_entities`/`dynamic_any_fields`、C9 Rhai 可选字段拒绝、嵌套部分早返回 `ReturnFlow`、无条件 Provider 评估与未编译可错 Provider 判定、`ProviderArg::Set`/非法 `Decimal` 返回 `unsupported`、方法遮蔽与块后二元运算拒绝、Unicode 范围拒绝、M8 Rhai 1.27 常量折叠/保留字/转义/`MAX_PARSE_DEPTH = 16`、`RHAI_MAX_STRING_SIZE = 65536`。

#### Fix-3b

Agent：`bba3c72f-e662-45de-8f62-193c6e6d581a`。
文件：`crates/dogwood-symcc/src/verifier.rs`、`crates/dogwood-symcc/src/queries.rs`、`crates/dogwood-symcc/src/witness.rs`。
修复条目：C9 移除 `!entered_cedar` 误归因、M1 `solve_cross_partition_bleed` 隔离短路与移除冗余 `extra_features = 1`、M3 `apply_single_side_provider_err_guards` 与同 Provider 双侧比较、M4 未校验 `OverBudget` 回退 `Unknown`、M6/M7 时钟监视器与 BAPA 见证物化、M10 全路径 `!em.unsupported_reasons.is_empty()` 检查及单侧 `LiveUpdate { switch_at > 0 }` 回退 `Unknown`。

#### Fix-4

Agent：`99ddfdbb-661e-489b-8522-de62892c598e`。
文件：`crates/dogwood-owl/src/sa/ceiling.rs`、`crates/dogwood-owl/src/sa/engine.rs`、`crates/dogwood-owl/src/sa/enhancements.rs`、`crates/dogwood-owl/src/sa/types.rs`、`crates/dogwood-owl/src/report.rs`、`crates/dogwood-owl/src/cli.rs`。
修复条目：C10 `HostStrict` 下 AST 级 `export_ceiling` 错误安全过近似及部分缺失映射拒绝、M3 `DualOracle` `expected_decision` 设置、M9 `project_cond_to_may` 直接公共 API 校验、M10 `scope_has_assumptions` 与 `merge_scope`、`ConfirmedEmpty` 基线复核、CLI 截断原因文案、`Display` 输出。

#### Coordinator 同步更新

- `crates/dogwood-owl/src/perimeter.rs` 的 `merge_scope`：合并 `provider_tier`、`max_phys_history`、`bound_certificate`、`platform_contract`，并在第二轮后补充 `tier_level_rank` 对双 `Tier3BoundedK` 取 `min(k)`。
- `crates/dogwood-owl/tests/temporal_analyzer_acceptance.rs`：新字段适配。
- `crates/dogwood-symcc/src/encoder/rhai_compiler.rs:979`：词法保留前缀由 `__dw_discard_` 扩展为 `__dw_`。

### 8.2 第二轮只读复核

- 时间：2026-12-07 02:37:57+08:00。
- 执行 Agent：`8a8eed23-4dfe-4ffb-8229-5a66ad84f18a`，任务标识 `[Reviewer-Fallback] Audit Temporal & SA`，只读复验 Wave 3 修复。
- 完整报告：[reviewer_r2.md](file:///home/lius/.gemini/antigravity-cli/brain/be540beb-1f31-450f-a6af-cb1f69f55613/scratch/reviewer_r2.md)（19,414 字节）。
- 结论：`PASS WITH MINOR`；Critical 0 项，新引入 Major 0 项。

原 10 项 Critical 状态：

- C1–C8、C10 标记 `FIXED`。
- C9 的 9 个子项中 8 项标记 `FIXED`；唯一残余 `__dw_` 前缀已于复核后在 `rhai_compiler.rs:979` 补全。
- live `--platform-contract validate` 复现用例返回 `{"clean": true, "findings": []}`。

原 10 项 Major 状态：

- M1、M2、M4、M6、M7、M8、M10 标记 `FIXED`。
- M3、M5、M9 标记 `PARTIAL`。残余条目：
  - 纯静态 `Domain` M2 `Excl_Omega` 探针 `expected_decision: None`。
  - `emit_tier3_platform_contract` 读取可选 `"allowed"` 字段，及 `queries.rs` 扁平查询未注入平台契约公理。
  - 直接公共接口 `classify_bundle` 传入 `universe = None`，与 `m2_serial_prune_with_mode` 依赖调用方前置条件。
- live fixture 08 validate 实测耗时由 60.8s 降至 0.08s。

明确未纳入本轮自动范围的两项：

- `crates/dogwood-symcc/src/encoder/parikh.rs` 保持为公共库模块，未接入 `tier.rs`/`verifier.rs` 自动 AST 路由。
- `DecodedCedarState` 尚未解码 Cedar v4 实体 `tags` 字段。

### 8.3 最终行数与全量验证

记录时间：2026-12-07 02:39+08:00。

新增核心与验收文件合计 24,566 行：

| 文件 | 行数 |
| --- | ---: |
| `crates/dogwood-symcc/src/classifier.rs` | 3,500 |
| `crates/dogwood-symcc/src/encoder/clock_monitor.rs` | 6,833 |
| `crates/dogwood-symcc/src/encoder/bapa_distinct.rs` | 3,405 |
| `crates/dogwood-symcc/src/encoder/rhai_compiler.rs` | 3,259 |
| `crates/dogwood-symcc/src/encoder/parikh.rs` | 1,188 |
| `crates/dogwood-symcc/src/session.rs` | 1,535 |
| `crates/dogwood-owl/src/sa/enhancements.rs` | 1,186 |
| `crates/dogwood-owl/tests/temporal_analyzer_acceptance.rs` | 3,660 |
| 合计 | 24,566 |

验证命令与结果：

| 命令 | 结果 |
| --- | --- |
| `CVC5=/home/lius/.local/bin/cvc5 cargo clippy --workspace --all-targets --locked -- -D warnings` | 零告警通过（1.93s） |
| `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked` | 退出码 0；155 项通过，0 项失败，2 项既有用例忽略（编译+测试总计 15s） |

分组结果：

| 测试目标 | 结果 |
| --- | --- |
| `dogwood-owl` lib | 34 通过（0.64s） |
| `phase4_e2e_and_properties` | 13 通过 |
| `phase5_benchmarks` | 1 通过 / 1 忽略 |
| `phase5_differential_fuzz` | 5 通过 / 1 忽略 |
| `sa_stratified_abstraction` | 13 通过（0.86s） |
| `temporal_analyzer_acceptance` | 10 通过 |
| `dogwood-symcc` lib | 64 通过（0.40s） |
| `integration_and_diff` | 15 通过（1.37s） |

仓库状态：`Cargo.toml`、`Cargo.lock`、`../cedar-owl`、`../dogwood` 均无改动；未执行 `git push`。

### 8.4 3 小时后 Paseo 计划登记

- 计划 ID：`60820b57`
- 名称：`professor-3h-algo-review-and-optimize`
- Cron 表达式：`39 5 7 12 *`（时区 `Asia/Shanghai`）
- 预计触发时间：`2026-12-07 05:39:00+08:00`（`2026-12-06T21:39:00.000Z`）
- 参数：`maxRuns = 1`、`archiveOnFinish = false`、`isolation = local`、`cwd = /home/lius/Desktop/code/agent-safety`、`status = active`
- 目标流程：调度 `Professor` Agent（`codex/gpt-6.2-astra`，`full-access`，`xhigh`，只读分析；若额度受限则回退）审阅算法正确性与性能优化点，随后按互不重叠文件并行派出多个 `Worker` Agent 落地改动，执行 `clippy` 与全量测试、独立只读复核，并由 `Intern` Agent 追加纯事实记录；不自动执行 `git push`。

## 9. 定时 3 小时后置算法审阅与并行优化周期（2026-12-07）

### 9.1 周期触发与基线事实

- 计划来源：计划 ID `60820b57`（`professor-3h-algo-review-and-optimize`），触发时间 `2026-12-07 05:39:02+08:00`。
- 目标仓库：`/home/lius/Desktop/code/agent-safety/dogwood-owl`（基线提交 `957834d`）；`Cargo.toml`、`Cargo.lock`、`../cedar-owl`、`../dogwood` 均无改动。
- 求解器：`cvc5 1.4.2`（`/home/lius/.local/bin/cvc5`）。
- 周期前热运行基线测试（`CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked`）：155 项通过，0 项失败，2 项既有用例忽略，wall time `8.58s`（分组：`dogwood-owl` lib `34` / `0.64s`，`phase4_e2e_and_properties` `13` / `0.82s`，`phase5_benchmarks` `1` / `1` 忽略 / `0.08s`，`phase5_differential_fuzz` `5` / `1` 忽略 / `0.88s`，`sa_stratified_abstraction` `13` / `0.84s`，`temporal_analyzer_acceptance` `10` / `2.80s`，`dogwood-symcc` lib `64` / `0.39s`，`integration_and_diff` `15` / `1.40s`）。

### 9.2 Professor 只读算法审阅与回退登记

1. 主 Professor Agent：`0ea03c25-49cf-4158-8a85-504d8dbc0df3`，`codex/gpt-6.2-astra`，`modeId = full-access`，`thinkingOptionId = xhigh`，`systemPrompt = "专注解决算法问题"`。于 `2026-12-07 05:43:41+08:00` 报错中止。
   - 精确错误信息：`[System Error] You’ve hit your usage limit. Upgrade to Pro (https://chatgpt.com/explore/pro), visit https://chatgpt.com/settings/usage to purchase more credits or try again at 10:41 AM.`
2. 回退 Professor Agent：`cdb7b318-18fc-427d-bdd8-72beb550bf10`，`antigravity/gemini-4-neon-xhigh`，`modeId = full-access`，任务标识 `[Professor-Fallback] Algo Correctness & Perf Review`，只读执行，于 `2026-12-07 06:27:14+08:00` 完成。
3. 审阅报告存档：[professor-post-review.md](file:///home/lius/Desktop/code/agent-safety/dogwood-owl/docs/worklog/professor-post-review.md)（428 行，103,693 字符）。
4. 审阅条目统计：
   - 正确性与健全性条目（`S1`–`S35`）：共 35 项（Critical 8 项 `S1`–`S8`、Major 16 项 `S9`–`S24`、Minor 11 项 `S25`–`S35`）。
   - 性能优化条目（`P1`–`P9`）：共 9 项（High 4 项 `P1`–`P4`、Medium 3 项 `P5`–`P7`、Low 2 项 `P8`–`P9`）。
   - 延期项登记：`parikh.rs` 自动 AST 路由标记 `DEFER`（保留库级修复 `S24`/`S35`）；Cedar v4 实体 `tags` 解码标记 `DEFER`（上游 `dogwood-language` v1.2.0 `EntityRecord` 无 `tags` 字段且 `build_entity` 调用 `cedar_policy::Entity::new`）。

### 9.3 并行 Worker 分派登记表（Wave A / B / C，文件严格互不重叠）

所有 Worker 均使用 `antigravity/gemini-4-neon-xhigh`（`modeId = full-access`），均禁止执行 `cargo` 命令，且完工后均通过 `rustfmt --edition 2024 --check`。

| 波次 | Worker | agentId | 独占文件 | 负责条目 | 完成时间（+08:00） |
| --- | --- | --- | --- | --- | --- |
| Wave A | W1 (`symcc-encoder-core`) | `b86656b3-541f-4b52-afe5-d76692cc87c0` | `crates/dogwood-symcc/src/encoder/mod.rs`、`rhai_compiler.rs`、`sexpr.rs` | `S2`、`S14`、`S15`（encoder）、`S16`、`S17`、`S18`、`S28`、`S33`、`P8` | `07:14:07` |
| Wave A | W2 (`symcc-tiers-classifier`) | `d5a47685-74fa-49fc-bc9f-71071c1c3d07` | `crates/dogwood-symcc/src/classifier.rs`、`tier.rs`、`encoder/tier01.rs`、`tier2.rs`、`tier3.rs` | `S1`、`S7`、`S8`（T1–T3）、`S10`、`S12`、`S17`、`S25`–`S27`、`P4`、`P9` | `07:01:36` |
| Wave A | W3 (`symcc-timed-bapa-parikh`) | `f9f9afa6-0a49-4b31-bc03-e80c6844a4e0` | `crates/dogwood-symcc/src/encoder/clock_monitor.rs`、`bapa_distinct.rs`、`parikh.rs` | `S3`、`S8`（BAPA）、`S17`、`S24`、`S31`、`S32`（`BapaAbstractEvent.entity_ty`）、`S35`、`P6`、`P7` | `07:07:39` |
| Wave A | W4 (`symcc-session-solver`) | `86d93fcb-bb7d-4f66-88bc-5b7e06a8c989` | `crates/dogwood-symcc/src/session.rs`、`solver.rs` | `S21`、`S34`、`P2`（`CompiledBaseScript` 与会话接口） | `06:58:15` |
| Wave A | W6a (`owl-sa-ceiling-types`) | `73354b6b-1cc0-4393-abba-af3d73a2ef7c` | `crates/dogwood-owl/src/sa/ceiling.rs`、`types.rs` | `S23`、`S31`（`TemporalLattice::refines`） | `07:03:19` |
| Wave B | W5a (`symcc-verifier`) | `c2e1d7e5-cb07-4c60-8289-a8c775f2974b` | `crates/dogwood-symcc/src/verifier.rs` | `S1`、`S10`、`S11`、`S15`、`S18`、`S19`、`S27`、`S33`、`S34`、`P2`（`EnvCustomQuerySession`）、`P3`（`probed_bools`）、`P6`（`MonitorZoneGraph`） | `07:53:31` |
| Wave B | W5b (`symcc-queries`) | `467245ce-7f2c-4850-97e7-314847cebbe5` | `crates/dogwood-symcc/src/queries.rs` | `S4`–`S6`、`S9`、`S10`、`S19`、`S20`、`S33`、`P2`（复用 `JoinedProxySolver` 与 `CompiledBaseScript`） | `08:11:37` |
| Wave B | W5c (`symcc-witness`) | `ec8edf75-2960-42b1-9af4-784881f85f0e` | `crates/dogwood-symcc/src/witness.rs` | `S32`（a–e）、`S33` | `07:44:12` |
| Wave C | W6b (`owl-sa-engine`) | `8f57b167-6388-4d57-b176-f6da227ea637` | `crates/dogwood-owl/src/sa/engine.rs`、`enhancements.rs`、`mod.rs` | `S11`–`S13`、`S29`、`P1`–`P3`、`P5`、`export_ceiling_with_schema` 重导出 | `08:48:42` |
| Wave C | W6c (`owl-perimeter-report-cli`) | `5fcdc2f7-ee00-4a9f-8b82-75ce136ae1a2` | `crates/dogwood-owl/src/perimeter.rs`、`report.rs`、`cli.rs` | `S11`、`S22`、`S29`、`S30`、`S35`（`cli.rs`）、`S6` 既有测试适配 | `08:39:38` |

### 9.4 Coordinator 联调与集成改动事实

1. Wave A 编译修补（4 处单行）：`classifier.rs`（`&schema_opt`）、`clock_monitor.rs`（`usize::try_from(tag - 1).ok().is_none_or(...)`）、`tier01.rs`（`resolve_attr_path<'a>` 显式生命周期）、`tier3.rs`（单测改读 `cx.em.unsupported_reasons`）。
2. 跨 crate 接口与重导出：
   - `tier.rs` 新增 `ProofScope::merged` 与 `ProofScope::merge_into`（统一替代 `perimeter.rs` 与 `sa/engine.rs` 各自副本）。
   - `crates/dogwood-symcc/src/lib.rs` 重导出 `CompiledBaseScript`、`CustomQuerySessionOutput`、`EnvCustomQuerySession`、`solve_env_custom_query_with_session`。
   - `crates/dogwood-owl/src/lib.rs` 重导出 `export_ceiling_with_schema`；`sa/ceiling.rs` 移除临时 `#[allow(dead_code)]`。
   - `crates/dogwood-owl/tests/temporal_analyzer_acceptance.rs` 为 `sample_core_scope` 补全 `comparison_kind`、`pointwise_digest`、`compile_pure_rhai`。
3. `cvc5 1.4.2` 求解器联调改动：
   - `rhai_compiler.rs` 与 `encoder/mod.rs`：新增 `rhai_fn_prefers_bv64`、`try_emit_rhai_fn_bv64_smt` 与 `bind_compiled_rhai_bv64_output`，对含非常量 `Div`/`Rem` 的纯 `Int`/`Bool` Rhai 函数直接输出 64 位位向量 `bvsdiv`/`bvsrem` 与溢出检查；`s11_fallible_compiled_rhai_expected_decision_none_no_replay_mismatch` 由 `65,000ms` 读超时变为通过。
   - `verifier.rs`：`build_single_slot_allowed_terms` 对桥接 `Int` 字段调用 `em.prefer_int2bv_bridge`；`s10_static_request_decision_enforces_input_predicate` 由 `>60s unknown` 变为通过。
   - `tier2.rs` 与 `queries.rs`：新增 `Tier2SideCx::single_event_agg_contrib` 与 `try_prove_quota_single_slot_dominance` 单槽无界支配归纳证明；`s6_quota_race_soundness_and_heterogeneous_proof`（`a > 0` 加权求和）由 `>60s unknown` 变为通过。
4. 联调 clippy 与单测修补：
   - `encoder/mod.rs` 新增 `pub type TrackedFieldSortCollision`；`queries.rs` 与 `verifier.rs` 为 3 个内部大枚举变体加 `Box`；`sa/ceiling.rs:1338` 改用 `std::slice::from_ref(&summary)`。
   - `session.rs` 与 `solver.rs` 单测辅助 `write_mock_script` 改为通过短生命周期 `/bin/sh` 子进程写入并 `chmod 0755`，消除并行测试 `ETXTBSY` 竞态，并移除未使用的 `PermissionsExt` 导入。
   - 修正新增单测夹具语法：`tier01.rs`（`s1` 补 `principal has dept &&`）、`queries.rs`（`s4` 改用 `S4::Guest::"g1"`/`S4b::Intern::"i1"`、`s5` 改用 `principal.level == 1 && principal.level == 2`、`s6` 改用 `exists` 绑定与 `TTerm::Arith` AST 构造、`s20` `Ping::notice` 补 `.principal_for`）、`sa/engine.rs`（`s12` 改用未 pin 事件 schema、`p3` 将 `max_queries` 调至 `2048` 以便无提升 BFS 完整收敛）。
   - `perimeter.rs`（`perimeter_fixture08_quota_race_buggy_fixed_and_hybrid_large_limit`）：`S20` 移除未 pin 字段强制镜像后，未 pin `input.user: context.input.user` 策略检出 `VerifiedReplay` 绕过（`logged.input.user = "A"` vs `request_context.input.user = ""`），用例拆分为 `2a`（断言未 pin `input.user` 检出 `VerifiedReplay`）与 `2b`（按已 pin `callerPrincipal` 统计 `Call::request{}` <= 2，断言零缺陷与零未决告警）。

### 9.5 独立只读复核与二轮复验记录

1. 主 Reviewer Agent：`66ea58da-90bc-4af0-8111-5ba984a21b26`，`codex/gpt-6.2-sol`，`modeId = auto-review`，`thinkingOptionId = xhigh`。于 `2026-12-07 08:56:02+08:00` 报错中止。
   - 精确错误信息：`[System Error] You’ve hit your usage limit. Upgrade to Pro (https://chatgpt.com/explore/pro), visit https://chatgpt.com/settings/usage to purchase more credits or try again at 10:41 AM.`
2. 回退 Reviewer Agent：`24c85f8a-c6bf-4bd7-8e6b-cda404932a5c`，`antigravity/gemini-4-neon-xhigh`，`modeId = full-access`，任务标识 `[Reviewer-Fallback] Verify Post-Completion Cycle`，只读执行。
   - 完整归档：[reviewer_post_review.md](file:///home/lius/.gemini/antigravity-cli/brain/d0a5d6bf-991c-4833-a4e7-64d332b67815/scratch/reviewer_post_review.md)。
   - 第一轮完成时间：`2026-12-07 09:14:30+08:00`。结论：`NEEDS FIXES`（Critical 0 项，Major 1 项 `M-NEW-1`，Minor 6 项；`S1`–`S35` 全部 `FIXED`，`P1`/`P3`–`P9` 全部 `WIRED`，`P2` 标记 `PARTIAL`）。
   - `M-NEW-1` 修复（`verifier.rs:2168-2172`）：将 `sess_prov_ok` 基作用域断言由双向 `(= {ok_lit} (not {any_err}))` 改为单向蕴含 `(=> {ok_lit} (not {any_err}))`，并新增回归测试 `m_new_1_session_mixed_compiled_and_uncompiled_expect_error_no_false_proved`（`verifier.rs:7891-8027`）。
   - 同步清理 Minor #3（`tier2.rs:551-557` 校验 `bname != tp_name` 且 `bname` 属于 `for_vars`）、Minor #4（`encoder/mod.rs:3667-3674` 显式比对记录字段名 `fname`）、Minor #5（删除重复 `parse_smt_int_i64`，统一调用 `parse_smt_i64_literal`）。
   - 第二轮复验完成时间：`2026-12-07 09:18:16+08:00`。`M-NEW-1` 与 Minor #3–#5 均标记 `FIXED`，`P2` 升级为 `WIRED`；`m_new_1_session_mixed_compiled_and_uncompiled_expect_error_no_false_proved` 单独复跑 `1 passed, 0 failed`（`0.07s`）；**最终结论：`PASS WITH MINOR`**（Critical 0 项，Major 0 项）。
   - 保留的非阻塞 Minor 记录：`S1` 历史 pin 自身动作 schema 校验、合成 `Tier0ZeroHistory` 下 `ProofScope::merged` 结合律、`single_event_agg_contrib` 依赖调用方 `is_single_event_condition`、未使用 Rhai 辅助函数内常量字符串方法条件、以及 `bundle.rs:479/493/512` 3 处既有 `.expect(...)`。

### 9.6 最终核心文件行数与全量验证对照表

1. 最终验证命令结果（`2026-12-07 09:17+08:00`）：
   - `CVC5=/home/lius/.local/bin/cvc5 cargo clippy --workspace --all-targets --locked -- -D warnings`：退出码 0，零告警（`2.14s`）。
   - `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked`（热运行）：退出码 0，**239 项通过，0 项失败，2 项既有用例忽略**（较基线 155 项新增 84 项测试），wall time `9.40s`。
2. 分组测试与基线前后耗时对照：

| 测试目标 | 周期前通过数 / 耗时 | 周期后通过数 / 耗时 |
| --- | ---: | ---: |
| `dogwood-owl` lib | 34 / `0.64s` | 51 / `1.20s` |
| `dogwood-owl` main | 0 / `0.00s` | 0 / `0.00s` |
| `phase4_e2e_and_properties` | 13 / `0.82s` | 13 / `0.61s` |
| `phase5_benchmarks` | 1（1 忽略） / `0.08s` | 1（1 忽略） / `0.07s` |
| `phase5_differential_fuzz` | 5（1 忽略） / `0.88s` | 5（1 忽略） / `0.93s` |
| `sa_stratified_abstraction` | 13 / `0.84s` | 13 / `0.75s` |
| `temporal_analyzer_acceptance` | 10 / `2.80s` | 10 / `2.87s` |
| `dogwood-symcc` lib | 64 / `0.39s` | 131 / `0.82s` |
| `integration_and_diff` | 15 / `1.40s` | 15 / `1.38s` |
| doc-tests | 0 / `0.00s` | 0 / `0.00s` |
| 合计（wall time） | 155（2 忽略） / `8.58s` | 239（2 忽略） / `9.40s` |

3. 本周期改动核心文件与审阅文档当前行数（合计 72,194 行）：
   - `crates/dogwood-symcc/src/classifier.rs`: `4,306`
   - `crates/dogwood-symcc/src/tier.rs`: `1,844`
   - `crates/dogwood-symcc/src/session.rs`: `2,446`
   - `crates/dogwood-symcc/src/solver.rs`: `1,094`
   - `crates/dogwood-symcc/src/sexpr.rs`: `1,043`
   - `crates/dogwood-symcc/src/verifier.rs`: `8,028`
   - `crates/dogwood-symcc/src/queries.rs`: `6,655`
   - `crates/dogwood-symcc/src/witness.rs`: `5,581`
   - `crates/dogwood-symcc/src/encoder/mod.rs`: `5,055`
   - `crates/dogwood-symcc/src/encoder/tier01.rs`: `1,797`
   - `crates/dogwood-symcc/src/encoder/tier2.rs`: `1,155`
   - `crates/dogwood-symcc/src/encoder/tier3.rs`: `1,062`
   - `crates/dogwood-symcc/src/encoder/clock_monitor.rs`: `7,783`
   - `crates/dogwood-symcc/src/encoder/bapa_distinct.rs`: `4,267`
   - `crates/dogwood-symcc/src/encoder/rhai_compiler.rs`: `3,924`
   - `crates/dogwood-symcc/src/encoder/parikh.rs`: `1,807`
   - `crates/dogwood-owl/src/sa/engine.rs`: `4,283`
   - `crates/dogwood-owl/src/sa/enhancements.rs`: `1,234`
   - `crates/dogwood-owl/src/sa/ceiling.rs`: `1,469`
   - `crates/dogwood-owl/src/sa/types.rs`: `573`
   - `crates/dogwood-owl/src/sa/mod.rs`: `575`
   - `crates/dogwood-owl/src/perimeter.rs`: `3,880`
   - `crates/dogwood-owl/src/report.rs`: `397`
   - `crates/dogwood-owl/src/cli.rs`: `1,508`
   - `docs/worklog/professor-post-review.md`: `428`

4. 仓库安全状态：`Cargo.toml`、`Cargo.lock`、`crates/*/Cargo.toml`、`../cedar-owl`、`../dogwood` 均无改动；未执行 `git push`；所有改动保留在本地 `/home/lius/Desktop/code/agent-safety/dogwood-owl`。

## 10. Associate Professor 算法与性能审计及四轮闭环修复记录（2026-12-07）

### 10.1 前置基线与 Codex 额度状态

- 基线提交：`3df5754`（`origin/master`，`3df57541f4b224d01cdad8a950e5d38f3664f107`），既有测试 `239 passed, 0 failed, 2 ignored`。
- `2026-12-07 12:12+08:00` 恢复 Codex `Professor`（`0ea03c25-49cf-4158-8a85-504d8dbc0df3`）复核；`12:17:36+08:00` 触及 5 小时使用额度上限（提示 `5:13 PM` 恢复）。

### 10.2 四轮独立只读审计归档

1. Round 1：`Associate Professor`（`fb41543b-bc86-4bd6-a94a-a5c287960d21`，`antigravity/gemini-4-carbon-high`，`13:20:00+08:00` 完成），结论 `NEEDS FIXES`（9 项 Critical `C1`–`C9`、10 项 Major `M1`–`M10`、6 项 Minor、5 项 Performance），原文归档于 `docs/worklog/assoc-prof-post-review.md`。
2. Round 2：`Associate Professor R2`（`bd4314c2-1a04-4643-90fb-3dac8c06641f`，`antigravity/gemini-4-carbon-high`，`15:11:37+08:00` 完成），结论 `NEEDS FIXES`（`C7`/`C8`/`M1`/`M7`/`M10` 等项通过，余 13 项 `PARTIAL`/回归与 Minor 1/3/6、Perf #2/#4/#5 尾项），原文归档于 `docs/worklog/assoc-prof-r2-review.md`。
3. Round 3：`Associate Professor R3`（`0175b26d-2e8d-4450-8294-9d6b0b9b15fd`，`antigravity/gemini-4-carbon-high`，`16:45:47+08:00` 完成），结论 `NEEDS FIXES`（18 项中 13 项 `FIXED`，余 5 项边界缺陷：Item #1、#3、#4、#5、#7），原文归档于 `docs/worklog/assoc-prof-r3-review.md`。
4. Round 4：`Associate Professor R4`（`75340965-f314-4fe8-9a76-06e356e55c96`）遇服务端 `NOT_FOUND (404)`；改由只读签收代理 `0f0176e0-a346-4c92-a91d-a1250df6b4dc`（`antigravity/gemini-4-neon-xhigh`）执行：Pass 4a（`17:20:10+08:00`）确认 Findings 1/3/4/5 为 `FIXED`、Finding 2 余非决策审批 `sig.is_decision` 门控遗漏；补齐后 Pass 4b（`17:22:47+08:00`）签收结论 **`PASS WITH MINOR`**（0 Critical、0 Major、非测试生产代码 0 个 `.unwrap()`/`.expect()`/`panic!()`/`todo!()`/`unimplemented!()`），原文归档于 `docs/worklog/assoc-prof-r4-signoff.md`。

### 10.3 并行 Worker 分派登记表（文件互不交叠）

第一轮与第二轮 Worker 均使用 `antigravity/gemini-4-neon-xhigh`。

| 轮次 | Worker | agentId | 独占文件 | 负责条目 |
| --- | --- | --- | --- | --- |
| 第一轮 | `AP-A` | `b717e806-4623-4d88-b4a2-c856c2bf17b3` | `encoder/mod.rs`、`encoder/rhai_compiler.rs`、`sexpr.rs` | `C1`、`M1`、`M5`、`M8` |
| 第一轮 | `AP-B` | `e4e9bd0f-7882-43d5-82e2-60e0a06bac54` | `encoder/{clock_monitor,tier01,tier2,tier3,bapa_distinct}.rs`、`tier.rs`、`classifier.rs` | `C1`、`C7`、`C9`、`M2`、`M10`、`Minor 3/4/6`、`Perf #5` |
| 第一轮 | `AP-C` | `74761ce4-33a6-46c7-a969-f26d2f43ce84` | `verifier.rs`、`solver.rs`、`witness.rs`、`session.rs` | `C1`、`C3`、`C5`、`C6`、`C9`、`M4`、`M5`、`M8`、`M9` |
| 第一轮 | `AP-D` | `8c29686f-9769-40b2-b025-368494ad5d93` | `queries.rs` | `C2`、`C3`、`C4`、`C6`、`M3`、`M5`、`Perf #4` |
| 第一轮 | `AP-E` | `23e2c940-94b0-45fa-88be-b8616d728819` | `sa/{engine,enhancements,ceiling}.rs`、`perimeter.rs`、`cli.rs`、`lib.rs` | `C7`、`C8`、`M3`、`M4`、`M6`、`M7`、`M9`、`Minor 1/2` |
| 第二轮 | `R2-A` | `5154eaf1-6d1c-4435-9879-80f92bddafaa` | `encoder/mod.rs` | Items #1/#2：枚举收缩 `note_unsupported`、上下文与实体属性必填性/封闭记录检查、home-namespace 优先 `resolve_entity_name`、显式 `input.*`/`output.*` 覆盖 |
| 第二轮 | `R2-B` | `4857641b-9a6b-4894-b862-b74153f77cc3` | `encoder/{clock_monitor,tier01,tier2,tier3,bapa_distinct}.rs`、`tier.rs` | Items #3/#8/#11/#13、Minor 3/6、Perf #2/#5 |
| 第二轮 | `R2-C` | `cd12da51-168a-4e89-b440-c52ff4f8d2c3` | `verifier.rs`、`witness.rs` | Items #1/#2/#6/#8/#9/#13、Perf #4（移除跨时间点 `emit_shared_entity_store_bridge`、隔离历史槽实体存储、精确归因 Provider 预检报错） |
| 第二轮 | `R2-D` | `824a0106-bb8f-4fb2-8921-22bf8c8fd16b` | `queries.rs` | Items #4/#5/#6/#7/#9.4（`ap_scope_missing`、`ap_pre_cedar_deny`、零 `permit` 决策审批默认拒绝、实体型 `org` 属性、DAG 记忆化） |
| 第二轮 | `R2-E` | `447a2c65-1709-4e4e-9572-f27b6ee01fe9` | `perimeter.rs`、`sa/{enhancements,engine,ceiling,mod}.rs`、`cli.rs`、`lib.rs` | Items #10/#12/#13、Minor 1 |

### 10.4 协调器集成修复事实

1. 第一轮：
   - `Box::pin(solve_env_custom_query_with_session(...))`（`sa/engine.rs:400`）解决 2 MiB 调试栈下 Cedar 递归深度限制。
   - `prepare_quota_hybrid_blocks` 仅收集对称 `pin` 的 `input.*` 路径，`dogwood-symcc --lib` 耗时从 `128.48s` 降至 `34.75s`。
   - Clippy/测试夹具修复后首次通过 `277 passed, 0 failed, 2 ignored`。
2. 第二轮：
   - `solve_dual_tier3_or_pure` 在 `schemas_differ` 下允许经原生重放确认的 `VerifiedReplay` 反例，并将 `Unsat`/错误降级为 `Unknown`。
   - `perimeter_fixture06_cross_partition_bleed_buggy_vs_fixed` 同时覆盖原始夹具缺失 `Approve` `permit` 时的真实 `VerifiedReplay` 反例，与补齐 `permit` + `callerResource: _` 后的洁净通过。
   - 全量通过 `303 passed, 0 failed, 2 ignored`。
3. 第三/四轮精确补丁：
   - `encoder/mod.rs`：`collect_entity_ancestors_eqs` 双向缺失 `ancs` 记 `note_unsupported`。
   - `verifier.rs`：4 处双侧求解入口对 `dual_request_schemas_differ` 记 `note_unsupported`；`bundle_monitor_has_pks`。
   - `queries.rs`：`slot_is_bound_approval` 对未追踪 `callerResource` 统一记 `note_unsupported`，覆盖决策与非决策审批签名；`entity_in_trusted_orgs_smt` 基于 `ValidatorSchema` 检查缺失 `ancs`/`attrs`/实体字面量。
   - `encoder/clock_monitor.rs`：`combo_respects_same_mirror_source` 覆盖未追踪同源字段；`ComboFieldFacts.eq_params` 与 `combo_fixes_partition_key_on_side` 抑制已由 `EqParam` 覆盖的 `pk` 子集单侧掩码。
   - `tier.rs`：单侧与双侧 `has_pks` 统一按 `can_localize_global` 门控。
   - `perimeter.rs`：`resolve_quota_weight_field` 优先按 `.dwschema` 日志字段与 `EventPinRoot::Context` 别名 pin 解析 `weight_field`。

### 10.5 最终验证结果与测试分组

最终验证时间 `2026-12-07T17:22:36+08:00`。

1. `rustfmt --edition 2024 --check`：所有本次修改文件通过（0 差异）。
2. `CVC5=/home/lius/.local/bin/cvc5 cargo clippy --workspace --all-targets --locked -- -D warnings`：0 warnings（`2.39s`）。
3. `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked --no-fail-fast`：单次完整退出码 `0`（总耗时 `1m13s`），合计 **`307 passed, 0 failed, 2 ignored`**（较 `3df5754` 新增 `+68` 项测试）。

| 测试目标 | 通过数 / 失败数 / 忽略数 | 耗时 |
| --- | --- | ---: |
| `dogwood-owl` lib | `63 / 0 / 0` | `9.05s` |
| `dogwood-owl` main | `0 / 0 / 0` | `0.00s` |
| `phase4_e2e_and_properties` | `13 / 0 / 0` | `0.64s` |
| `phase5_benchmarks` | `1 / 0 / 1` | `0.07s` |
| `phase5_differential_fuzz` | `5 / 0 / 1` | `7.28s` |
| `sa_stratified_abstraction` | `13 / 0 / 0` | `0.75s` |
| `temporal_analyzer_acceptance` | `10 / 0 / 0` | `2.95s` |
| `dogwood-symcc` lib | `187 / 0 / 0` | `35.20s` |
| `integration_and_diff` | `15 / 0 / 0` | `7.40s` |
| Doc-tests（`dogwood_owl` / `dogwood_symcc`） | `0 / 0 / 0` | — |

### 10.6 改动统计、延后范围与剩余 Minor

1. 代码改动统计（相对 `3df5754`，不含工作日志文档）：`22 files changed, 23565 insertions(+), 7027 deletions(-)`。
2. `Cargo.toml`、`Cargo.lock`、`crates/*/Cargo.toml`、`../cedar-owl`、`../dogwood` 均无改动。
3. 既有明确延后范围（保持不变）：
   - `crates/dogwood-symcc/src/encoder/parikh.rs` 自动 AST 路由（保留为已验证公开库模块）。
   - `DecodedCedarState` 中的 Cedar v4 实体 `tags` 解码（`dogwood-language` v1.2.0 `EntityRecord` 无 `tags` 字段）。
4. 剩余非阻塞 Minor 备注（来自 Pass 4b）：
   - `verifier.rs:7664-7670` 与 `7989-8064` 提前返回 `Unknown` 后的不可达 `if schemas_differ` 分支。
   - `verifier.rs:8154` 重复调用 `dual_request_schemas_differ(ctx)`。
   - `clock_monitor.rs:2800-2824` `(FieldChoice::OtherPresent, untracked)` 联合实体枚举耗尽检查。

## 11. 面向 arXiv/CAV 标准的深度审查、六路并行修复、实测基准刷新与独立签收（2026-12-07 — 2026-12-08）

### 11.1 基线与评审流程记录

- 基线提交：`7299c156011695fb1499dcacad23196cf57db485`（短哈希 `7299c15`，`origin/master` 干净工作树；工具链 `rustc 1.98.0` / `cargo 1.98.0` / `cvc5 1.4.2` Linux `x86_64`）。
- 评审代理执行记录：
  - `4e8251c4` 与 `08e528cd`（`Professor`，`codex/gpt-6.2-sol`，`max`）：分别在第 34 步与第 38 步因 OpenAI 服务端网络安全风险拦截（需 Daybreak 权限）中止。
  - `886c2cb4`（`Professor`，`codex/gpt-6.2-astra`，`xhigh`）：零拦截执行 104 步只读审查后触发 Codex 5 小时额度上限（重置时间 `2026-12-08 02:39+08:00`），产出 3 条已核实核心线索（`tier.rs` 逐叶 `next_let_id` 归零导致跨叶特征坍缩、`sa/ceiling.rs` 接受 `SigmaKind::Zero` 导出红线、`witness.rs` `LiveUpdate { switch_at }` 短迹截断提前切换）。
  - `19c3b193-38f5-4608-a3f5-38a2e4e8cff0`（`Associate Professor`，`antigravity/gemini-4-carbon-high`）：执行 357 步只读审查（完成于 `2026-12-07 22:44:33+08:00`），承接上述 3 条线索及探针 D/E/F，输出完整 8 节评审报告并附带自审勘误增补（更正 `P0-5`、新增 `P0-11`、`P0-12` 与 `P4-7`），全文归档于 `docs/worklog/arxiv-prof-review-7299c15.md`（416 行）。

### 11.2 六路互不交叠并行工作包（`P-A`..`P-F`）

使用 6 名 `Worker`（`antigravity/gemini-4-neon-xhigh`，`modeId: full-access`）按严格零交叠文件集合并行实施（预冻结跨文件公开接口契约，各 Worker 禁跑 `cargo` 仅做 `rustfmt --edition 2024 --check`）：

- **`P-A`（`21d54a01`）**：`tier.rs`、`classifier.rs`、`encoder/tier01.rs`、`encoder/tier2.rs`
  - 修复 `P0-1`：移除逐叶 `next_let_id` / `"let#{id}"`，引入长度前缀单射标签 `letexpr(<var>,<expr_key>)`（与 `str(...)`、`var(...)` 严格不交）；`classifier.rs` 在 `collect_agg_body` 与 `decompose_predicate_atoms` 中递归传播并代入 `let_env`。
  - 修复 `P0-8` / `P0-12`：新增 `ProofScope::{is_domain_narrowed, is_unbounded_global_proof, is_bounded_or_unbounded_proof_without_narrowing}`；`ComparisonReport` 新增 `inconclusive: bool` 与 `all_proved_allowing_bounded()`，仅在全部环境满足无界全局证明（非 `Tier3BoundedK`、完备 `BoundCertificate`、未域收窄、非 `ContractOverApprox`）时置 `passed = true`。
  - 修复 `P0-4`（分类侧）：`LiveUpdate { switch_at >= 1 }` 禁用双侧 `Tier0ZeroHistory` 直通。
  - 修复 `P1-2`：`classify_bundle` 自动构建 `build_schema_universe` 并透传给 `BapaDistinct` 与 `PropositionalClockMonitor`；`classify_bundles_pair_for_query` 接入双侧 `BapaDistinct`。
- **`P-B`（`2ae2829f`）**：`encoder/mod.rs`、`encoder/rhai_compiler.rs`、`encoder/bapa_distinct.rs`、`encoder/clock_monitor.rs`、`encoder/parikh.rs`、`bundle.rs`
  - 修复更正版 `P0-5`：`provider_impl_identity` 改为长度前缀规范编码，对 `Implementation::Rhai` 仅编码 `rhai_script()` 正文（忽略 `script_file`、`annotations` 与未调用 `methods`）；`bundle_env_provider_tier` 将外部 `implementation: None` 标为 `ProviderModelTier::ContractOverApprox` 且优先级高于 `UninterpretedCongruence`。
  - 修复 `P0-6`（`BAPA-1`/`BAPA-2`）：新增 `analyze_bapa_distinct_leaves_with_mirror`（3 参 `analyze_bapa_distinct_leaves` 保守委托 `MirrorMode::Strict`），拒绝 `Strict` 下与分区键/约束字段同 `EffectiveMirrorSource` 的自由匿名池编码；`template_slots` 改按 `(sig_idx, non_key_pred_bits, has_key_field)` 建槽并对 `!has_key_field` 断言 `(not kpres)`；入口无 panic 校验 `MAX_BAPA_BASIC_CLASSES`。
  - 修复 `P0-7`（`CM-1`）与 R4 备注 3：`clock_monitor.rs` 将未追踪 `side_partition_keys` 纳入同源镜像组隐式固定锚点；`OtherPresent` 补齐 `sorts_have_common_value_outside` 未追踪窄封闭枚举交集检查。
  - 修复 `P0-9`（桥接侧）：`emit_dual_side_cedar_bridge` 与 `emit_shared_entity_store_bridge` 补齐有界 BFS 派生实体 `attrs`/`ancs` 桥接与 Ackermann 同余，超限或开放实体集合记入 `note_unsupported`；同 Schema 下 `lhs`-only 祖先 UUF 放行（`rhs`-only 与跨 Schema 保持阻断）。
  - 修复 `P0-10`（标签侧）：`bundle.rs` 折叠空 `tags`，残留 `tagKeys[`/`tagVals[` UUF 降级 `Unknown`。
  - 修复 `PARIKH-1..3`（`parikh.rs` 保持独立库未自动路由）与 `P4-6`（`entity_eid_smt` 收缩为 `pub(crate)` 并拒绝 `> 0x2FFFF`）、`P4-7`（跨 debug/release 统一 `MAX_PARSE_DEPTH = 16`）。
- **`P-C`（`6b0cf67c`）**：`encoder/tier3.rs`、`witness.rs`、`verifier.rs`、`queries.rs`、`session.rs`、`solver.rs`、`sexpr.rs`
  - 修复 `P0-4`：`witness.rs` 改为 `(switch_at < events.len()).then_some(switch_at)`；`tier3.rs` 断言 `slots[switch_at - 1].active_var`；`verifier.rs` 禁用 `switch_at >= 1` 单步 SAT 捷径、拦截 `history_k < switch_at`、补齐 `0 <= m < switch_at` 切换前 `Disjoint` 检查及单侧环境双流回放。
  - 修复更正版 `P0-5`：`provider_fields_same_eval` 忽略 `script_file`/`annotations`/未调用方法；外部无实现 Provider 统一映射 `ContractOverApprox` 与 `SymbolicSat`。
  - 修复 `P0-9`（`W1`/`W2`）：`decode_cedar_state` 以三色 DFS 破除祖先环；`eval_unary_bool` 支持 `<Sort>_eid` 选择器、多元 `=` 与 `distinct`。
  - 修复 `P0-10` 与 `P4-4`：`solver.rs::capture_cedar_block` 捕获 `EncodeStringFailed` 降级 `Unknown`；`ReplayVerifier` 入口校验 `config.clock`；`HostStrict` 报错清空 `determining_rules`。
  - 修复 `P1-2` 与 `P4-1/2/5/6`：接入双侧 `BapaDistinct`、`Decimal` `PointRefined` CEGAR、删除 R4 不可达 `if schemas_differ` 死分支与重复计算、`session.rs`/`solver.rs` 剥离行内 `;` 注释并查询 `(get-info :reason-unknown)`、`entity_literal_smt` 拒绝 `> 0x2FFFF`。
  - 集成新增：`verifier.rs::try_prove_dual_tier2_single_slot_agg_equiv`（双侧单槽可加聚合等价归纳快路径）。
- **`P-D`（`3db104eb`）**：`sa/mod.rs`、`sa/ceiling.rs`、`sa/static_lattice.rs`、`sa/single_parent.rs`、`sa/enhancements.rs`、`sa/engine.rs`、`sa/types.rs`
  - 修复 `P0-2`：新增 `CeilingExportOptions` 与 `export_ceiling_with_options`，默认 4 个导出函数拒绝 `SigmaKind::Zero`、非全局 `proof_scope` 与未显式授权的 `single_parent_axioms`；`project_cond_to_may` 针对有界/收窄 `proof_scope` 降级证书。
  - 修复 `P0-3`：极性敏感 `guard_bool` + `is_syntactic_desugared_order_relop`（区分 `>=`/`>` 与显式 `!`）。
  - 修复 `P1-2` 与 `P2-5..7`：`validate_single_parent_types`、全包单次 strict 校验、复用 `env_bundle.symenv()`、跨 `Zero`/`Cond` 共享 `EnvCustomQuerySession`、反链固定维位掩码预过滤与 M2 互斥并入持久会话；保留全部 `Box::pin(...)` 并新增 `Box::pin(summarize_stateful_env_all_tiers(...))`。
- **`P-E`（`e23ba88c`）**：`perimeter.rs`、`cli.rs`、`report.rs`、`lib.rs`
  - 修复 `P0-8` / `P0-12` / `P0-2` / `P0-4`：四维边界统一经 `is_global_proof` 产出未决告警并置 `clean = false`；CLI 新增 `--allow-bounded-bmc`（默认 `false`，且开启后仍拒绝域收窄与 `ContractOverApprox`）与 `--allow-single-parent-assumptions`；拦截 `--summary-mode zero` 配 `--export-ceiling`/`--export-static-ceiling`；`check-disjoint` 拒绝 `--update-mode live`；`check-equivalent` 增加 `--new`/`--old` 别名；`report.rs` 消除 `PASS` 与 `[INCONCLUSIVE]` 同行冲突。
  - 修复 `P1-2` 与 `P2-1..4`：缺陷 #4 剥离全部时序 `permit` 且在 `full_shadow` 下仍扣除 `static_exemptions`；以线性 `O(|M_r|)` 自由 `Term::Var(Bool)` 替换取代 `O(2^k)` 树复制与 6/8 叶硬截断；缺陷 #1/#2/#4/#5 复用持久化会话与预编译 `Term`；外提网络边界 `Allow` 查询并排除 `context.output.*`；`action_spec_matches` 兼容 `::request`/`::response` 并校验存在性；剥离 `trusted_org_attr` 前导 `"principal."`。
- **`P-F`（`985c371a`）**：`docs/specs/math-model.md`、`crates/dogwood-owl/tests/phase5_benchmarks.rs`、`crates/dogwood-owl/tests/phase5_differential_fuzz.rs`
  - 同步 `math-model.md`（657 行）：对齐 Theorems 1–8、`QueryDomain`、六值 `GreenlightVerdict`、`LiveUpdate`、`PlatformContractConfig`、`ParikhTerminal` 未自动路由边界、`project_cond_to_may` 与 `ceiling.rs` 契约。
  - 扩充 `phase5_benchmarks.rs`：保留 `01`..`10`，新增 `11`..`18` 八组基准与 `A1`..`A9` 九维消融。
  - 扩充 `phase5_differential_fuzz.rs`：扩展为 `F1`–`F8` 八族 6,400 迹与四重健全性神谕（含跨引擎 `cedar_policy::Authorizer` 红线核验与跨层 BMC 一致性）。

### 11.3 关键实证发现与工程经验

1. **`P0-11`（`rhai 1.27.0` 只读 `StrMethod` 64 KiB 上限）经实时差分实证推翻**：`19c3b193` 勘误依据 `func_call.rs:654-656` 推测 `s.len()` 等只读方法会在大于 65536 UTF-8 字节输入上抛 `ErrorDataTooLarge`。F7 差分测试与源码交叉核验表明，`string_more.rs:191,536,567,596` 四个函数（`len`/`contains`/`starts_with`/`ends_with`）首参均为不可变 `string: &str`（`is_method_call() == false`），`func_call.rs:580-585` 先由 `ArgBackup` 将 `args[0]` 切换为克隆副本，随后 `rhai_codegen-3.3.0/src/function.rs:749` 执行 `core::mem::take(args[0]).into_immutable_string()` 将 `*args[0]` 清空为 `Dynamic::UNIT`，故 `func_call.rs:655` 实际度量的是零字节 `Dynamic::UNIT`。原生 `Authorizer` 对 `"a".repeat(65_537)`、`"中".repeat(21_846)`（65,538B）与 `"😀".repeat(16_385)`（65,540B）全部返回 `Allow` 且零报错；随即撤回 `rhai_compiler.rs` 中的 `ovf_err` 公理以免引入反向 `ReplayMismatch`，并保留脚本字面量 `RHAI_MAX_STRING_SIZE = 65_536` 与 F7 实测回归锁死该语义前提（同步更新 `math-model.md` 定理 6）。
2. **`cvc5 1.4.2` 8-Exabyte 字符串 `witness` 模型陷阱**：`RhaiStrMethod::Len` 原先编码 `(ite (> (str.len bs) i64::MAX) i64::MAX (str.len bs))`，导致 `cvc5 1.4.2` 在 `s.contains("ALERT") && s.len() >= 5` 上选入大于 `2^63 - 1` 分支并输出超 `--strings-model-max-len=65536` 的 `(str.++ (witness ...) "ALERT")` 项，引发 `context.input.prompt` 解码缺失。因 64 位 Rust 分配器保证所有 `String` 满足 `chars().count() <= len() <= isize::MAX == i64::MAX`，改为直接断言 `(<= (str.len bs) i64::MAX)` 后 `cvc5` 毫秒级产出 `"ALERT"`。
3. **`cedar-policy-core 4.14.0` 比较算符去糖对 `ceiling.rs` 极性的影响**：Cedar 解析器将 `a >= b`、`a > b`、`a != b` 分别去糖为 `!(a < b)`、`!(a <= b)`、`!(a == b)` 并保留原始 `source_loc`。仅按 AST `UnaryOp::Not` 翻转极性会同时破坏正向 `context.opt >= 20` 与负向 `!(principal.level > 5)`；通过 `is_syntactic_desugared_order_relop` 检查 `source_loc().snippet()` 首字符是否为 `!`，兼顾全部比较极性与 `Entities::empty()` 过近似安全。
4. **异步大栈帧触发 Cedar `recursion limit reached`**：`summarize_stateful_env_all_tiers` 在 2 MiB debug 线程栈上触及 `stacker::remaining_stack()` 下限导致 `part_a_10d` 失败，经 `Box::pin(...)` 装箱后恢复通过。
5. **单槽可加聚合等价归纳加速（大于 `60s` 超时 -> 亚秒级）**：`Global`（带 `pin`）与 `Partitioned` 等价校验 `c4g == c4p` 因 `ExistsCountFinite` 上界 `full_slots_j = 16` 在 `cvc5` 中触发大于 `60s` 超时；新增 `try_prove_dual_tier2_single_slot_agg_equiv` 复用 `Tier2SideCx::single_event_agg_contrib` 在单符号槽上证得每事件贡献恒等，再以 0 槽 Cedar 帧完成无界归纳证明。
6. **外部 `implementation: None` Provider 的 `Ok` 回放诚实性**：本地 `ReplayVerifier` 以 `resolver = None` 执行时，缺失实现触发的 fail-closed `Deny`/报错会意外满足 `check_always_allows`、`check_never_errors` 或双侧 `Deny` 期望而被误标 `VerifiedReplay`（由 `Engineer` Pass 1 独立发现）；须在全部 `Ok` 回放分支统一降级为 `SymbolicSat (ContractOverApprox)`。
7. **多代理并行与跨模型复核实践**：`codex/gpt-6.2-sol` 在本仓触发服务端网络安全门禁，`codex/gpt-6.2-astra` 零误拦截（受 5h 额度限制），`antigravity/claude-opus-5-5`（`Engineer`）可承担跨模型家族独立只读审查签收；六路并发 `Worker` 预冻结公开接口契约且不在子代理内跑 `cargo`，30 文件首次合入仅出现 2 处编译错误且 `rustfmt` 零差异。

### 11.4 独立只读审查签收（`Engineer` `b28f73cb`，`antigravity/claude-opus-5-5`）

- 归档文件：`docs/worklog/engineer-arxiv-signoff.md`（98 行，含 Pass 1 与 Pass 2 原文）。
- Pass 1（`2026-12-08T00:47:42+08:00`）：`NEEDS FIXES` — 16/17 项清单通过（含独立核实 `P0-11` 推翻与 `try_prove_dual_tier2_single_slot_agg_equiv` 健全性），检出 1 项 Major（`P0-5` `ContractOverApprox` 在 `Ok` 回放分支误标 `VerifiedReplay`）与 10 项非阻塞 Minor。
- 修复与二轮复核：在 `verifier.rs` 7 处与 `queries.rs` 3 处 `Ok` 回放分支统一补入 `ContractOverApprox -> external_provider_symbolic_sat` 门禁，同步修复 Minor #5（`tier.rs` `ProofScope::merged` 将 `ContractOverApprox` 排序高于 `UninterpretedCongruence`）与 Minor #8（Frame 2 不变式注释），并扩展 `p0_5_external_provider_yields_contract_over_approx_and_symbolic_sat` 覆盖 `check_always_allows_impl`、`check_never_errors_impl`（含溢出变体）与 `compare_bundles(..., Implies)`。
- Pass 2（`2026-12-08T00:55:28+08:00`）：**`PASS`**（0 Critical、0 Major、27 个已改动生产源文件非测试区 0 新增 `unwrap`/`expect`/`panic!`/`todo!`/`unimplemented!`）。

### 11.5 验证结果与实测基准工件

- `rustfmt --edition 2024 --check`（全部已改动 `.rs` 文件）：通过（0 diff）。
- `CVC5=/home/lius/.local/bin/cvc5 cargo clippy --workspace --all-targets --locked -- -D warnings`：通过（0 warnings，`2.29s`）。
- 最终单遍 `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked --no-fail-fast`：**`353 passed, 0 failed, 2 ignored`**（总计 `1m19.93s`，较 `7299c15` 净增 `+46` 项测试）：

| 测试目标 | 结果（pass / fail / ignored） | 耗时 |
| :--- | :--- | ---: |
| `dogwood-owl` lib | `77 / 0 / 0` | `8.99s` |
| `dogwood-owl` bin (`main.rs`) | `0 / 0 / 0` | `0.00s` |
| `phase4_e2e_and_properties` | `13 / 0 / 0` | `0.60s` |
| `phase5_benchmarks` | `1 / 0 / 1` | `0.26s` |
| `phase5_differential_fuzz` | `8 / 0 / 1` | `18.57s` |
| `sa_stratified_abstraction` | `13 / 0 / 0` | `0.74s` |
| `temporal_analyzer_acceptance` | `10 / 0 / 0` | `2.87s` |
| `dogwood-symcc` lib | `216 / 0 / 0` | `34.48s` |
| `integration_and_diff` | `15 / 0 / 0` | `7.59s` |
| Doc-tests（`dogwood_owl` / `dogwood_symcc`） | `0 / 0 / 0` | `0.00s` |

- Release 18 基准 + 5 条缩放曲线 + `A1`–`A9` 消融（`cargo test --release --locked -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture`，`592.76s`，`1 passed`），刷新写入 `docs/benchmarks/phase5-benchmarks.json` 与 `docs/benchmarks/phase5-benchmarks.md`：
  - `A3` 惰性槽位加宽 vs 一步满额：`09a` `384.403 ms -> 34.864 ms`（`11.0x`），`14_2cat` `843.278 ms -> 29.841 ms`（`28.3x`），`14_6cat` `3403.340 ms -> 42.521 ms`（`80.0x`）。
  - `A4` `ConvexBox` vs `IntegerCone` 完备槽数：`09a` `536 -> 16`（`33.5x`），`14_2cat` `250 -> 32`（`7.813x`），`14_6cat` `468 -> 88`（`5.318x`）。
  - `A6` Frobenius 环加速窗口尺度不变性（`W` 位于 `10s` 至 `86400s`）：`accel_on` 保持 `0.021–0.040 ms`，`accel_off` 由 `0.067 ms` 线性增至 `103.780 ms`（`86400s` 下 `4942x`；端到端 MFA UNSAT `8.839–12.506 ms`）。
  - `A9` `BapaDistinct` 去数阈值不变性（`N` 取 `2, 5, 10, 25, 50, 100`）：`bapa_sat` 稳定于 `372.802–374.909 ms`，`bapa_unsat` 稳定于 `8.211–12.023 ms`。
  - `A2` 10d 三层共享会话 + 核引导 + 零查询投影：`271.740 ms -> 207.811 ms -> 129.574 ms`（`2.10x`）。
- Release 6,400 迹差分模糊测试（`cargo test --release --locked -p dogwood-owl --test phase5_differential_fuzz -- --ignored --nocapture`，`17.59s`，`1 passed`，种子 `0x5a5e2026d0600f05`），刷新写入 `docs/benchmarks/phase5-fuzz-summary.json`：
  - 总计：`6,400` 迹（`F1`–`F8` 各 `800` 迹）、`52,622` 已提交事件、`236` 次求解调用、`48/48` `VerifiedReplay` 见证、`3,792` 次跨引擎 `cedar_policy::Authorizer` 红线核验（`0` 失配）、`10` 次跨层 BMC 核验（`0` 失配）、`0` 健全性失配、`0` 不可复现见证。
  - 各片段实测覆盖：`FlatMultiplicity`（`16`）、`SmallTraceMem0`（`1`）、`Tier3BoundedK`（`2`）、`DecimalProviderEUF`（`1`）、`DecimalProviderUnknown`（`1`）、`PropositionalClockMonitor`（`4`）、`BapaDistinct`（`5`）、`PureCompiledSmt`（`5`）、`ClosedEnumExhaustive`（`1`）、`LiveUpdate`（`4`）。

### 11.6 改动统计、延后范围与剩余非阻塞 Minor

- 相对 `7299c15` 改动统计（不含本工作日志）：`34` 个已跟踪文件修改（`23108 insertions(+), 5815 deletions(-)`），新增 2 份归档审计文档（`docs/worklog/arxiv-prof-review-7299c15.md`、`docs/worklog/engineer-arxiv-signoff.md`）。
- 边界守恒：`Cargo.toml`、`Cargo.lock`、`crates/*/Cargo.toml`、`../cedar-owl`、`../dogwood` 均未改动。
- 明确延后范围：`encoder/parikh.rs` 保持独立验证库未接入自动 AST 路由；`DecodedCedarState` 不解码 Cedar v4 实体 `tags`（受限于 `dogwood-language` v1.2.0 `EntityRecord` 无 `tags` 字段）。
- 剩余非阻塞 Minor（来自 `Engineer` Pass 1，Pass 2 维持非阻塞）：
  1. 嵌套 `let` 规范键长度无上限（`tier.rs:1411`、`classifier.rs:893`），约 35 层深嵌套存在指数膨胀风险。
  2. `W1` 种子集包含足迹外 `context` 实体（`witness.rs:1230-1237, 1373-1407`）。
  3. `validate` 静态缺陷遇到有界/域收窄 `Proved` 仅记录警告仍返回 `EXIT_OK`（`perimeter.rs:801-808`、`cli.rs:705-706`）。
  4. `CedarRaw` 模式下红线导出未拒绝无守卫立方体（`ceiling.rs:889-893, 972-975`）。
  5. `clock_monitor.rs:2755` 单元素分区键 `count_distinct` 缺少独立回归单测。
  6. `sa/types.rs:504` 未折叠 tag UUF（过近似）。
  7. `queries.rs:7187-7234` 配额竞态回放未调用 `ReplayVerifier` 时钟检查（由 `queries.rs:6192-6199` 闭桶约束保证不可达）。
  8. 杂项：`solver.rs:765` 单次路径备注、基准 provenance 记录基线 `7299c15`（采样自提交前工作树）、基准 16 行未显式列出 `inconclusive=true`、`export_ceiling` 与 `project_cond_to_may` 接受 `proof_scope: None`（仅预算截断 `TOP` 立方体路径产生）。

## 12. 第二轮 Professor（codex/gpt-6.2-astra）增量落盘审查、四路并行修复与独立签收（2026-12-08）

### 12.1 基线与增量落盘评审过程

- 基线提交：`b68128c1c8ab71a34ce7fa0bb138222bb8cd423a`（短哈希 `b68128c`，第一轮 `P0`–`P4` 修复与第 11 节工作日志推送至 `origin/master`，共 37 文件 `+23733 / -5820`）。
- 增量落盘机制：Codex 额度恢复后，派出 `Professor` 代理（`codex/gpt-6.2-astra`，`thinkingOptionId: xhigh`，`98243448-4a14-44ec-ba5e-3ebf9244e890`；避开两次触发服务端风险门禁的 `gpt-6.2-sol`），按健全性优先级依次审查 10 条路线，并预先初始化 `docs/worklog/professor-review-b68128c.md` 作为唯一可写文件，强制每发现一条候选/已核实问题或每完成一条路线即刻 `cat >>` 追加检查点。
- 执行结果：共执行 225 步后于 `2026-12-08T01:14:16+08:00` 触及 Codex 用量上限（`06:03` 恢复），因实时增量落盘，全部 10 条审查路线检查点与 14 条发现（`R2-01`–`R2-14`，180 行、32,496 字节）完整保留且未触碰任何源码文件。中止前最后排查的 `rhai-1.27.0` `Bool`/`String` 序比较经对照 `rhai-1.27.0/src/func/builtin.rs:351-389` 确认与 `rhai_compiler.rs` 一致（无新增缺陷）。
- 核实结论：14 条发现全部属实（0 误报），含 **3 条 `P0-Soundness`**（`R2-03`、`R2-04`、`R2-07`）、**8 条 `P1-Precision-or-API`**（`R2-02`、`R2-05`、`R2-06`、`R2-08`、`R2-09`、`R2-12`、`R2-13`、`R2-14`）与 **3 条 `P3-Paper-Math-Gap`**（`R2-01`、`R2-10`、`R2-11`）。

### 12.2 四路互不交叠并行修复包（`R2-A`..`R2-D`）

预冻结跨文件公开接口契约后，并行派出 4 名 `Worker`（`antigravity/gemini-4-neon-xhigh`，`modeId: full-access`，禁跑 `cargo` 仅做 `rustfmt --edition 2024 --check`），17 个文件**首次合入即零错误零警告通过 `clippy`（`7.42s`）与 `rustfmt`**：

- **`R2-A`（`1650cc1c`）**：`config.rs`、`tier.rs`、`classifier.rs`、`encoder/bapa_distinct.rs`、`witness.rs`、`sexpr.rs`
  - `R2-04`（`P0-Soundness`）：`config.rs` 导出 `DEFAULT_MAX_PHYS_HISTORY: u64 = (1u64 << 62) - 1` 并加 64 位编译期断言 `size_of::<dogwood_language::Event>() >= 4`；`tier.rs` 新增 `ProofScope::is_phys_history_restricted()` 并在 `is_unbounded_global_proof()` 中强制 `!self.is_phys_history_restricted()`（保留 `is_bounded_or_unbounded_proof_without_narrowing` 兼容 `--allow-bounded-bmc`）。
  - `R2-01`（`P3`）：在 `bapa_distinct.rs` 导出 `pub(crate) fn canonical_same_mirror_source_groups`，在 `classifier.rs` 新增 `derive_proven_sum_field_bounds_with_universe_and_mirror`（无 `mirror` 参数接口保守默认 `MirrorMode::Strict`），凡 `MirrorMode::Strict` 下同镜像源组大小 `>= 2` 与 `sum_fields_per_sig` 相交即调用 `st.reject_box(...)` 安全回退至 `IntegerCone`（同时消除双求和字段对角耦合与兄弟字段非凸谓词空洞）；`tier.rs` 透传 `config.mirror`。
  - `R2-03`（`P0-Soundness`）：`analyze_bapa_distinct_leaves_with_mirror` 对所有 `valid_sides.len() >= 2` 的活跃历史签名统一校齐 `side_event_ok(..., None)`：将差异非键 `side_required_fields` 与（`mirror != Unchecked` 时）`side_pins` 切分为 `FieldPresent` 原子（字段不在 `sig.fields` 或 `universe.tracked_fields` 时返回 `None`），对差异 `side_field_sorts`（规范无序实体类型集比较）、`side_enum_entities` 及 `Strict` 下差异 `same_mirror_source_groups`（大小 `>= 2`）返回 `None` 安全回退 `Tier3BoundedK`。实证复现 `Professor` 的 `badge?: String` vs `badge: String` `Disjoint` 反例，现产出 `VerifiedReplay` 反例而非伪 `Proved`。
  - `R2-02`（`P1`）：新增 `BapaMaterializedResult::InvalidModel(String)`；`materialize_bapa_events` 全面替换为严格 `try_read_u128` / `try_read_bool` / 键值解码并缓存首遍解码结果，彻底消除静默 `.unwrap_or(0)` 与 `.is_some_and(...)`；`witness.rs` 将 `InvalidModel` 传播为 `Err(Error::Serialization(...))`。
  - `R2-08`（`P1`）：`sexpr.rs::parse_single_sexpr` 解析后跳过空白与注释并强制校验 EOF，拒绝 `() )` 与 `() (x)` 等尾部未消费内容。
- **`R2-B`（`4cc89e15`）**：`encoder/clock_monitor.rs`、`encoder/parikh.rs`
  - `R2-05`（`P1`）：新增二补码 256 位有符号整数 `WideInt`（`hi: i128, lo: u128`）与 `DbmCloseOutcome { Closed, Empty, ArithmeticOverflow }`；`IntDbm::try_close` 在拷贝缓冲上先走 `i128` 快路径，遇溢出无缝切换精确 `WideInt` Floyd–Warshall 闭包（精确识别负环为 `Empty`、忽略冗余较大候选、仅当最终规范项超出 `[MIN_FINITE, MAX_FINITE]` 时在不破坏/不标空 `self.entries` 下返回 `ArithmeticOverflow`）；`BranchCollector` 与全部 DFS/BFS/不变式校验点将 `ArithmeticOverflow` 传播为 `ResourceCapped` / `false`（降级 `Unknown`），不再静默跳过后继区。
  - `R2-09`（`P1`）：`parikh::stratify_by_buckets` 改为返回 `Result<ParikhAutomaton, String>`，以 `num_base_states.checked_mul(r)` 阻断状态积溢出/回绕。
  - `R2-12`（`P1`）：在 `validate_parikh_automaton`、`encode_parikh_image` 与 `reconstruct_eulerian_trail` 统一拒绝重复 `ParikhEdge::id`。
  - `R2-13`（`P1`）：新增 `ParikhTrailResult::UnrepresentableFlow(String)`，在 `reconstruct_eulerian_trail` 中以精确无符号 256 位 `U256` 先完整校验端点、唯一 ID、Kirchhoff 守恒、桶交接、可达性与接受态，再区分 `InvalidFlow`、`UnrepresentableFlow` 与精确 `OverBudget`。`parikh.rs` 保持独立库未自动路由。
- **`R2-C`（`c0e59f47`）**：`sa/types.rs`、`sa/engine.rs`、`sa/enhancements.rs`、`sa/ceiling.rs`、`perimeter.rs`、`cli.rs`
  - `R2-06`（`P1`）：`project_cond_to_may` 将 `has_unbounded_scope` 改为 `.is_some_and(ProofScope::is_unbounded_global_proof)` 并新增 `MISSING_PROOF_SCOPE_PROJECTION_NOTE`；`export_ceiling_impl` 仅在 `is_syntactic_top_over_approx(summary)`（截断且保留无约束 `TOP` `BudgetCappedOverApprox` 立方体）时放行 `proof_scope: None`（并加 `// NOTE (syntactic-top)` 注释），拒绝一切受限缺失作用域摘要，同时在 `Err` 诊断中输出 `max_phys_history`。
  - `R2-14`（`P1`）：`project_cond_to_may` 移除 `w.verdicts.is_empty() ||` 豁免，要求 `!w.verdicts.is_empty()` 且全部判决为 `DecisionKind::Allow`。
  - `R2-07`（`P0-Soundness` for Theorem 8(2)）：`AccessSummaryResult` 新增向后兼容字段 `required_entity_attr_has_tests: Vec<String>`（`#[serde(default, skip_serializing_if = "Vec::is_empty")]`）；`CeilingExportOptions` 新增 `require_partial_store_soundness: bool`（默认 `false`）；`ceiling.rs` 实现 `collect_required_entity_attr_has_tests` / `_for_env`（递归扫描 `HasAttr` 与展开 `ExtHasAttr`，排除顶层 `Var::Context` 与纯上下文记录链，捕获 `principal`/`resource`/`context.user`/`context.rec.user` 等对 Schema 必填实体属性的 `has` 检查）；`engine.rs` 在全部 6 处 `AccessSummaryResult` 构造点填充并在 `enhancements.rs` 透传；`export_ceiling_impl` 在 `require_partial_store_soundness == true` 时返回 `Err`，默认模式下输出 `// DOMAIN-NOTE (TypedImageDomain only)` 头部注释；同步更新 `cli.rs` 字面量。
  - `R2-10`（`P3`）：更新 `perimeter.rs::project_leaves_linear` 文档注释，如实区分 `O(|M_r|)` 记忆化 DAG 节点访问与 `O(k log k)` 有序映射查找及键名字符串比较开销。
- **`R2-D`（`01b0c86d`）**：`docs/specs/math-model.md`、`tests/temporal_analyzer_acceptance.rs`、`tests/sa_stratified_abstraction.rs`
  - 全面同步 `math-model.md` 对齐 `R2-01`..`R2-14`（含 `R2-11` 将定理 5 Frobenius 加速准确限定于单控制态自环 `post_ctrl == pre_ctrl` 并如实标注 `verify_unsat_invariant` 为共享普通后继转移的可执行 DBM 闭包校验；`R2-07` 在定理 8(2) 补充“无必填实体属性 `has` 检查”显式前提并给出 `!(principal has level)` 最小反例）。
  - 更新 `temporal_analyzer_acceptance.rs`（`max_phys_history = 42 / 0` 断言 `is_phys_history_restricted()` 与 `!is_unbounded_global_proof()`；`stratify_by_buckets(...).expect(...)`）与 `sa_stratified_abstraction.rs`（新增 `R2-07` 与 `R2-04` 端到端集成测试）。
- 集成微调：首遍测试仅 2 处失败——`sa::engine::tests::p3_witness_lifting_reduces_queries_and_preserves_exact_cover` 因 `AccessSummaryResult` 新增 1 个 `Vec<String>` 导致 debug 线程栈越界（在 `engine.rs` 为 `summarize_single_env_with_lattice` 与 `run_witness_lifting_phase` 补充 3 处 `Box::pin(...)` 解决），`bapa_distinct::tests::r2_03_dual_bapa_uniformity_guards_...` 改用 `b_unp.executable_leaves()` 排除 `b_pin` 自动下沉 `FieldEq` 干扰。

### 12.3 独立只读签收审查（`Reviewer` `570d76df`，`antigravity/gemini-4-carbon`，`high`）

- 先行派出的 `Engineer`（`55dd6859`，`antigravity/claude-opus-5-5`）在第 1 步触发第三方额度上限（约 3h34m 后恢复），随即切换由 `Reviewer`（`570d76df`，199 步只读审查）完成签收；全文归档于 `docs/worklog/reviewer-r2-signoff.md`（82 行、23,966 字节）。
- Pass 1（`2026-12-08T02:27:02+08:00`）：`NEEDS FIXES` — 13/14 项 `FIXED`、`WideInt`/`U256`/`Box::pin`/Hygiene 全部 `VERIFIED`，检出 1 项 Major（`R2-04` 消费者旁路：`classifier.rs::map_to_greenlight_verdict` 未检查 `scope.is_phys_history_restricted()` 且存在性 `NotVerified` 未校验 `is_unbounded_global_proof()`；`perimeter.rs` 告警与原因文案缺 `max_phys_history` 说明）与 2 项 Minor（`bapa_distinct.rs` 活跃匿名 Venn 池下零重数激活具名键缺失 `val_query_var` 时跳过 `avoid_keys`；`analyze_bapa_distinct_leaves_with_mirror` 仅检查 `sig.fields` 未检查 `universe.tracked_fields`）。
- 三处缺陷全部在 `classifier.rs`、`perimeter.rs`、`bapa_distinct.rs` 精确修复并补充回归断言。
- Pass 2（`2026-12-08T02:32:12+08:00`）：**`PASS`**（14/14 项 `FIXED`，0 Critical、0 Major、0 Minor 残留，非测试生产代码 0 新增 `unwrap`/`expect`/`panic!`/`todo!`/`unimplemented!`/`unreachable!`）。

### 12.4 关键实证发现与工程经验

1. **增量检查点落盘彻底解决高推理代理额度中断丢进度问题**：强制 `Professor` 在独立 `.md` 日志按路线与单条发现实时 `cat >>` 落盘，使其在 225 步触及额度时完整保留 14 条高信噪比发现（100% 属实、含 3 条跨模型漏检的 `P0-Soundness`）。
2. **多模型家族交叉审查的互补价值**：`R2-03`（双侧 BAPA 历史动作必填差异）、`R2-04`（`max_phys_history` 调低旁路全局证明）与 `R2-07`（`!(principal has level)` 在 `Entities::empty()` 下脱离 `TypedImageDomain` UNSAT）均穿透了第一轮 Gemini 与 Claude 审查，由 `codex/gpt-6.2-astra` 精准检出；随后 `gemini-4-carbon` 独立签收又进一步捕获 `map_to_greenlight_verdict` 旁路与 2 处库边界细节。
3. **`TypedImageDomain` UNSAT 剪枝与部分/空实体存储的本质界限**：`has` 存在性检查对缺属性/裸实体返回 `false` 而非抛错，故 `HostStrict` fail-closed 无法覆盖 `!(e has req_attr)`；必须在代码与论文定理 8(2) 中显式引入“无必填实体属性 `has` 检查”前提并提供 `require_partial_store_soundness` 导出门禁。
4. **全局证明谓词禁止手动复制**：`map_to_greenlight_verdict` 因手工复制 `ProofScope` 字段判断而在新增 `is_phys_history_restricted()` 后出现旁路，所有上层消费点应统一复用 `ProofScope::is_unbounded_global_proof()`。
5. **预冻结接口契约 + 零交叠四路并发的稳定性**：4 名 `Worker` 不跑 `cargo` 并发编辑 17 个文件，首次合入即 0 编译错误、0 `clippy` 警告、0 `rustfmt` 差异。
6. **异步状态机栈帧对结构字段增长极度敏感**：`AccessSummaryResult` 仅新增 1 个 `Vec<String>` 便在 2 MiB debug 线程栈上再次触发 Cedar `recursion limit reached`，大型 SA 异步入口均应默认 `Box::pin(...)`。

### 12.5 验证结果与改动统计

- `rustfmt --edition 2024 --check`（全部已改动 `.rs` 文件）：通过（0 diff）。
- `CVC5=/home/lius/.local/bin/cvc5 cargo clippy --workspace --all-targets --locked -- -D warnings`：通过（0 warnings，`2.28s`）。
- 最终 Pass-2 单遍 `CVC5=/home/lius/.local/bin/cvc5 cargo test --workspace --locked --no-fail-fast`：**`370 passed, 0 failed, 2 ignored`**（耗时 `1m23.413s`，较 `b68128c` 净增 `+17` 项第二轮回归测试，较 `7299c15` 累计净增 `+63` 项）：

| 测试目标 | 结果（pass / fail / ignored） | 耗时 |
| :--- | :--- | ---: |
| `dogwood-owl` lib | `81 / 0 / 0` | `9.03s` |
| `dogwood-owl` bin (`main.rs`) | `0 / 0 / 0` | `0.00s` |
| `phase4_e2e_and_properties` | `13 / 0 / 0` | `0.62s` |
| `phase5_benchmarks` | `1 / 0 / 1` | `0.26s` |
| `phase5_differential_fuzz` | `8 / 0 / 1` | `18.47s` |
| `sa_stratified_abstraction` | `14 / 0 / 0` | `0.75s` |
| `temporal_analyzer_acceptance` | `10 / 0 / 0` | `3.00s` |
| `dogwood-symcc` lib | `228 / 0 / 0` | `34.49s` |
| `integration_and_diff` | `15 / 0 / 0` | `7.34s` |
| Doc-tests（`dogwood_owl` / `dogwood_symcc`） | `0 / 0 / 0` | `0.00s` |

- Release 6,400 迹差分模糊测试复跑（`cargo test --release --locked -p dogwood-owl --test phase5_differential_fuzz -- --ignored --nocapture`，耗时 `17.73s`，总含编译 `52.53s`，种子 `0x5a5e2026d0600f05`）：`1 passed`，`6,400` 迹、`52,622` 事件、`236` 次求解、`48/48` `VerifiedReplay` 见证、`3,792` 次 `cedar_policy::Authorizer` 红线核验（`0` 失配）、`10` 次跨层 BMC 核验（`0` 失配）、`0` 健全性失配，刷新 `docs/benchmarks/phase5-fuzz-summary.json`。
- 相对 `b68128c` 改动统计（不含本工作日志）：`18` 个已跟踪文件修改（`3302 insertions(+), 387 deletions(-)`），新增 2 份归档审计文档（`docs/worklog/professor-review-b68128c.md`、`docs/worklog/reviewer-r2-signoff.md`）；`Cargo.toml`、`Cargo.lock`、`crates/*/Cargo.toml`、`../cedar-owl`、`../dogwood` 保持未改动。
- 既定延后边界不变：`encoder/parikh.rs` 保持独立验证库未自动路由；`DecodedCedarState` 不解码 Cedar v4 实体 `tags`（`dogwood-language` v1.2.0 `EntityRecord` 无 `tags` 字段）。
