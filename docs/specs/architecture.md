# Dogwood-Owl 系统架构与最小化工程契约

本规范冻结 `dogwood-owl` 的模块边界、依赖锁定、核心数据结构与阶段接口。全部设计严格对齐 [math-model.md](math-model.md) 与 [phase1-math-review.md](../reviews/phase1-math-review.md) 中的 M-1、M-2、M-3 及 m-1..m-4 要求。

## 1. Workspace 布局与依赖锁定

采用纯 Rust 双 crate Workspace，提供核心验证库、上层分析库与单二进制 CLI（对齐 `../cedar-owl` 工程形态，无前端组件）：

```text
dogwood-owl/
├── Cargo.toml                        # workspace 根配置与统一版本锁定
└── crates/
    ├── dogwood-symcc/                # 符号编译、四级求解、代理桥接与原生重放
    │   └── src/{lib,config,bundle,tier,solver,witness}.rs
    └── dogwood-owl/                  # 五维分层抽象、周界与缺陷诊断、CLI 入口
        └── src/{lib,main,report,sa,perimeter,cli}.rs
```

同进程零拷贝桥接严格锁定下列依赖（根 `[workspace.dependencies]` 统一声明，各子 crate 以 `workspace = true` 继承）：

| 依赖 | 锁定方式 | 职责 |
|---|---|---|
| `dogwood-language` | `path = "../dogwood/dogwood-language"` | 解析、宏展开、lowering、`Validator`、`Authorizer`、`temporal_ast` |
| `dogwood-ops` | `path = "../dogwood/dogwood-ops"` | `fail_closed` 裁决语义基线与宿主报告口径对齐 |
| `cedar-policy` | `"=4.14.0"` | 与 Dogwood 1.2.0 共享同一内存 `Schema` / `PolicySet` / `RequestEnv` |
| `cedar-policy-core` | `"=4.14.0"` | 静态 AST 检查、属性路径与 `ValidatorSchema` 查询 |
| `cedar-policy-symcc` | `version = "=0.8.0", features = ["experimental"]` | `CompiledSchema`、`SymEnv`、单规则/策略集编译与 `check_unsat_raw` |

## 2. 编译与缓存底座（落实 M-1、M-2、m-1）

### 2.1 运行配置 `AnalysisConfig`

`AnalysisConfig` 封装全局默认语义与求解预算，默认锁定生产网关严格模式（方案 2A）：

- `clock: ClockDiscipline`：默认 `Nondecreasing`，可切换 `Arrival`、`StrictTicks`。
- `mirror: MirrorMode`：默认 `Strict`，可切换 `Current`、`Unchecked`（直接映射 `dogwood_language::MirrorRule`）。
- `decision_mode: DecisionMode`：默认 `HostStrict`（$A_v^{\rm strict}=A_v^{\rm raw}\land\neg\mathrm{Err}_v$），可切换 `CedarRaw`（$A_v^{\rm raw}$）。
- `engine_mode: EngineMode`：默认 `Global`，可显式切换 `Partitioned`。
- `domain: QueryDomain`：默认 `TypedImageDomain`，可切换 `RequestDomain`、`SubmitDomain`。
- `tier2: Tier2Config`、`max_history_k: usize`、`replay_budget: ReplayBudget`、`solver_timeout_ms: u64`（默认 60000ms）、`cvc5_path: Option<PathBuf>`。

### 2.2 编译产物 `CompiledDogwoodBundle`

`CompiledDogwoodBundle::compile(lowered: LoweredPolicySet, config: &AnalysisConfig) -> Result<Self>` 承担唯一编译入口：

1. **前置校验门禁 [m-1]**：首先调用 `dogwood_language::Validator::new().validate(&lowered)`；任何校验错误立即中止并返回 `Error::DogwoodValidation`。随后遍历 `temporal_fields()` 与 `nonrelativized_temporal_fields()`，递归验证每个 `WithinSpec::Concrete` 满足 `amount > 0` 且 `checked_seconds().is_some()`，拦截残留 `ParamRef` 或非正窗口。
2. **执行树规范化 [m-1]**：与原生 `Authorizer` 对齐，仅当显式请求 `Partitioned` 且 `lowered.partition_keys()` 非空时走分区路径（读取 `nonrelativized_temporal_fields()`，保留原节点 `Span` 执行等价 `unorder_timepoints` 变换，并基于规范化后的条件计算 `content_hash`）；`Global` 模式或空分区键自动走 `temporal_fields()`。产出统一的 `ExecutableTemporalLeaf`（携带 `body_span: Range<usize>`、`principal`/`resource: LeafScopeConstraint`、`condition` 与地平线 $h$）。
3. **单点 `SymEnv` 缓存 [M-2]**：对 `lowered.cedar_schema()` 仅调用一次 `CompiledSchema::new`，按排序后的全部 `RequestEnv` 调用 `compiled_schema.sym_env(&req_env)` 生成 `SymEnv`（共享 `Arc<SymEntities>`）。后续单规则与策略集编译统一通过 `compile_with_custom_symenv` 完成，禁止在循环中调用重建 `SymEntities` 的 `compile`。
4. **双裁决项与未短路 `enforce` 提取 [M-1]**：每个 `CompiledEnvBundle` 持有整集 `CompiledPolicySet`、逐规则 `Vec<CompiledRule>` 及以下不可变 `Term`：
   - 逐规则调用 `never_errors_asserts(&cp_r).asserts()`：若向量折叠为 `[Bool(false)]` 则该规则错误项为 `false`，否则取末项 $\neg\operatorname{is\_some}(t_r)$。以 `term_factory::or` 合成 `cedar_error_term`（$\mathrm{Err}_v^{\rm cedar}=\bigvee_r[t_r=\mathsf{Err}]$）。
   - 提取 `cedar_raw_allow`（$C_v$）与完整 `enforce_terms`：检查 `always_denies_asserts(&cpset).asserts()`；若短路为 `[Bool(false)]`（如纯 `forbid` 集或恒假集），则 `cedar_raw_allow = false`，改从恒不短路的 `always_allows_asserts(&cpset).asserts()` 截取前缀 `[..len-1]` 作为完整 `enforce_terms`；否则取末项为 $C_v$、前缀 `[..len-1]` 为 `enforce_terms`。
   - 预先合成 `host_strict_allow = term_factory::and(C_v, term_factory::not(Err_v))`，通过 `decision_term(mode)` 按配置显式切换，禁止把 `CompiledPolicySet` 直接充当 $A_v^{\rm strict}$。

## 3. 四级可判定分类与求解耦合（落实 M-2、m-3）

### 3.1 四级分类与证书模型

| 类型 | 核心字段 / 枚举值 | 语义约束 |
|---|---|---|
| `TierLevel` | `Tier0ZeroHistory` / `Tier1AbstractOver` / `Tier2ExactDecidable` / `Tier3BoundedK(usize)` | 查询调度与升级阶梯 |
| `TierCertificate` | `tier`, `fragment`, `horizon_secs: Option<u128>`, `density_cap: Option<u64>`, `slot_schedule: Option<MultiplicitySlotSchedule>` | 记载分类依据与完备界条件 |
| `ProofScope` | `domain`, `clock`, `mirror`, `decision_mode`, `engine_mode`, `provider_tier`, `tier_used`, `history_bound: Option<usize>` | 标明证明适用的确切域 $\Omega$ |
| `CheckOutcome` | `Proved { scope }` / `Counterexample { witness }` / `SymbolicSat { scope, required_len, reason }` / `Unknown { reason }` | 严格区分已重放反例与符号可满足 |
| `ComparisonReport` | `kind: ComparisonKind`, `passed: bool`, `env_outcomes: Vec<EnvComparisonOutcome>` | 覆盖两侧策略集 `RequestEnv` 并集的逐环境比较结论 |

### 3.2 惰性重数槽加宽策略 [M-2, m-3]

`Tier2ExactDecidable` 的扁平重数编码采用三级加宽调度 `MultiplicitySlotSchedule`：

1. **阶段 1（1 槽）**：在合并恒定贡献组并按字面阈值收缩 $\Delta$ 后以单槽快速求解 SAT 见证；
2. **阶段 2（$d$ 槽）**：扩大至贡献向量维度 $d$ 捕获多组合反例；
3. **阶段 3（满槽 $J$）**：仅当 Tier-1 未阻断且需要签发无界 UNSAT 完备证书时，扩至有符号 Carathéodory 槽界 $J=2d\lceil\log_2(4d\Delta)\rceil$，并施加物理防回绕约束 $\sum_\ell m_\ell \le M_{\rm phys}$。

年龄桶 `BucketAgeRange` 使用未饱和无符号数学年龄 $a=s_n-s_j\in[0,2^{64}-1]$ 计算非负年龄合法 tick 数，并通过 `future_ticks_for_arrival(s_n)` 计入 `Arrival` 模式的未来时间戳区间 $(s_n,\mathrm{i64::MAX}]$；在有限录入密度 $d_0$ 下，`max_history_capacity` 对包含 `age == 0` 的桶自动扣减当前决策事件占用的 1 个配额。双历史比较（`check_implies`/`check_equivalent`/`check_disjoint`）在两侧 `RequestEnv` 并集上逐环境返回 `ComparisonReport`，并在单一共享原始代表槽 $\xi_\ell$ 上联合编码 `(new, old)` 两侧入库位与贡献分量 [m-3]。

### 3.3 `JoinedProxySolver` 流式 SMT-LIB2 拦截协议 [M-2, m-3]

`JoinedProxySolver` 实现 `cedar_policy_symcc::solver::Solver`，以零 fork 方式复用 `CedarSymCompiler` 的编码器并驱动长驻 `cvc5` 子进程（固定参数 `--lang smt --tlimit-per=<ms>` 且设置 `kill_on_drop(true)`）：

1. **防短路新鲜类型锚**：提交 `check_unsat_raw` 前，对每个共享请求/上下文值 $e$ 添加新鲜 `TermVar` 与等式锚 $\operatorname{anchor}_e=e$，另附布尔真锚，保证恒真 Cedar 断言仍进入代理 `check_sat` 回调。
2. **脚本拦截与符号保护**：缓冲 Cedar 前缀脚本，核对根变量与 `RN_aJ` selector 映射后，以保留前缀 `dw_q<id>_` 追加 Dogwood 时序/重数/跨侧约束。跨块重命名严格保留共享前言中的内置扩展 ADT 符号 `RESERVED_SMT_SYMBOLS`（`Decimal/decimalVal`、`IPAddr/V4/V6/addrV4/prefixV4/addrV6/prefixV6`、`Datetime/datetimeVal`、`Duration/durationVal`、`Option/none/some/val`）[m-3]。
3. **单次检查与同帧提取**：在 `(reset)` 后由代理显式开启模型与假设核选项，只发一次 `check-sat` 或 `check-sat-assuming`。SAT 时于同帧调用 `get-value` 提取时间、重数、载荷及见证包（避免 `define-fun` 别名缺失）；UNSAT 时调用 `get-unsat-assumptions` 提取冲突核。回传原生模型给 `symcc` 解码器前，过滤全部二元/大整数扩展定义，仅保留合法零/一元定义。

## 4. 反例具体化、Provider 模型与原生重放门禁（落实 m-2）

### 4.1 见证数据结构与重放核验

- `TraceWitness`：记录共同原始提交序列（`Vec<WitnessEvent>`，可无损构造 `dogwood_language::Event`）、部署日程 `DeploymentSchedule`（冷启动 `ColdStart` 或原地热更新 `LiveUpdate { switch_at }`）、实体附录、Provider 观测快照、逐边入库/诊断结果与状态 `WitnessStatus`。
- `WitnessStatus`：
  - `VerifiedReplay`：经原生 `dogwood_language::Authorizer::submit` 逐步核验通过，且入库掩码、诊断错误与所选裁决口径（`HostStrict` 复用 `dogwood_ops::fail_closed::fail_closed` 规则，`CedarRaw` 取原生 `Response::decision`）与符号预测一致。
  - `SymbolicSatOverBudget { required_len, max_replay }`：数学域精确重数模型超出重放预算 $M_{\rm replay}$，仅作为符号存在证据输出，禁止标注为已验真反例。
- `ReplayVerifier`：按同配置（`mirror`、`engine_mode`、`decision_mode`、`ProviderResolver`）实例化每侧 `dogwood_language::Authorizer`，逐事件执行 `submit` 并核验最终与前缀裁决；任一核验失配返回 `Error::ReplayMismatch`。

### 4.2 Provider 三层模型与参数解析 [m-2]

`ProviderModelTier` 区分 `None`、`ExactKnown`（常量实参/已证有限表）、`ContractOverApprox`（按实现身份 $I_j$ 绑定同余上界与输出类型/失败位）与 `PointRefined`（点级观测精化）。参数路径解析 `normalize_provider_arg_path` 返回区分根域的 `ProviderArgPath { Principal(Vec<String>), Resource(Vec<String>), Context { nested: Vec<String>, fallback_top_key: Option<String> } }`，严格复刻 `dogwood-language/src/api.rs:2591-2621`：首段为 `principal`/`resource` 时路由至 scope 实体属性，其余剥离连续前导 `context` 并保留末尾段作为顶层回退键 `fallback_top_key` [m-2]。

## 5. 五维分层抽象与静态诊断（落实 M-3、m-4）

### 5.1 五维时序分层抽象（`crates/dogwood-owl/src/sa.rs`）

针对每个 `RequestEnv` 构造有限乘积格 $\mathcal L=\mathcal L_P\times\mathcal L_A\times\mathcal L_R\times\mathcal L_C\times\mathcal L_T$：

- `TemporalLattice`：支持整数区间树（同一聚合项与窗口的半开区间划分）、可证包含的窗口链（乱序 Global 的 `previous`/`since` 禁止按窗长默认串链）及 Shannon 正负分支。每个格节点预编译并缓存对应的 Cedar/时序 `Term`（`CompiledPredicateTerm`），禁止在 BFS 查询循环中重新解析或类型检查合成掩码 `PolicySet` [M-2]。
- `DualOracle`：分离全域上界判定 `over_unsat(domain, formula) -> Result<Option<ProofScope>>` 与有界下界重放 `under_sat_replayed(domain, formula) -> Result<Option<TraceWitness>>`。只有全域 UNSAT 证书允许删减或细化立方体，只有通过原生重放的见证允许签发 `VerifiedIrreducible`。
- `AccessSummaryResult`：同一主算法按目标集与坐标族分别产出三类摘要：$\Sigma_{\rm zero}$（`SigmaKind::Zero`，静态四族 + Tier-0 零历史）、$\Sigma_{\rm may}$（`SigmaKind::May`，静态四族 + 存在历史）、$\Sigma_{\rm cond}$（`SigmaKind::Cond`，完整五族条件暴露面 `(c_S | c_T)`）。
- **串行 M1/M2 后置归约 [M-3]**：
  - `M1`：去重并保留结构极大元，迁移被吸收立方体的见证（保留原证明作用域，仅在重新核验父残余后升级标签）。
  - `M2`：按固定确定性顺序串行遍历活跃集 $\Sigma$，逐个对 $\operatorname{Excl}(c,\Sigma)=\chi_c\land\bigwedge_{d\in\Sigma\setminus\{c\}}\neg\chi_d$ 在全域 $\Omega$ 求解；仅在全域 UNSAT 时执行 $\Sigma \leftarrow \Sigma \setminus \{c\}$，严禁相对初始 $\Sigma_0$ 并行批量删减。

### 5.2 四维周界与六类专属缺陷（`crates/dogwood-owl/src/perimeter.rs`）

- `PerimeterConfig`：通过 JSON/CLI 声明四维信任边界：`identity`（受信任组织、委托链规则）、`resource`（可信所有者、只读公开白名单）、`network`（受信任 VPC/CIDR、Provider 网络出口策略）、`flow`（不可信输入源、高敏写/外发汇、可信审批/清洗事件、`Crit(a)` 关键绑定参数与有效期）、`expected_isolation_keys`（期望隔离键 $J$）、`quota_rules`（配额完成事件与上限 $C_{\rm intended}$）及显式静态豁免声明。
- 六类 Dogwood 专属静态缺陷（`DefectKind`）及护栏要求：
  1. `UnsatisfiableTemporalGuard` 与 2. `RedundantTemporalGuard`：汇总规则可达的全部 `RequestEnv` 后报出规则级高危缺陷；单环境退化降级为 `Severity::Info` [M-3]。
  3. `CrossPartitionStateBleed`：在单条原始迹 $X$ 上同步编译实际可见掩码 $V_j$ 与期望隔离掩码 $V_j\land\mathrm{SameKey}_J(j,n)$ 执行单迹双掩码差分，避免双迹 $\mathcal O(K^2)$ 子序列同构 [m-4]。
  4. `UnconditionalPermitBypassingTemporalGuard`：区分全覆盖遮蔽（$S_g \Rightarrow A_{P\setminus\{r_g\}}$，报 `Severity::High`）与部分静态豁免交叠（报 `Severity::Info`）[M-3]。
  5. `ShadowedForbid`：删除候选 `forbid` 后重新 lowering 得 $P_{-f}$，在同一原始域双向检查 $A_P \oplus A_{P_{-f}}$。
  6. `ResponseBasedRateLimitRace`：采用“Tier-2 重数槽承载已闭合历史配额 + 末端 2 个并发在途请求槽”混合编码，避免按 $C_{\rm intended}$ 线性展开前缀 [M-3]。

## 6. CLI 契约、退出码与双协议输出

`dogwood-owl` CLI 1:1 对齐 `../cedar-owl` 的终端可读文本（`Display`）与结构化 JSON（`serde_json`）双协议输出。

| 子命令 | 必选/核心参数 | 职责与核心输出 |
|---|---|---|
| `analyze` | `--policy <DW>` `[--summary-mode zero\|may\|cond\|all]` `[--perimeter <JSON>]` | 输出 $\Sigma_{\rm zero}/\Sigma_{\rm may}/\Sigma_{\rm cond}$ 及可选四维周界越界报告 |
| `validate` | `--policy <DW>` `[--perimeter <JSON>]` | 执行 `Validator::validate`、正窗口检查与 6 类专属缺陷检测，捕获 `DogwoodValidation`/`InvalidTemporalWindow` 映射为 `ValidationError` 并输出 `ValidateReport` |
| `check-no-new-access`（别名 `check-implies`） | `--existing <DW>` `--new <DW>` `[--update-mode cold\|live]` | 在两侧 `RequestEnv` 并集上逐环境检查 $\Theta_\Omega\land A_{\rm new}\land\neg A_{\rm old}$，原样输出 `ComparisonReport` |
| `check-equivalent` | `--left <DW>` `--right <DW>` `[--update-mode cold\|live]` | 在两侧 `RequestEnv` 并集上逐环境检查 $\Theta_\Omega\land(A_{\rm left}\oplus A_{\rm right})$，原样输出 `ComparisonReport` |
| `check-disjoint` | `--policy <DW>` `--access <DW>` `[--update-mode cold\|live]` | 在两侧 `RequestEnv` 并集上逐环境检查 $\Theta_\Omega\land A_{\rm policy}\land A_{\rm access}$，原样输出 `ComparisonReport` |

全局开关：`--schema <PATH>`（必选 Action Schema）、`--event-schema <PATH>`、`--providers <PATH>`、`--macros <PATH>`、`--config <PATH>`、`--clock <nondecreasing|arrival|strict-ticks>`、`--mirror <strict|current|unchecked>`、`--decision-mode <host-strict|cedar-raw>`、`--engine <global|partitioned>`、`--domain <typed-image|request|submit>`、`--max-history <K>`、`--timeout-ms <MS>`、`--cvc5 <PATH>`、`--format <text|json>`。

退出码契约：`0`（`EXIT_OK`，验证通过或无缺陷/无越界/无新增权限）、`1`（`EXIT_FINDING`，检出缺陷、新增权限、不等价、存在交集、周界越界或策略校验失败）、`2`（`EXIT_ERROR`，参数非法、I/O 错误、解析/lowering 错误、`cvc5` 不可用或求解器异常）。

## 7. Phase 3 与 Phase 4 模块级实施分工表

| 阶段 | 目标 Crate / 文件 | 核心实施内容 | 验收门禁 |
|---|---|---|---|
| Phase 2（本阶段） | `Cargo.toml`、`dogwood-symcc/src/*`、`dogwood-owl/src/*` | 冻结全部公开契约；真实打通 `CompiledDogwoodBundle`（M-1/M-2/m-1）与 CLI 解析骨架 | `cargo check --workspace --all-targets` 与 4+ Foundation 单测 0 error 0 warning |
| Phase 3 | `dogwood-symcc/src/solver.rs` | `JoinedProxySolver` 流式拦截、新鲜类型锚、扩展符号保护、同帧 `get-value` 与假设核 | 覆盖 0.8.0 锚定/模型过滤/增量取值回归用例 |
| Phase 3 | `dogwood-symcc/src/tier.rs`、`lib.rs` | Tier-0 单点折叠、Tier-1 自由叶上界、Tier-2 惰性加宽重数（$1\to d\to J$）、Tier-3 逐事件守卫行与 CEGAR、7 项验证 API | 双历史回归、防回绕、乱序/热更新分歧用例全通 |
| Phase 3 | `dogwood-symcc/src/witness.rs` | 模型解码、重数时间分配、事件重建、`ReplayVerifier` 驱动原生 `Authorizer::submit` + `fail_closed` | 所有签发反例 100% 通过原生重放，超预算降级 `SymbolicSatOverBudget` |
| Phase 4 | `dogwood-owl/src/sa.rs` | 五族坐标树与预编译 `Term` 缓存、`DualOracle`、$\Sigma_{\rm zero}/\Sigma_{\rm may}/\Sigma_{\rm cond}$ 及串行 M1/M2 归约 | 覆盖性、结构反链、独占点语义极小性回归测试 |
| Phase 4 | `dogwood-owl/src/perimeter.rs`、`cli.rs` | 四维周界查询、6 类缺陷（含跨环境聚合、单迹双掩码、混合配额竞态）与端到端 CLI 执行 | 6 类缺陷夹具与 JSON/Text 双协议退出码集成测试 |
