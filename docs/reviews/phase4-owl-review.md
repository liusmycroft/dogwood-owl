# Phase 4 全栈交付物（dogwood-owl + dogwood-symcc）独立交叉评审报告

## 1. 总体结论（Final Verdict）

- **Round 1 结论**：`FAIL`（检出 4 项 Critical、3 项 Major、2 项 Minor，含 M2 极小性伪证、周界信任绑定绕过与静态缺陷漏报）。
- **Round 2 复审结论**：**`PASS`**。
- **复审摘要**：`Phase4-Worker` 已完整修复 Round 1 全部 9 项问题（`C-1..C-4`、`M-1..M-3`、`m-1..m-2`），并在 `crates/dogwood-owl/src/{sa.rs, perimeter.rs}` 补齐 8 项专项回归测试。经逐行源码数学复核、符号桥接与物化时序一致性核验及全量工作区实测，五维分层抽象、四维 Agentic Data Perimeter、6 类专属静态缺陷诊断及 CLI 双协议契约全部满足数学规范与架构护栏要求，准予通过 Phase 4 验收。

---

## 2. Round 1 发现摘要与 Round 2 逐项复核表

### 2.1 Critical 级缺陷复核（4/4 已根除）

| 编号 | Round 1 缺陷摘要 | 修复位置（精确行号） | Round 2 根因消除与边界复核结论 | 状态 |
| :--- | :--- | :--- | :--- | :--- |
| **C-1** | M2 串行归约盲目向 `active.first_mut()` 迁移局部见证，触发错误短路并伪造极小性证书 | `dogwood-owl/src/sa.rs:689-706, 2381-2502` | `m2_serial_prune_inner` 在 `Excl(c)` 全域 UNSAT 时直接移除冗余立方体并丢弃局部见证，根除未证空 `May` 立方体误触结构互斥短路与伪造 `global_minimality_certified`。 | **PASS** |
| **C-2** | `Identity` 委托与 `Flow` 审批漏检获准状态、可信委托源及主体/资源绑定，具体核验未过滤拒收事件 | `dogwood-owl/src/perimeter.rs:866-878, 2298-2402`；`dogwood-symcc/src/queries.rs:612-626, 718-1075, 1653-1943`；`encoder/mod.rs:1692-1785` | 补齐空隔离键默认主体/资源绑定、委托发起方 `trusted_orgs` 校验及受 `permit` 管辖审批动作的跨块实体桥接与 `Allow` 约束（含时序审批保守回退 `Unknown`）；`replay_and_verify_flow` 基于重放后 `ingested_mask` 与 `step_decisions` 核验违例。 | **PASS** |
| **C-3** | `Network` 周界对可选 `ipaddr` 漏加 `has` 守卫静默吞错致恒假误报，且混入不可信 `context.input` | `dogwood-owl/src/perimeter.rs:58-68, 964-1010, 1642-1871, 2405-2492` | `validate_cidr_syntax` 对非法 CIDR 显式返回 `Error::ConfigParse`；`build_cedar_ip_in_range_term` 逐级生成流敏感 `has` 守卫并传播错误；按规则 T1 剔除 `context.input.*` 并拦截指向 `input` 的显式网络属性配置。 | **PASS** |
| **C-4** | `synthesize_static_part_policy` 丢弃含叶复合子式，缺陷 `#1/#2` 忽略前序路径条件 $\operatorname{Read}_{r,o}$ 漏报 | `dogwood-owl/src/perimeter.rs:239-405, 558-566, 1258-1379, 2495-2581` | 基于编译期 `Term` Shannon 差分计算精确读取前件 $M_r[\top] \oplus M_r[\bot]$，补充多叶规则联合时序可满足性检查；缺陷 `#4` 采用逐叶布尔析取消元求精确静态投影 $\exists \vec{b}. M_g$。 | **PASS** |

### 2.2 Major 与 Minor 级问题复核（5/5 已根除）

| 编号 | Round 1 问题摘要 | 修复位置（精确行号） | Round 2 根因消除与边界复核结论 | 状态 |
| :--- | :--- | :--- | :--- | :--- |
| **M-1** | 缺陷 `#6` 加权配额固定双在途槽签发虚假 `Proved`，漏检闭合请求获准状态、零上限历史与时间窗 | `dogwood-symcc/src/queries.rs:1975-2946`；`dogwood-owl/src/perimeter.rs:2584-2748` | `intended_limit == 0` 改走 `ExactOrBounded`；新增前置非配额历史重数槽、闭合 `c_req` 独立获准块与可变并发重数槽 `m_inf >= 1`（共享 LIA 乘积项毫秒级消解），重放器逐笔核验 `Allow` 并仅累加 `[s_n - W, s_n]` 窗内用量。 | **PASS** |
| **M-2** | `untrusted_sources` 非空时 `Flow` 退化为有界 Tier-3 并把 $K$ 步无反例直接判为 `PASS` | `dogwood-symcc/src/queries.rs:665-706, 1211-1484`；`dogwood-owl/src/{perimeter.rs:158-167, 2751-2868, report.rs:130-148, cli.rs:523-525}` | 新增 `solve_flow_tier2_tainted` 源锚点 + 源前/源后双段重数完备判定与保序物化；真实 `Tier3BoundedK` 场景在 `PerimeterReport.warnings` 与 `AnalyzeReport.warnings` 输出显式有界深度告警。 | **PASS** |
| **M-3** | `resolve_param_path` 未剥离前导 `context.` 前缀导致 `critical_params` 与 `weight_field` 失效 | `dogwood-owl/src/perimeter.rs:1690-1696, 1889-1909` | 入口通过 `strip_leading_context_segments` 剥离连续前导 `context` 段，对无法解析的上下文路径显式返回 `Error::ConfigParse`。 | **PASS** |
| **m-1** | M2 公开入口按动作名首匹配易串环境，时序绑定变量缺 α-归一化 | `dogwood-owl/src/sa.rs:621-630, 1951-2115, 2505-2589` | `m2_serial_prune_redundant` 显式接收 `&CompiledEnvBundle`；`canonical_cond_sig_env` 对局部绑定变量执行 `_bv{idx}` α-归一化，合并异名同体聚合区间树。 | **PASS** |
| **m-2** | `ShadowedForbid` 环境列表过宽，`trusted_providers` 空数组无法表达零信任全封禁 | `dogwood-owl/src/perimeter.rs:66-68, 143, 722-731, 1013, 2871-2918` | `ShadowedForbid` 通过作用域策略过滤无关动作环境；`NetworkPerimeter` 新增 `block_all_providers: bool` 支持拒绝全部未授信外部 Provider。 | **PASS** |

---

## 3. 全量测试、耗时与洁净度实测摘要

- **静态检查**：`cargo clippy --workspace --all-targets --locked -- -D warnings` 零警告通过（`dogwood-owl` 与 `dogwood-symcc` 零告警）。
- **全量测试与耗时**：`cargo test --workspace --locked` 共 **78/78 项测试全部通过**（`dogwood-owl` 单元 22 项 `1.20s` + Phase 4 端到端与随机性质对拍 13 项 `2.19s` + `dogwood-symcc` 单元 28 项 `0.64s` + 集成差分 15 项 `1.73s`，总执行耗时 `5.76s`）。
- **合规基线复核**：五维格单轴划分完备性、`DualOracle` 有界证书隔离、决策 1A 默认三层摘要输出及决策 2A `BudgetCappedOverApprox` 预算封顶零漏报全部保持通过。
- **只读边界与文风洁净度**：`crates/**`、`fixtures/**` 及本报告零残留 `todo!`/`unimplemented!`，零违禁句式；相邻只读仓 `../dogwood`、`../cedar`、`../cedar-owl` 保持零修改。
