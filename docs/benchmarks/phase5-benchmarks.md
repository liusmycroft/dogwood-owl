# Phase 5 基准实测报告（决策 2A）

数据来源：`docs/benchmarks/phase5-benchmarks.json`（本次全新实测导出）与 `docs/benchmarks/phase5-fuzz-summary.json`（发布级差分模糊压测）。
运行命令：`cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture`，测试 1 passed / 0 failed，总耗时 221.89 s。全部耗时来自 `Instant` 真实测量，无任何估算值。

## 1. 测试软硬件与求解器环境

| 项目 | 实测值 |
| --- | --- |
| 操作系统 | macOS 26.2（Darwin 25.2.0） |
| 架构 | aarch64（Apple Silicon） |
| rustc | 1.100.1 (20ddd0171 2026-11-25) |
| cargo | 1.100.1 (3acc79c0c 2026-11-05) |
| 求解器 | cvc5 1.4.2 [git 282d5e0 on branch HEAD] |
| 构建配置 | release（优化态） |
| 采样方法 | 每项 1 次热身 + 3 次连续实测，报告中位数与均值 |
| 求解器超时 | 60,000 ms |
| 默认 max_history_k / max_replay_events | 8 / 10,000 |
| 实测时间 | 2026-12-05T13:58:40Z（unix 1796479120） |

## 2. B1：17 组黄金夹具（19 行策略）analyze(All) 与 validate 实测

耗时单位 ms；立方体列格式为 zero/may/cond；Q 为 analyze 总求解查询数。所有 analyze 均 exit_code=0、无预算封顶（capped=0）、无截断。

| 夹具 | 策略 | analyze 中位 | analyze 均值 | 立方体 | Q | validate 中位 | validate 均值 | 缺陷 |
| --- | --- | ---: | ---: | --- | ---: | ---: | ---: | --- |
| 01_zero_history_cold_start | policies.dw | 348.692 | 346.849 | 1/2/2 | 17 | 78.954 | 76.976 | 0（clean） |
| 02_window_monotonicity_spurious | policies.dw | 53.646 | 54.371 | 0/0/0 | 6 | 70.683 | 68.668 | 1 UnsatisfiableTemporalGuard |
| 03_high_threshold_multiplicity | policies.dw | 292.303 | 295.446 | 1/1/1 | 9 | 173.438 | 173.491 | 1 ShadowedForbid |
| 04_arrival_clock_divergence | policies.dw | 251.345 | 251.789 | 0/1/1 | 10 | 140.246 | 140.177 | 0（clean） |
| 05_host_strict_overflow_escalation | old_policies.dw | 108.262 | 113.834 | 1/1/1 | 6 | 0.819 | 0.842 | 0（clean） |
| 05_host_strict_overflow_escalation | new_policies.dw | 49.621 | 49.334 | 1/1/1 | 6 | 0.764 | 0.788 | 0（clean） |
| 06_cross_partition_state_bleed | policies.dw | 221.621 | 232.281 | 0/1/1 | 11 | 152.268 | 150.481 | 1 CrossPartitionStateBleed（perimeter 违例 1） |
| 07_agentic_data_perimeter_trifecta | policies.dw | 1199.488 | 1211.828 | 3/4/5 | 42 | 562.421 | 564.675 | 1 UnconditionalPermitBypassingTemporalGuard（perimeter 违例 1） |
| 08_quota_race…/race | policies.dw | 237.321 | 237.751 | 1/1/1 | 9 | 165.446 | 164.656 | 1 ResponseBasedRateLimitRace（perimeter 违例 0） |
| 08_quota_race…/invalid_negative_window | policies.dw | 1.014 | 1.016 | 编译拒绝 | — | 0.877 | 0.902 | 编译期拒绝：`0s`/`-5m` 非正窗口共 2 项校验错误 |
| 09…/09a_sum_quota_guard | policies.dw | 370.831 | 367.136 | 1/1/1 | 9 | 236.386 | 237.504 | 1 ShadowedForbid |
| 09…/09b_since_and_value_binder | policies.dw | 618.522 | 623.310 | 0/1/1 | 19 | 429.882 | 424.946 | 0（clean） |
| 09…/09c_over_budget_50k_count | policies.dw | 462.021 | 466.664 | 0/1/1 | 15 | 186.131 | 186.295 | 1 ShadowedForbid |
| 09…/09d_provider_congruence_vs_rhai | policies_sat.dw | 113.615 | 114.851 | 1/1/1 | 6 | 0.973 | 1.057 | 0（clean） |
| 09…/09d_provider_congruence_vs_rhai | policies_rhai_blocked.dw | 310.237 | 313.247 | 1/1/1 | 12 | 0.966 | 0.941 | 0（clean） |
| 10…/10a_unsat_and_redundant_guards | policies.dw | 350.795 | 349.712 | 2/2/2 | 15 | 155.396 | 154.950 | 2 UnsatisfiableTemporalGuard + RedundantTemporalGuard |
| 10…/10b_shadowed_forbid | policies.dw | 305.746 | 305.059 | 1/1/1 | 18 | 123.416 | 122.836 | 1 ShadowedForbid |
| 10…/10c_declared_exemption_clean | policies.dw | 664.080 | 665.819 | 1/2/2 | 23 | 224.756 | 224.825 | clean=true；1 项已声明豁免（UnconditionalPermit…，perimeter 1） |
| 10…/10d_multi_tier_access_summary | policies.dw | 2096.026 | 2101.700 | 2/4/4 | 73 | 147.862 | 148.629 | 0（clean） |

要点：
- 19 行策略全部按预期收敛：8 行 clean、9 行检出预期缺陷、1 行编译期拒绝、10c 的缺陷经声明豁免后判 clean。
- HostStrict 短路路径（05 两份、09d 两份）validate 中位数均 < 1 ms，报错短路使静态检查免入求解器。
- 最重的 10d（73 次查询、10 个立方体）analyze 中位数 2.096 s，仍远低于 60 s 求解器超时。
- 各夹具 3 次实测样本波动普遍 < 5%，中位数与均值高度一致，数据稳定可复现。

## 3. B2：5 条规模扩展曲线实测

### Curve 1 — Tier-1 同体多窗 WindowChain（W ∈ {1,2,4,8,12}）

| W | check_never_errors 中位 (ms) | 判定 | analyze(All) 中位 (ms) | cond 立方体 | 查询数 |
| ---: | ---: | --- | ---: | ---: | ---: |
| 1 | 0.039 | Proved | 491.724 | 1 | 17 |
| 2 | 0.041 | Proved | 851.677 | 3 | 27 |
| 4 | 0.042 | Proved | 1882.816 | 10 | 56 |
| 8 | 0.046 | Proved | 5218.256 | 36 | 150 |
| 12 | 0.051 | Proved | 10705.767 | 78 | 292 |

解读：lowering 后策略无运行时错误项，`check_never_errors` 触发编译期 `short_circuited_unsat` 短路，W 扩大 12 倍耗时仅从 0.039 ms 增至 0.051 ms。`WindowChain` 单调链折叠实际加速的是 analyze(All)：窗口两两组合产生 cond 立方体（1→78，约 W²/2），折叠后耗时随立方体数近似线性（约 137 ms/立方体），全程 Proved、零截断。

### Curve 2 — Tier-2 超大计数阈值（N ∈ {3,10,100,1000,25000}）

| N | check_implies 中位 (ms) | Archive 环境判定 | Ping 环境判定 |
| ---: | ---: | --- | --- |
| 3 | 45.789 | Counterexample | Proved |
| 10 | 46.931 | Counterexample | Proved |
| 100 | 50.576 | Counterexample | Proved |
| 1000 | 70.063 | Counterexample | Proved |
| 25000 | 53.797 | SymbolicSat（required_len=25000） | Proved |

解读：N 从 3 扩到 25,000（约 8,333 倍）耗时始终在 45.8～70.1 ms 区间，N=25,000 实测 53.797 ms，约 50 ms 恒定。决策 2A 免展开：超预算阈值直接签发 `SymbolicSatOverBudget` 符号可满足结论并给出 required_len，避免逐事件展开，判定语义与小阈值保持同构。

### Curve 3 — Tier-2 加权 sum 规则数（R ∈ {1,2,4,6,8}）

| R | validate 中位 (ms) | check_never_errors 中位 (ms) | 判定 |
| ---: | ---: | ---: | --- |
| 1 | 210.051 | 0.062 | Proved |
| 2 | 490.061 | 0.086 | Proved |
| 4 | 1234.614 | 0.271 | Proved |
| 6 | 2226.702 | 0.465 | Proved |
| 8 | 3350.939 | 0.785 | Proved |

解读：lowering 后无运行时错误项，`check_never_errors` 走编译期 `short_circuited_unsat` 短路，8 条规则下仅 0.785 ms（每规则约 0.1 ms）。加权 `sum` 经 `sbv_to_int` 提升为整数线性算术，配合重数 `m ∈ {0,1}` 的 LIA 乘法短路，实际加速的是 validate：全量缺陷检查随规则对数增长至 3.35 s，全部 clean、零误报。

### Curve 4 — Tier-3 历史视界（horizon_k ∈ {2,4,6,8}）

| k | validate 中位 (ms) | check_implies 中位 (ms) | check_implies 结果 |
| ---: | ---: | ---: | --- |
| 2 | 137.150 | 75.256 | passed |
| 4 | 468.760 | 76.068 | passed |
| 6 | 1841.337 | 87.804 | passed |
| 8 | 5872.105 | 74.994 | passed |

解读：自蕴含 `check_implies(P, P)` 由 `run_dual_tier1` 过近似预检直接证毕，k=2..8 恒定 75～88 ms 亚秒级。Tier-3 空绑定行折叠与 `known_slot` 剪枝实际加速的是 validate：k 增大只增加待检缺陷对（137 ms → 5.87 s），四档全部 passed、clean。

### Curve 5 — 五维分层抽象查询预算（max_queries ∈ {3,8,16,64,256}，夹具 10d）

| max_queries | analyze 中位 (ms) | zero/may/cond | capped 立方体 | 总查询 | truncated |
| ---: | ---: | --- | ---: | ---: | --- |
| 3 | 938.153 | 3/7/6 | 13 | 35 | true |
| 8 | 1684.894 | 2/5/5 | 4 | 58 | true |
| 16 | 2083.987 | 2/4/5 | 1 | 72 | true |
| 64 | 1992.237 | 2/4/4 | 0 | 73 | false |
| 256 | 2004.220 | 2/4/4 | 0 | 73 | false |

解读：max_queries 为单 `(RequestEnv, SigmaKind)`（单环境单摘要层）查询预算上限，跨多个环境与三层摘要累加的总查询数可高于单层预算值（如 max_queries=3 时总查询 35）。预算收紧时被封顶立方体显式标记 capped 并保守归入 may/cond 抽象层，truncated=true 如实上报，可靠性靠过近似保证零漏报。预算 64 即达饱和（73 次查询、capped=0），与 256 的结果逐项一致，耗时封顶在约 2 s。

## 4. 联合验真：5,500 条发布级差分模糊压测与优化复盘

`phase5-fuzz-summary.json`（seed 6511677462301118213）：5,500 条随机轨迹、54,827 个提交事件、459 次求解器调用、82 份见证全部重放验证，soundness_mismatches=0、sa_coverage_misses=0、unreproducible_witnesses=0，总耗时 14.994 s。

| 家族 | 覆盖 | 轨迹 | 事件 | 求解 | 反例/见证 | 偏差 |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| F1 | Tier-0/1 静态 + 多窗口 formerly + forbid 遮蔽（3×3 时钟×镜像矩阵） | 950 | 9,878 | 54 | 18/18 | 0 |
| F2 | Tier-2 count/sum 线性重数 + Global vs Partitioned + 跨分区串扰 | 950 | 9,936 | 26 | 7/7 | 0 |
| F3 | Tier-3 previous/since + exists 值绑定 + 有界 K 精确性 | 900 | 6,491 | 8 | 4/4 | 0 |
| F4 | HostStrict vs CedarRaw 报错短路 + 可选属性 + Rhai Provider 决策 1A | 900 | 9,426 | 10 | 4/4 | 0 |
| F5 | 五维分层抽象 Σzero/may/cond 完备性 + 预算封顶（2A）+ M1 反链 | 1,000 | 10,447 | 335 | 40 见证 | 0 |
| F6 | 四维 Data Perimeter + 全部 6 类静态缺陷正负样本对拍 | 800 | 8,649 | 26 | 9/9 | 0 |

基准与模糊双向互证：B1/B2 验证性能与判定符合设计预期，模糊压测验证同一套引擎在 5.5 万随机事件下与参考语义零偏差，且全部 82 份反例见证可在真实运行时重放复现。

四大核心性能优化复盘（均有本次实测数据支撑）：
1. **WindowChain 同体多窗单调链折叠**：加速 Curve 1 的 analyze，W=12（78 个 cond 立方体）耗时随立方体数近似线性；never_errors 的 0.051 ms 来自编译期 `short_circuited_unsat` 短路（Curve 1）。
2. **决策 2A 超大阈值免展开**：N=25,000 计数阈值约 50 ms 恒定耗时签发 SymbolicSat，避免 O(N) 事件展开；预算封顶立方体保守抽象、零漏报（Curve 2、Curve 5，F5 家族 335 次求解零偏差）。
3. **sbv_to_int + m ∈ {0,1} LIA 乘法短路**：加权 sum 与线性重数统一进整数线性算术，加速 Curve 3 的 validate（8 规则 3.35 s 全 clean）；never_errors 的 0.785 ms 来自编译期 `short_circuited_unsat` 短路（Curve 3，F2 家族零偏差）。
4. **Tier-3 空绑定行折叠 + known_slot 剪枝**：加速 Curve 4 的 validate；`check_implies(P, P)` 恒定约 75 ms 源于 `run_dual_tier1` 过近似预检直接证毕（Curve 4，F3 家族零偏差）。

结论：17 组黄金夹具 19 行策略与 5 条扩展曲线全部按预期通过，联合 5,500 条差分模糊零偏差，Phase 5 决策 2A 的性能与可靠性目标达成。