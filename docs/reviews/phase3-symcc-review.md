# Phase 3 核心符号编译器（dogwood-symcc）独立交叉评审报告

## 1. 总体结论（Final Verdict）

- **Round 1 结论**：`FAIL`（检出 5 项 Critical、4 项 Major、2 项 Minor，含 Soundness 漏洞与求解性能退化）。
- **Round 2 复审结论**：**`PASS`**。
- **复审摘要**：`Phase3-Worker` 已完整修复 Round 1 全部 11 项问题（`C-1..C-5`、`M-1..M-4`、`m-1..m-2`），并在 `crates/dogwood-symcc/src/tests.rs` 与 `crates/dogwood-owl/src/cli.rs` 补齐专项回归测试。经逐行源码数学审计、独立沙箱边界探测（复合类型、多跳 RBAC、无决策签名环境、Provider 决策 1A、重数预算决策 2A）与全量工作区实测，编码器满足四级 Soundness/Completeness 契约，核心慢查询实现百倍级加速，准予进入 Phase 4。

---

## 2. Round 1 发现摘要与 Round 2 逐项复核表

### 2.1 Critical 级缺陷复核（5/5 已根除）

| 编号 | Round 1 缺陷摘要 | 修复位置（精确行号） | Round 2 根因消除与边界复核结论 | 状态 |
| :--- | :--- | :--- | :--- | :--- |
| **C-1** | Tier-1 `canonical_cond_key` 忽略 `let_env` 导致跨窗口 `bind` 误共享计数并签发虚假 `Proved` | `encoder/tier01.rs:148-228, 496-684` | `canonical_cond_key` 纳入非遮蔽 `let_env` 符号键并跟踪 `Exists/Count/Sum` 遮蔽集合；跨窗口 `5m => 10m` 正确产出 `VerifiedReplay` 反例（`tests.rs:810`）。 | **PASS** |
| **C-2** | 复合类型（`Record/Set`）与未支持扩展类型比较静默折叠为 `"false"`，在取反或 `forbid` 下引发双向失真 | `encoder/mod.rs:55-68, 196-396, 1404-1505`；`tier01.rs:200-210`；`verifier.rs:552, 600, 1183, 1246` | 新增 `SymPayload::{Record, SmtSet, FiniteSet, Unsupported}` 与 `sym_dom_eq_checked`/`encode_cmp_checked`；`Record/Set` 精确编码，未支持类型在 Tier-1 回退自由布尔、在 Tier-2/3 短路返回保守 `Unknown`（`tests.rs:863`）。 | **PASS** |
| **C-3** | Tier-2 `Sum` 漏掉等式产生器（`a == 10`）与 `Or` 分支绑定，导致求和恒为 0 | `tier.rs:627-696`；`tier2.rs:568-601, 716-774` | `sum_var_bound_by_single_positive_pred` 将等式产生器与 `Or` 分支绑定精确分流至 Tier-3，同时补齐 Tier-2 右侧先绑定与 `Or` 条件合并（`tests.rs:1009`）。 | **PASS** |
| **C-4** | `EventUniverse` 仅保留首个决策签名，且零决策签名环境触发假阳性 `ReplayMismatch` | `encoder/mod.rs:680-685, 710-712, 2145-2162, 2271-2335`；`verifier.rs:125-129, 775-781` | `current_decision_sigs` 收集同动作全部决策签名并用析取约束覆盖；零决策签名环境直接返回 `Tier0ZeroHistory Proved`（`tests.rs:1082`）。 | **PASS** |
| **C-5** | `solve_env_custom_query` 重放仅核对顶层 `Decision`，漏验 `target_terms`、负叶与 `provider_observations` | `witness.rs:303-356, 514-544, 575-863`；`verifier.rs:638-693`；`tier.rs:267-286` | `RecordingPolicyEngine` 捕获末步真实 `(Request, Entities)` 并录制 `provider_observations`；`verify_target_terms_on_concrete_env` 逐项具体求值复核 `target_terms`，`expected_leaves` 同时支持正负叶，Rhai 不符按决策 1A 降级 `Unknown`（`tests.rs:1173`）。 | **PASS** |

### 2.2 Major 与 Minor 级问题复核（6/6 已根除）

| 编号 | Round 1 问题摘要 | 修复位置（精确行号） | Round 2 根因消除与边界复核结论 | 状态 |
| :--- | :--- | :--- | :--- | :--- |
| **M-1** | `int_to_bv 64` 混合位爆破、死上下文字段锚定、重复位分解及保守 `delta=i64::MAX` 拖慢 Tier-2 | `encoder/mod.rs:932-938, 1037-1046, 1374-1388`；`tier2.rs:141, 292-293, 442-446, 504-511`；`tier.rs:438-446` | 桥接改用纯 `sbv_to_int`，单侧查询剪除未引用基础 `context` 锚，`Tier2Compiler` 缓存 `mul_cache/agg_cache`，`shrink_delta_from_literals` 安全收缩槽数（离散区间上至多 2 槽即可表出任意和，完备性保持）（`tests.rs:1354`）。 | **PASS** |
| **M-2** | Tier-3 空绑定 `Or` 行指数膨胀且 `tp` 比较生成冗余整型 `rank` 算术链 | `tier3.rs:473-586`；`tier01.rs:425-494`；`encoder/mod.rs:238-244` | `collapse_binding_free_rows` 在 `Or/Exists/Formerly/Previous/Since` 处折叠空绑定行；`encode_known_slot_order` 静态剪除逆序槽对并改发纯布尔析取 `vis[a..b]`（时序算子保证 `vis[a]=true`，与严格 `rank` 语义同构）（`tests.rs:1354`）。 | **PASS** |
| **M-3** | 双策略 `rhs_` 重命名后漏桥接 `ancs` 祖先成员关系与 `Option<Entity>/Record` 属性 | `encoder/mod.rs:1528-1868` | `bridge_dual_cedar_envs` 对字面实体、枚举成员及共享 `principal/resource` 递归桥接 `attrs`（含嵌套 `Record` 与 `Option<Entity>`）及 `ancs` 集合 `set.member` 等价断言（`tests.rs:1439`）。 | **PASS** |
| **M-4** | `decode_cedar_state` 遗漏落入模型默认分支的策略字面实体导致原生重放缺实体失败 | `sexpr.rs:708-770`；`verifier.rs:67-109`；`witness.rs:1004-1126` | 预扫描收集全部字面实体并在同一 `get-value` 帧显式查询 `(f_attrs lit)` 与 `(f_ancs lit)`，支持多跳实体层级与默认分支还原（`tests.rs:1528`）。 | **PASS** |
| **m-1** | `MirrorMode::Current` 误用双向严格等式、双侧独有 `pin` 误升全局及 Tier-3 顶层裸谓词缺 `vis[n]` | `encoder/mod.rs:2107-2121, 2271-2335`；`tier3.rs:413-416` | `mirror_eq_expr` 在 `Current` 下生成单向蕴含 `(=> pres eq)`，双侧仅提升共享 `pin`，Tier-3 顶层裸谓词补齐 `vis[n]` 守卫（`tests.rs:1573`）。 | **PASS** |
| **m-2** | CLI 对比命令将决策 1A 保守降级 `Unknown` 误映射为系统异常退出码 `EXIT_ERROR(2)` | `verifier.rs:220-231`；`dogwood-owl/src/cli.rs:394-404` | `CheckOutcome::is_conservative_unknown` 精确区分保守未决与求解器超时/崩溃，前者返回 `EXIT_FINDING(1)`，后者保持 `EXIT_ERROR(2)`（`cli.rs:736`）。 | **PASS** |

---

## 3. 实测性能前后对比与洁净度核验

### 3.1 关键基准耗时对比（macOS + cvc5 1.3.2，Debug 构建实测）

| 基准场景 | Round 1 修复前 | Round 2 修复后 | 加速比 / 结果变化 |
| :--- | :--- | :--- | :--- |
| `09a_sum_quota_guard` 双规则正反查询 | `46,410 ms` | **`107.22 ms`** | **`432.8x` 加速**（双侧 `VerifiedReplay`） |
| 三动作 `PART_B_SCHEMA` `k=8` `previous` 全局/分区等价 | `> 60,000 ms`（超时 `Unknown`） | **`132.73 ms`** | **`> 452x` 加速**（精确证得 `Proved`） |
| `test_04_tier2_sum_within_lia_and_replay` 单次查询 | `11,819.50 ms` | **`245.58 ms`** | **`48.1x` 加速**（`VerifiedReplay`） |
| `dogwood-symcc --lib` 单元测试全集 | `15.44 s`（19 项） | **`1.29 s`**（28 项） | 新增 9 项回归测试，总耗时下降 **`91.6%`** |
| `integration_and_diff` 集成与差分全集 | `> 46.41 s`（15 项） | **`1.98 s`**（15 项） | 总耗时下降 **`95.7%`** |

### 3.2 质量门禁、独立探测与只读仓核验

- **静态检查**：`cargo clippy --workspace --all-targets -- -D warnings` 零警告通过。
- **测试全集**：工作区共 48 项测试（`dogwood-owl` 5 项 + `dogwood-symcc` 单元 28 项 + `integration_and_diff` 15 项）全部通过，总耗时 `3.69 s`。
- **独立边界探测**：额外复测多跳 RBAC（`Agent in Role in Group` 正向 `Proved` 与反向 `VerifiedReplay`）、可选字段未守卫校验拦截、自引用绑定范围限制拦截及不支持扩展类型前端/编码器双重防线，均无 Soundness 漏报或误报。
- **代码与外部仓洁净度**：`crates/dogwood-symcc` 与 `crates/dogwood-owl/src/cli.rs` 零残留 `todo!/unimplemented!`（仅 `perimeter.rs` 与 `sa.rs` 保留 Phase 4 预定桩）；`crates/**`、`fixtures/**` 零违禁句式；外部只读仓 `../dogwood`、`../cedar`、`../cedar-owl`、`../paper` 零修改。
