# Phase 2 架构规范、代码骨架与黄金夹具独立审查报告（Round 2 复审）

- **审查角色**：Independent Reviewer Agent（Phase 2 — State 3 第二轮独立复审）
- **审查对象**：`docs/specs/architecture.md`、`Cargo.toml`、`crates/dogwood-symcc/src/**`、`crates/dogwood-owl/src/**`、`fixtures/01..08`
- **对照基线**：`docs/specs/math-model.md`、`docs/reviews/phase1-math-review.md`、`../dogwood`（`c7124710`）、`cedar-policy-symcc-0.8.0`

## 1. 总体裁决：`PASS`

首轮审查指出的 **5 项 Major 缺陷（M-1..M-5）** 与 **4 项 Minor 问题（m-1..m-4）** 已全部按精确要求修复，未引入任何新逻辑错误、极性偏差或反序列化契约分歧。全工作区 11 项单元测试（`dogwood-symcc` 7 项 + `dogwood-owl` 4 项）与 `cargo clippy --workspace --all-targets -- -D warnings` 零错误零警告通过，准予进入 **Phase 3**。

---

## 2. 首轮问题逐项复核结论（Critical / Major / Minor）

### 2.1 Critical

无。`bundle.rs` 中 M-1 `HostStrict` 单规则错误项合成（`never_errors_asserts` 常量假判别与末项 `is_none(t_r)` 提取）、纯 `forbid`/空集下 `always_allows_asserts` 未短路 `enforce_terms` 提取、M-2 单点 `CompiledSchema::sym_env` 缓存及 `solver.rs` 中 17 个 `RESERVED_SMT_SYMBOLS` 均与 `cedar-policy-symcc-0.8.0` 源码完全一致。

### 2.2 Major 修复核验（5 / 5 已闭环）

| 编号 | 复核位置 | 修复核验结果 | 状态 |
|---|---|---|---|
| **M-1** | `crates/dogwood-symcc/src/witness.rs:84-117, 252-300` | 新增 `ProviderArgPath::{Principal, Resource, Context { nested, fallback_top_key }}`，严格复刻 `dogwood-language/src/api.rs:2591-2621`，消除 `principal.x` 与 `context.principal.x` 碰撞并保留 `["context","context"]` 顶层回退键 `"context"` | `FIXED` |
| **M-2** | `crates/dogwood-symcc/src/bundle.rs:108-135, 191-244, 574-744, 1256-1404` | `constant_false_condition`、`rewrite_unorder`、`rewrite_unorder_agg` 原样保留节点 `span`；`ExecutableTemporalLeaf` 补齐 `body_span`、`principal`、`resource`；`partition_keys().is_empty()` 时自动回退 `Global` 分支，非空时按去序后条件重算 `content_hash` | `FIXED` |
| **M-3** | `crates/dogwood-symcc/src/{tier.rs:224-290, lib.rs:61-89}`、`crates/dogwood-owl/src/cli.rs:395-448, 472-475, 548-588, 662-735` | `check_implies`/`check_equivalent`/`check_disjoint` 改为返回逐环境 `ComparisonReport`（`env_outcomes`），消除单环境反例广播污染；`map_validation_entry_error` 同时捕获 `DogwoodValidation` 与 `InvalidTemporalWindow` 并返回 `EXIT_FINDING (1)` | `FIXED` |
| **M-4** | `fixtures/03_high_threshold_multiplicity/{policies.dw:7-13, expected.json:10-30}` | 明确计入 Observe-Before-Decide 当前请求 `+1`（$n = 1 + m$），历史重数槽边界修正为 `m=498`（`n=499` 放行）与 `m=499`（`n=500` 禁止） | `FIXED` |
| **M-5** | `fixtures/04_arrival_clock_divergence/{policies.dw:8-21, expected.json:19-45}`、`fixtures/08_quota_race_and_invalid_window/race/{policies.dw:19, sample_trace.log:1-3, expected.json:11-39}` | 04 准确拆分 `GlobalRelativized`（`[deny,deny,allow]`）与 `PartitionedLocal`（`[deny,deny,deny]`）双形态真值；08 `race` 将阈值收紧为 `n < 2` 并构造 3 条 `@0` 同秒并发请求真实越过上限 `2` | `FIXED` |

### 2.3 Minor 修复核验与 Phase 4 衔接提示（4 / 4 已闭环）

1. **[m-1] 已修复**（`crates/dogwood-symcc/src/tier.rs:112-149, 304-337`）：新增 `BucketAgeRange::future_ticks_for_arrival` 与 `max_history_capacity`（有限密度 $d_0$ 下对含 `age == 0` 的桶自动扣减当前事件占用的 1 个配额），单测覆盖 `i64::MIN`/`i64::MAX` 与 `StrictTicks` 边界。
2. **[m-2] 已修复**（`docs/specs/architecture.md:47, 61-64, 74, 96, 128-131`）：文档字段名已与 `fragment`、`provider_tier`、`tier_used`、`env_outcomes`、`ProviderArgPath` 完全同步。
3. **[m-3] 已修复**（`fixtures/{06_*,07_*,08_*/race}/perimeter.json`）：三份 `perimeter.json` 所有层级键均严格匹配 `crates/dogwood-owl/src/perimeter.rs` 的 `#[serde(..., deny_unknown_fields)]` 契约；07 `expected.json:28-32` 已补充 `R4` 局部静态旁路与无 `static_exemptions` 联合核验说明。（Phase 4 实施提示：07 `critical_params` 声明 `["payload"]`，Phase 4 绑定比对时应按动作输入路径规范化匹配 `input.payload` / `context.input.payload`。）
4. **[m-4] 已修复**（`fixtures/08_quota_race_and_invalid_window/invalid_negative_window/expected.json:10`）：已增补 `dogwood_owl_validate_expected_exit: 1` 区分双 CLI 退出码。

---

## 3. 黄金夹具集（01~08）与工作区卫生终审

- **夹具真值矩阵**：`01`（零历史暴露面）、`02`（`5m => 1h` 窗口单调性 UNSAT）、`03`（`m=498/499` 单槽重数边界）、`04`（乱序到达时钟双引擎分歧）、`05`（`HostStrict` 溢出升级回归）、`06`（跨会话状态泄漏与双对称 pin 修复 + `perimeter.json`）、`07`（MCP 数据周界三件套 + 内联 Rhai Provider + `perimeter.json`）、`08`（`@0` 三并发响应配额竞态 + 负向非正窗口双退出码）**8 组全部 `PASS`**。
- **构建、静态检查与洁净度**：实测 `cargo test --workspace`（11 passed, 0 failed）与 `cargo clippy --workspace --all-targets -- -D warnings` 全部通过；工作区无临时产物残留，上游 `../dogwood` 仓库 `git status` 干净，全仓及本报告零违规句式。
