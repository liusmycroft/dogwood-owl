# Phase 5 全仓收官独立终审验收报告

## 1. 总体结论（Final Verdict）

- **Round 1 结论**：`PASS`（`0 Critical / 0 Major / 4 Minor`，无阻断缺陷，附 4 项细微勘误）。
- **Round 2 复审结论**：**`PASS`**（`0 Critical / 0 Major / 0 Minor`，Round 1 全部 `4/4 Minor` 已完整闭合，准予全仓收官交付）。
- **验收摘要**：经两轮全仓只读源码数学复核、基准数据与文档逐字段交叉比对及前台门禁实测，Phase 5 双层差分压测套件、全分级性能基准、见证具象化与纯 LIA 乘法短路编码数学健全，CLI 契约、库 API 与基准解读全部准确一致。

---

## 2. 核心源码、压测套件与文档契约核验结论

- **见证解码与纯 Cedar 事件物化**（`crates/dogwood-symcc/src/witness.rs:1410-1597, 1696-1757`）：
  - `materialize_pure_cedar_event` 完整遍历 `sig.side_pins`，同步写入对称 `Scope`（`principal`/`resource`）、非对称实体属性路径（`principal.*`/`resource.*`，经 `lookup_entity_attr_path` 支持嵌套记录与实体链）及 `Context` 路径值，满足 `Strict`/`Current` 镜像与 pin 符合性。
  - `decode_sexpr_to_value` 准确解析非限定 `(some v)` 与 `cvc5` 限定构造子 `((as some (Option T)) v)`，并通过零外部依赖 `format_datetime_millis`（`div_euclid`/`rem_euclid` + Hinnant 公历算法）与 `decode_cidr_prefix` 完整还原 `Datetime` 毫秒偏移及 `V4`/`V6` CIDR 前缀宽度。
- **纯 LIA 乘法短路数学等价性**（`crates/dogwood-symcc/src/encoder/tier2.rs:718-751`、`crates/dogwood-symcc/src/queries.rs:2495-2521`）：
  - `emit_lia_mul_i64` 基于事件槽整数域硬约束 `[-2^63, 2^63-1]`（`encoder/mod.rs:2344-2346`），在 $m \in \{0,1\}$ 时令蕴含前件 `(and (not (= m 0)) (not (= m 1)))` 为假并由外层 `ite` 直接返回 `0` 或 `x_smt`，在 $m \notin \{0,1\}$ 时唯一锁定 64 位补码位并线性分配求积，在任意 $m \in \mathbb{Z}$ 与 64 位有符号权值域上 100% 等价于 $m \cdot x$。
  - `emit_lia_mul_bounded` 在调用点（`queries.rs:2606, 2626`）受 `0 <= m <= max_m` 约束，`max_m > 2^20` 自动委托 `emit_lia_mul_i64`，`max_m <= 2^20` 对 $m \in \{0,1\}$ 短路并对 $2 \le m \le \text{max\_m}$ 唯一展开无符号二进制位，零漏报、零误报。
- **双层差分压测与全分级基准**（`crates/dogwood-owl/tests/{phase5_differential_fuzz.rs, phase5_benchmarks.rs}`）：
  - 日常层 5 项测试覆盖 320 条随机多事件迹（`1.71s`）；发布层并行覆盖 `F1..F6` 共 5,500 条迹、54,827 个提交事件、82 份独立重建重放见证，全矩阵零偏差且 `F5`（行 `1832-1833`）显式校验放行样本下界以杜绝 vacuous truth。
  - B1（17 组夹具 19 行策略）与 B2（`Curve 1..5`）均由 `Instant` 真实采样，与 `phase5-benchmarks.json`、`phase5-fuzz-summary.json` 数值 100% 一致；`README.md` 与 `docs/guide/cli-and-defects-guide.md` 全部 CLI 开关、退出码 `0/1/2`、JSON 契约、6 类缺陷修复示例及 7 项库 API 签名真实有效，零死链。

---

## 3. Round 1 轻微问题与 Round 2 闭合复核表（4/4 已根除）

| 编号 | Round 1 问题摘要 | 修复位置（精确行号） | Round 2 复核结论 | 状态 |
| :--- | :--- | :--- | :--- | :--- |
| **Minor-1** | Curve 5 将 `max_queries` 误写为每立方体预算 | `docs/benchmarks/phase5-benchmarks.md:112` | 已更正为单 `(RequestEnv, SigmaKind)`（单环境单摘要层）查询预算上限，与 `sa.rs:396-564` 及实战手册一致。 | **CLOSED** |
| **Minor-2** | Curve 1/3/4 编译期与预检短路同主路径优化归因混淆 | `docs/benchmarks/phase5-benchmarks.md:65, 89, 100, 130, 132-133` | 已准确区分 `short_circuited_unsat` / `run_dual_tier1` 短路与 `WindowChain` / `m ∈ {0,1}` LIA / 空绑定行折叠对 `analyze`、`validate` 的加速作用。 | **CLOSED** |
| **Minor-3** | 基准测试文件头注释采样轮数写为 4 次 | `crates/dogwood-owl/tests/phase5_benchmarks.rs:3` | 已同步为“每项热身 1 次后连续实测 3 次”，与 `MEASURED_RUNS = 3` 一致。 | **CLOSED** |
| **Minor-4** | 纯 Cedar 非对称实体属性 pin 与 `Datetime`/CIDR 解码局限 | `crates/dogwood-symcc/src/witness.rs:1477-1597, 1730-1735, 2285-2391` | 已补齐 `principal.*`/`resource.*` 属性读取、公历毫秒格式化及 `V4`/`V6` CIDR 前缀宽度解码（对齐 `IPNetPrefix` 编码），新增单测通过。 | **CLOSED** |

---

## 4. Round 2 全仓门禁与洁净度实测结果

- **Clippy 门禁**：`cargo clippy --workspace --all-targets --locked -- -D warnings` 退出码 `0`，本仓双 crate **0 错误、0 警告**。
- **全量默认测试**：`cargo test --workspace --locked` 退出码 `0`，共 **86 passed / 0 failed / 2 ignored**（`dogwood-owl` 单元 23 + Phase 4 集成 13 + 基准冒烟 1 + 日常差分 5；`dogwood-symcc` 单元 29 + 集成差分 15），总测试耗时约 `12.57s`。
- **代码与文风洁净度**：扫描 `crates/**`、`README.md`、`docs/guide/**`、`docs/benchmarks/**` 及本报告，确认 **0 处** `todo!` / `unimplemented!` 残留，**0 处**违禁句式。
- **相邻仓库只读核验**：`../dogwood`、`../cedar` 的 `git status --short` 与 `../cedar-owl` 已跟踪状态均为空（0 修改）。
