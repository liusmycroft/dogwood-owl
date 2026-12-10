# dogwood-owl

[![Rust: 1.85+](https://img.shields.io/badge/Rust-1.85%2B-orange.svg)](Cargo.toml)
[![Engine: cedar-policy-symcc 0.8.0 + cvc5](https://img.shields.io/badge/Engine-cedar--policy--symcc%200.8.0%20%2B%20cvc5-2ea44f.svg)](docs/specs/architecture.md)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](Cargo.toml)

[English](README.md) | 中文

**Dogwood 时序策略的静态访问分析与形式化验证工具**，对齐 `cedar-owl` / AWS IAM Access Analyzer 的静态分析能力，并针对 Dogwood 的时序语义与 Agentic 数据周界做专属扩展。

仓库由两个 crate 组成：

- **`dogwood-symcc`**（对标 `cedar-policy-symcc`）：Dogwood 策略的符号编译、四级可判定分类、同进程 `JoinedProxySolver` SMT 桥接，以及原生 `Authorizer::submit` + Rhai 重放门禁。所有反例见证必须通过原生重放验真才能签发。
- **`dogwood-owl`**（对标 `cedar-owl` / AWS IAM Access Analyzer）：五维时序分层抽象（`Sigma_zero` / `Sigma_may` / `Sigma_cond` 三层暴露面摘要）、四维 Agentic Data Perimeter 验证、6 类 Dogwood 专属静态缺陷检测，以及带 CI 退出码契约的 CLI。

## 核心能力对照

| Crate | 对标项目 | 核心能力 |
| :--- | :--- | :--- |
| `dogwood-symcc` | `cedar-policy-symcc` | 四级可判定阶梯（Tier-0 零历史 / Tier-1 保守过近似 / Tier-2 精确可判定片段 / Tier-3 有界 K 展开）；`JoinedProxySolver` 零拷贝拦截 Cedar SMT 脚本并追加时序约束，驱动长驻 `cvc5`；`ReplayVerifier` 以原生 `dogwood_language::Authorizer::submit` 逐步重放每个反例，Provider 猜测经单次原生 Rhai 复核（决策 1A） |
| `dogwood-owl` | `cedar-owl` / AWS IAM Access Analyzer | 五维（Principal / Action / Resource / Context / Temporal）分层抽象与双轨预言机；四维（Identity / Resource / Network / Flow）Agentic Data Perimeter 越界证明；6 类专属静态缺陷诊断；`text` / `json` 双协议报告与 `0` / `1` / `2` 退出码 |

| CLI 子命令 | Access Analyzer 对标 | 用途 |
| :--- | :--- | :--- |
| `analyze` | Access Findings（时序扩展） | 输出 `Sigma_zero` / `Sigma_may` / `Sigma_cond` 三层暴露面摘要，可选 `--perimeter` 四维周界检查 |
| `validate` | ValidatePolicy | 严格校验 + 非正窗口拦截 + 6 类 Dogwood 专属静态缺陷检测 |
| `check-no-new-access`（别名 `check-implies`） | CheckNoNewAccess | 逐 `RequestEnv` 证明新策略未相对旧策略扩大权限，支持 `cold` / `live` 双历史部署日程 |
| `check-equivalent` | —（双向等价门禁） | 逐 `RequestEnv` 证明两套策略在所选裁决口径下授权等价 |
| `check-disjoint` | CheckAccessNotGranted | 逐 `RequestEnv` 证明策略允许集与目标禁止访问策略互不相交 |

`check_never_errors`、`check_always_allows`、`check_always_denies`、`check_temporal_satisfiable` 以库 API 形式由 `dogwood_symcc` 提供（见[实战手册第 5 章](docs/guide/cli-and-defects-guide.md)），CLI 未暴露为独立子命令。

## 系统架构

```mermaid
flowchart TD
    subgraph L1["层 1：CLI 产品能力（crates/dogwood-owl/src/cli.rs）"]
        A["analyze（三层暴露面摘要 + 可选周界）"]
        V["validate（严格校验 + 6 类缺陷）"]
        C["check-no-new-access / check-equivalent / check-disjoint"]
    end

    subgraph L2["层 2：分析与诊断编排（dogwood-owl）"]
        SA["sa.rs：五维坐标树 + DualOracle + 串行 M1/M2 归约"]
        PE["perimeter.rs：四维周界查询 + 6 类专属缺陷检查"]
        RP["report.rs：ValidateReport / AnalyzeReport / ComparisonReport"]
    end

    subgraph L3["层 3：符号编译与四级求解（dogwood-symcc）"]
        BU["bundle.rs：CompiledDogwoodBundle（校验门禁 + SymEnv 缓存 + 双裁决项）"]
        TI["tier.rs：Tier-0/1/2/3 分类与 TierCertificate / ProofScope"]
        VE["verifier.rs：7 项高层验证 API"]
        WI["witness.rs：模型具体化 + ReplayVerifier 原生重放门禁"]
        SO["solver.rs：JoinedProxySolver 流式 SMT-LIB2 拦截"]
    end

    subgraph L4["层 4：官方授权与符号编译原语"]
        DW["dogwood-language / dogwood-ops（path = ../dogwood）"]
        CP["cedar-policy = 4.14.0 / cedar-policy-core = 4.14.0"]
        SY["cedar-policy-symcc = 0.8.0（experimental）"]
    end

    subgraph L5["层 5：SMT 求解后端"]
        CV["长驻 cvc5 子进程（--lang smt --tlimit-per，kill_on_drop）"]
    end

    A --> SA
    A --> PE
    V --> PE
    C --> VE
    SA --> VE
    PE --> VE
    SA --> RP
    PE --> RP
    VE --> BU
    VE --> TI
    VE --> WI
    BU --> SY
    TI --> SO
    WI --> DW
    BU --> DW
    SO --> SY
    SY --> CP
    SO --> CV
```

### 四级可判定阶梯与完整流水线

```mermaid
flowchart LR
    SRC[".dw 策略 + Cedar Schema + 事件 Schema"] --> B["CompiledDogwoodBundle<br/>校验门禁 / 执行树规范化 / SymEnv 缓存"]
    B --> CL{"classify_bundle<br/>四级分类"}
    CL --> T0["Tier-0<br/>零历史单点代数特化"]
    CL --> T1["Tier-1<br/>自由叶位 + 全域必要引理<br/>保守过近似"]
    CL --> T2["Tier-2<br/>扁平重数 / 命题自动机 /<br/>时钟密度完备片段"]
    CL --> T3["Tier-3<br/>最多 K 个历史槽<br/>有界展开 + CEGAR"]
    T0 --> J["JoinedProxySolver<br/>同进程拦截 + 增量代理求解"]
    T1 --> J
    T2 --> J
    T3 --> J
    J --> CV["cvc5<br/>check-sat / get-value / 冲突核"]
    CV -->|"UNSAT + ProofScope"| R["analyze / validate / check-*<br/>结构化报告"]
    CV -->|"SAT 模型"| W["witness.rs 具体化<br/>原生 Authorizer::submit 重放"]
    W -->|"核验一致"| VR["VerifiedReplay 反例"]
    W -->|"超出重放预算"| SB["SymbolicSatOverBudget<br/>符号存在证据"]
    VR --> R
    SB --> R
```

- **Tier-0**：空历史 `tau = {}` 的单点折叠，秒级回答冷启动暴露面。
- **Tier-1**：自由叶位过近似。UNSAT 构成全域证明，SAT 只作候选，禁止直接签发反例。
- **Tier-2**：带完备证书的精确片段。扁平重数采用 `1 -> d -> J` 惰性槽加宽（`J = 2d*ceil(log2(4d*Delta))`），大阈值限流无需物化事件序列。
- **Tier-3**：最多 `K` 个历史槽（`--max-history`，默认 8）的有界逐事件编码，`ProofScope.history_bound = Some(K)` 显式声明证明边界。

## 环境依赖与安装

1. **Rust >= 1.85**（workspace `edition = "2024"`）。
2. **相邻 Dogwood 仓库**：`dogwood-language` 与 `dogwood-ops` 以路径依赖锁定为 `../dogwood/dogwood-language` 与 `../dogwood/dogwood-ops`。目录布局须满足：

   ```text
   agent-safety/
   ├── dogwood/        # 上游 Dogwood 语言与运行时（只读路径依赖）
   └── dogwood-owl/    # 本仓库
   ```

3. **本地 `cvc5` 可执行文件**（建议 >= 1.0.5，实测 1.4.2）。从 [cvc5 GitHub Releases](https://github.com/cvc5/cvc5/releases) 下载静态二进制并放入 `PATH`。求解器按以下优先级定位：

   `--cvc5 <PATH>` / 配置文件 `cvc5_path` -> 非空环境变量 `CVC5` -> `PATH` 查找 -> 回退 `/opt/homebrew/bin/cvc5`。

4. **版本锁定**：`cedar-policy` 与 `cedar-policy-core` 锁定 `=4.14.0`，`cedar-policy-symcc` 锁定 `=0.8.0`（`experimental` feature）。升级须三者同步评估。

```bash
cargo build --release
cargo test --workspace
```

## 快速上手（基于 `fixtures/` 真实夹具）

所有子命令都要求全局参数 `--schema <actions.cedarschema>`；事件 schema 省略时使用 Dogwood 默认 pinned 事件 schema。以下命令均在仓库根目录直接可跑，注释标注实测退出码。

```bash
# 1. 三层暴露面摘要（夹具 01，exit 0；默认 --summary-mode all 输出 zero/may/cond）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  analyze --policy fixtures/01_zero_history_cold_start/policies.dw

# 2. 静态缺陷检测（夹具 10a，exit 1：检出 UnsatisfiableTemporalGuard + RedundantTemporalGuard）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/10_phase4_defects_and_sa/10a_unsat_and_redundant_guards/actions.cedarschema \
  --event-schema fixtures/10_phase4_defects_and_sa/10a_unsat_and_redundant_guards/events.dwschema \
  validate --policy fixtures/10_phase4_defects_and_sa/10a_unsat_and_redundant_guards/policies.dw

# 3. 显式登记静态豁免后保持 clean（夹具 10c，exit 0：旁路降级 INFO）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/actions.cedarschema \
  --event-schema fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/events.dwschema \
  validate --policy fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/policies.dw \
  --perimeter fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/perimeter.json

# 4. 跨版本新增权限门禁（夹具 05，默认 host-strict 口径 exit 1：溢出修复引入新增访问）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-implies \
  --old fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 4b. 同一对照切换 cedar-raw 口径（exit 0：旧版已经由兜底 permit 放行，无新增访问）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  --decision-mode cedar-raw \
  check-implies \
  --old fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 5. 授权等价门禁（夹具 01 自比较，exit 0）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  check-equivalent \
  --left fixtures/01_zero_history_cold_start/policies.dw \
  --right fixtures/01_zero_history_cold_start/policies.dw

# 6. 允许集不相交检查（夹具 05 新旧版本允许集存在交集，exit 1 并附重放反例）
cargo run -q -p dogwood-owl -- \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-disjoint \
  --policy fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --access fixtures/05_host_strict_overflow_escalation/new_policies.dw
```

加 `--format json` 可输出机器可读结构化报告。CI 退出码契约：`0` 合规/已证，`1` 检出违例或反例（含保守未决），`2` 输入/求解器错误。完整参数与语义开关见 [CLI 与缺陷修复实战手册](docs/guide/cli-and-defects-guide.md)。

## 测试与基准命令速查

| 场景 | 命令 | 说明 |
| :--- | :--- | :--- |
| 日常秒级回归 | `cargo test --workspace` | 双 crate 全部单测与集成测试（含 `phase4_e2e_and_properties`、`integration_and_diff`） |
| 大规模差分模糊压测 | `cargo test --release -p dogwood-owl --test phase5_differential_fuzz -- --ignored --nocapture` | 5,500 条随机多事件迹差分对照（F1–F6 六大策略族群），符号裁决与原生重放逐条比对 |
| 全分级性能基准评测 | `cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture` | Tier-0/1/2/3 各分级求解耗时与查询数基准，结果见 [phase5-benchmarks.md](docs/benchmarks/phase5-benchmarks.md) |

`--ignored` 用于显式启用标记为忽略的重量级测试；日常回归默认跳过这两类套件。

## 仓库目录与核心文档导航

```text
dogwood-owl/
├── Cargo.toml                  # workspace 根配置与统一版本锁定
├── crates/
│   ├── dogwood-symcc/          # 符号编译、四级求解、SMT 代理桥接、原生重放
│   └── dogwood-owl/            # 五维分层抽象、周界与缺陷诊断、CLI 入口
├── fixtures/                   # 17 组黄金夹具（01..10d），全部经原生 validate/replay 实测
└── docs/
    ├── specs/                  # 数学规范与系统架构契约
    ├── guide/                  # CLI 与缺陷修复实战手册
    ├── benchmarks/             # Phase 5 性能基准报告
    ├── reviews/                # Phase 1..4 评审记录
    └── research/               # 文献综合与背景研究
```

| 文档 | 内容 |
| :--- | :--- |
| [crates/dogwood-symcc](crates/dogwood-symcc/) | 四级可判定求解核心库：`CompiledDogwoodBundle`、`JoinedProxySolver`、`ReplayVerifier`、7 项高层验证 API |
| [crates/dogwood-owl](crates/dogwood-owl/) | 分析工具库与 CLI：`summarize_access`、`check_data_perimeter`、`run_static_defect_checks` |
| [fixtures/README.md](fixtures/README.md) | 17 组黄金夹具说明与 `manifest.json` 实测记录（`01..09d` 语义矩阵 + `10a..10d` 缺陷与摘要） |
| [docs/specs/math-model.md](docs/specs/math-model.md) | 统一数学规范：状态空间、四级完备性、分层抽象、四维周界与 6 类缺陷形式化定义 |
| [docs/specs/architecture.md](docs/specs/architecture.md) | 系统架构与最小化工程契约：模块边界、依赖锁定、CLI 契约 |
| [docs/guide/cli-and-defects-guide.md](docs/guide/cli-and-defects-guide.md) | CLI 全参数、JSON 契约、`perimeter.json` 配置、6 类缺陷 Before/After 修复实战、Rust 库集成 |
| [docs/benchmarks/phase5-benchmarks.md](docs/benchmarks/phase5-benchmarks.md) | Phase 5 全分级性能基准与差分模糊压测结果 |
| [docs/reviews/](docs/reviews/) | Phase 1 数学评审、Phase 2 架构评审、Phase 3 symcc 评审、Phase 4 owl 评审 |
