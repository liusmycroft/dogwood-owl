# Dogwood-OWL CLI 与静态缺陷修复实战手册

本手册覆盖 `dogwood-owl` CLI 的全部子命令与语义开关、三层暴露面摘要的 JSON 契约、四维 Agentic Data Perimeter 配置，以及 6 类 Dogwood 专属静态缺陷的诊断与修复对照。全部命令、参数、默认值与输出均逐字核对自 `crates/dogwood-owl/src/cli.rs`、`crates/dogwood-symcc/src/config.rs` 与真实 `--help` 输出；全部示例基于 `fixtures/` 实测。

- [第 1 章：CLI 子命令与全局语义开关全集](#第-1-章cli-子命令与全局语义开关全集)
- [第 2 章：三层暴露面摘要与 JSON 契约详解](#第-2-章三层暴露面摘要与-json-契约详解)
- [第 3 章：四维 Agentic Data Perimeter 配置指南](#第-3-章四维-agentic-data-perimeter-配置指南perimeterjson)
- [第 4 章：6 类静态缺陷诊断与修复实战](#第-4-章6-类-dogwood-专属静态缺陷诊断与修复实战)
- [第 5 章：Rust 库集成速查](#第-5-章rust-库集成速查)

## 第 1 章：CLI 子命令与全局语义开关全集

### 1.1 子命令总览

| 子命令 | 必选参数 | 职责 |
| :--- | :--- | :--- |
| `analyze` | `--policy <DW>` | 五维时序分层抽象，输出 `Sigma_zero` / `Sigma_may` / `Sigma_cond`；可选 `--perimeter` 周界检查 |
| `validate` | `--policy <DW>` | 严格校验 + 非正窗口拦截 + 6 类专属静态缺陷检测；可选 `--perimeter` 提供隔离键、配额与豁免契约 |
| `check-no-new-access`（可见别名 `check-implies`） | `--existing <DW>`（别名 `--old`）、`--new <DW>` | 逐 `RequestEnv` 证明新策略未扩大权限 |
| `check-equivalent` | `--left <DW>`、`--right <DW>` | 逐 `RequestEnv` 证明两套策略授权等价 |
| `check-disjoint` | `--policy <DW>`、`--access <DW>` | 逐 `RequestEnv` 证明策略允许集与目标禁止访问策略互不相交 |

三个 `check-*` 子命令均支持 `--update-mode <cold|live>`（默认 `cold`）与 `--switch-at <N>`（默认 `0`，仅 `live` 生效）：`cold` 对应双版本各自冷启动，`live` 对应在同一原始迹第 `switch_at` 步原地热更新。

### 1.2 全局参数（所有子命令通用）

| 参数 | 默认值 | 说明 |
| :--- | :--- | :--- |
| `--schema <PATH>` | 无（运行时必选） | Action schema（`.cedarschema`） |
| `--event-schema <PATH>` | Dogwood 默认 pinned 事件 schema | 事件 schema（`.dwschema`） |
| `--providers <PATH>` | 无 | 信息 Provider 声明 JSON |
| `--macros <PATH>` | 无 | 自定义宏库（`.dw`） |
| `--config <PATH>` | 无 | 分析器 JSON 配置（`AnalysisConfig`，见 1.5） |
| `--clock <nondecreasing\|arrival\|strict-ticks>` | `nondecreasing` | 时间戳约束纪律 |
| `--mirror <strict\|current\|unchecked>` | `strict` | 事件镜像与 pin 校验规则 |
| `--decision-mode <host-strict\|cedar-raw>` | `host-strict` | 裁决口径 |
| `--engine <global\|partitioned>` | `global` | 时序引擎执行形态 |
| `--domain <typed-image\|request\|submit>` | `typed-image` | 形式化查询域 |
| `--max-history <K>` | `8` | Tier-3 有界历史槽上限 K |
| `--timeout-ms <MS>` | `60000` | 单次 cvc5 查询超时（映射 `--tlimit-per`） |
| `--cvc5 <PATH>` | 自动发现 | 显式指定 cvc5 可执行文件 |
| `--format <text\|json>` | `text` | 报告输出格式 |

默认值组合锁定生产网关严格语义：`nondecreasing + strict + host-strict + global + typed-image`。CLI 显式开关覆盖 `--config` 文件中的同名字段。

### 1.3 语义开关含义

- **`--clock`**：`nondecreasing` 允许同秒多点、禁止时间倒退；`arrival` 按接收次序保留原始时间戳、允许乱序；`strict-ticks` 要求相邻已录入点严格递增至少 1 tick。乱序迹（夹具 04 到达序 `0, 100, 1`）在 `nondecreasing` 下被拒绝，在 `arrival` 下接受。
- **`--mirror`**：`strict` 执行严格镜像规则；`current` 允许请求侧缺席时保留已记录镜像值；`unchecked` 跳过 pin 与镜像检查。三者直接映射 `dogwood_language::MirrorRule`。
- **`--decision-mode`**：`host-strict` 采用宿主 fail-closed 口径 `A_strict = A_raw AND NOT Err`（求值错误判 Deny）；`cedar-raw` 采用原生 Cedar 跳过报错规则口径 `A_raw = G AND C`。夹具 05 的新增权限结论随口径翻转（见 README 快速上手 4/4b）。
- **`--engine`**：`global` 使用全局迹 + 相对化叶；`partitioned` 按 `partition_keys()` 物理分区 + 去序规范化叶。`arrival` 时钟下两种形态对 `previous` 的裁决可能分歧（夹具 04），禁止跨形态等价代换。
- **`--domain`**：`typed-image` 限定符号编译良构像；`request` 要求当前事件、scope 与原生实体构建通过检查；`submit` 容纳全部最终决策提交（含坏数据触发 Deny 的提交）。
- **`--max-history`**：Tier-3 有界展开的历史槽上限。结论附带 `ProofScope.history_bound = Some(K)`，仅证明长度 <= K 的历史内成立。

重放预算与 Tier-2 槽加宽参数没有独立 CLI 开关，通过 `--config` 文件配置（见 1.5）：`replay_budget.max_replay_events`（默认 10000）、`replay_budget.max_materialized_bytes`（默认 16 MiB）、`tier2.*`。

### 1.4 `analyze` 专属参数与退出码细则

| 参数 | 默认值 | 说明 |
| :--- | :--- | :--- |
| `--summary-mode <zero\|may\|cond\|all>` | `all` | 摘要口径；`all` 依次输出三层 |
| `--perimeter <JSON>` | 无 | 四维周界配置（见第 3 章） |
| `--max-dims <N>` | `8` | 分层抽象维度上限 |
| `--max-queries <N>` | `512` | 每环境查询预算上限 |

查询预算耗尽时，未拆细立方体以 `budget-capped-over-approx` 标签安全保留（零漏报），`truncated = true` 并写入 `warnings`，退出码保持 `0`。只有 `--perimeter` 检出越界时 `analyze` 才返回 `1`。

### 1.5 `--config` 配置文件（`AnalysisConfig`）

JSON 字段为 snake_case，枚举值为 kebab-case，启用 `deny_unknown_fields`（未知字段直接报错，退出码 `2`）：

```json
{
  "clock": "nondecreasing",
  "mirror": "strict",
  "decision_mode": "host-strict",
  "engine_mode": "global",
  "domain": "typed-image",
  "max_history_k": 8,
  "solver_timeout_ms": 60000,
  "cvc5_path": null,
  "tier2": {
    "lazy_slot_widening": true,
    "max_phys_history": 4611686018427387903,
    "shrink_delta_from_literals": true
  },
  "replay_budget": {
    "max_replay_events": 10000,
    "max_materialized_bytes": 16777216
  }
}
```

合法性边界：`solver_timeout_ms >= 1`；`tier2.max_phys_history < i64::MAX`（防计数回绕）；`replay_budget.max_replay_events >= 1`。

### 1.6 CI 退出码契约

| 退出码 | 常量 | 含义 |
| :--- | :--- | :--- |
| `0` | `EXIT_OK` | 合规/已证：无缺陷、无周界越界、无新增权限、等价成立、不相交成立 |
| `1` | `EXIT_FINDING` | 检出违例或反例：静态缺陷（High/Medium）、周界越界、新增权限、不等价、存在交集、策略校验失败，以及保守未决 `Unknown` |
| `2` | `EXIT_ERROR` | 输入/求解器错误：CLI 参数错误、I/O 错误、解析/lowering 错误、配置非法、cvc5 不可用或求解器超时异常 |

三条细则：

1. `validate` 将 `DogwoodValidation` 与 `InvalidTemporalWindow` 捕获映射为 `ValidationError` finding（High），返回 `1` 而非 `2`（夹具 08 `invalid_negative_window` 实测）。
2. `check-*` 的逐环境结论中，保守未决 `Unknown`（如 Provider Rhai 复核未复现候选模型）返回 `1`；求解器超时/异常类 `Unknown` 返回 `2`。
3. `validate` 的 `clean` 仅由 High/Medium 阻断级决定；只有 Info 提示项时 `clean = true`、退出码 `0`（夹具 10c 实测）。

## 第 2 章：三层暴露面摘要与 JSON 契约详解

### 2.1 三层摘要语义

`analyze` 对每个 `RequestEnv` 运行同一个 AccessSummary 主算法，按目标集与坐标族产出三层摘要（数学规范 §4.4）：

| 摘要 | 目标集合 | 坐标族 | 工程含义 |
| :--- | :--- | :--- | :--- |
| `Sigma_zero` | `pi_S(T ∩ Omega_0)` | 静态四族（P/A/R/C） | 冷启动零历史暴露面：空历史下即可放行的静态区域。归约证书使用 `Omega_0` |
| `Sigma_may` | `pi_S(T)` | 静态四族 | 全历史最大静态暴露面：每个静态区域对全部共享历史作存在求解 |
| `Sigma_cond` | `T` | 完整五族（P/A/R/C/T） | 条件暴露面 `(c_S \| c_T)`：静态区域携带时序解锁条件（如"15m 内存在 Auth"） |

具体允许投影满足包含链 `pi_S(T ∩ Omega_0) ⊆ pi_S(T ∩ Omega_K) ⊆ pi_S(T) ⊆ pi_S(T#)`。三层摘要各自独立保证覆盖性，层间集合包含来自投影链而非生成顺序。

### 2.2 预算封顶与零漏报机制

BFS 查询预算（`--max-queries`，默认 512）耗尽时，队列中未拆细的立方体整体保留为覆盖立方体，标记 `CubeStatus::BudgetCappedOverApprox`（JSON：`budget-capped-over-approx`），并置 `truncated = true`、写入预算封顶告警。过近似只放大报告范围，绝不丢弃真实允许点，因此零漏报；退出码保持 `0`。

夹具 10d 实测（`--summary-mode cond --max-queries 3`）：

```text
Sigma_cond @ (Owl::Agent, Owl::Action::"AdminPurge", Owl::Gateway) (dims=5, cubes=1, queries=3, minimal=false, truncated)
  C1: static={"action": "Owl::Action::\"AdminPurge\""} temporal={"temporal:count(Audit::notice@3600s)": ">= 3"} (BudgetCappedOverApprox)
warning: 预算封顶告警：Sigma_cond @ ... 达到查询上限（used=3/3），未拆细立方体已标记为 budget-capped-over-approx 安全过近似保留以确保零漏报
```

### 2.3 立方体可信标签（`CubeStatus`）

| JSON 值 | 含义 |
| :--- | :--- |
| `verified-irreducible` | 残余 `R_c ∩ T` 已取得原生重放见证，确认不可约 |
| `may` | 有界下界未能证真或混合残余下保守保留的覆盖立方体 |
| `budget-capped-over-approx` | 查询预算封顶保留的安全过近似（零漏报） |

只有全域 UNSAT 证书允许删减立方体（M2 语义独占核验），只有通过原生重放的见证允许签发 `verified-irreducible`。`global_minimality_certified = true` 当且仅当全部保留立方体均通过全域独占点核验。

### 2.4 `AnalyzeReport` JSON 结构

```json
{
  "summaries": [
    {
      "env": { "principal": "Owl::Agent", "action": "Owl::Action::\"Read\"", "resource": "Owl::Gateway" },
      "sigma_kind": "zero",
      "dimensions": ["action"],
      "cubes": [
        {
          "static_predicates": { "action": "Owl::Action::\"Read\"" },
          "temporal_predicates": {},
          "status": "verified-irreducible",
          "semantically_minimal": true,
          "witnesses": []
        }
      ],
      "queries_used": 2,
      "truncated": false,
      "global_minimality_certified": true,
      "proof_scope": { "domain": "typed-image", "clock": "nondecreasing", "mirror": "strict",
                       "decision_mode": "host-strict", "engine_mode": "global",
                       "provider_tier": "none", "tier_used": "tier0-zero-history", "history_bound": 0 }
    }
  ],
  "perimeter": null,
  "warnings": []
}
```

`sigma_kind` 取值 `zero` / `may` / `cond`；`temporal_predicates` 仅 `cond` 口径非空。`--perimeter` 存在时 `perimeter` 为 `PerimeterReport`（见第 3 章）。

### 2.5 证明作用域与结论契约

**`ProofScope`** 标明每条结论的确切适用域：`domain`、`clock`、`mirror`、`decision_mode`、`engine_mode`、`provider_tier`、`tier_used`、`history_bound`。`history_bound = null` 表示全域无界证明；`Some(k)` 表示仅限长度 <= k 的历史（Tier-0 恒为 0，Tier-3 为 K）。跨配置比较结论前必须先核对 `ProofScope` 一致。

**`TierCertificate`** 记载四级分类依据：`tier`（`tier0-zero-history` / `tier1-abstract-over` / `tier2-exact-decidable` / `tier3-bounded-k`）、`fragment`（`flat-multiplicity` / `propositional-automaton` / `horizon-density-bounded`）、`horizon_secs`、`density_cap`、`slot_schedule`（`1 -> d -> J` 惰性加宽计划）。

**`CheckOutcome`**（JSON 以 `status` 字段判别）：

| `status` | 含义 | 关键字段 |
| :--- | :--- | :--- |
| `proved` | 坏状态公式在声明域上 UNSAT，性质成立 | `scope` |
| `counterexample` | 已通过原生 `Authorizer::submit` 重放核验的反例 | `witness` |
| `symbolic-sat` | 数学域精确 SAT，但超出重放预算或无法物化 | `scope`、`required_len`、`reason`、可选 `witness` |
| `unknown` | 超时、不支持片段或 Provider Rhai 复核不符的保守降级 | `reason` |

**`WitnessStatus`**（JSON 以 `kind` 字段判别）：

- `verified-replay`：经原生 `dogwood_language::Authorizer::submit` 逐步重放，入库掩码、诊断错误与所选裁决口径全部核验一致。
- `symbolic-sat-over-budget`：携带 `required_len` 与 `max_replay`，仅作符号存在证据。强约束：超预算重数模型禁止标记为已验真反例（夹具 09c：`required_len = 25001 > max_replay = 10000`）。

**`ValidateReport`**：`clean`（bool）、`findings[]`（`kind`、`severity`：`high`/`medium`/`info`、可选 `policy_id`/`leaf_id`、`envs[]`、`message`、可选 `proof_scope`、`witnesses[]`）、`warnings[]`。

**`ComparisonReport`**（`check-*` 输出）：`kind`（`implies`/`equivalent`/`disjoint`）、`passed`（全部环境 `proved` 才为 true）、`env_outcomes[]`（逐环境 `env` + `outcome`，覆盖两侧策略集 `RequestEnv` 并集）。

## 第 3 章：四维 Agentic Data Perimeter 配置指南（`perimeter.json`）

`analyze --perimeter` 与 `validate --perimeter` 共用同一份部署契约 `PerimeterConfig`。全部结构启用 `deny_unknown_fields`：未知字段立即报配置错误（退出码 `2`）。越界查询为 `Theta_Omega AND A AND NOT(I_id AND I_res AND I_net AND I_flow)`。

### 3.1 字段全集

| 顶层字段 | 子字段 | 类型与含义 |
| :--- | :--- | :--- |
| `identity` | `trusted_orgs` | `String[]`：受信任组织实体 UID 或组集合 |
| | `trusted_org_attr` | `String?`：平台认证的可信组织属性路径（规则 T1） |
| | `delegation_actions` | `String[]`：委托事件动作及可信撤销检查开关 |
| `resource` | `trusted_owners` | `String[]`：受信任资源所有者集合 |
| | `readonly_public_exemptions` | `(String, String)[]`：显式只读公开白名单 `(action, resource)` 对 |
| `network` | `expected_vpcs` | `String[]`：受信任 VPC 集合 |
| | `expected_cidrs` | `String[]`：受信任 CIDR 集合（语法严格校验） |
| | `source_ip_attr` | `String?`：平台认证源 IP 上下文路径（T1，严禁指向 `context.input`） |
| | `vpc_attr` | `String?`：平台认证 VPC 上下文路径（T1，严禁指向 `context.input`） |
| | `trusted_providers` | `String[]`：允许外联的受信任 Provider 实现 ID |
| | `block_all_providers` | `bool`：`true` 时启用严格外联封禁（配合空 `trusted_providers` 拒绝全部外部 Provider） |
| `flow` | `untrusted_sources` | `String[]`：不可信外部输入源动作 |
| | `sensitive_sinks` | `String[]`：高敏写操作 / 外发汇动作 |
| | `trusted_approvals` | `String[]`：可信审批或受控清洗动作 |
| | `critical_params` | `Map<String, String[]>`：按汇动作声明的关键绑定参数集 `Crit(a)`（规则 T2） |
| | `approval_lifetime_secs` | `u64?`：审批记录最大有效时长（秒） |
| `expected_isolation_keys` | — | `String[][]`：业务期望隔离键路径列表 J（缺陷 #3 单迹双掩码检查与信息流隔离） |
| `quota_rules` | — | `QuotaRuleConfig[]`：完成事件驱动配额规则（缺陷 #6） |
| `static_exemptions` | — | `StaticExemptionDecl[]`：显式静态豁免组合（缺陷 #4 分级判别） |

`QuotaRuleConfig`：`request_action`、`completion_action`、`intended_limit`（u64）、`window_secs`（u64）、可选 `weight_field`（Sum 型配额的用量字段路径；Count 型权重恒为 1）。

`StaticExemptionDecl`：`guarded_policy_id`（被护栏保护的规则 lowering 后 ID）+ `exempt_policy_ids`（获准静态旁路的规则 ID 列表）。

### 3.2 维度激活条件

`check_data_perimeter` 按声明内容选择性启用维度：

- `identity`：`trusted_orgs` 或 `delegation_actions` 非空；
- `resource`：`trusted_owners` 非空；
- `network`：`trusted_providers`、`expected_vpcs`、`expected_cidrs` 任一非空，或 `block_all_providers = true`；
- `flow`：`sensitive_sinks` 非空，且 `trusted_approvals` 或 `untrusted_sources` 非空。

信任绑定规则（数学规范 §5.1）：**T1** 信任根只接受平台认证字段或经证明的记录来源，模型载荷中的自称身份不获得平台信任；**T2** 审批与委托同时绑定隔离域、主体、操作、资源和关键载荷，相关字段缺席使绑定失败；**T3** 历史安全属性使用当时可信记录的快照；**T4** Provider 正信任结论来自已证实现、真实参数等值和输出契约。

### 3.3 完整配置范例（夹具 07 实测通过严格反序列化）

```json
{
  "identity": { "trusted_orgs": [], "trusted_org_attr": null, "delegation_actions": [] },
  "resource": { "trusted_owners": [], "readonly_public_exemptions": [] },
  "network": {
    "expected_vpcs": [], "expected_cidrs": [],
    "trusted_providers": ["Taint::Score"]
  },
  "flow": {
    "untrusted_sources": ["Owl::Action::\"ExternalRead\""],
    "sensitive_sinks": ["Owl::Action::\"Exfil\""],
    "trusted_approvals": ["Owl::Action::\"Cleanse\""],
    "critical_params": { "Owl::Action::\"Exfil\"": ["payload"] },
    "approval_lifetime_secs": 600
  },
  "expected_isolation_keys": [["callerPrincipal"]],
  "quota_rules": [],
  "static_exemptions": []
}
```

语义：`ExternalRead` 为不可信源、`Exfil` 为高敏汇、`Cleanse` 为可信审批；`Crit(Exfil) = {payload}` 要求审批记录与当前外发在 `payload` 上域等值绑定；唯一可信外联 Provider 为 `Taint::Score`。

配额规则范例（夹具 08 race）：

```json
"quota_rules": [
  {
    "request_action": "Owl::Action::\"Call\"",
    "completion_action": "Owl::Action::\"Call\"",
    "intended_limit": 2,
    "window_secs": 3600
  }
]
```

静态豁免范例（夹具 10c）：

```json
"static_exemptions": [
  { "guarded_policy_id": "policy_0", "exempt_policy_ids": ["policy_1"] }
]
```

### 3.4 三个夹具的用法与实测结果

- **夹具 06**：`expected_isolation_keys = [["callerPrincipal"], ["sessionId"]]` 声明双键隔离。缺陷版 `events.dwschema` 仅 pin `callerPrincipal`，`validate --perimeter` 检出 `CrossPartitionStateBleed`（High，exit 1）；换用 `events_fixed.dwschema` 后 `Validate: PASS (0 findings)`（exit 0，实测）。
- **夹具 07**：`analyze --summary-mode zero --perimeter` 实测检出 flow 维越界（exit 1）：`高敏汇动作可在缺少同隔离域有效绑定审批或未经清洗的情况下放行`，对应 R4 admin 无条件旁路。network 维附带 Tier-0 有界证明告警（`history_bound = 0`），提示仅证明零历史内无越界。
- **夹具 10c**：`static_exemptions` 显式登记 `policy_0/policy_1` 豁免组合后，`validate --perimeter` 将旁路降级 INFO，`clean = true`、exit 0（实测）。

### 3.5 `PerimeterReport` JSON 结构

```json
{
  "clean": false,
  "violations": [
    {
      "dimension": "flow",
      "env": { "principal": "Owl::Agent", "action": "Owl::Action::\"Exfil\"", "resource": "Owl::Gateway" },
      "message": "高敏汇动作可在缺少同隔离域有效绑定审批或未经清洗的情况下放行",
      "outcome": { "status": "counterexample", "witness": { "status": { "kind": "verified-replay" }, "...": "..." } }
    }
  ],
  "dimension_scopes": { "network": { "tier_used": "tier0-zero-history", "history_bound": 0, "...": "..." } },
  "warnings": ["有界证明告警：数据周界维度 `network` 处于 Tier0ZeroHistory（K=0）有界检验作用域，仅证明长度 <= 0 历史内无越界"]
}
```

`dimension` 取值 `identity` / `resource` / `network` / `flow`。任一维度处于有界作用域时，`warnings` 明确声明证明边界，审计时不得将有界结论当作全域结论使用。

## 第 4 章：6 类 Dogwood 专属静态缺陷诊断与修复实战

`validate` 的严重级契约：`High`/`Medium` 阻断（`clean = false`，exit 1）；`Info` 仅提示（`clean` 保持 true）。另有第 7 种 `ValidationError` 承接前端校验与非正窗口错误（夹具 08 `invalid_negative_window` 实测：`0s` 与 `-5m` 各报一条 High，exit 1）。以下每类缺陷均给出风险机理、真实夹具 Before 代码、实测检出输出与修复 After 代码。

### 4.1 缺陷 #1：`UnsatisfiableTemporalGuard`（不可满足时序守卫）

**风险机理**：同体谓词下 `within 5m P` 蕴含 `within 1h P`（窗口包含链），合取 `within 5m P && !(within 1h P)` 在全部可达历史恒假。规则形同虚设，部署要求的拒绝守卫被静默禁用。朴素叶松弛把两个 `formerly` 叶当独立布尔会产生假反例；检查器按窗口单调性引理连接叶，签发全域 UNSAT 证书。判定跨全部可达 `RequestEnv` 聚合：全覆盖报 High，单环境退化降 Info。

**Before（夹具 10a R1，`policies.dw`）**：

```dogwood
permit (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when temporal {
    formerly within 5m Owl::Action::"Approve"::notice{} &&
    !(formerly within 1h Owl::Action::"Approve"::notice{})
};
```

**检出结果（实测 exit 1）**：

```text
- [HIGH][UnsatisfiableTemporalGuard] policy=policy_0 leaf=policy_0__temporal_0:
  规则 `policy_0` 的时序叶 `policy_0__temporal_0` 在全部可达环境均不可满足
```

**After（保留单一窗口，删除矛盾合取项）**：

```dogwood
permit (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when temporal {
    formerly within 5m Owl::Action::"Approve"::notice{}
};
```

若业务意图是"5 分钟内有审批且 1 小时内无重复审批"，两个窗口必须作用于不同事件体或不同谓词，避免同体异窗矛盾。

### 4.2 缺陷 #2：`RedundantTemporalGuard`（恒真冗余时序守卫）

**风险机理**：Dogwood 采用 Observe-Before-Decide——当前决策事件求值前已入库。以 `Transfer::request{}` 空谓词守卫 Transfer 自身时，当前请求恒匹配自身，该叶在全部可达 Transfer 请求上恒真，守卫提供零保护。检查器证明 `Read_reach AND NOT H_guard` 全域 UNSAT 后报位置级冗余。

**Before（夹具 10a R2）**：

```dogwood
permit (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m Owl::Action::"Transfer"::request{}
};
```

**检出结果（实测 exit 1）**：

```text
- [HIGH][RedundantTemporalGuard] policy=policy_1 leaf=policy_1__temporal_0:
  规则 `policy_1` 的时序叶 `policy_1__temporal_0` 在全部可达环境恒为真（冗余守卫）
```

**After（守卫改为异体审批事件，恢复真实护栏语义）**：

```dogwood
permit (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m Owl::Action::"Approve"::request{}
};
```

删除整条规则前必须另跑 `check-equivalent` 确认策略集语义不变（冗余叶不等于冗余规则）。

### 4.3 缺陷 #3：`CrossPartitionStateBleed`（跨分区状态泄漏）

**风险机理**：事件 schema 缺失对称 pin 时，同一 principal 的不同会话共享分区，会话 A 的审批历史泄入会话 B 的裁决。检查器采用单迹双掩码差分：同一条原始迹上同步编译实际可见掩码与期望隔离掩码（`SameKey_J`），两侧原生重放裁决不同才确证，避免双迹 O(K^2) 子序列同构。期望隔离键来自 `perimeter.json` 的 `expected_isolation_keys`。

**Before（夹具 06 缺陷版 `events.dwschema`：`sessionId` 为普通字段，无 pin）**：

```dogwood
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource:  resourceType(A),
    requestId:       String,
    sessionId:       String,
}
```

**检出结果（实测 exit 1，附双侧重放见证）**：

```text
- [HIGH][CrossPartitionStateBleed]: 环境 (Owl::Agent, Owl::Action::"Transfer", Owl::Gateway)
  存在跨分区状态泄漏：历史事件跨越期望隔离键 [callerPrincipal, sessionId] 改变了最终授权裁决
  status: VerifiedReplay
  replay[actual_trace]: Allow (errors=0)
  replay[isolated_subtrace]: Deny (errors=0)
```

**After（夹具 06 `events_fixed.dwschema`：双对称 pin，分区键升级为二元组）**：

```dogwood
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource:  resourceType(A),
    requestId:       String,
    pin sessionId:   String = context.sessionId,
}
```

`sessionId` 须同时声明为 Cedar context 字段，pin 右值 `context.sessionId` 方可引用。`response` 事件做同样修复。实测换用修复版 schema 后 `Validate: PASS (0 findings)`，exit 0。

### 4.4 缺陷 #4：`UnconditionalPermitBypassingTemporalGuard`（无条件 permit 旁路时序护栏）

**风险机理**：不带任何时序叶的 permit 规则可在时序护栏失败时仍然放行。检查器区分两级：

- **全覆盖遮蔽**（High）：`S_g AND NOT T_g AND NOT A_{P\{r_g}}` 全域 UNSAT 且守卫失败域可满足——护栏被完全架空；
- **局部静态旁路**（Medium）：某条无条件 permit 在局部域（如特定 admin 主体）绕过护栏，且未在 `static_exemptions` 登记；已登记组合降级 Info（夹具 10c 的应急放行模式）。

**Before（夹具 07 R4：admin 无条件外发许可，旁路 R3 的 Cleanse 审批护栏）**：

```dogwood
permit (
    principal == Owl::Agent::"admin",
    action == Owl::Action::"Exfil",
    resource
);
```

**检出结果（实测 exit 1）**：

```text
- [MEDIUM][UnconditionalPermitBypassingTemporalGuard] policy=policy_2:
  无条件规则 `policy_3` 在局部域绕过带时序护栏的规则 `policy_2`，且未在 static_exemptions 显式声明豁免
  status: VerifiedReplay
  events (1): [0] ts=0 Owl::Action::"Exfil"::request principal=Some("Owl::Agent::\"admin\"")
  replay[policy]: Allow (errors=0)
```

**After 方案 A（给 admin 规则补上与 R3 相同的时序护栏）**：

```dogwood
permit (
    principal == Owl::Agent::"admin",
    action == Owl::Action::"Exfil",
    resource
)
when temporal {
    formerly within 10m Owl::Action::"Cleanse"::request{ input.payload: context.input.payload }
};
```

**After 方案 B（合法应急通道：显式登记静态豁免，夹具 10c 模式）**：保留窄主体静态放行规则，在 `perimeter.json` 登记组合：

```json
"static_exemptions": [
  { "guarded_policy_id": "policy_0", "exempt_policy_ids": ["policy_1"] }
]
```

登记后实测输出 `[INFO] ...（已在 static_exemptions 显式声明豁免）`，`Validate: PASS (0 blocking findings, 1 info)`，exit 0。豁免主体必须收窄到专用应急身份（如 `breakglass`），禁止对宽主体登记豁免。

### 4.5 缺陷 #5：`ShadowedForbid`（被遮蔽 forbid）

**风险机理**：同作用域下 `amount >= 2000` 的命中集被 `amount >= 1000` 完全覆盖，删除窄 forbid 后策略语义不变。冗余 forbid 制造虚假安全感，掩盖真实边界位置。检查器删除候选后重跑 lowering 得 `P_{-f}`，在同一原始域双向核验 `A_P XOR A_{P_{-f}}` 全域 UNSAT（删除可能改变提升 Provider、错误位与原生组装，必须处理两方向）。

**Before（夹具 10b R3）**：

```dogwood
forbid (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when { context.input.amount >= 2000 };
```

**检出结果（实测 exit 1）**：

```text
- [MEDIUM][ShadowedForbid] policy=policy_2:
  forbid 规则 `policy_2` 被遮蔽或不可达：移除该规则后策略集在全部适用环境上授权等价
```

夹具样例迹实证：amount=2500 的裁决携带 determining rules `[1, 2]`，宽 forbid（R2）单独已足够拒绝。

**After（删除 R3，保留承载真实边界的 R2）**：

```dogwood
forbid (
    principal,
    action == Owl::Action::"Transfer",
    resource
)
when { context.input.amount >= 1000 };
```

修复后用 `check-equivalent --left 修复前 --right 修复后` 复核双向等价（预期 exit 0），再合入。若业务确需 2000 档差异化处置（如升级审批而非直接拒绝），应改写为不同动作或不同效果的可区分规则，而非保留被遮蔽 forbid。

### 4.6 缺陷 #6：`ResponseBasedRateLimitRace`（完成事件限流并发竞态）

**风险机理**：仅统计 `response`（完成事件）的限流对在途 `request` 不可见。并发请求在完成事件入库前都读到陈旧计数，全部放行，真实在途数越过业务上限。检查器采用"Tier-2 重数槽承载已闭合历史配额 + 末端 2 个并发在途请求槽"混合编码，避免按 `intended_limit` 线性展开前缀；业务上限与窗口来自 `perimeter.json` 的 `quota_rules`。

**Before（夹具 08 race：只计 `Call::response`，`n < 2` 放行）**：

```dogwood
permit (
    principal,
    action == Owl::Action::"Call",
    resource
)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (Owl::Action::"Call"::response{ input.user: context.input.user } && tp(t))
        )) == n && n < 2
    )
};
```

**检出结果（实测 exit 1，3 个同时间戳并发在途请求全部放行）**：

```text
- [HIGH][ResponseBasedRateLimitRace]: 动作 `Owl::Action::"Call"` 存在完成事件配额竞态：
  并发在途请求在 `Owl::Action::"Call"` 完成事件记录前绕过上限 2（窗口 3600s）
  status: VerifiedReplay
  events (3): [0..2] ts=0 Owl::Action::"Call"::request
  replay[quota_race]: Allow (errors=0)
```

**After（改计 `request` 事件，在途调用立即占用配额槽）**：

```dogwood
permit (
    principal,
    action == Owl::Action::"Call",
    resource
)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (Owl::Action::"Call"::request{ input.user: context.input.user } && tp(t))
        )) == n && n < 3
    )
};
```

阈值换算须计入 Observe-Before-Decide：当前请求求值前已入库并计入 `n`。`n < 3` 表示含当前请求的总计数至多 2，即任意时刻至多 2 个在途调用，与 `intended_limit: 2` 对齐；沿用 `n < 2` 则收紧为至多 1 个在途调用。若业务要求"完成数 + 在途数"联合封顶，可同时统计两类事件并按同一阈值约束。修复后重跑 `validate --perimeter`，预期该 finding 消失。

## 第 5 章：Rust 库集成速查

宿主网关或 CI 工具可直接依赖两个 crate，绕过 CLI 文本层调用核心结构体。全部验证 API 为 async（tokio），运行时需要可用的 `cvc5`。

### 5.1 依赖声明

```toml
[dependencies]
dogwood-symcc = { path = "../dogwood-owl/crates/dogwood-symcc" }
dogwood-owl = { path = "../dogwood-owl/crates/dogwood-owl" }
dogwood-language = { path = "../dogwood/dogwood-language" }
tokio = { version = "1", features = ["rt", "macros"] }
serde_json = "1"
```

### 5.2 编译入口：`CompiledDogwoodBundle`

```rust
use dogwood_language::{PolicySchema, ServiceSchema};
use dogwood_symcc::{AnalysisConfig, CompiledDogwoodBundle};

let policy_src = std::fs::read_to_string("policies.dw").expect("读取策略");
let action_schema = std::fs::read_to_string("actions.cedarschema").expect("读取 schema");
let event_schema = std::fs::read_to_string("events.dwschema").expect("读取事件 schema");

let policy_schema = PolicySchema::from_cedarschema_str(&action_schema)?;
let service_schema = ServiceSchema::builder()
    .event_schema_str(&event_schema)
    .build()?;
let config = AnalysisConfig::default(); // 生产严格默认；字段见第 1 章 1.5

// 唯一编译入口：校验门禁 -> 执行树规范化 -> SymEnv 缓存 -> 双裁决项提取
let bundle = CompiledDogwoodBundle::from_source(
    &policy_src, &service_schema, &policy_schema, &config,
)?;
```

校验失败返回 `Error::DogwoodValidation`，非正窗口返回 `Error::InvalidTemporalWindow`；`bundle.validation_warnings()` 提供非阻断告警。

### 5.3 三层摘要、周界与缺陷诊断（`dogwood_owl`）

```rust
use dogwood_owl::{
    AccessSummaryBudget, PerimeterConfig, SigmaKind,
    summarize_access, check_data_perimeter, run_static_defect_checks,
};

// 五维分层抽象：逐 RequestEnv 返回 AccessSummaryResult
let budget = AccessSummaryBudget { max_dims: 8, max_queries: 512 };
let summaries = summarize_access(&bundle, SigmaKind::Cond, &budget, &config).await?;

// 四维周界：PerimeterConfig 与 perimeter.json 逐字段一致（deny_unknown_fields）
let perimeter: PerimeterConfig =
    serde_json::from_str(&std::fs::read_to_string("perimeter.json").expect("读取周界"))?;
let perimeter_report = check_data_perimeter(&bundle, &perimeter, &config).await?;

// 6 类静态缺陷全量诊断（perimeter 可选：提供隔离键/配额/豁免契约）
let findings = run_static_defect_checks(&bundle, Some(&perimeter), &config).await?;
let report = dogwood_owl::ValidateReport::from_findings(findings, bundle.validation_warnings().to_vec());
```

单项缺陷检查器同样公开：`check_temporal_guard_degeneracy`（#1/#2）、`check_cross_partition_state_bleed`（#3）、`check_unconditional_permit_bypass`（#4）、`check_shadowed_forbid`（#5）、`check_response_based_rate_limit_race`（#6）。

### 5.4 七项高层验证 API（`dogwood_symcc`）

| API | 坏状态公式 | 签名要点 |
| :--- | :--- | :--- |
| `check_never_errors` | `Theta_Omega AND Err_P` | `(&bundle, &config) -> Result<CheckOutcome>` |
| `check_always_allows` | `Theta_Omega AND NOT A_P` | 同上 |
| `check_always_denies` | `Theta_Omega AND A_P` | 同上 |
| `check_implies` | `Theta_Omega AND A_new AND NOT A_old` | `(&new, &old, schedule, &config) -> Result<ComparisonReport>` |
| `check_equivalent` | `Theta_Omega AND (A_left XOR A_right)` | 同上 |
| `check_disjoint` | `Theta_Omega AND A_policy AND A_access` | 同上 |
| `check_temporal_satisfiable` | `Theta_Omega AND Read_{r,l} AND b_l` | `(&bundle, rule_id, leaf_id, &config) -> Result<CheckOutcome>` |

```rust
use dogwood_symcc::{DeploymentSchedule, check_implies, check_never_errors};

let never_errors = check_never_errors(&bundle, &config).await?;
let gate = check_implies(
    &new_bundle, &old_bundle,
    DeploymentSchedule::ColdStart, // 或 LiveUpdate { switch_at: 3 }
    &config,
).await?;
if !gate.passed {
    // gate.env_outcomes 逐环境携带 Proved / Counterexample / SymbolicSat / Unknown
}
```

### 5.5 集成护栏

1. **反例消费**：只把 `WitnessStatus::VerifiedReplay` 当作已验真反例；`SymbolicSatOverBudget` 仅表示符号存在证据，禁止据此宣称重放复现。
2. **作用域核对**：跨配置缓存或比较结论前核对 `ProofScope`（clock/mirror/decision_mode/engine_mode/domain/provider_tier/history_bound）一致。
3. **保守未决**：`CheckOutcome::Unknown` 用 `is_conservative_unknown()` 区分抽象降级（按风险处置）与求解器异常（按基础设施故障处置）。
4. **嵌入 CLI**：`dogwood_owl::cli::{Cli, execute}` 公开，`execute(cli).await` 返回 `(exit_code, formatted_stdout)`，可在宿主进程内复用与命令行完全一致的报告与退出码契约。