# Dogwood-OWL 黄金策略基准测试集

本目录提供 10 组结构化策略夹具，覆盖 dogwood-owl 静态分析的核心判定路径。每组夹具包含真实语法的 `.dw` 策略、`.cedarschema` 动作 schema、`.dwschema` 事件 schema，以及描述预期静态断言的 `expected.json`。所有正向夹具均经 `dogwood-cli` 原生 `validate` 与 `replay` 实测通过，负向夹具经实测确认被拒绝。

## 目录结构

```
fixtures/
├── README.md
├── manifest.json
├── 01_zero_history_cold_start/
├── 02_window_monotonicity_spurious/
├── 03_high_threshold_multiplicity/
├── 04_arrival_clock_divergence/
├── 05_host_strict_overflow_escalation/
├── 06_cross_partition_state_bleed/
├── 07_agentic_data_perimeter_trifecta/
├── 08_quota_race_and_invalid_window/
│   ├── race/
│   └── invalid_negative_window/
├── 09_full_operator_matrix/
│   ├── 09a_sum_quota_guard/
│   ├── 09b_since_and_value_binder/
│   ├── 09c_over_budget_50k_count/
│   └── 09d_provider_congruence_vs_rhai/
└── 10_phase4_defects_and_sa/
    ├── 10a_unsat_and_redundant_guards/
    ├── 10b_shadowed_forbid/
    ├── 10c_declared_exemption_clean/
    └── 10d_multi_tier_access_summary/
```

## 文件约定

每组夹具包含以下文件：

- `policies.dw`：策略集。05 组提供 `old_policies.dw` 与 `new_policies.dw` 两个版本。09d 组提供 `policies_sat.dw` 与 `policies_rhai_blocked.dw` 对照对。
- `actions.cedarschema`：Cedar 动作 schema，命名空间统一为 `Owl`。
- `events.dwschema`：事件 schema DSL。06 组另附修复版 `events_fixed.dwschema`。09b、09c 组声明 history-only `notice` 事件类；09c 组显式声明 `max_window = 24h`。
- `providers.json`：信息 provider 声明（07、09d 组）。
- `sample_trace.log`：dogwood replay 原生事件迹。
- `sample_trace.jsonl`：结构化事件流镜像，每行一个 JSON 事件。
- `expected.json`：预期静态分析断言与 replay 裁决。
- `perimeter.json`：机器可读部署契约（06、07、08 race、10c 组），字段严格对齐 `dogwood-owl` 的 `PerimeterConfig` serde 契约（全部 `deny_unknown_fields`），声明四维周界、`expected_isolation_keys`、`quota_rules` 与 `static_exemptions`。

所有 schema 工件均通过 `dogwood schema action` 与 `dogwood schema event` 单独校验。

## 校验命令

正向夹具校验（预期 exit 0）：

```sh
dogwood validate policies.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema
```

07 组附加 provider：

```sh
dogwood validate policies.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema \
  --providers providers.json
```

09d 组对两份策略分别附加 provider 校验与重放（`policies_sat.dw` 与 `policies_rhai_blocked.dw`）：

```sh
dogwood replay policies_sat.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema \
  --providers providers.json \
  --trace sample_trace.log
```

事件迹重放：

```sh
dogwood replay policies.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema \
  --trace sample_trace.log
```

负向夹具校验（08 invalid_negative_window，上游 `dogwood validate` 预期 exit 2；`dogwood-owl validate` 将窗口错误映射为 `ValidationError`，预期 exit 1，即 `EXIT_FINDING`）：

```sh
dogwood validate policies.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema
```

## 夹具一览

| 组 | 标题 | 分析目标 | 极性 | validate |
|----|------|----------|------|----------|
| 01 | 零历史冷启动暴露面分离 | Tier-0 零历史折叠与 Σ_zero | 正向 | exit 0 |
| 02 | 同体异窗单调性消除假反例 | Tier-1/2 窗口单调性引理 | 正向 | exit 0 |
| 03 | 大阈值限流单重数槽边界 | Tier-2 单重数槽 m=498/499（总计数 499/500） | 正向 | exit 0 |
| 04 | 乱序到达时钟 previous 分歧 | Nondecreasing 与 Arrival 时钟 | 正向 | exit 0 |
| 05 | 宿主严格溢出升级 | M-1 check-no-new-access | 正向 | exit 0 |
| 06 | 跨会话状态泄漏 | CrossPartitionStateBleed | 正向 | exit 0 |
| 07 | MCP 数据周界三件套 | I_tflow 与无状态 permit 绕过 | 正向 | exit 0 |
| 08 race | response 计数并发竞态 | ResponseBasedRateLimitRace | 正向 | exit 0 |
| 08 invalid | 非正窗口准入拦截 | 非法时序窗口验证错误 | 负向 | exit 2 |
| 09a | sum 额度守卫线性贡献槽 | Sum 投影与 999/1000 总额边界 | 正向 | exit 0 |
| 09b | since 阻断与变量绑定关联 | Tier-3 有界关系展开 | 正向 | exit 0 |
| 09c | 超预算高配额熔断 | 决策 2A SymbolicSatOverBudget | 正向 | exit 0 |
| 09d | Provider 同余对 Rhai 复核 | 决策 1A 降级 Unknown | 正向 | exit 0 |
| 10a | 同体异窗矛盾与自匹配冗余 | Unsatisfiable/RedundantTemporalGuard | 正向 | exit 0 |
| 10b | 嵌套 forbid 完全遮蔽 | ShadowedForbid | 正向 | exit 0 |
| 10c | 显式登记静态豁免 | 旁路分级降级 INFO，clean=true | 正向 | exit 0 |
| 10d | 三层摘要与小预算封顶 | 决策 1A 三层 Σ 与决策 2A BudgetCappedOverApprox | 正向 | exit 0 |

## 关键语义说明

### 02 窗口单调性方向

`within 5m` 窗口包含于 `within 1h` 窗口。同体谓词下 `within 5m P` 蕴含 `within 1h P`，因此合取 `within 5m P && !(within 1h P)` 恒假（UNSAT）。朴素叶松弛把两个 `formerly` 叶当作独立布尔，产生假反例；窗口单调性引理按包含链连接叶，精确证明 UNSAT。

### 03 先观察后裁决

`Call::request` 为 decision event，求值前已入库并匹配自身谓词，恒贡献计数 +1。历史代表槽重数 m 对应总计数 n = 1 + m：R1（n < 500）的最大历史重数为 m=498（n=499），R2（n >= 500）的最小触发历史重数为 m=499（n=500）。该语义已用阈值 2 的临时策略经 CLI replay 实证（首请求 n=1 放行，次请求 n=2 拒绝）。

### 04 时钟纪律

事件迹 `@N` 中的 `N` 即时间戳（i64），到达序为行序。样例迹到达序为 `0, 100, 1`，时间戳乱序。Nondecreasing 纪律拒绝该迹；Arrival 纪律接受该迹，两种引擎形态在 ts=1 处裁决分歧：GlobalRelativized 的相对化 `previous` 跳过超窗前驱 ts=100 命中 ts=0，判 `[deny, deny, allow]`；PartitionedLocal 的局部 `previous` 只读紧邻前驱 ts=100，负年龄 -99 落窗外，判 `[deny, deny, deny]`。原生 CLI replay 默认走 GlobalRelativized 形态。dogwood-owl 须将时钟纪律与引擎形态绑定，禁止 Arrival 下跨形态等价代换。

### 05 双口径

CLI replay 采用 CedarRaw 口径：溢出规则报错被跳过，宽泛 permit 放行，裁决为 allow 并携带溢出错误诊断。HostStrict 口径将求值错误判为 Deny。check-no-new-access 在 HostStrict 下检测到新版本引入新增访问，在 CedarRaw 下无新增访问。

### 06 分区键

缺陷版 `events.dwschema` 仅 pin `callerPrincipal`，`sessionId` 为普通字段。同一 principal 的两个会话共享分区，会话 sA 的审批泄入会话 sB 的裁决。修复版 `events_fixed.dwschema` 对 `callerPrincipal` 与 `sessionId` 双对称 pin，分区键为二元组，泄漏关闭。`sessionId` 须声明为 Cedar context 字段，pin 右值 `context.sessionId` 方可引用。

### 07 provider 加载

CLI 经 `ProviderDeclarations::from_json` 加载 `--providers`，该路径不解析外部 `scriptFile`。因此 `providers.json` 采用内联 `script` 形式，使 replay 可求值 provider。`taint.rhai` 保留为可读脚本镜像。

### 08 竞态与负向

race 组期望上限为 2（`n < 2` 放行），限流仅统计 `response` 事件，在途 `request` 对计数不可见。样例迹为三个 `@0` 同时间戳并发请求且无 response，计数恒为 0，全部放行，在途数 3 > 2 真实越过期望上限。`perimeter.json` 以 `quota_rules` 声明 `intended_limit: 2`、`window_secs: 3600`。invalid_negative_window 组含 `0s` 与 `-5m` 两个非正窗口，验证器报 "must be positive" 并以 exit 2 拒绝，触发 m-1 准入拦截；`expected.json` 另记 `dogwood_owl_validate_expected_exit: 1`。

### 09 全算子补充矩阵

09a 用 `sum a for (a: Long), (t: Timepoint).` 统计一小时内本人转账总额，`total < 1000` 放行、`total >= 1000` 禁止。先观察后裁决使当前请求金额计入总和；`(a, t)` 二元投影保留等值金额的不同时点行，样例迹两笔 400 合计 800 实证不去重。Tier-2 以线性贡献槽编码：代表事件金额 v、重数 m 贡献 m*v，总额 = 当前金额 + m*v，999/1000 边界经算术求解，无需物化事件序列。

09b 组合 negated-left `since` 与数据变量绑定 `exists`：`u` 由 Login 与 Approve 两个 `formerly` 共享绑定，`limit` 由 Approve 的 `input.limit` 捕获后供金额过滤；`!Revoke since Approve` 要求锚点到决策点每一步均无撤销。Revoke@30 阻断 Approve@10 锚点（@40 拒绝），Approve@50 重开区间（@60 放行），@70 金额超出全部可用 limit 被拒。since 锚点承担左操作数变量的 range-restriction，逐步骤连续性迫使 Tier-3 做有界关系展开。Login/Approve/Revoke 以 history-only `notice` 事件入库，仅 Transfer `request` 产生裁决。

09c 要求 24 小时内本人 Ping `notice` 计数 `>= 25000` 方可放行 Archive，低于阈值禁止。`notice` 为 history-only，决策事件不匹配被计数谓词，permit 侧最小历史重数 m=25000，加决策点共需 25001 个具体事件，超出默认物理重放上限 10000。决策 2A 要求 Tier-2 符号重数槽秒级直签 `SymbolicSatOverBudget { required_len: 25001, max_replay: 10000 }`，禁止物化 25000 条事件或标注 VerifiedReplay。forbid 侧零历史即 SAT，形成 Tier-0 对照。`events.dwschema` 显式声明 `max_window = 24h`（默认上限同为 24h，闭边界恰好容纳）；样例迹 Ping@0 距 Archive@86400 恰为 24h，仍在窗口内，计数 3。

09d 提供最小对照对：`Risk::Score` 真实 Rhai 脚本对含 SECRET 的 payload 返回 0.90，其余返回 0.10，输出集恒为 {0.10, 0.90}。`policies_sat.dw` 要求 `at(0.90)` 并以 Cedar 侧 `payload like "*SECRET*"` 锁定候选含 SECRET（排除 EUF 默认空串），存在合法放行输入，符号候选经原生 Rhai 复核一致后升级为 `VerifiedReplay`；`policies_rhai_blocked.dw` 要求 `at(0.50)`，黑盒 EUF 可猜 score=0.50 使 guard SAT，单次原生 Rhai 复核实算输出拦截该猜测，决策 1A 要求候选安全降级 `Unknown`。providers.json 采用内联 script（同 07 组），`risk.rhai` 为可读镜像。

### 10 Phase 4 静态缺陷与分层抽象

10a 收录两条时序块缺陷规则与一条健康对照。R1 合取 `within 5m Approve && !(within 1h Approve)`，窗口包含链使该合取在所有可达历史恒假，触发 `UnsatisfiableTemporalGuard`。R2 以 `within 10m Transfer::request{}` 守卫 Transfer 自身；先观察后裁决使当前请求先入库并匹配自身空谓词，该叶在所有可达 Transfer 请求上恒真，触发 `RedundantTemporalGuard`。样例迹在 Approve 窗内（@120）与窗外（@4000）各放一笔 Transfer，实证 R1 两侧均假、R2 恒真放行。缺陷判定须跨全部可达 `RequestEnv` 聚合，单环境退化仅降为 Info。

10b 收录一条无条件 permit 与两条同作用域 forbid。`amount >= 2000` 蕴含 `amount >= 1000`，R3 的命中集被 R2 完全覆盖，删除 R3 后策略语义不变，触发 `ShadowedForbid`。检查器须重跑 lowering 得 P_{-R3} 并双向核验等价。实测 amount=2500 的裁决携带 rules [1, 2]，两条 forbid 均命中，R2 单独已足够拒绝。

10c 复刻 07 的双规则结构：R1（lowering 后 ID `policy_0`）要求 10m 内同 requestId 的 Approve，R2（ID `policy_1`）对应急主体 `breakglass` 静态放行。`perimeter.json` 以 `static_exemptions: [{ guarded_policy_id: "policy_0", exempt_policy_ids: ["policy_1"] }]` 显式登记该豁免组合。检查器命中登记组合后将旁路降级为 INFO，`dogwood-owl validate` 预期返回 `clean = true` 且退出码 0。样例迹同时覆盖无审批拒绝、审批关联放行与 breakglass 静态放行三条路径。

10d 对照决策 1A 的三层摘要与决策 2A 的预算封顶。R1 无条件放行 HealthCheck，落入 Σ_zero；R2 以 `context.tier == "public"` 静态谓词放行 Read，落入带静态谓词的 Σ_zero；R3 要求 writer 主体加 15m 内 Auth，空历史不可满足，落入 Σ_may 与带历史解锁条件的 Σ_cond；R4 叠加 principal/region/tier/ticket 四维静态条件与 Audit 计数守卫（1h 内本人 notice 计数 >= 3），在 `--max-queries 3` 小预算下触发 `BudgetCappedOverApprox`，封顶过近似须保持不漏报。样例迹实证 Auth 解锁（@60 放行）、窗口过期（@1002 距 Auth 998 秒被拒）、计数达标放行（@1000）与 ticket 不符拒绝（@1001）。

### 周界契约与静态豁免

06 组 `perimeter.json` 声明期望隔离键 `callerPrincipal` 与 `sessionId`（pin 字段路径），`Transfer` 为高敏汇、`Approve` 为可信审批（有效期 600 秒）。07 组声明 `ExternalRead` 为不可信源、`Exfil` 为高敏汇、`Cleanse` 为可信审批，`Crit(Exfil) = {payload}`，可信 Provider 为 `Taint::Score`；`static_exemptions` 留空，R4 仅对 admin 生效，属局部静态旁路，Phase 4 按周界越界与部分静态旁路联合核验。08 race 组声明完成事件配额规则。10c 组声明 `Transfer` 为高敏汇、`Approve` 为可信审批，`Crit(Transfer) = {requestId}`，并以 `static_exemptions` 显式登记 policy_0/policy_1 豁免组合。四份契约均已通过与 `PerimeterConfig` 逐字段一致的 serde 严格反序列化验证。

## 实测环境

校验使用隔离编译目录 `CARGO_TARGET_DIR=/tmp/dogwood-fixture-check` 构建 `dogwood-cli`，避免污染上游仓库。所有正向夹具 validate exit 0、replay exit 0；负向夹具 validate exit 2。各组 `expected.json` 记录实测裁决与 determining_rules 索引。审查修复轮（M-4/M-5/m-3/m-4）后，03、04、08 race 重新实测 validate 与 replay，三份 `perimeter.json` 经 `PerimeterConfig` 严格反序列化验证通过。Phase 3 Wave 3A 的 09 组四个子夹具在隔离目录 `/tmp/dogwood-p3-fixture-check` 重新构建 CLI 并实测：全部 schema 工件单独校验通过，validate 与 replay 均 exit 0，实测裁决与各 `expected.json` 一致，校验完成后临时目录已清理。Phase 4 Wave 4A 的 10 组四个子夹具将上游源码复制到隔离目录 `/tmp/dw-p4-fixture-cli` 构建 CLI 并实测：全部 schema 工件单独校验通过，validate 与 replay 均 exit 0，实测裁决与各 `expected.json` 一致（10b amount=2500 携带 rules [1, 2]）；10c 与既有 06、07、08 race 的 `perimeter.json` 以逐字复制的 `PerimeterConfig` serde 契约结构在隔离目录通过严格反序列化与往返验证；校验完成后隔离目录已彻底删除，上游仓库保持干净。