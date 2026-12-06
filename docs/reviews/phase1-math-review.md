# Phase 1 统一数学规范与调研底座独立审查报告

- **审查角色**：Independent Reviewer Agent（Phase 1 — State 3 交叉评审）
- **主审对象**：`docs/specs/math-model.md`（对照 `draft-professor-math.md`、`draft-assoc-prof-math.md`、`critique-assoc-prof.md` 及 `docs/research/01..03`）
- **真值基线**：`dogwood` 1.2.0（`c7124710`）、`dogwood-lean`、`cedar-policy-symcc = 0.8.0`、`cedar-owl`

## 1. 总体裁决：`PASS`

统一数学规范全面覆盖 Dogwood 原生解释器与 Lean 规约的操作语义，全部 5 条核心定理（分区局部化充分条件、地平线裁剪与密度界、一般无界片段 Trakhtenbrot 不可计算界、有符号整数锥 Carathéodory 槽界 $J=2d\lceil\log_2(4d\Delta)\rceil$ 与 $M_{\rm phys}$ 防回绕、原生重放健全性）推导严密，且第 3 章求解器耦合方案仅依赖 `cedar-policy-symcc = 0.8.0` 与 `dogwood-language` 的公开 API，无阻断性健全性缺陷或私有接口死胡同，准予进入 Phase 2。下文列出 0 项 Critical、3 项 Major 修正要求与 4 项 Minor 工程实施护栏，Phase 2–4 编码落地时必须严格执行。

---

## 2. 逐项审计发现表（Critical & Major）

### 2.1 Critical（阻断项）

无。

### 2.2 Major（重要实现与规约修正项）

| 编号 | 位置与源码依据 | 缺陷机制与性能/健全性影响 | Phase 2–4 强制修复要求 |
|---|---|---|---|
| **M-1** | `math-model.md` §1.1 L17、§1.3 L38–44、§3.1 L172、§3.7 L277–281；`dogwood-ops/src/fail_closed.rs:18-27`；`cedar-policy-symcc-0.8.0/src/symccopt/authorizer.rs:56-62`、`compiled_policies.rs:137-149`、`verifier.rs:47-55` | 规范 L17 将 `HostStrict`（$A_v^{\rm strict}=A_v^{\rm raw}\land\neg\mathrm{Err}_v$）设为默认裁决口径，但 §3.1 L172 指示直接用 `CompiledPolicySet::compile` 与 `WellFormedAsserts` 构造查询。`symcc 0.8.0` 的 `CompiledPolicySet` 仅保留布尔决策项 $C_v$（跳过报错规则的 $A_v^{\rm raw}$），擦除了单条规则的 `Option::None` 错误态 $[t_r=\mathsf{Err}]$。当旧策略含 Cedar 算术溢出、`offset`/`durationSince` 溢出或缺失 `getTag` 时，`HostStrict` 原生判 Deny，而 `implies_asserts` 按跳过报错判 Allow，导致 `check_no_new_access` 漏报权限扩大、`check_always_allows` 漏报错误拒绝。 | 在 `HostStrict` 口径下禁止直接把 `CompiledPolicySet` 当作 $A_v^{\rm strict}$。须逐规则编译 `CompiledPolicy`，读取 `never_errors_asserts(&cp_r).asserts().last()` 提取错误项（若断言向量折叠为 `[Bool(false)]` 则该规则无错，否则末项即 $\neg\operatorname{is\_some}(t_r)$），通过 `term_factory::or` 合成 $\mathrm{Err}_v^{\rm cedar}=\bigvee_r[t_r=\mathsf{Err}]$ 并显式令 $A_v^{\rm strict}=C_v\land\neg\mathrm{Err}_v^{\rm cedar}$。同时注意纯 `forbid` 集上 `always_denies_asserts` 会短路为 `[Bool(false)]` 并丢弃 `enforce` 层级约束，提取全集 `enforce` 前缀须避开已短路的断言向量。 |
| **M-2** | `math-model.md` §2.3 L142–155、§3.1 L172、§4.2 L327–336；`cedar-policy-symcc-0.8.0/src/lib.rs:50`、`env.rs:441-469`、`compiled_policies.rs:60-64,162-166` | (1) 与 `symcc 0.9.1` 不同，`0.8.0` 的 `CompiledPolicySet::compile(&PolicySet, &RequestEnv, &Schema)` 每次调用均执行 `SymEnv::new` 全量重建 `SymEntities::of_schema`；在 `AccessSummary`（单环境最多 512 次掩码查询）与多环境校验中会重复反演增广 Schema 数千次。(2) §2.3 有符号求和理论槽界 $J=2d\lceil\log_2(4d\Delta)\rceil$ 在 `i64` 全域（$\Delta=2^{63}$）、$d=8$ 时达 $J=1088$ 槽，单次 SMT 查询展开约 $2.7\times 10^5$ 个 64 位 LIA `ite` 节点，直接满槽实例化会造成严重超时。 | (1) 复用 `0.8.0` 根模块已公开导出的 `CompiledSchema::new(&Schema)`，每环境调用一次 `compiled_schema.sym_env(req_env)`，统一经 `compile_with_custom_symenv` 共享 `Arc<SymEntities>`；`AccessSummary` 预编译各维度格节点 `Term`，禁止每步重新解析和类型检查合成掩码 `PolicySet`。(2) Tier-2 重数求解实施惰性槽位加宽（$1\to d\to J$），优先用区间常量收缩 $\Delta$ 并合并恒定贡献组，仅在 Tier-1 未能阻断且需签发无界 UNSAT 完备证明时升至满槽 $J$。 |
| **M-3** | `math-model.md` §4.3 L351–360、§5.2 L411–437；`cedar-owl/src/validate.rs:230-260` | (1) M2 按 $\operatorname{Excl}(c,\Sigma)$ 删除全域空独占立方体；对指称相等的反链对（如 L360 反例 $\gamma(c_1)=\gamma(c_2)$），若相对初始 $\Sigma_0$ 并行判定并批量删除会同时删空二者并破坏 Coverage。(2) 缺陷 #1/#2（L411–412）若按单 `RequestEnv` 孤立报出，会对 `action in [...]` 等跨环境规则产生特化误报；缺陷 #4（L419–424）自动分解 $M_g=S_g\land H_g$ 会将“小额/管理员静态豁免 + 常规时序审批”双规则模式误判为旁路；缺陷 #6（L427–437）在高阈值（如 $C_{\rm intended}=1000$）下逐前缀展开 $A_P(X_j)$ 会产生上千次完整授权编码爆炸。 | (1) M2 必须按固定顺序串行更新活跃集 $\Sigma\leftarrow\Sigma\setminus\{c\}$，严禁并行批量删减。(2) 缺陷 #1/#2 必须汇总规则可达的全部 `RequestEnv` 全假/全真后方报规则级缺陷（单环境退化降为提示）；缺陷 #4 区分全覆盖遮蔽（$S_g\Rightarrow A_{P\setminus\{r_g\}}$，高危）与部分静态豁免交叠（提示）；缺陷 #6 采用“Tier-2 重数槽承载已闭合历史配额 + 末端 2 个并发在途请求槽”混合编码，避免按阈值大小线性展开前缀。 |

### 2.3 Minor（Phase 2–4 工程实施注意事项）

| 编号 | 位置与源码依据 | 实施细节与修正要求 |
|---|---|---|
| **m-1** | `math-model.md` §1.5 L78、§2.1 L105、§3.4 L221；`policy_set.rs:932`；`api.rs:498,662`；`temporal/grammar.pest:18,287` | 公开方法 `LoweredPolicySet::nonrelativized_temporal_fields()` 返回未执行 `unorder_timepoints` 的作者树，且语法允许解析非正窗口（如 `within -5s`）。分析入口须强制拦截 `Validator::validate` 错误（或显式执行等价时点去序与 $w>0$ 校验），再启用分区叶编译与 Tier-0 零历史折叠。 |
| **m-2** | `math-model.md` §1.3 L33、§3.5 L252；`dogwood-language/src/api.rs:2606-2618` | 原生 Provider 参数解析函数 `resolve_field_path` 使用 `skip_while` 剥离连续 `"context"` 段，并在嵌套路径缺失时回退读取顶层同名键 `request_context_field(leaf)`。`SubmitDomain`/`RequestDomain` 下构造 $\operatorname{Args}_j(e)$ 须复刻该解析顺序，或在 Schema 准入阶段校验顶层键无同名冲突。 |
| **m-3** | `math-model.md` §2.3 L137–151、§3.2 L191；`cedar-policy-symcc-0.8.0/src/symcc/encoder.rs:227-252,603` | (1) `JoinedProxySolver` 跨块 token 重命名除避开 `tN/fN/RN/EN/Option` 外，还须保留共享前言中的固定扩展 ADT 符号（`Decimal/decimalVal`、`IPAddr/V4/V6/addrV4/prefixV4/addrV6/prefixV6`、`Datetime/datetimeVal`、`Duration/durationVal` 及 `none/some/val`）。(2) §2.3 桶容量交集 $|I_b\cap[1,s_n-\mathrm{i64MIN}]|$ 须定义在未饱和数学年龄 $a=s_n-s_j\in[0,2^{64}-1]$ 上；双历史 Tier-2 查询须在单一共享原始代表槽 $\xi_\ell$ 上联合编码 `(new, old)` 两侧入库位与贡献分量。 |
| **m-4** | `math-model.md` §5.2 L413–418 | 缺陷 #3（`CrossPartitionStateBleed`）无需展开两条独立符号迹与 $\mathcal{O}(K^2)$ 子序列同构约束。在 `Arrival`、`Nondecreasing` 与 `StrictTicks` 时钟下删除非 $J$ 事件均保持时钟合法性，直接对单条原始迹 $X$ 同时编译实际可见掩码 $V_j$ 与期望隔离掩码 $V_j\land\mathrm{SameKey}_J(j,n)$ 即可等价判定并削减一半 SMT 变量。 |

---

## 3. 前置调研核验与文风/洁净度检查

1. **前置调研底座**：`01-dogwood-and-agentcore.md`、`02-cedar-symcc-and-owl.md`、`03-papers-synthesis.md` 准确还原了 Dogwood 双轨形式化底座、`symcc` 编译解码管线、`cedar-owl` 四层实现与核心文献公式，并如实校正了“AgentCore Policy”产品命名边界。（注：`01` L190 引用的 `temporal/ast.rs:535` 旧注释称尚未对照 Schema 检查 binder 类型，实际 `validate.rs` 已承担该检查，`math-model.md` 已按真实代码处理。）
2. **文风与工作区洁净度**：全文正则扫描确认 `math-model.md` 零处出现违规句式；工作区目录扫描确认无任何临时草稿或垃圾残留文件，上游仓库保持完全只读。

---

## 4. Phase 2 架构落地护栏建议

1. **成对版本锁定与 `SymEnv` 缓存单点化**：`Cargo.toml` 严格锁定 `cedar-policy = "=4.14.0"`、`cedar-policy-core = "=4.14.0"`、`cedar-policy-symcc = { version = "=0.8.0", features = ["experimental"] }`；在引擎初始化期构建单一 `CompiledSchema`，所有单规则与策略集编译统一走 `compile_with_custom_symenv`，长驻 `cvc5` 进程统一传 `--tlimit-per` 与 `kill_on_drop(true)`。
2. **双裁决口径显式化**：在核心 IR 层同时构造 $C_v$ 与 $\mathrm{Err}_v^{\rm cedar}$，通过配置枚举显式切换 `HostStrict`（$A_v^{\rm strict}$）与原生 `CedarRaw`（$A_v^{\rm raw}$），禁止混用。
3. **重放验真硬门禁**：所有 `Counterexample` 与 `VerifiedIrreducible` 见证必须经同配置原生 `dogwood_language::Authorizer::submit` 逐步核验入库掩码、诊断错误与最终裁决；超出重放预算的精确重数模型一律降级标记为 `SymbolicSat`，杜绝未验真反例进入报告。
