# Dogwood 静态符号编译与分层抽象数学提案

Phase 1 · Round 1 · Professor Agent 独立稿

本文以 Dogwood 1.2.0（`c7124710`）、原生 Rust `Authorizer` 和默认 `InMemoryTemporalEngine` 为重放基准。分析器把 Cedar 的瞬时裁决与时序叶的联合可实现性写成同一验证条件。定理随结果标明时间戳规则、历史与载荷界限、实体域和 Provider 模型。参考资料为团队的三份精读报告。 [Dogwood 与 AgentCore](../research/01-dogwood-and-agentcore.md) · [Cedar 与 cedar-owl](../research/02-cedar-symcc-and-owl.md) · [论文综合](../research/03-papers-synthesis.md)

## 1. 裁决语义

### 1.1 输入域与 lowering

固定动作 schema $S_A$、事件 schema $S_D$、宏库 $M$、Provider 声明 $D_\Pi$ 和前端 feature。记
$$
L=\operatorname{Lower}_{S_A,S_D,M,D_\Pi}(\mathcal P)
  =(P_C,S_C,\{\ell\mapsto \phi_\ell\},\{j\mapsto f_j\},\Sigma_D,\mathcal K).
$$
$P_C=L.\texttt{as\_cedar()}$，$S_C=L.\texttt{cedar\_schema()}$。分析器复用 `ParsedPolicySet::parse`、`lower`、`Validator::validate` 或等价入口。前端以本集合的同名定义覆盖宏库，按参数种类与元数检查替换。宏体的 `$t` 在调用点生成新鲜绑定名。展开折叠字段精化，拒绝递归和宏体调用宏，对嵌套实参继续执行预算检查。编译器以词法绑定身份区分同名变量，保留 `PolicyId`、叶 ID 和源 Span。分析入口要求无验证错误，原生 `Authorizer` 本身可运行已 lowering 但未经验证的输入。 [宏展开](../../../dogwood/dogwood-language/src/macros/mod.rs) · [lowering](../../../dogwood/dogwood-language/src/api.rs) · [验证入口](../../../dogwood/dogwood-language/src/validator.rs)

一个事件 $e_i=(s_i,a_i,k_i,L_i,C_i,p_i,r_i,E_i)$ 携带 `i64` 秒时间戳 $s_i$、带类型命名空间的动作 $a_i$、kind $k_i$、`logged` 记录 $L_i$、`request_context` 记录 $C_i$、可选主体和资源、事件附带的原始实体记录 $E_i$。每份实体记录有 UID、属性和直系父边。输入 $X=(\tau,e_{\rm now},E,\Pi)$ 中 $E=E_{\rm now}$，$\tau$ 按**接收顺序**列出已经录入的事件。历史事件可携带自己的 scope、context 与实体数据。时序匹配从 $L_i$ 读取历史字段，请求路径固定读取 $C_{\rm now},p_{\rm now},r_{\rm now},E$。事件头的身份由 $(\text{namespace},\text{action id},k)$ 精确决定。一份字段同时供请求和历史使用时，事件分别携带两份值，相等约束来自事件镜像规则。 [事件和值](../../../dogwood/dogwood-language/src/interpreter/value.rs) · [请求环境](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L785)

定义两个查询域。$D_{\rm ingest}$ 要求 $\tau$ 中的事件确实录入，当前 kind 属于 $L$ 的 `decision_kinds`，容许当前提交在后续检查失败。$D_{\rm req}\subseteq D_{\rm ingest}$ 另外要求当前事件、scope、用户请求和实体构建通过检查，用户上下文无保留名。Provider 和规则求值错误仍可在 $D_{\rm req}$ 观察。需要只比较健康裁决时，调用方显式加前置条件。时间规则用 `Arrival`（原样保留）、`Nondecreasing`（允许同秒事件）、`StrictTicks`（相邻时间戳至少差一 tick）分别声明。Rust `Authorizer` 接受 `Arrival`，`LiveAuthorizer` 检查非递减。Lean `Log.submit` 对接收时钟读数 $u$ 生成 $\max(u,s_{\rm last}+1)$，每秒 tick 数由 `TickRate` 决定。移植 Lean 定理时须选择相应的时间与数据假设。 [Rust 提交](../../../dogwood/dogwood-language/src/authorize/mod.rs#L430) · [LiveAuthorizer](../../../dogwood/dogwood-ops/src/live.rs#L467) · [Lean 摄取](../../../dogwood/dogwood-lean/Dogwood/Spec/Ingest.lean)

### 1.2 录入、pin 与可见位置

以 $V(f,e)$ 表示按路径读取 `logged` 后去掉末端 `Null` 的偏值。事件符合性 $\operatorname{EventOK}_L(e)$ 要求事件头落在 $\Sigma_D$，每个派生字段的值通过声明类型检查，缺失仅允许于可选字段。Rust `event_nonconformance` 按签名中的字段路径遍历。`MirrorRule::Strict` 要求每个 pin 的 $V(f,e)$ 在场。镜像集合包含右侧为 `principal`、`resource` 或 `context.path` 的对称 pin，以及签名声明而未 pin 的 `callerPrincipal`、`callerResource`。对每个镜像 $(f,r)$，严格规则要求下面两个偏值按 Option 相等。
$$
V(f,e)\equiv_{\rm OptDom}\operatorname{read}_e(r).
$$
两侧同时缺席时相等，两侧都在场时按 `dom_eq` 比较。$\operatorname{read}_e$ 读取该事件**自身**的请求侧。对称 pin 的在场义务使其两侧都须在场。`principal.attr`、`resource.attr` 等非对称 pin 只要求左侧在场。`Current` 在没有请求侧值时接受已记录的镜像字段。`Unchecked` 跳过 pin 和镜像条件，仍执行事件签名检查。 [运行时符合性](../../../dogwood/dogwood-language/src/conformance.rs#L505) · [Lean Conformance](../../../dogwood/dogwood-lean/Dogwood/Spec/Conformance.lean)

lowering 将每个 pin `f = r` 追加到相应事件谓词的实参表，包括聚合、算术子项和负部里的谓词。谓词在历史位置 $i$ 上对比 $V(f,e_i)$ 与 **当前决策**的 $\operatorname{read}_{e_{\rm now}}(r)$。用户对同一字段写下额外限制时，两项同时成立才匹配。普遍对称 pin 集 $\mathcal K$ 是每个派生事件签名共同拥有的完整 pin 声明的交集，限以上三类对称右侧。默认 schema 用 `callerPrincipal = principal`。 [pin 注入](../../../dogwood/dogwood-language/src/event_schema/pin.rs) · [普遍对称 pin](../../../dogwood/dogwood-language/src/event_schema/relativize.rs#L105)

定义 $\operatorname{key}(e)=(V(f,e))_{f\in\mathcal K}$。原生引擎规范化每个值并用 `partition_value_key` 编码，缺失有独立标记。在良构事件上，组件按 `dom_eq` 相等。对任一已录入的当前事件，内置引擎有两种准确输入。

- **Global** 使用全体录入点与 `temporal_fields()`。这些树已经相对化。重写用 $\mu(i)=\bigwedge_{f\in\mathcal K} V(f,e_i)\equiv_{\rm dom}\operatorname{read}_{e_{\rm now}}(r_f)$ 守卫见证。`previous` 的候选锚在窗内，禁止锚与当前点之间存在另一个同时落窗的 $\mu$ 点。一般 `since` 比较区间内 $\mu$ 点数与满足左式的 $\mu$ 点数。编译器直接读取产出的树，保留这些合成的位置比较、计数和内部 `Or`。
- **Partitioned** 在 $\mathcal K\ne\varnothing$ 时选 $\operatorname{key}(e_i)=\operatorname{key}(e_{\rm now})$ 的有序子迹，执行 `nonrelativized_temporal_fields()` 的对应树。空 $\mathcal K$ 回到全局模式。当前点按自身的 logged key 路由，历史点的 route 同样只读 logged。 [内置引擎路由](../../../dogwood/dogwood-language/src/engine.rs#L521) · [Authorizer 装配](../../../dogwood/dogwood-language/src/authorize/mod.rs#L709)

**引理 1（分区等价的使用条件）**。在严格镜像、非递减时间、符合性通过、时间点重编号只影响其标号的条件下，普遍对称 pin 的相对化按 $\mu$ 选择的位置与当前 key 的子迹相同。若锚 $j$ 位于 $i$ 的窗口，$j<k\le i$ 的每个中间点也位于该窗口，故 `previous` 排除的中间点正好是本分区的中间点，`since` 的计数等式正好刻画本分区的逐点全称条件。其余节点按子式与行投影归纳。对未核验满足这些条件的查询，分别求值两种运行形态。原生反例取同 key 的 `A::data`、`B::data`、`Q::request`，时间戳依次为 $0,100,1$。`previous within 1s Action::"A"::data{}` 在 Global 为真，在 Partitioned 为假。Global 搜索窗内的锚与阻断点，Partitioned 先取直接前驱 $B$ 再测窗。 [Rust 重写](../../../dogwood/dogwood-language/src/event_schema/relativize.rs#L488) · [Lean 分区定理](../../../dogwood/dogwood-lean/Dogwood/Thm/Partitioned.lean#L382)

### 1.3 裁决与错误

`submit` 先按 kind 分类。历史事件符合签名且 `try_observe` 成功时追加并返回 `Ok(None)`，否则返回 `Rejection`。决策事件不符合签名时返回带错误的 Deny 且不追加。符合签名时先尝试追加当前点，再裁决，因而历史可包含先前被拒的决策，窗口也可匹配当前事件。缺 scope 的符合事件仍尝试录入并返回 Deny。本文以空历史建立原生引擎后重放。若分析热更新，须把 generation、分区配置、已保留历史与 poisoned 状态纳入初态。Rust 参考引擎以更新后的叶回看保留历史。 [摄取与裁决](../../../dogwood/dogwood-language/src/api.rs#L1712) · [更新](../../../dogwood/dogwood-language/src/authorize/mod.rs#L517)

令 $G_L(X)$ 为当前裁决通过 Dogwood 外层检查。检查依次覆盖 scope、事件符合性、录入、动作 `appliesTo` 与请求类型、实体构建、Provider 执行与结果类型、时序求值、上下文与请求构造及引擎结果契约。scope 检查先于事件错误的报告。$E_C=\operatorname{BuildEntities}_{S_C}(E,p,r)$ 包含 Cedar schema 生成的动作实体、验证后的调用方实体及缺省裸 scope 实体。原生代码跳过与 schema 动作 UID 冲突的有效调用方实体，按 Cedar 计算祖先闭包。裸 scope 实体可缺必需属性。时序 scope 属性从原始 $E$ 读，Cedar 属性从 $E_C$ 读。 [实体构建](../../../dogwood/dogwood-language/src/api.rs#L2075)

$\Pi$ 将 Provider 实现身份和实参映射到值或失败。它涵盖 resolver 先行、Rhai 回退、方法链，以及声明类型的转换。缺失实参按 `Value::Null` 传入。引擎按提升字段的顺序调用 Provider，首个执行错误结束裁决，全体成功后逐项检查输出类型。执行与规则作用域是否匹配无关。输出填入 `context.providers.<id>`，时序布尔 $b_\ell$ 填入 `context.<id>`。用户 `request_context` 的 `providers` 与匹配时序槽命名规则的键被拒绝，即使值为 `Null`。Provider 错误触发当前 Rust 的外层 Deny，语言层 Provider 契约要求成功且符合类型。 [Provider 与槽注入](../../../dogwood/dogwood-language/src/api.rs#L1825) · [上下文构造](../../../dogwood/dogwood-language/src/api.rs#L2242) · [Provider 执行](../../../dogwood/dogwood-language/src/api.rs#L2453)

默认时序引擎全量填槽。对自定义引擎，出现额外叶 ID 立即失败。若缺叶且 Cedar 报错，原生代码检查是否有报错规则属于缺叶对应的规则。Cedar 有错误诊断但未给出报错规则时，任一缺叶都会触发外层失败。启用 stable ID 后，若引擎报告集合外的 determining policy ID，也触发外层失败。这些外层失败与 Cedar 单条规则报错分开记录。 [引擎结果检查](../../../dogwood/dogwood-language/src/api.rs#L1913)

对成功构造的请求，令 $t_r\in\{\top,\bot,\mathsf{err}\}$ 是 Cedar 按顺序和短路规则求出的整条规则条件，含 scope、`when` 和取反的 `unless`。令 $M_r=[t_r=\top]$，$C_L=(\bigvee_{\mathrm{permit}}M_r)\land\neg(\bigvee_{\mathrm{forbid}}M_r)$，空析取取假。决策域上有
$$
\begin{aligned}
\mathrm{Allow}_{L}^{\rm raw} &= G_L\land C_L,\\
\mathrm{Error}_{L} &= \neg G_L\ \lor\
    (G_L\land\bigvee_r[t_r=\mathsf{err}]),\\
\mathrm{Allow}_{L}^{\rm strict} &= \mathrm{Allow}_{L}^{\rm raw}\land\neg\mathrm{Error}_{L}.
\end{aligned}
$$
Cedar 跳过报错的单条规则并保留诊断，`Response::allowed` 可同时返回 Allow 与错误。`LiveAuthorizer` 在宿主层将该响应变为 Deny。时序内部比较缺值或操作数类型不合时返回假，`!` 可以将它变为真。Lean `decideWith` 额外检查所需的 scope 实体已提供，Rust 可继续使用裸实体。Lean 的 `ImplChoices` 允许越界裁剪、宽化或报错。报错读法通过所有允许的完成值比较响应，响应随完成值变化时触发时序外层失败。本文的公式选用 Rust 的逐算术节点裁剪和聚合终值裁剪。 [Rust 错误语义](../../../dogwood/dogwood-language/src/api.rs#L1941) · [Live 错误处理](../../../dogwood/dogwood-ops/src/live.rs#L647) · [Lean Decision](../../../dogwood/dogwood-lean/Dogwood/Spec/Decision.lean#L325) · [已知差异](../../../dogwood/dogwood-lean/conformance/baseline.txt)

## 2. Tier-1 无时序叶约束抽象

AgentCore 公开文档说明 Gateway 工具定义生成 Cedar schema、Cedar 自动推理检查总允许与总拒绝、Dogwood 时序策略在 policy session 内求值。发布博客明确指出 Cedar 自动推理工具当时尚未覆盖时序条件。本文的 $\mathcal A_{\rm leaf}$ 是对 Dogwood 本地产物定义的抽象，部署前校验、瞬时属性分析和会话历史可实现性是三个可观测的能力边界。 [AgentCore 文档](https://docs.aws.amazon.com/bedrock-agentcore/latest/devguide/policy-core-concepts.html) · [Dogwood 发布说明](https://aws.amazon.com/blogs/opensource/introducing-dogwood-runtime-verification-for-ai-agents/)

设 $U_L=\{(q,E_C,\vec b,\vec y)\mid\text{Cedar 符号请求与实体约束成立}\}$。定义 $\mathcal A_{\rm leaf}(L)=(U_L,(t_r)_r,C_L)$。对每个固定 `RequestEnv`，用 `as_cedar()` 与 $S_C$ 编译规则。在 $U_L$ 中让 $\vec b$ 为自由 Bool，让 $\vec y$ 取各提升 Provider 输出的类型域。保留可选字段、多条规则共享的上下文槽和 Cedar 实体约束。令 $\pi_L(X)$ 为 $X$ 真正产生的四元组，$\mathrm{Bad}$ 为目标性质的否定。

**定理 2（Tier-1 的证明方向）**。若 $G_L(X)$ 成立时 $\pi_L(X)\in U_L$，且符号 Cedar 项在像上保持查询所用的匹配、错误与裁决，则
$$
\{\,\pi_L(X)\mid X\in D,\ G_L(X),\ \mathrm{Bad}(X)\,\}
     \subseteq U_L\cap\llbracket\mathrm{Bad}_{C}\rrbracket .
$$
因此右侧 UNSAT 可以排除相应的具体坏状态。整体 `always_allows` 与 `never_errors` 还须排除外层失败。单集 `always_denies` 的坏状态为 Allow，Allow 已经蕴含 $G_L$。双集关系在共享输入上同时保留两侧的 $G$ 与选择的错误语义。若查询依赖 Cedar 的具体错误状态，所用符号环境必须覆盖能产生这些错误的运行输入。

证明只需将每个具体坏状态的请求、实体和计算槽代入抽象公式。反向需要每个抽象坏状态都能联合重建，同名槽的一致性只提供必要条件。Tier-1 的 SAT 表示候选。只有在域上的投影同样是满射，或候选已经通过联合理论与重放，才获得具体存在性结论。只用 Cedar 的策略在相同请求域内可直接复用 Cedar 完备性。

**实现前提**。原生运行时给所有动作注入全部槽，增广 schema 只为叶所涉及的动作声明相应字段。Dogwood 验证器在集合含提升叶时拒绝读取完整 `context`，例如 `context == {}`，因为未声明的槽会改变整记录比较。只读已声明路径的规则可用访问足迹证明投影保持读取、短路与错误。实体与值侧仍需检查原生裸 scope 和 `__extn` 形状转换。对保义无法确认的输入域，完整求解使用原生有界求值分支或显式编码错值。Cedar 模板须已实例化，分解枚举 schema 的具体 `RequestEnv`。 [增广](../../../dogwood/dogwood-language/src/cedarify/schema_augment.rs) · [上下文读取验证](../../../dogwood/dogwood-language/src/validate.rs#L62) · [Cedar 请求环境](../../../cedar/cedar-policy-symcc/src/symcc/env.rs)

### 2.1 三类不可实现的叶赋值

例中各规则作用域一致、请求合规，比较同一可见子迹。真实策略集均恒拒绝。

1. **窗口包含**。permit 取 $b_1=\operatorname{formerly}_{1s} A$，forbid 取 $b_2=\operatorname{formerly}_{2s} A$。$\operatorname{Win}_{1s}\subseteq\operatorname{Win}_{2s}$ 蕴含 $b_1\Rightarrow b_2$。Tier-1 允许 $(b_1,b_2)=(1,0)$。本地已用 `symcc 0.8.0` 取得此候选。
2. **计数阈值**。permit 取 $N\ge 500$，其中 $N=\operatorname{count\_within}(1h,A)$，forbid 取 $N>499$。两条叶引用相同投影、pin 与窗口。抽象可使第一条真且第二条假。等价互斥写法是在一条 permit 内分别提升 $N\ge500$ 和 $N\le499$，再按 Cedar 的 `&&` 合取。
3. **先后约束**。permit 取 $\operatorname{previous}_{w}(B\land\operatorname{previous}_{w}A)$，forbid 取 $\operatorname{formerly}_{2w}A$。两条前驱边给出 $0\le s_i-s_j\le 2w$，其中 $A$ 位于 $j<i$。对没有时间差饱和的窗口，此蕴含与缓存是否分区无关，只需两叶使用同一前驱语义与可见序列。另一个无须时间差相加的约束是同一直接前驱无法同时匹配两个不同事件头。相对化 Global 仅在已证明相邻语义等价时使用这些蕴含。自由布尔遗漏了这些条件。

## 3. 逐事件编码与全算子规则

### 3.1 有界声明

$K$ 计**历史事件数**。分配 $1,\dots,K$ 个历史槽和单独的当前槽 $n=K+1$。布尔 $h_i$ 选择一个有效提交前缀，$h_n=\top$。以 $o_i$ 单独表示活跃提交被录入。对已录入的 $\tau$ 取 $o_i=h_i$（$i<n$），对原始提交序列按各策略的 `EventOK` 和录入分支计算 $o_i$。$D_{\rm ingest}$ 中允许 $h_n=\top,o_n=\bot$。时钟约束施加于配置要求排序的序列。对每棵引擎树，Global 取 $V_i=o_i$，Partitioned 再交上当前 logged key 相等。叶等式只在实际到达时序求值的分支约束输出。固定当前环境 $\eta_0$ 供所有递归调用读取。

$$
\begin{aligned}
S_{64}(x)&=\max(-2^{63},\min(x,2^{63}-1)),\\
W_w(i,j)&=V_j\land j\le i\land 0\le S_{64}(s_i-s_j)\le w,\\
\operatorname{Pred}(i,j)&=V_j\land j<i\land\bigwedge_{j<k<i}\neg V_k,\\
\operatorname{rank}(i)&=\sum_{j<i}[\ V_j\ ] .
\end{aligned}
$$

下标关系由编译器展开。`WithinSpec::Concrete` 先按秒换算并检查正数、溢出和 schema 窗上限。`WithinSpec::ParamRef` 在宏展开后属于前端错误。差值用数学整数表达上式，或先符号扩展到 65 位再裁剪，禁止用直接的 64 位减法替代。`tp` 绑定可见序列的零基位置，Rust 用 `rank as i64`，同一时间戳的两个点仍不同。符号编码保留低 64 位及符号解释。在经证书确认的规格片段，可用不与 `Long` 混用的 Timepoint sort。Rust 相对化合成的内部比较可按序比较 rank，必须保留；作者写的 Timepoint 排序和算术按验证与 `unorder_timepoints` 的规则处理。使用公开 `nonrelativized_temporal_fields()` 时，它返回注入 pin 的作者树，编译器须按需移植这一步规范化。 [时序求值](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L510) · [时点规范化](../../../dogwood/dogwood-language/src/extension/temporal/timepoints.rs) · [公开叶接口](../../../dogwood/dogwood-language/src/policy_set.rs#L904)

### 3.2 部分值、布尔与关系

对一棵树分别生成 $B_i(\phi,\eta)$ 与 $R_i(\phi,\eta)$。$B$ 返回 Bool，$R$ 返回满足条件的有限绑定行。编译器以守卫行 $(g,\rho)$ 表示 $R$，其中 $g$ 是 Bool 项，$\rho$ 是从词法变量到 Value 项的部分映射。所谓联合、过滤和投影都作用于守卫行。无匹配写作 $\varnothing$，无绑定的成功写作 $\{\emptyset\}$。$\eta\oplus\rho$ 扩展环境。$D_i(t,\eta)$ 返回 `Option<Value>`。

- **项**。`Entity`、`Integer`、`Decimal`、`String`、`Bool` 生成相应标签。`Var` 查 $\eta$。`ContextField` 从当前 $C$ 读。`ScopeField` 的空属性尾返回 scope UID，有属性尾从对应 UID 的 $E$ 记录开始下降，对实体型中间值不自动解引用。`Array` 在全部元素可解析时生成数组。该 AST 分支存在于解释器，当前 Dogwood lowering 拒绝作者时序数组字面量，动态数组值仍参与读值与相等。`Wildcard` 只在谓词实参位成功。`Agg` 与 `Arith` 只在比较操作数树求值，算术遵守 `experimental-arithmetic`。`Call`、`SigilRef`、`Refine`、`ParamRef`、`BinderRef`、聚合宏调用和未解析的 `BinderSlot` 由前端消去。达到求值阶段时报告前端不变量失败。 [Term AST](../../../dogwood/dogwood-language/src/extension/temporal/ast.rs) · [数组字面量检查](../../../dogwood/dogwood-language/src/api.rs#L1238)
- **事件谓词**。先约束事件头相等，再按实参表顺序处理路径。每个路径必须成功读取 $v$，包括通配符。未绑定的裸变量产生 $x\mapsto v$，已绑定变量按 $\equiv_{\rm dom}$ 过滤，同一谓词内再次出现的裸变量也读先前产生的绑定。其他项用**输入** $\eta$ 解析成功后按域相等过滤。得到唯一行或空集。其布尔值为关系非空。
- **`tp(x)`**。`ConditionKind::Tp` 取当前位置的 rank 并转换为 `Int`。若 $x$ 已绑定，以 $\eta(x)\equiv_{\rm dom}\operatorname{Int}(\operatorname{rank}(i))$ 为守卫，未绑定时守卫取真。成功时 $R$ 产生 $x$ 对应当前位置的单列行，$B$ 取真。
- **相等绑定与比较**。在 $R$ 中，`==` 恰有一侧为未绑定裸变量且另一侧可解析时产生绑定行。其他比较按布尔过滤，即 $B$ 成立时产生一条空行。$B$ 的 `==` 和 `!=` 要求两侧可解析，分别测试 $\equiv_{\rm dom}$ 与其否定。`<`、`<=`、`>`、`>=` 还要求两侧为 `Int`，按有符号顺序比较。缺值时 `!=` 也为假。算术要求两侧为 `Int`，每个语法节点独立用 $S_{64}(u+v),S_{64}(u-v),S_{64}(uv)$ 求值。
- **合取**。关系版先求 $R_i(\phi,\eta)$，对每一行 $\rho$ 求 $R_i(\psi,\eta\oplus\rho)$，并按共享列域相等合并两行。布尔版仅当左树是直接 `Predicate` 时将该匹配的行传给右树。其余情况按 $B_i(\phi,\eta)\land B_i(\psi,\eta)$ 求值，左侧失败即短路。编译器保留树形及求值模式。 [布尔合取](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L510)
- **析取与否定**。内部 `Or` 的 $R$ 取两分支的并集，$B$ 取两分支的布尔析取。`!φ` 的 $B$ 为 $\neg B_i(\phi,\eta)$，$R$ 按此谓词过滤且不输出绑定。
- **存在**。`ConditionKind::Exists` 对应 `exists (x: T). φ`。先从 $\eta$ 删除同名外层绑定，再求 $R_i(\phi,\eta\setminus x)$。$B$ 检查非空，$R$ 删除输出行的 $x$ 列并取集合投影。其他列继续可见。绑定器类型是验证信息，Rust 运行时不枚举类型 $T$。 [行求值](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L170)

三种时序节点用以下规则。各个大合取、大析取或并集都写成有限式。$F=\texttt{formerly}$，$P=\texttt{previous}$，$S=\texttt{since}$。
$$
\begin{aligned}
B_i(F_w\phi,\eta)&=\bigvee_{j\le i} (W_w(i,j)\land B_j(\phi,\eta)),\\
R_i(F_w\phi,\eta)&=\bigcup_{j\le i} W_w(i,j)\cdot R_j(\phi,\eta),\\
B_i(P_w\phi,\eta)&=\bigvee_{j<i} (\operatorname{Pred}(i,j)\land W_w(i,j)\land B_j(\phi,\eta)),\\
R_i(P_w\phi,\eta)&=\bigcup_{j<i}(\operatorname{Pred}(i,j)\land W_w(i,j))\cdot R_j(\phi,\eta),\\
B_i(\phi\,S_w\,\psi,\eta)&=\bigvee_{j\le i}
      \left(W_w(i,j)\land B_j(\psi,\eta)
      \land\bigwedge_{j<k\le i}(V_k\Rightarrow B_k(\phi,\eta))\right),\\
R_i(\phi\,S_w\,\psi,\eta)&=
      \bigcup_{j\le i}\{\rho\in R_j(\psi,\eta)\mid
      W_w(i,j)\land\bigwedge_{j<k\le i}(V_k\Rightarrow B_k(\phi,\eta\oplus\rho))\}.
\end{aligned}
$$
$g\cdot R$ 将 $g$ 合取到每行守卫。`formerly` 与 `since` 接受当前点 $j=i$。`previous` 先确定可见前驱再测窗，即使前驱不落窗也不搜索更早的点。关系版 `since` 只输出右锚行，左式用该行检查 $(j,i]$。布尔版不传右锚绑定。`formerly` 与 `since` 本身不生成隐式时点列。每个算子按接收顺序比较位置，按时间戳计算窗。 [时间窗口与 since](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L526) · [Lean 满足关系](../../../dogwood/dogwood-lean/Dogwood/Spec/Temporal/Semantics.lean)

### 3.3 投影计数、求和与有限性

对 `for` 列表 $F=(x_1,\ldots,x_d)$，从入环境删去这些名字。求 `where` 关系，并按 $F$ 投影。投影保留列在场信息。设投影后的有序候选为 $(g_j,r_j)_{j=1}^M$。定义
$$
u_j=g_j\land\bigwedge_{a<j}\neg(g_a\land r_a\equiv_F r_j).
$$
$\equiv_F$ 要求各列的在场位相同，所有在场值按 $\equiv_{\rm dom}$ 相等。由此
$$
\begin{aligned}
\operatorname{Count}&=\mathrm{signed64}\left(\sum_j [u_j]\bmod 2^{64}\right),\\
\operatorname{Sum}_x&=S_{64}\left(\sum_j
   \operatorname{ite}(u_j\land\mathrm{isInt}(r_j[x]),\,\mathrm{Int}(r_j[x]),\,0)
                              \right).
\end{aligned}
$$
`Count` 复现原生的长度转型，正常可物化的行集远低于转型边界。`Sum` 将缺失或非整数的列贡献记为零，所有行加完后只裁剪一次。Rust 用 `i128` 累加可物化的行，理论用数学整数。若 $F$ 含 `tp`，它按时点身份区分同值事件。省略 `tp` 时按用户指定的值元组去重。`let` 对应 `exists` 加等式生产者，相关聚合继续读取已绑定且不被 `for` 遮蔽的外层变量。 [投影与聚合](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L123) · [去重与求和](../../../dogwood/dogwood-language/src/interpreter/eval.rs#L395)

**引理 3（绑定安全与编码正确性）**。校验复用前端的闭合性、变量遮蔽、`for` 义务、作用域类型与 `check_demands`。在每条合取链，前缀已生产集 $\rho$ 须覆盖当前项的需求集，再加入当前生产者输出。正谓词字段、`tp` 和可解析项的等式提供绑定。存在绑定声明本身不提供值。否定与过滤要求读到的自由变量已有值。`since` 左式可用外层和右锚产生的绑定。对固定的 $K$ 与任意受支持数据赋值，每个谓词或单点绑定至多一行。时序选择取有限并，合取取有限连接，投影和去重保持有限。按上述递归对 AST 同时归纳 $D,B,R$，即可证明每条守卫行及其值与 Rust 求值一致，叶位约束为
$$
b_\ell\ \leftrightarrow\ B_n(\phi_\ell,\eta_0).
$$
此证明按节点模式使用 `eval_condition` 或 `match_occurrences`，不把布尔合取一概替换为关系连接。 [安全检查](../../../dogwood/dogwood-language/src/extension/temporal/check.rs#L380) · [Lean 可监控性](../../../dogwood/dogwood-lean/Dogwood/Thm/Monitorable.lean)

工程上为不带相关绑定的子式按 AST 节点和位置缓存 Bool 项。一个窗口扫描至多 $K+1$ 次。`since` 每个锚的左式检查初始可按 $\mathcal O((K+1)^3)$ 展开全位置。共享区间合取在无相关绑定时降为 $\mathcal O((K+1)^2)$。带 $p$ 个独立时点选择的行管线可产生 $(K+1)^p$ 级候选，通用去重最坏用 $\mathcal O(M^2d)$ 个列相等条件。`count_within` 的单时点投影直接用每点的指示量求和，避免二次去重。实现以共享 DAG、静态事件头筛选及活跃位守卫保留这些优化的适用性。

## 4. 回看裁剪与小模型定理

以下迹长结论要求历史是否可录入由逐事件条件决定，或额外的工作流约束已经证明在相应缩减下封闭。外部服务、响应因果与去重 ID 若参与输入域，须与策略共同分析。

### 4.1 地平线与密度界

设 $h$ 作用于可执行树。谓词、`tp` 与普通项的 $h=0$。`!`、`exists` 沿用子节点的值。`&&`、内部 `Or`、比较和算术取子节点最大值。聚合取其 `where` 的 $h$。$h(F_w\phi)=h(P_w\phi)=w+h(\phi)$，$h(\phi S_w\psi)=w+\max(h(\phi),h(\psi))$。原生验证针对作者叶。每窗 $w$ 受 `max_window` 限制，每叶的 $h$ 受已声明的 `max_horizon` 限制。只声明后者时，单窗上限取该值。两者均省略时，单窗上限为 24h，地平线无额外配置上限。两条指令限制合法策略，默认内存引擎仍保留全部事件。

对 Rust `i64` 时间戳，差值范围上界 $T=2^{64}-1$。若合法 $w=2^{63}-1$，该窗接受所有非负差值。做数学裁剪时以 $T$ 替换这个窗的 reach，最后将 $h$ 截至 $T$。令 $H$ 为查询涉及的树中最大的有效 $h$。若已经核验相对化等价，可以取原局部树的有效 $h$。Lean 中按 tick 换算窗口，无 Rust 饱和这一分支。 [窗口配置](../../../dogwood/dogwood-language/src/event_schema/ast.rs#L31) · [Rust 地平线验证](../../../dogwood/dogwood-language/src/extension/temporal/validate.rs#L1499) · [Lean 地平线定理](../../../dogwood/dogwood-lean/Dogwood/Thm/Horizon.lean#L477) · [MaxHorizon](../../../dogwood/dogwood-lean/Dogwood/Thm/MaxHorizon.lean)

**定理 4（裁剪）**。在非递减迹上，若时点变量只能观察身份或编译器合成的顺序，删除 $s_j<s_{\rm now}-H$ 的前缀保持查询中每片叶的值。用后缀的保序双射重编号所有时点。证法沿 AST 归纳。窗内锚至多回看 $w$，`since` 的中间时点不会早于锚。`previous` 若删除了唯一前驱，该前驱原来也超窗。剩余子式在 $h(\phi)$ 之内递归，聚合投影的相等与求和保持。若允许 Rust 裸索引和值域整数混用，优化器须证明重编号保持读值或保留其绝对偏移。对于 `Arrival`，跳过裁剪。某个超窗点仍可能占据前驱位置，或参与另一时间点上的 `since` 左部检查。

**推论 4.1（完备历史界）**。在 `StrictTicks` 中，每个整数 tick 最多一个点，保留窗口含当前点时最多 $\min(H+1,2^{64})$ 个点，故 $K_{\rm complete}=\min(H,2^{64}-1)$ 足够。若输入契约全局每 tick 至多 $d$ 个点，则可取 $d\min(H+1,2^{64})-1$。分区密度界只用于它所覆盖的迹，双策略需分别证明裁剪并考虑可见历史的并集。界包括聚合和嵌套算子，对一般策略族可达。例中让 $A$ 与当前决策事件身份不同，严格时钟和 $\operatorname{count\_within}(Hs,A)\ge H$ 需要恰好 $H$ 个历史点。若 $K$ 因资源限制小于证明界，UNSAT 仅排除该 $K$ 内的迹。

### 4.2 无数据绑定、无聚合的纯时序

**定理 5（命题片段）**。对固定当前请求环境，若每个时序原子的历史观察只依赖单个事件与该环境，且树无自由数据绑定、时间点存储与聚合，则非递减整数时间的有限迹满足性有可计算的完备界。先裁至 $H$。把每个事件标为其原子真值向量、各可见掩码、相对当前的整数 age 和末点标记。按子式拓扑顺序构造有限自动机。

- 对每个 $F_w\phi$ 保存满足子式的候选 age 位集。到下一可见点时把位集按时差平移并清除大于 $w$ 的位。若 $\phi$ 当前为真，加入 age 0。
- 对每个 $\phi S_w\psi$ 类似平移锚位集。若左式当前为假，清空旧锚。若右式当前为真，再加入 age 0。位集非空即成立。
- 对每个 $P_w\phi$ 保存最近可见点的时间与子式真值，在更新状态前检查前驱。自动机检查时间标签的次序和末点唯一性。多种可见掩码取自动机乘积。

对单一可见序列，一个可用的状态数上界为 $(H+2)2^{s+\sum_{F,S}(w^\dagger+1)}$ 乘上末标记等有限控制状态数，$s$ 为保存的子式位数。取完整自动机 $Q$ 后，接受路径消除重复状态，最短接受词至多 $|Q|-1$ 个事件。以该值作为保守 $K_{\rm complete}$ 足够。消环保留的事件仍有原模型的载荷与当前环境。求解时也可把可行的原子字母约束送入第 3 节，避免先枚举 $2^s$ 种事件类型。对原样接收的 Rust 迹，还有一个理论上的有限自动机。把位集改为按原始 `i64` 时间戳索引，$F$ 与 $S$ 的输出只测试位集中是否有合窗时间，不按 age 删除。该界极大，但区分了命题片段与下文含变量的片段。

### 4.3 有数据绑定的无界迹

**定理 6（一般数据片段无可计算完备迹长界）**。在允许同 tick 任意多点的有限迹数学模型中，若字符串域无界，则包含 range-restricted 数据绑定的 Dogwood 片段已具有不可判定的存在满足性。只用 `formerly within 1s`、`exists`、谓词、相等、`&&` 和 `!` 即可。Rust 进程可分配的 `Vec` 上限属于宿主资源界。

**归约**。给定含一元域 $D$ 与二元关系 $R$ 的一阶有限模型满足性实例，固定 schema，声明历史事件 `D::data{x}` 与 `R::data{x,y}` 的字段为字符串。令
$$
\begin{aligned}
D^*(x)&=F_{1s}(\texttt{D::data}\{x:x\}),\\
R^*(x,y)&=F_{1s}(\texttt{R::data}\{x:x,y:y\}),\\
(\exists x.\,\psi)^*&=\texttt{exists}\,(x:\mathrm{String}).\,(D^*(x)\land\psi^*).
\end{aligned}
$$
同态翻译相等、合取与否定。析取用德摩根，$\forall x.\psi$ 写作 $\neg\exists x.\neg\psi$，其中存在仍加 $D^*(x)$ 守卫。最外层加 $F_{1s}(\texttt{D::data}\{x:*\})$ 保证非空域。每个量词的正向守卫产生值，之后的负部只读取已绑定变量。对任意有限关系模型，把元素编码成不同字符串，将域事实、边事实与独立的当前决策点置于同一秒，得到一条满足迹。反向只读取当前窗中 $D$ 的字段值，取 $R$ 事实在该域上的限制。按一阶公式归纳得满足性等价。本地原生探针已验证 $\forall x.\exists y.R(x,y)$ 的守卫译式。

Trakhtenbrot 定理给出含二元关系的一阶有限满足性不可判定。若存在可计算的 $K^\star(\Phi)$，对归约的每个长度 $K$ 可有限枚举事件头和字符串位置的相等划分，便能判定该问题，矛盾。`max_window` 和 `max_horizon` 在归约中都可设为 1s。带聚合的全语言包含该片段，也没有这一完备界。 [Trakhtenbrot 定理及机械化证明](https://arxiv.org/abs/2104.14445)

## 5. 符号重数与惰性精化

### 5.1 扁平窗口等价类

定义扁平聚合片段。每个历史条件只观察当前窗内的**单个**候选事件。可计算该事件的谓词、字段相等、类型与整数贡献，允许对得到的布尔值和聚合数值再比较或组成策略。历史关系只通过单时点计数、该点的确定性求和贡献或存在性进入裁决。接受的投影包括 `count_within` 的 $(tp)$ 和 `sum_within` 的 $(x,tp)$，后一种每时点至多产生一个 $x$。按值去重的 `count_distinct_within`、跨事件连接、多时点投影和依赖前驱或连续段的条件暂用逐事件路径。识别器检查 lowering 后的语法及生产者，并证明每个桶内重新分配合法 tick 后，代表事件保持准入性和贡献。需要全局唯一 ID 或跨事件协议的输入仅在证明可重复和可重排时用摘要。

把所有窗口端点划成互不相交的整数 age 桶 $I_b$，同一桶内所有窗成员位相同。对每个实际可用槽 $l$ 声明符合事件 schema 的代表 $\xi_l$、桶标签 $b_l$ 和重数 $m_l\in\mathbb N$。只有 $m_l>0$ 时要求其代表有效。令 $p_{al}$ 表示聚合 $a$ 对该槽的事件头、载荷、key 与窗口测试全真，$x_{al}$ 为该槽的 Long 贡献，缺失或非整数取零。当前事件的匹配位 $p_{a0}$ 和值 $x_{a0}$ 独立计算，重数固定为 1。有
$$
\begin{aligned}
N_a &= [p_{a0}]+\sum_l\operatorname{ite}(p_{al},m_l,0),\\
Z_a &= \operatorname{ite}(p_{a0},x_{a0},0)
           +\sum_l\operatorname{ite}(p_{al},m_l x_{al},0),\\
\operatorname{Formerly}_a &\ \leftrightarrow\ N_a>0.
\end{aligned}
$$
结果分别按第 3.3 节的 `Count` 与 `Sum` 读取，存在性读未转型重数。限制总长度时加入 $\sum_l m_l\le K$。在 `StrictTicks` 中，给历史桶加
$$
\sum_l\operatorname{ite}(b_l=b,m_l,0)
  \le \big| I_b \cap [1,s_{\rm now}-\mathrm{i64MIN}]\big| .
$$
右边用整数区间交集的 `ite` 算出。若允许同秒事件，只检查交集 $I_b\cap[0,s_{\rm now}-\mathrm{i64MIN}]$ 在使用时非空。若每 tick 至多 $d_0$ 个点，历史桶容量是该交集大小乘 $d_0$，含 age 0 的桶再减去已占用的当前点。历史变量不直接观察绝对时间。若输入契约限制绝对时间，桶同时按该契约切分。对完全不观察位置顺序的 `Arrival` 扁平片段，可对未来时间另设不入窗桶。跨版本计算按共同原始槽同时提取两套局部贡献特征。

**线性乘积**。贡献 $x_{al}$ 为带符号 64 位整数时，将其位记为 $d_0,\ldots,d_{63}$，逐位写出
$$
m_l x_{al}=
    \sum_{t=0}^{62} 2^t\operatorname{ite}(d_t,m_l,0)
     -2^{63}\operatorname{ite}(d_{63},m_l,0).
$$
所有整数乘法都有常系数，保留线性整数理论。固定贡献 $c$ 直接用 $c\,m_l$。通用 `Arith::Mul` 在裁剪后的两个 64 位操作数上用扩展后的位向量乘法。仓促用 $\texttt{Int}$ 符号乘符号会离开该判定片段。

### 5.2 槽数证书与最短迹长

**定理 7（精确扁平摘要）**。固定当前环境，定义每个合法历史事件的贡献向量 $g\in\mathbb Z^d$。其分量包含常数 1、桶指示位、所有存在和计数特征的 0/1 值、所有求和特征的整数贡献。令 $\Delta\ge1$ 界定 $\|g\|_\infty$，可取 $2^{63}$。所有历史值的聚合前总量是这些向量的非负整数锥中的一个点。在每条满足迹中，保留同样的总量与桶容量，只需
$$
J=2d\left\lceil\log_2(4d\Delta)\right\rceil
$$
个可重复的代表槽。只含计数和存在时，还可直接按 $(b,\text{真值向量})$ 合并，使用至多 $|\{I_b\}|\,2^{q}$ 个槽，其中 $q$ 为局部匹配特征数。

**证明**。在保持总向量的表示中取支持集最小的一种。若支持大小为 $s$，其 $2^s$ 个子集和落于至多 $(2s\Delta+1)^d$ 个整数点。若前者更大，两子集和相等。去掉公共部分，因第一维全为 1，两侧仍均非空。对一侧减去其最小系数，并把等量加到另一侧，可保持总向量，同时使一个正系数消失，矛盾。故 $2^{s/d}\le 2s\Delta+1$。令 $L=\lceil\log_2(4d\Delta)\rceil$，在 $s=2dL$ 时有 $2^{2L}>2^LL+1\ge2s\Delta+1$。之后指数与右侧线性项的比值递增，故取 $J$ 足够。每个支持向量已有实际事件的代表。桶容量分量保持后，可以复制载荷并重新分配桶内合法时间戳。第 8 节给出构造。反向直接将每个正重数槽展开。两个方向保持当前请求、实体、Provider 与全部聚合输入。因此在给定数据域的扁平片段中有 $\mathrm{SAT}(\mathrm{Summary})\iff$ 存在相应的具体迹。 [整数锥的 Carathéodory 界](https://www.sciencedirect.com/science/article/pii/S016763770500115X)

固定 $K$ 的展开式最坏与阈值成正比。重数式的主体规模为 $\mathcal O(64Jd)$ 个基本算术项，加代表事件的局部约束。它不需要 500 份谓词约束才能表示 500 个同类历史点。若 $A$ 与当前事件头不同、窗中可录入一个 $A$，`count_within(1h,A) >= 500` 的最小历史长为 500，摘要可令单个 $m=500$。相应的正固定贡献 $v$ 达到单一门槛 $S>0$ 时，最小长为 $\lceil S/v\rceil$，前提是时钟容量与结果宽度容许。多个有符号贡献按同一组重数求解。

扁平计数且仅与非负字面量比较时，若模型域保证计数不发生长度转型回绕，可令 $B=1+\max(\{0\}\cup\{C\})$ 并把每格的重数截为 $\min(m,B)$。对阈值至多 $B-1$ 的全部比较，只要某个总数受到截断，该总数截断前后都至少为 $B$。因此可取 $K_{\rm complete}=B|\{I_b\}|2^q$。一般有符号求和用定理 7 和可判定的值编码获得公式级 $K^\star$。先对摘要判定存在性，若 SAT，用返回的总重数作上界，对 $\sum m_l\le k$ 二分得最短长度。若 UNSAT，可取 $K^\star=0$ 作为完备搜索界。此 $K^\star$ 对当前合取查询及已声明域有效。

摘要的精确性取决于提取证书。两个词 $(A,B,Q)$ 与 $(B,A,Q)$ 有相同平面重数，`previous A` 可区分它们。嵌套窗口从各锚的时间戳重新计量，当前 age 桶也不足以代表锚间距离。按值去重时，同一代表扩成 500 个重复事件仍只有一个值。扩张多时点投影还可能产生 $m_i m_j$ 级组合。只有携带必要的顺序、等价关系与容量约束才能给扩展摘要相同的双向证明。

### 5.3 CEGAR 与联合理论

令 $\Theta(X)$ 是域约束、阶段错误、共享 Cedar 请求与历史的约束，以及叶、Provider 与 Cedar 三值项的定义。把查询的布尔组合记为 $Q(\vec z)$，$\vec z$ 可含两套策略的叶位、匹配位、错误位和域中需要的比较位。对每个位定义 $z_a\leftrightarrow\psi_a(X)$。主求解器先解 $Q(\vec z)$ 和已证明的窗口包含、互斥及学习子句。收到赋值 $\beta$ 时，理论求解器检查
$$
T_\beta=\Theta(X)\ \land\
     \bigwedge_{a:\beta_a=1}\psi_a(X)\ \land\
     \bigwedge_{a:\beta_a=0}\neg\psi_a(X).
$$
若 UNSAT，令 $C$ 为该查询的假设核，学习 $\bigvee_{\lambda\in C}\neg\lambda$。例中 $C=\{b_{\rm small},\neg b_{\rm large}\}$，子句即 $b_{\rm small}\Rightarrow b_{\rm large}$。用带假设的 cvc5 查询并保留假设 ID。要给包含极小核时，逐个删除后复查 UNSAT，只有其所有单删子集都经 SAT 核验才标为包含极小。一轮删减至多增加 $|C|$ 次查询。基数最小核需要另做组合搜索。

**定理 8（精化收敛）**。若 $\Theta$ 在选定域中可判定且精确，SAT 的每个理论模型都满足 $Q$。学习子句都是 $\Theta$ 的后果，故不会排除具体反例。每个非空核至少阻断当前赋值，空核证明 $\Theta$ 本身矛盾。至多 $2^{|\vec z|}$ 次候选后返回 SAT 或证明不存在坏状态。若 $\Theta$ 只覆盖有界迹，则这个证明同样只覆盖该界。若理论端为过近似，UNSAT 仍能阻断已覆盖域中的赋值，SAT 进入重放或二次求解。遇到 `Unknown` 保留候选及证明域，禁止据此学习排除子句。核心缓存键包含 schema、模式、边界、Provider 模型、叶身份与 $\Theta$ 版本。

Cedar 主求解器若还固定了候选请求 $q^*$ 或实体图 $E^*$，理论核要么显式带 $(q,E)=(q^*,E^*)$ 的前提，要么再证无该固定前提也 UNSAT。只把叶位传给能自由选择请求的第二个求解器会丢掉共享约束。例如 Cedar 侧要求 `context.x == "a"`，时序侧又要求同一 context 与一个镜像字段相等且该字段为 `"b"`。两侧独立可 SAT，联合无模型。抽取有限共享比较位时，位的定义必须同时绑定同一原始请求与实体，不能只传两个 SAT 结论。

因此主路径先用 Tier-1 和已证必要条件，扁平目标走精确重数，其他算子走有界展开并按需精化。对 `StrictTicks` 的合规输入有第 4 节的裁剪证书，可逐步提高 $K$ 至完备界。对无完备界的片段，逐步提高 $K$ 可发现有限见证，也可用覆盖全部迹的抽象排除个别候选。求解器预算不改变结论的域。

## 6. 动态载荷、实体与 Cedar Term

### 6.1 载荷和路径

分析器保存两个视图。原始 `Value` 视图用于时序、录入、镜像与 Provider。转换后的强类型视图用于 Cedar。以 $(D,F,L,M,U)$ 声明本次具体判定域，分别给出载荷深度、单对象字段数、单数组元素数、实体与被引用 UID 的数目上限，以及字符串配置 $U=(\mathrm{长度上限},\mathrm{字符集})$。闭合记录按 schema 声明字段分配，其他对象用有限键值槽。结果记录所有这些限制。迹长界 $K$ 与载荷界独立。

用非递归 datatype 或等价的标签乘积表示标量域 $\mathrm P$ 与深度域 $\mathrm V_d$。
$$
\begin{aligned}
\mathrm P&=\mathrm{Null}+\mathrm{Bool}+\mathrm{BV}_{64}+
   \mathrm{DecText}+\mathrm{String}+\mathrm{Entity},\\
\mathrm{V}_0&=\mathrm P,\\
\mathrm{V}_d&=\mathrm P+\mathrm{Array}(\mathrm{V}_{d-1}^{\le L})
                 +\mathrm{Obj}((\mathrm{String}\times\mathrm{V}_{d-1})^{\le F}),
                 \qquad 1\le d\le D .
\end{aligned}
$$
空容器也占一层。每个对象槽带在场位，活跃键两两不同。数组保留元素的输入顺序、重复和显式 Null。`Option<Value>` 外层另存路径或绑定是否解析成功，它与原始值的 Null 标签分开。字段按 `field_path::split` 分段，在对象中用守卫 $a_j\land k_j=k$ 选择唯一键，非对象或缺键返回 None。`logged` 和时序请求路径读到终点 Null 也返回 None。`a\.b` 和 `a.b` 的路径段保持区分。路径的动态性来自运行时标签与缺值。 [Value 与规范化](../../../dogwood/dogwood-language/src/interpreter/value.rs#L21) · [路径模块](../../../dogwood/dogwood-language/src/field_path.rs)

域相等通过下列规则生成等式网络。

- 原子标签相同才比较，Int 用有符号 64 位值，实体比较类型名与原始 EID，字符串使用精确字符序列。Decimal 将有效原文解析为 $n/10^4$ 的 $n\in\mathrm{i64}$。两个有效 Decimal 比较 $n$，其他 Decimal 比较原文。类型要求 Decimal 的事件值必须先通过 Cedar 同版解析检查。
- 对数组 $A,B$，令 $A^+,B^+$ 为在场且非 Null 的槽。编译 $\bigwedge_{a\in A^+}\bigvee_{b\in B^+}a\equiv_{\rm dom}b$ 和逆向合取。保持原始重复与顺序，比较只观察元素集合。
- 对对象同样做双向包含，每个非 Null 槽按键相同且值递归域相等匹配。显式 Null 成员与缺席成员等价。采用 $\mathrm{dom\_eq}$ 的位置包括谓词、行连接、聚合去重、pin 和分区键。对需要精确保留外部参数的 Provider 使用其契约指定的**原始**输入等价。

将值转成 Cedar 时逐个匹配目标的 `TermType`。Bool／Long 对应 Bool／bv64，Decimal 对应定点 bv64 扩展构造器，实体转为该 EntityType 的构造器，枚举 UID 要求在合法成员中。记录投影到该类型的字段。必需字段缺席的输入进入对应的原生构建或读取分支，Cedar 可选字段映射到 `Option<T>`。数组逐元素转换并形成同型 Cedar 有限集。构造集合与普通记录时丢掉 Null 成员。原生 `Value` 将 ip、datetime、duration 等扩展构造的参数保存在 `__extn` 对象里。时序按对象读值和比较，`value_to_expr` 在 Cedar 边界按精确的键形状识别并调用扩展构造器。识别先于丢弃原始键。原始记录符合性、转换结果的形状、扩展解析成功是三个约束。例如原始 `{__extn: {fn: "duration", arg: "1s"}}` 可通过 Record 型的原始检查，Cedar 却收到 Duration，在执行按 Record 写出的属性读取时产生错误。作用域 UID 用严格解析。若允许附加载荷含畸形 UID，复现对应的原生占位值或构造失败分支。 [转换函数](../../../dogwood/dogwood-language/src/api.rs#L2932) · [扩展 escape](../../../dogwood/dogwood-language/src/interpreter/value.rs#L179) · [Cedar Term](../../../cedar/cedar-policy-symcc/src/symcc/term_type.rs)

cvc5 脚本以 `(set-logic ALL)` 声明，生成器单独验证语法片段为无量词 Bool、有限宽度 BV、有界结构、必要的 ground UF、线性 Int 和可选字符串／固定正则。`QF_UFBVLIA` 本身不足以标记所有 datatype、字符串与 Cedar Set 操作。严格判定性走以下归约。对有界宽度与长度的数据，使用固定槽、标签及位向量字符序列。完整 Unicode 可用 21 位码点和 Unicode scalar 合法性约束，按位数组实现字面量匹配与 Cedar `like` 的有限自动机。与上游 SMT String 共用时声明其支持的字符域，symcc 编码字面量的上界为 U+2FFFF。超域不做静默重写。每个 ground UF 应用可改为独立变量与同参同值约束。有限结构、有限域和有界扩展语法解析可展开为布尔电路。精确但较慢的总后备是对相应有限输入枚举同版本原生转换结果并作表。整数重数用第 5 节的线性式，计数取模用 $N=2^{64}q+r,\ 0\le r<2^{64}$ 表达。所有 SMT 自由常数都由 SAT 查询解释。枚举有限数据分支后只余 Presburger 约束，故该域可判定。cvc5 的实际运行仍可返回 `unknown`。 [symcc 字符串编码](../../../cedar/cedar-policy-symcc/src/symcc/encoder.rs#L618)

若字符串操作只有相等、常量与固定正则成员，长度界可单独消去。枚举有限字符串项的相等划分，将每个等价类的正负正则约束相交。对 $m$ 个互异类，每类提取至多 $m$ 个不同接受词，再求不同代表的二部匹配。若原类候选不足 $m$，提取全体。若包含任一候选足 $m$ 的类，任何至多 $m$ 个类的候选并集满足 Hall 容量。此法提供独立的无限字符串判定路径。含未建模的动态字符串转换时保留有界或原生分支。

### 6.2 实体与错误编译

有界精确查询分配实体 UID 槽与实体在场位。闭包覆盖所有被读取及被引用的 UID，包括动作、scope、实体属性和父边中的 UID。区分可引用、已供应、构造后裸 scope 三种状态。属性、类型及父边以原生 schema 的准入规则约束。对直父边矩阵 $P^{(0)}$，逐个中转节点做
$$
P^{(k+1)}_{ij}=P^{(k)}_{ij}\ \lor\ (P^{(k)}_{ik}\land P^{(k)}_{kj}).
$$
按原生实体构造规则处理环、缺实体和非法父边。对已建实体的祖先查询使用闭包。Cedar `in` 入口另外处理 UID 相等的自反情况。调用方 `Event` 实体接口只供应属性与父边，普通实体 tags 不能从自由符号模型凭空取得。符号 Cedar 侧应以原生可建图为域，纯 symcc 抽象保留其 `footprint`、无环与传递性条件。

Cedar 规则项用 `Option<Bool>`，`none` 表示错误。属性缺失、实体不存在、算术溢出及扩展失败按 Cedar 的 Option 传播。对 `&&`，左侧 `None` 产生错误，`Some(false)` 跳过右侧，`Some(true)` 取右项。`||` 与 `if` 按同样的求值顺序处理。Cedar Long 溢出读错值，Dogwood 时序算术按第 3 节裁剪。Cedar 类型推导无法覆盖的原生请求形状，例如裸实体缺必需属性，必须显式建模缺失和访问，或对受限的有限请求、实体及已注入槽调用原生 Cedar 生成规则结果。该后备也给出了有界域的精确参照实现。纯符号分支必须通过像包含及保义检查才签发全域 UNSAT。 [Cedar 编译器](../../../cedar/cedar-policy-symcc/src/symcc/compiler.rs) · [实体足迹](../../../cedar/cedar-policy-symcc/src/symcc/enforcer.rs)

### 6.3 Provider 的证明域

Provider 公式以 $F_{\Pi,j}(\mathrm{args})=(\mathrm{ok},\mathrm{value})$ 同时连接执行、输出类型及 Cedar 投影。固定配置、有限输入的纯实现可编译成检查过的表或电路。固定当前请求时可调用原生 resolver／Rhai。抽象用 ground UF 共享同一实现及其真实等价实参，并允许类型内任意输出与错误位，只给出该契约的必要条件。模型可能选到实现从未产出的值，仍须调用实际 Provider 重放。若查询将 Provider 本身定义为可选择的纯函数族，有限调用的一致表可见证这个函数族中的某个 $\Pi$。该结论的域随表一起记录。依赖网络、外部会话或模型的固定部署需声明可重放的响应快照或可证明契约。无精确模型时，抽象 SAT 不升级为该部署的反例。 [Provider 契约](../../../dogwood/dogwood-language/src/engine.rs#L819)

## 7. Cedar 版本与求解器装配

### 7.1 首选同进程依赖

- Dogwood 1.2.0 精确依赖 registry 的 `cedar-policy = "=4.14.0"` 与 `cedar-policy-core = "=4.14.0"`。本地 sibling `cedar` 工作区 Cedar 为 4.15.0，`cedar-policy-symcc` manifest 为 0.9.0，依赖同树的 Cedar 4.15.0。
- 本地 `cedar-owl` 锁定 registry 的 `cedar-policy-symcc 0.9.1`、Cedar 4.15.0 与 core 4.15.0。registry 的 `symcc 0.8.0` 精确匹配 Cedar 4.14.0，`0.8.1` 已改为 4.14.1。用 `=0.8.0` 精确锁定。
- Cargo 对同源、SemVer 兼容且约束互斥的 Cedar 4.x 尝试统一并报版本冲突。把依赖键命名为 `cedar414` 和 `cedar415` 不改变 package identity。两个共用同一解析图的 workspace member 仍会冲突。使用其他来源可使 crate identity 不同，但 Cedar 公共 Rust 类型随之不同，并须重新审计整个依赖闭包。 [Dogwood manifest](../../../dogwood/dogwood-language/Cargo.toml) · [本地 Cedar manifest](../../../cedar/cedar-policy-symcc/Cargo.toml) · [cedar-owl lock](../../../cedar-owl/Cargo.lock) · [registry 精确依赖](https://index.crates.io/ce/da/cedar-policy-symcc) · [Cargo 解析规则](https://doc.rust-lang.org/cargo/reference/resolver.html#semver-compatibility)

`dogwood-symcc` 首期与 Dogwood 共用一个 Cargo 图和 lockfile。用下列依赖关系，`cedar-policy-core` 仅在确实读取 core AST 时直接列出同版依赖。

```toml
[dependencies]
dogwood-language = { path = "../dogwood/dogwood-language" }
cedar-policy = "=4.14.0"
cedar-policy-symcc = { version = "=0.8.0", features = ["experimental"] }
```

Tier-1 直接对同一 Rust 类型调用 `CompiledPolicySet::compile(lowered.as_cedar(), &request_env, lowered.cedar_schema())`。0.8.0 的这个入口收 `&Schema`，0.9.x 才改为 `&CompiledSchema`。用 per-env 的标准 `*_opt` 与带反例入口复用 Cedar。需要跨策略增广 schema 时，从共同动作 schema 构造联合 schema，引入各版本的槽名命名空间，映射相同的原始请求变量。只在两叶 AST、pin、可见域、当前路径绑定及边界条件均等价时合并叶位。 [0.8.0 编译 API](https://docs.rs/cedar-policy-symcc/0.8.0/cedar_policy_symcc/struct.CompiledPolicySet.html) · [0.9.x API 变更](../../../cedar/cedar-policy-symcc/CHANGELOG.md)

### 7.2 联合编码与隔离桥接

同版 `check_unsat_raw(Asserts, SymEnv)` 可附加 Cedar Term 约束，只返回 UNSAT 判定。0.8.0 和 0.9.1 的公开取模型 API 接受已有的 `WellFormedAsserts`，无法直接消费任意 SMT 扩展或返回全部时序槽。首期实现可用公开 API 做快速抽象证明，按第 3、6 节的原生有限域后备建立精确参照。生产联合路径需要一个版本锁定的适配层，在本项目维护或推动上游公开。它从同一 `SymEnv` 生成 Cedar 三值项及实体约束，导出以下中间产物。

1. 共享请求、实体访问项、叶槽和 Provider 槽的稳定 ID、逻辑 sort 与访问足迹。为需要 `get-value` 的项发出同 sort 别名。
2. 同一次 symcc Encoder 输出的 datatype、实体函数声明与策略项定义。时序 IR 只引用导出的名称与类型，发出自己的专用命名空间、桥接等式和总查询。保留 `none` 传播与足迹约束。
3. 返回 cvc5 的求解状态、必要 ground 值和假设核映射。Cedar 与时序两端使用同一个原始 $X$ 的投影。若分进程，传递带类型的共享逻辑约束或第 5.3 节的假设向量及核。双方不能各自给共享量选值后拼接模型。

若必须复用 `cedar-owl` 或 `symcc 0.9.1`，采用两份独立 Cargo manifest、lockfile 与编译单元。前端进程保持 4.14.0。工作进程锁定 Cedar/core 4.15.0 和 symcc 0.9.1。传输版本化 JSON，策略走 `PolicySet::to_json`／`from_json_value` 的 Cedar EST，加 `cedar_schema_json()`、请求环境键、PolicyId／Span 映射、每版本的提升槽映射与 schema 哈希。PST 可用作同一协议的可选载体，但须核对两端版本的格式和支持节点。UID 用结构化类型名与 EID，扩展值用 Cedar JSON escape，实体传直父边。接收端重新解析并 Strict 验证。跨版本证明需要确认所用 Cedar 子集在 4.14.0 与 4.15.0 上保义，包括扩展、空集合、实体可存在性与错误。若缺少该证据，4.15 只提供候选或可复查的必要约束，4.14 仍负责证明和重放。 [Cedar JSON 与 PST API](../../../cedar/cedar-policy/src/api.rs#L2811) · [cedar-owl 附加约束入口](../../../cedar-owl/src/solver.rs#L149)

独立 Cargo 探针已链接 Dogwood 与 registry `symcc 0.8.0`，并用同一 `as_cedar()` 类型执行带反例 API。`cargo tree -i cedar-policy` 只解析到 4.14.0。把 symcc 改为 `=0.9.1` 后，`cargo metadata` 复现 `=4.14.0` 与 `=4.15.0` 的冲突。

## 8. 反例具体化与重放

输出见证携带 `Vec<dogwood_language::Event>`、逐事件原始实体记录 $E_{\rm raw}$、每套策略原生构建出的当前 `dogwood_language::cedar::Entities` $E_C$、$\Pi$、查询配置和预期结果。若待验证错误本身发生于实体构建，$E_C$ 保存构建失败的结果。预期结果记录待验证的决策、错误或时序叶、PolicyId 与版本哈希。要求输出单调时间戳时，求解域取 `Nondecreasing` 或 `StrictTicks`，解码器验证这个条件。

1. **解码**。按编译端的别名表解析 `get-model`，对请求、事件、活跃位、时间、代表位、重数、直父边和 Provider 值用 `get-value` 取得 ground 值。检查 sort、范围、ADT 构造器、可选标签和所有映射到见证的定义。解码 Cedar 实体 UUF 时只查询模型中涉及的 UID 与属性，并按足迹实例化约束。需要用足迹外实体作证时加入该 UID 重新求解。缺失或无法解释的模型值触发重新取值或查询失败。实体 UID 保留为类型名与未转义的 EID 两元组。
2. **恢复时间与顺序**。逐事件模型按活跃槽序输出原时间戳。检查声明的非递减或严格递增规则。`Arrival` 见证保留接收顺序及乱序时间。重数模型以桶从早至晚、槽 ID 升序为确定顺序。严格时钟在每个桶从最早的可用 tick 开始连续分配给各槽的 $m_l$ 份事件，容量约束保证其均位于合法交集。允许同秒时同桶选择一个合法 tick，按槽顺序复制。若有每 tick 容量，按容量逐个分配。使用数学整数作差再检查能转为 `i64`。当前事件只追加一次且保持模型值。重数超出可物化预算时返回未验真的候选和所需长度。
3. **构造数据**。从 $(\mathrm{namespace\ with\ Action}, \mathrm{actionId}, k)$ 调用 `Event::builder_for`，不把带 `::` 的 EID 再分割。用 `timestamp`、`principal_for`、`resource_for` 和 `entity_for`／`parents_for` 还原 scope 与直父边。用 `logged_field` 和 `request_context_field` 写入完整顶层字段，分别还原空记录、缺席、原始数组及 Decimal。scope 构造器会预填 `callerPrincipal`、`callerResource`，按模型覆盖它们。模型缺席且查询只按域语义读取时可写 Null。需要严格保留缺席、原始 scope 形状或复现坏数据时，用可无损表示该形状的 `parse_trace` 路径，或限制查询域到构造器可表达的输入。构造后重新读取字段、实体和严格镜像检查，无损性由比较确认。事件是否决策以各自 lowering 的 `is_decision_kind` 为准。所有事件都可有 logged，历史事件也可携带镜像所需的 scope 和 request context。 [事件构造器](../../../dogwood/dogwood-language/src/interpreter/value.rs#L531) · [日志解析](../../../dogwood/dogwood-language/src/interpreter/log_parse.rs#L35)
4. **恢复 Cedar 实体**。用 `LoweredPolicySet::decision_request(&event)` 或捕获原生 `PolicyEngine` 请求的委托器取真实 $E_C$。验证动作实体、类型、可选属性和祖先查询。若模型给出有限传递闭包，先以其非自反闭包约束检查直边版本。可从合法闭包计算传递归约，但须保留 schema 允许的父边并重新比较闭包。若不能证明该归约符合原生规则，使用符号阶段独立声明的直边。输入 `Authorizer` 的是事件及其原始记录，$E_C$ 仅作核验与报告。
5. **重放**。每套策略建立新的 `Authorizer::builder`，用查询同样的 mirror 规则、分区模式、feature 和 Provider。按顺序调用 `submit`。核验历史录入状态，已入库的历史决策可以是 Deny。若查询允许拒收历史提交，逐边比较返回与录入掩码。再核验末事件的 `Some(Response)`、Allow/Deny、错误类别和必要的规则 ID。检查叶本身时，用委托式 `TemporalEngine` 记录内置引擎的真实绑定，转发 prepare、观察、分区和求值调用，避免替换被验证的叶值。用固定 Provider 快照时，检查实际参数与快照键一致。针对固定部署的见证须使用该部署的实现或可重放契约。

**定理 9（见证健全性）**。对精确有界编码或定理 7 覆盖的摘要域，模型满足所有事件与值构造约束，且第 1 节裁决阶段与第 3、6 节求值项等价。解码后，逐事件表示保持每个时间点与载荷。摘要表示保持全部被观察的贡献总量。原生重放应复现查询的坏状态。发布接口只为重放成功的结果构造 `Counterexample`，所以发布的见证 100% 经过原生验真。发现模型、原生实现或版本差异时输出 `EncodingMismatch` 或 `Unknown` 及诊断。有界展开里因资源未能重放的模型、只满足 Tier-1 的模型与 Provider 抽象模型均保留候选身份。

## 9. 验证原语

设 $\Theta_D$ 是域、事件录入、实体、Provider、全部桥接和相应分析界的联合约束。$A_i$ 为显式选定的 $\mathrm{Allow}^{\rm raw}$ 或 $\mathrm{Allow}^{\rm strict}$，$\mathrm{Err}_i$ 为错误位。两套策略必须在同一原始 $X$ 上计算。默认用共同动作与事件契约。schema 发生变化时，先指定共享的原始提交序列和当前事件域，再按各自 $\operatorname{EventOK}$ 决定录入，分别建立 $\tau_i$、可见掩码和 $G_i$。当前 kind 必须在两边有裁决，或由调用方显式声明一侧未定义时如何比较。这样一侧因 schema 拒收当前请求而产生的 Deny 可参与比较。纯 Cedar 边界可用同一动作请求语义、无提升时序槽的策略集表示。

每个通用性质检查下列查询是否 UNSAT。对应模式的 Deny 是 $\neg A_i$。错误分类由 $\mathrm{Err}_i$ 独立保存。

| 验证原语 | 送求解器的坏状态公式 | UNSAT 的含义 |
| --- | --- | --- |
| `check_never_errors(P)` | $\Theta_D\land\mathrm{Err}_1$ | 所有域内最终决策都无诊断错误 |
| `check_always_allows(P)` | $\Theta_D\land\neg A_1$ | 所有域内最终决策都允许 |
| `check_always_denies(P)` | $\Theta_D\land A_1$ | 域内没有允许请求 |
| `check_implies(P₁,P₂)` | $\Theta_D\land A_1\land\neg A_2$ | $P_1$ 的允许集包含于 $P_2$ 的允许集 |
| `check_equivalent(P₁,P₂)` | $\Theta_D\land(A_1\oplus A_2)$ | 两套策略允许集相同 |
| `check_disjoint(P₁,P₂)` | $\Theta_D\land A_1\land A_2$ | 两套策略没有共同允许请求 |
| `check_temporal_satisfiable(P,ℓ)` | $\Theta_D\land \operatorname{Reach}_\ell \land b_\ell$ | 叶在给定作用域内永假或不可达 |

$\operatorname{Reach}_\ell$ 要求当前请求抵达时序求值且符合叶所属规则的 Cedar scope。它不要求该规则其他条件成立，也不受 permit／forbid 覆盖关系影响。可选的 `RawLeaf` 模式取消规则 scope，检查引擎能否计算出真。再查询 $\Theta_D\land\operatorname{Reach}_\ell$ 区分不可达与可达处永假。此原语的 SAT 返回 `Satisfiable` 及真叶见证。其他原语的 SAT 返回违反所检查性质的见证。若要从入口起检查所有决策错误，对每个前缀应用同一个 `check_never_errors`，或在整条迹上析取所有被选决策点的错误位。边界策略以 `check_implies(new, boundary)` 检查，等价策略的错误诊断一致性需要另加 $\mathrm{Err}_1\oplus\mathrm{Err}_2$ 查询。

结果记录谓词域、镜像和分区配置、时间规则、载荷界和已用迹长，以及 Provider 抽象级别。对完备域或其已证过近似的 UNSAT 给出 `Proved`。只排除 $K$ 内坏状态给出 `ProvedWithin`。对有时钟界但有载荷裁剪的命题同样保留载荷界。若 $\Theta_D$ 本身无模型，标明空域，避免将真空成立解释为实际可用性。

## 10. 有状态分层抽象与 Round 2 质询

取 $\Omega$ 为共享的具体决策空间，元素是包含历史、请求、实体和 Provider 的 $X$。有限观察 $f(X)$ 取当前主体、资源、网络、分区键、同会话已核验委托链、时间窗计数区间等值。对观察元组集合 $B$，定义 $\alpha(T)=\{f(X)\mid X\in T\}$、$\gamma(B)=\{X\in\Omega\mid f(X)\in B\}$。由像与原像得到 $\alpha(T)\subseteq B\iff T\subseteq\gamma(B)$。一个 Finding 选取各观察坐标的一条谓词，其指称为这些谓词在同一个 $X$ 上的合取。各坐标语义必须在 $\Omega$ 上满足层层包含或互斥，已验证的跨坐标关系直接进查询。

令 $\chi_c(X)$ 为 cube $c$，$\mathrm{child}(c)$ 为只细化一个坐标的所有直接子 cube，
$$
\operatorname{Reduce}(c)=\chi_c\land\bigwedge_{c'\in\mathrm{child}(c)}\neg\chi_{c'},\qquad
\operatorname{CanAccess}(c)=\operatorname{SAT}(\Theta_\Omega\land A\land\operatorname{Reduce}(c)).
$$
返回 UNSAT 时，$c$ 中所有真实允许点均在至少一个子 cube 内，故替换成子节点保持覆盖。真实 SAT 提供不可约点。对各坐标为树序、输出为反链的结果，该点也不能落入其它不可比较的输出 cube，否则有一维被其它 cube 严格细化，违反 Reduce。于是精确 oracle 下保留 Coverage、Irreducibility 与 Minimality。`Unknown` 时保留整个 $c$ 为可能 Finding，只保证覆盖。对于 `K` 有界 oracle，须将整个覆盖声明限制在相同的 $\Omega_K$，或另用全域过近似证明该剪枝。 [分层抽象团队精读](../research/03-papers-synthesis.md#第-2-章-stratified-abstraction访问控制策略分层抽象的完整数学机制) · [论文原文](../../../paper/stratified-abstraction-of-access-control-policies.pdf)

Agent 数据周界写成 $A(X)\Rightarrow I(X)\land R(X)\land N(X)$。$I,R,N$ 分别表示受信身份、受信资源和预期网络，可以额外要求同 key、同会话且已核验的委托链与批准事件。把 $\Theta_\Omega\land A\land\neg(I\land R\land N)$ 作为越界 oracle，总结可能越界的请求与历史条件。单个 Finding 的作用域可含被拒绝点，见证只代表其中经重放证实的坏状态。对外部审计的边界规则，保留当前请求与历史摘要之间必须成立的关联。 [AWS 数据周界白皮书](../../../paper/building-a-data-perimeter-on-aws.pdf)

请 Associate Professor 在交叉质询中检查以下五个问题。

1. 同一聚合的阈值形成链，不同窗口和投影会产生相交谓词。哪些分组能保持树序且保留用户关心的窗口关联，哪些关联应交给联合 oracle。
2. 当新旧版本变更分区键、可见事件或更新起点时，如何为同一原始迹定义两个历史投影，保证 `new ⇒ old` 的量化域覆盖原有边界。
3. 全域不可判定的片段中，哪些时钟、实体和工具响应协议可由部署证明，哪些只适合作为有限回放假设。对后一类，如何表述 Coverage 和剪枝证书的范围。
4. 把受信委托、来源标签与位置窗口结合时，哪些字段必须来自经验证的历史事件，业务日志、Provider 快照和当前 Cedar 标签之间有哪些可证明的关联。
5. 当理论核或重放只能确证部分 Finding 时，如何输出同时含可验证见证和保守区域的摘要，并检查精确部分的不可约性与整份摘要的极小性。

### Round 1 核验范围

隔离的 Rust 探针复现了乱序 `previous` 的全局／分区差异、未提供 scope 属性时原生 Allow 伴随 Cedar 错误、同秒 499／500 条的计数边界、有限模型守卫译式、Tier-1 窗口伪反例和 Cedar 版本解析。附加探针核验了整记录读取的验证拒绝与未经验证的裁决差异，也复现了原始 Record 通过数据类型检查后被 `__extn` 转换为 Cedar Duration 并触发规则错误。cvc5 1.4.2 验证了重数 500、线性贡献 1000，以及 `N >= 500` 和 `N <= 499` 的不可满足核。实验核验了语义边界与接口。本文给出通用编译器、传输适配器与分层 oracle 的实现规格。
