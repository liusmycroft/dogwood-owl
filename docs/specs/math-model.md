# Dogwood-Owl 统一数学规范

Phase 1 · Round 2B · Professor Agent 与 Associate Professor Agent 合著

本规范定义 Phase 2–4 共用的决策语义、查询证书、求解接口与摘要规则。运行基准为 Dogwood 1.2.0（`c7124710`）、Cedar 4.14.0、`cedar-policy-symcc = 0.8.0`。符号查询和反例重放使用同一版本的输入、录入规则、引擎形态与裁决口径。本文吸收两份独立建模稿与交叉评议，正文中的定义和前置条件优先。 [Professor 提案](draft-professor-math.md) · [Associate Professor 提案](draft-assoc-prof-math.md) · [交叉评议](critique-assoc-prof.md)

## 1. 形式化状态空间与精确操作语义

### 1.1 输入、状态与分析域

原始事件为 $u=(s,a,k,L,C,p,r,E)$。$s$ 是有符号 `i64` 秒时间戳，$a$ 由动作类型路径和原始 EID 组成，$k$ 是事件 kind。$L$ 是 `logged` 记录，$C$ 是 `request_context` 记录，$p,r$ 是可选 scope UID，$E$ 是随该步提交的 UID、属性和直父边集合。一个查询点 $X=(U,u_n,\Pi)$ 共享原始前缀 $U=(u_0,\dots,u_{n-1})$、末端提交 $u_n$ 和 Provider 环境 $\Pi$。用 $\tau_v$ 表示版本 $v$ 实际录入的历史前缀，用 $\widehat\tau_v$ 表示再录入当前点后的迹。时序谓词读历史 $L$，时序项中的 `context.*`、`principal` 与 `resource` 始终读当前 $C,p,r,E$。$L$ 与 $C$ 分别供给。

版本 $v$ 由动作 schema、事件 schema、宏库、Provider 声明、代码版本及 feature 决定。复用 Dogwood 的解析、宏展开、lowering 和 `Validator::validate`。展开处理默认宏覆盖、实参种类与元数、卫生绑定名、字段精化和节点预算。规范化保留策略 ID、叶 ID、绑定身份和源 Span。出错的前端输入返回 `ValidationError`。lowering 产出 Cedar 策略与增广 schema、时序叶、Provider 调用链、派生事件签名和分区键。`DecisionLeafMap::needed_for(&Event)` 是可选优化。未知时求值全部叶，替换不可读取叶为假须有该读取契约。 [Dogwood lowering](../../../dogwood/dogwood-language/src/api.rs) · [公开策略产物](../../../dogwood/dogwood-language/src/policy_set.rs) · [叶读取映射](../../../dogwood/dogwood-language/src/leaf_map.rs#L82)

查询域 $\Omega$ 是原始输入及所选宿主契约的集合。`SubmitDomain` 容纳按部署分类的最终决策提交，包括因坏数据触发 Deny 的提交。`RequestDomain` 另要求当前事件、scope、未提升请求和原生实体构建通过检查。`TypedImageDomain` 还要求转换后的 Cedar 请求与实体处在符号编译的良构像内。Provider 和 Cedar 规则错误在其可观察的域中保留。原语的全域证书始终指向已声明的 $\Omega$。分析不得用 `TypedImageDomain` 的证明替代 `SubmitDomain` 的证明。

默认网关分析配置取 `Nondecreasing`、`MirrorRule::Strict`、`HostStrict`。引擎默认分析 Global，调用方可显式选择原生 Partitioned。`Arrival` 按接收次序保留时间戳，原生 `Authorizer` 支持该模式。`Nondecreasing` 允许同秒多点。`StrictTicks` 要求相邻已录入点至少差一个整数 tick。`LiveAuthorizer` 的时间检查是宿主行为。在采用 Lean 的摄取时钟时，已接受点的 stamp 用 $\max(\mathrm{read},s_{\rm last}+1)$，按 `TickRate` 换算窗口。同一原始读数在两个录入掩码下可得到不同 stamp。Lean 另有 scope 实体供给检查和越界读法。Rust 重放按实测运行形态选取语义。 [原生提交](../../../dogwood/dogwood-language/src/authorize/mod.rs#L430) · [宿主时钟](../../../dogwood/dogwood-ops/src/live.rs#L467) · [Lean 摄取](../../../dogwood/dogwood-lean/Dogwood/Spec/Ingest.lean)

### 1.2 签名、镜像与 pin

$\operatorname{EventOK}_v(u)$ 要求精确匹配 $(\text{namespace},\text{action id},k)$ 签名，每个所声明字段在场时满足其声明类型，必需字段在场。字段访问按已转义的路径段逐层下降，缺路径、非对象中间值和末端 Null 读作缺席。原生符合性只检查签名所列路径。事件的其他 logged 字段可存在。公开 `EventFieldPath` 提供路径与类型，必需位由原生符合性构建器按动作 schema 路径推导，不能从叶列表直接猜测。

`Strict` 要求每个 pin 的左路径在场。对称 pin 的右项是裸 `principal`、`resource` 或 `context.path`。其左项与**该事件自身**的右项必须按 Option 域相等。签名声明且未 pin 的 `callerPrincipal`、`callerResource` 也适用该镜像等式。两侧同时缺席时相等，值均在场时用 `dom_eq`。非对称 scope 属性 pin 仅在录入时要求左项在场。`Current` 允许在右项缺席时保留已记录的镜像值，`Unchecked` 跳过 pin 和镜像条件。签名类型检查仍执行。

lowering 将 `pin f = ref` 追加到该签名的每个时序谓词实参，包括聚合与否定中的谓词。匹配历史事件时重用历史 $L[f]$，用**当前决策**解析 `ref`。用户对同一字段声明的匹配条件与 pin 条件相合取。$\mathcal K_v$ 是所有派生事件签名共有的普遍对称 pin 声明。组件主键 $\operatorname{key}_{\mathcal K_v}(u)$ 读该事件的 logged 路径并按原生规则规范化域值，缺席为独立标记。 [签名与镜像](../../../dogwood/dogwood-language/src/conformance.rs#L505) · [pin 注入](../../../dogwood/dogwood-language/src/event_schema/pin.rs) · [引擎主键](../../../dogwood/dogwood-language/src/engine.rs#L521)

### 1.3 Observe-Before-Decide 与裁决

运行状态包括已安装版本 $v$、generation、存储模式与键、保留的历史和引擎可用状态。未 poisoned 时，`submit` 按版本的 `is_decision_kind` 分类。历史提交若符合事件并成功 `try_observe`，追加并返回 `Ok(None)`，否则返回 `Rejection`。决策提交不符合事件时返回带错误的 Deny 且不录入。通过录入后先把当前点加入 $\widehat\tau_v$，再求当前裁决。缺 scope 的符合事件仍尝试录入，然后带错误拒绝。其他外层失败与 Cedar Deny 均可发生在录入后。poisoned 时引擎不观察任何新事件，决策返回带错误的 Deny，非决策返回 `Ok(None)`。对默认内存引擎的正常执行取存储成功。进程内存耗尽不视为普通 Cedar 错误。

定义 $G_v(X)$ 为当前决策通过 Dogwood 外层阶段。阶段检查包含 scope、事件符合性、录入、动作 `appliesTo` 和请求记录类型、原生实体构建、Provider 执行和输出类型、时序引擎、请求构造与引擎响应契约。诊断顺序保留原生的 scope 检查先行规则。实体构建合并 schema 动作实体与调用方供给的实体，按 Cedar 计算祖先闭包，未供给的 scope UID 以裸实体加入。Cedar 读结果 $E_C$，Dogwood 时序读原始 $E$ 上的 scope 属性。

Provider 按提升字段顺序求值。resolver 先处理、Rhai 回退、方法链和最终类型转换服从原生实现。缺席参数传 Null。首个执行错误中止，执行全部成功后逐个检查输出类型。适用性不依赖某条规则是否匹配当前动作。成功输出写入 `context.providers.<id>`，时序布尔写入 `context.<leaf_id>`。用户上下文的保留槽名即使值为 Null 也拒绝。对自定义引擎，额外叶 ID 触发失败。缺叶与该规则的 Cedar 报错同时出现时触发外层失败，若 Cedar 报错未给规则 ID 则任一缺叶都触发。启用 stable ID 时，集合外 determining policy ID 也触发失败。语言层 Provider 契约要求纯函数返回合类型结果。Rust 当前行为对 Provider 失败返回 Deny。 [observe 与 decide](../../../dogwood/dogwood-language/src/api.rs#L1712) · [上下文构造](../../../dogwood/dogwood-language/src/api.rs#L2242) · [Provider 语义](../../../dogwood/dogwood-language/src/api.rs#L2453)

$t_r\in\{\mathsf{True},\mathsf{False},\mathsf{Err}\}$ 是 Cedar 对整条规则含 scope 的短路求值，$M_r=[t_r=\mathsf{True}]$。在最终提交属于决策域时，
$$
\begin{aligned}
C_v&=(\bigvee_{r\in\mathrm{permit}}M_r)\land\neg(\bigvee_{r\in\mathrm{forbid}}M_r),\\
A_v^{\rm raw}&=G_v\land C_v,\qquad
\mathrm{Err}_v=\neg G_v\lor(G_v\land\bigvee_r[t_r=\mathsf{Err}]),\\
A_v^{\rm strict}&=A_v^{\rm raw}\land\neg\mathrm{Err}_v .
\end{aligned}
$$
Cedar 跳过报错规则，原生允许与诊断错误可以同时出现。`HostStrict` 将该结果判为 Deny。$\neg A_v$ 表示所选口径的 Deny。阶段未抵达 Cedar 时，$t_r$ 只作为未读取的内部值。Lean 升降位宽的规约允许越界裁剪、宽化或报错。第 3 节固定原生 Rust 的时序结果读法。 [宿主错误语义](../../../dogwood/dogwood-ops/src/live.rs#L647) · [Lean 裁决骨架](../../../dogwood/dogwood-lean/Dogwood/Spec/Decision.lean#L325)

### 1.4 同一原始提交的双历史投影

对每一边 $\nu\in\{\mathrm{new},\mathrm{old}\}$ 固定版本部署日程 $\lambda_\nu(j)$。独立冷启动对比从首步分别加载 new、old。成功原地更新的对比分支在切换索引 $t$ 前均使用 old，之后分别用 new、old。由同一原始 $X$ 定义
$$
\begin{aligned}
o_j^\nu&=\operatorname{Ready}^\nu_j\land\operatorname{ClockOK}^\nu_j
         \land\operatorname{EventOK}_{\lambda_\nu(j)}(u_j)
         \land\operatorname{StoreOK}^\nu_j,\\
\mathfrak K_\nu(j)&=\operatorname{if}\ \operatorname{partitionRequested}_\nu
                           \ \operatorname{then}\ \mathcal K_{\lambda_\nu(j)}
                           \ \operatorname{else}\ (),\\
V_j^\nu&=o_j^\nu\land
 \left(\mathfrak K_\nu(n)=()\ \lor\
  \operatorname{key}_{\mathfrak K_\nu(j)}(u_j)=
  \operatorname{key}_{\mathfrak K_\nu(n)}(u_n)\right),\\
\Pi^{(\nu)}_{\rm hist}(X)&=\big((o_j^\nu,V_j^\nu,s_j^\nu)_{0\le j\le n},
                      (u_j\mid 0\le j<n,\ o_j^\nu)\big).
\end{aligned}
$$
`Ready` 包含非 poisoned，`StoreOK` 声明录入结果。默认内存引擎的 `StoreOK` 取真。$o_n$ 与末端是否决策分开，非决策提交也可能录入。原生输出比较要求末端两边都是决策，或显式定义无裁决分支的业务含义。若宿主对不单调提交直接拒收，则在对应边记录 `ClockOK` 与响应。历史判为 Deny 或在决策阶段缺 scope 本身不改变已提交的 $o_j$。共享的 $E,\Pi$ 是两边的原始环境，Cedar 转换、Provider 实现选择和裁决均按各边的版本执行。

原生 `update_policies` 比较**实际安装的有序键向量** $\mathfrak K$，并检查后端支持，预检失败保持原状态。Global 的实际安装键为空，允许 schema 中的 pin 集变化。Partitioned 在键向量改变时返回 `PartitionKeysChanged`。后端 prepare 失败会 poison。成功更新重装叶，保留旧录入点、顺序、stamp 与原存储路由。本规格选用内存引擎的 retrospective reading。旧事件不会经过新签名重新录入。替换实例、重放导入或 prospective monitor 的起点属于另一个明确日程或迁移关系。 [原生更新](../../../dogwood/dogwood-language/src/authorize/mod.rs#L517)

回归坏状态为
$$
\Theta_{\Omega}(X)\land A_{\mathrm{new}}\big(X,\Pi_{\rm hist}^{(\mathrm{new})}(X)\big)
                         \land\neg A_{\mathrm{old}}\big(X,\Pi_{\rm hist}^{(\mathrm{old})}(X)\big).
$$
该式使用同一原始提交顺序，不把历史轨迹交给两侧独立选择。一侧拒收签名、另一侧已录入而改变授权的情形在 SubmitDomain 保留。若选择双方准入交集，证书标明交集范围。

### 1.5 分区保义的成立条件与反例

Global 用所有录入点与 `temporal_fields()`。当 $\mathcal K_v\ne()$ 时，相对化守卫 $\mu_v(j)$ 要求历史事件头属于**当前版本**的派生签名，并匹配当前请求的普遍 pin 值。Partitioned 用 $V_j$ 选中的子迹，求值注入 pin 后的未相对化叶。公开 `nonrelativized_temporal_fields()` 给出作者树，须按原生内部执行树同步 `unorder_timepoints` 规范化。空键时默认走 Global。 [相对化](../../../dogwood/dogwood-language/src/event_schema/relativize.rs) · [叶选择源码](../../../dogwood/dogwood-language/src/authorize/mod.rs#L705) · [时点规范化](../../../dogwood/dogwood-language/src/extension/temporal/timepoints.rs)

**定理 1（局部化的充分条件）**。对通过验证的叶，若整个保留前缀在当前签名和严格镜像下满足 $\mu_v(j)\iff \operatorname{key}(u_j)=\operatorname{key}(u_n)$，时间非递减，且时点重编号保持所有值操作，则 Global 相对化与 Partitioned Local 的叶值相同。证明按布尔与绑定行语义同时归纳。窗内锚到当前点之间的所有位置都在窗内，故相对化的前驱阻挡检查与局部直接前驱一致。一般 `since` 的相对化计数等式恰好覆盖局部的每个连续位置。负左部快捷形式经 $\mu$ 守卫的正体在外键点为假。子迹上的 `tp` 经保序重编号，投影去重与求和保持。合成的 count 与 rank 还须在原生可表示范围内。Lean 前端定理以严格递增、类型安全和长度为假设。这里的非递减情形使用上述窗内连续性论证。 [Lean 相对化定理](../../../dogwood/dogwood-lean/Dogwood/Thm/Frontend/Relativization.lean#L56) · [Lean 分区定理](../../../dogwood/dogwood-lean/Dogwood/Thm/Partitioned.lean#L382)

固定同 key、相同子式值及未发生计数回绕时，`Arrival` 下的相对化差异可直接读出。

- `previous` 的局部语义先取最近可见前驱，再测窗。全局重写选窗内最近的 $\mu$ 点。若实际前驱超窗、较远的某点在窗内，全局可以满足而局部为假。
- 一般 `L since W R` 的局部语义要求锚 $j$ 在窗内，并要求所有可见 $j<k\le i$ 满足 $L$。全局计数等式只要求窗内的这些 $k$ 满足 $L$。超窗的中间点可以在任一时间方向。两形式在不满足 $L$ 的某个超窗中间点被漏计时分歧。
- 源码对可证 $\mu$ 限制的 `!X since R` 保留原生连续检查，单节点可避开该漏计。子式若自身分歧，或外层使用取反、`unless`、forbid，最终裁决差异可反向。`Arrival` 编译实装形态，内置快速公理也按该形态选择。

例如同 key 的 `A::data`、`B::data`、`Q::request` 时间为 $0,100,1$，窗口 5s。`previous A` 与 `Q since A` 的 Global 值为真，Partitioned 值为假。时间为 $9,0,10$ 时，Global 的同一正叶在 5s 为真、10s 为假。只用“同体、增大窗”不能约束乱序相对化的正 `since` 或 `previous`。即使时钟单调，旧签名 `B::data` 可在更新后留在 Partitioned 的直接前驱位置而被新 Global $\mu$ 排除。对这种日程逐边编译实际的执行树和投影。

## 2. 统一四级可判定性与完备性

### 2.1 分级与结论

分类输入为 lowering 产物、查询及其整个域契约。分类不只考察叶的语法，也检查时钟、实体和值、Provider、历史日程与外部工作流。一次查询可混用多级子式。整体完备性取所有组合约束都成立的公共域。

| 层级 | 入口与编码 | UNSAT 结论 | SAT 结论 |
|---|---|---|---|
| Tier-0 | $\tau=\emptyset$，对当前一个观测点做代数特化 | 精确头部编码在 $\Omega_0$ 上证明 | 原生单步重放后发布 |
| Tier-1 | 自由叶位与 Provider 上界，附加全域必要引理 | 坏状态到抽象可满足性的保守映射成立时，证明整个声明域 | 候选，并入后续验证 |
| Tier-2 | 有证书的扁平重数、命题自动机或时钟密度完备片段 | 在该片段及声明的数据、部署域上完备 | 精确符号模型，物化重放后发布反例 |
| Tier-3 | 最多 $K$ 个历史槽，精确守卫行与惰性假设核 | 证明 $\Omega_K$，已获得完备界时可升格 | 成功重放给出 $\Omega$ 中反例 |

`ProofScope` 记录查询域、头部和值域覆盖证书、时钟、引擎、观察口径、Provider 契约及长度边界。建议状态为 `Proved(scope)`、`Counterexample(w)`、`SymbolicSat(scope, size, reason)`、`Unknown(reason)`。最后两类不当成重放结果。`ProvedWithin(K)` 是显式有限域的 `Proved`。全域均指 $\Omega$，包含所声明的部署约束。

**Tier-0**。若录入当前点，将通用编码限制为位置 0。$\mathcal Z(\texttt{previous}\,\phi)=\bot$，$\mathcal Z(\texttt{formerly}\,\phi)=\mathcal Z(\phi)$，$\mathcal Z(L\,\texttt{since}\,R)=\mathcal Z(R)$，因为连续区间 $(0,0]$ 为空。`tp` 的 rank 为 0。谓词仍测试当前事件头和 logged 字段。量词、比较、连接与聚合执行单点行规则。单时点 `count_within` 在其谓词匹配当前点时等于 1。归约后的条件可依赖当前 logged 值和 Provider，纯 Cedar 条件缺少表达时保留符号桥接。若当前事件未录入，按第 1 节取外层响应。

**Tier-1**。抽象把每个可观察提升时序槽换成自由布尔，把 Provider 换成类型、失败位及已证同余。可用的轻量引理包括固定主体与可见域上的 `formerly` 窗口包含、原生固定前驱或原生 `since` 的同体窗口包含、同一聚合结果的比较区间包含及互斥。空历史归约只在空历史前提下加入。同一关系中较粗投影的去重基数不超过较细投影的基数。按事件数与按字段值的比较要先证匹配关系相同且每点至多产出一个值。只有贡献非负且聚合前行集随窗扩展包含时，才用 sum 的窗口单调性。Global 重写后的 `Arrival` 引理须另证。时序叶的同名或同动作不建立这些前提。

对每个具体坏状态，抽象需要存在保留策略、错误和掩码观察的符号取值。某个原生构造阶段会出错时，Tier-1 必须覆盖该错误分支。若缺裸 scope 属性、`__extn` 变换、Cedar 域约束或外层阶段会破坏该映射，扩大抽象或缩小并标注证明域。单纯 `as_cedar()` 的结果只覆盖其请求像。自由布尔可选到 `formerly(1s,A)` 真而 `formerly(2s,A)` 假，或同一计数同时大于等于 500 且小于等于 499。这样的 SAT 不提供历史存在性。

### 2.2 裁剪、密度与一般片段的界

对有效执行树定义地平线 $h$。谓词、`tp` 与普通项取 0，否定和绑定沿用子式，合取、析取、比较与算术取子式最大值，聚合取其 where 子式的值。`formerly`、`previous` 取 $w+h(\phi)$，`since` 取 $w+\max(h(L),h(R))$。schema 的 `max_window` 校验单窗，`max_horizon` 校验作者树的嵌套地平线，未设二者时默认单窗 24h。运行端没有据此自动删除历史。计算优化界时用被求值的实际树。若 Rust 窗允许 `i64::MAX`，其有效正 reach 为 $2^{64}-1$，因为正向差值饱和为上限。嵌套相加用数学整数，最后限于可表达时间戳总跨度。 [窗口配置](../../../dogwood/dogwood-language/src/event_schema/ast.rs) · [地平线证明](../../../dogwood/dogwood-lean/Dogwood/Thm/Horizon.lean#L477)

**定理 2（裁剪和密度）**。对非递减的观测序列，若仅观察时点身份和顺序，且宿主及历史投影对该裁剪封闭，则保留 $s_j\ge s_n-H$ 的后缀足以求出地平线至多 $H$ 的查询。窗内的锚和 `since` 全部中间位置仍保留。被删的唯一前驱原本也不落窗。对树归纳，依赖的其余位置均在各子式的剩余 reach 中。删去前缀后保序重编号，父子绑定及聚合投影保持。混用裸 rank 与普通数字时需要保义证明或保留原偏移。乱序模式禁用这个裁剪。

在每 tick 最多 $d_0$ 个**录入事件**的契约下，单条已含当前点的迹有至多 $d_0(H+1)$ 个保留点。故完备历史界为 $K_{\rm complete}=d_0(H+1)-1$，`StrictTicks` 取 $d_0=1$。每分区密度只界定该分区，当前调用限额也不自动界定全部历史事件种类。双历史查询需覆盖两个所需后缀的原始提交并集，在可删除双侧不可观察提交且时间与日程保持时可用两边的历史界之和。涉及历史裁决的工作流还要为各被读前缀分别证明裁剪闭包。只能在给定 $K$ 解出的查询属于 Tier-3。

**命题自动机（Tier-2）**。对无数据绑定、无 `tp` 观察且无聚合的有限命题时序树，把每点标为可见位、原子真值向量和有限时间标签。固定当前请求环境。在非递减整数时钟上先裁至 $H$，标签用 $0,\dots,H$ 的相对 age。逐子式保存有限状态。`formerly` 保存其子式的见证 age 位集，按增量平移并丢弃超窗位，再添当前匹配。`since` 维护右锚 age 位集，左部为假时清除旧锚，再加入当前右锚。`previous` 先读取最近可见点的子式值与时差，再更新。验证时钟序、末点唯一与必要的有限宿主状态。在原始 `i64` 乱序模型的命题片段可用绝对时间位集保存所有仍合乎顺序的锚，按窗测试输出，无 age 淘汰。构造有限自动机 $Q$ 后，最短接受路径无重复状态，事件数至多 $|Q|-1$。保留原可实现原子字母，消环须符合宿主契约。建议 Phase 3 将此界用于逐事件求解，状态数可接受时再直接构造自动机。

**定理 3（一般无界片段不存在可计算的完备迹长界）**。在可同 tick 放置任意多事件、数据 ID 域无限的数学模型中，良构数据绑定加窗已能编码一阶有限模型满足性。把域元素记录为 `Domain::data{x}`，二元关系事实记录为 `Rel::data{x,y}`，当前使用独立事件头。翻译 $D^*(x)=F_{1s}\texttt{Domain}\{x\}$、$R^*(x,y)=F_{1s}\texttt{Rel}\{x,y\}$、$(\exists x.\psi)^*=\texttt{exists}\,(x:\text{String}).(D^*(x)\land\psi^*)$。用否定表示全称和析取，另要求域非空。所有事件置于同一秒，正守卫提供有限绑定。反向从当前窗取域与该域上的关系，公式按结构保义。若存在可计算的完备长度界，固定长度后只需枚举事件头和字符串位置的相等划分即可判定有限模型满足性，违背 Trakhtenbrot 定理。这个无界结论与机器资源上限和已给定的宿主界分开。 [有限模型满足性定理](https://arxiv.org/abs/2104.14445)

### 2.3 扁平重数及整数锥槽界（Tier-2）

**提取条件**。每个观测特征只对单个历史事件与固定当前环境求值。只使用当前锚的窗口、出现性、按 `tp` 的计数以及每点至多一个贡献值的 `sum`。接受 `count_within` 的 `(tp)` 和 `sum_within` 的 `(x,tp)`。保留当前点的独立同类贡献。跨点连接、多时点分组、嵌套窗口、`previous`、连续性及跨事件资源限制走逐事件编码，除非另有保义证书。按值 distinct 属于另一特征。复制同值始终只产生一个不同值。只给不同桶的基数变量不足以保持跨桶去重。有限枚举值域可对每个值建立共享存在位，其余使用逐事件路径。

用第 2.2 节的有效窗端点划分当前 age 的整数桶 $I_b$。允许 `Arrival` 时可设永不落窗的桶。每个代表槽 $\ell$ 选事件 $\xi_\ell$、桶 $b_\ell$、重数 $m_\ell\in\mathbb N$。$m_\ell>0$ 要求代表合法，同桶内复制其载荷、重新分配允许 tick 后保持所有贡献与录入约束。对各指标 $a$，$p_{a\ell}$ 表示代表在相应窗口、可见域和谓词中匹配，$x_{a\ell}$ 是单次匹配的有符号 Long 贡献，缺值或非 Int 贡献为 0。下标 0 在本节专指当前点。
$$
\begin{aligned}
N_a&=[p_{a0}]+\sum_\ell\operatorname{ite}(p_{a\ell},m_\ell,0),\\
Z_a&=\operatorname{ite}(p_{a0},x_{a0},0)+
          \sum_\ell\operatorname{ite}(p_{a\ell},m_\ell x_{a\ell},0),\\
B_{\mathrm{exists},a}&=[N_a>0],\qquad
\mathrm{Count}_a=N_a,\qquad \mathrm{Sum}_a=\operatorname{clamp}_{64}(Z_a).
\end{aligned}
$$
StrictTicks 按桶约束 $\sum_{b_\ell=b}m_\ell\le |I_b\cap[1,s_n-\mathrm{i64MIN}]|$。允许同秒时相应交集从 age 0 开始。若每 tick 允许 $d_0$ 个点，则用容量 $d_0$ 乘可用 tick 数，并在含当前点的桶减去当前占用。无密度界时，启用的桶只要求存在一个可用 tick。更复杂容量须编码其充分复原条件。

**防回绕。** 对待求历史声明整数上界 $M_{\rm phys}$，保证 $\sum_\ell m_\ell\le M_{\rm phys}$、$M_{\rm phys}+1\le\mathrm{i64MAX}$。对用单个 `Vec<Event>` 保存且已含当前点的序列，可取 $\lfloor\mathrm{isizeMAX}/\operatorname{size\_of}(\mathrm{Event})\rfloor-1$ 作为历史点数的物理上界。可以使用覆盖该运行剖面的宽松上界，例如 $2^{62}-1$。多边查询分别界定受约束的日志或投影，共同原始提交长度另列。每个标准单点计数至多为 $M_{\rm phys}+1$，因此用非负整数总和。若省略长度约束同时输入 `as i64` 的模转型，$m=2^{64}$ 会同时满足存在性与 Count 等于 0。实际物化另受 $M_{\rm replay}$、字节与执行预算约束。Tier-3 展开的多列投影行数可能大于事件数。对能实际完成的原生运行，非零大小的 `Vec<Row>` 行数也在可表示域。超出行或求值资源的理论模型不能签发为原生结果。 [原生 Trace](../../../dogwood/dogwood-language/src/interpreter/value.rs#L1240) · [Rust Vec 容量约束](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.with_capacity)

任意 $x\in\mathrm{i64}$ 的位 $d_t$ 允许将乘积编码成 LIA。常数贡献直接用常系数乘法。
$$
m x=\sum_{t=0}^{62}2^t\operatorname{ite}(d_t,m,0)
       -2^{63}\operatorname{ite}(d_{63},m,0).
$$

**定理 4（有符号联合槽界）**。固定当前环境。每种合法历史事件定义整数贡献列 $g\in\mathbb Z^d$，分量包括 1、桶或各可重放容量组的计入位、全部局部出现与计数位、全部整数贡献。记 $\Delta\ge\max_g\|g\|_\infty$，$\Delta\ge1$。在符合提取条件的片段，联合公式可精确限制为
$$
J=2d\left\lceil\log_2(4d\Delta)\right\rceil
$$
个非负整数重数槽。保留常数 1 分量使总长度和 $M_{\rm phys}$ 检查保持，保留容量分量使跨窗的合规时间分配保持。

证明取保持总贡献向量的最小支持集。若有 $s$ 个正列，其 $2^s$ 个子集和最多占 $(2s\Delta+1)^d$ 个整数点。发生碰撞时，消去交集后得到两个和相等的非空不交子集，非空由 1 分量保证。从一侧减去其最小正系数，把同量加到另一侧，保持总向量并缩小支持。故 $2^{s/d}\le 2s\Delta+1$。令 $L=\lceil\log_2(4d\Delta)\rceil$，在 $s=2dL$ 时指数已超过右侧，随后两侧的比值递增。反向从每个正槽复制合法代表，按照容量分配时间，构造相同的全部聚合输入。由此两方向成立。 [整数锥 Carathéodory 界](https://www.sciencedirect.com/science/article/pii/S016763770500115X)

只含存在与计数时，最多 $|\{I_b\}|2^q$ 个槽即可，其中 $q$ 为局部匹配位数。仅比较字面阈值时，令 $B=1+\max(\{0\}\cup\{\text{阈值}\})$，每格重数截为 $\min(m,B)$。受截断的指标在截前、截后均至少为 $B$，故保持全部比较，得到完备历史界 $\min(M_{\rm phys},B|\{I_b\}|2^q)$。若全部事件按互斥谓词分组，且每个组与桶的**完整贡献列恒定**，则每个非空组桶一槽。动作互斥本身不能推出恒定 sum 贡献。例如同一谓词允许值 2 或 3，求和恰为 5 需要两类代表。计数 500 在典型单桶固定贡献组只用一个槽。一般摘要规模为 $\mathcal O(64Jd)$ 加代表事件约束。若数据域可判定，可在 SAT 模型的总重数上界内二分求最短迹，得到当前公式的可计算完备界。求解域上限与重放上限仍独立。

### 2.4 有界精化（Tier-3）

下界令 $|\tau|\le K$ 并用第 3 节逐事件编译，可按证书提高 $K$。设 $Q(\vec b)$ 是坏状态的布尔主问题，$\Theta(X,\vec b)$ 包含共同原始请求、实体、阶段、两侧历史投影与时序位定义。对主赋值 $\beta$，子问题为
$$
\Theta(X,\vec b)\land\bigwedge_a \lambda_a,\qquad
\lambda_a=\begin{cases}b_a & \beta_a=1\\ \neg b_a & \beta_a=0.\end{cases}
$$
对 UNSAT 假设核 $C$ 学习 $\bigvee_{\lambda\in C}\neg\lambda$。若子查询固定了具体请求、实体、Provider 快照或 $K$，冲突子句带相应条件，或先证去掉固定前提依然 UNSAT。仅传同一组叶位给两侧自由请求求解会丢失相关性。超时、未验真 SAT 与解码失败不生成阻断子句。逐个删去核文字并复查 UNSAT 可求包含极小核，存在未知删减查询时只称已验证核。目标域及理论签名进入缓存键。有限 $q$ 位主问题和可判定精确理论下，每个冲突排除当前赋值，至多 $2^q$ 次候选。若理论仅约束 $\Omega_K$，该收敛证明只在 $\Omega_K$ 成立。

## 3. dogwood-symcc 编码、耦合与原生重放

### 3.1 固定版本与公开组合入口

单进程默认依赖 registry 的 `cedar-policy = "=4.14.0"`、需要 core 时的 `cedar-policy-core = "=4.14.0"`、`cedar-policy-symcc = { version = "=0.8.0", features = ["experimental"] }`，以及本地 Dogwood。`symcc 0.8.1` 精确依赖 Cedar 4.14.1。本地 `cedar` 开发树为 Cedar 4.15.0 与 symcc 0.9.0，`cedar-owl` 的 lockfile 使用 registry symcc 0.9.1 与 Cedar 4.15.0。Cargo 对同源兼容主版本统一解析，固定 4.14.0 与 4.15.0 无交集，改依赖别名也不消除冲突。使用独立 manifest、lockfile 和进程时，可传带协议版本的 Cedar EST JSON、schema、UID、实体父边、槽位与源位置映射。跨 Cedar 版本发布证明须另证所用子集保义。 [Dogwood Cargo](../../../dogwood/dogwood-language/Cargo.toml) · [registry 元数据](https://index.crates.io/ce/da/cedar-policy-symcc) · [cedar-owl lockfile](../../../cedar-owl/Cargo.lock) · [Cargo 解析器](https://doc.rust-lang.org/cargo/reference/resolver.html#semver-compatibility)

对每个 `RequestEnv`，用 0.8.0 的 `CompiledPolicySet::compile(&PolicySet, &RequestEnv, &Schema)`。Cedar 规则与层级验证条件保留 `symcc` 的原生编译结果。公共 `WellFormedAsserts` 可读取 `asserts()` 与 `symenv()`。纯 Cedar Term 扩展复制断言，附加 Term 后调用 `check_unsat_raw(Asserts, &SymEnv)`。该接口返回 UNSAT 布尔结果。`check_sat(&WellFormedAsserts)` 返回可选 `symcc::Env`。该断言对象没有公开的任意断言构造器。常规接口和 `CompiledPolicySet` 使用各版本的真实 schema。

同基础 schema 的策略比较可构造联合增广 schema，并把属于各版本的提升位重命名。联合编译必须保留原运行时可观察的上下文，包括 whole-context 读值。验证器会拒绝在含提升叶的集合中读取完整上下文。Provider 记录的每个版本投影也必须保义。不同基础 schema 改变实体、类型或动作空间时，使用各自的 Cedar 块，通过同一原始请求与实体记录的两个构造映射加等式。`WellFormedAsserts` 的多策略输入要求共享同一个 `SymEnv`。独立环境可在一个 SMT 查询中改名连接，或按有限共同请求做分治。多块连接须整体改名 datatype、构造器、selector、常量和函数，创建一次共享逻辑前言。相应证书不能从“两边分别 SAT”推出。 [0.8.0 编译入口](https://docs.rs/cedar-policy-symcc/0.8.0/cedar_policy_symcc/struct.CompiledPolicySet.html) · [上下文读取验证](../../../dogwood/dogwood-language/src/validate.rs#L62)

### 3.2 JoinedProxySolver 的精确契约

本节核查 registry 0.8.0 的 `src/lib.rs`、`src/symcc.rs`、`src/symcc/{solver,encoder,decoder}.rs` 与 `decoder/sexpr.rs`。下列契约约束同进程代理。

| 检查点 | 0.8.0 的行为与实现要求 |
|---|---|
| 公开接口 | `CedarSymCompiler::new(solver)` 接受 `S: Solver`，提供 `solver_mut()`。`smtlib_input` 返回 `&mut (dyn AsyncWrite + Unpin + Send)`。`enable_models`、`check_sat`、`check_sat_with_model` 的 Future 带 `Send`。可以先缓冲编码，再于查询回调末尾拼接。 |
| 变量与 selector | 请求根在 `SymEnv` 中的内部名为 `principal`、`resource`、`context`，action 在 RequestEnv 固定。编码器用 `; "context"` 等注释标出变量 ID，下一条 `declare-const` 将其映射到该脚本的 `tN`。函数为 `fN`，实体 sort 为 `EN`，record 为 `RN`。record selector 为 `R{n}_a{j}`，$j$ 是该 record 的有序字段下标。按照 `TermType::Record` 的 BTreeMap 与实际 sort 定位，不用固定的编号猜测，也不拆分字段名注释。 |
| 根缺席与短路 | 未引用的根可能不会编码。断言含字面假时 UNSAT 可直接返回。断言全为真时，proof 路径直接返回 false，model 路径直接返回默认解释，两者均不调用代理求解回调。提交前用新鲜类型锚确保根和附加项出现在脚本。仅在实际执行了对应 frame 的查询时更新候选、模型或核。 |
| 原生模型解码 | 先用自身 S-expression 解析器读取整个模型，再按 `IdMaps` 找已知符号。只跳过结构合法的未知零元和一元 `define-fun`。未知二元函数定义会报 `UnexpectedModel`。过大的整数或解析器不支持的记法可在跳过之前报错。返回给原生解码器前，按声明归属用独立解析器过滤扩展项，并保留 Cedar 所依赖的模型定义。已知项应保持可解码的实际 sort 与取值。 |
| 取值与作用域 | `get-model` 不保证包含由 `define-fun` 得出的别名值。对时间、重数、跨侧投影、位置和扩展实体等见证项，在同一次 SAT 后执行 `get-value`。`LocalSolver` 隐藏 stdout，通用 `Solver` 也无此方法。需要自持 cvc5 会话或显式扩展后端接口。只使用简单并确实出现在 `get-model` 的声明常量时，可直接委托 `LocalSolver`。 |

**默认全功能协议。** Phase 2 的同 sort 约束优先走 `check_unsat_raw`。Phase 3 在需要 LIA、ADT、联合模型或假设核时采用无 fork 的脚本缓冲代理。最小代理的行数只覆盖转发，完整协议包含锚定、类型核对、frame 隔离、模型取值和失败处理。

1. 取公开 Cedar 断言与其 `SymEnv`，对每个共享值 $e$ 增加同 sort 的新鲜 `TermVar` 与断言 $\operatorname{anchor}_e=e$。用新鲜布尔真锚确保即使 Cedar 基础为恒真仍触发编码。新鲜锚只延伸模型，不限制原变量。借 `check_unsat_raw` 进入代理的 `check_sat` 回调。基础为字面假时，任何只增加合取的扩展仍不可满足。需要析取外层失败的查询先按 $G_v$ 分支，禁止用已短路的 Cedar 断言替代整个外层失败支。
2. 代理收集完整 Cedar 前缀，验证唯一的根或锚声明、引用的 selector 及 sort，再追加 Dogwood 扩展的声明与桥接等式。扩展符号使用保留前缀，例如 `dw_q<id>_`，并与 `tN/fN/RN/EN/Option` 及所有当前符号核对无冲突。对合并的 Cedar 块做按作用域的 token 重命名。只引用编译计划登记的锚。字面代码、字符串、注释和 binder 使用独立词法分支。
3. 默认每个生成的 Cedar 查询从 `(reset)` 开始。raw 路径不会调用 `enable_models`，代理在 reset 后、声明前自行设置所需模型、增量与假设核选项。声明基式和扩展后只发一个 `check-sat` 或 `check-sat-assuming`。复用 CEGAR 会话时先捕获并冻结已验脚本，保持增量 frame 的 base、局部假设与学习子句的生命周期。`get-value` 和 `get-unsat-assumptions` 在该次检查结果有效时读取。reset、pop 或新检查结束这组结果。使用 `ResetMode::Comment` 只适合每查询有独立求解会话。协议错位时弃置该 frame。 [cvc5 假设核 API](https://cvc5.github.io/docs/cvc5-1.4.2/api/c/types/cvc5.html)
4. 代理独立保留扩展的 ground 投影。标准 `check_sat(&WellFormedAsserts)` 且所有所需根已出现时，可把过滤后的原生模型交回 symcc 进行 `Env` 提取。`check_unsat_raw` 路径的结果不具有这个公开提取接口，代理在此路径从已声明 witness packet 读取请求、原始事件和实体记录。两条路径都验证具体 head 投影与符号 head 一致。原生 `extractor` 会按 Cedar 表达式足迹修剪祖先函数，复用该提取器时不能指望它保留只在附加 SMT 中出现的实体、边或值。扩展用到未保足迹时要显式建模并重新验证，或返回未知。

这些契约已经有正反探针。简单 0/1 元扩展随 Cedar 模型成功解码，二元定义和超过 `u128` 的数值分别触发模型结构错误与词法溢出。定义的别名未出现在 cvc5 模型。恒真 Cedar 查询跳过代理，在 raw 路径加新鲜 Term 锚后进入预期 frame。由此采用“无 fork、两种模型路径”的最小实现，撤销“任意额外声明可直接穿透解码器”的假定。 [symcc 0.8.0 源码发布包](https://docs.rs/crate/cedar-policy-symcc/0.8.0/source/)

### 3.3 强类型值、实体足迹及后备

对通过像保真检查的路径，按 `event_signatures()` 提取事件身份、字段路径和类型，以每种事件头的 `Option<TermType>` 表示。这保留缺席位及可读取字段的类型。父记录的存在和形状要约束子路径，不能独立选择各叶后制造无父对象。必需位按原生的动作 schema 路径规则推导，或对确定值调用 `check_event_conformance`。可观察的整个对象、额外 logged 键或联合类型不能被无条件投影丢弃。原始 `Value` 的 `dom_eq` 与结构相等区别如下。

- Bool、Long、String、Entity 使用带标签的真值、`bv64`、精确字符序列与类型/EID。Decimal 合法文本按 $10^4$ 定点有符号 64 位值比较。原生允许比较的不可解析 Decimal 保留文本等价分支。
- 数组的域相等是去除 Null 后的双向元素包含。对象的域相等是去除 Null 后按键与值的双向包含。原始数组保留顺序、重复和显式 Null，供 Provider 观察。可选字段编码中的 None 与原始 Null 仍需分清。
- 时序路径从原始值逐段读。向 Cedar 转换时，`__extn` 的精确对象形状可能被识别为扩展值，普通记录和集合丢弃 Null 成员。已实测原始 Record 通过运行时请求检查后因被转成 Duration 而触发 Cedar 读取错误。验证后的策略也能对裸 scope 读取必需属性并报错。两项均属于原生语义，只有经过明确证明的输入剖面才可排除。

Cedar 原生路径复用符号实体 footprint、无环和传递性约束及 Option 错误传播。时序 `ScopeField` 从**供给的** raw $E$ 读取。只有原始实体、属性缺席状态和转换结果可以一一对应时，才共用同一个 attrs 函数项。普通调用方 Event 实体只携带 attrs 和直父边。对新引入的关系观察补齐足迹和模型投影，Cedar 已有的 proof 不自动覆盖外部附加约束。

对封闭类型无法证明保真的输入，采用保守抽象、显式标注的数据界精确后备，或求值未知。精确后备可以按深度递减声明标签联合值。数组用带在场位的有序有限槽，对象用有限键值槽并约束活跃键互异，`dom_eq` 编译为两向有限匹配。枚举有限原始输入并用同版 native head 构建与 Cedar 求值可作参照实现。若使用有界实体图，以实际直边和 UID 在场位建立图，经有限闭包或原生构建核验。只有在这个后备域才引入实体数量界，常规请求走已有 Cedar 层级约束。

发送给 cvc5 的脚本可用 `ALL`，生成器保证实际公式无自由量词。受界的载荷、数据类型和字符串可展开为有限布尔/BV 问题，ground UF 应用通过同参同值约束消去，整数重数使用 LIA。Cedar 的原生 Set、ADT、字符串约束保留支持边界，不能统称为一个包含所有算子的 `QF_UFBVLIA`。上游字面 SMT String 的码点上限为 U+2FFFF。超出时使用显式有界 Unicode scalar 编码、已证有限等价类或未知结果。只有对已支持的值和实体域才能说符号判定完备。 [Dogwood 值与相等](../../../dogwood/dogwood-language/src/interpreter/value.rs#L21) · [Cedar 转换](../../../dogwood/dogwood-language/src/api.rs#L2932)

### 3.4 无量词逐事件编译表

分配 $K$ 个历史槽和固定末端槽 $n$，用活跃前缀位 $h_j$ 记提交在场，用 $o_j$ 记录入。两者按第 1 节区分。每侧以自己的 $V_i$ 与 $s_i$ 编译执行树。设 $S_{64}(x)=\max(-2^{63},\min(x,2^{63}-1))$，定义
$$
\begin{aligned}
W_w(i,j)&=V_j\land j\le i\land 0\le S_{64}(s_i-s_j)\le w,\\
P(i,j)&=V_j\land j<i\land\bigwedge_{j<k<i}\neg V_k,\\
\operatorname{rank}(i)&=\sum_{j<i}[V_j].
\end{aligned}
$$
时间差用先符号扩展到 65 位、减法后裁剪的编码。若 $w<\mathrm{i64MAX}$，可直接测 65 位差是否在闭窗内。$w=\mathrm{i64MAX}$ 时所有非负差均落窗。`WithinSpec::Concrete` 执行正数、单位换算和窗口上限检查，残余参数报前端错误。`tp` 读可见位置 rank 转成 `i64`，同秒的不同录入点仍有不同 rank。作者时点变量排序和算术按原生 pass 处理，Global 合成的顺序比较保留。

编译器分别返回部分项 $D_i(t,\rho)$、布尔值 $B_i(\phi,\rho)$ 和守卫关系 $R_i(\phi,\rho)$。关系行 $(g,\eta)$ 带守卫 $g$ 与新增绑定 $\eta$。成功但不生产列时返回单空行，失败返回空集。所有范围与绑定候选在 AST 上展开。$\rho$ 中当前请求环境固定，$\rho\oplus\eta$ 为扩展绑定。

| 构造 | 编码 |
|---|---|
| 字面量、变量、路径、数组 | 按标签构造值。裸变量查询词法环境。请求上下文项以及 scope／属性项读取当前环境。属性路径不跨非对象中间值自动解引用。数组要求元素均解析。当前 lowering 拒绝作者时序数组字面量，动态数组值照常可读。 |
| `Predicate`、`Wildcard` | 首先匹配事件头。每个命名路径必须在场。通配符只要求在场。未绑定裸变量生产值，已绑定变量与同一原子中重复出现的裸变量按域相等测试。其他实参用输入 $\rho$ 解析，不能读取同一原子刚生成的非裸项绑定。$B$ 检查关系非空。 |
| `tp(x)` | 未绑定或已绑定值等于 rank 时成功，$R$ 返回该列。$B$ 只返回守卫值。 |
| 比较与算术 | $R$ 中 `==` 恰有一侧为未绑定裸变量、另一侧解析时生产绑定。其余是布尔过滤。等与不等要求两侧均有值，后者取域相等的否定。顺序比较还要求整数。启用算术 feature 时 `+ - *` 每节点计算后分别裁剪为 `i64`，缺少 Int 操作数返回无值。 |
| `&&` | $R$ 自左向右，在每个左行扩展环境内求右行，兼容共享列后合并，守卫相合。$B$ 仅当左树是直接 `Predicate` 时将绑定传入右式，其余按两侧布尔值短路。保留 AST 结合顺序与求值模式。 |
| 内部 `Or`、`!` | 内部 `Or` 在 $B$ 上析取，在 $R$ 上取并。`!φ` 计算 $\neg B_i(\phi,\rho)$，关系版按这一结果过滤，不输出绑定。 |
| `exists (x:T)` | 先遮蔽外层同名变量，再编译体的 $R$。$B$ 取非空，$R$ 投影去掉 $x$ 并按域值去重，其他列可传递。类型用于验证和符号 sort，不枚举无限值域。 |
| `formerly w φ` | $B$ 析取所有 $W_w(i,j)\land B_j(\phi,\rho)$，$R$ 将 $W_w(i,j)$ 合取到 $R_j$ 的守卫并取并。包含当前点，无隐式时点列。 |
| `previous w φ` | 用 $P(i,j)\land W_w(i,j)$ 替代以上窗口守卫。先决定唯一直接可见前驱，再测窗。 |
| `L since w Rpt` | $B$ 对窗内锚 $j$ 测 $B_j(\mathrm{Rpt},\rho)$，并对 $j<k\le i$ 的所有可见位置测 $B_k(L,\rho)$。关系版对 $R_j(\mathrm{Rpt},\rho)$ 每个锚行 $\eta$ 测 $B_k(L,\rho\oplus\eta)$，输出守卫后的锚行。连续段的左式不额外测窗。 |
| `Count`、`Sum` | 遮蔽 `for` 的局部绑定，求体的关系并投影到按声明排序的列，随后按下式去重及聚合。 |
| 前端节点 | 未展开的 `Call`、`SigilRef`、`Refine`、参数、绑定器或窗口替换进入此层均报前端不变量错误。 |

令投影后的候选为 $(g_j,\vec v_j)$。先计算
$$
u_j=g_j\land\bigwedge_{l<j}\neg(g_l\land\vec v_l\equiv_{\rm OptDom}\vec v_j),\qquad
\mathrm{Count}=\sum_j[u_j],\qquad
\mathrm{Sum}_x=S_{64}\!\left(\sum_j\operatorname{ite}(u_j\land\mathrm{isInt}(v_{j,x}),v_{j,x},0)\right).
$$
投影比较包含列的在场位。未绑定或非 Int 的求和列贡献零。Rust 求和用 `i128` 累加，终值裁剪一次。Count 按成功执行的行数解释，见第 2.3 节。即使同槽出现多个绑定列，一般关系行也没有可相乘的“重数权”。同一时点选取与两个独立时间点选择必须分别处理。只在通过扁平提取的聚合路径使用 §2.3 重数。静态前端校验正生产者先于消费，局部遮蔽、`for` 范围与 `since` 锚绑定，保证有限符号行。对项、布尔和关系作同时结构归纳，得到执行到达时 $b_\ell\leftrightarrow B_n(\phi_\ell,\rho_0)$。

Cedar 的布尔编译保持 `Option<Bool>`。`&&` 在左 false 时跳过右项，左错则错误，左真时取右项。`||` 与条件表达式保留相应短路。Cedar 64 位算术溢出返回错误，Dogwood 时序算术按本表裁剪。若有 $p$ 个独立时间点选择，行数最坏为 $(K+1)^p$ 级，通用投影比较为 $\mathcal O(M^2d)$，$M$ 是候选行数。选择扁平链接、冻结当前请求和复用无自由绑定的子式 DAG 可避免不必要的扫描。 [Rust 求值器](../../../dogwood/dogwood-language/src/interpreter/eval.rs) · [绑定安全](../../../dogwood/dogwood-language/src/extension/temporal/check.rs) · [时序 AST](../../../dogwood/dogwood-language/src/extension/temporal/ast.rs)

### 3.5 Provider 三层模型

对每个提升字段 $j$ 记录实际实现身份 $I_j$，包括声明、resolver、脚本、方法链、类型和 feature 的可影响部分。对调用参数保存原生可观察的表示，包括 Null、数组次序及可观察的文本。方程 $F_{I_j}(\operatorname{Args}_j(e))=(\operatorname{status}_j,\operatorname{value}_j)$ 同时连接外层错误、类型校验和 Cedar 槽。方法链的参数与输出均按真实类型转换。

1. **精确已知模型。** 常量实参、固定具体请求或已验证的有限表／电路使用真实函数值。常量实参仍需确认实现与执行环境固定且无隐藏输入。当前 Provider 执行器在 Dogwood 私有模块下。工程可用原生 Authorizer 与委托式引擎捕获当前请求输出或阶段错误，或采用已经证明的模型。不得依赖未导出的 Rhai 调用入口。
2. **契约上界。** 对已证明确定性的实现，以打包实参的一元 UF 或 Ackermann 同余关系表达相同 $I_j$ 与等价实参得到同一结果。输出类型和可能失败位服从已知契约。跨版本不会仅凭同名 Provider 共享结果。行为随外部状态改变时，将状态／快照纳入输入，或对各次使用独立自由输出。该层的 SAT 只给候选，UNSAT 的域为该契约覆盖的全部实现。
3. **点级精化。** 以具体实参在同版运行环境观测值或失败。确定性得到保证时，加入 $\operatorname{Args}=\vec a_0\Rightarrow F_{I_j}(\vec a_0)=r_0$，不得阻断其他实参。外部服务无法重放时保留未知，或在经声明的响应快照域内重放。重放均核验外层错误和最终裁决。 [Provider 字段](../../../dogwood/dogwood-language/src/api.rs#L424) · [ProviderResolver 契约](../../../dogwood/dogwood-language/src/engine.rs#L829)

### 3.6 具体化与验真

循序执行以下步骤。输出见证类型包含共同原始提交序列 `Vec<dogwood_language::Event>`、部署日程、实体附录、Provider 标识、逐边观察结果和最终的原生诊断。

1. 从同一 SAT frame 的 ground 投影解码活跃位、原始动作 ID、时间、原始记录、scope、实体直父边与 Provider 取值。实体 UID 保持类型名与原始 EID。检查值的 sort、范围、声明归属和共享头部等式。不能解释的模型先重新取值。
2. 逐事件模型保留提交顺序。重数模式按桶时间顺序及槽 ID 排列代表。严格时钟为每份副本分配桶内最早可用的不同 tick，其他模式服从该桶密度，同秒按槽 ID 排序。当前点固定追加一次。时间用宽整数构造，最后检查 `i64` 可表示。若 $m_\ell=10^6$ 等使总数超出 $M_{\rm replay}$，或超出内存、序列化或执行预算，先尝试在同一域求更小的总重数模型。仍超预算则返回 `SymbolicSat` 或 `Unknown` 及所需长度、槽数据和未重放原因。符号存在证明只在精确摘要的数学域中成立。
3. 用 `Event::builder_for` 及 `timestamp`、`principal_for`、`resource_for`、`entity_for`、`parents_for` 恢复原始记录。分开写 `logged_field` 和 `request_context_field`。scope 构造器会预填 caller 字段，按模型恢复。涉及缺席形状、坏数据或精确原始载荷时，选可无损表示的原生接口并复核读回。不能构造的输入超出所用具象化域。`LoweredPolicySet::decision_request` 或委托式 `PolicyEngine` 可收集实际生成的 Cedar `Entities`，它们来自原始 UID、属性和直父边。实体构建错误见证保存原始记录与错误。
4. 给每侧启动原生 `Authorizer`，应用相同 mirror、partition、feature、Provider 和版本日程，按索引调 `submit`。核验事件实际入库与对应时钟。检查错误拒收的提交、保留历史、所有目标前缀和最终裁决。只在叶验证需要时记录内置 TemporalEngine 的真实槽值，记录器逐项委托其 API。比较判定采用 $A^{\rm raw}$ 或将原生输出按 $A^{\rm strict}$ 包装。再以相同数据求出被检验的语义谓词，包括摘要区域、隔离关系与工作流条件。
5. 仅对通过这些验证的候选输出 `Counterexample` 或 `VerifiedWitness`。无法重放是模型、配置或资源证据，返回 `EncodingMismatch`／`Unknown` 或保留数学域内的 `SymbolicSat`。同一模型在各边的实体及请求投影不一致也触发核验失败。

**定理 5（验真的健全性）**。固定版本、$\Omega$ 和语义口径，每个被签发见证都在原生重放中满足其报告的公式。逐事件精确模型直接保持槽值。重数精确模型按定理 4 保持全部贡献和时钟容量。语义保义还需通过原生头部构建与阶段核验。已签发结果的正确性依赖重放检查，求解器 SAT 单独不提供原生结论。 [事件构建 API](../../../dogwood/dogwood-language/src/interpreter/value.rs#L531) · [公开决策请求构造](../../../dogwood/dogwood-language/src/policy_set.rs#L1152)

### 3.7 高层验证 API 矩阵

令 $\Theta_\Omega$ 含域、共享提交、各边投影及所选分析层的约束。下面的性质以相应坏状态公式 UNSAT 为成立条件。$\mathrm{Reach}_{r,\ell}$ 要求当前步已到达时序计算且规则 scope 在 Cedar 中成立。规则中的具体读取位置另用第 5 节的 `Read`。

| API | 检查的 SMT 公式 |
|---|---|
| `check_never_errors(P)` | $\Theta_\Omega\land\mathrm{Err}_P$ |
| `check_always_allows(P)` | $\Theta_\Omega\land\neg A_P$ |
| `check_always_denies(P)` | $\Theta_\Omega\land A_P$ |
| `check_implies(P,Q)` | $\Theta_\Omega\land A_P\land\neg A_Q$ |
| `check_equivalent(P,Q)` | $\Theta_\Omega\land(A_P\oplus A_Q)$ |
| `check_disjoint(P,Q)` | $\Theta_\Omega\land A_P\land A_Q$ |
| `check_temporal_satisfiable(P,r,ℓ)` | $\Theta_\Omega\land\mathrm{Reach}_{r,\ell}\land b_\ell$ |

最后一项 SAT 说明叶可真，UNSAT 表示永假或不可达。额外检查 $\Theta_\Omega\land\mathrm{Reach}_{r,\ell}$ 区分两者。普通验证的 SAT 进入反例验真。策略等价只比较所选 Allow 集，诊断等价另比较 $\mathrm{Err}_P\oplus\mathrm{Err}_Q$。`check_no_new_access(new,old)` 调用 `check_implies(new,old)`。`check_access_not_granted` 检查策略与禁止目标的允许集不交。空域单独报告。逐前缀错误或工作流查询需要约束各前缀的当前环境与历史投影。

## 4. dogwood-owl 五维时序分层抽象

### 4.1 观察与同轴建树

分治环境 $\varepsilon=(T_P,a,T_R)$ 上，$\Omega$ 为该环境的共同具体域，$T\subseteq\Omega$ 为求摘要的目标集。正常访问取 $T=\{X:A_P(X)\}$，周界摘要可改为已授权的越界集。将观察坐标分为主体 $P$、动作 $A$、资源 $R$、上下文 $C$、时序 $T$ 五族。每族可含多个坐标。固定 action 的环境中动作坐标可退化为单节点。用有限乘积
$$
\mathcal L=\mathcal L_P\times\mathcal L_A\times\mathcal L_R\times\mathcal L_C\times\mathcal L_T
          =\prod_{k\in I}\mathcal T_k .
$$
$\mathcal T_k$ 是有限有根树，顶元指称 $\Omega$，每条边满足子节点指称包含于父节点，各兄弟指称互斥。观测在域内有定义。缺席属性或阶段未到达的值归入单独的缺值类。节点的结构祖先序用于工作队列，语义上允许暂时保留空或等价节点。语义剪除和折叠需要全域空集／等价证明。给定观察映射 $f(X)$，对集合可用 $\alpha(S)=f[S]$、$\gamma(B)=f^{-1}[B]$，有 $\alpha(S)\subseteq B\iff S\subseteq\gamma(B)$。摘要的逐坐标指称都在**同一** $X$ 处求交。

主体、资源和上下文从非提升 Cedar 条件提取静态谓词，采用等值分支、已证嵌套 CIDR 或独立极性布尔维。实体归属分支需要父系互斥证据。Cedar 一般祖先 DAG 允许多组归属，不能按单亲建树。时序叶按 $\alpha$ 规范化，特征身份还含求值模式、当前读值、作用域、pin、可见性及投影顺序。活跃叶选择使用已证明的读取映射。极性穿过 `!`、`unless` 翻转，permit／forbid 的效果保留。在非单调布尔上下文可取双极性。极性只决定展示粒度，不作关掉求值的理由。

- 同一聚合项与同一窗口的多个比较用整数区间树。为 `<`、`<=`、`==` 等在数学整数端点上产生半开区间，再与实际 Count 或 Long 值域相交。包括缺席时另保留无值分支。兄弟区间不交，结合比较落点与规范化投影组织父子关系。
- 同体同域的窗口谓词只有在第 2 节的蕴含证据成立时串成链。每一层净余集排除已知更窄的层。乱序 Global 中的 `previous`、连贯性 `since` 不按窗口大小默认串链。
- 异窗异阈值、异投影、异分区语义的相交谓词拆为不同坐标，或在同一坐标用有序 Shannon 分支明确合取正负条件。不同坐标间的蕴含、互斥和不可达由联合 oracle 处理。单孩子的布尔树可保留父残余。完整的真假分支也允许，其父净余集为空，可结构化证明后直接细化。用有界 UNSAT 合并全域节点会错误删除真实状态。

### 4.2 Reduce、双轨预言机与算法

对立方体 $c$，$\chi_c=\bigwedge_k\theta_{c(k)}$，$\gamma(c)=\{X\in\Omega:\chi_c(X)\}$。$c\preceq d$ 表示每坐标在 $d$ 的子树内，包括相等。$\operatorname{Refine}(c)$ 为任一坐标下降一条边产生的立方体。
$$
\mathsf R_c=\chi_c\land\bigwedge_{d\in\operatorname{Refine}(c)}\neg\chi_d,
\qquad
\gamma(c)\setminus\bigcup_{d\prec c}\gamma(d)=\llbracket\mathsf R_c\rrbracket_\Omega .
$$
每个非直接真后代落入至少一个直接细化，而直接细化本身是真后代，故恒等式成立。由此 $T\cap\llbracket\mathsf R_c\rrbracket_\Omega\ne\emptyset$ 刻画 $c$ 对 $T$ 的不可约性。若残余上无允许点，则 $T\cap\gamma(c)=T\cap\bigcup_{d\in\operatorname{Refine}(c)}\gamma(d)$。

**双轨预言机。** `OverUNSAT(D,ψ)` 只在已证覆盖 $D\cap\llbracket\psi\rrbracket_\Omega$ 的全域抽象上返回 UNSAT 证书。`UnderSAT_K(D,ψ)` 只返回已经原生重放并核验 $D,\psi$ 的见证，见证落在 $\Omega_K\subseteq\Omega$。$D$ 可以是目标集 $T$ 或全部良构域 $\Omega$。有界 UNSAT、上界 SAT、超时与未重放的精确 SAT 均不能用于全域删除。

```text
AccessSummary(Ω, Target, dimension_trees, budgets):
    queued ← FIFO([Top])
    seen ← {Top}
    accepted ← []
    while queued is not empty:
        if budgets exhausted:
            move every queued cube into accepted as May
            break
        c ← queued.pop_front()
        if structurally covered by some accepted cube:
            continue
        if OverUNSAT(Target, χ(c)):
            continue
        r ← Reduce(c)
        if OverUNSAT(Target, r):
            for child in Refine(c) in fixed dimension and node order:
                if child not in seen and not structurally covered by accepted:
                    mark child seen
                    queued.push_back(child)
            continue
        if UnderSAT_K(Target, r) returns a replayed w:
            append (c, VerifiedIrreducible, [w]) to accepted
        else:
            append (c, May, checked_bounds) to accepted

    accepted ← M1_KeepMaximalAndTransferWitnesses(accepted)
    result ← M2_RemoveOnlyCertifiedRedundancy(Ω, accepted)
    return result with proof scopes, unresolved summaries and witnesses
```

**覆盖证明。** 初始 `Top` 覆盖 $T$。空立方体剪除使用全域证书。用直接细化替代时，残余恒等式保持 $T$ 中的点。已出现的子立方体仍在队列或其目标部分已由此前的转移覆盖。结构包含剪枝保留目标包含。接受或预算退化保留整个当前立方体。有限树乘积与去重保证终止。因此 $T\subseteq\bigcup_{c\in\Sigma}\gamma(c)$，后置归约进一步保持该并集。纯精确 oracle 不产生 `May`。

### 4.3 M1、M2 与两个极小性证书

**M1（结构反链）。** 去重并保留 $\preceq$ 极大元。删除的 $c\preceq d$ 满足 $\gamma(c)\subseteq\gamma(d)$，故并集保持。把被吸收见证挂载到一个包含它的保留元。存储见证原来的作用域与证明目标。$w\in\llbracket\mathsf R_c\rrbracket_\Omega$ 只证原立方体 $c$ 不可约。只有重新验证 $w\in\llbracket\mathsf R_d\rrbracket_\Omega\cap T$ 才能升级父节点的不可约标签。

**M2（语义独占区域核验）。** 对当前输出 $\Sigma$ 定义
$$
\operatorname{Excl}(c,\Sigma)=\chi_c\land\bigwedge_{d\in\Sigma\setminus\{c\}}\neg\chi_d .
$$
在**全部良构域** $\Omega$ 判定该式。若得到全域空集证明，删 $c$，并把其见证转移至仍包含该点的保留元。若取得经域和表达式核验的具体 $X$，则该元在当前并集中不可删。删除其他立方体只使独占区域扩大。两侧都无法证明时留作未知，可在删减结束后复查。所有保留元均有独占点才签发全局语义 `Minimality`。该判定保留并集，给的是包含极小性。最少条目数属于另一个优化目标。

评议稿中“对每个立方体都有实际非空残余”的强 M2 **足以**证明语义极小性。其证明用到每维树序。如果 $x\in\llbracket\mathsf R_c\rrbracket_\Omega$ 也属于另一保留立方体 $d$，每坐标上的两个节点因相交而在一条祖先链上。$d$ 若在任一坐标严格更细，$x$ 违反残余。否则 $c\preceq d$，违反 M1。因此每个残余见证是独占点。

仅让每个维度留下兜底值不能建立联合残余非空。令 $\Omega=\{(0,0),(1,1)\}$，两轴分别为 $\top\succ(x=1)$、$\top\succ(y=1)$。单轴残余均非空，但 $c=((x=1),\top)$ 与 $d=(\top,(y=1))$ 构成结构反链，指称却同为 $\{(1,1)\}$，二者残余均空。轻量过近似的 SAT 也不能提供实际非空证据。修订后的 M2 用真实残余点快速签发，或改查更一般的 $\operatorname{Excl}$。算法始终保持 Coverage 与结构反链，`VerifiedIrreducible` 由残余重放保证。仅在取得所有独占证据时附加全局语义极小性。若域非空已有具体证据且调用方接受粗化，可返回含该域证据的单条 `Top` 摘要，继承覆盖并取得极小性。 [CAV 2020 分层抽象](https://www.amazon.science/publications/stratified-abstraction-of-access-control-policies)

### 4.4 三类暴露面摘要

取 $\pi_S$ 为报告的静态请求投影。三类摘要针对不同目标与观察坐标运行同一个 AccessSummary。静态区域来自 $\pi_S$ 的像，查询用相应域内的原像。零历史摘要的归约证书使用 $\Omega_0$，其余使用 $\Omega$。

| 摘要 | 目标集合与格 |
|---|---|
| $\Sigma_{\rm zero}$ | 对 $\pi_S(T\cap\Omega_0)$ 使用静态四族坐标。以 Tier-0 求零历史允许。当前 logged 数据与 Provider 仍服从其契约。 |
| $\Sigma_{\rm may}$ | 对 $\pi_S(T)$ 使用静态四族坐标。每个静态区域查询都对所有共享历史作存在求解。 |
| $\Sigma_{\rm cond}$ | 对 $T$ 使用完整五族坐标。报告项写成 $(c_S\mid c_T)$，携带见证及结论范围。 |

具体允许投影满足 $\pi_S(T\cap\Omega_0)\subseteq\pi_S(T\cap\Omega_K)\subseteq\pi_S(T)\subseteq\pi_S(T^\sharp)$，其中 $T^\sharp$ 是已证的上界像。独立生成的摘要本身是覆盖，并不由此获得彼此间的集合包含。零历史直通标签要求有 $T\cap\Omega_0\cap\gamma(c)$ 的原生见证。证明该集合为空且有非零历史允许见证时，可标注该区域需要历史。一个时序标签属于摘要的观察条件。要声称必须具备某个审批、声明或护栏，再证明 $T\cap\gamma(c)\cap\neg\mathrm{Required}$ 为空。未知保留，几何上与零历史域相交不能确证零历史允许。

## 5. Agentic Data Perimeter 与静态缺陷

### 5.1 四维周界与信任绑定

部署配置 $\Gamma$ 为动作声明只读、外部输入源、高敏写操作／外发汇、审批／受控清洗等属性，并声明期望隔离键、关键参数集合 $\operatorname{Crit}(a)$ 和可信字段来源。只有可核验的认证、令牌或日志来源可为这些标签提供事实。字段路径名、schema 类型与镜像一致性只提供数据形状和等值关系。

设 $A(X)$ 为所选裁决口径的 Allow。四类不变量是 $A(X)\Rightarrow I_{\rm id}(X)\land I_{\rm res}(X)\land I_{\rm net}(X)\land I_{\rm flow}(X)$。定义如下。

1. **身份与委托。** $I_{\rm id}$ 要求主体由可信来源归入授权组织。若当前主体代为执行，则要求 $\operatorname{DelegOK}(X)$。它接受当前会话内顺序相接的可信委托记录，第一跳发起方属于可信组织，最后一跳被委托方等于当前主体，相邻跳的委托 ID、主体、资源和授权范围一致，并满足声明的有效期与撤销条件。
2. **工具与资源。** $I_{\rm res}=\operatorname{TrustedOwner}(r)\lor(a\in\mathrm{ReadOnlyExempt}\land r\in\mathrm{PublicAllowed})$。可信所有者从已证明的资源元数据读取，公开例外限定到已声明的动作与资源对。
3. **网络与 Provider 外联。** $I_{\rm net}=(\operatorname{VPC}\in V_{\rm expected}\lor\operatorname{IP}\in\operatorname{CIDR}_{\rm expected})\land\bigwedge_{j\in\operatorname{Hoisted}(v)}\operatorname{NetSafe}(I_j)$。网络身份需由平台来源认证。Provider 集包含实际无条件调用的所有提升字段。关闭 Rhai `net` 与对自定义 resolver 的隔离契约分别验证。外部依赖使用可证明的出口限制或经声明的快照域。
4. **时序信息流。** $I_{\rm flow}$ 要求高敏动作的每个相关不可信来源之后存在覆盖该动作的可信审批或降级点。令 $\mathrm{Source}(u,X)$ 检查源类型与声明的可影响关系，最小实现可把同隔离域内所有已观测的不可信源视为相关。窗口和历史边界由 $\Gamma$ 声明。
$$
\begin{aligned}
I_{\rm flow}(X)&=(a_n\in\mathrm{Sink})\Rightarrow
  \forall u<n\ \big(\mathrm{Source}(u,X)\Rightarrow
  \exists d\ (u<d<n\land\operatorname{BoundApproval}(d,X))\big),\\
\operatorname{BoundApproval}(d,X)&=\operatorname{TrustedApprovalEvent}(d)
 \land\operatorname{SameExpectedKey}(d,n)\land\operatorname{Approved}(d)\\
 &\qquad\land\operatorname{BindsSubjectActionResource}(d,X)
 \land\bigwedge_{p\in\operatorname{Crit}(a_n)}
       [\operatorname{PresentBoth}_p\land L_d[p]\equiv_{\rm dom} C_n[p]]
 \land\operatorname{ValidLifetime}(d,X).
\end{aligned}
$$
在固定迹上，$\forall u$ 与 $\exists d$ 按索引展开。若使用有限窗口模拟整个会话，长期义务须有宿主状态摘要或全域证书。审批必须早于当前事件。存在撤销或单次授权约束时加入相应的关联记录与使用条件。

四项绑定规则统一适用。**T1** 信任根只接受平台认证字段或经证明的记录来源，模型载荷中的自称身份不获得平台信任。**T2** 审批与委托同时绑定隔离域、主体、操作、资源和关键载荷，相关字段缺席使绑定失败。**T3** 历史安全属性使用当时可信记录的快照。等 UID 不推出可变属性跨时点相等。pin 提供等值测试，宿主负责历史快照的真实性和注入。**T4** Provider 的正信任结论来自已证实现、其真实参数等值和输出契约。未知确定性 Provider 按同余上界处理，其他外部输出按观测密度与契约显式建模。

越界查询为 $\Theta_\Omega\land A\land\neg(I_{\rm id}\land I_{\rm res}\land I_{\rm net}\land I_{\rm flow})$。按维度保留可重放证据，可对该目标集运行 $\Sigma_{\rm zero}/\Sigma_{\rm may}/\Sigma_{\rm cond}$。 [AWS 数据周界白皮书](../../../paper/building-a-data-perimeter-on-aws.pdf) · [文献综合与信息流背景](../research/03-papers-synthesis.md)

### 5.2 六类专属缺陷

报告保存 `kind`、严重级、策略／叶／Span、环境、域与时钟、判定证书及相关 `TraceWitness`。需要多个轨迹或多个授权点时保存各自的 replay 结果。以下 UNSAT 均要求声明域的全域证书，SAT 缺陷均要求所示关系经重放。若只有有限证明或未验真反例，报告相应范围或候选。

记 $\operatorname{Read}_{r,o}(X)$ 为原生 Cedar 在规则 $r$ 的 scope 和之前的短路测试后到达叶读取位置 $o$。根路径要求进入 Cedar，按三值控制流累加各父节点的读取条件。进入 `&&` 的右式要求左式为 `Some(true)`，进入 `||` 的右式要求左式为 `Some(false)`，条件两支分别测试相应的成功布尔值。其他表达式参照 Cedar 原生求值顺序。对明确极性的守卫，$H_{r,o}(X)=[b_{\ell(o)}=p_o]$，$p_o$ 为通过该守卫所需的真值。混合极性表达式使用显式联合守卫或可证极性的位置分析。

1. **`UnsatisfiableTemporalGuard`。** 在某适用环境已确认 $\operatorname{Read}_{r,o}$ 可达，且 $\Theta_\Omega\land\operatorname{Read}_{r,o}\land H_{r,o}$ 为 UNSAT，则该位置的守卫无法通过。若到达条件也不可达，记录不可达读取。对禁用规则提升为严重安全缺陷时，还要说明该规则是部署要求的拒绝守卫或有已证越界影响。
2. **`RedundantTemporalGuard`。** 在 $\operatorname{Read}_{r,o}$ 可达且 $\Theta_\Omega\land\operatorname{Read}_{r,o}\land\neg H_{r,o}$ 为 UNSAT 时，当前读取处的守卫恒真。`count_within(1h,A::request{}) >= 1` 在录入当前 `A::request` 且谓词字段和 pin 匹配时自触发。报告位置级冗余。删除整个规则仍需策略集等价检查。
3. **`CrossPartitionStateBleed`。** 以业务期望隔离键 $J$ 过滤已录入历史，保持过滤后的事件、时间戳和顺序相同，当前原始事件、实体与 Provider 环境相同。查询
   $$
   X,X'\in\Omega\land u_n=u'_n\land E=E'\land\Pi=\Pi'
   \land\tau(X)|_J=\tau(X')|_J\land(A_P(X)\oplus A_P(X')) .
   $$
   两侧原生结果不同才确证。声明键少于预期可用于候选排序，也要覆盖声明键存在但形态或录入语义使隔离失效的情况。若实际观察子迹由 $\tau|_J$ 与共同头部完全决定，且处理过程符合定理 1 或直接使用等价的物理分区，可排除该差分。
4. **`UnconditionalPermitBypassingTemporalGuard`。** 取具备声明的 $S_g(X)$ 静态前提和 $H_g(X)$ 联合时序前置的允许规则 $r_g$。静态因素来自已验证的分解 $M_g=S_g\land H_g$ 或显式边界契约。查询
   $$
   \Theta_\Omega\land S_g\land\neg H_g\land A_P
     \land\bigvee_{r\in\mathrm{permit}\setminus\{r_g\}}M_r .
   $$
   优先附加 $\Omega_0$ 搜索，再查一般历史。见证包含实际生效的另一 permit 及失败守卫。策略作者的预期护栏字段由声明或可核验提取决定，避免把允许的多分支组合自动归为缺陷。
5. **`ShadowedForbid`。** 对删除候选 $f$，重新 lowering 得 $P_{-f}$，在同一原始域检查 $\Theta_\Omega\land(A_P\oplus A_{P_{-f}})$ 是否 UNSAT。删除可能改变提升 Provider、错误位与原生组装，必须处理两方向。全域等价成立且 $M_f$ 有真实匹配见证时，报告匹配但无净裁决贡献。若另证 $M_f$ 从未成立，记录死规则。若只测保留全部执行阶段后的 forbid 覆盖，可直接关掉 $M_f$，那项结论的域和删除语义分开。
6. **`ResponseBasedRateLimitRace`。** 以上限由完成事件聚合约束的规则为候选。找接收顺序上的一组同隔离域请求，分别重放**各自前缀**。令
   $$
   \begin{aligned}
   \operatorname{Open}(j,i)&=\operatorname{Request}_B(j)\land A_P(X_j)
         \land\operatorname{Dispatch}(j)\\
        &\quad\land\neg\exists k\ (j<k\le i\land\operatorname{TrustedClose}(k,j)),\\
   Q_{\rm race}&=\Theta_{\rm workflow}\land\operatorname{Request}_B(i)\land A_P(X_i)
    \land\sum_{j\le i}\operatorname{ite}(\operatorname{Open}(j,i)\land
         \operatorname{SameKey}(j,i)\land\operatorname{QuotaWindow}_w(i,j),\
         \operatorname{weight}(j),\ 0)>C_{\rm intended}.
   \end{aligned}
   $$
   $X_j$ 用第 $j$ 步的上下文、实体和可见前缀，调度和完成按受信调用 ID 关联。$\operatorname{QuotaWindow}$ 与 $\operatorname{SameKey}$ 按声明的实际配额时间与隔离域计算。Count 型配额权重为 1。Sum 型权重与上限的业务单位相同，取已校验的用量。若指定单阈值规则应约束当前点计入后的用量，禁止 `m > C` 或要求 `m <= C` 对应上限 $C$，禁止 `m >= C` 或要求 `m < C` 对应 $C-1$。一般上限来自配置。$\Theta_{\rm workflow}$ 约束真实可发出的在途事件，排除重复关闭及未授权调度。Deny 请求可入库，$\operatorname{Open}$ 只计实际获准且已发出的调用。可用“涉及的调用在末步前均无完成”的附加条件寻找首批并行见证。 [Dogwood 官方示例](https://aws.amazon.com/blogs/opensource/introducing-dogwood-runtime-verification-for-ai-agents/)

## 6. 工程实施与路线权衡

- **Phase 2 主干。** 固定 4.14.0 与 0.8.0。建立 lowering 元数据和原生重放适配，先实现 Tier-0、Tier-1、强类型闭域头部以及 proof scope。复用 typed Term、实体足迹和公开 raw 断言接口。非良构 head、Provider 失败和结构转换走独立分支或明确的保守域。
- **Phase 3 精确联合求解。** 实现逐事件守卫行、双历史投影和版本锁定的 cvc5 frame 代理。先用明确的地平线／密度证书和扁平重数，逐步接入多维有符号求和与冲突核缓存。多侧 schema 的通用改名、自动机优先构造、开放 Value 的精确有界后备属于同一协议的扩展。只有脚本适配无法稳定核验时，评估上游公开命名映射接口。
- **Phase 4 摘要与诊断。** 实现五族树、双轨预言机与 M1/M2。摘要保留数据域和未知范围。六类诊断接入共享重放与各自的 scope/Target 公式。工作流信誉、隔离键与配额来自显式部署契约。
- **替代路径。** 单版同 sort 直接使用公开 Term API 的代码最少。代理扩大到 LIA、增量核心和见证投影时，额外维护协议和解码。若需要 0.9.1 或改用不同 Cedar 版本，走第二个独立 Cargo 解析图和 JSON 边界。$K$、$M_{\rm replay}$、具体化字节预算与何时使用自动机由工程基准确定，结果记录所用值。

### 验收用例

本轮隔离的 Rust 和 cvc5 探针核对了 0.8.0 的公开代理接口、选择器编号、零元与一元模型条目、二元及大整数拒绝、恒真短路、raw 类型锚、增量取值、重数回绕以及乱序与热更新分歧。分层抽象的小域枚举复现了结构反链冗余，并验证了独占区域删减保持指称。实施阶段以这些行为作为回归夹具，另覆盖两侧历史签名演化、预算内外的重数重放、动态值到 Cedar 的形状变化、互相关联轴、Tier-3 有界不可剪枝，以及前缀 Deny 能入库但不形成在途调用。
