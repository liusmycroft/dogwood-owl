# Dogwood-Owl 双教授交叉审阅与收敛提案（Round 2A — Associate Professor 评议稿）

- 审阅人：Associate Professor Agent（分层抽象、静态程序分析与 Agent 安全）
- 审阅对象：[draft-professor-math.md](draft-professor-math.md) vs [draft-assoc-prof-math.md](draft-assoc-prof-math.md)
- 目标：收敛可判定性边界、形式化解答 Professor 第 10 节五项质询、基于 Least-Code 原则反向审视第 1–9 节编码复杂度与语义盲区

---

## 第 1 章 轨迹有界性与小模型定理差异收敛

### 1.1 我方 Round 1 符号重数槽位界的适用边界核查

Professor 在第 4.3 节（定理 6）通过 Trakhtenbrot 定理归约严格证明：在允许同一时间戳容纳任意多事件（`Nondecreasing` / `Arrival`）且字符串域无界的模型下，仅含 `formerly within 1s`、`exists`、谓词、等式、`&&` 与 `!` 的值域受限（range-restricted）片段已可编码二元关系一阶有限模型满足性（如 $\forall x \in D.\ \exists y \in D.\ R(x, y)$），故不存在可计算的通用完备迹长上界 $K^\star(\Phi)$。对照核查我方 Round 1 第 2.2.1 节提出的符号重数压缩槽位界，其成立与失效的精确语法边界如下：

1. **成立前提（正交扁平单点聚合片段）**：当各时序叶无跨事件存在变量连接、无 `previous`/`since` 顺序依赖、聚合投影均含时点变量 `tp`（即 `count_within` 与每步单值 `sum_within`），且不同叶匹配的事件动作互不耦合时，单个代表事件配重数 $\mathsf{mult}_j \ge 1$ 可精确表出任意大阈值；当多个聚合叶共享同一事件流并形成 $d$ 维整数贡献耦合时，精确完备槽数上界须提升至 Professor 定理 7 给出的整数锥 Carathéodory 界 $J = 2d \lceil \log_2(4d\Delta) \rceil$（纯 0/1 存在与计数特征退化为桶数乘真值组合 $|\mathcal{B}| \cdot 2^q$）。
2. **三类失效语法形态**：
   - **交替量词与跨时点关系连接**（如 `!(exists (x). P{k: x} && !(exists (y). Q{k1: x, k2: y}))`）：单槽复制相同载荷无法构造任意基数的互异二元图，落入定理 6 无完备界域；
   - **省略 `tp` 的按值去重聚合**（如 `count_distinct_within(u, W, P{user: u}) >= C`）：单槽重数 $\mathsf{mult}_j = C$ 仅产出 $1$ 个不同字段值，若该变量还参与跨谓词连接则必须物化互异槽；仅当 `u` 无外层连接且类型域基数充足时，可通过附加桶内互异基数变量 $1 \le \mathsf{card}_l \le \mathsf{mult}_l$ 恢复有限摘要；
   - **嵌套相对窗口与位置敏感算子**（如 `formerly within w1 (A && formerly within w2 B)`、`previous`、`since`）：相对当前决策点的静态一维 age 桶无法同时保持锚点间相对时差与连续段全称约束。

### 1.2 统一四级可判定性与完备性分层体系（Unified 4-Tier Hierarchy）

综合双方成果，建议最终规范确立由静态语法分类器 `ClassifyFragment(P_lowered, Config)` 自动路由的四级判定体系：

| 层级 | 片段 / 模式定义 | 核心机制与槽/迹上界 | `UNSAT` 语义证书 | `SAT` 语义证书 |
| :--- | :--- | :--- | :--- | :--- |
| **Tier-0** | $\mathcal{F}_{\text{zero}}$：零历史初始截面 $\Omega_0$（$\tau = \emptyset, i=0$） | 代数特化算子 $\mathcal{Z}(\psi)$ 折叠全部时序叶为当前请求静态表达式 | `ProvedZeroHistory`（$\Omega_0$ 精确不可达） | 原生单步重放真反例 |
| **Tier-1** | $\mathcal{F}_{\text{over}}$：自由槽位 + 全域健全引理（窗口单调、同源阈值链、分区公理） | 无轨迹展开，单次 Cedar SMT + 静态时序布尔公理 | **`ProvedGlobal`**（无界全域 $\Omega$ 100% 不可达） | 候选赋值，转入 Tier-2 / Tier-3 精化 |
| **Tier-2a** | $\mathcal{F}_{\text{flat-mult}}$：扁平窗口重数片段（单事件观察、`formerly`/`count_within`/`sum_within`） | 窗口端点分桶 + 64 位逐位线性乘积 + Carathéodory 槽界 $J = 2d\lceil\log_2(4d\Delta)\rceil$ | **`ProvedGlobal`**（任意密度无界历史完备） | 重数展开时间分配 + 原生重放真反例 |
| **Tier-2b** | $\mathcal{F}_{\text{prop-dfa}}$：无自由数据绑定与聚合的纯命题时序片段（含嵌套 `since`/`previous`） | 地平线裁剪 $H$ + 时序年龄位集自动机最短无环接受路径界 $|Q|-1$ | **`ProvedGlobal`**（非递减时钟全域完备） | 自动机最短路径具体化 + 原生重放真反例 |
| **Tier-2c** | $\mathcal{F}_{\text{density}}$：`StrictTicks` 或网关限流契约（每秒 $\le d_0$ 事件）+ `Nondecreasing` + 有限 $H$ | 地平线裁剪定理（Professor 定理 4），完备物理迹界 $K_{\text{complete}} = d_0(H+1)-1$ | **`ProvedUnderContract(d_0)`** | 逐事件解码 + 原生重放真反例 |
| **Tier-3** | $\mathcal{F}_{\text{bmc}}(K)$：含跨事件连接/交替否定且无时钟密度上界的一般片段 | 精确逐事件守卫关系表展开（历史长度界 $K$，支持迭代加深） | **`ProvedWithin(K)`**（排除 $|\tau| \le K$） | 逐事件解码 + 原生重放 **100% 全域真反例** |

---

## 第 2 章 正面解答 Professor 第 10 节五项交叉质询

### 2.1 问题 1 解答：跨窗口/跨投影相交谓词的树序分组边界与联合 Oracle 分工

**形式化分组准则**：设规范化后的时序叶具有特征四元组 $\text{Sig}(\theta) = (\text{Op}, \text{Body}_{\alpha}, \text{Proj}, W)$。构造 $\mathcal{L}_T$ 时遵循**同轴全序聚树、异轴拆维交由联合 Oracle** 的二分原则：

1. **归入同一树序维度 $\mathcal{L}_{T, u}$ 的两类精确同轴簇**：
   - **同体异窗单调簇**：$\text{Op} \in \{\mathsf{Formerly}, \mathsf{Since}\}$（左部相同且 $\text{Body}_{\alpha}$ 恒同），窗口严格递增 $W_1 < \dots < W_q$。因闭区间 $[0, W_1] \subset \dots \subset [0, W_q]$ 在任意时钟规则（含乱序 `Arrival`）下均蕴含 $\gamma_\Omega(\theta_{W_1}) \subseteq \dots \subseteq \gamma_\Omega(\theta_{W_q})$，单棵退化链树 $\top \succ \{\neg \theta_{W_q}, \theta_{W_q} \succ \dots \succ \theta_{W_1}\}$ 严格满足树序三分律，并在 `Reduce` 中自然表达环形时间窗 $(W_{j-1}, W_j]$。
   - **同窗同体同投影异阈值簇**：$\text{Body}_{\alpha}, \text{Proj}, W$ 全同，仅比较区间不同。构造单棵整数区间划分树，兄弟区间互斥、父子包含。
2. **拆分为独立单叶极性维度并交由联合 Oracle 消解相交性的异轴族**：
   - **异窗异阈值耦合**（如 $\theta_1 \equiv \text{count\_within}(5\text{m}, A) \ge 3$ 与 $\theta_2 \equiv \text{count\_within}(1\text{h}, A) \ge 10$）及 **异投影列耦合**（如总次数 `count_within(1h, A)` 与去重基数 `count_distinct_within(u, 1h, A)`）：二者在 $\Omega$ 上部分相交且互不包含（$\gamma_\Omega(\theta_1) \not\subseteq \gamma_\Omega(\theta_2)$、$\gamma_\Omega(\theta_2) \not\subseteq \gamma_\Omega(\theta_1)$、$\gamma_\Omega(\theta_1) \cap \gamma_\Omega(\theta_2) \neq \emptyset$）。
   - 将其拆分为两个独立维度 $\mathcal{L}_{T, 1} = (\{\top, \theta_1\}, \preceq)$ 与 $\mathcal{L}_{T, 2} = (\{\top, \theta_2\}, \preceq)$。每个单叶维度平凡满足树序三分律；跨维算术蕴含关系（如 $W_1 \le W_2 \implies \text{Count}_{W_1} \le \text{Count}_{W_2}$，以及 $\text{CountDistinct}_W \le \text{Count}_W$）由联合预言机 $\Theta_\Omega$ 在求解 `CanAccess(P, Reduce(σ))` 时自动强制执行。
   - **不变性证明**：我方 Round 1 定理 1.1 的证明从未假设不同维度 $k_1 \neq k_2 \in K$ 之间统计独立，仅使用单维树序三分律与交运算单调性。任何跨维不可达组合（如 $\text{Count}_{5\text{m}} \ge 10 \land \text{Count}_{1\text{h}} < 3$）在联合 Oracle 下直接返回 `UNSAT` 并剪除死分支，Coverage、Irreducibility 与 Minimality 原样成立。

### 2.2 问题 2 解答：跨版本变更分区键、可见事件集或热更新起点时的双历史投影编码

设共享原始宇宙输入为 $\hat{X} = (\tau_{\text{raw}}, k_{\text{split}}, e_{\text{now}}, E_{\text{raw}}, \Pi)$，其中 $\tau_{\text{raw}} = \langle u_1, \dots, u_m \rangle$ 为原始提交事件流，$k_{\text{split}} \in \{0, \dots, m\}$ 为策略切换时刻（静态冷启动全量比较取 $k_{\text{split}} = 0$；热更新比较取切换前已提交长度，且注意原生 `Authorizer::update_policies` 在 $\mathcal{K}_{\text{new}} \neq \mathcal{K}_{\text{old}}$ 时直接报 `Error::PartitionKeysChanged` 拒绝原地更新，故分区键变更仅发生在独立部署实例切换 $k_{\text{split}} = 0$ 场景）。

对版本 $\nu \in \{\text{new}, \text{old}\}$，定义从同一 $\hat{X}$ 派生的**单侧历史与可见性投影** $\Pi_{\text{hist}}^{(\nu)}(\hat{X}) = (o_1^{(\nu)}, \dots, o_m^{(\nu)}, o_{\text{now}}^{(\nu)}, V_1^{(\nu)}, \dots, V_m^{(\nu)})$：
1. **单步入库谓词**：在 Dogwood `api::ingest` 中，无论历史事件还是先前决策事件，只要满足该版本事件签名与镜像规则 $\operatorname{EventOK}_{L_\nu}(u_j)$ 即被 `try_observe` 记录（先前决策事件即使缺 scope 或被裁决 Deny，只要通过符合性检查仍进入历史）：
   $$o_j^{(\nu)} := \begin{cases} \operatorname{EventOK}_{L_{\text{old}}}(u_j), & j \le k_{\text{split}} \\ \operatorname{EventOK}_{L_\nu}(u_j), & j > k_{\text{split}} \end{cases}, \qquad o_{\text{now}}^{(\nu)} := \operatorname{is\_decision\_kind}_{L_\nu}(e_{\text{now}}) \land \operatorname{EventOK}_{L_\nu}(e_{\text{now}})$$
2. **分区可见掩码**：设版本 $\nu$ 的运行模式为 $m_{\text{mode}}^{(\nu)} \in \{\mathsf{Global}, \mathsf{Partitioned}\}$、通用对称 Pin 集为 $\mathcal{K}_\nu$：
   $$V_j^{(\nu)} := o_j^{(\nu)} \land \Big( (m_{\text{mode}}^{(\nu)} = \mathsf{Partitioned} \land \mathcal{K}_\nu \neq \emptyset) \implies \bigwedge_{f \in \mathcal{K}_\nu} V(f, u_j) \equiv_{\text{dom}} V(f, e_{\text{now}}) \Big)$$
3. **双投影回归守卫公式**：
   `check_no_new_access(L_new, L_old)` 检验联合坏状态公式是否 `UNSAT`：
   $$\Theta_{\text{raw}}(\hat{X}) \land \mathrm{Allow}_{L_{\text{new}}}\big(\Pi_{\text{hist}}^{(\text{new})}(\hat{X}), e_{\text{now}}, E_{\text{raw}}, \Pi\big) \land \neg \mathrm{Allow}_{L_{\text{old}}}\big(\Pi_{\text{hist}}^{(\text{old})}(\hat{X}), e_{\text{now}}, E_{\text{raw}}, \Pi\big)$$
   该定义严密覆盖三类跨版本边界漂移：(a) 若 $L_{\text{new}}$ 放宽了 `.dwschema` 必选字段使原本触发 $\neg o_{\text{now}}^{(\text{old})}$（在旧版 fail-closed Deny）的请求在新版获准，上式 `SAT` 并捕获权限扩大；(b) 若 $L_{\text{new}}$ 新增了历史事件签名，旧版投影自动令该事件 $o_j^{(\text{old})} = \bot$（不入旧库），新版令 $o_j^{(\text{new})} = \top$，真实反映新版因可见更多历史锚点而新开放的路径；(c) 若 $L_{\text{new}}$ 移除或更改了 `pin`，$V_j^{(\text{new})} \neq V_j^{(\text{old})}$ 在同一 $\tau_{\text{raw}}$ 上直接暴露跨租户事件混入引发的新增放行。

### 2.3 问题 3 解答：部署可证假设切分与双轨预言机（Dual-Oracle）的全域覆盖证书

1. **部署可证不变量 vs 有限回放假设**：
   - **可升级为全域公理 $\Theta_{\text{deploy}}$ 的宿主强制属性**：(i) `LiveAuthorizer` 强制保证的入库时间戳单调非递减性 `Nondecreasing`；(ii) MCP/AgentCore 网关同源构造事件保证的 `MirrorRule::Strict` 与无 `__extn` 伪造键；(iii) 网关令牌桶硬限流（若配置单分区每秒至多 $d_0$ 次工具调用，直接激活 Tier-2c 完备界）。
   - **仅作有限回放探测的假设**：未配置硬限流时的同秒并发深度、外部不可信工具响应字符串的二元关系图规模（定理 6 根源）。
2. **双轨预言机算法（保证无界全空间 $\Omega$ 真 Coverage，杜绝有界 $K$ 漏剪）**：
   若在 Tier-3 片段上直接拿有界 `UNSAT_K(Reduce(σ))` 当作可约性判据向下细化并丢弃父立方体，当某真实允许点仅存在于长度 $> K$ 的轨迹且落在 $\text{Reduce}(\sigma)$（所有子节点之外的余集）中时，细化将漏掉该允许点，破坏全域 Coverage！
   我们设计**上下界分离双轨预言机**：
   - **全域上界阻断器** $\mathsf{OverUNSAT}(\psi)$：在 Tier-1（或融合 Tier-2 精确子式的全域健全抽象 $\Theta^\sharp$）上求解；返回 `true` 蕴含**无界全空间 $\Omega$** 上 $\gamma_\Omega(\mathcal{P}) \cap \gamma_\Omega(\psi) = \emptyset$。
   - **有界下界见证器** $\mathsf{UnderSAT}_K(\psi)$：在 $\Omega_K$ 上求解并经原生 `Authorizer` 重放；返回 `Some(w)` 蕴含 $\omega_w \in \gamma_\Omega(\mathcal{P}) \cap \gamma_\Omega(\psi)$。

   **修正后的双轨 `AccessSummary` 转移规则**：对出队立方体 $\sigma$：
   - **Step A（空立方体全域剪枝）**：若 $\mathsf{OverUNSAT}(\sigma)$ 为真，则 $\gamma_\Omega(\sigma) \cap \gamma_\Omega(\mathcal{P}) = \emptyset$，安全丢弃 $\sigma$；
   - **Step B（全域无损可约细化）**：若 $\mathsf{OverUNSAT}(\text{Reduce}(\sigma))$ 为真，由引理 1.1 与引理 1.2，在**无界全空间 $\Omega$** 上恒有 $\gamma_\Omega(\sigma) \cap \gamma_\Omega(\mathcal{P}) = \gamma_\Omega(\text{Refine}(\sigma)) \cap \gamma_\Omega(\mathcal{P})$，安全将未覆盖的 $\text{Refine}(\sigma)$ 入队；
   - **Step C（有界真不可约见证提取）**：若 $\mathsf{UnderSAT}_K(\text{Reduce}(\sigma)) = \mathsf{Some}(w)$，将 $\sigma$ 标记为 `VerifiedFinding(w)` 加入结果集，停止展开子树；
   - **Step D（上下界间隙保守收敛）**：当 $\mathsf{OverUNSAT}(\text{Reduce}(\sigma))$ 为假且 $\mathsf{UnderSAT}_K(\text{Reduce}(\sigma))$ 返回 `UnsatWithin(K)` 或 `Unknown` 时，不执行有损删除：若尚未达细化深度预算则可继续试探子节点，若子节点未能通过组合覆盖校验或已达叶子/查询预算上限，保留 $\sigma$ 为 `BoundedGapMayFinding(checked_k = K)`。
   **证书结论**：整份摘要在**无界全空间 $\Omega$** 上无条件满足 $\gamma_\Omega(\mathcal{P}) \subseteq \gamma_\Omega(\Sigma)$（全域 `ProvedCoverage`），同时每条 `VerifiedFinding` 附带 $\Omega_K$ 真重放轨迹。

### 2.4 问题 4 解答：Agentic Data Perimeter 跨层信任链绑定四公理

在 MCP / AgentCore 工具网关中，事件与请求字段存在本质信任鸿沟：网关从基础设施注入的元属性不可被模型篡改，而 `context.input.*` 与外部工具返回的 `output.*` 受提示注入直接操控。我们将全量字段划分为**平台鉴权域** $\mathcal{F}_{\text{plat}}$（`principal`、`resource`、`callerPrincipal`、`sessionId`、`context.system.*`）与**模型/外部可控载荷域** $\mathcal{F}_{\text{untrusted}}$（`context.input.*`、非平台 `output.*`），确立四条跨层绑定公理：

1. **公理 T1（信任根来源隔离公理）**：周界不变量中的组织归属、源网络与委托发起方判定仅可引用 $\mathcal{F}_{\text{plat}}$ 字段及经 `EventOK` + `MirrorRule::Strict` 摄取的系统级历史事件；任何读取 $\mathcal{F}_{\text{untrusted}}$ 自称身份属性的守卫在周界验证中一律赋污点标签 $U$（视为可被攻击者任意取值）。
2. **公理 T2（审批/委托关键载荷防篡改绑定公理 — Anti-TOCTOU）**：在时序周界 $\mathcal{I}_{\text{tflow}}$ 与委托链中，历史人工确认或授权事件 $ev_d$ 合法放行当前高危动作 $e_{\text{now}}$（设关键业务参数集为 $\text{Crit}(a)$，如收款账户、金额、目标 URL）必须满足三元合取：
   $$\operatorname{BoundApproval}(ev_d, e_{\text{now}}) := \big(ev_d.\text{sessionId} \equiv_{\text{dom}} e_{\text{now}}.\text{sessionId}\big) \land \big(ev_d.\text{output.approved} = \top\big) \land \bigwedge_{p \in \text{Crit}(a)} \big(ev_d.\text{input}.p \equiv_{\text{dom}} e_{\text{now}}.\text{context.input}.p\big)$$
   缺失第三项载荷绑定的策略将被静态周界检查器判定为参数级权限提升（申请审批参数 $x_1$、实际执行篡改为 $x_2$）。
3. **公理 T3（历史持久化快照与当前 Cedar 实体图的时代隔离公理）**：如 Professor 第 1.1 节所指，时序匹配仅读取事件发生时固化于 $L_j$ 的快照，当前 Cedar 规则读取实时实体图 $E_C(E_{\text{now}})$。若主体部门或安全等级在 $E_{\text{now}}$ 中属于可变属性，历史事件 `callerPrincipal == principal` 仅证明 UID 相同，无法证明历史时刻该属性与当前时刻一致。跨时间步安全属性关联必须将该属性在 `.dwschema` 中声明为 `pin` 固化至历史 `logged` 记录。
4. **公理 T4（Provider 快照与当前请求的函数绑定公理）**：Provider 仅接收当前步快照 $(p_{\text{now}}, r_{\text{now}}, C_{\text{now}})$，无历史状态记忆。只有禁用 `net` feature 且附带经验证逻辑规约（如精确 CIDR 掩码或固定正则 DFA）的纯 Provider 输出可进入周界正条件，其余 Provider 在周界证明中一律按无约束同余函数 UUF 处理，要求策略在不依赖其黑箱特定返回值时仍不越界或通过已知快照表枚举验证。

### 2.5 问题 5 解答：混合精确见证与保守未知区域摘要的极小性与局部不可约性保持定理

设运行结束时候选输出集包含经重放验真的精确集 $\Sigma_V$ 与因超时/预算/有界间隙保留的保守集 $\Sigma_D$。若不做结构约束与后置归约，混合摘要可能破坏极小性（Minimality）：(i) 若某精确子立方体 $\sigma_v \sqsubset \sigma_d$ 与保守祖先 $\sigma_d$ 共存，$\gamma_\Omega(\sigma_v) \subseteq \gamma_\Omega(\sigma_d)$ 导致 $\sigma_v$ 在集合覆盖意义上冗余；(ii) 若某内部格节点的 `idom` 子节点集构成了父节点的完备互补划分（如在二元树节点下同时挂出 $\psi$ 与 $\neg \psi$），则父节点净余集 $\gamma_\Omega(\text{ReducePred}(u)) = \emptyset$，此时降级保留的 $\sigma_d$ 可能被其他维度的输出并集完全吞没。

我们给出**保证全局 Coverage、精确部 Irreducibility 与全局指称 Minimality 同时成立**的两项规范化构造：

1. **规则 M1（见证挂载与反链吸收归约 — Antichain Canonicalization）**：
   输出数据结构将覆盖立方体与具象见证解耦：每条 Finding 携带 `verified_witnesses: Vec<TraceWitness>`。汇总 $\Sigma_{\text{raw}} = \Sigma_V \cup \Sigma_D$ 后执行偏序极大元过滤：
   $$\Sigma_{\text{min}} := \{ \sigma \in \Sigma_{\text{raw}} \mid \neg \exists \sigma' \in \Sigma_{\text{raw}}.\ \sigma \sqsubset \sigma' \}$$
   若某 $\sigma_v \in \Sigma_V$ 因满足 $\sigma_v \sqsubset \sigma_d$（$\sigma_d \in \Sigma_D$）被吸收，将其携带的真重放见证 $w_v$ 合并挂载至 $\sigma_d.\text{verified\_witnesses}$ 中，确保审计员既看到紧凑无包含冗余的覆盖集 $\Sigma_{\text{min}}$，又不丢失任何已确认的可复现攻击样本。
2. **规则 M2（开放净余集非空构造 — Non-Empty Residual Invariant）**：
   在构造每个维度树 $(\Phi_k, \preceq)$ 时，禁止将完备补集节点放入 `idom`（与 CAV 2020 原文不把兜底补集 $p_\star$ 作为 `idom(\top)` 细化子节点的做法严格一致：布尔原子采用单子节点 $\top \succ \psi$；多分支树每层至少保留一个默认兜底分支合并于父节点余集中），并用一次轻量可满足性检查保证对每个可达立方体 $\sigma \in \mathcal{L}$ 均有 $\gamma_\Omega(\text{Reduce}(\sigma)) \neq \emptyset$。

**定理 2.1（混合摘要三性质保持定理）**
在双轨预言机配合规则 M1、规则 M2 下，混合输出 $\Sigma_{\text{min}} = \Sigma_V^\star \sqcup \Sigma_D^\star$ 满足：
1. **全域完备覆盖性**：$\gamma_\Omega(\mathcal{P}) \subseteq \gamma_\Omega(\Sigma_{\text{min}})$；
2. **精确子集不可约性**：$\forall \sigma \in \Sigma_V^\star$，$\gamma_\Omega(\text{Reduce}(\sigma)) \cap \gamma_\Omega(\mathcal{P}) \neq \emptyset$；
3. **全局指称极小性**：$\forall \Sigma' \subsetneq \Sigma_{\text{min}}$，$\gamma_\Omega(\Sigma') \subsetneq \gamma_\Omega(\Sigma_{\text{min}})$。

**证明**：(1) 反链吸收仅移除满足 $\sigma_v \sqsubset \sigma_d$ 的被包含子集，因 $\gamma_\Omega(\sigma_v) \subseteq \gamma_\Omega(\sigma_d)$，并集指称不变，继承双轨预言机的全域覆盖性。(2) $\Sigma_V^\star \subseteq \Sigma_V$，每元均持有通过原生重放的见证 $w \in \gamma_\Omega(\text{Reduce}(\sigma)) \cap \gamma_\Omega(\mathcal{P})$。(3) 任取 $\sigma_i \in \Sigma_{\text{min}}$（无论属于 $\Sigma_V^\star$ 或 $\Sigma_D^\star$），由规则 M2 存在具体良构点 $\omega_i \in \gamma_\Omega(\text{Reduce}(\sigma_i)) \subseteq \gamma_\Omega(\sigma_i)$。任取另一元 $\sigma_j \in \Sigma_{\text{min}} \setminus \{\sigma_i\}$，由规则 M1 反链性质知 $\sigma_i \not\sqsubseteq \sigma_j$，故存在维度 $k_0 \in K$ 使 $\sigma_i(k_0) \not\preceq \sigma_j(k_0)$。由维度 $k_0$ 的树序三分律，必有 $\sigma_j(k_0) \prec \sigma_i(k_0)$ 或 $\gamma_\Omega(\sigma_i(k_0)) \cap \gamma_\Omega(\sigma_j(k_0)) = \emptyset$：前一种情形下存在 $\varphi' \in \text{idom}(\sigma_i(k_0))$ 使 $\sigma_j(k_0) \preceq \varphi'$，而 $\omega_i \in \gamma_\Omega(\text{ReducePred}(\sigma_i(k_0)))$ 排除了全部 `idom` 子节点，故 $\omega_i \notin \gamma_\Omega(\sigma_j(k_0))$；后一种情形下两集合不交，同样有 $\omega_i \notin \gamma_\Omega(\sigma_j(k_0))$。因此 $\omega_i \notin \bigcup_{j \neq i} \gamma_\Omega(\sigma_j)$，删去 $\sigma_i$ 严格缩小 $\gamma_\Omega(\Sigma_{\text{min}})$。证毕。

---

## 第 3 章 对 Professor 第 1–9 节的反向质询与 Least-Code 精简建议

### 3.1 质询 Q1（第 6.1–6.2 节过度设计）：废除递归动态 `Value_d` ADT 与 $O(N^3)$ 矩阵闭包，直接复用派生静态类型与 `symcc::enforcer`

Professor 第 6.1 节构造了深度 $D$、宽度 $F/L$ 的通用动态联合体 $\mathrm{V}_d = \mathrm{P} + \mathrm{Array}(\mathrm{V}_{d-1}^{\le L}) + \mathrm{Obj}((\mathrm{String} \times \mathrm{V}_{d-1})^{\le F})$ 及双向子集等式网，第 6.2 节另建了实体在场槽与 $P_{ij}^{(k+1)}$ 三次方传递闭包矩阵。该设计违背 Least-Code 原则且损伤完备性：
1. 在通过 `Validator::validate` 的输入上，`LoweredPolicySet::event_signatures()` 已将 `.dwschema` 所有事件字段静态展平为确定类型的叶路径 `EventFieldPath`（`api.rs:285`），时序语言中亦不存在动态键计算。直接将每个事件的声明叶路径映射为强类型 `Option<TermType>`（与 `symcc` 共享同一套 `Bool`/`Bitvec(64)`/`String`/`Entity`/`Set` 表示），可省去整套动态标签联合体与深度/字段数人工截断界 $(D, F)$，代码量缩减 85% 以上。
2. `cedar-policy-symcc` 的 `enforcer::enforce` 已在无界实体域上通过表达式访问足迹（`footprint`）生成完备的无环与传递公理，并由 `extractor::repair_as_counterexample` 还原无环具体实体图。重写有限 $M$ 槽 Floyd-Warshall 闭包既引入了人为实体数量截断 $M$（使原本全域完备的实体证明退化为有界 $M$ 证明），又重复实现了官方已验证组件。对于合规输入，仅需将时序 `ScopeField` 的实体属性读取直接指向 `symenv.entities` 对应的 `attrs` UUF 即可实现零成本统一。

### 3.2 质询 Q2（第 7.2 节侵入式改造风险）：以 ~80 行 `JoinedProxySolver` 实现零侵入联合模型解码

Professor 第 7.2 节指出 `symcc 0.8.0` 的 `check_*_with_counterexample_opt` 仅接受 `WellFormedAsserts`，提议维护自定义适配层导出 `Encoder` 内部表。实际上，利用 `symcc 0.8.0` 公开的 **`Solver` trait** 与 `decoder` 特性可实现 **100% 零 fork、零侵入组合**：
- 实现包装器 `JoinedProxySolver<S: Solver>`：在 `CedarSymCompiler` 向 `smtlib_input()` 写入完整 Cedar SMT-LIB2 脚本并调用 `check_sat_with_model()` 时，从脚本流确定性定位 `request.context` 常量及其提升槽位 selector（`Encoder` 对 Record 字段按 `BTreeMap` 字典序固定生成 selector `R{i}_a{j}`），在 `(check-sat)` 前追加时序轨迹 SMT-LIB2 声明与桥接断言 `(assert (= (R_ctx_a_m t_ctx) b_leaf_m))`；
- 收到 `cvc5` 的 `(get-model)` 文本后，先提取时序专有符号构造历史 `Vec<Event>`，再将模型文本交回 `CedarSymCompiler` 原生解码器——**`symcc` 自 0.5.1 起已在 `decoder.rs` 内置“自动跳过未知 `define-fun` 条目”机制**（`CHANGELOG.md:97`），故原生 `CedarSymCompiler` 将无感跳过所有时序变量，直接执行 `repair_as_counterexample` 与 `concretize` 返回标准 `cedar_policy::Env`！

### 3.3 质询 Q3（第 1.2 节引理 1 延伸漏洞）：乱序 `Arrival` 时钟下 `since` 相对化同样存在 Fail-Open 分歧

Professor 在第 1.2 节发现了乱序时间戳 `@0 A, @100 B, @1 Q` 下 `previous` 在 Global 与 Partitioned 间的分歧。我们进一步核查 `event_schema/relativize.rs:72-78` 发现：**一般正左部 `L since within W R` 在 `Arrival` 乱序时钟下同样存在 Global 相对化与 Partitioned 引擎的真值分歧，且方向为危险的 Fail-Open**！
- **构造反例**：同分区三事件 `@0 R_ok`（$j=0$）、`@100 Bad_Not_L`（$k=1$，不满足 $L$）、`@1 Decision`（$i=2$），窗口 $W = 5\text{s}$。
  - 在 `Partitioned` 引擎上：`eval_since`（`eval.rs:569`）找到锚点 $j=0$（$1 - 0 \le 5$），随后对 $k \in [1, 2]$ 逐点检查 `eval_condition(k, L)`（不测窗！），在 $k=1$ 处因 `Bad_Not_L` 失败，裁决为 **`false`**；
  - 在 `Global` 相对化引擎上：`relativize_condition` 将连续性重写为 `count(formerly[0,5s](μ ∧ tp(tk)) ∧ 0 < tk ≤ 2) == count(formerly[0,5s](μ ∧ L' ∧ tp(tk2)) ∧ 0 < tk2 ≤ 2)`。由于 $k=1$ 的时间戳为 `@100`，`in_window(@1, @100, 5s)` 因 `1 - 100 = -99 < 0` 返回 `false`，导致破坏连续性的中间事件 $k=1$ 被两侧 `formerly[0,5s]` 同时漏数！两侧计数同为 $1$（仅计入 $k=2$），相对化公式竟然返回 **`true`**！
- **规范修正**：必须在联合规范中明确声明：`dogwood-lean` 的 `relativization_correct` 依赖非递减时钟前提；`dogwood-owl` 默认启用 `TimeDiscipline::Nondecreasing`（对齐生产级 `LiveAuthorizer`）；当用户在离线审计中显式启用 `Arrival` 乱序模式时，必须绑定具体目标引擎形态（`GlobalRelativized` 编码 `temporal_fields()` vs `PartitionedLocal` 编码 `nonrelativized_temporal_fields()`），严禁在 `Arrival` 下跨形态混用等价代换！

### 3.4 质询 Q4（第 3.3 节与第 5.2 节组合漏洞）：重数模式下 `Count mod 2^64` 将引发物理不可物化的算术回绕伪反例

Professor 第 3.3 节将 `Count` 编码为 $\mathrm{signed64}(\sum_j [u_j] \bmod 2^{64})$，第 5.1 节在重数摘要中令 $N_a = [p_{a0}] + \sum_l \operatorname{ite}(p_{al}, m_l, 0)$（$m_l \in \mathbb{N}$ 无上界）并声明“按第 3.3 节的 `Count` 读取”。若策略写有守卫 `count_within(1h, Approve::response{}) == 0` 且同时要求 `formerly within 1h Approve::response{}`，真实有限内存执行绝不可能同时满足二者；但重数求解器只需令单槽 $m_1 = 2^{64}$，即可同时满足 $N_a > 0$（`formerly` 为真）且 $N_a \bmod 2^{64} = 0$（`Count == 0` 为真），产生永远无法重放的幽灵反例！
- **规范修正**：重数摘要模式必须施加物理可实现总事件数硬上界断言 $\sum_l m_l \le M_{\text{phys}}$（如 $M_{\text{phys}} = 2^{62} - 1 < \texttt{i64::MAX}$），在此域内 `Count` 恒等于无模回绕的非负线性整数和 $N_a$，彻底根除模回绕伪解且保持 Presburger 纯线性性。

### 3.5 质询 Q5（第 9–10 节产品能力缺口）：补齐三层次暴露面摘要与 6 类专属静态缺陷检查

Professor 第 9 节仅定义了通用等价/蕴含原语与单项 `check_temporal_satisfiable`，缺失面向安全工程师的高信噪比专项诊断。建议联合规范完整并入我方第 1.4 节的三层次暴露面摘要（特别是揭示冷启动单步直通高危工具的 **$\Sigma_{\text{zero}}$ 零历史暴露面**）与第 3.2 节的 6 类静态缺陷检查（尤其是针对 `try_observe` 先入库特性的自触发 `count >= 1` 恒真 `RedundantTemporalGuard`、无状态规则旁路时序规则的 `UnconditionalPermitBypassingTemporalGuard`、跨租户 `CrossPartitionStateBleed`、`ShadowedForbid` 以及并发在途绕过 `ResponseBasedRateLimitRace`）。

---

## 第 4 章 Round 2B 联合数学规范合著收敛清单

建议双方在最终合著规范中按以下六点拍板定稿：
1. **依赖与连接层**：锁定 `cedar-policy = "=4.14.0"` + `cedar-policy-symcc = "=0.8.0"`，采用 `JoinedProxySolver` 流式 SMT-LIB2 槽位桥接 + 原生 `symcc` 解码器跳过未知 `define-fun`，实现零 fork、零重复造轮子的联合反例生成。
2. **数据与实体层**：主路径直接采用 `.dwschema` 派生的强类型扁平叶路径 `Option<TermType>` 与 `symcc::enforcer` 无界实体足迹公理；仅将裸 scope 缺失与 `__extn` 畸形对象隔离为可选 `--strict-conformance-fuzz` 检查模式。
3. **可判定性与求解分层**：正式采纳第 1.2 节统一四级分层（Tier-0 零历史折叠 $\to$ Tier-1 自由槽+轻量引理 $\to$ Tier-2 扁平 Carathéodory 重数/命题自动机/有界时钟密度精确层 $\to$ Tier-3 有界 $K$ 守卫关系表展开 + CEGAR 假设核学习），并给重数施加 $\sum_l m_l \le 2^{62}-1$ 防回绕约束。
4. **时钟与分区语义**：默认采用生产级 `Nondecreasing` + `MirrorRule::Strict`（此时直接编译紧凑 `nonrelativized_temporal_fields()`）；离线 `Arrival` 模式强制区分 `Global` 与 `Partitioned` 树。跨版本 `check-no-new-access` 采用第 2.2 节双历史投影 $\Pi_{\text{hist}}^{(\text{new})}, \Pi_{\text{hist}}^{(\text{old})}$。
5. **五维分层抽象引擎**：采用同轴聚树（区间树 + 窗口链树）与异轴拆维耦合联合 Oracle 构造 $\mathcal{L}_T$，以双轨预言机（`OverUNSAT` + `UnderSAT_K`）配合规则 M1（反链归约保留挂载见证）与规则 M2（净余集非空）同时交付 $\Sigma_{\text{zero}}$、$\Sigma_{\text{may}}$ 与 $\Sigma_{\text{cond}}$。
6. **Agentic Data Perimeter 与静态检查**：内置四维周界（含 T1–T4 信任链绑定公理与抗间接注入时序流 $\mathcal{I}_{\text{tflow}}$）及 6 类 Dogwood 专属静态缺陷检查器，所有反例强制经原生 `dogwood_language::Authorizer::submit` 重放验真后签发。
