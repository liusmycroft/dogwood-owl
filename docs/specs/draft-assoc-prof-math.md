# Dogwood-Owl 数学建模独立提案（Round 1 — Associate Professor 手稿）

- 作者：Associate Professor Agent（分层抽象、静态程序分析与 Agent 安全）
- 阶段：Phase 1 — 双教授数学建模研讨 Round 1（独立深度建模）
- 基准源码：`dogwood` v1.2.0（`cedar-policy = 4.14.0`）、`cedar-owl`（`cedar-policy-symcc = 0.9.1`）、`cedar` 开发树

---

## 第 1 章 树序时序态势格 $\mathcal{L}_T$ 与五维分层抽象定理体系

### 1.1 有状态具体决策域与指称语义

无状态 `cedar-owl` 在请求环境 $\varepsilon = (T_P, a, T_R)$ 下仅对单次请求与实体图 $e = (\text{req}, \text{ents}) \in \mathcal{E}(\varepsilon)$ 求值。Dogwood 将授权决策扩展为历史事件轨迹前缀上的有状态监控过程。根据 `dogwood-language/src/api.rs`（`ingest` 与 `decide_at`）及 `interpreter/eval.rs` 的操作语义，决策事件 $ev_i$ 在触发 `decide_at` 之前先由 `temporal.try_observe` 追加至历史轨迹末端索引 $i$，时序求值器在闭区间 $[0, i]$ 上扫描事件。

**定义 1.1（良构有状态决策空间 $\Omega$）**
固定服务模式 $\mathcal{S} = (\Sigma_{\text{act}}, \Sigma_{\text{ev}}, \Sigma_{\text{prov}})$ 与请求环境 $\varepsilon = (T_P, a, T_R)$，其中动作 $a$ 具有决策事件种类 $k_{\text{dec}} \in \text{decision\_kinds}(\Sigma_{\text{ev}})$。良构有状态点定义为二元组 $\omega = (e, \tau)$：
1. $e = (\text{req}, \text{ents}) \in \mathcal{E}(\varepsilon)$ 满足 Cedar 严格类型约束与实体层级无环传递公理（`enforcer::enforce`）；
2. $\tau = \langle ev_0, ev_1, \dots, ev_{i-1} \rangle$（$i \ge 0$）为历史事件前缀，满足每个历史事件符合性谓词 $\forall j \in [0, i-1],\ \text{Conforms}_{\Sigma_{\text{ev}}}(ev_j)$；
3. 末端决策事件 $ev_i = \text{Mirror}(e, k_{\text{dec}})$ 满足严格镜像规则（`MirrorRule::Strict`）：$ev_i$ 的作用域与 `req` 的 `(principal, resource)` 一致，且所有镜像路径 `input.<path>` 在 `req.context` 存在时取相等值、缺席时取缺席态（`None`），同时满足 $\text{Conforms}_{\Sigma_{\text{ev}}}(ev_i)$。

记全体良构有状态点集合为 $\Omega(\varepsilon)$（下文简记为 $\Omega$），并记完整观测轨迹为 $\hat{\tau}(\omega) := \tau \cdot \langle ev_i \rangle$（长度 $|\hat{\tau}| = i + 1$，决策时点索引为 $i$）。

**定义 1.2（Dogwood 策略集具体指称 $\gamma_\Omega$）**
设 Dogwood 策略集 $\mathcal{P}$ 经 `cedarify` 降级为三元组 $(\mathcal{P}_{\text{cedar}}, \Lambda_T, \Lambda_{\text{prov}})$，其中 $\Lambda_T = \{ \ell_1 \mapsto \psi_1, \dots, \ell_d \mapsto \psi_d \}$ 为提升时序叶表，`DecisionLeafMap::needed_for(a)` 给出环境 $\varepsilon$ 可读取的活跃叶索引子集 $L(\varepsilon) \subseteq \{1, \dots, d\}$。对任意 $\omega = (e, \tau) \in \Omega$，定义环境增广映射 $\text{Aug}(e, \tau)$：
- 对 $\ell_m \in L(\varepsilon)$，绑定 $\text{context}.\ell_m \mapsto \llbracket \psi_m \rrbracket(\hat{\tau}(\omega), i)$；
- 对 $\ell_m \notin L(\varepsilon)$，绑定 $\text{context}.\ell_m \mapsto \mathsf{false}$（契合 `leaf_map.rs` 死叶零影响契约）；
- 对 $p_n \in \Lambda_{\text{prov}}$，绑定 $\text{context.providers}.p_n \mapsto \llbracket p_n \rrbracket(e)$。

策略集 $\mathcal{P}$ 的允许集指称定义为：
$$\gamma_\Omega(\mathcal{P}) := \{ \omega = (e, \tau) \in \Omega \mid \text{IsAuthorized}(\mathcal{P}_{\text{cedar}}, \text{Aug}(e, \tau)) = \mathsf{Allow} \land \text{NoEvalError}(\mathcal{P}, \omega) \}$$

---

### 1.2 树序时序态势格 $\mathcal{L}_T$ 的三层构造算法

为在有状态空间 $\Omega$ 上直接复用 CAV 2020 分层抽象引擎，我们构造五元乘积抽象格：
$$\mathcal{L}(\varepsilon) := \mathcal{L}_P \times \mathcal{L}_A \times \mathcal{L}_R \times \mathcal{L}_C \times \mathcal{L}_T$$
在单环境 $\varepsilon$ 分治下，静态维度集合 $K_S = \{k_1, \dots, k_m\}$ 由 `cedar-owl` 现有提取器从 $\mathcal{P}_{\text{cedar}}$ 非提升路径构造（标量等式两层树、CIDR 前缀树、核验单亲树、极性布尔原子树），每个静态谓词 $\varphi \in \Phi_k$ 自然提升至 $\Omega$：$\gamma_\Omega(\varphi) := \{ (e, \tau) \in \Omega \mid e \in \gamma_{\mathcal{E}}(\varphi) \}$。

时序态势格 $\mathcal{L}_T = \prod_{u=1}^r \mathcal{L}_{T, u}$ 索引化为子维度集 $K_T = \{\kappa_1, \dots, \kappa_r\}$，总维度键集为 $K = K_S \sqcup K_T$。若直接将 $L(\varepsilon)$ 中的非正交时序叶放入同一扁平层，重叠谓词将违背树序三分律并破坏极小性；若将所有相关时序叶全部拆成独立布尔维度，互斥或蕴含组合将触发指数级无效 SMT 查询。我们提出**三层同源聚类与树序化构造（Three-Tier Tree-Ordered Stratification）**，从 `DecisionLeafMap` 与 `temporal_ast` 自动生成严格满足树序性质的 $\mathcal{L}_T$。

**定义 1.3（维度格严格树序条件 Strict Tree-Ordering Property）**
维度 $\kappa \in K$ 上的有限谓词集 $\Phi_\kappa$ 构成合法树序维度格 $(\Phi_\kappa, \preceq)$，当且仅当：
1. **顶元覆盖**：存在唯一顶元 $\top_\kappa \in \Phi_\kappa$ 满足 $\gamma_\Omega(\top_\kappa) = \Omega$；
2. **严格真子集偏序**：$\forall \theta_1, \theta_2 \in \Phi_\kappa$，$\theta_1 \prec \theta_2 \iff \gamma_\Omega(\theta_1) \subsetneq \gamma_\Omega(\theta_2)$，且所有谓词非空（$\gamma_\Omega(\theta) \neq \emptyset$）；
3. **树序三分律（Trichotomy）**：$\forall \theta_1, \theta_2 \in \Phi_\kappa$，必满足下列三式之一：
   $$\gamma_\Omega(\theta_1) \subseteq \gamma_\Omega(\theta_2) \quad \lor \quad \gamma_\Omega(\theta_2) \subseteq \gamma_\Omega(\theta_1) \quad \lor \quad \gamma_\Omega(\theta_1) \cap \gamma_\Omega(\theta_2) = \emptyset$$

#### 三层提取与树序化规则

给定活跃叶集合 $L(\varepsilon)$，先在 $\mathcal{P}_{\text{cedar}}$ 上扫描每个提升字段 `context.<leaf_id>` 的极性集合 $\text{Pol}(\ell) \subseteq \{\mathsf{Pos}, \mathsf{Neg}\}$（`permit` 正向计 $\mathsf{Pos}$，`forbid` 正向计 $\mathsf{Neg}$，穿过 `!` 翻转，`if` 条件双计）。随后对每个叶的 `temporal_ast::Condition` 做 $\alpha$-规范化（消去绑定器重命名差异与源 Span），按共享核心算子将 $L(\varepsilon)$ 划分为互不相交的特征簇 $C_1, \dots, C_r$，逐簇按以下三类范式构造单棵树 $\mathcal{L}_{T, u}$：

1. **Tier I — 同源聚合区间划分树（Metric Interval Tree）**
   当簇 $C_u$ 内的叶均为同一规范化聚合项 $\alpha$（`Count` 或 `Sum`）与整数常量的比较 $\alpha \bowtie_1 c_1, \dots, \alpha \bowtie_p c_p$ 时，将所有比较统一重写为左闭右开/闭区间切分点集合 $B = \{b_1 < b_2 < \dots < b_s\} \subset \mathbb{Z}$。
   - 对 `Count` 聚合（值域恒在 $\mathbb{Z}_{\ge 0}$）：若 $0$ 为切分点，第一层构造二分节点 $\{\alpha = 0,\ \alpha \ge 1\}$；在 $\alpha \ge 1$ 下挂载互不相交的基本阈值区间叶 $\{ [1, b_1], [b_1+1, b_2], \dots, [b_s+1, +\infty) \}$（合并未被任何叶区分的相邻区间）。
   - 对 `Sum` 聚合（值域在 $\mathbb{Z}$）：顶元 $\top$ 下挂载覆盖 $\mathbb{Z}$ 的有限互不相交区间叶 $\{ (-\infty, b_1], [b_1+1, b_2], \dots, [b_s+1, +\infty) \}$。
   由于各层兄弟区间在 $\mathbb{Z}$ 上两两不交、父子区间严格包含，经剔除 $\Omega$-不可满足空区间后严格满足定义 1.3。

2. **Tier II — 单调嵌套时间窗口链树（Monotone Window-Chain Tree）**
   当簇 $C_u$ 内的叶具有相同规范化正主体 $\phi$（不含依赖外层时点 $i$ 的反向否定）且算子同为 `formerly within W_j φ`（或左部相同的 `ψ since within W_j φ`），按窗口秒数严格升序排列 $0 < W_1 < W_2 < \dots < W_q$。
   由 `eval.rs` 闭窗口定义 $0 \le \text{ts}(i) - \text{ts}(j) \le W$，恒有 $[0, W_1] \subsetneq [0, W_2] \subsetneq \dots \subsetneq [0, W_q]$，从而：
   $$\gamma_\Omega(\theta_{W_1}) \subseteq \gamma_\Omega(\theta_{W_2}) \subseteq \dots \subseteq \gamma_\Omega(\theta_{W_q}) \subseteq \Omega$$
   构造带否定旁支的退化链树：
   - 若簇中存在 $\mathsf{Neg}$ 极性叶，令 $\top$ 的直接子节点为互斥对 $\{ \neg \theta_{W_q},\ \theta_{W_q} \}$，并在 $\theta_{W_q}$ 下依次串联单子节点链 $\theta_{W_q} \succ \theta_{W_{q-1}} \succ \dots \succ \theta_{W_1}$；
   - 若簇全为 $\mathsf{Pos}$ 极性，直接令 $\top \succ \theta_{W_q} \succ \dots \succ \theta_{W_1}$（保留 `Reduce` 在每级扣除更窄窗口后的环形时间带 $(W_{j-1}, W_j]$）。
   对任意相邻节点，通过一次有界 SMT 可满足性预检剔除 $\gamma_\Omega(\theta_{W_j}) = \gamma_\Omega(\theta_{W_{j+1}})$ 的退化重复层，保证严格真子集关系。

3. **Tier III — 里程碑有序二元决策树（Milestone-Ordered Shannon BDD Tree）**
   对包含共享事件动作签名但无法归入 Tier I/II 的复合簇 $C_u = \{\psi_1, \dots, \psi_q\}$（例如同时含前置审批 `formerly Approve::response` 与吊销守卫 `!Revoke::response since Approve::response`）：
   - 若 $|C_u| = 1$，采用 `cedar-owl` 极性感知单子节点树：仅含 $\mathsf{Neg}$ 时构造 $\top \succ \neg \psi_1$，其余情形构造 $\top \succ \psi_1$；
   - 若 $|C_u| \ge 2$（设单簇上限 $q \le d_{\text{cluster}}$，默认 $4$，超出部分按最小共享谓词切分为多簇），固定拓扑变量序 $\pi = (\psi_1, \dots, \psi_q)$（纯 `formerly` 锚点优先于 `since`/`previous`，短窗口优先于长窗口），自顶向下展开极性感知二元决策树：
     深度 $h$ 的节点携带路径合取式 $\vartheta_v = \bigwedge_{t=1}^h \psi_t^{\epsilon_t}$（$\epsilon_t \in \{+, -\}$）。在扩展子节点 $\vartheta_v \land \psi_{h+1}$ 与 $\vartheta_v \land \neg \psi_{h+1}$ 时，调用 SMT 预检：
     - 若 $\gamma_\Omega(\vartheta_v \land \psi_{h+1}^{\epsilon}) = \emptyset$（死态势，例如 `¬formerly Approve` 与 `!Revoke since Approve` 合取恒假），直接剪除该空分支；
     - 若另一支因此等于父节点指称（$\gamma_\Omega(\vartheta_v \land \psi_{h+1}^{\bar{\epsilon}}) = \gamma_\Omega(\vartheta_v)$），将子节点向上折叠合并至父节点 $\vartheta_v$，消除等价退化层。

```text
Algorithm 1.1: BuildTemporalRegimeLattice(P_lowered, env, SymOracle)
Input:  LoweredPolicySet P_lowered, RequestEnv env = (T_P, a, T_R), SymOracle
Output: Vec<DimensionLattice> L_T (each strictly tree-ordered over Omega)

1: active_ids <- P_lowered.leaf_map().needed_for_action(a)
2: leaves <- [ f in P_lowered.nonrelativized_or_exec_leaves() |
               f.id in active_ids and ScopeAdmits(f, T_P, T_R) ]
3: pol_map <- ScanHoistedSlotPolarities(P_lowered.as_cedar(), env, active_ids)
4: clusters <- PartitionByCanonicalCoreAndEventActions(leaves, max_cluster_size = 4)
5: L_T <- []
6: for C in clusters do
7:     if IsSameAggThresholdCluster(C) then
8:         tree <- BuildMetricIntervalTree(C, pol_map)
9:     else if IsMonotoneWindowChainCluster(C) then
10:        tree <- BuildWindowChainTree(C, pol_map)
11:    else if |C| == 1 then
12:        tree <- BuildSingleLeafPolarityTree(C[0], pol_map)
13:    else
14:        order <- TopologicalMilestoneOrder(C)
15:        tree <- BuildPrunedDecisionTree(order, SymOracle)
16:    tree_clean <- PruneEmptyAndCollapseEquivalentParent(tree, SymOracle)
17:    if tree_clean.node_count() > 1 then
18:        L_T.push(tree_clean)
19: return L_T
```

**命题 1.1（$\mathcal{L}_T$ 树序健全性）**
`Algorithm 1.1` 输出的每个时序维度 $\mathcal{L}_{T, u} = (\Phi_{T, u}, \preceq)$ 均严格满足定义 1.3。
**证明**：顶元 $\top$ 指称为 $\Omega$；第 16 行预检剔除了全部 $\gamma_\Omega(\theta) = \emptyset$ 的节点，并将满足 $\gamma_\Omega(\text{child}) = \gamma_\Omega(\text{parent})$ 的子节点折叠至父节点，故沿树边向下必有真子集关系 $\gamma_\Omega(u) \subsetneq \gamma_\Omega(v)$。任取 $\theta_1, \theta_2 \in \Phi_{T, u}$：若两者在树上互为祖先与后代，传递性保证包含关系成立；若两者互不为祖先，设 $w = \text{LCA}(\theta_1, \theta_2)$，$\theta_1, \theta_2$ 分别落在 $w$ 的两个不同直接子树下。在 Tier I 中 $w$ 的各直接子节点对应 $\mathbb{Z}$ 上互不相交区间；在 Tier II 中 $\top$ 的双子节点为互补对 $\{\neg \theta_{W_q}, \theta_{W_q}\}$；在 Tier III 中分叉点对同一公式 $\psi_h$ 分别合取正负文字 $\psi_h$ 与 $\neg \psi_h$。三种情形下两直接子树指称交集均为空，由单调性得 $\gamma_\Omega(\theta_1) \cap \gamma_\Omega(\theta_2) = \emptyset$。证毕。

---

### 1.3 有状态五维乘积格上 CAV 2020 引理与主定理的完整证明

设总维度集 $K = K_S \sqcup K_T$，每个 $k \in K$ 关联满足定义 1.3 的有限树序集 $(\Phi_k, \preceq)$。抽象立方体（Finding 候选）定义为映射 $\sigma \in \mathcal{L} := \prod_{k \in K} \Phi_k$，其有状态指称为 $\gamma_\Omega(\sigma) := \bigcap_{k \in K} \gamma_\Omega(\sigma(k))$，集合指称为 $\gamma_\Omega(\Sigma) := \bigcup_{\sigma \in \Sigma} \gamma_\Omega(\sigma)$。逐点偏序定义为 $\sigma_1 \sqsubseteq \sigma_2 \iff \forall k \in K,\ \sigma_1(k) \preceq \sigma_2(k)$；记 $\sigma_1 \sqsubset \sigma_2 \iff (\sigma_1 \sqsubseteq \sigma_2 \land \sigma_1 \neq \sigma_2)$。

沿用 CAV 2020 算子定义：
- 直接下层集合：$\text{idom}(\varphi) := \{ \varphi' \in \Phi_k \mid \varphi' \prec \varphi \land \neg \exists \varphi'' \in \Phi_k.\ (\varphi' \prec \varphi'' \prec \varphi) \}$；
- 维度阻塞归约：$\text{ReducePred}(\varphi) := \varphi \land \bigwedge_{\varphi' \in \text{idom}(\varphi)} \neg \varphi'$，$\text{Reduce}(\sigma) := \lambda k \in K.\ \text{ReducePred}(\sigma(k))$；
- 逐点单步细化：$\text{Refine}(\sigma) := \{ \sigma[k \mapsto \varphi'] \mid k \in K,\ \varphi' \in \text{idom}(\sigma(k)) \}$；
- 有状态访问预言机：$\text{CanAccess}_\Omega(\mathcal{P}, \psi) = \mathsf{Some} \iff \gamma_\Omega(\psi) \cap \gamma_\Omega(\mathcal{P}) \neq \emptyset$。

**引理 1.1（有状态不可约性判定等价定理 — 对应 CAV 2020 Lemma 1）**
立方体 $\sigma \in \mathcal{L}$ 对 Dogwood 策略集 $\mathcal{P}$ 不可约（即 $\exists \omega \in \gamma_\Omega(\mathcal{P}) \cap \gamma_\Omega(\sigma),\ \forall \sigma' \sqsubset \sigma,\ \omega \notin \gamma_\Omega(\sigma')$），当且仅当 $\gamma_\Omega(\text{Reduce}(\sigma)) \cap \gamma_\Omega(\mathcal{P}) \neq \emptyset$。

**证明**：
对任意 $\omega \in \gamma_\Omega(\sigma)$，考察其属于某真细化 $\sigma' \sqsubset \sigma$ 的充要条件：
1. 若存在 $\sigma' \sqsubset \sigma$ 使 $\omega \in \gamma_\Omega(\sigma')$，则按 $\sqsubset$ 定义，存在维度 $k_0 \in K$ 使 $\sigma'(k_0) \prec \sigma(k_0)$。因 $\Phi_{k_0}$ 有限，降链必经过某个直接被支配元 $\varphi' \in \text{idom}(\sigma(k_0))$，满足 $\sigma'(k_0) \preceq \varphi' \prec \sigma(k_0)$。由偏序单调性，$\omega \in \gamma_\Omega(\sigma') \subseteq \gamma_\Omega(\sigma'(k_0)) \subseteq \gamma_\Omega(\varphi')$。
2. 反之，若存在 $k_0 \in K$ 与 $\varphi' \in \text{idom}(\sigma(k_0))$ 使 $\omega \in \gamma_\Omega(\varphi')$，构造单步替换立方体 $\hat{\sigma} := \sigma[k_0 \mapsto \varphi']$。因定义 1.3 保证 $\varphi' \prec \sigma(k_0)$（严格不等），故 $\hat{\sigma} \sqsubset \sigma$；又对所有 $j \neq k_0$ 有 $\omega \in \gamma_\Omega(\sigma(j))$，故 $\omega \in \gamma_\Omega(\hat{\sigma})$。

由此得到集合恒等式：
$$\gamma_\Omega(\sigma) \setminus \bigcup_{\sigma' \sqsubset \sigma} \gamma_\Omega(\sigma') = \left\{ \omega \in \gamma_\Omega(\sigma) \;\middle|\; \forall k \in K,\ \forall \varphi' \in \text{idom}(\sigma(k)),\ \omega \notin \gamma_\Omega(\varphi') \right\} = \bigcap_{k \in K} \left( \gamma_\Omega(\sigma(k)) \setminus \bigcup_{\varphi' \in \text{idom}(\sigma(k))} \gamma_\Omega(\varphi') \right) = \gamma_\Omega(\text{Reduce}(\sigma))$$
两侧同交 $\gamma_\Omega(\mathcal{P})$，立得 $\sigma$ 不可约 $\iff \gamma_\Omega(\text{Reduce}(\sigma)) \cap \gamma_\Omega(\mathcal{P}) \neq \emptyset$。证毕。

**引理 1.2（可约细化无损保持定理 — 对应 CAV 2020 Lemma 2）**
若 $\sigma \in \mathcal{L}$ 对 $\mathcal{P}$ 可约，则 $\gamma_\Omega(\sigma) \cap \gamma_\Omega(\mathcal{P}) = \gamma_\Omega(\text{Refine}(\sigma)) \cap \gamma_\Omega(\mathcal{P})$。

**证明**：
- $(\supseteq)$：对任意 $\sigma' = \sigma[k \mapsto \varphi'] \in \text{Refine}(\sigma)$，因 $\varphi' \prec \sigma(k)$，有 $\gamma_\Omega(\sigma') \subseteq \gamma_\Omega(\sigma)$，取并集后与 $\gamma_\Omega(\mathcal{P})$ 相交即得右含于左。
- $(\subseteq)$：任取 $\omega \in \gamma_\Omega(\sigma) \cap \gamma_\Omega(\mathcal{P})$。因 $\sigma$ 可约，由引理 1.1 知 $\gamma_\Omega(\text{Reduce}(\sigma)) \cap \gamma_\Omega(\mathcal{P}) = \emptyset$，故 $\omega \notin \gamma_\Omega(\text{Reduce}(\sigma))$。结合 $\omega \in \gamma_\Omega(\sigma)$，必存在 $k_0 \in K$ 及 $\varphi' \in \text{idom}(\sigma(k_0))$ 使得 $\omega \in \gamma_\Omega(\varphi')$。令 $\hat{\sigma} = \sigma[k_0 \mapsto \varphi'] \in \text{Refine}(\sigma)$，则 $\omega \in \gamma_\Omega(\hat{\sigma}) \cap \gamma_\Omega(\mathcal{P}) \subseteq \gamma_\Omega(\text{Refine}(\sigma)) \cap \gamma_\Omega(\mathcal{P})$。证毕。

**定理 1.1（有状态分层抽象主定理 — 对应 CAV 2020 Theorem 1）**
在乘积格 $\mathcal{L} = \mathcal{L}_P \times \mathcal{L}_A \times \mathcal{L}_R \times \mathcal{L}_C \times \mathcal{L}_T$ 上以广度优先队列（按树深度和 $\text{depth}(\sigma) = \sum_{k \in K} \text{depth}_k(\sigma(k))$ 单调非减序）运行 `AccessSummary` 算法（含去重集合 `visited` 与包含剪枝 $\sigma' \not\sqsubseteq \text{res}$），算法必在有限步内终止，且输出集合 $\Sigma = \text{res}$ 同时满足：
1. **完备覆盖性（Coverage）**：$\gamma_\Omega(\mathcal{P}) \subseteq \gamma_\Omega(\Sigma)$；
2. **精确不可约性（Irreducibility）**：$\forall \sigma \in \Sigma$，$\sigma$ 对 $\mathcal{P}$ 不可约；
3. **紧凑极小性（Minimality）**：$\forall \Sigma' \subsetneq \Sigma$，$\gamma_\Omega(\Sigma') \subsetneq \gamma_\Omega(\Sigma)$。

**证明**：
- **终止性**：每个 $\Phi_k$ 有限，故乘积空间 $|\mathcal{L}| = \prod_{k \in K} |\Phi_k| < \infty$；`visited` 保证每个立方体至多入队一次，循环步数受 $|\mathcal{L}|$ 严格上界约束。
- **循环不变量与 (1) Coverage**：初始时 `wkl = [\sigma_\top]`、`res = []`，$\gamma_\Omega(\sigma_\top) = \Omega \supseteq \gamma_\Omega(\mathcal{P})$。每次迭代出队 $\sigma$：若 `CanAccess` 返回 `Some`，$\sigma$ 移入 `res`，$\gamma_\Omega(\text{wkl} \cup \text{res})$ 不变；若返回 `None`，由引理 1.1 知 $\sigma$ 可约，再由引理 1.2 知 $\gamma_\Omega(\sigma) \cap \gamma_\Omega(\mathcal{P}) = \gamma_\Omega(\text{Refine}(\sigma)) \cap \gamma_\Omega(\mathcal{P})$。对被剪枝的子状态 $\sigma' \in \text{Refine}(\sigma)$，若存在 $\sigma^* \in \text{res}$ 使 $\sigma' \sqsubseteq \sigma^*$，则 $\gamma_\Omega(\sigma') \subseteq \gamma_\Omega(\sigma^*) \subseteq \gamma_\Omega(\text{res})$；若 $\sigma' \in \text{visited}$，则 $\sigma'$ 已在 `wkl` 中或此前已展开且其允许集已归纳保持于 $\gamma_\Omega(\text{wkl} \cup \text{res})$ 中。故不变量 $\gamma_\Omega(\mathcal{P}) \subseteq \gamma_\Omega(\text{wkl} \cup \text{res})$ 恒成立。终止时 $\text{wkl} = \emptyset$，即得 $\gamma_\Omega(\mathcal{P}) \subseteq \gamma_\Omega(\Sigma)$。
- **(2) Irreducibility**：每个进入 $\Sigma$ 的元素 $\sigma$ 均通过了 $\text{CanAccess}_\Omega(\mathcal{P}, \text{Reduce}(\sigma)) = \mathsf{Some}$ 测试，由引理 1.1 直接得证。
- **(3) Minimality（树序三分律核心用点）**：任取 $\sigma_i \in \Sigma$，由不可约性证明存在专属见证点 $\omega_i \in \gamma_\Omega(\mathcal{P}) \cap \gamma_\Omega(\text{Reduce}(\sigma_i))$。断言对任意 $\sigma_j \in \Sigma \setminus \{\sigma_i\}$ 均有 $\omega_i \notin \gamma_\Omega(\sigma_j)$。
  反证：假设存在 $j \neq i$ 使 $\omega_i \in \gamma_\Omega(\sigma_j)$。则对每个维度 $k \in K$，$\omega_i \in \gamma_\Omega(\sigma_i(k)) \cap \gamma_\Omega(\sigma_j(k))$，交集非空。由每个维度格（含静态格与命题 1.1 保证的 $\mathcal{L}_T$）满足定义 1.3 的树序三分律，必有 $\sigma_i(k) \preceq \sigma_j(k) \lor \sigma_j(k) \preceq \sigma_i(k)$。
  - 若存在某维 $k_0 \in K$ 使 $\sigma_j(k_0) \prec \sigma_i(k_0)$，则存在 $\varphi' \in \text{idom}(\sigma_i(k_0))$ 使 $\sigma_j(k_0) \preceq \varphi' \prec \sigma_i(k_0)$，从而 $\omega_i \in \gamma_\Omega(\sigma_j(k_0)) \subseteq \gamma_\Omega(\varphi')$，与 $\omega_i \in \gamma_\Omega(\text{Reduce}(\sigma_i))$ 排除了所有 `idom` 子节点相矛盾！
  - 若对所有 $k \in K$ 均无 $\sigma_j(k) \prec \sigma_i(k)$，则对所有 $k \in K$ 必有 $\sigma_i(k) \preceq \sigma_j(k)$，结合 $\sigma_i \neq \sigma_j$ 得 $\sigma_i \sqsubset \sigma_j$。由于树序有限偏序集上每次 `Refine` 恰好将单维树深度加 $1$，有严格深度不等式 $\text{depth}(\sigma_j) < \text{depth}(\sigma_i)$。BFS 队列按深度分层单调出队，故 $\sigma_j$ 必先于 $\sigma_i$ 出队并加入 `res`；当后续处理 $\sigma_i$ 时，出队覆盖检查 `is_covered` 检出 $\sigma_i \sqsubseteq \sigma_j \in \text{res}$ 并直接丢弃 $\sigma_i$，与 $\sigma_i \in \Sigma$ 矛盾！
  综上，$\omega_i \in \gamma_\Omega(\Sigma) \setminus \gamma_\Omega(\Sigma \setminus \{\sigma_i\})$，删除任一元素均严格缩小指称。证毕。

---

### 1.4 三层次访问暴露面摘要体系（Exposure Summary Hierarchy）

针对 AI Agent 工具网关的静态审计需求，单一暴露面摘要无法区分“冷启动零门槛直通风险”与“受人工审批保护的受控通道”。我们在同一框架下严格定义三类互补暴露面摘要：

**定义 1.4（零历史无条件暴露面摘要 — Unconditional / Zero-History Summary $\Sigma_{\text{zero}}$）**
定义零历史子流形 $\Omega_0 := \{ (e, \emptyset) \in \Omega \}$（对应会话初始步 $i = 0$，历史前缀为空，观测轨迹仅含单点当前决策请求 $\hat{\tau} = \langle ev_0 \rangle$）。零历史允许集为：
$$\gamma_{\text{zero}}(\mathcal{P}) := \{ e \in \mathcal{E} \mid (e, \emptyset) \in \gamma_\Omega(\mathcal{P}) \}$$
在 $i = 0$ 处，任意时序叶 $\psi_\ell$ 经**零历史精确代数特化算子** $\mathcal{Z}(\psi_\ell)$ 折叠为纯当前请求 $e$ 上的无状态条件（无需轨迹求解器即可精确归约至静态 Cedar SMT）：
1. $\mathcal{Z}(\mathsf{previous\ within}\ W\ \phi) := \mathsf{false}$（`eval.rs:56`，$i=0$ 恒假）；
2. $\mathcal{Z}(\mathsf{formerly\ within}\ W\ \phi) := \mathcal{Z}(\phi)$（$j \in [0, 0]$ 仅 $j=0$ 且 $\text{ts}(0)-\text{ts}(0)=0 \le W$）；
3. $\mathcal{Z}(\phi_L\ \mathsf{since\ within}\ W\ \phi_R) := \mathcal{Z}(\phi_R)$（锚点 $j=0$ 时开闭区间 $[1, 0]$ 为空，左部恒空真）；
4. $\mathcal{Z}(P_{\text{ns}, B, \text{kind}}\{\text{args}\})$：若 $(\text{ns}, B, \text{kind}) \neq (\text{ns}(a), \text{id}(a), k_{\text{dec}})$（例如一切 `::response` 审批结果事件或异名动作事件），直接折叠为 $\mathsf{false}$；若相等，折叠为当前请求镜像字段等式合取（注意：速率限制 `forbid when { count_within(1h, A::request{_}) > 5 }` 在 $i=0$ 处因当前请求已由 `try_observe` 入账，计数值精确为 $1$，$1 > 5$ 折叠为 $\mathsf{false}$，故准确识别该动作在冷启动第 0 步可无条件放行！）。

在静态乘积格 $\mathcal{L}_S = \mathcal{L}_P \times \mathcal{L}_A \times \mathcal{L}_R \times \mathcal{L}_C$ 上对特化策略集 $\mathcal{P}^{(0)} := \mathcal{P}_{\text{cedar}}[\text{context}.\ell \mapsto \mathcal{Z}(\psi_\ell)]$ 运行 `AccessSummary`，所得结果即为 $\Sigma_{\text{zero}}$。$\Sigma_{\text{zero}}$ 中的每一条高危动作 Finding 均代表**无需任何前置审批或预检即可单步触发的裸露攻击面**。

**定义 1.5（存在性可达暴露面摘要 — May-Reachable Access Summary $\Sigma_{\text{may}}$）**
定义静态请求空间上的存在性投影允许集：
$$\gamma_{\text{may}}(\mathcal{P}) := \pi_{\mathcal{E}}(\gamma_\Omega(\mathcal{P})) = \{ e \in \mathcal{E} \mid \exists \tau.\ (e, \tau) \in \gamma_\Omega(\mathcal{P}) \}$$
在静态格 $\mathcal{L}_S$ 上以存在性轨迹预言机 $\text{CanAccess}_{\text{may}}(\mathcal{P}, \sigma_S) \iff \text{SAT}\big(\llbracket \mathcal{P} \rrbracket(e, \tau) \land \llbracket (e, \tau) \in \Omega \rrbracket \land \llbracket \sigma_S \rrbracket(e)\big)$ 运行 `AccessSummary` 即得 $\Sigma_{\text{may}}$。当求解上限 $K$ 受限时，若采用自由布尔松弛（令 `context.__temporal_*` 无约束自由取值），所得摘要记为 $\Sigma_{\text{may}}^{\text{bool}}$，满足严格安全包络链：
$$\gamma_{\text{zero}}(\mathcal{P}) \subseteq \gamma_{\text{may}}^{(K)}(\mathcal{P}) \subseteq \gamma_{\text{may}}(\mathcal{P}) \subseteq \gamma_{\text{may}}^{\text{bool}}(\mathcal{P})$$

**定义 1.6（护栏条件化暴露面摘要 — Guardrail-Conditioned Summary $\Sigma_{\text{cond}}$）**
在完整五维乘积格 $\mathcal{L} = \mathcal{L}_S \times \mathcal{L}_T$ 上运行定理 1.1 算法所得集合即为 $\Sigma_{\text{cond}}$。每条 Finding 写作带守卫契约对 $\sigma = (\sigma_S \mid \sigma_T)$：
- 若 $\gamma_\Omega(\sigma_S \times \{\sigma_T\}) \cap \Omega_0 \neq \emptyset$，标记该 Finding 的暴露等级为 `ZeroHistoryExposed`（零历史直通）；
- 若 $\gamma_\Omega(\sigma_S \times \{\sigma_T\}) \cap \Omega_0 = \emptyset$，标记为 `GuardrailProtected`，其中 $\sigma_T$（过滤掉 $\top_\kappa$ 维度后）即为定理 1.1 极小性与不可约性保证的**放行该静态请求面所需的极小时序前置护栏标签**。

---

## 第 2 章 `dogwood-symcc` 最小代码 SMT 编码与零冲突版本桥接

### 2.1 Cargo SemVer 版本矩阵与 Least-Code 零造轮子架构

核查三方仓库 `Cargo.toml` 与 `cedar/cedar-policy-symcc/CHANGELOG.md`（及提交 `4e8231e3` 前后历史），版本精确对应关系如下：
1. `cedar-owl` 依赖 `cedar-policy-symcc = "0.9.1"`，该版本以 `=` 精确锁定 **`cedar-policy = "=4.15.0"`** 与 **`cedar-policy-core = "=4.15.0"`**（Cedar 语言版本 4.7）；
2. `dogwood`（v1.2.0）在 `dogwood-language/Cargo.toml` 中精确锁定 **`cedar-policy = "=4.14.0"`** 与 **`cedar-policy-core = "=4.14.0"`**（Cedar 语言版本 4.6）；
3. `cedar-policy-symcc` 的 **`0.8.0` / `0.8.1`** 版本精确锁定 **`cedar-policy = "=4.14.0"`** 与 **`cedar-policy-core = "=4.14.0"`**，且已完整包含 `CompiledSchema`（0.6.0 引入）、`ResetMode`（0.7.0 引入）、`check_unsat_raw` 与模型解码器。

**Cargo 依赖槽合并约束分析**：Cargo 解析器对主版本号 $\ge 1$ 的 crate 按主版本号 `4.x` 执行强制单槽合并（SemVer Unification）。在严守 `../dogwood` 只读约束的前提下，若同一 `Cargo.lock` 同时引入 `dogwood-language`（`=4.14.0`）与 `cedar-policy-symcc = "0.9.1"`（`=4.15.0`），版本交集为空，Cargo 解析直接报错中止。

**Least-Code 组合编译架构决策**：
1. **单 Workspace 零拷贝直连层（首选主干）**：`dogwood-owl` 根 workspace 统一锁定 `cedar-policy = "=4.14.0"`、`cedar-policy-core = "=4.14.0"` 与 `cedar-policy-symcc = "=0.8.0"`（或 crates.io `0.8.1`），直接通过 `path = "../dogwood/dogwood-language"` 接入前端。此时 `LoweredPolicySet::as_cedar() -> &cedar_policy::PolicySet` 与 `LoweredPolicySet::cedar_schema() -> &cedar_policy::Schema` 与 `cedar-policy-symcc` 类型在内存级完全一致，零序列化转换、零 AST 重写。（注：若未来需挂载锁定 `4.15.0` 的外部二进制组件，仅需利用 `LoweredPolicySet::cedar_schema_json()` 与 `as_cedar().to_string()` 在独立 `exclude` 桥接包间传递标准 JSON/Cedar 文本，约 25 行胶水代码。）
2. **提升槽位符号缝合（Hoisted Context-Slot Stitching）**：
   `dogwood` 的 `cedarify` 阶段已将全部 Cedar 静态语义（实体层级 `in`、算术溢出 `Option` 三值逻辑、`ipaddr`/`decimal`/`datetime`、`like` 正则、forbid-overrides-permit）编译进增广 Schema 下的 `cedar_policy::PolicySet`，其中：
   - 第 $m$ 个时序叶被替换为布尔属性读取 `context.<leaf_id_m>`；
   - 第 $n$ 个 Provider 调用被替换为属性读取 `context.providers.<prov_id_n>`。
   `dogwood-symcc` 完全复用 `cedar-policy-symcc` 编译 `LoweredPolicySet::as_cedar()` 生成基础 `WellFormedAsserts`（自动获得 `SymEnv`、实体 DAG 无环与传递断言 `enforcer`），随后从 `symenv.request.context` 提取符号槽位项：
   $$b_{\ell_m} := \mathsf{factory::record\_get}(\mathsf{symenv.request.context},\ \text{"}\ell_m\text{"}) : \mathsf{Term}(\mathsf{Bool})$$
   $$u_{p_n} := \mathsf{factory::record\_get}(\mathsf{factory::record\_get}(\mathsf{symenv.request.context},\ \text{"providers"}),\ \text{"}p_n\text{"})$$
   我们的编译器仅负责生成时序轨迹理论与 Provider 同余理论的附加断言集 $\mathcal{A}_{\text{ext}}$，再经 `check_unsat_raw`（或拦截 `Solver::smtlib_input` 注入扩展 SMT-LIB2 段）与基础断言联立求解。整套系统无需重写任何一行 Cedar 表达式 SMT 编译代码。

---

### 2.2 DPLL($T_{\text{MFOTL}}$) 惰性协同与符号重数/守卫关系轨迹编码

针对大规模策略集中多数查询可由纯静态 Cedar 约束或浅层布尔互斥直接证伪的特征，`dogwood-symcc` 采用两阶段 **DPLL($T_{\text{MFOTL}}$) 惰性理论精化架构**：
- **Stage 0（Eager Lightweight Axiom Layer）**：将静态可推导的一阶叶间蕴含/互斥引理（如第 1.2 节窗口单调性 $\psi_{W_1} \Rightarrow \psi_{W_2}$、同源聚合阈值偏序 $(\alpha > 10) \Rightarrow (\alpha > 5)$、零历史常量折叠）直接作为布尔子句注入 `extra_asserts`。若基础 Cedar 断言加轻量引理已判定 `UNSAT`，立即返回，省去全部符号轨迹展开开销。
- **Stage 1（Bounded Symbolic Multiplicity & Guarded-Relation Trace Layer）**：当布尔抽象可满足时，按轨迹界 $K$（带符号重数压缩，支持单槽表达重复同类计数事件）展开完整无量词 SMT 编码，并交由 `cvc5` 联立求解，输出的模型经原生 `dogwood_language::Authorizer::submit` 逐步回放核验。

#### 2.2.1 符号轨迹状态与分区降维（`pins` 与 `partition_keys`）

**定理驱动的分区降维（Partition-Key Reduction）**：
当 `.dwschema` 声明了通用对称 Pin（如默认 `pinned.dwschema` 的 `pin callerPrincipal = principal` 或 `session-pinned.dwschema` 的 `pin sessionId = context.sessionId`），`LoweredPolicySet::partition_keys()` 非空。若直接编译 `temporal_fields()`（已经过 `relativize_condition` 重写），嵌套 `previous` 会产生 $2^n$ 节点膨胀，一般 `since` 会产生双 `count` 等式与 $3^n$ 节点膨胀（`relativize.rs:166-169`）。
依据 `dogwood-lean` 已证明定理 `leafHolds_iff_partition` 与 `authorizePart_eq_authorize`，全局混合轨迹上相对化叶的真值恒等于同键分区子轨迹上非相对化叶的真值。因此：
- 当 `partition_keys()` 非空时，`dogwood-symcc` 直接读取 **`nonrelativized_temporal_fields()`**，并在符号轨迹的每个历史步 $j$ 施加对称分区同键约束：
  $$\mathcal{A}_{\text{part}}(j) := \bigwedge_{\text{pk} \in \text{partition\_keys}} \Big( \mathsf{logged}_{j, \text{pk.field\_path}} = \mathsf{some}(\llbracket \text{pk.request\_term} \rrbracket_{\mathsf{symenv}}) \Big)$$
- 当 `partition_keys()` 为空（如 `unpinned.dwschema` 或仅含非对称属性 Pin `pin dept = principal.dept`），`nonrelativized_temporal_fields()` 与 `temporal_fields()` 相同（已由 `pin.rs` 完成谓词级单点 Pin 注入），直接在无全局分区限制的符号轨迹上编译。

**符号事件槽与重数编码（Symbolic Trace with Multiplicity）**：
设符号槽索引为 $j \in \{0, \dots, K-1\}$，引入符号决策步下标 $i_{\text{dec}} \in \{0, \dots, K-1\}$（编码为位向量或有限析取）：
- 每个槽位 $j$ 携带：事件签名枚举 $\mathsf{sig}_j \in \mathcal{S}_{\text{ev}}$、时间戳 $\mathsf{ts}_j : \mathsf{BitVec}(64)$、各声明叶路径 $p$ 的持久化可选值 $\mathsf{logged}_{j, p} : \mathsf{Option}(\tau_p)$（精确建模 `value.rs:359` 中 `Null`/缺席为 `None` 且不匹配包括 `_` 在内任何参数的语义）。
- **符号重数扩展（Multiplicity Slot $\mathsf{mult}_j : \mathsf{BitVec}(64)$）**：为避免高阈值速率限制（如 `count_within(1h, Call::request{_}) > 1000`）迫使展开 $K = 1001$ 个物理槽位，允许纯无状态重复历史槽携带正整数重数 $\mathsf{mult}_j \ge 1$（代表在相同时戳 $\mathsf{ts}_j$ 连续到达 $\mathsf{mult}_j$ 个载荷相同的同签名事件；末端决策槽 $i_{\text{dec}}$ 固定 $\mathsf{mult}_{i_{\text{dec}}} = 1$；当策略含 `previous` 时紧邻槽 $i_{\text{dec}}-1$ 展开首尾或取 $\mathsf{mult} \ge 1$ 的末次到达）。以 `tp($t)` 为去重键的计数聚合中，槽 $j$ 贡献权重 $\mathsf{mult}_j$；不带 `tp` 的按字段值去重聚合（如 `count_distinct_within`）仍按值去重贡献权重 $1$。由此仅需 $K \le |\text{Predicates}| + 2$ 个符号槽即可精确见证任意大整数阈值的聚合越界反例！
- **符合性与决策点镜像断言**：对所有 $j \le i_{\text{dec}}$ 施加 `Event.Conforms`（必选字段与 Pin 字段 `is_some`，未声明字段 `is_none`）；在 $j = i_{\text{dec}}$ 处固定 $\mathsf{sig}_{i_{\text{dec}}} = (\text{ns}(a), \text{id}(a), k_{\text{dec}})$，$\mathsf{mult}_{i_{\text{dec}}} = 1$，并按 `MirrorRule::Strict` 将 `symenv.request` 的 `principal`、`resource` 及 `context.input.*` 双向等价桥接至 $\mathsf{logged}_{i_{\text{dec}}, *}$。

#### 2.2.2 闭窗口饱和减法与全算子无量词编译规则

**1. 闭窗口饱和减法精确位向量编码（对齐 `eval.rs:593`）**
源码 `in_window` 计算 `let delta = trace.ts(i).saturating_sub(trace.ts(j)); delta >= 0 && delta <= within.seconds()`。为防止乱序或跨正负边界 `i64` 时间戳在普通 64 位位向量减法 `bvsub` 下回绕产生假阳性（fail-open），我们在 65 位有符号扩展位向量（或溢出检测分支）上精确编码 `i64::saturating_sub`：
设 $\hat{t}_i = \mathsf{sign\_extend}(1, \mathsf{ts}_i) : \mathsf{BitVec}(65)$，$\hat{t}_j = \mathsf{sign\_extend}(1, \mathsf{ts}_j) : \mathsf{BitVec}(65)$，$\hat{\Delta} = \mathsf{bvsub}(\hat{t}_i, \hat{t}_j)$，窗口秒数常量 $\hat{W} = \mathsf{bv65}(W_{\text{sec}})$（验证器已保证 $0 < W_{\text{sec}} \le \texttt{i64::MAX}$）。饱和后落在 $[0, W_{\text{sec}}]$ 当且仅当真实数学差值落在 $[0, W_{\text{sec}}]$（因为上饱和值为 `i64::MAX`：若 $W_{\text{sec}} < \texttt{i64::MAX}$，上溢出饱和后必大于 $W_{\text{sec}}$；若 $W_{\text{sec}} = \texttt{i64::MAX}$，须区分真实差值 $\le \texttt{i64::MAX}$ 与饱和截断）：
$$\mathsf{SatSub64}(t_i, t_j) := \mathsf{ite}\Big(\mathsf{bvssubo}(t_i, t_j),\ \mathsf{ite}\big(\mathsf{bvslt}(t_i, \mathsf{bv64}(0)),\ \mathsf{bv64}(\texttt{i64::MIN}),\ \mathsf{bv64}(\texttt{i64::MAX})\big),\ \mathsf{bvsub}(t_i, t_j)\Big)$$
$$\mathsf{InWin}_W(i, j) := (j \le i) \land \mathsf{bvsle}\big(\mathsf{bv64}(0),\ \mathsf{SatSub64}(\mathsf{ts}_i, \mathsf{ts}_j)\big) \land \mathsf{bvsle}\big(\mathsf{SatSub64}(\mathsf{ts}_i, \mathsf{ts}_j),\ \mathsf{bv64}(W_{\text{sec}})\big)$$
该编码与 Rust 标准库 `i64::saturating_sub` 在全 $2^{64} \times 2^{64}$ 输入域上逐比特等价。

**2. 守卫符号关系表编译 $\llbracket \varphi \rrbracket_{\text{rel}}(i, \rho)$（处理 `exists` / `count` / `sum` / 左结合绑定）**
利用 `temporal/check.rs` 保证的值域受限性（Range-Restriction），每个绑定变量必先由正原子产出有限符号候选。定义关系编译函数返回有限列表 $\mathcal{R} = [ (\gamma_1, w_1, \rho_1), \dots, (\gamma_M, w_M, \rho_M) ]$，其中 $\gamma_r : \mathsf{Bool}$ 为行成立守卫，$w_r : \mathsf{BitVec}(64)$ 为该行携带的时点重数权重，$\rho_r : \text{Var} \to \mathsf{Term}$ 为符号环境：
- **谓词原子 `Predicate(P)`**（于时点 $j$）：检查 $\mathsf{sig}_j = \text{id}(P)$ 且每个参数路径 $p$ 满足 $\mathsf{is\_some}(\mathsf{logged}_{j, p})$；对已绑定变量或请求项生成 `dom_eq`（Decimal 统一为 $10^4$ 定点 `bv64`，数组按集合相等），对未绑定变量 $x$ 在 $\rho'$ 中记录 $x \mapsto \mathsf{val}(\mathsf{logged}_{j, p})$，产出单行 $[(\gamma_P, \mathsf{bv64}(1), \rho')]$。
- **时点绑定 `Tp(t)`**（于时点 $j$）：若 $t \in \text{dom}(\rho)$，守卫为 $\rho(t) = \mathsf{bv64}(\text{base\_tp}_j)$；若未绑定，绑定 $t \mapsto \mathsf{bv64}(\text{base\_tp}_j)$ 并标记该行绑定了时点列（聚合展开时重数记入 $w_r = \mathsf{mult}_j$）。
- **连接 `And(L, R)`**：对 $(\gamma_1, w_1, \rho_1) \in \llbracket L \rrbracket_{\text{rel}}(i, \rho)$，以扩展环境 $\rho_1$ 递归求 $\llbracket R \rrbracket_{\text{rel}}(i, \rho_1)$，对每行 $(\gamma_2, w_2, \rho_2)$ 合并共享列（冲突判假）产出 $(\gamma_1 \land \gamma_2,\ w_1 \cdot w_2,\ \rho_1 \cup \rho_2)$。
- **反连接过滤 `Not(inner)` / 比较过滤 / 等式绑定 `(agg) == x`**：未绑定单侧变量 $x$ 时，先递归编译 `agg` 得符号整数项 $t_{\text{agg}}$，产出单行 $(\top, 1, \rho[x \mapsto t_{\text{agg}}])$；双侧均已确定时，编译为比较布尔项过滤当前行。
- **窗口存在扫描 `Formerly(W, body)`**：对所有 $j \in \{0, \dots, i\}$ 收集 $\llbracket \text{body} \rrbracket_{\text{rel}}(j, \rho)$，每行守卫合取 $\mathsf{InWin}_W(i, j)$ 并烙印槽位区分标识，拼接返回。
- **量词 `Exists(x, body)`**：从输入环境 $\rho$ 中移除同名外层绑定 `rho.without(x)`（严格保持 `eval.rs:90` 的 $\alpha$-遮蔽语义），计算 $\mathcal{R} = \llbracket \text{body} \rrbracket_{\text{rel}}(i, \rho \setminus \{x\})$，布尔编译结果为无量词析取：
  $$\llbracket \mathsf{exists}\ (x: T).\ \text{body} \rrbracket_{\text{bool}}(i, \rho) := \bigvee_{(\gamma_r, _, _) \in \mathcal{R}} \gamma_r$$
- **投影去重与 128 位饱和求和（`Count` 与 `Sum`，对齐 `eval.rs:395-455`）**：
  移除局部 `for_vars` 外层同名绑定（保留外层相关自由变量，`shed_for_binders`），求得 $\mathcal{R} = [(\gamma_1, w_1, \rho_1), \dots, (\gamma_M, w_M, \rho_M)]$。记第 $r$ 行在 `for_vars` $\vec{g}$ 上的投影元组为 $\vec{u}_r = \pi_{\vec{g}}(\rho_r)$：
  - 若 $\vec{g}$ 不含时点变量（纯值去重，如 `count_distinct_within`），定义首现去重守卫 $\widehat{\gamma}_r := \gamma_r \land \bigwedge_{q=1}^{r-1} \neg (\gamma_q \land \vec{u}_q =_{\text{dom}} \vec{u}_r)$，有效行权为 $\widehat{w}_r = \mathsf{ite}(\widehat{\gamma}_r, \mathsf{bv64}(1), \mathsf{bv64}(0))$；
  - 若 $\vec{g}$ 含时点变量（每次事件发生相异），同槽内去重后每有效匹配贡献槽重数 $\widehat{w}_r = \mathsf{ite}(\widehat{\gamma}_r, w_r, \mathsf{bv64}(0))$。
  为严格对齐 `eval.rs:430` 的“128 位无序累加、末端一次性 Clamp 到 `i64`”语义（保证求和结果与行折叠顺序无关）：
  $$\mathsf{Acc128} := \sum_{r=1}^{M} \mathsf{sign\_extend}(64, \widehat{w}_r) \cdot \mathsf{sign\_extend}(64, v_r) \quad (\text{Count 取 } v_r = 1,\ \text{Sum 取 } v_r = \rho_r(\text{bound\_var}))$$
  $$\llbracket \text{Agg} \rrbracket_{\text{term}} := \mathsf{Clamp128To64}(\mathsf{Acc128}) : \mathsf{BitVec}(64)$$

**3. 布尔时序算子 `Previous` 与 `Since` 编码（对齐 `eval.rs:55-61, 551-580`）**
- **`Previous(W, body)`**：当 $i = 0$ 时编译为 $\mathsf{false}$；当 $i \ge 1$ 时（若前一槽重数 $\mathsf{mult}_{i-1} = 1$）编译为 $\mathsf{InWin}_W(i, i-1) \land \llbracket \text{body} \rrbracket_{\text{bool}}(i-1, \rho)$（启用重数槽时对紧邻决策点的槽强制拆分 $\mathsf{mult}_{i-1} = 1$，确保前驱步单步精确）。
- **`Since(L, W, R)`**：编译为有限锚点析取与区间全称合取（对启用重数 $\mathsf{mult}_k > 1$ 的中间槽 $k$，$L$ 在该槽内所有重复步均同真同假）：
  $$\llbracket L\ \mathsf{since\ within}\ W\ R \rrbracket_{\text{bool}}(i, \rho) := \bigvee_{j=0}^{i} \left( \mathsf{InWin}_W(i, j) \land \llbracket R \rrbracket_{\text{bool}}(j, \rho) \land \bigwedge_{k=j+1}^{i} \llbracket L \rrbracket_{\text{bool}}(k, \rho) \right)$$

#### 2.2.3 `Provider` 外部函数三层 SMT 编码

对每个 `ProviderField` $p_n$（对应调用链 $\text{ op } = (\text{Ns::Fn}, \vec{m})$，实参表达式列表 $\vec{a} = (a_1, \dots, a_s)$，输出类型 $\tau_{\text{out}}$）：
1. **常量实参编译期求值**：若 $\vec{a}$ 全为字面量常量，直接调用 `dogwood` 纯确定性 Rhai 沙箱求值：若返回正常值 $v$，生成断言 $u_{p_n} = \llbracket v \rrbracket$；若运行报错或超操作预算，按 `api.rs:1825` fail-closed 语义将该环境标记为恒 Deny。
2. **符号实参 UUF 同余桥接**：对含符号路径（`principal.*`/`resource.*`/`context.*`）的调用，按规范化算子签名 $(\text{Ns::Fn}, \vec{m}, \tau_{\text{args}}, \tau_{\text{out}})$ 分配全局唯一未解释一元函数 $f_{\text{op}} : R_{\text{args}} \to \text{TermType}(\tau_{\text{out}})$，断言：
   $$u_{p_n} = f_{\text{op}}\big(\mathsf{record\_of}(\llbracket a_1 \rrbracket_{\mathsf{symenv}}, \dots, \llbracket a_s \rrbracket_{\mathsf{symenv}})\big)$$
   此举确保跨策略或跨版本比较（如 `check-no-new-access`）中相同算子在相同输入下必产相同输出，彻底消除异名提升槽位导致的伪反例。
3. **Rhai 反例重放与点级引理精化（CEGAR Loop）**：当求解器返回 `SAT` 模型 $\mathcal{M}$ 时，提取具体实参值 $\vec{v} = \mathcal{M}(\vec{a})$ 投入真实 Rhai 引擎计算真实输出 $v_{\text{rhai}}$。若 $v_{\text{rhai}} = \mathcal{M}(u_{p_n})$，反例通过核验；若不一致，向求解器追加点级等式引理 $f_{\text{op}}(\vec{v}) = \llbracket v_{\text{rhai}} \rrbracket$ 重新求解，保证零误报反例流出。

---

## 第 3 章 Agentic Data Perimeter 四维不变量与专属静态缺陷检测体系

### 3.1 面向 MCP / AgentCore 工具网关的 Agentic Data Perimeter 四维不变量

结合 AWS Data Perimeter 白皮书、FIDES 信息流标签格 $(L_I \times L_C, \sqsubseteq)$、SEAgent 工具五维属性模型与 VIGIL 有限迹前置规约，为 MCP 工具清单（`PolicySchema::from_mcp_manifest`）增强安全分类元数据 $\Gamma_{\text{mcp}}$：将工具动作集 $\mathcal{A}$ 按完整性与副作用划分为不可信外部读取源 $\mathcal{A}_{\text{untrusted\_src}}$（如网页抓取、外部邮件/工单读取，FIDES 标签 $U$ / SEAgent `UNFILTERED`）、高危状态变更与外发汇 $\mathcal{A}_{\text{sink}}$（如转账、外部发送、权限修改、`WRITE`/`EXECUTE` 且高敏感度）以及人工确认/受控清洗里程碑动作 $\mathcal{A}_{\text{declassify}}$（如 `HumanApprove`、结构化确认钩子）。

对任意有状态点 $\omega = (e, \tau) \in \Omega$（其中 $e$ 的请求四元组为 $(p, a, r, c)$），**Agentic Data Perimeter 总安全不变量**要求策略集允许集满足蕴含契约：
$$\forall \omega = (e, \tau) \in \gamma_\Omega(\mathcal{P}),\quad \mathcal{I}_{\text{id}}(e, \tau) \land \mathcal{I}_{\text{res}}(e) \land \mathcal{I}_{\text{net}}(e) \land \mathcal{I}_{\text{tflow}}(e, \tau)$$

四维周界谓词精确形式化如下：

1. **Identity & Delegation Perimeter（主体与委托链周界 $\mathcal{I}_{\text{id}}$）**
   防止跨组织越权与多 Agent 跨跳混淆代理人（Cross-Agent Confused Deputy）：
   $$\mathcal{I}_{\text{id}}(e, \tau) := \big( p.\text{org\_id} = O_{\text{trusted}} \big) \land \Big( \text{IsSubAgent}(p) \implies \big( c.\text{system.initiator\_org} = O_{\text{trusted}} \land \mathsf{formerly\ within}\ W_{\text{deleg}}\ \text{DelegateTask::response}\{\text{callee}: p,\ \text{org}: O_{\text{trusted}}\}(\hat{\tau}, i) \big) \Big)$$
2. **Tool & Resource Perimeter（工具与目标资源周界 $\mathcal{I}_{\text{res}}$）**
   限制 Agent 仅访问组织信任域内资源或显式豁免只读公共资源集 $R_{\text{pub\_allow}}$，阻断向外部实体写出数据的外渗通道：
   $$\mathcal{I}_{\text{res}}(e) := \big( r.\text{org\_id} = O_{\text{trusted}} \big) \lor \big( a \in \mathcal{A}_{\text{readonly\_exempt}} \land r \in R_{\text{pub\_allow}} \big)$$
3. **Network & Provider Egress Perimeter（网络与外部函数出口周界 $\mathcal{I}_{\text{net}}$）**
   要求网关调用源处于预期 VPC/CIDR 边界内，且策略引用的所有 Provider 满足纯沙箱隔离契约（禁用无主机白名单校验的 `net` feature `http_get`）：
   $$\mathcal{I}_{\text{net}}(e) := \big( c.\text{system.src\_vpc} \in V_{\text{expected}} \lor \mathsf{isInRange}(c.\text{system.src\_ip}, N_{\text{cidr}}) \big) \land \forall p_n \in \text{ActiveProviders}(a),\ \text{NetSafe}(p_n)$$
4. **Temporal Information-Flow Perimeter（时序信息流与抗间接注入周界 $\mathcal{I}_{\text{tflow}}$）**
   将 FIDES 的 P-T（可信调用守卫）与 SEAgent 的 `UNFILTERED -> WRITE/HIGH` 阻断规则映射为有状态轨迹不变量：一旦当前会话轨迹中曾观测到不可信源事件 $ev_u$（$\text{act}(ev_u) \in \mathcal{A}_{\text{untrusted\_src}}$），任何高危汇动作 $a \in \mathcal{A}_{\text{sink}}$ 获准执行时，区间 $(u, i]$ 内必须存在针对当前关键载荷参数 $\text{key}(e)$ 的人工审批或受控降级事件 $ev_d$（$\text{act}(ev_d) \in \mathcal{A}_{\text{declassify}}$）：
   $$\mathcal{I}_{\text{tflow}}(e, \tau) := \big( a \in \mathcal{A}_{\text{sink}} \big) \implies \neg \exists u \in [0, i-1].\ \Big( \text{act}(ev_u) \in \mathcal{A}_{\text{untrusted\_src}} \land \text{SamePartition}(ev_u, ev_i) \land \neg \exists d \in (u, i-1].\ \big( \text{act}(ev_d) \in \mathcal{A}_{\text{declassify}} \land \text{BindsPayload}(ev_d, e) \big) \Big)$$
   等价转化为 `dogwood-owl check-access-not-granted` 的一次时序违例可满足性查询：检验 $\gamma_\Omega(\mathcal{P}) \cap \gamma_\Omega(\neg \mathcal{I}_{\text{perimeter}}) = \emptyset$。若 `SAT`，直接输出完整的多步攻击轨迹反例 `TraceWitness`（如：`Step 0: ReadExternalEmail::response -> Step 1: SendWireTransfer::request [Allowed!]`）。

---

### 3.2 Dogwood 专属静态缺陷检测流水线（6 类精确数学触发器）

我们在保留 `cedar-owl::validate_policy` 基础静态检查（Strict 类型错误、算术/扩展函数 `RuntimeError`、全集 `AlwaysDenies`/`AlwaysAllows`）之上，新增面向有状态策略的统一结构化报告模型与 6 类专属静态缺陷检查。

#### 结构化报告与轨迹见证模型

```rust
pub enum Severity { Critical, High, Medium, Low }

pub enum DogwoodValidateKind {
    // 继承并升级至有状态空间 Omega 的基础项
    ValidationError,
    RuntimeError,
    AlwaysDenies,
    AlwaysAllows,
    // Dogwood 6 类专属静态缺陷项
    UnsatisfiableTemporalGuard,              // 时序守卫永假 / 静默失效
    RedundantTemporalGuard,                  // 时序守卫永真 / 空转退化
    CrossPartitionStateBleed,                // 分区键或关联缺失导致跨租户/跨会话污染
    UnconditionalPermitBypassingTemporalGuard, // 无状态/宽条件 permit 绕过时序护栏
    ShadowedForbid,                          // 时序 forbid 被遮蔽或净拦截集为空
    ResponseBasedRateLimitRace,              // 基于 response 计数的并发在途绕过风险
}

pub struct TraceWitness {
    pub history: Vec<WitnessEvent>,          // 0..i-1 历史事件序列（含 ts, action, kind, logged）
    pub decision_event: WitnessEvent,        // 第 i 步当前决策事件
    pub cedar_witness: Witness,              // 具体 Request + Entities + 原生 Authorizer 重放裁决
}

pub struct DogwoodValidateFinding {
    pub kind: DogwoodValidateKind,
    pub severity: Severity,
    pub rule_id: Option<String>,
    pub leaf_id: Option<String>,
    pub env: Option<RequestEnvSummary>,
    pub span: Option<(usize, usize)>,
    pub message: String,
    pub remediation: String,
    pub trace_witness: Option<TraceWitness>,
}
```

#### 6 类专属检查项的精确数学触发公式

设环境集为 $\mathcal{E}_{\text{envs}}$，策略集包含规则序列 $R = \{r_1, \dots, r_N\}$，规则 $r$ 在提升后对应的单规则匹配布尔项为 $M_r(\omega) := \big(\llbracket \text{cond}(r) \rrbracket(\text{Aug}(\omega)) = \mathsf{some}(\mathsf{true})\big)$，时序叶 $\ell$ 在 $\omega \in \Omega$ 上的求值布尔值为 $T_\ell(\omega) := \llbracket \psi_\ell \rrbracket(\hat{\tau}(\omega), i)$。记静态基础可达条件（令提升时序槽取自由布尔值时规则 $r$ 匹配）为 $M_r^{\text{free}}(e, \vec{b})$。

1. **`UnsatisfiableTemporalGuard`（时序永假 / 静默失效，`Severity::High` — 若位于 `forbid` 则升为 `Critical`）**
   - **目标**：检出语法与类型合法、但在良构历史空间 $\Omega$ 上恒为假的时序守卫（典型成因：窗口顺序矛盾如要求事件 $A$ 后发生 $B$ 但窗口配置互斥；谓词引用的 `(action, kind)` 在 `.dwschema` 中无产生路径；聚合条件互斥如 `count == 2 && count > 5`；Pin 关联字段在当前作用域下类型交集为空）。
   - **触发公式**：对规则 $r$ 中的时序叶 $\ell$，静态自由布尔松弛下该分支可达（$\exists e, \vec{b}.\ M_r^{\text{free}}(e, \vec{b}[b_\ell \mapsto \top])$），但在全部适用环境 $\varepsilon$ 的良构轨迹空间 $\Omega(\varepsilon)$ 上：
     $$\forall \varepsilon \in \text{Envs}(r),\quad \text{UNSAT}\Big( \llbracket \omega \in \Omega(\varepsilon) \rrbracket \land \llbracket \text{PreGuard}_{r, \ell}(e) \rrbracket \land T_\ell(\omega) \Big)$$
     （对在否定位置使用的叶，对称检验 $\neg T_\ell(\omega)$ 不可满足）。若 $r$ 为 `forbid`，永假时序叶使整条拒绝护栏静默失效（Fail-Open 隐患），触发 `Severity::Critical`。

2. **`RedundantTemporalGuard`（时序永真 / 退化护栏，`Severity::Medium`）**
   - **目标**：检出在一切可达请求与轨迹下恒真的退化时序块（例如：`count_within(1h, A::request{_}) >= 1` 写在 `A` 自身的决策规则上——因 `try_observe` 先将当前 `A::request` 记入 `0..=i`，计数值恒 $\ge 1$！或 `count >= 0`、被同一规则外层子式逻辑蕴含的重复窗口条件）。
   - **触发公式**：在规则 $r$ 到达叶 $\ell$ 的静态前置上下文 $\text{PreGuard}_{r, \ell}$ 下，叶 $\ell$ 的否定恒不可满足：
     $$\forall \varepsilon \in \text{Envs}(r),\quad \text{UNSAT}\Big( \llbracket \omega \in \Omega(\varepsilon) \rrbracket \land \llbracket \text{PreGuard}_{r, \ell}(e) \rrbracket \land \neg T_\ell(\omega) \Big)$$
   - **修复指引**：对于自触发动作 `A::request` 上的 `count_within >= 1` 笔误，提示作者 `Authorizer` 在求值前已记录当前请求事件，前置存在检查应匹配历史完成态 `A::response` 或将阈值调整为 `>= 2`。

3. **`CrossPartitionStateBleed`（跨租户 / 跨会话状态污染，`Severity::Critical`）**
   - **目标**：静态检出因 `.dwschema` 缺失对称 `pin` 或会话隔离粒度不足导致异主体/异会话历史事件干扰当前决策的缺陷（涵盖两类污染通道：存在位跨主体误匹配、全称位 `previous`/`since` 被异主体噪声事件截断）。
   - **触发公式**：设配置声明的期望隔离键集合为 $\mathcal{K}_{\text{iso}}$（默认含 `principal`；若 Schema 存在 `sessionId` 字段则含 `(principal, sessionId)`）。若 $\mathcal{K}_{\text{iso}} \not\subseteq \text{partition\_keys}(\mathcal{P})$，构造双轨迹同构差分查询：设轨迹对 $\omega_1 = (e, \tau)$ 与 $\omega_2 = (e, \tau')$ 具有完全相同的同隔离键子轨迹 $\tau|_{\mathcal{K}_{\text{iso}}(e)} = \tau'|_{\mathcal{K}_{\text{iso}}(e)}$（即当前租户/会话自身发生的历史完全一致），仅异隔离键外部事件不同，满足：
     $$\text{SAT}\Big( \omega_1 \in \Omega \land \omega_2 \in \Omega \land \big(\tau|_{\mathcal{K}_{\text{iso}}(e)} = \tau'|_{\mathcal{K}_{\text{iso}}(e)}\big) \land \big( \text{Authorize}_{\mathcal{P}}(\omega_1) \neq \text{Authorize}_{\mathcal{P}}(\omega_2) \big) \Big)$$
     求解器产出的 $(\omega_1, \omega_2)$ 直接展示“租户 B 的一次操作如何改变租户 A 的授权结果”。

4. **`UnconditionalPermitBypassingTemporalGuard`（无状态或弱条件 Permit 绕过时序护栏，`Severity::Critical`）**
   - **目标**：检出策略集中某条带时序前置条件（如要求 `Approve::response`）的规则 $r_{\text{guarded}} \in \mathcal{P}_{\text{permit}}$ 被另一条无状态（或更宽时序条件）的 `permit` 规则在相同请求静态切片上旁路，使得攻击者在零历史（$\tau = \emptyset$）或未满足 $\psi_{\text{guard}}$ 时依然获得 `Allow`。
   - **触发公式**：对每条含非平凡时序叶（满足 $\gamma_{\text{zero}}(\{r_g\}) \subsetneq \gamma_{\text{may}}(\{r_g\})$）的允许规则 $r_g \in \mathcal{P}_{\text{permit}}$，记其静态请求投影条件为 $S_{r_g}(e)$（将 $r_g$ 中所有时序叶替换为 $\top$ 后的纯静态匹配谓词），记其联合时序前置守卫为 $G_{r_g}(\omega)$。若在某环境 $\varepsilon$ 下满足：
     $$\text{SAT}\Big( \omega = (e, \tau) \in \Omega(\varepsilon) \land S_{r_g}(e) \land \neg G_{r_g}(\omega) \land \big(\omega \in \gamma_\Omega(\mathcal{P})\big) \Big)$$
     （优先在零历史截面 $\tau = \emptyset$ 上探测：$\text{SAT}(e \in \mathcal{E}(\varepsilon) \land S_{r_g}(e) \land \neg \mathcal{Z}(G_{r_g})(e) \land e \in \gamma_{\text{zero}}(\mathcal{P}))$），即报告绕过缺陷并输出旁路规则 ID 与零历史攻击见证。

5. **`ShadowedForbid`（被遮蔽或空交集的冗余 Forbid，`Severity::High`）**
   - **目标**：`cedar-owl` 仅检查 `ShadowedPermit`，未检查死 `forbid`。在安全护栏工程中，编写了 `forbid` 却从未实际拦截任何原本会被 `permit` 放行的请求（因其他 `forbid` 已拦截，或该 `forbid` 与所有 `permit` 的静态/时序条件完全互斥），往往意味着护栏作用域或事件字段名拼写错位。
   - **触发公式**：对每条 $r_f \in \mathcal{P}_{\text{forbid}}$，令 $\mathcal{P}_{-r_f} := \mathcal{P} \setminus \{r_f\}$。若在 $r_f$ 适用的全部环境 $\varepsilon$ 上全集语义等价：
     $$\forall \varepsilon \in \text{Envs}(r_f),\quad \text{UNSAT}\Big( \omega \in \Omega(\varepsilon) \land \big( \omega \in \gamma_\Omega(\mathcal{P}_{-r_f}) \big) \land \neg \big( \omega \in \gamma_\Omega(\mathcal{P}) \big) \Big)$$
     即 $\gamma_\Omega(\mathcal{P}_{-r_f}) = \gamma_\Omega(\mathcal{P})$，判定 $r_f$ 净安全拦截贡献为零。进一步区分根因：若 $\forall \varepsilon,\ \gamma_\Omega(M_{r_f}) = \emptyset$ 则归入 `UnsatisfiableTemporalGuard`；否则报告 `ShadowedForbid`。

6. **`ResponseBasedRateLimitRace`（基于 Response 计数的并发竞态绕过，`Severity::High`）**
   - **目标**：形式化捕获 AWS Dogwood 官方博客揭示的并发 Agent 工具调用反模式——当限流或配额上限（`forbid ... count/sum > C` 或 `permit ... count/sum < C`）在聚合体内仅匹配完成事件 `B::response` 而未匹配请求事件 `B::request` 时，并行发出 $C + k$ 个在途请求（尚未收到首个 `response`）将全部获准放行。
   - **触发公式**：扫描在限流极性（阻断极性：随匹配行数单调递增触发 `Deny`，即 `forbid` 正向 `Agg > C` / `Agg >= C` 或 `permit` 正向 `Agg < C` / `Agg <= C`）下出现的聚合项 $\alpha$。若 $\alpha$ 的 `body` 引用了目标动作 $B$ 的结果谓词 $B\text{::response}$（或自定义非决策完成事件），且未对在途请求 $B\text{::request}$ 施加约束，构造并发交错轨迹验证：
     $$\text{SAT}\Big( \omega = (e, \tau) \in \gamma_\Omega(\mathcal{P}) \land \text{act}(e) = B \land \big| \{ j \in [0, i] \mid \text{sig}(ev_j) = B\text{::request} \land \mathsf{InWin}_W(i, j) \} \big| > C_{\text{limit}} \Big)$$
     当存在由连续 $C_{\text{limit}} + 1$ 个未闭合 `B::request` 组成的合法轨迹全部获 `Allow` 时，触发告警并给出将聚合谓词切换至 `B::request` 的精确修复补丁。
