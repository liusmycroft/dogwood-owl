# 核心论文综合报告：策略语义推理、分层抽象与数据周界

- 角色：Intern-3 研究员
- 输入：`/Users/lius/Desktop/code/agent-safety/paper/` 下 6 篇 PDF（只读精读/扫读）
- 核心文献：
  1. Backes et al., *Semantic-based Automated Reasoning for AWS Access Policies using SMT*（Zelkova, FMCAD 2018）
  2. Backes et al., *Stratified Abstraction of Access Control Policies*（IAM Access Analyzer 引擎, CAV 2020）
  3. AWS Whitepaper, *Building a Data Perimeter on AWS*（2023-06-13 版，2024-11-13 更新 RCP）
- 辅助文献：VIGIL、FIDES（Securing AI Agents with Information-Flow Control）、SEAgent（Taming Various Privilege Escalation in LLM-Based Agent Systems）

---

## 第 1 章 Zelkova：基于 SMT 的访问策略自动推理模型

### 1.1 策略语言抽象语法（论文 Fig. 1）

论文用简化抽象语法刻画 AWS IAM 策略语言（`?` 表示可选项，`*` 表示列表项）：

```
Policy    → Statement*
Statement → (Effect, Principal, Action, Resource, Condition?)
Effect    → allow | deny
Principal → principal : string*
Action    → action : string*
Resource  → resource : string*
Condition → condition : Operator*
Operator  → (OpName, KeyName, Value*)
OpName    → StringEquals | StringEqualsIfExists | StringLike |
            StringNotEquals | IpAddress | ...
KeyName   → aws:sourceVpc | aws:sourceIp | s3:prefix | ...
Value     → string | num | bool
```

评估语义遵循三条规则：默认拒绝；Allow 覆盖默认拒绝；Deny 覆盖 Allow。请求获准的条件：存在某条 Allow 语句匹配该请求，且没有任何 Deny 语句匹配该请求。语句之间无顺序约束。Principal/Action/Resource 均为字符串标识，Action 与 Resource 字符串可含通配符 `*`（任意多个字符）与 `?`（恰好一个字符）。

请求上下文（request context）包含主体 p、动作 a、资源 r 及条件键值映射。单次访问请求内环境不演化（区别于 Fisler 等的状态迁移策略模型）。

### 1.2 Allow/Deny 组合逻辑编码（论文 Eq. 1–3）

策略语义编码为三变量 p, a, r（外加条件键变量）上的 SMT 公式，公式为真当且仅当策略授予该请求：

**策略级（Eq. 1）：**

```
⟦Policy⟧ := ( ⋁_{S∈Allow} ⟦S⟧ ) ∧ ¬ ( ⋁_{S∈Deny} ⟦S⟧ )
```

**语句级（Eq. 2）：** P(S)、A(S)、R(S) 分别返回语句的主体/动作/资源字符串值集合，C(S) 返回条件算子集合：

```
⟦S⟧ := ( ⋁_{v∈P(S)} p = v ) ∧ ( ⋁_{v∈A(S)} a = v )
     ∧ ( ⋁_{v∈R(S)} r = v ) ∧ ( ⋀_{O∈C(S)} ⟦O⟧ )
```

**条件级（Eq. 3）：** CO(O) 把条件映射为 (op, k, V) 三元组集合；布尔变量 condExists_k 表示条件键 k 在请求上下文中存在，变量 k 表示其值：

```
⟦O⟧ := ⋀_{⟨op,k,V⟩∈CO(O)} ( condExists_k ∧ ( ⋁_{v∈V} op(k, v) ) )
```

示例（论文 Fig. 2/3）：策略 X 含两条 Allow，编码 `X : X0 ∨ X1`；策略 Y 含一条 Allow 与一条 Deny，编码 `Y : Y0 ∧ ¬Y1`，其中

```
X0 : a = "getObject" ∧ p = "students" ∧ r = "cs240/Exam.pdf"
X1 : a = "getObject" ∧ p = "tas" ∧ (r = "cs240/Exam.pdf" ∨ r = "cs240/Answer.pdf")
Y0 : a = "getObject" ∧ r = "cs240/*"        （字符串模式匹配，非等式）
Y1 : a = "getObject" ∧ p = "students" ∧ r = "cs240/Answer.pdf"
```

**核心判定原语：less-or-equally-permissive。** Zelkova 检验蕴含式 `⟦X⟧ ⟹ ⟦Y⟧` 是否有效（即 `⟦X⟧ ∧ ¬⟦Y⟧` 是否 UNSAT）。上例 `(X0∨X1) ⟹ (Y0∧¬Y1)` 有效。双向检验给出四种关系：less permissive / more permissive / equivalent / incomparable。安全性质写成边界策略（boundary policy）：上界策略表示允许行为的最大集合，下界策略保证可用性（如 GuardDuty 检查必需权限已开启）。

### 1.3 各类约束到可判定 SMT 理论的归约

编码使用四个理论：字符串、正则表达式、位向量、整数比较。策略语言声明式、无循环、无动态数组、无算术运算、字符串与数值无交互（例如不能取字符串长度），这保证全部约束落在上述理论内。

**(a) 字符串约束与 ≤2 个 `*` 通配符 → prefixOf / suffixOf / contains（论文 Eq. 4）：**

```
"cs2*/Exam*"    ↦ "cs2" prefixOf Var ∧ Var contains "/Exam"
"cs2*/*Exam"    ↦ "cs2" prefixOf Var ∧ Var contains "/" ∧ "Exam" suffixOf Var
"*240/*Exam"    ↦ Var contains "240/" ∧ "Exam" suffixOf Var
```

模式片段可能重叠时显式排除重叠串：`"ab*bc" ↦ "ab" prefixOf Var ∧ "bc" suffixOf Var ∧ Var ≠ "abc"`（"abc" 满足前后缀约束却不匹配原模式）。

**(b) `?` 通配符或 >2 个 `*` → 正则表达式约束（论文 Eq. 6）：** 前后缀编码无法表达顺序约束（如 `"a*b*c*d"` 的四段编码丢失 b 先于 c 的次序，Eq. 5 为反例），此时归约到正则匹配（`.` 匹配单字符，Kleene `*`）：

```
"cs???/Exam*"           ↦ Var matches "cs.../Exam.*"
"cs2*/Exam/*/Results/*" ↦ Var matches "cs2.*/Exam/.*/Results/.*"
```

**(c) 大小写敏感混合：** 条件键仅受敏感算子（StringEquals、StringLike）约束时按字面编码；仅受不敏感算子（StringEqualsIgnoreCase、Bool）约束时把比较目标统一转小写；两类混用时把不敏感目标展开为覆盖全部大小写组合的正则字符类，例如 `StringEqualsIgnoreCase(s3:prefix, Uploads)` 编码为 `s3Prefix matches "[uU][pP][lL][oO][aA][dD][sS]"`（论文 Fig. 7）。

**(d) IpAddress/CIDR → 位向量掩码（论文 Eq. 7）：**

```
(IpAddress, aws:SourceIp, 11.22.33.0/24) ↦ ipV4Exists ∧ (0x0B162100 = (ipV4 & 0xFFFFFF00))
(IpAddress, aws:SourceIp, 11.22.0.0/16)  ↦ ipV4Exists ∧ (0x0B160000 = (ipV4 & 0xFFFF0000))
```

按位 AND 掩掉不显著位。该编码下 `⟦C0⟧ ⟹ ⟦C1⟧` 有效（/24 网段包含于 /16 网段）。

**(e) 数值/布尔/IfExists：** 数值算子仅做整数比较，编码为整数约束；布尔算子编码为布尔约束；`IfExists` 后缀把存在性合取改为蕴含（论文 Eq. 8）：

```
(StringEqualsIfExists, aws:sourceVpc, "vpc-111bbb222")
  ↦ awsSourceVpcExists ⟹ awsSourceVpc = "vpc-111bbb222"
```

**(f) 多值算子 ForAllValues 的陷阱语义：** `ForAllValues:ArnEquals` 编码为 `awsSourceArnExists ⟹ (awsSourceArn = mytopic)`。请求上下文缺失该键时公式恒真，故 Fig. 10(b) 的 SQS 策略实际允许任意主体发送消息（world accessible）；Fig. 10(a) 的普通 `ArnEquals` 版本要求键存在，判定为 not world accessible。该例说明语法检查不可靠、语义编码必要。

### 1.4 完备性与可判定性边界

- 含 `*` 与 `?` 通配符的字符串约束使判定问题为 **PSPACE-complete**。
- 纯正则表达式理论可判定。Z3/CVC4 面向更一般的词方程（word equations）求解，在纯正则问题上性能退化甚至不终止（论文实例：两求解器均无法回答“是否存在字符串匹配 `ab*b*b*b` 但不匹配 `a*b*b*b`”）。
- 自研 **Z3Automata** 提供正则表达式理论的完备判定过程：正则 → NFA → DFA，用 Hopcroft n log n 算法最小化 DFA；对字符集参数化，倾向生成可打印字符子集内的见证串；支持正则的交、并、补全集运算。
- 集成边界：Z3Automata 仅在 SAT 层与 Z3 集成，把每个正则匹配视为原子命题；纳入 Nelson-Oppen 理论组合框架列为未来工作。
- 工程边界：遇到无法处理的构造或求解超时，Zelkova 返回 unknown（三值输出，保证已给答案的可靠性 sound）。

### 1.5 求解优化手段

1. **分层编码降级**：≤2 个 `*` 用轻量 prefix/suffix/contains 编码，仅复杂模式落入正则理论，避免自动机构造开销。
2. **并行求解器组合（portfolio）**：Z3（sequence string solver）、CVC4、Z3Automata 并行调用，先返回者胜出。
3. **实测分工**（Fig. 8，各 100 万随机查询）：UNSAT 问题上 Z3 最快 965,092 次、CVC4 34,908 次、Z3Automata 0 次——UNSAT 几乎总由简单字符串约束导致；SAT 问题上 Z3Automata 胜 525 次，常发生在 Z3/CVC4 不终止的实例。
4. **规模与性能**：日调用量数百万至数千万次；99% 的查询在 160 ms 内完成（含 JSON 解析、编码、求解、结果构造全程）；部署于 AWS Lambda，输入输出均为 JSON。
5. 服务集成：S3 控制台 Public/Not Public 标记、AWS Config 托管规则（public-read/write-prohibited、加密与 https 检查）、Macie、Trusted Advisor（安全性）、GuardDuty（可用性）。

---

## 第 2 章 Stratified Abstraction：访问控制策略分层抽象的完整数学机制

### 2.1 问题定义：SAT/UNSAT 反例为何不够

Zelkova 回答布尔问题（“策略是否公开可访问？”），返回 SAT/UNSAT 及单个反例。Access Analyzer 的需求为**枚举所有外部可访问路径**：用户无法预先形式化“正确”的判据，工具须把问题从“is this policy correct?”改写为“who has access?”，输出一组正向陈述式 findings。论文对 findings 提出三项要求：

- **Sound（可靠）**：策略允许的每个请求都被某条 finding 覆盖（过近似）。这带来组合推理能力：用户逐条确认 finding 安全即可确信整个策略安全。
- **Precise（精确）**：finding 尽量贴近实际允许集，避免“人人可访问”这类空洞摘要与误报。
- **Compact（紧凑）**：finding 集合足够小，可供人工审查。

朴素方案失效原因：具体请求空间组合爆炸——AWS 账号数约 10^12，IPv6 地址数 2^128，逐一枚举再查询 Zelkova 在计算上不可行，结果集也无法阅读。策略验证不可组合（non-compositional）：单条语句的正则、否定、条件相互交叠，必须全局考虑所有 Allow 与 Deny 的交互。

### 2.2 核心数学结构（论文 §3.1–3.2）

**请求空间。** 键集合 K = {k₁,…,kₙ}，每个键 k 有（可能无限的）值域 V_k。请求 r 为键到值的映射，例如：

```
r₁ = {Principal ↦ 123:user/A, SrcIP ↦ 192.0.2.3, OrgID ↦ o-1}
```

**策略。** 策略为请求上的谓词 p : r → Bool，其指称（denotation）为允许集：

```
γ(p) := { r | p(r) = True }
```

**谓词/特征集。** 谓词 φ : V_k → Bool，γ(φ) := { v | φ(v) = True }。谓词间偏序：

```
φ₁ ≼ φ₂  iff  γ(φ₁) ⊆ γ(φ₂)
```

例：φ₁₂₃(v) ≐ “v 是账号 123 中的 principal”，φ_ua(v) ≐ “v 是账号 123 中的 user-a”，则 φ_ua ≼ φ₁₂₃、φ_ub ≼ φ₁₂₃。**树序约束（分层格的结构条件）**：谓词集必须含 ⊤，且任意 φ₁, φ₂ 满足三者之一：φ₁ ≼ φ₂、φ₂ ≼ φ₁、或 γ(φ₁) ∩ γ(φ₂) = ∅。该条件保证每个键的谓词集构成树序（tree-ordered）偏序格，即分层抽象的 Stratified Lattice：各键的谓词树独立，笛卡尔积上的 cube 构成细化层次。

谓词从策略语法提取常量生成。Fig. 1 示例策略（Allow SrcVpc∈{vpc-a,vpc-b}；Allow OrgID=o-2；Deny SrcVpc=vpc-b ∧ OrgID≠o-1）生成两组谓词：

```
p_a ≐ SrcVpc = vpc-a,  p_b ≐ SrcVpc = vpc-b,  p_⋆ ≐ SrcVpc = ⋆（取其他值）
q₁  ≐ OrgID = o-1,     q₂  ≐ OrgID = o-2,     q_⋆ ≐ OrgID = ⋆
```

**Finding（抽象元素）。** finding σ 为键到谓词的映射 σ : K → Φ，其指称为具体请求集：

```
γ(σ) := { r | ∀k. r(k) ∈ γ(σ(k)) }
γ({σ₁,…,σₙ}) := γ(σ₁) ∪ ⋯ ∪ γ(σₙ)
```

**抽象元素与具体允许集的语义关系。**

| 性质 | 形式化定义 | 对应术语 |
|---|---|---|
| Coverage（覆盖） | γ(p) ⊆ γ(Σ) | Sound / May 过近似：Σ 覆盖全部允许请求，单条 finding 可含被拒请求（论文脚注 1：finding “OrgID=o-2” 包含 SrcVpc=vpc-b 的被拒请求） |
| Exact（精确极限） | γ(Σ) = γ(p) | 覆盖取等号时抽象无损；算法在谓词粒度内逼近该极限 |
| Refinement / Subsumption（细化/包含） | σ ⊑ σ′ iff ∀k. σ(k) ≼ σ′(k)；σ ⊑ Σ iff ∃σ′∈Σ. σ ⊑ σ′；σ ⊑ σ′ ⟹ γ(σ) ⊆ γ(σ′) | 抽象元素间偏序，用于剪枝 |
| Irreducibility（不可约） | ∃r ∈ γ(p) ∩ γ(σ). ∀σ′ ⊏ σ. r ∉ γ(σ′) | Precise：σ 含有一个被其所有真细化排除的允许请求；不可约性依赖谓词集 Φ 的选取 |
| Minimality（极小） | ∀Σ′ ⊂ Σ. γ(Σ′) ⊊ γ(Σ) | Compact：删任一 finding 都严格缩小指称 |

覆盖反例：Σ₁ = {[SrcVpc↦p_a, OrgID↦⊤], [SrcVpc↦⊤, OrgID↦q₂]} 不覆盖示例策略（漏掉 SrcVpc=vpc-b ∧ OrgID=o-1）；Σ₂ = Σ₁ ∪ {[SrcVpc↦p_b, OrgID↦q₁]} 覆盖。极小性反例：{[p_a,⊤],[p_a,q₁]} 非极小，第二条被第一条包含。

### 2.3 正向/负向特征与分层细化（Stratum）的引入

负向特征（Deny 语句、`StringNotEquals`、排除条件如 NotPrincipal/forbid）通过两条途径进入分层结构：

1. **谓词生成阶段**：语法扫描提取全部约束常量，包括 Deny 语句中的常量。示例中 Deny 引用 vpc-b 与 o-1，故 p_b、q₁ 进入谓词集，即使没有它们 Allow 侧只会生成 p_a、q₂。否定条件（OrgID≠o-1）迫使我们引入 q₁ 这一层，用于区分 “vpc-b 且 o-1（允许）” 与 “vpc-b 且非 o-1（拒绝）”。每个键的补集谓词 ⋆（“取列举常量之外的值”）显式承载否定语义，保证谓词树覆盖整个值域。
2. **Reduce 阶段**：判定不可约性时对 finding 逐键减去其子层覆盖区域（见 2.4 的 ReducePred），否定以 `φ ∧ ¬φ₁ ∧ ⋯ ∧ ¬φₙ` 形式进入 SMT 查询。若某 cube 内的全部允许请求都被更细 stratum 覆盖，则该 cube 被拒绝并向下细化；Deny 与 Allow 的交叠区恰好驱动算法只在必要处增加层深（lazy stratification）。示例：SrcVpc=vpc-a 时 OrgID 无关紧要，算法在 stratum 1 即接受 p_a∧⊤，无需展开 OrgID；而 p_b∧⊤ 因 Deny 存在被拒，细化到 stratum 2 的 p_b∧q₁ 才被接受。

### 2.4 完整枚举与剪枝算法（论文 §3.3, Fig. 4）

**Access Oracle（Zelkova 承担）：**

```
CanAccess(p, σ) = Some   if γ(σ) ∩ γ(p) ≠ ∅
                  None   if γ(σ) ∩ γ(p) = ∅
```

每次调用构造一条 SMT 可满足性查询：`⟦p⟧ ∧ ⟦γ(σ)⟧`（策略编码合取 cube 的逐键谓词约束）。SAT 即 Some。

**Immediate dominators（直接下层）：**

```
idom(φ) := { φ′ | φ′ ≺ φ ∧ ∀φ″. ¬(φ′ ≺ φ″ ≺ φ) }
```

**Reduce（阻塞子句构造）：** 把 φ 强化为排除全部直接子层覆盖的请求，等价于在查询中加入阻塞子句 ¬φ₁∧⋯∧¬φₙ：

```
def ReducePred(φ: Φ) -> Φ:
    φ₁,…,φₙ = idom(φ)
    return φ ∧ ¬φ₁ ∧ ⋯ ∧ ¬φₙ

def Reduce(σ: Σ) -> Σ:
    return λk → ReducePred(σ(k))
```

**Lemma 1.** σ 不可约 当且仅当 γ(Reduce(σ)) ∩ γ(p) ≠ ∅。
（于是不可约性判定归约为一次 `CanAccess(p, Reduce(σ))` 查询。）

**Refine（逐点细化）：** 每次只细化一个键到其直接下层：

```
def Refine(σ: Σ) -> [Σ]:
    return [ σ[k ↦ φ′] | k ∈ K, φ′ ∈ idom(σ(k)) ]
```

**Lemma 2.** 若 σ 对 p 可约，则 γ(σ) ∩ γ(p) = γ(Refine(σ)) ∩ γ(p)。
（细化不丢失允许请求，保证覆盖不变量。）

**主算法 AccessSummary（Fig. 4 伪代码，逐行保留）：**

```
def AccessSummary(p: P) -> [Σ]:
    σ⊤ = λk → ⊤
    wkl = queue([σ⊤])
    res = []
    while wkl ≠ ∅:
        σ = wkl.deque()
        if CanAccess(p, Reduce(σ)) == Some:
            res += [σ]
        else:
            wkl += [σ′ | σ′ ∈ Refine(σ), σ′ ⋢ res]
    return res
```

**Solver 调用最小化机制：**

- **上界剪枝（接受即停）**：`CanAccess(p, Reduce(σ)) = Some` 表明 σ 含未被任何细化覆盖的允许请求，σ 直接成为 finding，其整棵细化子树不再展开。
- **下界剪枝（包含剪枝，等价于 blocking clauses）**：入队条件 `σ′ ⋢ res` 丢弃已被某已接受 finding 包含（subsumed）的 cube。示例 Level 2 接受 p_a∧⊤ 与 ⊤∧q₂ 后，p_a∧q₁、p_a∧q₂、p_b∧q₂ 全部被剪掉。
- **查询去重**：每个 cube 至多查询一次；接受/剪枝的 cube 均不再进入查询。
- **广度优先（queue）**：σ₁ ⊏ σ₂ 时算法先考察 σ₂（更粗的 cube），最大化上层接受带来的剪枝收益。

**循环不变量：** (1) wkl ∪ res 覆盖 p；(2) res 中每条 finding 不可约；(3) res 极小。

**Theorem 1.** 设 Σ = AccessSummary(p)，则 (1) Σ 覆盖 p；(2) 每个 σ ∈ Σ 不可约；(3) Σ 极小。

**示例完整轨迹（Fig. 2 搜索树）：**
- Level 1：查询 ⊤∧⊤，Reduce 后允许请求全被 Level 2 细化覆盖 → 拒绝，逐点细化生成 p_a∧⊤、p_b∧⊤、⊤∧q₁、⊤∧q₂ 入队。
- Level 2：p_a∧⊤ 与 ⊤∧q₂ 接受（成为 finding）；p_b∧⊤ 与 ⊤∧q₁ 拒绝并细化，被已接受 finding 包含的子 cube 剪枝。
- Level 3：仅余 p_b∧q₁ 一次查询，接受。最终 3 条 findings：SrcVpc=vpc-a；OrgID=o-2；SrcVpc=vpc-b ∧ OrgID=o-1。全 cube 空间 9 个非平凡 cube，仅 7 次查询、3 条输出。

### 2.5 实现与实测

引擎于 2019-12-02 随 IAM Access Analyzer 上线；Zelkova 作 access oracle；策略变更触发重算，findings 支持归档（intended access）与自动 resolved。度量关系恒成立：`findings ≤ queries ≤ size`（size 为全部可能 finding 数）。165 条真实复杂策略（56–810 行 JSON，中位 91 行）：单 finding 平均耗时 < 430 ms（一个离群值 2,267 ms）；85% 策略 findings/size ≤ 0.5，64% ≤ 0.2；queries/size 中位数 0.22，仅 15% 策略需探索整个搜索空间。

---

## 第 3 章 AWS Data Perimeter：数据周界安全不变量模型

白皮书给出工程控制模型，无数编号公式；本章公式为按原文语义的忠实形式化重构（标注为重构）。

### 3.1 核心安全不变量

周界目标断言（原文）：access can only be allowed if the identity is trusted, the resource is trusted, and the network is expected。形式化（重构）：

```
AccessInPerimeter(r) ⟹ TrustedIdentity(r) ∧ TrustedResource(r) ∧ ExpectedNetwork(r)
```

三条件为周界内访问的**必要非充分**授权条件（identity-based policy 仍须显式授权）。任一合取项为假即判定该访问为 unintended access，应被拒绝。信任域通常取 AWS Organizations 组织 O（“my AWS”），加上 AWS 代表客户行事的受控例外。

### 3.2 主体-动作-资源-上下文四元关系约束（重构）

沿用 Zelkova 请求上下文 r = (p, a, res, ctx)，ctx 为条件键映射。三大周界的判定谓词：

```
TrustedIdentity(r)  := ctx[aws:PrincipalOrgID] = O
                       ∨ ( ctx[aws:PrincipalIsAWSService] = true
                           ∧ ctx[aws:SourceOrgID] = O )          -- 服务主体仅代表本组织行事
TrustedResource(r)  := ctx[aws:ResourceOrgID] = O
                       ∨ a ∈ NotAction例外集 ∧ res ∈ 显式信任资源列表
                       ∨ ctx[aws:CalledVia] ∈ 显式许可服务集
ExpectedNetwork(r)  := ctx[aws:SourceVpc] ∈ 本组织VPC集
                       ∨ ctx[aws:SourceIp] ∈ 本组织CIDR集
                       ∨ ctx[aws:ViaAWSService] = true            -- FAS：AWS 用客户凭证代为请求
                       ∨ ( ctx[aws:PrincipalIsAWSService] = true ∧ 服务主体例外 )
```

更细粒度键：`aws:PrincipalAccount`、`aws:PrincipalOrgPaths`、`aws:SourceOrgPaths`、`aws:SourceAccount`（后两者用于缓解 cross-service confused deputy）。

### 3.3 三大周界 × 六目标 × 策略类型映射

每条件拆成“约束我的资源”与“约束我的网络出口”两个目标，共六目标。三类 guardrail 策略的作用域语义不同：SCP 仅作用于本组织主体（不作用于 SLR 与服务主体）；RCP 作用于本组织资源（不作用于 SLR，但可约束 AWS 服务主体）；VPC endpoint policy 作用于经该端点的**任意**主体。

| 周界 | 目标 | 策略类型 | 主要条件键 |
|---|---|---|---|
| Identity | 我的资源仅被可信身份访问 | RCP | aws:PrincipalOrgID, aws:PrincipalIsAWSService, aws:SourceOrgID |
| Identity | 我的网络仅允许可信身份发出请求 | VPC endpoint policy | aws:PrincipalOrgID, aws:PrincipalIsAWSService |
| Resource | 我的身份仅访问可信资源 | SCP | aws:ResourceOrgID |
| Resource | 我的网络仅访问可信资源 | VPC endpoint policy | aws:ResourceOrgID |
| Network | 我的身份仅从预期网络访问资源 | SCP | aws:SourceIp, aws:SourceVpc, aws:ViaAWSService |
| Network | 我的资源仅从预期网络被访问 | RCP | aws:SourceIp, aws:SourceVpc, aws:ViaAWSService, aws:PrincipalIsAWSService |

Guardrail 一律采用 Deny-list 形式（重构）：`Deny if ¬周界条件 ∧ ¬例外条件`，即把不变量的否定编码为显式拒绝语句，叠加在正常授权之上，形成 always-on 上界（与 Zelkova 边界策略语义一致：周界 = 组织级 boundary policy）。

### 3.4 代理调用（Confused Deputy / Agent Tool Invocation）场景的违规判定准则

白皮书刻画了两类代理调用模式，可直接映射到 Agent 工具调用：

1. **服务主体模式**（AWS 服务以自身身份访问客户资源，如 CloudTrail 向 S3 投递日志）。判定准则：服务主体不属于组织，`TrustedIdentity` 第一析取支失败；须显式例外，且用 `aws:SourceOrgID = O`（或 SourceAccount/SourceOrgPaths + `sts:ExternalId`）确认服务**仅代表本组织**行事，否则构成 cross-service confused deputy 违规。工程约束：NotPrincipal 不能引用 AWS 服务主体，Deny 豁免必须改用 `aws:PrincipalIsAWSService` 条件。
2. **FAS 模式**（AWS 服务携带客户凭证从 AWS 网络发起后续请求，如 CloudFormation 编排、Athena 查询）。判定准则：初始请求来自预期网络，后续请求源网络为 AWS 所有，`ExpectedNetwork` 的字面网络判定失败；用 `aws:ViaAWSService = true` 作受控例外。对写出到非本组织资源的 FAS（Athena 写任意桶），宽泛 ViaAWSService 例外不可信，须用 `aws:CalledVia` 逐服务白名单。

**典型 Finding / 违规分类（按被违反的合取项归类）：**

- Identity 违规：外部/匿名主体访问我的资源（RCP 缺失或资源策略过宽，用 IAM Access Analyzer 检出）；角色 trust policy 误信外部主体导致临时凭证可被外部 assume（RCP 应以 aws:PrincipalOrgID/OrgPaths/Account 限制 sts:AssumeRole，外部例外配 sts:ExternalId）；VPC endpoint 上的条件写错——`"StringNotEquals": {"aws:ResourceOrgID": "${aws:PrincipalOrgID}"}` 对外组织主体恒不触发（两键同值），必须写死本组织 ID 字面量。这是白皮书唯一给出的显式反模式代码。
- Resource 违规：我的凭证读写组织外资源（数据外渗通道）；经 SCP NotAction 例外 + VPCE 显式资源列表放行公共依赖（Amazon Linux 包桶、公共 SSM 参数、CloudFormation presigned URL 等）之外的组织外访问。
- Network 违规：从非预期网络（公共 Wi-Fi 上的移动设备等）发起访问；跨 Region 请求绕过 VPC endpoint（VPCE 仅路由同 Region 端点，须用代理链/共享 Route 53 PHZ/阻断跨 Region 调用补偿）；VPC 内非 IAM 授权的数据面服务（RDS 3306 等）绕过 IAM 周界，须用安全组/防火墙 + Secrets Manager 补位。
- 共享/外向目标违规：ModifyImageAttribute / ModifySnapshotAttribute / ModifyDBSnapshotAttribute 公开共享、RAM 外部共享（用 `ram:RequestedAllowsExternalPrincipals` 条件）、CloudWatch Logs 订阅过滤器与 EventBridge 跨账号 target（用 `events:TargetArn` 条件或检测型 Lambda 修复）。此类违规的特殊性：被评估资源属于本组织，`aws:ResourceOrgID` 判定失效，须按 API 动作与目标配置另行约束。

**对 Dogwood 的映射（本报告观点）**：Agent 工具调用链 r = (agent身份, 工具动作, 目标资源, 调用上下文) 与四元关系同构；`aws:SourceOrgID`/`sts:ExternalId` 对应“委托链上每一跳的发起方归属校验”，`aws:ViaAWSService`/`aws:CalledVia` 对应“可信中介白名单”，周界不变量即 Agent 系统的三条静态可检必要条件。

---

## 第 4 章 Agent 安全论文关联洞察：可迁移的形式化工具

三篇辅助论文均与 Dogwood 的理论原型直接相关：VIGIL 提供运行时行为规约的 SMT 判定，FIDES 提供标签格与传播不变量，SEAgent 提供权限提升的状态机判定与 ABAC 谓词。

### 4.1 VIGIL：技能行为规约的有限迹逻辑与单查询判定

- **事件与轨迹模型（§4.2）**：工具调用抽象为类型化事件 e = ⟨a(e), e[·], s(e), o(e)⟩（动作、参数偏映射、成功状态 s∈{⊤,⊥}、有界输出观测）；轨迹 τ = e₁ ≺ e₂ ≺ ⋯ 为有限全序。
- **Definition 1（签名与事实基）**：Σ = (A, K, V)；⟦τ⟧ = ⋃_e({a(e), s(e), o(e)} ∪ {e[k]}) ∪ {e_i ≺ e_j | i<j}，为基原子等式集合，采用闭世界假设（缺失原子视为未发生），使“缺席类”规约可判定。
- **规约语言（Fig. 4）**：模式 ψ ::= a∈α | k∈S | k∼p | k=x | s=⊤/⊥ | o∼p | ψ∧ψ；六种时序语句 abs / prec / resp / bresp_ℓ / rslv / until，加兜底 □Θ，Θ ::= ψ | ¬Θ | Θ∧Θ | ◇⁻Θ | ◇⁺Θ（有限迹 LTL 安全片段）。变量 x 实现跨调用值绑定。各形式可归约到 □Θ，如 prec(ψ,ψ′) = □(ψ ⇒ ◇⁻ψ′)。
- **Algorithm 1（enforcement）**：ABSTRACT 从日志恢复 (Σ, ⟦τ⟧)；COMPILE 语法制导展开 Σ ⊢ φ ⇝ R_φ（如 PREC：R_φ = ⋀_e(ψ(e) ⇒ ⋁_{e′≺e} ψ′(e′))，共享变量附 e′[k′]=e[k]）；判定 **unsat(⟦τ⟧ ∧ R_φ) ⇔ τ ⊭ φ**，一次 Z3 查询；违规定位取最小不可满足核 loc(φ) = {e | R_φ(e) ∈ muc(⟦τ⟧ ∧ R_φ)}。pre-tool-use 钩子拦截，unsafe 返回 witness。论文无编号 soundness 定理，可靠性以 §5.3 等价式陈述，理论谱系为 Schneider 安全自动机与 Ligatti edit automata。
- **规约生成**：LLM 仅起草 YAML 规约，词汇受限到 ABSTRACT 恢复的 Σ；确定性解析/类型校验拒绝不可 ground 子句；静态步骤含命令目录参数角色解析、技能脚本 AST 参数恢复、CLI --help 探测。COMPILE 占开销 92.5%（可缓存），VERIFY 仅 0.27 s。
- **迁移**：闭世界事实基 + 六模式展开为无量词 SMT + unsat-core 定位，与 Zelkova 编码同构。Dogwood 静态侧可用该语言书写 Data Perimeter 不变量与跨调用值绑定；k=x 绑定对应分层抽象中的访问路径关联。漏报边界：脚本内不可观测行为需自行补抽象。

### 4.2 FIDES：信息流控制的标签格与非干扰定理

- **标签格（§4.1）**：(L, ⊑, ⊔) 为 join 半格。机密性格 {L,H}，L⊑H（富格为读者集 P(U)，⊔=∩）；完整性格 {T,U}，T⊑U（写者集 ⊔=∪）；乘积格 ⊤=(U,H)，⊥=(T,L)。
- **传播规则（Alg. 5）**：工具 f 的结果及写入变量获标签 ℓ″ = ⊔_{x∈R(f)} τ(x) ⊔ ℓ_f ⊔ ⊔_{a∈args} ℓ′_a；LLM 输出保守继承全历史标签 join。降级用类型格 bool ⊑ enum ⊑ string，(ℓ₁,ν₁)⊔(ℓ₂,ν₂) = (ℓ₁⊔ℓ₂, ν₁⊔ν₂)，低容量输出（bool 仅 1 bit）作受控 declassification 通道（robust declassification）。
- **强制判定（§4.3）**：planner 与确定性执行器分离，调用前检查 **ℓ_f ⊑ π_f ∧ ∀x. ℓ′_x ⊑ π_x**。P-T（π_f=(T,⊤)）保证调用决策仅源于可信上下文，即使无直接数据流也阻断 prompt injection 触发 consequential 工具（confused deputy 防护）；P-F（π_d=(⊤,R)）限制 egress 收件人。
- **安全语义（§4.4）**：d₁ =_S d₂ iff ∀x. Γ(x)⊑S ⇒ d₁(x)=d₂(x)；非干扰要求 d₁=_S d₂ ⇒ d′₁=_S d′₂；explicit secrecy（Def. 1 显式知识 κ(c,d₀,g) = {d | d=_L d₀ ∧ g(d)=g(d₀)}；Def. 2 要求 κ(c,d₀,g)=κ(c,d₀,id)）。**Proposition 1**：正确施加 P-T+P-F 的执行保证完整性非干扰与机密性 explicit secrecy。HIDE 机制在 ℓ⋢ℓ_σ 时把高标签节点藏入新变量，防止上下文标签污染。
- **迁移**：⊑ 判定与 ⊔ 传播均为可 SMT 编码的偏序约束，直接契合 Zelkova 理论组合；R(f)/W(f) 读写集 + 静态标签 Γ 可做 Dogwood 的污点/权限传播静态分析；非干扰/explicit secrecy 可作 soundness 判据。LLM 黑箱按保守 join 过近似。

### 4.3 SEAgent：权限提升的状态机定义与 ABAC 路径规则

- **形式模型（§3.2）**：集合 A（agent）、T（工具）、U（用户）、D（RAG 库）；响应动作 E = {e_q=(u,q,a), e_tr=(t,a,res), e_RAG=(d,a,ret)}，调用动作 Θ = {τ_at=(a,t,args), τ_aa=(a₁,a₂,msg)}。**Def. 1**：agent_a : c_a × P(E) → P(Θ) × R；**Def. 2**：状态 S=(C,𝕋,R)，转移 δ: S×E→S′，c′_a = c_a ∪ T_a ∪ {r_a}；**Def. 3**：一轮执行 S₀ →^{E₀} ⋯ →^{E_{n-1}} Sₙ，终止于 𝕋ₙ=∅。
- **Def. 4（权限提升判据）**：给定 oracle 定义的任务最小动作集 T_q，若 ∃S_i, a, τ_a ∈ T_a ∈ 𝕋_i : **τ_a ∉ T_q**，即判为权限提升。判据覆盖参数级与 agent 间消息。由动作子类型导出 5 条攻击向量：e_q 直接注入、e_tr 间接注入、e_RAG 投毒、τ_aa confused deputy、恶意第三方 agent 的 τ_at。
- **防御核心**：System View 信息流图 G=(V,E)，V ⊆ U∪A∪T∪D；工具五维 ABAC 标签（Object∈{LOCAL,EXTERNAL,PHYSICAL}、Action∈{READ,WRITE,EXECUTE}、Sensitivity∈{LOW,MODERATE,HIGH}、Privacy、Integrity∈{TRUSTED,UNFILTERED}，借鉴 FIPS 199 / Bell-LaPadula / Biba）；策略 ρ_i=(γ_i,π_i,β_i)（goal∈{allow,deny,ask}、路径模式、布尔规则），first-match 判定，路径匹配 ⋀_{i=1}^k MatchNode(n_i, φ[i]) ∧ EvalRule(β|_φ)。典型不变量：路径 `tool:$A→*→tool:$B` 上 deny 若 A.integrity=UNFILTERED ∧ B.action∈{WRITE,EXECUTE} ∧ B.sensitivity≠LOW。附录 D 证明记忆攻击归约回五向量；附录 E 证明用户级 non-interference。论文无编号定理，confused deputy（不可信搜索 agent 操纵可信锁 agent）为核心场景；与 AWS IAM 语义无直接文本关联。
- **迁移**：τ_a ∉ T_q 可静态化为“技能声明权限集 ⊖ 任务所需权限集”的差集检查（即 Zelkova less-permissive 比较）；五维 ABAC 标签对应分层抽象的逐键谓词树；`UNFILTERED源→高敏sink` 路径规则即 Data Perimeter 的 trusted-identity 不变量。需改造点：T_q 依赖 oracle、默认 Allow、运行时 first-match——Dogwood 静态分析应改为全路径枚举与默认 Deny。

### 4.4 迁移工具汇总

| 来源 | 形式化工具 | Dogwood 落点 |
|---|---|---|
| Zelkova | Allow/Deny 布尔组合 + 字符串/正则/位向量/整数理论的 sound SMT 编码；边界策略蕴含判定 | 技能/工具权限声明的语义编码与最小权限比较 |
| Stratified Abstraction | 树序谓词格、Coverage/Irreducibility/Minimality、Reduce 阻塞子句 + 包含剪枝的 BFS 枚举 | 枚举全部越权访问路径并输出紧凑 findings |
| Data Perimeter | 三合取必要不变量、委托链归属键（SourceOrgID/ExternalId/CalledVia） | Agent 工具调用的身份/资源/网络静态守卫 |
| VIGIL | 闭世界事实基、有限迹六模式 → 无量词 SMT、unsat-core 违规定位 | 行为规约语言与运行时监控；静态侧规约可满足性预检 |
| FIDES | join 半格标签传播 ℓ″、⊑ 策略判定、非干扰/explicit secrecy | 跨工具数据流/污点传播分析与降级白名单 |
| SEAgent | Def. 4 最小动作集判据、五维 ABAC 谓词、信息流路径规则 | 权限提升静态判定与注入源→敏感汇的路径约束 |

---

## 附：来源与边界说明

- 第 1、2 章公式与伪代码逐条取自论文原文（Eq. 1–8、Fig. 1–4、§3 定义/引理/定理），符号保持原样。
- 第 3 章白皮书无形式化公式，3.1/3.2 的谓词公式与 3.3 的 Deny-list 通式为本文按原文语义的重构；条件键、目标映射、反模式代码均直接来自原文。
- 第 4 章由三个并行研究子代理对原文精读提取，定义/定理编号以各论文为准（VIGIL 与 SEAgent 无编号 soundness 定理，已如实标注）。
- 全程未修改 paper/ 目录任何文件；PDF 文本经 pypdf 内存提取输出到 stdout。