# Dogwood 源码解构与 AgentCore 静态分析线索报告

- 研究员：Intern-1
- 日期：2026-12-04
- 源码快照：`/Users/lius/Desktop/code/agent-safety/dogwood`（workspace 版本 1.2.0，最近提交 c7124710，2026-11-19）
- 网页来源：英文原版 `https://aws.amazon.com/blogs/opensource/introducing-dogwood-runtime-verification-for-ai-agents/`（2026-08-06，作者 Marc Brooker、Joseph Tassarotti、Jean-Baptiste Tristan）。中文版与英文版内容对应，本报告术语以英文原版为准。
- 路径约定：下文所有相对路径均相对仓库根 `dogwood/`。
- 只读声明：本报告全程未修改 dogwood 仓库任何文件。

---

## 1. 项目全景与模块拓扑

### 1.1 定位与语言

Dogwood 是面向 AI Agent 及其工具的治理语言。它兼容 Cedar 策略语法，并增加时序条件（`formerly`、`since`、`previous`、窗口聚合），使策略能回看事件历史（`README.md:3-14`）。仓库提供**参考解释器**，官方明确声明其不适用于生产授权（`README.md:16-20`）。核心语义基于度量一阶时序逻辑 MFOTL（博客 "Temporal logic" 节）。

实现语言为 Rust（edition 2024，resolver 2，根 `Cargo.toml`）。形式化规约使用 Lean 4.34.0（`dogwood-lean/`，独立 Lake 项目，不参与 Cargo 构建）。Rust 源码内嵌 Verus 验证注解（依赖 `vstd = "=0.0.0-2026-09-20-0158"`，`dogwood-language/Cargo.toml:91`）。

### 1.2 Workspace 成员与职责（根 `Cargo.toml:6-38`）

| Crate | 职责 | 关键依赖 |
|---|---|---|
| `dogwood-syntax` | 共享策略文法（pest）与无损具体语法（CST）、词法、解析预算 | pest 2 / pest_derive 2 |
| `dogwood-language` | 唯一语义前端：parser、宏展开、lowering、验证、解释器、Authorizer、可插拔引擎 | cedar-policy `=4.14.0`、cedar-policy-core `=4.14.0`、rhai 1（decimal/sync）、vstd、miette 7、sha2 0.10 |
| `dogwood-formatter` | 保留源码的 pretty-printer，作用于 authored token 流 | 仅 dogwood-syntax |
| `dogwood-ops` | 宿主中立操作层（schema/policy 进、可序列化报告出）+ 逐事件 `LiveAuthorizer`；CLI 与 WASM/Python 绑定共享 | dogwood-language、serde |
| `dogwood-cli` | `dogwood` 二进制（validate/lower/replay/explain/format/schema），薄壳 | clap 4、ops、formatter |
| `dogwood-docs` | 语言指南 + 93 个 CLI 校验的示例 bundle；示例失效即构建失败 | dev: escargot 0.5 |
| `dogwood-lsp` | 编辑器无关 LSP 服务器（诊断、语义 token、stdio） | lsp-server 0.10、lsp-types 0.97 |
| `dogwood-language/lean-dependent` | 测试 crate：验证 Lean 前端可作为依赖链接（feature `lean`） | — |

仓外关联：`dogwood-lean/bridge/`（独立 Rust workspace，导出 crate 内部产物为 JSON 供 Lean 比对）；WASM 绑定 `@aws/dogwood-wasm` 在仓外（`dogwood-ops/README.md`）。

### 1.3 dogwood-language feature flags（`dogwood-language/Cargo.toml`）

- `corpus`：嵌入时序回归语料（`src/corpus.rs`，include_dir），供替代引擎对照。
- `mcp-schema`：MCP tools/list 清单 → Cedar action schema（依赖 cedar-policy-mcp-schema-generator `=0.7.0`、mcp-tools-sdk `=0.5.0`）。
- `net`：为 provider 脚本注册 `http_get`（默认关闭；无主机/IP 校验，`README.md:188-193`）。
- `experimental-arithmetic`：时序比较操作数上的 `+ - *` 算术（实验）。
- `frontend-export`：前端各阶段 JSON 导出，供差分测试（`src/api/frontend_export.rs`）。
- `lean-frontend`：链接 Lean 前端，支持 `Frontend::Lean` / `Frontend::Shadow`（`src/frontend.rs`）。

### 1.4 形式化规约（双轨）

**Lean 4（`dogwood-lean/`）**：基于 cedar-lean v4.14.0，描述 Dogwood 1.2 语义。
- `Dogwood/Spec/`：规约本体。核心定义含 `Temporal.Sat`、`PolicySet.Valid`、`PolicySet.authorize/decideWith`、`Event.Conforms`、`Log.submit/decide`、`Run.Meets`；子目录 `Spec/Temporal/{Syntax,Semantics,Typing,Safety,Scopes,Horizon,Readings}`。
- `Dogwood/Eval/`：可执行判定程序（eval/authorize/replay/validationFindings/conformsB）。
- `Dogwood/Thm/`：约 60 个定理模块（Soundness、DecisionSoundness、Monitorable、Horizon、MaxHorizon、Partition、Partitioned、Pins、Mirror、Conservative、Contract、Ingest、Log 等，目录实测）。已证明定理包括 `soundness`、`decision_sound`、`eval_iff`、`authorize_eq`、`replay_eq`、`sat_horizon`、`authorize_drop_horizon`、`leafHolds_iff_partition`、`authorizePart_eq_authorize`、`pin_enforced`、`authorize_dichotomy`、`sat_scale`、`ingest_strictlyIncreasing`、`Thm.Frontend.relativization_correct`（`dogwood-lean/README.md`）。
- `Dogwood/Frontend/`：Rust 前端（parser 之后）逐阶段 Lean 移植（Macros/Derive/Cedarify/Augment/Validate/LeafPasses/Diff/Identity），可经 `lean-frontend` 替换 Rust 前端。
- 公理审计：`Axioms.lean` + `scripts/check.sh`，仅允许 propext/Classical.choice/Quot.sound，禁 sorry/native_decide。

**Verus（Rust 内嵌）**：`verus!` 宏覆盖 `dogwood-language/src/ast.rs`、`src/extension/mod.rs`、`src/extension/temporal/{ast,check,mod}.rs`。AST 递归遍历带终止度量（`ast.rs:447` `pub open spec fn expr_height(e: Expr) -> nat`；`temporal/check.rs` 的 `cond_height`），宏展开/替换的良构性在 Verus 下验证。

### 1.5 测试全貌

- `dogwood-language/tests/`：84 个顶层测试文件；src 内 40 个文件含 `#[cfg(test)]`。语料分类 harness：passing/{examples, cedar_only, temporal_only, provider_only, macros, mixed}、pending_fix、experimental、expected_failures、docs_as_tests。规模约 temporal_only 578、macros 155、provider_only 94、cedar_only 33、mixed 28 个 case。代表：`error_message_differential.rs`（pest vs Cedar lalrpop 错误差分）、`pin_partition_differential.rs`、`fail_closed.rs`、`decimal_equality_matches_cedar.rs`。
- `dogwood-docs/examples/`：93 个 bundle（policy + schema [+ trace/providers]）。harness（`dogwood-docs/tests/examples.rs`）对每个 bundle 跑 `validate`、`explain`（逐字节比对 explain.out）、`replay`（逐字节比对 expected.out）。
- `dogwood-lean/conformance/`：80 个 probes + 43 个 frontend-probes；`run.sh` 经 bridge 导出 crate 的验证发现与逐事件裁决为 JSON，Lean 可执行规约比对；`baseline.txt` 记录已知分歧；`gen-run.sh SEED COUNT` 随机生成 bundle 做三路差分（frontend/默认/partitioned）。
- 其他：`dogwood-formatter/tests/ast_equivalence.rs`（格式化前后 AST 等价）；`dogwood-ops/tests/live.rs`；`dogwood-cli/tests/{format,replay_rejections}.rs`；`dogwood-lsp/tests/` 19 个文件（诊断、语义、并发、协议矩阵、stdio 黑盒）。
- `src/conformance.rs`：运行时数据符合性检查（事件签名、请求上下文、provider 输出类型），对应 `Dogwood.Spec.Conformance`。

---

## 2. Dogwood 策略语言完整语法与 AST 定义

### 2.1 策略文件结构（`dogwood-syntax/src/grammar.pest`）

文法是 Cedar 上游 LALRPOP 文法（cedar-policy-core v4.10.0）的 pest 翻译，加 Dogwood 扩展。顶层产生式（grammar.pest:164）：

```pest
policies = { SOI ~ (def_decl | policy)* ~ EOI }
```

`.dw` 文件仅含两类顶层项：宏定义 `def_decl` 与规则 `policy`，自由交错。无 import；event schema 与 provider 声明在独立文件（`.dwschema`、`providers.json`）。注释仅 `//` 行注释。

**宏定义**（grammar.pest:173-176）：
```pest
def_decl = { kw_def ~ def_kind ~ ident ~ "(" ~ param_list? ~ ")" ~ "{" ~ block_inner ~ "}" ~ ";" }
def_kind = { kw_def_cedar | kw_def_temporal }    // "cedar" | "temporal"
param    = ${ "?" ~ ident }
```

**规则**（grammar.pest:183-210）：
```pest
policy       = { annotation* ~ effect ~ "(" ~ scope ~ ")" ~ cond* ~ ";" }
annotation   = { "@" ~ any_ident ~ ("(" ~ string ~ ")")? }
scope        = { (variable_def ~ ("," ~ variable_def)*)? ~ ","? }
variable_def = { any_ident ~ (":" ~ name)? ~ (kw_is ~ add)? ~ (rel_op ~ expr)? }
```
effect 在语法层为任意标识符，语义层强制 `permit`/`forbid`。scope 三元组支持 `==`、`in`、`is Type [in e]`、模板槽 `?principal`/`?resource`；`principal : User` 旧语法解析后报"改用 is"诊断。

**条件子句**（grammar.pest:240-265）：
```pest
cond             = { cond_kw ~ (extension_marker | guardrails_tag? ~ "{" ~ expr ~ "}") }
extension_marker = { dialect_tag ~ "{" ~ block_inner ~ "}" }   // temporal { … }
```
- `when`/`unless` 子句任意数量、隐式合取；`unless {B}` 等价 `when {!B}`。
- `temporal { … }` 是真子语言标记：块体以原始文本（`block_inner`，平衡花括号、跳过注释与字符串）捕获，分派给时序子解析器（`dogwood-language/src/extension/temporal/grammar.pest`）。它同时是表达式 `primary`（grammar.pest:373-382），可内嵌：`when { context.x > 5 && temporal { … } }`。
- `guardrails { … }` 是裸 `when { … }` 的透明糖，解析器丢弃该 tag（grammar.pest:251-255 注释）。

**Cedar 表达式优先级塔**（grammar.pest:279-382）：`if/then/else` → `||` → `&&` → 关系（`rel_op`/`has`/`like`/`is`，不可链式）→ `+ -` → `* / %`（`/ %` 解析后拒绝）→ 一元 `!`/`-`（同类连写允许，混合拒绝）→ 成员访问（`.field`、`(args)`、`[expr]`）→ primary（temporal 标记、字面量、槽、实体引用、名字、括号、集合、记录）。`=` 被捕获以产生"是否想写 =="提示。

### 2.2 表面 Cedar AST（`dogwood-language/src/ast.rs`，crate 私有）

```rust
pub struct PolicySet { pub policies: Vec<Policy>, pub defs: Vec<MacroDef> }        // ast.rs:83
pub struct MacroDef { pub span: Span, pub name: String, pub params: Vec<MacroParam>, pub body: MacroBody }  // ast.rs:96
pub enum MacroBody { Cedar(Expr), TemporalCondition(temporal::ast::Condition), TemporalValue(temporal::ast::Term) }  // ast.rs:121
pub enum Effect { Permit, Forbid }                                                  // ast.rs:133
pub struct Policy { pub span: Span, pub annotations: Vec<Annotation>, pub effect: Effect, pub scope: Scope, pub conditions: Vec<Cond> }  // ast.rs:141
pub struct Scope { pub span: Span, pub principal: cedar_ast::PrincipalConstraint, pub action: cedar_ast::ActionConstraint, pub resource: cedar_ast::ResourceConstraint }  // ast.rs:178
pub struct Cond { pub span: Span, pub keyword: CondKeyword, pub body: Expr }        // ast.rs:188
pub enum CondKeyword { When, Unless }
pub struct Expr { pub kind: ExprKind, pub span: Span }                              // ast.rs:214
```

`ExprKind` 全部变体（ast.rs:268-349）：
`Lit(cedar_ast::Literal)`、`Var(cedar_ast::Var)`、`Slot(cedar_ast::SlotId)`、`Extension(Extension)`（temporal/provider 标记洞，Cedar AST 无对应物）、`UnaryApp{op: UnOp, expr}`、`BinaryApp{op: BinOp, left, right}`、`GetAttr{expr, attr}`、`HasAttr{expr, attrs: Vec<String>}`、`Like{expr, pattern: Vec<PatternElem>}`、`Is{expr, entity_type, in_expr}`、`IfThenElse{cond, then_expr, else_expr}`、`Set(Vec<Expr>)`、`Record(BTreeMap<String, Expr>)`、`Call{name, args}`（未解析函数形调用，宏展开期解析）、`MethodCall{receiver, method, args}`（未识别方法，可能是 provider 输出方法，lowering 期裁决）、`ParamRef{name}`（宏体内 `?p`）。

设计要点：递归 spine 与运算符为 Dogwood 自有（保留表面语法如 `!=`/`>`），叶子值类型直接复用 `cedar_policy_core::ast`；每个节点带 `.dw` 源 Span，lowering 时盖到 Cedar 节点上使诊断指向精确子表达式（ast.rs:1-29 模块文档）。

**BinOp**（ast.rs:359-387）：`Eq, NotEq, Less, LessEq, Greater, GreaterEq, And, Or, Add, Sub, Mul, In, Contains, ContainsAll, ContainsAny, GetTag, HasTag, IsInRange, Offset, DurationSince, DecimalLessThan, DecimalLessEq, DecimalGreater, DecimalGreaterEq`。

**UnOp**（ast.rs:395-417）：`Not, Neg, IsEmpty, Decimal, Datetime, Duration, Ip, IsIpv4, IsIpv6, IsLoopback, IsMulticast, ToDate, ToTime, ToMilliseconds, ToSeconds, ToMinutes, ToHours, ToDays`。

表达式语言能力（guide/02-policy-language.md）：算术仅整数 `+ - *`；内建构造器 `decimal("…") datetime("…") duration("…") ip("…")`；decimal 仅 `==`/`!=`，排序用 `.lessThan` 等方法；集合方法 `.isEmpty/.contains/.containsAll/.containsAny`；实体 `.getTag/.hasTag`；`like` 模式 `*` 通配；索引 `e["key"]` 须字符串字面量；变量仅 `principal/action/resource/context`。provider 调用形如 `Ns::Fn(args).field…`，参数限 context/principal/resource 属性路径、字面量或其集合。

### 2.3 时序子语言 AST（`dogwood-language/src/extension/temporal/ast.rs`；经 `temporal_ast` 模块公开）

```rust
pub struct Condition { pub span: Span, pub kind: ConditionKind }                    // ast.rs:63
pub enum ConditionKind {                                                            // ast.rs:71
    And { left: Box<Condition>, right: Box<Condition> },
    Or  { left: Box<Condition>, right: Box<Condition> },   // 仅内部：pin 相对化重写合成，表面文法无 ||
    Not { inner: Box<Condition> },
    Formerly { within: WithinSpec, body: Box<Condition> },
    Previous { within: WithinSpec, body: Box<Condition> },
    Since { left: Box<Condition>, within: WithinSpec, right: Box<Condition> },
    Predicate(Predicate),
    Comparison { op: CmpOp, left: Term, right: Term },
    Exists { var: TypedBinder, body: Box<Condition> },
    Tp { var: BinderSlot },
    Call(Call),                       // 瞬态：宏调用，展开后消失
    SigilRef { sigil: Sigil, name: String },  // 瞬态：宏体内 ?p/$t
    Refine { base: Box<Condition>, fields: Vec<NamedArg>, span: Span },  // 瞬态：谓词字段精化
}
```

算子语义（源码文档 + guide/04-temporal-expressions.md）：
- `formerly within <W> <body>`：窗口内某过去时点 body 成立。
- `previous within <W> <body>`：仅检查紧邻前一时点 i−1；i=0 为 false。
- `<left> since within <W> <right>`（中缀）：窗口内存在锚点 j 使 right 成立，且 left 在 [j+1, i] 每步成立；"自…以来未发生"写作 `!left since …`。
- `exists (x: T). φ`：唯一量词/绑定形式，贪心右扩；x 须被正原子 range-restrict（谓词字段、`tp(x)` 或 `(agg) == x`）。`let n = A in B` 表达为 `exists (n: T). ((A) == n && B)`。
- `tp(t)`：绑定当前时点索引，使聚合域可按时间点去重。
- 优先级 `! > since > &&`。表面无 `once`/`always` 关键字（README 首段的 `once` 为早期示例措辞；当前文法与 AST 均无该算子），无未来算子。

**谓词与参数**：
```rust
pub struct Predicate { pub span: Span, pub namespace: Vec<String>, pub action: String, pub kind: String, pub args: Vec<NamedArg> }  // ast.rs:231
pub struct NamedArg { pub name: String, pub value: Term }   // ast.rs:249；name 为转义点路径（input.user\.id）
```
谓词形如 `Ns::Action::"Id"::kind{ field.path: term, … }`；`::kind` 段强制，事件种类由 event schema 作者定义（request/response/error/自定义），request 与 response 无独立 AST 形式。

**Term 全部变体**（ast.rs:444-533）：
`Entity{ty, id}`、`Integer(i64)`、`Decimal(String)`（文本保留，下游验证）、`String(String)`、`Bool(bool)`、`ContextField(Vec<String>)`（`context.input.foo`，去头路径）、`ScopeField(Vec<String>)`（`principal`/`resource` 及属性尾，按当前请求实体存储解析）、`Var(String)`、`Wildcard`（`*`/`_`）、`Array(Vec<Term>)`、`Agg(Box<AggExpr>)`、`Arith{op: ArithOp, left, right}`（实验特性）、`ParamRef(String)`、`BinderRef(String)`（后两者仅宏体内）。

**聚合**（ast.rs:199-228）：
```rust
pub enum AggExprKind {
    Sum { bound_var: BinderSlot, for_vars: Vec<TypedBinder>, body: Box<Condition> },
    Count { for_vars: Vec<TypedBinder>, body: Box<Condition> },
    Call(Call),
}
```
语法 `count for (g1:T1),…. where φ` / `sum v for (g1:T1),…. where φ`；满足赋值关系投影到 for 域、去重后计数/求和，产出 Long。聚合与算术仅可作比较操作数（`check.rs` 强制，文法不限制）。无 min/max/avg。

**窗口与类型**：
```rust
pub struct Interval { pub amount: i64, pub unit: TimeUnit }   // ast.rs:294；seconds() 饱和乘，checked_seconds() 供验证器拒绝溢出
pub enum TimeUnit { Seconds, Minutes, Hours, Days }           // ast.rs:371；token s/m/h/d
pub enum WithinSpec { Concrete(Interval), ParamRef(String) }  // ast.rs:349
pub enum CmpOp { Le, Lt, Ge, Gt, Eq, NotEq }                  // ast.rs:413
pub enum ArithOp { Add, Sub, Mul }                            // ast.rs:423
pub enum Type { Timepoint, Named(Vec<String>) }               // ast.rs:540
pub struct TypedBinder { pub slot: BinderSlot, pub ty: Type } // ast.rs:569
pub enum BinderSlot { Name(String), ParamRef(String), BinderRef(String) }
pub enum Sigil { Param, Binder }                              // ?p / $t
```
`==` 单侧为未绑定裸变量时兼作绑定器（`(agg) == x` range-restricts x）。**binder 类型标注已解析并携带于 AST，但尚未对照 schema 做类型检查**（ast.rs:535-539 文档原文："Annotations are parsed and carried through the AST but not yet checked against the schema — typed validation is deferred"）；时序侧类型检查由 `temporal/check.rs` 与验证器部分承担（见 2.5）。

### 2.4 宏系统（guide/06、09；`dogwood-language/src/macros/mod.rs`）

- 定义：`def cedar name(?p) { Cedar表达式 };` / `def temporal name(?w, ?s) { 时序条件或聚合值 };`。`?p` 为值参数（可占窗口、整条件、绑定器位）；`$t` 为宏体内新鲜绑定器，展开时按调用点字节偏移确定性 gensym 为 `t$<offset>`。
- 调用 `name(arg,…)`；三重检查：kind 匹配（cedar 宏仅 Cedar 表达式位、条件宏仅条件位、值宏仅比较操作数位）、arity、参数形状（窗口实参须裸 `1h`，绑定器实参须裸标识符）。
- 展开在 lowering 前完成；**无递归、无 macro-in-macro**（实参嵌套允许）；cedar 体内禁 temporal 块与 provider 调用。保留名：decimal/datetime/duration/ip/let/in/where/for/sum/count/tp/formerly/previous/since/true/false。
- 标准库 `DEFAULT_MACROS = include_str!("../configuration/default_macros.dw")`（`src/service_schema.rs:66`）。**全部四个内建宏**（`dogwood-language/configuration/default_macros.dw`，原文抄录）：

```text
def temporal count_within(?w, ?s) {
    count for ($t: Timepoint). where (formerly within ?w (?s && tp($t)))
};
def temporal sum_within(?a, ?w, ?body) {
    sum ?a for (?a: Long), ($t: Timepoint). where (formerly within ?w (?body && tp($t)))
};
def temporal count_distinct_within(?k, ?w, ?s) {
    count for (?k: String). where (formerly within ?w ?s)
};
def temporal bind(?n, ?A, ?B) {
    exists (?n: Long). (?A == ?n && ?B)
};
```

博客中的 `count_within`/`count_distinct_within`/`sum_within`/`bind` 均由此展开为 MFOTL 核心算子。策略内同名 `def` 优先于默认库；`ServiceSchemaBuilder::macros_str` 整体替换默认库。

### 2.5 类型系统与 Schema

四类 schema 输入：

1. **Action schema（policy schema）**：标准 Cedar `.cedarschema`，由 Cedar 解析器原样解析（`src/policy_schema.rs`）。约定 `context.input`/`output?`/`system` 分组。可经 MCP 清单生成（见 4.4）。
2. **Event schema**：扩展名 **`.dwschema`**，自有 DSL（`src/event_schema/grammar.pest`、`ast.rs`）。形式 `[decision] event <A>::kind { … }`；选择器 `...inputs(A)`/`...outputs(A)`（spread）、`principalType(A)`/`resourceType(A)`（类型）；`pin name: T = principal|resource[.attr]|context.path`；顶部指令 `max_window = <interval>`、`max_horizon = <interval>`。默认 schema（`configuration/event-schemas/pinned.dwschema`）声明 request（decision）/response/error 三种事件，含通用对称 pin `callerPrincipal: principalType(A) = principal`，产生 per-principal key-local 语义。窗口上限解析规则（`src/event_schema/ast.rs:44-60` `EventSchema::limits`）：max_window 缺省取 max_horizon，再缺省取 `DEFAULT_MAX_WINDOW`（24h，`src/event_schema/derive.rs:37`）；max_horizon 缺省无上限；max_window > max_horizon 报错。
3. **Provider schema**：`providers.json`（guide/10）。`availableProviders` 键 `Ns::Fn`，含 `argumentTypes`/`outputType`/`implementation{kind:"rhai", script|scriptFile}`；ParamType：string/integer|long/bool|boolean/decimal/set/record/entity（enum 经 `entityTypes`）。声明类型全部公开可结构体字面量构造（`src/extension/provider/declarations.rs`）。
4. **Service schema**：`ServiceSchema`（`src/service_schema.rs:79`）打包 event schema + macros + providers，为 lowering 的固定输入；action schema 为每客户输入。

**验证两通道**（`src/validate.rs`、`src/validator.rs`、guide/08 §5）：parse/宏展开/lowering/schema 增广失败为致命 `Error`；`Validator::validate` 只产 finding。`ValidationError::{Cedar, Extension{code:"temporal"/"provider"}}`，警告同构。检查顺序 Cedar→temporal→provider。Cedar 侧 strict 模式，impossible policy 升级为错误。temporal 侧检查：实体/动作/枚举 id 声明、decimal 合法性、wildcard 非操作数、context 路径解析、binder 注解类型、排序须 int、拒绝 datetime/duration/ipaddr 排序、max_window/max_horizon、可选属性须 has 守卫、pin 类型、for 变量互异、绑定字段类型。provider 侧检查：声明存在、参数个数/类型、路径类型、输出方法声明与链式类型。`temporal/check.rs` 另强制封闭性、range-restriction、生产者先于消费者、for 域义务、tp-dependence。

---

## 3. 运行时求值与监控操作语义（Operational Semantics）

### 3.1 核心数据结构（`dogwood-language/src/interpreter/value.rs`）

```rust
pub enum Value { Null, Bool(bool), Int(i64), Decimal(String), String(String),
                 Entity { ty: String, id: String }, Array(Vec<Value>), Object(BTreeMap<String, Value>) }  // value.rs:21
pub struct EventData { pub namespace: Vec<String>, pub action: String, pub kind: String,
                       pub logged: BTreeMap<String, Value>,
                       pub request_context: BTreeMap<String, Value>,
                       pub entities: BTreeMap<String, EntityRecord> }   // value.rs:302
pub struct Scope { pub principal: Option<Value>, pub resource: Option<Value> }  // value.rs:460
pub struct Event { ts: i64, scope: Scope, event: EventData }              // value.rs:483（字段 crate 私有）
pub struct EntityRecord { pub attrs: BTreeMap<String, Value>, pub parents: Vec<Value> }  // value.rs:286
pub struct Trace { pub points: Vec<Event> }                               // value.rs:1240
```

关键区分：`logged` 是时序引擎持久化的历史字段（时序谓词匹配**只读** logged）；`request_context` 是每次决策的短暂 Cedar 请求上下文（不持久化）。两侧都需要的字段（如 `input`）必须双份供给（value.rs:302-345 文档；`README.md:169-172`）。logged 中的 `Null` 视为字段缺席（`EventData::logged_value`，value.rs:359）。`Value::dom_eq`（value.rs:51）是域相等：decimal 按 Cedar 定点值规范化（`1.5` == `1.50`），数组按集合语义。

事件构造：`Event::builder(action: &str, kind: &str) -> EventBuilder`（value.rs:507）、`Event::builder_for(namespace: &[&str], action_id: &str, kind: &str)`（value.rs:531，id 含 `::` 时用）、`Event::from_request(&cedar_policy::Request) -> Result<Event, Error>`（value.rs:859，单决策互操作 shim）。EventBuilder 方法：`timestamp/principal/resource/principal_for/resource_for/logged_field/field/entity/entity_parents/request_context_field/request_context/build`。

### 3.2 初始状态构建

`Authorizer::new(LoweredPolicySet)`（`src/authorize/mod.rs:366`）或 `Authorizer::builder(...).build()`（mod.rs:691）：
1. `PolicyEngine::prepare(cedar_policies, cedar_schema)` 安装 lowered Cedar 策略；
2. 选择时序程序：partition 模式（`AuthorizerBuilder::partition_temporal`）且 schema 有通用对称 pin 时用**非相对化** leaves + 每 key 一条 trace；否则用 pin 相对化重写后的 leaves + 单条全局 trace；
3. `TemporalEngine::set_authored_leaves / set_generation / prepare(leaves, schema, event_signatures)`；
4. `lowered.runtime_checks()` 预构建运行时符合性检查。

默认后端 `InMemoryTemporalEngine`（`src/engine.rs:442`）初始为空 `Trace`（`Mode::Global(Trace::default())`）或空分区表（`Mode::Partitioned`）。初始 generation 默认 0。决策种类集合（`decision_kinds`）来自 event schema 的 `decision` 标记，是数据而非硬编码。

### 3.3 单步事件迁移规则

入口 `Authorizer::submit(&mut self, event: &Event) -> Result<Option<Response>, Rejection>`（authorize/mod.rs:440），委托 `api::ingest`（`src/api.rs:1712`）。状态迁移按以下顺序：

1. **poisoned 检查**：若上次 `update_policies` 中途失败，历史事件直接 `Ok(None)` 不记录，决策事件一律 fail-closed Deny（mod.rs:442-453）。
2. **decision 判定**：`lowered.decision_kinds.contains(event.kind)`（api.rs:1724）。
3. **符合性检查**：`lowered.check_event_conformance(event, mirror_rule)`。不符合的事件**绝不进入历史**。`MirrorRule`（`src/conformance.rs:1011`）：`Strict`（默认，规约规则：镜像字段在请求侧可解析时须等于请求值，不可解析时须缺席）、`Current`（旧规则）、`Unchecked`（1.1 行为，全收）。
4. **历史事件**（非 decision kind）：`temporal.try_observe(event)?` 后返回 `Ok(None)`；记录失败返回 `Err(Rejection::Unavailable)`，不符合返回 `Err(Rejection::Nonconforming)`（api.rs:1733-1740）。
5. **决策事件**：缺 principal/resource 时 fail-closed Deny（符合时仍尝试入历史）；不符合时 Deny 且不入历史；符合且 `try_observe` 成功后进入 `decide_at`（api.rs:1786）。

`decide_at` 的检查顺序对应规约 `decideWith`（api.rs:1783-1907）：
1. `request_scope` 提取 principal/action/resource；
2. `checks.request_nonconformance`：principal/resource 类型须匹配 action appliesTo，context 须为 action context 记录类型实例；
3. `build_entities`：schema action 实体 + 调用方供给实体（按增广 schema 验证）+ 裸 scope 实体；失败 Deny；
4. **provider 无条件求值**：每个声明的 provider field 对每个决策事件都执行（`eval_provider`）；任一出错即 Deny（参考实现选择；provider 契约规定出错为未定义行为，guide/05）；随后逐一检查输出类型符合性；
5. `temporal.evaluate()` 取每 leaf 布尔；失败 Deny；返回未知 leaf 名立即 Deny（`uncovered_leaves`，api.rs:1913）；
6. `build_context`：请求 context + 时序布尔（`context.<id>`）+ provider 输出（`context.providers.<id>`）；与保留名冲突的 context 组被拒绝；
7. `Request::new` 构造 Cedar 请求，`decide`（api.rs:1974）调 `PolicyEngine::authorize`；
8. `missing_leaf_read`（api.rs:1941）：若某 policy 读取了引擎未绑定的 leaf（Cedar 会把该 policy 报错跳过，导致 forbid 失效），整体 fail-closed Deny；
9. determining/erroring policy id 映射回 `.dw` 规则（`PolicyRef`），按 id 排序保证确定性；stable ids 下引擎报告集合外 id 视为引擎故障，fail-closed Deny。

**裁决结果**：`cedar_policy::Decision::{Allow, Deny}`（authorize/mod.rs:21 再导出）。默认拒绝、forbid 覆盖 permit（Cedar 语义原样保留）。`Response`（mod.rs:208）携带 `decision/diagnostics/policy_set`；`Diagnostics` 提供 `reason()`（位置式 DogwoodRuleRef）、`determining()`（PolicyRef：id + SHA-256 revision）、`erroring()`（ErroringPolicy）、`errors()`。 ingestion 拒绝类型 `Rejection::{Nonconforming{reason}, Unavailable{reason}}`（conformance.rs:1077）。

### 3.4 时序求值语义（`dogwood-language/src/interpreter/eval.rs`）

`InMemoryTemporalEngine::evaluate`（engine.rs:677）在最近观察事件的时间点 i 上，对每个 leaf 调
`pub fn eval_condition(trace: &Trace, i: usize, env: &Env, cond: &Condition) -> bool`（eval.rs:36）。
`Env = BTreeMap<String, Value>`；`request_env(trace, i)`（eval.rs:785）把决策事件的 context/scope 字段种入绑定。规则（eval.rs 模块文档 + 实现）：

- 条件在单一时间点 i 上对历史 `0..=i` 求值。
- `Formerly`：`scan_formerly`（eval.rs:526）逆序扫 j∈[0,i]，**闭窗口** `0 <= ts(i) - ts(j) <= W_seconds`（`in_window`，eval.rs:593，`saturating_sub` 防溢出）；窗口外 j 用 `continue` 而非 `break`——时间戳不可信、到达序可能非单调，单个乱序事件不得截断扫描造成 fail-open。
- `Previous`：仅 j=i−1；i=0 返回 false。
- `Since`：`eval_since`（eval.rs:551）逆序找窗口内锚点 j 使 right 成立，再验证 left 于 [j+1,i] 每步成立。
- `And`：左到右，左侧绑定对右侧可见（`eval_and`，eval.rs:510）。`Or`（仅内部）：分支绑定不外泄。`Not`：关系语境下为反连接过滤。
- `Predicate`：`match_predicate`（eval.rs:603）要求 namespace+action+kind 全等；`match_args`（eval.rs:618）对每个 NamedArg 读 `event.logged_value(path)`：未绑定变量→绑定，已绑定→`dom_eq` 相等检查，`Wildcard`→任意在场值，logged null→不匹配任何参数。
- `Exists`：`match_occurrences`（eval.rs:170）产生绑定行关系，存在性即关系非空；候选值来自绑定它的原子（谓词字段/tp/聚合等式），**不枚举类型域**。求值前 shed 同名外层绑定保证 α-等价。
- `Tp`：已绑定则与当前时点索引 `dom_eq`，未绑定则 true。
- 聚合：`eval_agg_expr`（eval.rs:123）——`match_occurrences` 产行 → `project_dedup` 投影到 for 域去重 → `Count` 取行数 / `Sum` 对 bound_var 列 `sum_column`。`formerly/since` 扫描为每次匹配盖上不同时点列，使 per-occurrence 行保持相异。
- 瞬态节点（`Call/SigilRef/Refine`）到达求值器即 panic——展开未运行属内部不变量破坏（eval.rs:104-117）。

### 3.5 确定性特征

- Cedar 决策语义保证相同请求产生相同裁决（博客；`CedarPolicyEngine` 直接委托 `cedar_policy::Authorizer`，engine.rs:194-228）。
- provider Rhai 沙箱**刻意确定性**（`src/extension/provider/eval.rs:51-105`）：`Engine::new_raw()` 起步，仅注册纯标准包（CorePackage/LogicPackage/BasicMathPackage/BasicArrayPackage/BasicMapPackage/BitFieldPackage/MoreStringPackage），排除 BasicTimePackage（系统时钟）；rhai 1.25 无 RNG；宿主函数纯（regex 分类）；`net` feature 的 `http_get` 是唯一例外且默认关闭。资源上限：`MAX_OPERATIONS = 1_000_000`、`MAX_CALL_LEVELS = 64`、`MAX_STRING_SIZE = 64 KiB`、`MAX_ARRAY_SIZE = MAX_MAP_SIZE = 4096`、`set_max_modules(0)`（eval.rs:36-49, 89-101）。注意：`README.md:213-217` 称"默认未配置 CPU/内存限制"，与当前代码不符，代码已设限。
- 自定义 `ProviderResolver` 契约要求纯函数；`Some(Err(_))` 对裁决结果为未定义行为（engine.rs:840-856）。
- determining/erroring 列表按 id 排序（api.rs:2023-2024）；分区键编码 `partition_value_key`（engine.rs:582）与 `dom_eq` 一致、单射、自定界。
- 宏 gensym 按调用点字节偏移确定性生成；`PolicyRef.revision` 为规范化 lowered 规则的 SHA-256，`PolicySetVersion.hash` 覆盖排序 (id, revision) 对 + 增广 schema + decision kinds + partition keys（authorize/mod.rs:56-125）。

### 3.6 无界性、递归与动态增长

- **策略语言无循环、无递归**：宏展开禁止递归与 macro-in-macro；求值递归深度受 AST 深度约束，解析预算 `DEFAULT_MAX_DEPTH = 32`、`DEFAULT_MAX_NODES = 1_000_000`（`dogwood-syntax/src/lib.rs:70,195`），超限是解析错误而非栈溢出。
- **历史无界增长**：`InMemoryTemporalEngine` 无驱逐、无容量上限（`README.md:179-186`）；每次决策对全量历史重跑解释器，时间复杂度依赖事件日志长度（博客 "Temporal logic" 节明确此代价）。
- **关系中间结果增长**：`match_occurrences` 的行连接（`join_rows`，eval.rs:416）在多变量聚合下可产生组合级行数；`project_dedup` 去重缓解但无行数上限。
- **时间戳不可信**：解释器保留供给时间戳、不验证单调性（authorize/mod.rs:438-439）；窗口扫描以 continue 防御乱序。`dogwood-ops` 的 `LiveAuthorizer` 在宿主层强制时间戳非递减（`dogwood-ops/src/live.rs:478-482` `last_timestamp`），且仅在事件实际入历史后更新。
- **Rhai 脚本**：操作数/调用深度/数据尺寸上限已内置（见 3.5）；`net` feature 下 `http_get` 无主机校验，可触达内网端点（README.md:188-193）。
- **动态策略更新**：`update_policies`（authorize/mod.rs:517）保留历史、generation+1；内置引擎采用 retrospective reading（新规则回看全部保留历史）；prepare 失败置 poisoned，后续决策全 Deny 直至更新成功。partition keys 变更被拒绝（`Error::PartitionKeysChanged`）。

### 3.7 错误传播语义总结

全链路 fail-closed：符合性失败、scope 缺失、实体构建失败、provider 出错/输出类型不符、时序引擎失败/绑定缺失/未知 leaf、请求构造失败、stable-ids 下引擎报告未知 policy id，均产生带诊断错误的 Deny（api.rs:1748-1907）。Cedar 内部单 policy 求值错误被跳过并记入 `Diagnostics::erroring/errors`，不中止整体求值；但 `missing_leaf_read` 与 ops 层 `fail_closed`（`dogwood-ops/src/fail_closed.rs`）保证"出错 forbid 被跳过"不会放行 permit。`LiveAuthorizer` 的 `AuthorizerDecision.allowed` 定义为"verdict==allow 且 errors 为空"，严于 `Response::allowed`（live.rs:166-186）。

---

## 4. AWS AgentCore Gateway 静态分析线索还原

### 4.1 事实校正（重要）

- 官方博客的论述对象是 **AgentCore Policy**（Amazon Bedrock AgentCore 中在每次工具调用时裁决允许与否的层），全文未出现 "AgentCore Gateway" 这一产品名。博客原文："We previously made the case for regulating agent tool use with AgentCore Policy, the layer in Amazon Bedrock AgentCore that decides, on every tool call, whether an agent's action is allowed. AgentCore Policy launched using Cedar as the language those policies are written in."
- 本地仓库全量搜索（md/rs/toml/json 及所有文件）**零匹配 "AgentCore"**。仓库示例命名空间为 `Drupe`；博客示例命名空间为 `AgentCore`（如 `AgentCore::Action::"SellShares"`）。
- "Gateway" 在仓库中仅作为**示例实体类型** `Drupe::Gateway` 出现（如 `dogwood-ops/src/live.rs:23`、`dogwood-language/src/api.rs:2861`、`dogwood-cli/tests/replay_rejections.rs:12`、各 `.cedarschema` fixture），与 AWS 产品无关。
- 仓库无 "static analysis" 短语；相关表述为 "Cedar static policy"（`dogwood-lean/REFERENCE.md`、guide/08）与编译期静态错误。

因此本章按"博客与源码中关于 AgentCore Policy 集成及静态可分析性的全部技术线索"还原，并标注任务前提与事实的偏差。

### 4.2 博客全部相关技术描述（英文原版逐节提取）

1. **Cedar 基线与保证**：AgentCore Policy 以 Cedar 起步；Cedar 快速、可读、可经自动推理分析；核心保证为"相同请求产生相同裁决，与求值顺序和系统状态无关"。Cedar 是 point-in-time 授权，每个请求孤立求值，无法表达动作序列约束。
2. **Dogwood 扩展**：`when temporal { … }` 子句回看事件历史；事件对应工具调用请求或其结果，记录输入参数、请求 principal 等；策略可谈论的工具调用集合是 **action schema**，对 agent 而言该 schema **从其已经由 MCP（Model Context Protocol）暴露的工具生成**。
3. **算子示例**（股票交易 agent，工具 ApproveSale/SellShares/Transfer）：
   - `formerly within 1h AgentCore::Action::"ApproveSale"::response{ input.stock: context.input.stock, input.shares: context.input.shares, output.approved: true }` —— 先批准后卖出。
   - `temporal { … }` 作为表达式内嵌普通 `when`，与 point-in-time 条件合取。
   - `count_within(1h, Transfer::request{ input.amount: _ }) > 5` —— 速率限制；`_` 为通配。
   - `count_distinct_within(u, 1h, Transfer::request{ input.user: u }) > 3` —— 不同收款人计数。
   - `sum_within(a, 1h, Transfer::request{ input.amount: a }) > 5000` —— 窗口总额。
   - `bind(prior, sum_within(...response...), context.input.amount > prior)` —— 聚合命名后与当前请求比较（anti-spike）。
4. **request vs response 的并发安全**：速率限制必须基于 `::request` 事件（含在途请求）；基于 `::response` 的版本可被并发工具调用绕过（博客给出 @0–@5 反例 trace）。博客强调 agent 可并行/异步调用工具，多 agent 场景同样存在交错。
5. **MFOTL 核心与宏**：`count_within`/`count_distinct_within`/`sum_within`/`bind` 均为标准库宏，底层核心算子取自 Metric First-Order Temporal Logic（MFOTL），源于运行时验证（runtime verification）领域。
6. **Cedar 兼容性**：任何语法合法的 Cedar 策略都是语法合法的 Dogwood 策略，现有策略集无需迁移；deny-by-default、forbid 覆盖 permit 的授权语义原样保留，审计与执行依赖的保证不变。
7. **代价与静态分析限制（关键原文）**："evaluating them requires stateful tracking of events, and the time complexity of evaluation can depend on the length of the event log. In addition, **temporal conditions do not currently support the powerful automated reasoning analysis tools that Cedar provides**." 即时序部分当前**不具备** Cedar 的自动推理分析能力；这是设计权衡，也是另起新语言的原因之一。
8. **可配置性**：自定义宏、更丰富的事件模型（超越 request/response）、information providers（沙箱小函数计算事实：模式匹配、denylist 检查、分类器裁决）、从 MCP 工具清单生成 action schema（每工具一个 action，套到已建模 agent 身份的模板上）。
9. **路线图**：绝对时间窗口（非滑动、锚定墙钟边界）；liveness（未来算子，MFOTL 已建模）；多 agent 编排（交接、锁、群体进展）。
10. **发布形态**：Apache 2.0；随附 parser、validator、参考解释器与语言指南；AgentCore Policy 内已上线 Dogwood 策略支持。

### 4.3 源码中支撑静态可分析性的设计特性

以下特性使 Dogwood 策略在编译期可检查、可组合、可形式化推理（每条标注源码）：

1. **Compile-to-Cedar 单一定义点**：lowering（`src/cedarify/mod.rs:1-30` 模块文档）是前端基石——"validation and authorization are both defined in terms of the Cedar produced here"。每条规则生成一个带源位置的 `cedar_policy_core::ast::StaticPolicy`；temporal leaf 提升为 `context.<generated_name>`（预求值 Bool），provider 提升为 `context.providers.<name>`；schema 同步增广（`cedarify/schema_augment.rs`）。Cedar 验证器/授权器只见 Bool 槽，因此 **Cedar 侧的静态分析工具可直接作用于 lowered 产物**。`LoweredPolicySet::as_cedar / cedar_schema / is_self_contained_cedar`（`src/policy_set.rs:815-900`）导出这些产物；`self_contained=false` 标记含提升字段、需 Dogwood 运行时填充。
2. **宏静态展开、无递归**：展开在 lowering 前完成，禁止递归与 macro-in-macro（`src/macros/mod.rs`；guide/06），保证展开终止；gensym 确定性。展开后 AST 不含瞬态节点，静态遍历闭合。
3. **range-restriction 与封闭性检查**：`exists` 变量必须由正原子限定域，求值不枚举类型域（`temporal/ast.rs:130-140`、`interpreter/eval.rs:80-93`）；`temporal/check.rs` 强制封闭性、生产者先于消费者、for 域义务。这使时序公式属于可监控（monitorable）片段，Lean 有 `Monitorable.lean` 定理模块。
4. **窗口/视野上界**：`max_window`（默认 24h）与 `max_horizon`（嵌套窗口链总和上限）由 event schema 声明并在验证期强制（`src/event_schema/ast.rs:44-60`、`derive.rs:37`；Lean `Thm/{Horizon,MaxHorizon,HorizonBound}.lean`，定理 `sat_horizon`、`authorize_drop_horizon`、`horizon_le_maxHorizon`）。有界回看使历史截断保持语义（`sat_drop_horizon`），为有限状态监控与数据库编译提供依据。
5. **解析资源预算**：深度 32、节点 1e6（`dogwood-syntax/src/lib.rs:70,195`），超限为静态解析错误，保证任何输入上的解析终止与跨主机一致。
6. **schema 约束的静态类型检查**：Cedar strict 验证（impossible policy 升级为错误）、temporal/provider 扩展验证（`src/validate.rs`、`src/validator.rs`）；`Validator::validate(&LoweredPolicySet)` 为编译期入口。
7. **形式化证明覆盖决策与组合**：Lean 定理 `soundness`、`decision_sound`、`authorize_eq`、`replay_eq`、`authorize_append`、`decide_append`、`authorize_dichotomy`、`valid_iff_covers`、`authorize_ofCedar`、`pin_enforced`、`leafHolds_iff_partition`、`authorizePart_eq_authorize`、`sat_scale`、`authorize_scale`（`dogwood-lean/README.md`、`Dogwood/Thm/`）覆盖求值正确性、策略追加组合、分区等价、pin 强制、缩放不变性。`Thm/Frontend/relativization_correct` 证明 pin 相对化重写正确。
8. **确定性运行时**：纯 Rhai 沙箱（排除时钟）、Cedar 决策确定性、排序 diagnostics、内容哈希版本（`PolicyRef.revision`、`PolicySetVersion.hash`），使 replay 与 live 裁决一致（`replay_eq`），审计可复现。
9. **双前端差分**：`Frontend::{Rust, Lean, Shadow(OnMismatch)}`（`src/frontend.rs:134-170`）+ `DOGWOOD_FRONTEND` 环境变量，可让证明正确的 Lean 前端与 Rust 前端逐产物比对，作为编译期一致性的工程保障。
10. **Verus 内嵌验证**：宏展开/替换/良构性检查的递归遍历带终止度量与 spec（`src/ast.rs:447-498`、`temporal/check.rs`）。

**限制**：博客明确时序条件当前不支持 Cedar 自动推理工具；binder 类型标注尚未对照 schema 检查（`temporal/ast.rs:535-539`）；参考解释器历史无界。静态分析若需覆盖时序语义，当前路径是 Lean 规约/证明与 conformance 差分，而非 Cedar 式 SMT 自动推理。

### 4.4 MCP → action schema 生成（与 AgentCore 工具边界的衔接）

guide/11-mcp-schema-generation.md；`src/schema/mod.rs`（feature `mcp-schema`）；公开入口 `PolicySchema::from_mcp_manifest(manifest_json: &str)`（`src/policy_schema.rs:114`）、`mcp_to_cedar_schema[_with_template]`（lib.rs:333）、`dogwood-ops::generate_mcp_schema`（ops.rs:453）、CLI `dogwood schema mcp --manifest tools.json -o schema.cedarschema`。流程：解析模板（`configuration/mcp-template.cedarschema`，`@mcp_principal/@mcp_resource/@mcp_context/@mcp_action` 注解标角色）→ 解析 manifest → 每工具叠加一个 action（`in [Action::"CallTool"]`）→ 序列化 `.cedarschema`。类型映射：integer→Long、boolean→Bool、number→decimal、string→String（format date-time/date→datetime、duration→duration、ipv4/ipv6→ipaddr）、string+enum→枚举实体。这对应博客"action schema 从 agent 的 MCP 工具清单生成"的描述，也是 AgentCore Gateway 类工具网关接入 Dogwood 的静态输入路径。

---

## 5. 外部复用 API 清单（以 `path = "../dogwood/dogwood-language"` 本地依赖接入）

### 5.1 接入方式

```toml
[dependencies]
dogwood-language = { path = "../dogwood/dogwood-language" }
dogwood-syntax   = { path = "../dogwood/dogwood-syntax" }   # CST/词法/解析预算
dogwood-ops      = { path = "../dogwood/dogwood-ops" }      # 报告式操作 + LiveAuthorizer
dogwood-formatter = { path = "../dogwood/dogwood-formatter" }
```
`dogwood-language/src/lib.rs` 将全部消费面再导出到 crate 根；`cedar` 子模块再导出 `cedar_policy::{Effect, Entities, EntityUid, PolicySet, Request, Schema}`，消费者无需直接依赖版本匹配的 cedar-policy（lib.rs:325-327）。

### 5.2 Parser / 前端入口（公开）

| 签名 | 位置 |
|---|---|
| `ParsedPolicySet::parse(source: &str, service_schema: &ServiceSchema) -> Result<ParsedPolicySet, Error>` | src/policy_set.rs:250 |
| `ParsedPolicySet::parse_with(source, service_schema, options: ParseOptions) -> Result<…>` | src/policy_set.rs:273 |
| `ParsedPolicySet::with_ids(self, ids: IdSource) -> Result<ParsedPolicySet, Error>` | src/policy_set.rs:311 |
| `ParsedPolicySet::lower(&self, policy_schema: &PolicySchema) -> Result<LoweredPolicySet, Error>` | src/policy_set.rs:347 |
| `ParsedPolicySet::lower_with_distincter(&self, …, distincter: &Distincter) -> Result<…>` | src/policy_set.rs:400 |
| `lower_many(…) -> Result<LoweredPolicySet, Error>`（多策略独立 lowering 后合并） | src/policy_set.rs:188 |
| `LoweredPolicySet::from_str(source, &ServiceSchema, &PolicySchema) -> Result<…>`（及 `from_str_with / from_many_str / from_many_str_with`） | src/policy_set.rs:741-788 |
| `dogwood_syntax::{ParseOptions, DEFAULT_MAX_DEPTH, DEFAULT_MAX_NODES}`；`ParseOptions::max_depth(self, n) / max_nodes(self, n)` | dogwood-syntax/src/lib.rs:70-129 |
| `dogwood_syntax::parse(rule: Rule, source: &str) -> Result<Pairs, pest::error::Error<Rule>>`、`parse_with`、`parse_document(source) -> Result<Document, …>`、`tokenize(source) -> Result<Vec<Token>, UnterminatedString>`（CST 层，formatter/LSP 同款） | dogwood-syntax/src/lib.rs:144-549 |

### 5.3 Schema / Typechecker / Validator（公开）

| 签名 | 位置 |
|---|---|
| `ServiceSchema::builder() -> ServiceSchemaBuilder`；`ServiceSchema::defaults() -> ServiceSchema` | src/service_schema.rs:99,111 |
| `ServiceSchemaBuilder::{event_schema_str(self, &str), providers(self, ProviderDeclarations), macros_str(self, &str), frontend(self, Frontend), build(self) -> Result<ServiceSchema, Error>}` | src/service_schema.rs:173-217 |
| `PolicySchema::from_cedarschema_str(action_schema_src: &str) -> Result<PolicySchema, Error>` | src/policy_schema.rs:97 |
| `PolicySchema::from_mcp_manifest(manifest_json: &str) -> Result<…>`（feature mcp-schema；及 `_with_template`） | src/policy_schema.rs:114-126 |
| `ProviderDeclarations::from_json / from_json_file`；声明类型 `ProviderDecl/Implementation/ParamType/MethodDecl/EntityTypeDecl` 全公开字段可字面量构造 | src/extension/provider/declarations.rs（lib.rs:170-172 再导出） |
| `Validator::new() -> Validator`；`Validator::validate(&self, policies: &LoweredPolicySet) -> ValidationResult` | src/validator.rs:47,59 |
| `ValidationError / ValidationWarning`（Cedar 与 Extension{code} 两族） | src/validator.rs（lib.rs:180） |
| `Frontend::{Rust, Lean, Shadow(OnMismatch)}`；`OnMismatch::{Fail, Log}`；`FRONTEND_ENV_VAR = "DOGWOOD_FRONTEND"` | src/frontend.rs:125-170 |

### 5.4 Lowering 产物 / Compiler 输出（公开，`LoweredPolicySet`）

`as_cedar() -> &cedar_policy::PolicySet`、`cedar_schema() -> &cedar_policy::Schema`、`cedar_schema_str() / cedar_schema_json() -> Result<String, Error>`、`is_self_contained_cedar() -> bool`、`temporal_fields() -> impl Iterator<Item=&TemporalField>`、`nonrelativized_temporal_fields()`、`temporal_slice(…) -> Result<…, SliceError>`、`provider_fields() -> impl Iterator<Item=&ProviderField>`、`event_signatures() -> impl Iterator<Item=EventSignature>`、`partition_keys() -> &[PartitionKey]`、`leaf_map() -> DecisionLeafMap`、`decision_kinds() / is_decision_kind(kind)`、`check_event(…) / check_event_conformance(…)`、`decision_request(…)`、`policy_refs() / policy_ref(id) / version_hash() / has_stable_ids()`、`rules() / rule_ref(id)`、`action_groups(action)`（src/policy_set.rs:815-1247）。

辅助公开类型：`TemporalField{id, action_scope, condition, …}`（src/api.rs:166）、`TemporalLeafDescriptor / SliceError`（api.rs:218,235）、`EventSignature / EventFieldPath / EventFieldType / EventPin / EventPinRoot`（api.rs:260-414）、`ProviderField`（api.rs:424）、`Arg / Invocation`（provider/ast.rs）、`ActionRef / ActionScope / ExtensionId`（api.rs:91-123）。

**时序 AST 公开读取/构造**（lib.rs:241-279 `temporal_ast` 模块）：`Condition, ConditionKind, Term, AggExpr, AggExprKind, ArithOp, CmpOp, Interval, TimeUnit, WithinSpec, Type, TypedBinder, BinderSlot, Predicate, NamedArg`；`condition_text(&Condition) -> Result<String, TextError>` 与 `parse_condition(&str) -> Result<Condition, TextError>`（往返一致，lib.rs:252-266）；`field_path::{join, split}`；`dummy_span()` 填充私有 Span 类型。外部编译器（如 leaf→SQL）可据此递归解构每个 leaf。

### 5.5 Runtime / Evaluator（公开）

| 签名 | 位置 |
|---|---|
| `Authorizer::new(policies: LoweredPolicySet) -> Self` | src/authorize/mod.rs:366 |
| `Authorizer::builder(policies: LoweredPolicySet) -> AuthorizerBuilder` | mod.rs:376 |
| `Authorizer::is_authorized(&mut self, event: &Event) -> Option<Response>` | mod.rs:414 |
| `Authorizer::submit(&mut self, event: &Event) -> Result<Option<Response>, Rejection>` | mod.rs:440 |
| `Authorizer::update_policies(&mut self, policies: LoweredPolicySet) -> Result<(), Error>`；`update_policies_with_engine(…, policy_engine: impl PolicyEngine + 'static)` | mod.rs:517,528 |
| `Authorizer::policy_set_version() -> PolicySetVersion`；`mirror_rule() -> MirrorRule` | mod.rs:473,481 |
| `AuthorizerBuilder::{policy_engine, temporal_engine, provider_resolver, partition_temporal, mirror_rule, generation, build() -> Result<Authorizer, Error>}` | mod.rs:614-691 |
| `Response::{decision() -> Decision, diagnostics() -> &Diagnostics, allowed() -> bool, policy_set() -> Option<&PolicySetVersion>}` | mod.rs:217-238 |
| `Diagnostics::{reason, determining, erroring, errors}`；`PolicyRef::{id, revision}`；`PolicySetVersion::{generation, hash}`；`ErroringPolicy::{policy, message}`；`DogwoodRuleRef{rule_index, cedar_policy_id}` | mod.rs:32-203 |
| `Event::builder(action: &str, kind: &str) -> EventBuilder`；`builder_for(namespace: &[&str], action_id: &str, kind: &str)`；`from_request(&cedar_policy::Request) -> Result<Event, Error>`；访问器 `kind/action/namespace/timestamp/principal/resource/field/field_path/request_context_path/entity_attributes/…` | src/interpreter/value.rs:507-859 |
| `EventBuilder::{timestamp, principal, resource, principal_for, resource_for, logged_field, field, entity, entity_parents, request_context_field, request_context, build}` | value.rs:877-1152 |
| `Value`（含 `dom_eq / canonical / extension / as_int`） | value.rs:21-175 |
| `parse_trace(log: &str) -> Result<Vec<Event>, Error>`；`replay_log(policies: LoweredPolicySet, log: &str) -> Result<String, Error>` | src/trace_api.rs:21,35 |

**可插拔引擎 trait**（`src/engine.rs`，lib.rs:202-207 再导出）：
- `PolicyEngine: Send`：`prepare(&mut self, policies: &PolicySet, schema: &Schema) -> Result<(), Error>`；`is_authorized(&self, request: AuthorizationRequest<'_>) -> AuthorizationDecision`；`authorize(&self, …) -> AuthorizationOutcome`（默认委托前者）；`supports_policy_update(&self) -> bool`（默认 false）。
- `TemporalEngine: Send`：`prepare(&mut self, leaves: &[TemporalField], schema: &Schema, events: &[EventSignature]) -> Result<(), Error>`；`observe(&mut self, event: &Event)`；`try_observe(&mut self, …) -> Result<(), Rejection>`；`evaluate(&mut self) -> Result<TemporalBindings, String>`（`TemporalBindings = BTreeMap<ExtensionId, bool>`）；`set_generation / supports_partitioning / set_partition_keys / set_authored_leaves / supports_policy_update`。
- `ProviderResolver: Send`：`resolve(&self, request: ProviderRequest<'_>) -> Option<Result<Value, String>>`。
- 内置实现：`CedarPolicyEngine::new()`；`InMemoryTemporalEngine::new() / slice_leaves(self) / computed_leaves() / leaf_map()`；`decision_request(event: &Event, schema: &Schema) -> Result<(Request, Entities), String>`；`DecisionRequestCache::new(schema) / decision_request(event)`；`PartitionKey{field_path, root, context_path}`；`partition_value_key(&Value) -> String`。
- `MirrorRule::{Strict, Current, Unchecked}`、`Rejection::{Nonconforming, Unavailable}`（src/conformance.rs:1011,1077）。

**dogwood-ops 层**（宿主中立，报告可序列化）：
- `check_parse(source, &SchemaInputs) -> Result<CheckParseReport, OpError>`（ops.rs:97）
- `explain_policies(…) -> Result<ExplainReport, OpError>`（ops.rs:138）
- `validate_policies(source, &SchemaInputs, action_schema) -> Result<ValidateReport, OpError>`（ops.rs:180）
- `lower_to_cedar(source, &SchemaInputs, action_schema) -> Result<LowerArtifacts, OpError>`（ops.rs:220）
- `replay_trace(source, &SchemaInputs, action_schema, log) -> Result<ReplayReport, OpError>`（ops.rs:298）
- `lower_for_authorizer(source, &SchemaInputs, action_schema) -> Result<LoweredPolicySet, OpError>`（ops.rs:362）
- `check_action_schema / check_event_schema / check_providers / generate_mcp_schema`（ops.rs:405-453）
- `LiveAuthorizer::new(source, action_schema, event_schema: Option<String>, providers: Option<String>, macros: Option<String>) -> Result<LiveAuthorizer, OpError>`（live.rs:493）；`is_authorized(&mut self, event: &EventInput) -> Result<Option<AuthorizerDecision>, OpError>`（live.rs:610）；`reset / decision_count / decision_kinds / event_kinds / actions / last_timestamp`；输入类型 `EventInput / EntityInput / EntityRef`，输出 `AuthorizerDecision{index, timestamp, verdict, allowed, determining_rules, errors}`。
- `SchemaInputs{event_schema: Option<&str>, providers: Option<&str>, macros: Option<&str>}`（ops.rs:31）。

**dogwood-formatter**：`pub fn format_policies(source: &str) -> String`（dogwood-formatter/src/lib.rs，唯一入口，解析失败原样返回）。

**pre-lowering 诊断视图**（`ParsedPolicy`，src/policy_set.rs:506-711）：`index / policy_id / effect / expanded_source / informalize / temporal_count / uses_temporal / temporal_conditions / temporal_construct_counts / provider_count / uses_providers / provider_invocations / undeclared_providers / scope / provider_invocations_with_args`；`PolicyScope / PrincipalConstraint / ActionConstraint / ResourceConstraint`（src/policy_view.rs，叶子为 cedar_policy::EntityUid，无需依赖 cedar-policy-core）；`Informalization / Layout / Phrase`（src/informalize.rs）；`TemporalConstructCounts`（temporal/construct_counts.rs）。

### 5.6 尚未公开（private）但静态分析可能需要访问的结构

| 私有项 | 位置 | 静态分析用途 | 现有公开替代 |
|---|---|---|---|
| 表面 Cedar AST：`ast::{PolicySet, Policy, Expr, ExprKind, BinOp, UnOp, Scope, Cond, MacroDef, MacroBody}` | src/ast.rs（`pub(crate) mod ast`，lib.rs:35） | 自定义数据流/策略组合分析需直接遍历 Cedar 表达式树 | `ParsedPolicy` 诊断访问器（计数/条件/scope 视图/informalize）；lowered Cedar AST 经 `as_cedar()` 可得（cedar-policy 公开类型） |
| 语义 parser 与宏展开内部：`parser`、`macros` | src/parser/mod.rs、src/macros/mod.rs（lib.rs:50-51） | 展开前后对照、宏依赖图 | `ParsedPolicy::expanded_source()`；`frontend-export` feature 的阶段 JSON |
| lowering 内部：`cedarify::{to_ast, schema_augment}`、`api::Lowered` | src/cedarify/、src/api.rs（lib.rs:34,36） | 提升映射、schema 增广细节 | `LoweredPolicySet` 公开产物（temporal_fields/provider_fields/event_signatures/cedar_schema） |
| 时序检查器：`extension::temporal::check`（封闭性/range-restriction/类型检查实现） | src/extension/temporal/check.rs | 复用静态良构判定 | `Validator::validate` 的 Extension findings；`temporal_ast` 公开 AST 可自行重写检查 |
| event schema 内部：`event_schema::{ast, derive, pin, relativize, validate}` | src/event_schema/（lib.rs:40） | pin 注入与相对化重写的静态分析 | `EventSignature/EventPin/PartitionKey` 公开视图；`nonrelativized_temporal_fields()` 对照 |
| 解释器：`interpreter::eval::{eval_condition, eval_agg_expr, request_env}`（函数 pub 但模块 pub(crate)） | src/interpreter/eval.rs（lib.rs:45） | 符号求值/抽象解释需复用单步语义 | 经 `TemporalEngine` trait 以 `TemporalField.condition`（公开 AST）自行实现；`corpus` feature 回归语料对照 |
| `Span` 类型与 `error` 内部 | src/error.rs（lib.rs:39；`dummy_span` 公开） | 源位置映射 | `dummy_span()`；`SourceLoc` 公开；错误自渲染 snippet |
| `conformance::RuntimeChecks`、`identity::SetIdentity` | src/conformance.rs、src/identity.rs | 运行时符合性规则复用 | `check_event_conformance`、`PolicyRef/PolicySetVersion` |
| `validate`（验证实现主体） | src/validate.rs（lib.rs:56） | 自定义验证通道 | `Validator` 公开入口 |
| Lean 前端桥：`lean_frontend`（feature lean-frontend） | src/lean_frontend/（lib.rs:48-49） | 证明正确前端复用 | `Frontend::Lean/Shadow` 公开选择 |

补充：`temporal_ast` 的公开是**刻意扩面**（lib.rs:238-240 NOTE），专为外部时序编译器读取 leaf 条件；构造时瞬态节点（Call/SigilRef/Refine/ParamRef/BinderRef）的良构性由调用方负责，Dogwood 自身保证仅对其产出的树成立。`frontend-export`（默认关闭、doc(hidden)、非支持 API）与 `dogwood-lean/bridge` 提供两条额外的内部产物导出通道，供差分测试而非生产集成。

---

## 附：关键结论速览

1. Dogwood = Cedar 超集 + MFOTL 时序片段；参考解释器 Rust 实现，语义由 Lean 4 规约与约 60 个定理模块背书，Rust 关键路径另有 Verus 注解。
2. 时序核心算子仅 `formerly / previous / since / exists / tp / count / sum / 谓词 / 比较 / && / !`；博客四个聚合操作全部是标准库宏（`configuration/default_macros.dw`）。
3. 运行时为逐事件状态机：`submit → ingest → (observe | decide_at)`，全链路 fail-closed；时序 leaf 与 provider 输出以 `context.*` 槽注入 Cedar 请求，决策语义与 Cedar 完全一致。
4. 博客对象是 AgentCore Policy（非 Gateway）；仓库零 AgentCore 字样；博客明确时序条件当前不支持 Cedar 自动推理工具。静态可分析性来自 compile-to-Cedar、静态宏展开、range-restriction、窗口/视野上界、解析预算与 Lean 证明。
5. 外部复用面完整覆盖 parse→lower→validate→authorize 生命周期与可插拔引擎 trait；表面 Cedar AST、宏展开器、时序检查器、解释器内部为 crate 私有，静态分析可经 `temporal_ast`、`ParsedPolicy` 视图、lowered Cedar 产物与 frontend-export/bridge 通道间接获取。