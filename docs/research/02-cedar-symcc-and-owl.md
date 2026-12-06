# Cedar 符号编译（cedar-policy-symcc）与 cedar-owl 全栈技术拆解

- 研究员：Intern-2。日期：2026-12-04。
- 输入仓库：`/Users/lius/Desktop/code/agent-safety/cedar`（重点 `cedar-policy-symcc`）与 `/Users/lius/Desktop/code/agent-safety/cedar-owl`。两仓库全程只读。
- 路径约定：第 1 章源码路径相对 `cedar/cedar-policy-symcc/`；第 2 章源码路径相对 `cedar-owl/`。
- 版本事实：本地 `cedar` 仓库内 `cedar-policy-symcc/Cargo.toml:5` 标注 `version = "0.9.0"`（开发树）；`cedar-owl/Cargo.toml:16-18` 依赖 crates.io 发布版 `cedar-policy-symcc = "0.9.1"`，并以 `=` 精确锁定 `cedar-policy = "=4.15.0"`、`cedar-policy-core = "=4.15.0"`。cedar-owl 未通过 path 依赖本地 cedar 仓库。symcc 每个 minor 版本与 cedar-policy 成对升级（0.9.x ↔ 4.15.0）。

## 1. cedar-policy-symcc 符号编译管线全解构

### 1.1 包结构与模块职责

`src/symcc.rs:17-18` 声明整个模块是 Lean 规范 `cedar-spec/cedar-lean/Cedar/SymCC.lean` 的尽可能直译实现，翻译正确性由 Lean 形式化证明背书。模块清单（`src/symcc.rs:20-49`）与职责：

| 模块 | 职责 |
| :--- | :--- |
| `term.rs` / `term_type.rs` / `type_abbrevs.rs` / `arc_ord.rs` | 符号中间表示：Term、TermType、类型别名、Arc 共享与序 |
| `factory.rs` | Term 智能构造器（类型检查 + 部分求值），保证良构性 |
| `op.rs` / `function.rs` / `ext.rs` / `extfun.rs` / `bitvec.rs` | 算子表、一元函数（UUF/UDF）、扩展值、扩展函数符号编码、位向量具体语义 |
| `extension_types/{decimal,ipaddr,datetime}.rs` | 扩展类型的具体表示与解析 |
| `env.rs` | SymEnv：符号请求 + 符号实体（attrs/ancestors/tags 函数）+ CompiledSchema |
| `compiler.rs` | Cedar AST → Term 编译 |
| `enforcer.rs` | 实体层级不变量（footprint / acyclicity / transitivity）断言生成 |
| `verifier.rs` | 各验证目标的 SMT 断言（VC）构造 |
| `encoder.rs` | Term → SMT-LIB2 编码 |
| `solver.rs` / `solver_pool.rs` / `smtlib_script.rs` | 外部求解器进程驱动、池化、脚本写出 |
| `decoder.rs` / `decoder/sexpr.rs` / `interpretation.rs` | SMT 模型解析与符号解释 |
| `concretizer.rs` / `extractor.rs` / `symbolizer.rs` | 解释 → 具体 Request/Entities；具体 → 符号 |
| `authorizer.rs` / `result.rs` / `err.rs` | 原生求值器回放、结果与错误类型 |
| `entity_tag.rs` / `tags.rs` | 实体 tag 的 record 打包与函数封装 |
| `symccopt.rs` + `symccopt/*` | 预编译优化层（`CompiledPolicy/CompiledPolicySet` 与 `_opt` API） |

数据流：`cedar_policy_core::ast::Expr` → `compiler::compile` → `Term` → `verifier` 构造 `Asserts`（合入 `enforcer` 层级约束）→ `encoder::Encoder` → SMT-LIB2 → 求解器 → `decoder` 反解模型 → `extractor`/`concretizer` 生成具体反例。

顶层驱动器 `SymCompiler<S>`（`src/symcc.rs:102-105`，字段 `solver: S`、`reset_mode: ResetMode`）对应 Lean 的 `SolverM` monad：

```rust
// src/symcc.rs:148 任一断言编译为常量 false 直接 UNSAT；全 true 直接 SAT；否则 set_logic("ALL") 后编码求解
pub async fn check_unsat_asserts(&mut self, asserts: &Asserts, symenv: &SymEnv) -> Result<bool>
// src/symcc.rs:201 SAT 时 decode_model；debug_assertions 下逐条 assert.interpret(&interp) 回放模型，失败报 Error::ModelInvalid
pub async fn check_sat_asserts(...) -> Result<Option<Interpretation<'a>>>
// src/symcc.rs:264 文档要求 footprint 覆盖生成 asserts 的全部表达式（soundness 前提）
pub async fn sat_asserts(asserts, symenv, footprint: impl IntoIterator<Item = E>)
```

### 1.2 Term IR 与类型系统

#### 1.2.1 Term / TermType 完整定义

```rust
// src/symcc/term.rs:72-103
pub enum Term {
    App { op: Op, args: ArcOrd<Vec<Term>>, ret_ty: TermType },  // 函数应用
    None(TermType),                                            // option 空值（即错误值），携带内部类型
    Prim(TermPrim),                                            // 字面量
    Record(ArcOrd<BTreeMap<Attr, Term>>),                      // 属性记录
    Set { elts_ty: TermType, elts: ArcOrd<BTreeSet<Term>> },   // 有限集（元素同型）
    Some(ArcOrd<Term>),                                        // option 包装
    Var(TermVar),                                              // 带类型变量 { id: SmolStr, ty: TermType }
}
// term.rs:56-67
pub enum TermPrim { Bitvec(BitVec), Bool(bool), Entity(EntityUID), Ext(Ext), String(SmolStr) }
// src/symcc/term_type.rs:33-52（类型层名为 TermType，仓库内无名为 Sort 的类型）
pub enum TermType {
    Option { ty: ArcOrd<TermType> },
    Bitvec { n: Width },                    // Width = NonZeroU32
    Bool,
    Entity { ety: EntityType },             // EntityType = cedar_policy::EntityTypeName
    Ext { xty: ExtType },                   // ExtType::{IpAddr, Decimal, DateTime, Duration}
    String,
    Record { rty: ArcOrd<BTreeMap<Attr, TermType>> },
    Set { ty: ArcOrd<TermType> },
}
```

枚举变体顺序刻意对齐 Lean 的派生 `Ord`（`term.rs:54,71` 启用 `clippy::arbitrary_source_item_ordering`；`Set` 的 `elts_ty` 先于 `elts` 声明以先比较元素类型，`term.rs:92-95`）。关键方法：`Term::type_of(&self) -> TermType`（`term.rs:180`，App 直接取存储的 `ret_ty`）、`Term::is_literal`（`term.rs:196`）、`From<bool/i64/BitVec/SmolStr/EntityUID/Ext/TermVar>`（`term.rs:106-150`，`i64` 生成 bv64）。`TermType::of_type(&validator::types::Type) -> Result<Self, CompileError>`（`term_type.rs:113-179`）完成 validator 类型映射：`Long → Bitvec 64`；AnyEntity、多元素 EntityLUB、空集合类型、开放 record、Never 报 `UnsupportedFeature`；可选属性经 `of_qualified_type`（`term_type.rs:188`）包成 `Option`。辅助构造 `set_of`/`option_of`/`tag_for(ety) -> Record{entity, tag}`（`term_type.rs:58-78`）。

共享与去重机制：仓库无全局 interning 表。`ArcOrd<T>(Arc<T>)`（`arc_ord.rs:29`）提供结构共享与 `Ord` 指针快路径（`Arc::ptr_eq` 相等即 `Equal`，否则递归结构比较，`arc_ord.rs:31-40`）；结构去重由 Encoder 的 memo 表完成（见 1.5）。`type_abbrevs.rs:25-64` 定义 `Attr = SmolStr`、`Width = NonZeroU32`（类型系统禁止 0 宽度）与宽度常量 `ONE..HUNDRED_TWENTY_EIGHT`；`OrdPattern`（`:118-175`）为 `ast::Pattern` 补全 Ord。

#### 1.2.2 Factory：无状态智能构造器模块

`factory.rs` 是一组自由函数（无结构体、无缓存表）。`term.rs:23-26` 规定 Term 必须经 factory 构造，factory 承担类型检查与部分求值。核心签名（均返回 `Term`）：

- 结构：`none_of(ty)`（`:44`）、`some_of(t)`（`:48`）、`set_of(ts, elts_ty)`（`:52`，BTreeSet 排序去重）、`record_of(ats)`（`:59`）、`tag_of(entity, tag)`（`:63`）。
- 布尔/UF：`not`（`:69`，常量折叠 + 双重否定消除）、`and`（`:113`，幂等/单位元/零元/互补化简）、`or`（`:129`）、`implies`（`:145`）、`eq`（`:149`，同项→true、异字面量→false、`Some/Some` 解包比较、`Some/None`→false）、`ite`（`:180`，条件常量化简、`ite(g,t,false)→and(g,t)`、双 Some 分支把 ite 推进 Some 内部）、`app(f: UnaryFunction, t)`（`:216`，UUF 建 App；UDF 对字面量查表、对符号项 `rfold` 生成链式 ite）。
- 位向量：`bvneg`（`:248`）、`bvadd/bvsub/bvmul/bvsdiv/bvudiv/bvsrem/bvsmod/bvurem/bvshl/bvlshr`（`:299-337`，双字面量即求值）、`bvslt/bvsle/bvult/bvule`（`:361-375`）、溢出谓词 `bvnego`（`:378`）/`bvsaddo/bvssubo/bvsmulo`（`:403-413`）、`zero_extend(n, t)`（`:425`，加宽 n 位）。位向量仅做常量传播（弱部分求值），但保证全具体输入必得全具体输出（`:243-246`）。
- 集合：`set_member`（`:462`）、`set_subset`（`:474`）、`set_inter`（`:494`）、`set_is_empty`（`:523`）、`set_intersects`（`:540`）。
- 投影：`option_get`（`:546`）、`record_get(t, a)`（`:560`）、`string_like(t, p: OrdPattern)`（`:580`，字面串直接 `wildcard_match`）。
- 扩展访问器：`ext_decimal_val`（`:593`，→bv64）、`ext_ipaddr_is_v4/addr_v4/prefix_v4/addr_v6/prefix_v6`（`:606-676`）、`ext_datetime_val/of_bitvec`（`:677-711`）、`ext_duration_val/of_bitvec`（`:712-748`）。
- Option 组合子（三值传播核心）：`is_none`（`:749`）、`is_some`（`:779`）、`if_false(g,t) = ite(g, none, some t)`（`:783`）、`if_true(g,t)`（`:787`）、`if_some(g,t)`（`:792`，g 为 None 则整体 None）、`any_true/any_none`（`:799-806`）、`if_all_some(gs,t)`（`:807`，任一 None 则 None）。

#### 1.2.3 三值语义与扩展类型表示

错误值统一表示为 `Term::None`，无独立 error 变体。求值语义三值为 `Some(true)` / `Some(false)` / `None`；运行期可能错误（Long 溢出、缺属性、tag 缺失、datetime 溢出）经 `if_some/if_false/if_true/if_all_some` 在 IR 内符号化传播；编译期类型错误走 `CompileError`。

扩展类型（`extension_types/`）全部归约为位向量：

- **Decimal**（`decimal.rs:39`）：`pub struct Decimal(pub i64)`，4 位定点（`DECIMAL_DIGITS = 4`，`:32`），内部值 = 十进制数 × 10⁴（`12.34 → 123400`）。`FromStr`（`:51-103`）严格解析（小数 1..4 位、拒绝 `-.5` 等）。比较函数直接对内部值 bvslt/bvsle（`extfun.rs:48-62`），无十进制专用 SMT 理论。
- **IPAddr**（`ipaddr.rs`）：`IPv4Addr{val: BitVec}`（bv32，`:73`）/`IPv6Addr`（bv128，`:125`）；`IPv4Prefix{val: Option<BitVec>}`（bv5，`:210`）——`of_nat(pre)` 在 pre<32 时存 `Some(bv5)`，pre=32 时存 `None`（`:230-238`）；IPv6Prefix 同理（bv7，None=128）。`CIDRv4{addr, prefix}`（`:327`）的 `range`（`:352-370`）计算 lo=`(addr>>w)<<w`、hi=lo+2^w−1，`in_range` 为双区间无符号包含（`:376-381`）。`IPNet::{V4, V6}`（`:445`）；loopback 常量 `127.0.0.0/8`、`::1/128`，multicast `224.0.0.0/4`、`ff00::/8`（`:452-483`）。解析禁前导零、支持 `::` 压缩、不支持内嵌 IPv4（`:522-725`）。符号侧 `subnet_width = ite(is_none(prefix), 0, 2^w − zero_extend(get prefix))`（`extfun.rs:73-87`）；变参 `isInRange` 中族不匹配的 range 贡献 false（`extfun.rs:121-143`）。
- **Datetime/Duration**（`datetime.rs`）：`Datetime{val: i64}` = UTC epoch 毫秒（`:43`）、`Duration{val: i64}` = 毫秒可负（`:274`）。符号 `offset = if_false(bvsaddo(dt,dur), Datetime(bvadd))`（溢出→None，`extfun.rs:185-192`）、`duration_since = if_false(bvssubo, Duration(bvsub))`（`:194-201`）、`to_date` 用 `bvsmod` 保证负时间戳向下取整到天（`:203-213`）、`to_seconds/minutes/hours/days` 逐级 `bvsdiv`（`:169-183`）。

#### 1.2.4 Op / Ext / UnaryFunction

`Op` 完整变体（`op.rs:62-113`，字母序）：`And; Bvadd, Bvlshr, Bvmul, Bvneg, Bvnego, Bvsaddo, Bvsdiv, Bvshl, Bvsle, Bvslt, Bvsmod, Bvsmulo, Bvsrem, Bvssubo, Bvsub, Bvudiv, Bvule, Bvult, Bvurem; Eq; Ext(ExtOp); Ite; Not; OptionGet; Or; RecordGet(Attr); SetInter, SetMember, SetSubset; StringLike(OrdPattern); Uuf(ArcOrd<Uuf>); ZeroExtend(u32)`。理论归属：布尔/Eq/Ite/Uuf → SMT core；Bv*/ZeroExtend → BV；Set* → cvc5 有限集理论（FS）；OptionGet/RecordGet/StringLike/Ext → ADT trusted mapping。`ExtOp` 10 变体（`op.rs:44-55`）：`DatetimeOfBitVec, DatetimeVal, DecimalVal, DurationOfBitVec, DurationVal, IpaddrAddrV4, IpaddrAddrV6, IpaddrIsV4, IpaddrPrefixV4, IpaddrPrefixV6`。

`UnaryFunction::{Uuf(ArcOrd<Uuf>), Udf(ArcOrd<Udf>)}`（`function.rs:53-56`）；`Uuf{id, arg: TermType, out: TermType}`（`op.rs:28-35`）；`Udf{arg, out, table: ArcOrd<BTreeMap<Term,Term>>, default: Term}`（`function.rs:24-29`）——UDF 承接 cvc5 模型的"查找表 + default"函数解释。`Ext`（`ext.rs:37-42`）四变体 Decimal/Ipaddr/Datetime/Duration，`TryFrom<&RestrictedExpr>`/`TryFrom<&Value>` 与 `TryFrom<&Ext> for Value`（`ext.rs:145-217`）完成与 Cedar 值互转（datetime 经 `epoch.offset(duration)` 三步重建）。`SymTags{keys, vals}`（`tags.rs:41-51`）：`has_tag = set_member(tag, keys(e))`、`get_tag = if_true(has_tag, vals(tag_of(e,s)))`；二元 tag 函数经 `EntityTag::mk`（`entity_tag.rs:30`）打包 `{entity, tag}` record 规避二元 Term 函数。

### 1.3 SymEnv：符号环境设计（env.rs）

```rust
// env.rs:48-53
pub struct SymRequest { pub principal: Term, pub action: Term, pub resource: Term, pub context: Term }
// env.rs:94-108
pub struct SymEntityData {
    pub attrs: UnaryFunction,                          // E → 属性 record
    pub ancestors: BTreeMap<EntityType, UnaryFunction>,// 按 (实体类型, 祖先类型) 分区：E1 → Set<E2>
    pub members: Option<BTreeSet<SmolStr>>,            // enum 实体/Action 的合法 EID 集
    pub tags: Option<SymTags>,
}
// env.rs:119 / 174-179
pub struct SymEntities(pub BTreeMap<EntityType, SymEntityData>);
pub struct SymEnv { pub request: SymRequest, pub entities: Arc<SymEntities> }
```

构建规则：

- `SymEntityData::of_entity_type`（`env.rs:190-258`）：普通类型为 attrs 与每个祖先类型各生成一个 UUF（`ancs[{ety},{anc_ty}]: E → Set<E>`）；ancestors 关系由反转 schema `descendants` 闭包得到（`EntitySchemaEntry::of_schema`，`env.rs:501-526`）。enum 类型 attrs 为空表 UDF、members=Some(eids)。
- `of_action_type`（`env.rs:260-328`）：Action 的 ancestors 是 **UDF 字面查找表**（从 `ValidatorSchema::action_entities()` 展开具体祖先 UID 集合，default 空集）。普通实体层级符号化（UUF），action 层级具体化。
- `SymRequest::of_request_type`（`env.rs:380-400`）：principal/resource/context 为 `Term::Var`，**action 为字面量 `TermPrim::Entity(uid)`**——每次编译固定一个具体 action（对应 RequestEnv 分治）。
- `CompiledSchema{schema, entities: Arc<SymEntities>}`（`env.rs:433-471`）：`new` 先 `check_complete()`，SymEntities 全 schema 预计算一次；`sym_env(&RequestEnv)`（`:463`）仅重建廉价 SymRequest，注释标注必须与 `SymEnv::of_env` 产出一致的 INVARIANT。
- UID 排序无显式公理，全部来自派生 Ord + BTreeSet/BTreeMap 有序容器，保证编码确定性（enum 成员按字典序编号）。查询方法 `is_valid_entity_uid`（`env.rs:150-161`）对 enum 类型额外检查 EID ∈ members。

### 1.4 Compiler：AST → Term 编译规则与不变量

入口与总契约：

```rust
// src/symcc/compiler.rs:709；文档契约(:702-704)：x 在 Γ 下有类型 τ 且 env 良构 ⇒ 产出类型为 Option(τ) 的良构 Term
pub fn compile(x: &Expr, env: &SymEnv) -> Result<Term>
```

每个 Cedar 表达式编译为 Option 包裹的 Term，`Term::None` 即错误值。分类规则（`compile` 的 match，`compiler.rs:710-807`）：

| AST 类别 | 函数（行号） | 规则要点 |
| :--- | :--- | :--- |
| 字面量 | `compile_prim`（`:47`） | Bool/Long(bv64)/String 包 `some_of`；EntityUID 先 `is_valid_entity_uid` 校验 |
| 变量 | `compile_var`（`:63`） | principal/action/resource 须 entity 型，context 须 record 型 |
| if | `compile_if`（`:367`） | 条件 `Some(b)` 短路选支；符号条件 `if_some(t1, ite(option_get(t1), t2, t3))`，条件 None 整体 None |
| && / \|\| | `compile_and`（`:387`）/`compile_or`（`:405`） | 左值 `Some(false)`/`Some(true)` 短路返回左值（保留 `false && error = false` 语义）；否则 `if_some` + ite |
| 一元 | `compile_app1`（`:96`） | `!`→not；`-`→`if_false(bvnego(t), bvneg(t))`（溢出即 None）；isEmpty→set_is_empty；外层 `if_some` 传播错误 |
| like / is | `compile_like`（`:113`）/`compile_is`（`:122`） | like→string_like；is 为静态类型判定 `(ety1 == ety2).into()`（Entity 类型携带 ety） |
| 二元 | `compile_app2`（`:200-290`） | Eq 经 `reducible_eq`（`:138`，异型双 prim 静态判不等）；`<`/`<=` 支持 bv64/DateTime/Duration（取 val 后 bvslt/bvsle）；`+ - *` 用 `if_false(bvsaddo/bvssubo/bvsmulo, …)` 把溢出变 None；contains* 要求元素类型严格相等 |
| in | `compile_in_ent`（`:148`）/`compile_in_set`（`:161`） | 实体-实体：`eq(t1,t2) ∨ t2 ∈ ancs(t1)`（自反性由 eq 显式提供，ancestors 不含自身）；实体-集合：`t ∈ ts ∨ intersects(ts, ancs(t))` |
| has / 链式 has | `compile_has_attr`（`:303`）/`compile_ext_has_attr`（`:315`） | Option 属性→`is_some(record_get)`；必选→true；缺失→false；链式右结合合取，DAG 节点数随链深线性增长（测试 `:1669-1707`） |
| getAttr | `compile_get_attr`（`:355`） | Option 属性直接 `record_get`；必选包 `some_of`；缺失报 NoSuchAttribute |
| hasTag / getTag | `compile_app2`（`:174-198`） | 委托 SymTags；未声明 tags 时 has=false / get=TypeError |
| 集合字面量 | `compile_set`（`:423`） | 空集合字面量不支持（`:424-427`）；元素须同型；`if_all_some(ts, some_of(set_of(map option_get)))` |
| record 字面量 | `compile_record`（`:452`） | `if_all_some(值, some_of(record_of(…)))`，任一字段错误整个 record 为 None |
| 扩展调用 | `compile_call`（`:597-700`） | 按名+元数分派到 `compile_call{0,1,2,n}[_error]`（`:463-596`）：严格校验实参类型 = `Option(Ext xty)`，`option_get` 后应用编码函数，嵌套 `if_some`；可错版（offset/durationSince/toDate）返回 Option，不可错版包 some_of；构造器 `compile_call0` 只接受字面字符串（符号串传 `decimal()` 报 TypeError，测试 `:928-934`） |
| Slot / Unknown | `:797-802` | 模板与部分求值一律 UnsupportedFeature |

不变量的实际位置（与任务预设的差异）：

- **Well-typedness 前置检查在 `src/symcc.rs:677-774`**：`well_typed_policy`（先 `schema.check_complete()`）→ `well_typed_policy_inner` 调用 `Validator::validate_entity_types_and_literals` 与 `Typechecker::typecheck_by_single_request_env`（Strict），并用 typechecker 返回的改写后等价表达式重建 Policy；`well_typed_policies` 另拒绝 template-linked 策略。compiler.rs 内部只做逐构造器动态类型防护（返回 TypeError）。
- **Footprint / Acyclicity / Transitivity 在 `src/symcc/enforcer.rs`**：`footprint(x, env)`（`:126-183`）收集 `x1 in x2` 中 `value_footprint(x1)`（`:88-110`，叶子=变量/实体字面量/getAttr/getTag）的 option-entity 项，if/and/or 按编译后条件常量剪枝；`acyclicity(t, es)`（`:195-218`）生成 `is_some(t) ⇒ ¬(get t ∈ ancs[E,E](get t))`（非自反）；`transitivity(t1, t2, es)`（`:221-290`）生成 `t2 ∈ ancs[E1,E2](t1) ⇒ ∀E3. ancs[E2,E3](t2) ⊆ ancs[E1,E3](t1)`；`enforce(xs, env)`（`:293-300`）对 footprint 全体做 acyclicity + 两两 transitivity。verifier 在每个 VC 中合入这些断言（`verifier.rs:51/73/98`）。实体层级"DAG = 非自反传递闭包"以 SMT 断言 enforcement 实现，编码器不做构造性传递闭包。

### 1.5 Encoder：SMT-LIB2 编码（encoder.rs）

```rust
// encoder.rs:122-128
pub struct Encoder<'a, S> { terms: BTreeMap<Term, SmolStr>, types: BTreeMap<TermType, SmolStr>,
                            uufs: BTreeMap<Uuf, SmolStr>, enums: BTreeMap<&EntityType, &BTreeSet<SmolStr>>, script: S }
pub fn new(env: &SymEnv, script: S) -> Result<Self>                                  // :161
pub async fn encode(&mut self, ts: impl ExactSizeIterator<Item=&Term>) -> Result<()> // :602
pub async fn encode_term(&mut self, t: &Term) -> Result<SmolStr>                     // :488
pub fn finalize(self) -> Encoder<'a, ()>                                             // :177 供 decoder 读回映射
```

`encode` 先声明参数化 Option datatype `(declare-datatypes ((Option 1)) ((par (X) ((none) (some (val X))))))`（`:603-605`），再逐项编码并 `assert`。memo 表保证每个结构相等 Term 只翻译一次，输出为 A-normal form（每个 s-表达式体只含 id 或字面量，`:53-60`）。命名约定：term=`t{n}`、uuf=`f{n}`、实体类型=`E{n}`、enum 成员=`{E}_m{n}`、record 类型=`R{n}`、属性 selector=`{R}_a{n}`（`:130-152`）。

Sort 映射（`encode_type`，`:278-314`）：

| TermType | SMT 编码 |
| :--- | :--- |
| Bool / String / Bitvec n | 内建 `Bool` / `String` / `(_ BitVec n)` |
| Option T | `(Option enc(T))`（参数化 ADT） |
| Set T | `(Set enc(T))`（cvc5 有限集理论） |
| Entity E | 普通类型单构造器 `(declare-datatype E0 ((E0 (E0_eid String))))`；enum 类型每成员一个无参构造器，按 BTreeSet 字典序编号（`declare_entity_type`，`:201-225`） |
| Ext | `Decimal(decimalVal (_ BitVec 64))`；`IPAddr` 双构造器 `(V4 (addrV4 (_ BitVec 32)) (prefixV4 (Option (_ BitVec 5))))` / `(V6 (addrV6 (_ BitVec 128)) (prefixV6 (Option (_ BitVec 7))))`；`Datetime(datetimeVal (_ BitVec 64))`；`Duration(durationVal (_ BitVec 64))`（`:227-252`） |
| Record | 单构造器，字段按属性名字典序排列，selector `R{i}_a{j}`（`:254-275`） |

实体层级编码：每个 UUF 经 `encode_uuf`（`:370-385`）声明为 `(declare-fun f{n} (E1) (Set E2))` 等，层级合法性由 enforcer 断言约束（见 1.4）；action ancestors UDF 编译期已展开为字面集合/ite。实体字面量 `define_entity`（`:387-415`）：enum 成员用构造器常量，普通实体 `(define-fun tN () E (E "eid"))`。

项编码要点（`encode_term`，`:488-590`）：`None → (as none (Option T))`；`Some → (some t)`；Set → 空集 `(as set.empty (Set T))`、非空 `(set.union (set.singleton t1) …)` 单遍构造（`:329-354`）；Record → `(R{i} v0 v1 …)`；RecordGet → selector 应用（`index_of_attr` 取 BTreeMap keys 位置，`:417-446`）；StringLike → `(str.in_re s regex)`，模式编码 Wildcard→`(re.* re.allchar)`、Char→`(str.to_re "c")`、连接 `(re.++ …)`（`:732-762`）。字符串双层转义（`"`→`""`、`\`→`\u{5c}`、非可打印→`\u{hex}`），最大码点 196607（对齐 cvc5，`:621`）。唯一 trusted 项级重写：`Bvnego → (= t (_ bv{2^(n-1)} n))`（兼容 cvc5 < 1.1.2，`:543-578`）。算子名映射 `encode_op`/`encode_ext_op`（`:707-730`）：`Eq→"="`、`OptionGet→"val"`、`IpaddrIsV4→"(_ is V4)"`（datatype tester）、`ZeroExtend(n)→"(_ zero_extend n)"`，其余用 `Op::mk_name`（`op.rs:139-175`）。

### 1.6 求解器进程驱动（solver.rs / solver_pool.rs / smtlib_script.rs）

默认外部求解器为 cvc5（README 要求 ≥1.3.1）。`Solver` trait（`src/symcc/solver.rs:91`）四方法：

```rust
fn smtlib_input(&mut self) -> &mut (dyn AsyncWrite + Unpin + Send);
async fn enable_models(&mut self) -> Result<()>;
async fn check_sat(&mut self) -> Result<Decision>;
async fn check_sat_with_model(&mut self) -> Result<DecisionWithModel>;
// Decision::{Sat, Unsat, Unknown}（:45）；SolverError（:71）
```

`LocalSolver` 构造（均同步 spawn 子进程）：

```rust
pub fn cvc5() -> Result<Self>                       // :231，等价 cvc5_with_args(["--tlimit=60000"])
pub fn cvc5_with_args(args) -> Result<Self>         // :237，查找顺序：CVC5 环境变量 → PATH 上的 cvc5
pub fn from_command(cmd: &mut tokio::process::Command) -> Result<Self>  // :205，可接 z3 等任意 SMT-LIB 进程
pub async fn clean_up(&mut self) -> Result<()>      // kill 子进程
```

完整启动命令默认 `cvc5 --lang smt --tlimit=60000`。超时语义以实测为准（cedar-owl `docs/phase1_symcc_api_probe.md` §4，cvc5 1.4.2）：`--tlimit` 限制子进程累计墙钟总时间，超时 SIGABRT、实例报废；`--tlimit-per` 限制单次 `(check-sat)`，超时输出 `unknown`（symcc 映射 `Error::SolverUnknown`），进程存活可复用。长驻多查询编译器应经 `from_command` 显式传 `--tlimit-per` 并设 `kill_on_drop(true)`。z3 经 `from_command`（或官方调试脚本 `cvc5_tee.py --z3`，等价 `CVC5=z3 --strip-args --solver-args="-in"`）接入；decoder 内建 Z3 输出格式兼容（裸 `some/none`、等式参数两侧、跳过未知 define-fun）。

交互协议为**每查询一个独立完整脚本，无增量 push/pop**：`check_unsat_asserts`（`src/symcc.rs:148`）流程 = reset → `(set-logic ALL)` → Encoder 输出全部声明与断言 → 一次 `(check-sat)` 读一行；SAT 取模型路径追加 `(get-model)` 逐行读到右括号闭合（`solver.rs:271`）。解析出错 kill 子进程。常量短路：任一断言字面 `false` 直接 UNSAT、全 `true` 直接 SAT，均不调求解器。`ResetMode`（`src/symcc.rs:85`）：`Emit`（默认，发 `(reset)`）/ `Comment`（发 `; (reset)`，适配每查询独立进程的实现）；`tests/reset_mode.rs` 用 `WriterSolver`（`solver.rs:361`，只写脚本、恒回 Unknown）验证 Comment 模式仅改变 reset 行。

`SolverPool`（`solver_pool.rs`）：`SolverPoolConfig` 默认 `min_solvers=1, max_solvers=4, acquire_timeout=None`（`:119`）；`acquire`（`:181`）经 semaphore 取空闲进程或新建；`PooledSolver::Drop`（`:296`）spawn tokio 任务发 `(reset)` 后归还，失败即丢弃；`mark_failed`（`:256`）标记后拒绝再写。`smtlib_script.rs` 的 `SmtLibScript` trait 对任意 `AsyncWrite` blanket 实现 `set_logic/assert/declare_datatype/check_sat/get_model/reset/exit` 等逐行输出方法，构成编码输出薄层。

### 1.7 模型解码与具象反例（decoder / interpretation / extractor / concretizer）

完整链条：`(get-model)` 字符串 → `parse_sexpr` → `decode_model` → `Interpretation` → `repair_as_counterexample` → `SymEnv::interpret` → `concretize` → `Env{Request, Entities}`。

1. **sexpr**（`decoder/sexpr.rs`）：`SExpr::{BitVec, Numeral(u128), String, Symbol, App}`；`decode_string`（`:95`）处理 `""` 转义与 `\uXXXX`/`\u{...}`；`tokenize`（`:232`）处理 `#b/#x`；入口 `parse_sexpr`（`:428`）。
2. **decoder**（`decoder.rs`）：`pub fn decode_model(model: &str, env: &SymEnv, id_maps: &IdMaps) -> Result<Interpretation, DecodeError>`（`:935`）。`IdMaps::from_encoder`（`:123`）把 Encoder 的命名映射反转为 SMT 名 → TermVar/Uuf。`decode_literal_app`（`:389`）解释 not/or/=/ite、溢出谓词、Option 构造（`(as none T)` / `((as some T) v)`，兼容 Z3 裸构造器）、集合运算与扩展 ADT。`decode_unary_function`（`:731`）解 cvc5 函数模型的三种形态：ite 链（`:767`）、or 表（`:801`）、eq 表（`:832`）→ `Udf{table, default}`。
3. **Interpretation**（`interpretation.rs:36`）：`{vars: BTreeMap<TermVar,Term>, funs: BTreeMap<Uuf,Udf>, env}`；`Term::interpret`（`:75`）指针记忆化递归求值；`SymEnv::interpret`（`:417`）产出全字面量 SymEnv。debug 构建下 `check_sat_asserts` 逐断言 `interpret` 复核，非 true 报 `Error::ModelInvalid`（`src/symcc.rs:234-244`）。
4. **修复**（`extractor.rs`）：`Uuf::repair_as_counterexample`（`:76`）把祖先函数表限制到 footprint 内 UID、其余映射空集，消除无关实体成环导致的非法反例；`SymEnv::extract(&self, exprs, interp) -> Result<Env, ConcretizeError>`（`:164`）。
5. **concretizer**（`concretizer.rs`）：`pub struct Env { pub request: cedar_policy::Request, pub entities: cedar_policy::Entities }`（`:91`，实现 Display）；`TryFrom<&Term> for Value`（`:229`，None 字段丢弃）；`SymRequest::concretize`（`:291`）以 None schema 构造 Request（跳过 schema 校验，代码留 TODO）；`SymEnv::concretize`（`:521`）经 `EntityUIDCollector` 收集表达式中出现的 UID。

生产路径的模型自检止于 debug 符号级 `interpret` 复核；`cedar_policy::Authorizer` 原生回放完整存在于测试设施（1.12），cedar-owl 将回放提升为生产强制步骤（§2.3、ADR-5）。两个 `authorizer.rs`（symcc 与 symccopt）均为符号决策项构造器，承担 `is_authorized` 的 SMT 编码。

反向通道 `symbolizer.rs`：`SymEnv::from_concrete_env(req_env, schema, env: &Env) -> Result<Self, SymbolizeError>`（`:422`）把具体请求/实体转成字面量 Term 与 UDF 查表（`symbolize_attrs/ancs/tags`，`:180-261`），供"反例重编译后断言全为字面 true"的复核路径使用。

### 1.8 高层验证 API 与 UNSAT 公式（lib.rs / verifier.rs）

前端 `CedarSymCompiler<S: Solver>`（`src/lib.rs`）面向 `cedar_policy` 公共类型；`symcc` 核心对应 Lean 模型，`symccopt` 承担预编译优化。构造与实验入口：

```rust
pub fn new(solver: S) -> Result<Self>                                  // lib.rs:298
pub fn with_reset_mode(self, reset_mode: ResetMode) -> Self            // :306
pub async fn check_unsat(&mut self, asserts: &WellFormedAsserts<'_>) -> Result<bool>        // :330
pub async fn check_unsat_raw(&mut self, asserts: Asserts, symenv: &SymEnv) -> Result<bool>  // :343
pub async fn check_sat(&mut self, asserts: &WellFormedAsserts<'_>) -> Result<Option<Env>>   // :351
```

11 个性质 × 4 变体（旧接口 / `_opt` / `_with_counterexample` / `_with_counterexample_opt`）。旧接口自 0.3.0 弃用（CHANGELOG），接收 `&WellTypedPolicy(ies) + &SymEnv`；`_opt` 接收预编译对象。返回语义统一：`Result<bool>` 的 `true` = 性质成立（UNSAT）；`Result<Option<Env>>` 的 `None` = 成立、`Some(env)` = 反例。任务预设的 `check_compare`/`ValidationResult` 在本 crate 中不存在。

`_opt` 全签名（均 `pub async fn`，`&mut self`，行号为本地 0.9.0 源码）：

| 层级 | API | 行号（bool / cex） |
| :--- | :--- | :--- |
| 单策略（match 语义） | `check_never_errors_opt(&CompiledPolicy)` | 380 / 407 |
| | `check_always_matches_opt` / `check_never_matches_opt` | 437/464、490/517 |
| | `check_matches_{equivalent,implies,disjoint}_opt(&CompiledPolicy, &CompiledPolicy)` | 571/608、659/696、747/784 |
| 策略集（授权语义） | `check_implies_opt(&CompiledPolicySet, &CompiledPolicySet)` | 820 / 854 |
| | `check_always_allows_opt` / `check_always_denies_opt` | 880/907、932/959 |
| | `check_equivalent_opt` / `check_disjoint_opt` | 990/1024、1058/1092 |

预编译入口：`CompiledPolicy::compile(&Policy, &RequestEnv, &CompiledSchema)`（`:168`）、`CompiledPolicySet::compile`（`:243`）、`compile_with_custom_symenv`（`:192/:267`，experimental）、`SymEnv::new(&Schema, &RequestEnv)`（`:59`）。`WellFormedAsserts<'a>`（`:1105`）与 11 个 `*_asserts` 自由函数（`never_errors_asserts` `:1151` … `disjoint_asserts` `:1421`）只生成断言不求解，构成自定义断言扩展点；`Asserts = Arc<Vec<Term>>`（`verifier.rs:36`）。`check_sat` 仅接受 `WellFormedAsserts`，0.9.x 无公开的"自定义断言 + 反例"组合入口（cedar-owl ADR-4 记录的同一能力边界）。

**UNSAT 公式**（`src/symcc/verifier.rs`）：每个 VC 形如 `enforce(footprint, env) ∧ ¬φ`，UNSAT ⇔ φ 在全部合法环境上恒真。`verify_evaluate(phi, policy, env)`（`:43`）对策略条件项做 `enforce`（无环 + 传递断言，1.4）后追加 `not(phi(compile(condition)))`；pair/pset 变体对两侧全部条件 enforce（`:62/:84`）。各性质的 φ：

| 性质 | φ（t 为条件的 Option-Bool 编译项，m = eq(t, ⊙true) 即"匹配"，d 为决策项） | 行号 |
| :--- | :--- | :--- |
| never_errors | `is_some(t)` | 108 |
| always_matches | `eq(t, some(true))` | 115 |
| never_matches | `not(eq(t, some(true)))` | 122 |
| matches_equivalent | `eq(m1, m2)` | 128 |
| matches_implies | `implies(m1, m2)` | 148 |
| matches_disjoint | `not(and(m1, m2))` | 165 |
| implies（pset） | `implies(d1, d2)` | 186 |
| always_allows | `implies(d(allow_all), d(pset))` | 214 |
| always_denies | `implies(d(pset), d(empty))` | 219 |
| equivalent | `eq(d1, d2)` | 225 |
| disjoint | `not(and(d1, d2))` | 237 |

决策项 `authorizer.rs::is_authorized`（`:51`）= `and(any_true(permits), not(any_true(forbids)))`，`any_true = eq(t, ⊙true)`——forbid 优先语义直接编码进布尔项。`allow_all()`（`verifier.rs:195`）为条件恒真的 permit。纯 forbid 集决策恒 false，故任意两个纯 forbid 集 trivially equivalent/disjoint（cedar-owl 探针 §5 实测印证）。

### 1.9 symccopt：预编译优化层

`src/symccopt.rs` 是全部 `*_opt` 方法实现体，委托 `verify_*_opt` + `check_unsat_asserts`/`sat_asserts_opt`。四项优化：

1. **预编译缓存**（`symccopt/compiled_policies.rs`）：`CompiledPolicy`（`:36`）缓存 `{term, symenv, policy, footprint: BTreeSet<Term>, acyclicity: BTreeSet<Term>}`；`compile`（`:65`）复用 `CompiledSchema.sym_env` 的 `Arc<SymEntities>`（integration_tests.rs:2545-2568 用 `Arc::ptr_eq` 守卫复用路径）。`into_compiled_policyset`（`:126`）：Forbid ⇒ 决策贡献 false，Permit ⇒ `eq(term, ⊙true)`；`CompiledPolicySet`（`:150`）持有 Bool 决策项；`allow_all/deny_all`（`:233/:245`）。
2. **单遍编译附带 footprint**（`symccopt/compiler.rs`）：`compile(x, env) -> Result<CompileResult{term, footprint, value_footprint}>`（`:948`），`Footprint = LinkedList`（`:47`，O(1) 拼接）；未优化版 enforcer 需对子表达式重复编译求 footprint。常量项不贡献 footprint（`:135`）。
3. **enforce 免重编译**（`symccopt/enforcer.rs:28`）：缓存 acyclicity ∪ footprint² transitivity 直接拼装。
4. **φ 优先短路**（`symccopt/verifier.rs:40`）：先算 `not(phi(term))`，化简为常量 false 即返回 `[false]`，跳过 enforce 与求解器。

`symccopt/extractor.rs::extract_opt`（`:33`）用缓存足迹做 repair + interpret + concretize。0.9.0 起 compile 强制要求 `CompiledSchema`（CHANGELOG BREAKING）。

### 1.10 错误类型（err.rs / result.rs）

`Error`（`src/err.rs:32`）11 变体：`IncompleteSchema`（RFC 116 external 声明）、`ActionNotInSchema`、`CompileError`、`EncodeError`、`SolverError`、`SolverUnknown`、`PolicyNotWellTyped{errs: Vec<ValidationError>}`、`DecodeModel`、`ConcretizeError`、`ModelInvalid{assert: Term}`（debug 自检失败）、`NoPolicies`；`pub type Result<T> = std::result::Result<T, Error>`（`:78`）。`CompileError`（`symcc/result.rs:31`）8 变体：`NoSuchEntityType, NoSuchAttribute, TypeError, UnsupportedFeature, BitVecError, IPError, NonRecordContext, ExtError`。各阶段专属错误（`DecodeError/SymbolizeError/ConcretizeError/SolverError`）经 thiserror 汇入 `Error`。

### 1.11 版本事实与 cedar-owl 的依赖关系

本地 `cedar/cedar-policy-symcc` 为 0.9.0 开发树（`Cargo.toml`），cedar-owl 实际依赖 crates.io `cedar-policy-symcc = "0.9.1"`，后者以 `=` 精确锁定 `cedar-policy = "=4.15.0"` 与 `cedar-policy-core = "=4.15.0"`，三者类型直接互通；symcc 不重导出 cedar-policy，升级必须成对（cedar-owl `docs/phase1_symcc_api_probe.md` §2 实测）。本章行号取自本地 0.9.0 源码，API 签名以 0.9.1 实测探针交叉核验一致。

### 1.12 测试组织（tests/）

核心设施 `tests/utils/mod.rs`（1450 行）对每个 `assert_*_ok` 帮助函数统一执行三层验证：

1. **双路径差分**：`Pathway::{UnoptOnly, OptOnly, Both}`（`:199`，默认 Both）断言旧接口与 `_opt` 接口的 bool 结果与反例 Option 相等，且 `res == cex.is_none()` 交叉校验。
2. **原生 Authorizer 回放**：反例先过 `schema.validate_request` + 带 schema 的 `Entities::from_entities`（`assert_cex_valid`，`:189`），再 `Authorizer::is_authorized` 真实求值并断言决策/错误符合反例语义（always_allows 反例必 Deny、never_errors 反例必产生 evaluation error、matches_* 用 `diagnostics().reason()` 判命中）。
3. **符号重编译复核**：反例经 `SymEnv::from_concrete_env` 字面量化后 `compile_with_custom_symenv` 重编译，断言全部 asserts 化简为字面 true；无反例时用默认 Interpretation 复核存在字面 false。

各文件覆盖面：`integration_tests.rs`（2722 行）端到端语义（RBAC 作用域、glob、forbid 覆盖、action 组传递、`in` 传递性、算术溢出、and/or 短路回归、tags/unicode/转义、模型解码回归、模板拒绝、CompiledSchema 复用守卫、Bool 标签三种 UDF 解码形态）；`properties.rs`（368 行）宏驱动一阶性质验证——`assert_prop!` 把 `forall/forall_or_error/exists/exists_error |vars| expr` 编码为合成 schema+policy 的验证任务（forall→always_allows、exists→does_not_always_deny 等），约 60 条性质覆盖层级无环/传递、ipaddr 代数、datetime/duration 边界、Long 溢出与运算律、enum no-junk、集合外延性、like；`well_typed.rs` 验证"编译前必过 Typechecker"契约（validation 通过但符号编译需 typechecker 改写表达式的死分支类型案例）与 incomplete schema/非法枚举拒绝；`reset_mode.rs` 纯脚本形态测试；`term.rs` 实验 Term API（手工断言 + `check_unsat_raw`、自定义 SymEnv）；`decimal.rs / ipaddr.rs / datetime.rs` 扩展类型编码边界与 decoder 类型注解路径；`cedar_examples.rs` 用 `include_str!` 内嵌 8 个真实示例（document_cloud、github_example 等），对 schema 每个 RequestEnv 做全组合冒烟检查（不预设期望答案，验证双路径一致 + 反例可回放）；`cvc5_tee.py`（257 行）调试包装器，tee 求解器 stdin/stdout/stderr 并提供 `--z3` 兼容通道。

## 2. cedar-owl 全栈工程与算法解构

### 2.1 仓库拓扑与全栈技术选型（实际形态）

`cedar-owl` 是单 crate Rust 工程（`Cargo.toml`：`[lib] name = "cedar_owl"` + `[[bin]] name = "cedar-owl"`，`edition = "2024"`，要求 Rust >= 1.85）。仓库包含 CLI 与可复用 Rust Library 两种交付形态。仓库不含 Web 后端、API Server、前端 UI、MCP Server 或 workspace 子 crate；设计文档 `cedar_access_analyzer_design_and_research.md:141` 将 MCP Server / Python 绑定列为可选扩展，`docs/product_decisions.md` 记录最终产品收敛为 CLI + Library。任务书中假设的"Web 后端框架/路由接口、前端 UI 框架/页面组件"在该仓库中不存在，本报告按实际代码拆解。

完整目录拓扑：

```
cedar-owl/
├── Cargo.toml / Cargo.lock          # 单 crate；clap 4(derive)、serde/serde_json、thiserror 2、tokio 1(rt-multi-thread,macros,process,io-util)
├── README.md                        # 四层架构、CLI 契约、配置契约
├── cedar_access_analyzer_design_and_research.md   # 生态调研 + SA 算法规范 + 架构设计
├── docs/
│   ├── phase1_symcc_api_probe.md    # symcc 0.9.1 公开 API 与 cvc5 超时语义实测
│   ├── boolean_lattice_options_explained.md       # Option A/B 布尔格建模取舍
│   └── product_decisions.md         # 产品边界、命令收敛、ADR-1..5
├── src/
│   ├── lib.rs      (18 行)          # 模块声明 + 对外重导出
│   ├── main.rs     (33 行)          # #[tokio::main]，clap 解析 → cli::execute → ExitCode
│   ├── cli.rs      (353 行)         # Cli/Command/Args 定义、输入硬化、执行编排
│   ├── model.rs    (562 行)         # 配置、错误、全部报告/ Finding / Witness 结构体
│   ├── solver.rs   (418 行)         # SymEngine：cvc5 定位/启动、symcc 封装、反例重放
│   ├── sa.rs       (2298 行)        # 谓词格构造器 + AccessSummary BFS + ceiling 导出
│   ├── checks.rs   (374 行)         # CheckNoNewAccess / CheckAccessNotGranted 编排
│   └── validate.rs (616 行)         # ValidatePolicy 七类检查编排
└── tests/
    ├── phase1_foundation.rs (869 行) / phase2_sa_soundness.rs (686 行) / phase3_iam_capabilities.rs (1074 行)
    └── fixtures/{cav2020_fig1, zelkova_s3_exam, dag_multi_group, cidr_hierarchy, lint_defects}/
        # 每组：*.cedarschema + *.cedar + expected.json
```

四层架构（`README.md:14-72`、`docs/product_decisions.md:31-95`）：

| 层 | 组件 | 职责 |
| :--- | :--- | :--- |
| 1 产品能力层 | `src/cli.rs` 四个子命令 | findings / check-no-new-access / check-access-not-granted / validate-policy，1:1 对标 IAM Access Analyzer 四项静态能力 |
| 2 算法与编排层（自研） | `src/sa.rs`、`src/checks.rs`、`src/validate.rs` | 谓词格构造、SA 主循环、跨 RequestEnv 编排、反例核验 |
| 3 官方原语层 | `cedar-policy 4.15.0`（解析/Strict 校验/Authorizer 回放）、`cedar-policy-core 4.15.0`（core AST）、`cedar-policy-symcc 0.9.1`（符号编译，封装于 `src/solver.rs`） | 授权语义与 SMT 编码全部复用 Lean 形式化验证组件 |
| 4 求解器层 | 本地 cvc5 >= 1.0.5（实测 1.4.2） | `--tlimit-per` 单查询限时 |

产品明确排除 IAM Access Analyzer 第 5 项能力（基于审计日志的 Policy Generation），输入收敛为「PolicySet + Schema + 可选 JSON 配置」（`docs/product_decisions.md:11`）。

### 2.2 CLI 命令设计（src/cli.rs）

核心类型与签名：

```rust
// src/cli.rs:18-22
pub const EXIT_OK: i32 = 0;        // 检查通过
pub const EXIT_FINDING: i32 = 1;   // 检出风险/权限扩大/缺陷
pub const EXIT_ERROR: i32 = 2;     // 参数/IO/schema/求解器错误

// src/cli.rs:36-51
pub struct Cli { pub schema: Option<PathBuf>, pub config: Option<PathBuf>,
                 pub format: OutputFormat /* Text|Json, 默认 Text */, pub command: Command }

// src/cli.rs:54-63
pub enum Command { Findings(FindingsArgs), CheckNoNewAccess(CheckNoNewAccessArgs),
                   CheckAccessNotGranted(CheckAccessNotGrantedArgs), ValidatePolicy(ValidatePolicyArgs) }

// src/cli.rs:155 输入硬化：把 --when 表达式合成单条 permit 掩码，拒绝多策略注入/模板/非 permit
pub fn build_mask_from_when(expr: &str, action: Option<&str>) -> Result<PolicySet>

// src/cli.rs:185 执行入口
pub async fn execute(cli: Cli) -> Result<(i32, String)>
```

参数契约：`FindingsArgs { policy, export_ceiling }`；`CheckNoNewAccessArgs { existing, new }`（`--existing` 同一入口兼容历史基线与导出红线）；`CheckAccessNotGrantedArgs { policy, target: AccessTarget, action }`，其中 `AccessTarget` 用 `#[group(required = true, multiple = false)]` 强制 `--access <FILE>` 与 `--when <EXPR>` 互斥二选一（`src/cli.rs:88-97`），`--action` 与 `--access` 互斥（`conflicts_with`）。

`execute` 的编排顺序（`src/cli.rs:185-353`）：加载 Schema → 校验 `request_envs()` 非空 → 加载配置（`deny_unknown_fields`）→ 逐输入 `load_policy_set`（拒绝未链接模板）+ `validate_strict` → 构造 `PreparedCommand` → `SymEngine::new` 启动 cvc5 → 分派到 `sa::summarize` / `checks::*` / `validate::validate_policy` → `engine.close()` 收尾。`validate-policy` 的 Strict 校验失败在启动 cvc5 之前短路返回（`src/cli.rs:264-271`）。所有报告类型同时实现 `Serialize` 与 `Display`，`format_report`（`src/cli.rs:144`）按 `--format` 输出 JSON 或文本。

命令收敛决策（`docs/product_decisions.md:15-27`）：早期设计的 `summarize/diff/check-ceiling/check-disjoint/lint/probe` 六命令归并为四项——`diff` 与 `check-ceiling` 底层同为 `check_implies(P_new, P_baseline)`，归入 `check-no-new-access`；`probe` 底层同为 `check_disjoint`，归入 `check-access-not-granted --when`。

### 2.3 符号引擎封装 SymEngine（src/solver.rs）

```rust
// src/solver.rs:102-105
pub struct SymEngine { compiled_schema: CompiledSchema, compiler: CedarSymCompiler<LocalSolver> }

// src/solver.rs:109 每会话编译一次 Schema、启动一个长驻 cvc5 子进程
pub fn SymEngine::new(schema: &Schema, config: &AnalyzerConfig) -> Result<Self>
// src/solver.rs:132/140 按 RequestEnv 预编译
pub fn compile_pset(&self, pset: &PolicySet, env: &RequestEnv) -> Result<CompiledPolicySet>
pub fn compile_policy(&self, policy: &Policy, env: &RequestEnv) -> Result<CompiledPolicy>
// src/solver.rs:146/152 底层断言查询
pub async fn check_unsat(&mut self, asserts: &WellFormedAsserts<'_>) -> Result<bool>
pub async fn check_unsat_with_extra_asserts(&mut self, base: &WellFormedAsserts<'_>, extra: &[Term]) -> Result<bool>
// src/solver.rs:280 显式 kill 子进程
pub async fn close(&mut self) -> Result<()>
```

`check_unsat_with_extra_asserts` 把 `base.asserts().as_ref().clone()` 得到的 `Vec<Term>` 追加自定义项后走 `compiler.check_unsat_raw(Arc::new(terms), base.symenv())`（`src/solver.rs:160-165`），这是 symcc 0.9.1 公开的自定义断言扩展点。其余方法逐一转发 symcc 的 `_opt` 校验 API：`check_implies_opt`、`check_implies_with_counterexample_opt`、`check_equivalent_opt`、`check_disjoint_opt`、`check_disjoint_with_counterexample_opt`、`check_always_allows_opt`、`check_always_denies_opt`、`check_always_denies_with_counterexample_opt`、`check_never_errors_with_counterexample_opt`、`check_never_matches_opt`、`check_never_matches_with_counterexample_opt`、`check_matches_disjoint_opt`、`check_matches_disjoint_with_counterexample_opt`（`src/solver.rs:170-277`）。

cvc5 定位与启动（ADR-3，`docs/product_decisions.md:151`）：

```rust
// src/solver.rs:31 纯函数路径解析，便于测试
pub fn resolve_cvc5_path_with(configured: Option<&Path>, env_cvc5: Option<&OsStr>,
                              env_path: Option<&OsStr>, fallback: &Path) -> Result<PathBuf>
// src/solver.rs:79 四级优先：config.cvc5_path → 环境变量 CVC5(非空) → PATH → /opt/homebrew/bin/cvc5
pub fn resolve_cvc5_path(configured: Option<&Path>) -> Result<PathBuf>
// src/solver.rs:90-99
fn spawn_local_solver(config: &AnalyzerConfig) -> Result<LocalSolver> {
    // Command::new(path).kill_on_drop(true).args(["--lang", "smt", "--tlimit-per={solver_timeout_ms}"])
    // LocalSolver::from_command(&mut cmd)
}
```

选 `--tlimit-per` 的依据（`docs/phase1_symcc_api_probe.md:59` 实测）：cvc5 默认 `--tlimit` 限制子进程累计墙钟时间，超时 SIGABRT 杀进程；`--tlimit-per` 只限单次 `(check-sat)`，超时输出 `unknown`（symcc 映射 `Error::SolverUnknown`），子进程存活可继续复用。`Error::is_solver_unknown()`（`src/model.rs:61-67`）供 SA 主循环识别超时并安全降级。

反例强制重放（ADR-5）：

```rust
// src/solver.rs:394 / 408：每个符号反例 Env 逐 (label, PolicySet, 期望 Decision) 经
// Authorizer::is_authorized(&env.request, pset, &env.entities) 重放，任一决策不符即抛
// Error::WitnessVerification{index,label,expected,actual}，杜绝未验证反例流入报告
pub fn verify_and_extract_witness(env: &Env, checks: &[(&PolicySet, Decision)]) -> Result<Witness>
pub fn verify_and_extract_witness_labeled<S: AsRef<str>>(env: &Env, checks: &[(S, &PolicySet, Decision)]) -> Result<Witness>
// src/solver.rs:304：把 Env 序列化为 Witness（principal/action/resource/context JSON、
// 实体 uid/attrs/parents 排序规范化、重放决策记录）
pub fn extract_witness_with_decisions(env: &Env, decisions: Vec<WitnessDecision>) -> Result<Witness>
```

### 2.4 分层抽象（Stratified Abstraction）实现（src/sa.rs）

#### 2.4.1 特征维度提取：LatticeBuilder

`LatticeBuilder<'a>`（`src/sa.rs:862-871`）持有 `schema: &Schema`、`vschema: &ValidatorSchema`、`env: &RequestEnv`、`single_parent_types: &[String]` 与四个收集表：

```rust
scalars:        BTreeMap<String, ScalarDimEntry>   // 路径 → {guards, constants: BTreeSet<String>}
cidrs:          BTreeMap<String, CidrDimEntry>     // 路径 → {guards, cidrs: BTreeSet<Cidr>}
single_parents: BTreeMap<String, SingleParentEntry>// "path in ParentTy" → {path_str, child_ty, parent_ty, guards, targets}
bool_atoms:     BTreeMap<String, BoolAtomEntry>    // 谓词文本 → {raw_expr, guards, needs_inner_parens, has_pos, has_neg}
```

入口 `build_env_lattice_multi(schema, env, policy_sets: &[&PolicySet], config) -> EnvLattice`（`src/sa.rs:1406`）：先用 `policy_matches_env`（`src/sa.rs:373`，联合 `action_matches_env` 与 `entity_constraint_matches_env`，含 action 后代闭包 `action_uid_in`）过滤与当前 `RequestEnv` 无关的策略，再对每条 core AST 策略调用 `visit_policy`（`src/sa.rs:1064`）。`visit_policy` 把 scope 约束（`Eq(uid)` → 标量维度、`In(uid)`/`IsIn(_, uid)` → 层级维度）与 `non_scope_constraints()` 送入 `visit_bool_expr(expr, pol)`。

`visit_bool_expr`（`src/sa.rs:1084-1235`）执行极性追踪的递归提取，`Pol { Pos, Neg }` 随 `!` 翻转、随 effect（permit=Pos / forbid=Neg）初始化：

- `And`/`Or`：先经 `eval_static_bool_in_env`（`src/sa.rs:390`）折叠当前 env 下静态确定的子式（`principal is T`、`action == A`、`action in [...]`、布尔字面量及其 `!`/`&&`/`||`/`if` 组合），再递归剩余分支。
- `If`：按 then/else 的静态值做 8 种分支化简（如 `if c then e else false ≡ c && e`，`src/sa.rs:1127-1152`），双未知时 test 以 Pos 与 Neg 双极性各访问一次。
- `Eq`：布尔字面量一侧折叠极性；`is_deterministic_path(arg)`（`src/sa.rs:873`，仅允许 principal/resource/context 出发的 GetAttr 链）且另一侧为 `extract_scalar_const`（String/Long/EntityUID/负数字面量，`src/sa.rs:885`）时记入标量维度；其余记为布尔原子。
- `isInRange(path, ip("..."), ...)`：`extract_ip_literal`（`src/sa.rs:904`）解析 CIDR 记入 CIDR 维度。
- `In`：右侧为实体字面量或全实体字面量集合时逐目标调用 `record_in_entity`（`src/sa.rs:971`）；通过单亲核验的目标进入互斥兄弟维度，否则降级为独立布尔原子。
- 其余表达式统一 `record_bool_atom_expr` → `BoolAtomEntry` 记录正/负极性出现。

每个记录函数先经 `resolve_expr_and_guards(expr, vschema, env, &mut guards) -> Option<Type>`（`src/sa.rs:567-769`）做类型推导并收集可选属性 `has` / `hasTag` 守卫；类型不合法或 env 下不可能的路径直接丢弃。`finish(config)`（`src/sa.rs:1237-1403`）把收集表物化为维度格，每条候选谓词再经 `is_strict_valid_predicate`（`src/sa.rs:573`，合成 `permit(principal is P, action == A, resource is R) when { pred };` 后跑 `ValidationMode::Strict`）作为准入防线。

#### 2.4.2 抽象格数据结构：树状 DimensionLattice

```rust
// src/sa.rs:145-158
struct LatticeNode { expr: Option<String> /* None 即 TOP */, parent: Option<usize>, children: Vec<usize> }
struct DimensionLattice { key: String, priority: DimPriority /* High=0 标量/CIDR/核验单亲, Normal=1 布尔原子 */,
                          nodes: Vec<LatticeNode> /* 节点 0 恒为 TOP */ }
// src/sa.rs:856-860
struct EnvLattice { dims: Vec<DimensionLattice>, single_parent_axioms: Vec<String>, truncated: bool }
```

三种构造器与关键方法：

- `DimensionLattice::flat(key, priority, child_exprs)`（`src/sa.rs:161`）：两层树 `TOP → {等值谓词...}`，用于标量常量与核验后的单亲目标。
- `DimensionLattice::from_cidrs(key, path_str, guards, cidrs)`（`src/sa.rs:183`）：CIDR 前缀树。`Cidr { V4{network:u32,prefix:u8}, V6{network:u128,prefix:u8} }`（`src/sa.rs:27`）经 `mask_v4/mask_v6` 归一化网络地址；每个 CIDR 的直接父节点取 `strictly_contains`（前缀更短且掩码相等，`src/sa.rs:84`）中前缀最长者，否则挂 TOP。
- 布尔原子采用 Option A 极性感知单子节点格（ADR-1，`docs/product_decisions.md:149`、`docs/boolean_lattice_options_explained.md`）：`finish` 中仅出现负极性的原子挂 `!(expr)` 子节点，否则挂正向 `expr`（`src/sa.rs:1374-1381`）。单子节点保证 `Reduce(TOP)` 扣除后剩余否定侧非空，早停有效；双子节点完备划分会使 `Reduce(TOP)` 恒空、被迫 2^n 枚举。代价是安全过近似（把个别实际被拒者圈入 Finding），Coverage 不受影响。
- `idom(node_id) -> &[usize]`（直接子节点）、`refines(child, ancestor) -> bool`（沿 parent 链上溯）、`push_reduce_conjuncts(node_id, out)`（`src/sa.rs:242`，实现 `ReducePred(φ) = φ ∧ ⋀_{c∈idom(φ)} ¬c`）。

Finding 状态是 `Vec<usize>`（每维一个节点下标），`state_refines`/`is_covered`（`src/sa.rs:261-269`）逐维判定覆盖关系。

#### 2.4.3 单亲互斥公理（Data Perimeter 前置能力）

`is_safe_single_parent_relation(vschema, child_ty, target_ty, single_parent_types) -> bool`（`src/sa.rs:302-326`，ADR-2）实施「严格无环、直连、零中间跳」判据：`C != T`、`T` 显式声明于 `single_parent_types`、`C`/`T` 均无自递归、不存在中间类型 `M` 使 `C →+ M →+ T`。理由：`ValidatorSchema` 只保留传递闭包 `descendants`，丢弃直接 `memberOfTypes` 边，含捷径旁路的多跳层级与直连不可区分，该判据是从 `&Schema` 可恢复的精确可靠条件。不满足者降级为独立布尔维度（保守不漏报）。

通过核验后 `finish` 生成两类互斥公理字符串（`src/sa.rs:1303-1354`）：同路径不同目标 `!((path in T_i) && (path in T_j))`；跨路径同 (child_ty, parent_ty) 且路径可相等时 `!((path_a == path_b) && (path_a in T_i) && (path_b in T_j))`。公理经两条途径全局生效：SA 主循环把公理并入 Reduce 掩码合取项（`src/sa.rs:1659`）；checks/validate 通过 `sa::single_parent_axioms_for_env`（`src/sa.rs:1434`）取公理后用 `attach_axioms_to_mask(mask, env, axioms)`（`src/sa.rs:1475`）向策略集追加 `forbid(principal is P, action == A, resource is R) unless { <axioms> };`（PolicyId `__cedar_owl_sp_axiom_{i}`），使四个命令对实体层级的假设一致。

#### 2.4.4 细化与剪枝主循环：summarize

```rust
// src/sa.rs:1532
pub async fn summarize(engine: &mut SymEngine, policies: &PolicySet, config: &AnalyzerConfig) -> Result<SummaryReport>
```

逐 `RequestEnv`（按 `RequestEnvSummary` 字典序排序）执行 CAV 2020 Fig. 4 BFS（`src/sa.rs:1631-1696`）：

1. 主策略集 `compile_pset` 一次，整个 BFS 复用（ADR-4）。
2. 快速全拒检查：无公理时 `check_always_denies_opt(&cp)`；有公理时把公理合成掩码后 `check_disjoint_opt(&cp, &cp_axioms)`（`src/sa.rs:1576-1582`）。全拒 → 该 env 零 Finding。
3. 零维度且非全拒 → 输出单条空谓词 Finding（无条件放行）。
4. BFS：`wkl: VecDeque<Vec<usize>>` 初始为全 TOP 状态；出队先做 `is_covered` 剪枝（被已接受 Finding 覆盖则跳过）；构造 `Reduce(σ)` 合取式（各维 `push_reduce_conjuncts` + 单亲公理），经 `build_mask_policy_set(env, &conjuncts)`（`src/sa.rs:1450`）合成轻量 permit 掩码并编译；调用 `check_disjoint_opt(&cp, &cp_reduce)` 充当 `CanAccess(p, Reduce(σ))` Oracle——返回 `false`（SAT，存在公共允许请求）则接受 σ 为精确 Finding 并早停该方向；返回 `true`（UNSAT）则对每维每个 `idom` 子节点生成细化状态，经 `visited` 去重与覆盖剪枝后入队。
5. 护栏：`queries_used >= config.max_queries`（默认 512）时当前节点直接记为 `approximate=true, note="max_queries budget reached"` 的过近似 Finding；求解超时（`is_solver_unknown`）同理记 `note="solver query timed out"`，两者均置 `truncated=true`，保持 Coverage（`src/sa.rs:1643-1653, 1684-1693`）。维度爆炸护栏在 `finish` 中：`dims.len() > max_dims`（默认 8）时按 `priority` 再按 key 排序截断（`src/sa.rs:1388-1393`）；`focus_dims` 白名单外的维度直接剔除（等效固定 ⊤）。

三大数学保证（`cedar_access_analyzer_design_and_research.md:85-92`）：Coverage（γ(p) ⊆ γ(Σ)）、Irreducibility（每条 Finding 的 Reduce 空间含真实允许请求）、Minimality（无冗余项）。单条 Finding 允许过近似（论文 §2.1），精确判定交给 `check-access-not-granted --when` 定点核实。

#### 2.4.5 红线导出与定点核实

```rust
// src/sa.rs:1773 把审定 Findings 渲染为 permit 红线策略文档（过滤 TOP 维度，逐 Finding 一条 permit），
// 输出前自 parse 校验
pub fn export_ceiling(report: &SummaryReport) -> Result<String>
// src/sa.rs:1716 --when 表达式逐 env 窄化 Strict 校验，返回全部通过的 (RequestEnv, 掩码) 对；
// action_filter 不匹配任何 env 或全部 env 校验失败时 fail-fast
pub fn validate_when_envs(schema: &Schema, when_expr: &str, action_filter: Option<&EntityUid>) -> Result<Vec<(RequestEnv, PolicySet)>>
```

工作闭环：`findings --export-ceiling ceiling.cedar` → 人工审计 → `check-no-new-access --existing ceiling.cedar --new P_new` 持续守卫（CI 门禁）。

### 2.5 跨环境守卫编排（src/checks.rs）

```rust
// src/checks.rs:13 双向蕴涵四分类，逐 env 注入单亲公理后编译 effective_existing/effective_new
pub async fn check_no_new_access(engine: &mut SymEngine, existing: &PolicySet, new: &PolicySet,
                                 config: &AnalyzerConfig) -> Result<NoNewAccessReport>
// src/checks.rs:99 --access 文件模式：access 须含至少一条 permit；逐 env 先对公理化 access 做
// check_always_denies_opt 过滤空目标 env，再 check_disjoint_with_counterexample_opt(&cp, &ca)
pub async fn check_access_not_granted_pset(engine: &mut SymEngine, policies: &PolicySet, access: &PolicySet,
                                           target_label: &str, config: &AnalyzerConfig) -> Result<AccessNotGrantedReport>
// src/checks.rs:165 --when 模式：validate_when_envs 过滤异构 env，公理并入掩码 when 合取项
pub async fn check_access_not_granted_when(engine: &mut SymEngine, policies: &PolicySet, when_expr: &str,
                                           action_filter: Option<&EntityUid>, config: &AnalyzerConfig) -> Result<AccessNotGrantedReport>
```

`check_no_new_access` 每个 env 调两次 `check_implies_with_counterexample_opt`：`(existing ⇒ new)` 失败产出 removed_access_witness（重放断言 existing=Allow, new=Deny）；`(new ⇒ existing)` 失败产出 new_access_witness（new=Allow, existing=Deny）。全局关系由 `PolicyRelationship::from_implications(existing_implies_new, new_implies_existing)`（`src/model.rs:378`）聚合：`(true,true)→Equivalent`、`(false,true)→LessPermissive`、`(true,false)→MorePermissive`、`(false,false)→Incomparable`；`has_new_access()` 对 MorePermissive 与 Incomparable 为真（`src/model.rs:388`）。

### 2.6 Findings 模型与 ValidatePolicy 检查项

#### 2.6.1 报告结构体（src/model.rs）

```rust
// src/model.rs:293 SA 正面 Finding：维度键 → 谓词文本（"TOP" 表示不限）
pub struct Finding { pub predicates: BTreeMap<String, String>, pub approximate: bool, pub note: Option<String> }
// src/model.rs:319/346
pub struct EnvSummary { pub env: RequestEnvSummary, pub dimensions: Vec<String>,
                        pub findings: Vec<Finding>, pub queries_used: usize, pub truncated: bool }
pub struct SummaryReport { pub envs: Vec<EnvSummary>, pub exported_ceiling: Option<String> }
// src/model.rs:210 环境三元组
pub struct RequestEnvSummary { pub principal: String, pub action: String, pub resource: String }
// src/model.rs:249 经 Authorizer 重放核验的具体反例
pub struct Witness { pub principal: String, pub action: String, pub resource: String,
                     pub context: serde_json::Value, pub entities: Vec<WitnessEntity>,
                     pub decisions: Vec<WitnessDecision> }
pub struct WitnessEntity { pub uid: String, pub attrs: serde_json::Value, pub parents: Vec<String> }   // :234
pub struct WitnessDecision { pub label: String, pub decision: DecisionKind /* Allow|Deny */ }          // :242
// src/model.rs:405/417 无新增访问报告
pub struct EnvNoNewAccess { pub env, pub relationship: PolicyRelationship,
    pub existing_implies_new: bool, pub new_implies_existing: bool,
    pub new_access_witness: Option<Witness>, pub removed_access_witness: Option<Witness> }
pub struct NoNewAccessReport { pub has_new_access: bool, pub relationship: PolicyRelationship, pub envs: Vec<EnvNoNewAccess> }
// src/model.rs:451/457 未授予指定访问报告
pub struct GrantedAccessViolation { pub env: RequestEnvSummary, pub witness: Witness }
pub struct AccessNotGrantedReport { pub not_granted: bool, pub target: String,
                                    pub checked_envs: Vec<RequestEnvSummary>, pub violations: Vec<GrantedAccessViolation> }
// src/model.rs:490/516/545 验证报告
pub enum ValidateFindingKind { ValidationError, RuntimeError, AlwaysDenies, AlwaysAllows,
                               ImpossibleCondition, ShadowedPermit, ForbidOverride }
pub struct ValidateFinding { pub kind: ValidateFindingKind, pub policy_id: Option<String>,
    pub env: Option<RequestEnvSummary>, pub message: String, pub witness: Option<Witness> }
pub struct ValidateReport { pub clean: bool, pub findings: Vec<ValidateFinding> }
// src/model.rs:79 分析配置（serde deny_unknown_fields）
pub struct AnalyzerConfig { pub focus_dims: Option<Vec<String>>, pub single_parent_types: Vec<String>,
    pub max_dims: usize /*8*/, pub max_queries: usize /*512*/,
    pub solver_timeout_ms: u64 /*60000*/, pub cvc5_path: Option<PathBuf> }
```

严重度与修复建议机制的实际形态：Finding/ValidateFinding 均无独立 severity 字段与 remediation 字段。风险分级由类别本身承载（`ValidateFindingKind` 七类 + `Finding.approximate` 过近似标记 + `PolicyRelationship` 四分类），修复指引由 `message` 文本与可复现 `Witness` 承载，退出码 `0/1/2` 承载 CI 门禁语义。对标 IAM Access Analyzer 时需补齐结构化 severity/remediation 字段（见第 3 章）。

Data Perimeter 的实际形态：仓库无独立 Data Perimeter 模块。等价能力由三件事组合覆盖——`findings` 暴露 `context.src_vpc`/`src_ip` 等边界维度的越界面（CAV 2020 Fig.1 的 F1 即"任意组织走 vpc-a 均可读"）、`--export-ceiling` 固化边界红线、`check-access-not-granted --when 'context.src_vpc == "vpc-b" && principal.org_id == "o-2"'` 定点核实；`zelkova_s3_exam/ceiling_vpc.cedar`（getObject 仅限 `vpc-111bbb222`）是 VPC 边界的黄金夹具。

#### 2.6.2 validate_policy 检查流水线（src/validate.rs:76）

```rust
pub fn check_strict_validation(schema: &Schema, policies: &PolicySet) -> Option<ValidateReport>   // :40 短路入口
pub async fn validate_policy(engine: &mut SymEngine, policies: &PolicySet, config: &AnalyzerConfig) -> Result<ValidateReport>
```

执行顺序与判定原语（每 env 预编译公理化全集 `cpset_full`、公理掩码 `c_ax_pset/c_ax_pol`、逐策略 `cp_policies`）：

| # | 类别 | 判定逻辑 | 反例 |
| :--- | :--- | :--- | :--- |
| 0 | ValidationError | `Validator::validate(ValidationMode::Strict)` 失败即短路，不启动求解器 | 无（结构化校验错误文本） |
| 1 | RuntimeError | 逐策略逐 env `check_never_errors_with_counterexample_opt(&CompiledPolicy)` 返回 `Some(env)`；回放单策略必须取到真实 `diagnostics().errors()`，否则抛 `Error::RuntimeErrorVerification`（`src/validate.rs:143-159`） | 有，含单策略与全集两个决策 |
| 2 | AlwaysDenies | 所有 env `check_always_denies_opt(cpset_full)` 均真 | 无 |
| 3 | AlwaysAllows | 逐非全拒 env：无公理 `check_always_allows_opt`；有公理 `check_implies_opt(c_ax_pset, cpset_full)`（公理空间内全放行） | 有（`check_always_denies_with_counterexample_opt` 取一个 Allow 见证） |
| 4 | ImpossibleCondition | 逐策略：全部 env `check_never_matches_opt`（有公理时 `check_matches_disjoint_opt(cp, c_ax_pol)`）均真 → 永不匹配 | 无 |
| 5 | ShadowedPermit | 按 PolicyId 逆序扫描 permit：从全集移除该条（及已判冗余者）后 `check_equivalent_opt(cpset_full, c_without)` 在其全部匹配 env 成立 → 净贡献为零；`removed_shadowed` 集合保证重复规则保留首条代表元（`src/validate.rs:261-353`） | 有（`check_never_matches_with_counterexample_opt` / `check_matches_disjoint_with_counterexample_opt` 取该 permit 单独 Allow 的请求，记录单策略=Allow 与全集决策） |
| 6 | ForbidOverride | 存在 forbid 时，逐存活 permit 逐匹配 env `check_implies_with_counterexample_opt(c_only, cpset_full)` 失败 → 表面授予实际被削减 | 有（单策略=Allow，全集=Deny） |

### 2.7 测试与基准集组织

单元测试内嵌于 `src/sa.rs:1814-2298`（CIDR idom 精确树、极性/if 分支、单亲自递归/多跳/旁路降级与探针对齐、异构 resource 分支剪枝、跨路径别名与可选守卫去重）、`src/checks.rs:223-374`（Zelkova 四分类全矩阵、多 env 违规收集与空目标拒绝）、`src/validate.rs:405-616`（五夹具检出、溢出 RuntimeError、被包含/重复 permit、干净集）。

集成测试三阶段（`tests/`）：

- `phase1_foundation.rs`：五组夹具加载与 Strict 零警告（`load_and_strict_validate_all_five_fixture_groups`）、JSON schema/配置/CLI 契约、`resolve_cvc5_path_priority_and_empty_env_fallback`（含 `CVC5=""` 陷阱）、Zelkova 蕴涵/ceiling 违规、CLI 二进制 help 与错误退出码、`solver_tlimit_per_survives_cumulative_queries`（累计查询超时限后进程存活）、`cav2020_fig1_mask_disjoint_and_extra_term_asserts`（自定义 Term 断言扩展点）、lint 三原语。
- `phase2_sa_soundness.rs`：CAV 2020 Fig.1 精确 3 Finding + ceiling 蕴涵健全性、DAG Option A 探针、CIDR 前缀树 9 边界 IP 探针、负极性原子与预算护栏降级；`property_based_1000_random_requests_soundness`（`tests/phase2_sa_soundness.rs:530-686`）是差分/属性测试：xorshift64* 确定性 PRNG 生成 1200 个具体请求（前 8 个强制覆盖 2^3 群组成员子集），逐样本断言 `Allow(原策略) ⇒ Allow(导出 ceiling)`（Coverage），并允许/拒绝样本各 ≥120 防空转；再对每条精确 Finding 单独导出 ceiling，断言其在样本集中覆盖 ≥1 个真实 Allow（Irreducibility 抽样）。
- `phase3_iam_capabilities.rs`：以子进程方式驱动真实 CLI 二进制（`Run` 断言退出码/JSON 反序列化/stdout 包含），覆盖端到端 IAM 工作流（findings → 红线 → 守卫）、四分类、--access/--when 双模式、七类缺陷、README 命令冒烟、单亲闭环、输入硬化（模板/空 access/零 env/未知配置字段）。

黄金夹具（`tests/fixtures/README.md`）：每组 `expected.json` 记录预期维度格、Finding 清单（含过近似点说明）、可复现语义探针（request/entities/context/expected_decision）与基线方案对比；探针实体 JSON 是测试驱动器可读格式，需辅助函数转换为 `Entities`/`Context`（ipaddr 需 `__extn` escape）。五组来源：CAV 2020 Fig.1（SA 验收）、Zelkova Fig.2/9（Diff 与 ceiling）、DAG 多组成员（单亲陷阱，Carol 过近似案例）、CIDR 层级（前缀树 + forbid 优先）、lint 五缺陷样例。

## 3. dogwood-owl 单仓全栈形态对标清单

### 3.1 cedar-owl 工程分层模板提炼

cedar-owl 的可复用模板归纳为六条：

1. **原语层零自研**：授权语义、类型校验、SMT 编码、反例具体化全部委托官方形式化验证组件（cedar-policy / cedar-policy-core / cedar-policy-symcc），版本 `=` 成对锁定；自研代码只做格构造、循环编排与报告。
2. **引擎封装单点化**：`SymEngine`（solver.rs）集中承担求解器定位/启动参数/进程回收/预编译缓存/自定义断言扩展/反例强制重放，上层模块不接触求解器细节。
3. **报告类型双协议**：每个报告结构体同时实现 `Serialize`（JSON 机读）与 `Display`（人类可读），CLI `--format` 一个开关切换；退出码 `0/1/2` 三段契约直接对接 CI。
4. **输入硬化前置**：全部解析/Strict 校验/注入检查在启动求解器子进程之前完成；`--when` 合成掩码拒绝多策略与模板；配置 `deny_unknown_fields`。
5. **反例可信度兜底**：任何符号反例必须经原生 `Authorizer` 按预期决策重放，失败即报错拒收（符号编译虽经 Lean 证明，工程层仍兜具体化缺陷）。
6. **降级保持 Soundness**：超时/预算耗尽输出 `approximate=true` 粗粒度 Finding，Coverage 永不破坏；`truncated`/`queries_used` 显式进入报告。

### 3.2 dogwood 对等全栈形态组件清单

cedar-owl 实测为 Rust Library + CLI + 测试集的单 crate 工程形态（无 API Server、无前端）。对标其全栈形态即对齐这一完整工程形态：结构化 Library API、单一二进制 CLI、三阶段测试与夹具契约。以下清单以此为边界。

**A. Rust 工程组件（对标 cedar-owl src/ 拆分）**

| 组件 | 对标来源 | 职责与关键接口 |
| :--- | :--- | :--- |
| `dogwood-core`（model） | `src/model.rs` | 配置、错误、Finding/Witness/报告结构体；新增结构化 `severity` 与 `remediation` 字段（cedar-owl 缺失项） |
| `dogwood-solver` | `src/solver.rs` | `SymEngine` 对等物：求解器四级定位、`--tlimit-per`、`kill_on_drop`、预编译缓存、`check_unsat_raw` 扩展点、反例强制重放 |
| `dogwood-sa` | `src/sa.rs` | 谓词格构造器（标量两层树/CIDR 前缀树/极性感知单子节点布尔格）、单亲公理核验与注入、BFS 主循环、预算/超时降级、ceiling 导出 |
| `dogwood-checks` | `src/checks.rs` | 双向蕴涵四分类、不相交守卫（文件与内联条件双模式）、跨 env 聚合 |
| `dogwood-validate` | `src/validate.rs` | Strict 短路 + 七类语义缺陷流水线 |
| Library API | `src/lib.rs`（模块导出） | 与 CLI 同源的公开 Rust API：`summarize`/`check_no_new_access`/`check_access_not_granted_*`/`validate_policy` 直接收发报告结构体，供程序化集成与测试复用 |
| `dogwood-cli` | `src/cli.rs` + `src/main.rs` | clap 四子命令、`0/1/2` 退出码、text/json 双格式 |

单 crate（cedar-owl 现状）或 workspace 多 crate 均可承载上表；拆分粒度属工程偏好，能力边界不变。

**B. 测试与基准（直接移植方法论）**

- 黄金夹具目录 `tests/fixtures/{cav2020_fig1, zelkova_s3_exam, dag_multi_group, cidr_hierarchy, lint_defects}` 与 `expected.json` 契约可原样复用（Schema/策略与被分析语言无关的部分需按 dogwood 语义重写）。
- 三阶段测试组织：foundation（加载/契约/求解器语义）→ soundness（精确 Finding + 1200 样本差分属性测试 + Irreducibility 抽样）→ capabilities（真实二进制 CLI 端到端 + 输入硬化）。
- 属性测试核心断言保持不变：`Allow(原策略) ⇒ Allow(导出 ceiling)`；每条精确 Finding 覆盖 ≥1 真实 Allow；Allow/Deny 样本下限防空转。

**C. 工程契约（必须继承）**

- 依赖成对锁定与升级纪律；求解器长驻会话用 `--tlimit-per`；全部反例过原生求值器重放；未知即降级、降级必标记；输入硬化先于求解器启动；报告 JSON/文本双协议与 CI 退出码。

**D. cedar-owl 已知能力边界（dogwood 需决策是否突破）**

- symcc 0.9.1 无「自定义断言 + 反例」组合公开入口（`sat_asserts_opt` 私有，`docs/phase1_symcc_api_probe.md:335`），`CanAccess` 只能布尔判定，反例需独立 `*_with_counterexample_opt` 调用。
- 未链接模板（`?principal`/`?resource`）不支持，须先实例化。
- `single_parent_types` 依赖用户显式声明 + 直连零中间跳核验，多跳单亲业务被保守降级。
- SA 逐 env 串行执行，未做按 RequestEnv 并行调度（设计文档 Phase 3 规划项）。