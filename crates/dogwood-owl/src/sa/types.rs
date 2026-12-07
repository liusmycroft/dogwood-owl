use std::collections::BTreeMap;
use std::fmt;

use cedar_policy::Policy;
use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::{CompiledPolicy, never_matches_asserts, term_factory};
use dogwood_symcc::{
    CompiledDogwoodBundle, CompiledEnvBundle, ProofScope, RequestEnvSummary, TraceWitness,
};
use serde::{Deserialize, Serialize};

use super::enhancements::{MinimalityCertificate, MinimalityMode};

fn default_true() -> bool {
    true
}

/// 顶元谓词展示标签（对齐 `cedar-owl`）。
pub const TOP_LABEL: &str = "TOP";

/// 五族分层抽象坐标分类（对应数学规范 §4.1：$\mathcal L_P \times \mathcal L_A \times \mathcal L_R \times \mathcal L_C \times \mathcal L_T$）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AxisFamily {
    Principal,
    Action,
    Resource,
    Context,
    Temporal,
}

/// 维度截断优先级（`max_dims` 裁剪时 `High` 优先保留，对齐 `cedar-owl`）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DimPriority {
    /// 标量等值、CIDR 前缀树、经核验单亲层级、整数区间树与核心时序链。
    High = 0,
    /// 极性感知单子节点布尔原子（Option A）。
    Normal = 1,
}

impl DimPriority {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::High => "high",
            Self::Normal => "normal",
        }
    }
}

/// 坐标树构造形态（兼容既有 4 种枚举并补齐 `cedar-owl` 的 CIDR/单亲/布尔原子形态）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TemporalLatticeKind {
    /// 同一聚合项与窗口（或静态整数属性）的半开整数区间树（保留隐式残余）。
    IntegerIntervalTree,
    /// 同体同域且具备蕴含证据的多级嵌套窗口包含链（乱序 Global 的 `previous`/`since` 禁止默认串链）。
    WindowChain,
    /// 极性感知单子节点时序布尔分支（Option A）。
    ShannonBranch,
    /// 静态标量等值树（含隐式 `Reduce` 残余，不含 `other` 子节点）。
    StaticTree,
    /// IPv4/IPv6 CIDR 前缀包含树（按最长严格包含前缀确定唯一直接父节点）。
    CidrTree,
    /// 经严格无环直连零中间跳核验的单亲实体层级树。
    SingleParentTree,
    /// 任意静态 Cedar 布尔原子的极性感知单子节点树（Option A）。
    BooleanAtom,
}

impl TemporalLatticeKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::IntegerIntervalTree => "interval",
            Self::WindowChain => "window_chain",
            Self::ShannonBranch => "temporal_boolean",
            Self::StaticTree => "scalar",
            Self::CidrTree => "cidr",
            Self::SingleParentTree => "single_parent",
            Self::BooleanAtom => "boolean",
        }
    }
}

/// 格节点的预编译符号项缓存（落实 M-2：禁止在 BFS 查询循环中重新解析或类型检查合成掩码 `PolicySet`）。
#[derive(Debug, Clone)]
pub struct CompiledPredicateTerm {
    pub node_id: usize,
    pub cedar_or_temporal_term: Term,
    /// 编译该节点谓词时由 `cedar-policy-symcc` 产生的额外实体层级足迹（无环/传递）约束。
    pub extra_enforce_terms: Vec<Term>,
}

impl CompiledPredicateTerm {
    pub fn new(node_id: usize, term: Term) -> Self {
        Self {
            node_id,
            cedar_or_temporal_term: term,
            extra_enforce_terms: Vec::new(),
        }
    }

    pub fn with_enforce(node_id: usize, term: Term, extra_enforce_terms: Vec<Term>) -> Self {
        Self {
            node_id,
            cedar_or_temporal_term: term,
            extra_enforce_terms,
        }
    }
}

/// 单个维度树节点（下标 0 恒为 `TOP`）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LatticeNode {
    pub id: usize,
    /// 紧凑人类可读标签（兼容既有报告与测试契约）。
    pub label: String,
    /// 严格校验通过的完整 Cedar 布尔表达式（`TOP` 或纯时序节点为 `None`），供 `export_ceiling` 与 trace 使用。
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cedar_expr: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parent: Option<usize>,
    pub children: Vec<usize>,
}

/// 单轴有限有根树（严格树序：兄弟两两互斥、子节点包含于父节点、节点 0 恒为 `TOP`）。
#[derive(Debug, Clone)]
pub struct TemporalLattice {
    pub key: String,
    pub family: AxisFamily,
    pub kind: TemporalLatticeKind,
    pub priority: DimPriority,
    /// 节点 0 为顶元 `TOP`，`children` 为 `idom(node)` 直接下层子节点。
    pub nodes: Vec<LatticeNode>,
    /// 与 `nodes` 索引对应的预编译 `Term` 缓存（`None` 表示 `TOP` 恒真）。
    pub compiled_terms: Vec<Option<CompiledPredicateTerm>>,
}

impl TemporalLattice {
    /// 返回直接下层子节点集合 `idom(node_id)`。
    pub fn idom(&self, node_id: usize) -> &[usize] {
        self.nodes
            .get(node_id)
            .map(|n| n.children.as_slice())
            .unwrap_or(&[])
    }

    /// 返回 `child <= ancestor` 是否在该维度树序中成立。
    pub fn refines(&self, mut child: usize, ancestor: usize) -> bool {
        if ancestor == 0 || child == ancestor {
            return true;
        }
        for _ in 0..self.nodes.len() {
            let Some(parent) = self.nodes.get(child).and_then(|n| n.parent) else {
                return false;
            };
            if parent == ancestor {
                return true;
            }
            child = parent;
        }
        false
    }

    /// 构造 CAV 2020 `ReducePred(phi) = phi && /\_{c in idom(phi)} !c` 的预编译符号 `Term`。
    pub fn reduce_pred_term(&self, node_id: usize) -> Term {
        let mut acc = self
            .compiled_terms
            .get(node_id)
            .and_then(Option::as_ref)
            .map(|c| c.cedar_or_temporal_term.clone())
            .unwrap_or_else(|| Term::from(true));
        for &child_id in self.idom(node_id) {
            if let Some(child) = self.compiled_terms.get(child_id).and_then(Option::as_ref) {
                acc =
                    term_factory::and(acc, term_factory::not(child.cedar_or_temporal_term.clone()));
            }
        }
        acc
    }

    /// 收集 `ReducePred(node_id)` 涉及的节点与直接子节点的额外 `enforce` 层级约束。
    pub fn collect_reduce_enforce_terms(&self, node_id: usize, out: &mut Vec<Term>) {
        if let Some(cur) = self.compiled_terms.get(node_id).and_then(Option::as_ref) {
            out.extend(cur.extra_enforce_terms.iter().cloned());
        }
        for &child_id in self.idom(node_id) {
            if let Some(child) = self.compiled_terms.get(child_id).and_then(Option::as_ref) {
                out.extend(child.extra_enforce_terms.iter().cloned());
            }
        }
    }

    /// 收集 `node_id` 自身的额外 `enforce` 层级约束。
    pub fn collect_node_enforce_terms(&self, node_id: usize, out: &mut Vec<Term>) {
        if let Some(cur) = self.compiled_terms.get(node_id).and_then(Option::as_ref) {
            out.extend(cur.extra_enforce_terms.iter().cloned());
        }
    }

    /// 渲染 `ReducePred(node_id)` 的可读合取项列表（供 `SaTraceReport` 使用）。
    pub fn push_reduce_exprs(&self, node_id: usize, out: &mut Vec<String>) {
        if node_id != 0 {
            let text = self.nodes[node_id]
                .cedar_expr
                .as_deref()
                .unwrap_or(self.nodes[node_id].label.as_str());
            out.push(text.to_string());
        }
        for &child_id in self.idom(node_id) {
            let text = self.nodes[child_id]
                .cedar_expr
                .as_deref()
                .unwrap_or(self.nodes[child_id].label.as_str());
            out.push(format!("!({text})"));
        }
    }

    /// 导出该维度的 trace 结构。
    pub fn to_trace(&self) -> DimensionTrace {
        let nodes = self
            .nodes
            .iter()
            .enumerate()
            .map(|(id, node)| {
                let mut parts = Vec::new();
                self.push_reduce_exprs(id, &mut parts);
                let reduce_expr = if parts.is_empty() {
                    "true".to_string()
                } else {
                    parts
                        .into_iter()
                        .map(|p| format!("({p})"))
                        .collect::<Vec<_>>()
                        .join(" && ")
                };
                let label = if id == 0 {
                    TOP_LABEL.to_string()
                } else {
                    node.cedar_expr
                        .clone()
                        .unwrap_or_else(|| node.label.clone())
                };
                LatticeNodeTrace {
                    id,
                    label,
                    short_label: node.label.clone(),
                    reduce_expr,
                    parent_id: node.parent,
                    children_ids: node.children.clone(),
                }
            })
            .collect();
        DimensionTrace {
            key: self.key.clone(),
            family: self.family,
            kind: self.kind.as_str().to_string(),
            priority: self.priority.as_str().to_string(),
            nodes,
        }
    }
}

/// 单环境格提取结果（含核验通过的单亲互斥公理与维度截断标记）。
#[derive(Debug, Clone)]
pub struct EnvLatticeBundle {
    pub dims: Vec<TemporalLattice>,
    pub single_parent_axioms: Vec<String>,
    pub single_parent_axiom_terms: Vec<Term>,
    pub axiom_enforce_terms: Vec<Term>,
    pub dims_truncated: bool,
}

/// 三类暴露面摘要口径（对应数学规范 §4.4）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SigmaKind {
    /// $\Sigma_{\rm zero}$：静态四族 + Tier-0 零历史允许投影。
    Zero,
    /// $\Sigma_{\rm may}$：静态四族 + 存在共享历史的静态投影。
    May,
    /// $\Sigma_{\rm cond}$：完整五族条件暴露面 $(c_S \mid c_T)$。
    Cond,
}

impl fmt::Display for SigmaKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Zero => f.write_str("Sigma_zero"),
            Self::May => f.write_str("Sigma_may"),
            Self::Cond => f.write_str("Sigma_cond"),
        }
    }
}

/// 摘要立方体的可信标签（对应数学规范 §4.2–4.3 与决策 2A）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CubeStatus {
    /// 已取得残余 $\mathsf R_c \cap T$ 的原生重放见证，确认不可约。
    VerifiedIrreducible,
    /// 有界下界未能证真或上下界间隙下保守保留的覆盖立方体。
    May,
    /// 达到查询预算上限或求解器超时时保留的安全过近似覆盖立方体（零漏报）。
    BudgetCappedOverApprox,
}

/// 摘要中的单条访问立方体。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SummaryCube {
    /// 静态四族坐标标签 `c_S`（紧凑展示格式，兼容既有测试与 JSON 契约）。
    pub static_predicates: BTreeMap<String, String>,
    /// 与 `static_predicates`（不含 `action`）对应的严格合法 Cedar 布尔表达式，供 `export_ceiling` 无损渲染。
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub static_cedar_exprs: BTreeMap<String, String>,
    /// 时序坐标标签 `c_T`（`SigmaKind::Cond` 非空）。
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub temporal_predicates: BTreeMap<String, String>,
    pub status: CubeStatus,
    /// 是否经残余强引理或全域独占区域核验确认不可删（M2）。
    pub semantically_minimal: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witnesses: Vec<TraceWitness>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

/// 分层抽象查询预算与格配置。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AccessSummaryBudget {
    pub max_dims: usize,
    pub max_queries: usize,
    /// 可选维度白名单；设置后仅保留命中的维度键，其余固定为 `TOP`（对齐 `cedar-owl`）。
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub focus_dims: Option<Vec<String>>,
    /// 声明为单亲层级的实体类型全名（经 1-hop 无环零中间跳核验后生成互斥兄弟树与公理，对齐 `cedar-owl`）。
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub single_parent_types: Vec<String>,
    /// M2 语义极小化剪枝域（默认 `MinimalityMode::Domain`，对应 CAV 2020 §3.2 与 `math-model.md` §4.3）。
    #[serde(default)]
    pub minimality_mode: MinimalityMode,
    /// 启用基于不可满足核（unsat core）的多轴定向 `Refine`（默认 `true`）。
    #[serde(default = "default_true")]
    pub enable_core_guided_refine: bool,
    /// 启用 `Sigma_cond -> Sigma_may` 零查询静态投影（默认 `true`）。
    #[serde(default = "default_true")]
    pub enable_zero_query_may_projection: bool,
}

impl Default for AccessSummaryBudget {
    fn default() -> Self {
        Self {
            max_dims: 8,
            max_queries: 512,
            focus_dims: None,
            single_parent_types: Vec::new(),
            minimality_mode: MinimalityMode::Domain,
            enable_core_guided_refine: true,
            enable_zero_query_may_projection: true,
        }
    }
}

/// 单个 `RequestEnv` 与摘要口径的完整暴露面报告。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AccessSummaryResult {
    pub env: RequestEnvSummary,
    pub sigma_kind: SigmaKind,
    pub dimensions: Vec<String>,
    pub cubes: Vec<SummaryCube>,
    pub queries_used: usize,
    pub truncated: bool,
    /// 仅在所有保留立方体均通过全域独占点核验（M2）且未截断时为 `true`。
    pub global_minimality_certified: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    /// 本环境生效的单亲互斥公理（空时省略序列化以保持向后兼容）。
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub single_parent_axioms: Vec<String>,
    /// 策略中对 Schema 必填实体属性执行 `has` 存在性检查的表达式摘要（非空时，
    /// `TypedImageDomain` 下的 UNSAT 剪枝不保证覆盖缺失或裸作用域实体存储如 `Entities::empty()`）。
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub required_entity_attr_has_tests: Vec<String>,
    /// M2 极小化分离证书（区分删减保持性质与保留立方体不可约性）。
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub minimality_cert: Option<MinimalityCertificate>,
}

impl fmt::Display for AccessSummaryResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} @ {} (dims={}, cubes={}, queries={}, minimal={}",
            self.sigma_kind,
            self.env,
            self.dimensions.len(),
            self.cubes.len(),
            self.queries_used,
            self.global_minimality_certified,
        )?;
        if !self.single_parent_axioms.is_empty() {
            write!(
                f,
                ", single_parent_axioms={}",
                self.single_parent_axioms.len()
            )?;
        }
        if let Some(cert) = &self.minimality_cert {
            write!(
                f,
                ", minimality_cert=mode:{:?}/del:{:?}/irred:{:?}/domain_irred:{}",
                cert.mode, cert.deletion_guarantee, cert.irredundancy, cert.also_domain_irredundant,
            )?;
        }
        if self.truncated {
            f.write_str(", truncated")?;
        }
        writeln!(f, ")")?;
        for (idx, cube) in self.cubes.iter().enumerate() {
            writeln!(
                f,
                "  C{}: static={:?} temporal={:?} ({:?})",
                idx + 1,
                cube.static_predicates,
                cube.temporal_predicates,
                cube.status
            )?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// SA BFS 过程 Trace 数据结构（对齐 `cedar-owl`）
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LatticeNodeTrace {
    pub id: usize,
    pub label: String,
    pub short_label: String,
    pub reduce_expr: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parent_id: Option<usize>,
    pub children_ids: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DimensionTrace {
    pub key: String,
    pub family: AxisFamily,
    pub kind: String,
    pub priority: String,
    pub nodes: Vec<LatticeNodeTrace>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BfsStepTrace {
    pub step: usize,
    pub kind: String,
    pub state: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reduce_expr: Option<String>,
    pub outcome: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub enqueued_children: Vec<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pruned_children: Vec<BTreeMap<String, String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvTrace {
    pub env: RequestEnvSummary,
    pub sigma_kind: SigmaKind,
    pub dimensions: Vec<DimensionTrace>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub single_parent_axioms: Vec<String>,
    pub total_state_space: u128,
    pub steps: Vec<BfsStepTrace>,
    pub cubes: Vec<SummaryCube>,
    pub queries_used: usize,
    pub truncated: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SaTraceReport {
    pub envs: Vec<EnvTrace>,
}

/// 复用 `CompiledDogwoodBundle` 已缓存的 `SymEnv`，将任意单条 Cedar 布尔表达式预编译为
/// `(match_term, extra_enforce_terms)`。
///
/// 仅在格构造期调用，BFS 循环全程直接组合 `Term`，避免每步重解析与重建 `SymEntities`。
pub(crate) fn compile_cedar_predicate_term(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    cedar_expr: &str,
) -> Option<(Term, Vec<Term>)> {
    let env = env_bundle.env();
    let p_ty = env.principal();
    let a_uid = env.action();
    let r_ty = env.resource();
    let policy_src = format!(
        "permit(principal is {p_ty}, action == {a_uid}, resource is {r_ty}) when {{ {cedar_expr} }};"
    );
    let policy = Policy::parse(None, &policy_src).ok()?;
    let cp = CompiledPolicy::compile_with_custom_symenv(
        &policy,
        env,
        bundle.augmented_schema(),
        env_bundle.symenv().clone(),
    )
    .ok()?;
    let asserts = never_matches_asserts(&cp);
    let slice = asserts.asserts().as_slice();
    if slice.len() == 1 && slice[0] == Term::from(false) {
        return Some((Term::from(false), Vec::new()));
    }
    let (match_term, enforce_prefix) = slice.split_last()?;
    Some((match_term.clone(), enforce_prefix.to_vec()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_node(
        id: usize,
        label: &str,
        parent: Option<usize>,
        children: Vec<usize>,
    ) -> LatticeNode {
        LatticeNode {
            id,
            label: label.to_string(),
            cedar_expr: None,
            parent,
            children,
        }
    }

    fn test_lattice(nodes: Vec<LatticeNode>) -> TemporalLattice {
        let count = nodes.len();
        TemporalLattice {
            key: "test".to_string(),
            family: AxisFamily::Context,
            kind: TemporalLatticeKind::StaticTree,
            priority: DimPriority::High,
            nodes,
            compiled_terms: vec![None; count],
        }
    }

    #[test]
    fn cyclic_lattice_refines_terminates_and_returns_false() {
        let two_node_cycle = test_lattice(vec![
            test_node(0, TOP_LABEL, Some(1), vec![1]),
            test_node(1, "n1", Some(0), vec![0]),
        ]);
        assert!(!two_node_cycle.refines(1, 2));
        assert!(!two_node_cycle.refines(0, 2));
        assert!(two_node_cycle.refines(0, 1));
        assert!(two_node_cycle.refines(1, 0));

        let detached_cycle = test_lattice(vec![
            test_node(0, TOP_LABEL, None, vec![3]),
            test_node(1, "a", Some(2), vec![2]),
            test_node(2, "b", Some(1), vec![1]),
            test_node(3, "c", Some(0), vec![]),
        ]);
        assert!(!detached_cycle.refines(1, 3));
        assert!(!detached_cycle.refines(2, 3));
        assert!(detached_cycle.refines(1, 2));
        assert!(detached_cycle.refines(3, 0));

        let self_loop = test_lattice(vec![
            test_node(0, TOP_LABEL, None, vec![1]),
            test_node(1, "self", Some(1), vec![1]),
        ]);
        assert!(!self_loop.refines(1, 2));
    }
}
