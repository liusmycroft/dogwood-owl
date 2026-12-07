use std::collections::BTreeSet;
use std::net::{Ipv4Addr, Ipv6Addr};

use cedar_policy_core::ast::{Expr, ExprKind, Literal};
use cedar_policy_symcc::term::Term;
use dogwood_symcc::{CompiledDogwoodBundle, CompiledEnvBundle};

use super::static_lattice::wrap_with_guards;
use super::types::{
    AxisFamily, CompiledPredicateTerm, DimPriority, LatticeNode, TOP_LABEL, TemporalLattice,
    TemporalLatticeKind, compile_cedar_predicate_term,
};

/// 归一化后的 IPv4 / IPv6 CIDR 前缀（对齐 `cedar-owl`）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Cidr {
    V4 { network: u32, prefix: u8 },
    V6 { network: u128, prefix: u8 },
}

fn mask_v4(bits: u32, prefix: u8) -> u32 {
    if prefix == 0 {
        0
    } else {
        bits & (u32::MAX << (32 - prefix))
    }
}

fn mask_v6(bits: u128, prefix: u8) -> u128 {
    if prefix == 0 {
        0
    } else {
        bits & (u128::MAX << (128 - prefix))
    }
}

fn parse_prefix(raw: &str, max_prefix: u8) -> Option<u8> {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    raw.parse::<u8>().ok().filter(|&n| n <= max_prefix)
}

impl Cidr {
    pub(crate) fn parse(raw: &str) -> Option<Self> {
        let (addr_part, prefix_part) = match raw.split_once('/') {
            Some((a, p)) => (a, Some(p)),
            None => (raw, None),
        };
        if let Ok(ip) = addr_part.parse::<Ipv4Addr>() {
            let prefix = match prefix_part {
                Some(p) => parse_prefix(p, 32)?,
                None => 32,
            };
            return Some(Self::V4 {
                network: mask_v4(u32::from(ip), prefix),
                prefix,
            });
        }
        if let Ok(ip) = addr_part.parse::<Ipv6Addr>() {
            let prefix = match prefix_part {
                Some(p) => parse_prefix(p, 128)?,
                None => 128,
            };
            return Some(Self::V6 {
                network: mask_v6(u128::from(ip), prefix),
                prefix,
            });
        }
        None
    }

    pub(crate) fn prefix_len(self) -> u8 {
        match self {
            Self::V4 { prefix, .. } | Self::V6 { prefix, .. } => prefix,
        }
    }

    /// 当且仅当 `other` 严格包含于 `self`（`other ⊂ self`）时返回 `true`。
    pub(crate) fn strictly_contains(self, other: Self) -> bool {
        match (self, other) {
            (
                Self::V4 {
                    network: n1,
                    prefix: p1,
                },
                Self::V4 {
                    network: n2,
                    prefix: p2,
                },
            ) => p1 < p2 && mask_v4(n2, p1) == n1,
            (
                Self::V6 {
                    network: n1,
                    prefix: p1,
                },
                Self::V6 {
                    network: n2,
                    prefix: p2,
                },
            ) => p1 < p2 && mask_v6(n2, p1) == n1,
            _ => false,
        }
    }

    pub(crate) fn to_cedar_arg(self) -> String {
        match self {
            Self::V4 { network, prefix } => {
                let ip = Ipv4Addr::from(network);
                if prefix == 32 {
                    ip.to_string()
                } else {
                    format!("{ip}/{prefix}")
                }
            }
            Self::V6 { network, prefix } => {
                let [s0, s1, s2, s3, s4, s5, s6, s7] = Ipv6Addr::from(network).segments();
                if prefix == 128 {
                    format!("{s0:x}:{s1:x}:{s2:x}:{s3:x}:{s4:x}:{s5:x}:{s6:x}:{s7:x}")
                } else {
                    format!("{s0:x}:{s1:x}:{s2:x}:{s3:x}:{s4:x}:{s5:x}:{s6:x}:{s7:x}/{prefix}")
                }
            }
        }
    }
}

/// 识别 `ip("...")` 扩展构造器并解析为归一化 `Cidr`。
pub(crate) fn extract_ip_literal(expr: &Expr) -> Option<Cidr> {
    if let ExprKind::ExtensionFunctionApp { fn_name, args } = expr.expr_kind()
        && fn_name.to_string() == "ip"
        && args.len() == 1
        && let ExprKind::Lit(Literal::String(s)) = args[0].expr_kind()
    {
        return Cidr::parse(s);
    }
    None
}

struct CompiledCidrNode {
    cidr: Cidr,
    label: String,
    cedar_expr: String,
    term: Term,
    extra_enforce: Vec<Term>,
}

/// 构造多级嵌套 CIDR 前缀包含树：节点 0 为 `TOP`，每个可编译 CIDR 的唯一直接父节点为
/// 严格包含它且 `prefix_len` 最大者，否则挂接至 `0`。
pub(crate) fn build_cidr_lattice(
    key: String,
    family: AxisFamily,
    path_str: &str,
    guards: &[String],
    cidrs: &[Cidr],
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> Option<TemporalLattice> {
    let unique_cidrs: BTreeSet<Cidr> = cidrs.iter().copied().collect();
    let mut compiled = Vec::with_capacity(unique_cidrs.len());
    for cidr in unique_cidrs {
        let arg = cidr.to_cedar_arg();
        let label = format!("isInRange(ip(\"{arg}\"))");
        let raw = format!("{path_str}.{label}");
        let cedar_expr = wrap_with_guards(&raw, guards, false);
        if let Some((term, extra_enforce)) =
            compile_cedar_predicate_term(bundle, env_bundle, &cedar_expr)
        {
            compiled.push(CompiledCidrNode {
                cidr,
                label,
                cedar_expr,
                term,
                extra_enforce,
            });
        }
    }
    if compiled.is_empty() {
        return None;
    }

    let kept_cidrs: Vec<Cidr> = compiled.iter().map(|entry| entry.cidr).collect();
    let mut nodes = Vec::with_capacity(compiled.len() + 1);
    let mut compiled_terms = Vec::with_capacity(compiled.len() + 1);
    nodes.push(LatticeNode {
        id: 0,
        label: TOP_LABEL.to_string(),
        cedar_expr: None,
        parent: None,
        children: Vec::new(),
    });
    compiled_terms.push(None);

    for (idx, entry) in compiled.into_iter().enumerate() {
        let id = idx + 1;
        nodes.push(LatticeNode {
            id,
            label: entry.label,
            cedar_expr: Some(entry.cedar_expr),
            parent: Some(0),
            children: Vec::new(),
        });
        compiled_terms.push(Some(CompiledPredicateTerm::with_enforce(
            id,
            entry.term,
            entry.extra_enforce,
        )));
    }

    for (idx, &cidr) in kept_cidrs.iter().enumerate() {
        let node_id = idx + 1;
        let parent_id = kept_cidrs
            .iter()
            .enumerate()
            .filter(|&(_, &cand)| cand.strictly_contains(cidr))
            .max_by_key(|&(_, &cand)| cand.prefix_len())
            .map_or(0, |(j, _)| j + 1);
        nodes[node_id].parent = Some(parent_id);
        nodes[parent_id].children.push(node_id);
    }

    Some(TemporalLattice {
        key,
        family,
        kind: TemporalLatticeKind::CidrTree,
        priority: DimPriority::High,
        nodes,
        compiled_terms,
    })
}
