//! `dogwood-owl`：Dogwood 时序策略的五维分层抽象、四维数据周界验证与静态缺陷诊断工具库。

pub mod cli;
pub mod perimeter;
pub mod report;
pub mod sa;

pub use dogwood_symcc;

pub use perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, QuotaRuleConfig,
    ResourcePerimeter, StaticExemptionDecl, check_cross_partition_state_bleed,
    check_data_perimeter, check_response_based_rate_limit_race, check_shadowed_forbid,
    check_temporal_guard_degeneracy, check_unconditional_permit_bypass, run_static_defect_checks,
};
pub use report::{
    AnalyzeReport, ComparisonKind, ComparisonReport, DefectFinding, DefectKind,
    EnvComparisonOutcome, PerimeterDimension, PerimeterReport, PerimeterViolation, Severity,
    ValidateReport,
};
pub use sa::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, CompiledPredicateTerm, CubeStatus,
    DualOracle, LatticeNode, SigmaKind, SummaryCube, TemporalLattice, TemporalLatticeKind,
    m1_keep_maximal_antichain, m2_serial_prune_redundant, summarize_access,
};
