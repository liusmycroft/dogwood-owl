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
    EnvComparisonOutcome, GreenlightVerdict, PerimeterDimension, PerimeterReport,
    PerimeterViolation, Severity, ValidateReport, comparison_greenlight_verdicts,
    format_comparison_text, outcome_greenlight_verdict,
};
pub use sa::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, BfsStepTrace, CeilingExportOptions,
    CompiledPredicateTerm, CubeStatus, DimPriority, DimensionTrace, DualOracle, EnvLatticeBundle,
    EnvTrace, LatticeNode, LatticeNodeTrace, MinimalityCertificate, MinimalityDeletionGuarantee,
    MinimalityIrredundancyCert, MinimalityMode, ProjectionReport, RefineDecision, SaTraceReport,
    SigmaKind, SummaryCube, TOP_LABEL, TemporalLattice, TemporalLatticeKind,
    ancestor_lift_candidates, build_dim_exclusion_assumptions, compute_deepest_coords,
    compute_dual_mode_cube_exclusivity_term, deepest_node_in_dim, export_ceiling,
    export_ceiling_with_options, export_ceiling_with_schema, export_static_projection_ceiling,
    export_static_projection_ceiling_with_schema, m1_keep_maximal_antichain,
    m2_serial_prune_redundant, m2_serial_prune_with_bundle, m2_serial_prune_with_mode,
    project_cond_to_may, select_refine_dims_from_core, summarize_access,
    summarize_access_with_trace, summarize_all_tiers, summarize_all_tiers_with_trace,
};
