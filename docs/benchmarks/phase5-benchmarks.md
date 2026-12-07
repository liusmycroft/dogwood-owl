# Phase 5 全分级基准与九维消融实测报告

数据来源：`docs/benchmarks/phase5-benchmarks.json`（由 `phase5_benchmarks.rs` `Instant` 真实测量自动生成）。

## 1. 运行环境

| 项目 | 实测值 |
| --- | --- |
| OS | `linux` |
| 架构 | `x86_64` |
| 内核 | `Linux 6.8.0-64-generic` |
| CPU 逻辑核数 | `16` |
| Git Commit | `7299c156011695fb1499dcacad23196cf57db485` |
| rustc | `rustc 1.98.0 (88d9e12ae 2026-08-18)` |
| cargo | `cargo 1.98.0 (797e8a9bc 2026-08-05)` |
| cvc5 | `cvc5 1.4.2 [git 282d5e0 on branch HEAD]` |
| 构建配置 | `release` |
| 单次求解超时 (ms) | `12000` |
| UTC 采样时间 | `2026-12-07T16:19:33Z` |

## 2. B1：黄金夹具 `01`..`10`（19 行策略）

| 夹具 | 策略 | 片段 | analyze 中位 (ms) | 立方体 (z/m/c) | Q | validate 中位 (ms) | 缺陷数 |
| --- | --- | --- | ---: | --- | ---: | ---: | ---: |
| `01_zero_history_cold_start` | `policies.dw` | `FlatMultiplicity` | 41.729 | 1/2/2 | 8 | 33.684 | 0 |
| `02_window_monotonicity_spurious` | `policies.dw` | `FlatMultiplicity` | 9.776 | 0/0/0 | 4 | 22.769 | 1 |
| `03_high_threshold_multiplicity` | `policies.dw` | `FlatMultiplicity` | 39.162 | 1/1/1 | 4 | 93.362 | 1 |
| `04_arrival_clock_divergence` | `policies.dw` | `SmallTraceMem0` | 24.097 | 0/1/1 | 4 | 27.684 | 0 |
| `05_host_strict_overflow_escalation` | `old_policies.dw` | `None` | 15.013 | 1/1/1 | 2 | 0.970 | 0 |
| `05_host_strict_overflow_escalation` | `new_policies.dw` | `None` | 7.158 | 1/1/1 | 1 | 0.852 | 0 |
| `06_cross_partition_state_bleed` | `policies.dw` | `FlatMultiplicity` | 24.857 | 0/1/1 | 6 | 94.466 | 1 |
| `07_agentic_data_perimeter_trifecta` | `policies.dw` | `FlatMultiplicity` | 107.747 | 3/3/4 | 15 | 127.372 | 1 |
| `08_quota_race_and_invalid_window/race` | `policies.dw` | `FlatMultiplicity` | 33.008 | 1/1/1 | 4 | 43.227 | 1 |
| `08_quota_race_and_invalid_window/invalid_negative_window` | `policies.dw` | `—` | 1.141 | compile-rejected | — | 1.053 | — |
| `09_full_operator_matrix/09a_sum_quota_guard` | `policies.dw` | `FlatMultiplicity` | 75.916 | 1/1/1 | 4 | 154.316 | 1 |
| `09_full_operator_matrix/09b_since_and_value_binder` | `policies.dw` | `None` | 8460.729 | 0/1/1 | 10 | 16241.238 | 0 |
| `09_full_operator_matrix/09c_over_budget_50k_count` | `policies.dw` | `FlatMultiplicity` | 70.190 | 0/1/1 | 8 | 74.162 | 1 |
| `09_full_operator_matrix/09d_provider_congruence_vs_rhai` | `policies_sat.dw` | `None` | 12.609 | 1/1/1 | 3 | 1.022 | 0 |
| `09_full_operator_matrix/09d_provider_congruence_vs_rhai` | `policies_rhai_blocked.dw` | `None` | 10.416 | 1/1/1 | 1 | 1.006 | 0 |
| `10_phase4_defects_and_sa/10a_unsat_and_redundant_guards` | `policies.dw` | `FlatMultiplicity` | 58.589 | 2/2/2 | 10 | 72.809 | 2 |
| `10_phase4_defects_and_sa/10b_shadowed_forbid` | `policies.dw` | `None` | 10.628 | 1/1/1 | 4 | 10.200 | 1 |
| `10_phase4_defects_and_sa/10c_declared_exemption_clean` | `policies.dw` | `FlatMultiplicity` | 47.462 | 1/1/2 | 9 | 57.229 | 1 |
| `10_phase4_defects_and_sa/10d_multi_tier_access_summary` | `policies.dw` | `FlatMultiplicity` | 130.940 | 2/4/4 | 26 | 80.077 | 0 |

## 3. B1b：扩展基准包 `11`..`18`

| 基准包 | 分类片段 / 说明 | 关键指标（中位 ms） |
| --- | --- | --- |
| `11_bapa_quorum_four_eyes` | `BapaDistinct` | sat=Counterexample (369.303 ms), unsat=Proved (8.951 ms) |
| `12_clock_monitor_session_mfa` | `PropositionalClockMonitor` | sat_8h=Counterexample (12.615 ms), unsat_8h=Proved (11.593 ms) |
| `13_clock_monitor_klru_cooldown` | `PropositionalClockMonitor` | Counterexample (13.152 ms) |
| `14_convex_box_multi_sum_budget` | `FlatMultiplicity` | J=88, Counterexample (39.144 ms) |
| `15_pure_rhai_risk_scorer` | `—` | unsat=Proved (1041.216 ms), sat=Unknown (12012.542 ms) |
| `16_live_update_threshold_tightening` | `live-update(switch_at=3)` | tighten passed=false (119.003 ms), loosen passed=false (210.766 ms), disjoint passed=false (18.908 ms) |
| `17_enterprise_data_perimeter_suite` | `—` | perim 134.939 ms (clean=false), defects 39735.115 ms (n=2), sa 56529.449 ms (may_q=21, ceil_cond=ok, ceil_may=ok) |
| `18_signed_ledger_net_exposure` | `None` | sat=Counterexample (13.186 ms), imp_k4 passed=true inconclusive=false (19.449 ms) |

## 4. B3：A1–A9 九维消融摘要

### A4：`ConvexBox` vs `IntegerCone`

| 用例 | $J_{\mathrm{cone}}$ | Cone 中位 (ms) | $J_{\mathrm{box}}$ | Box 中位 (ms) | 槽位压缩比 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `09a_sum_quota_guard` | 536 | 34.482 | 16 | 36.555 | 33.5× |
| `14_convex_box_2cat` | 250 | 34.555 | 32 | 32.614 | 7.813× |
| `14_convex_box_6cat` | 468 | 39.559 | 88 | 40.479 | 5.318× |

### A6：`ClockMonitor` 窗口尺度扫描

| W (s) | Accel ON (ms / status / zones) | Accel OFF (ms / status / zones) | E2E MFA UNSAT (ms / label) |
| ---: | --- | --- | --- |
| 10 | 0.021 / reachable / 6 | 0.067 / reachable / 13 | 12.506 / Proved |
| 100 | 0.040 / reachable / 6 | 0.578 / reachable / 103 | 10.128 / Proved |
| 1000 | 0.021 / reachable / 6 | 5.235 / reachable / 1003 | 10.729 / Proved |
| 10000 | 0.021 / reachable / 6 | 53.783 / reachable / 10003 | 8.839 / Proved |
| 86400 | 0.021 / reachable / 6 | 103.780 / resource-capped / 20000 | 11.130 / Proved |

### A7：零查询投影 $\Sigma_{\mathrm{cond}} \implies \Sigma_{\mathrm{may}}$

| 用例 | 投影 May 查询 | 直接 May 查询 | 立方体集合等价 | All(含投影) ms | 直接 May ms |
| --- | ---: | ---: | --- | ---: | ---: |
| `01_zero_history_cold_start` | 0 | 3 | true | 43.325 | 32.025 |
| `10d_multi_tier_access_summary` | 0 | 15 | true | 123.537 | 114.034 |
| `17_enterprise_data_perimeter_suite` | 21 | 31 | true | 56599.931 | 37897.936 |

### A9：`BapaDistinct` 去数阈值扫描

| N | BAPA SAT (ms / label) | BAPA UNSAT (ms / label / unbounded) | BAPA OFF UNSAT (ms / label / unbounded) |
| ---: | --- | --- | --- |
| 2 | 374.111 / Counterexample | 9.410 / Proved / true | 10.281 / Proved / true |
| 5 | 372.802 / Counterexample | 12.023 / Proved / true | 26.835 / Proved / true |
| 10 | 374.397 / Counterexample | 8.336 / Proved / true | 16.888 / Proved / false |
| 25 | 374.909 / Counterexample | 10.370 / Proved / true | 16.170 / Proved / false |
| 50 | 374.294 / Counterexample | 8.650 / Proved / true | 16.082 / Proved / false |
| 100 | 373.018 / Counterexample | 8.211 / Proved / true | 16.984 / Proved / false |

> 完整 `A1`、`A2`、`A3`、`A5`、`A8` 与 `Curve 1–5` 原始样本数组见 `docs/benchmarks/phase5-benchmarks.json`。
