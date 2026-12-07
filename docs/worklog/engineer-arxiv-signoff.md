<!-- Archived verbatim from Engineer agent b28f73cb-c81f-4bc5-99f1-3cd951a77faa (antigravity/claude-opus-5-5, thinkingOptionId=medium), 2026-12-08T00:47:42+08:00 (Pass 1) & 2026-12-08T00:55:28+08:00 (Pass 2) -->

# Read-Only Sign-Off Audit: dogwood-owl working tree vs `HEAD = 7299c15`

Audit date: 2026-12-08. Scope: the uncommitted working tree against `docs/worklog/arxiv-prof-review-7299c15.md` Part I and Part II. The audit was strictly read-only, and no cargo commands were run.

## Top-level verdict: `NEEDS FIXES`

There is one Major defect: a false `VerifiedReplay` label when an external provider is involved. It is a corrected-P0-5 honesty gap. The audit found no false `Proved`, no false `EXIT_OK` on the comparison or perimeter commands, and no `Allow(P) && !Allow(ceiling)` violation.

## Summary table

| Item | Status | Key evidence |
|---|---|---|
| P0-1 | FIXED | No `let#id` remains in `tier.rs:1352-1424`. `letexpr(lp(v),lp(key))` is in `tier01.rs:1486-1489`, and literals are encoded as `str(lp(s))` (`:1472`), so they cannot collide with let keys. `classifier.rs:885-906, 1020-1029, 1451-1572` substitutes `let_env`. |
| P0-2 | FIXED | All 5 exporters go through `export_ceiling_impl`. It rejects Zero (`ceiling.rs:790`), non-global scope (`:796`) and single-parent axioms that were not authorized (`:808-823`). The CLI check is at `cli.rs:710-716`. The guards in `enhancements.rs` are at `:251-254, 337-340, 380, 415`. |
| P0-3 | FIXED | cedar-policy-core 4.14 desugars `>`, `>=` and `!=` into `Not(LessEq/Less/Eq)` and keeps the relation's location. `is_syntactic_desugared_order_relop` (`ceiling.rs:682-693`) is robust to parentheses. The audit simulated all listed atoms on `Entities::empty()` under HostStrict, and every one preserved Allow(P) ⇒ Allow(ceiling). |
| P0-4 | FIXED | `witness.rs:537-543`, `tier3.rs:99-110`, `force_step_indexed` in `tier.rs:1140-1215`, and the `k < switch_at` guard in `verifier.rs:9617-9637`. The pre-switch Disjoint check is wired into both branches (`:7491, 7865`). On the CLI side, `cli.rs:899-903` and the `--new`/`--old` mapping are correct. |
| P0-5 | **PARTIAL (Major)** | The identity encoding is injective and length-prefixed and uses only `rhai_script()` (`encoder/mod.rs:5278-5344`). `has_external` takes priority (`:4237`), and the CLI refuses `EXIT_OK` under ContractOverApprox. The gap is that replays expecting Deny are labelled `VerifiedReplay` (details below). |
| P0-6 | FIXED | The Strict same-source check is at `bapa_distinct.rs:354-372`, and the wrapper delegates with Strict (`:281-287`). Templates are keyed by the triple and add `(not kpres)` (`:1925-1990`). The MAX guard returns None or calls `note_unsupported` without panicking (`:522-607, 1674-1690`). |
| P0-7 / R4 Minor 3 | FIXED | Implicit anchors are added at `clock_monitor.rs:2699-2735`. `sorts_have_common_value_outside` now also covers untracked siblings (`:2898-2946`). |
| P0-8 / P0-12 | FIXED | `ComparisonReport` is updated in `tier.rs:656-681`. All 4 perimeter dimensions now go through `record_perimeter_outcome` (`perimeter.rs:2197-2216, 1777-1794`). `cli.rs:511-558` still refuses narrowed-domain and ContractOverApprox results even with `--allow-bounded-bmc`. `report.rs` no longer prints PASS together with [INCONCLUSIVE]. |
| P0-9 | FIXED | W2 is at `witness.rs:1962-2129`. W1 uses a 3-colour DFS that removes only back edges, so the result is acyclic (`:1423-1519`). The bridges add only equalities guarded by eid equality. The skip in `collect_entity_ancestors_eqs_guarded` only removes constraints, and differing schemas are already cut off by `dual_request_schemas_differ`. |
| P0-10 | FIXED | Tags are folded (`bundle.rs:294-337, 461-506`), and leftover tag UUFs become Unknown. EncodeStringFailed becomes Unknown (`solver.rs:228-239`). The clock check runs at entry, before replaying either side (`witness.rs:461-495`). |
| P0-11 | VERIFIED (refuted) | The four methods take `string: &str`, so `is_method_call()==false`. `ArgBackup` swaps the first argument for a clone, and the codegen `mem::take(args[0])` (rhai_codegen `function.rs:749`) leaves UNIT behind, so the size check at `func_call.rs:655` measures UNIT. `call_fn` arguments, script returns, `let` and comparisons are not size-checked. The bound `(<= (str.len bs) i64::MAX)` is a tautology on realizable Rust Strings. No compiled `RhaiExpr` can throw `ErrorDataTooLarge`. |
| `try_prove_dual_tier2_single_slot_agg_equiv` | VERIFIED | Entry gates (`verifier.rs:9128-9140, 9384-9398`): ColdStart or `switch_at:0`, schemas equal, two-sided partition keys, no unlogged isolation, identical decision-event conformance. Frame 1 proves per-event contributions are equal for an arbitrary history event and bucket (including FutureArrival). Both sides therefore fold the same integer sequence, so `clamp_i64` and overflow agree. Frame 2 leaves the paired leaves free, which is an over-approximation. Attempted counterexamples were blocked: Global vs Partitioned, different windows, Count vs Sum, reordered leaves, LiveUpdate. |
| P1 | FIXED | PARIKH-1/2/3 are fixed (`parikh.rs:109-139, 421-447`) and parikh remains unrouted. `classify_bundle` builds the universe, dual BAPA is wired, and Decimal is handled in `json_provider_out_to_smt` / `enrich_decimal_pointwise_bindings`. |
| P2 | VERIFIED | `Box::pin` is kept (`engine.rs:508, 779, 1297`). `validate_single_parent_types` and P2-5..7 check out. |
| P3 | VERIFIED | The benchmark md and json are consistent with zero placeholders. The fuzz summary sums exactly to 6,400 traces, 52,622 events, 3,792 ceiling checks, 48/48 replays and 0 mismatches. |
| P4 | FIXED | P4-1..7 are done, including an unconditional `MAX_PARSE_DEPTH = 16`. |
| Hygiene | VERIFIED | Cargo manifests, `Cargo.lock`, `../cedar-owl` and `../dogwood` are unchanged. Modified production code adds no unwrap/expect/panic/todo/unimplemented; only 3 pre-existing `unreachable!` remain. No `ghp_` tokens. |

## Major finding

**False `VerifiedReplay` with an external provider (`implementation: None`) on the side expected to Deny or to error.**

- Locations: `verifier.rs:6096-6107` (single side, same pattern at `4678-4682`), `verifier.rs:9895-9931` (dual), `witness.rs:625-636, 676-677`.
- Mechanism:
  1. Replay builds the Authorizer without a resolver.
  2. Upstream `eval.rs:250` returns "provider has no implementation", which `api.rs:1842-1846` turns into a fail-closed Deny.
  3. A side that expects Deny with `expect_error: false` passes, because errors are checked only when `expect_error` is true.
  4. The downgrade to `SymbolicSat` fires only on `Err(ReplayMismatch)`, so this successful replay keeps the `VerifiedReplay` label.
- Minimal counterexample: run `check_always_allows` (or `check-no-new-access` with this policy as the old side) on
  `permit(principal is ExtDemo::Agent, action == ExtDemo::Action::"Transfer", resource is ExtDemo::Account) when { Ext::Check(context.input.tag) };`
  where `Ext::Check` has no implementation. The SAT model sets `Ext::Check = false`, and replay produces a Deny because the implementation is missing, so the result is `Counterexample { status: VerifiedReplay }`. If the real resolver always returns `true`, this counterexample does not exist. The existing test (`verifier.rs:12874-12884`) only covers the Allow-expected case.
- Fix: in the `Ok` replay branches, return `external_provider_symbolic_sat(...)` whenever `provider_tier == ContractOverApprox`. Do the same for never-errors (`expect_error: true`).

## Minor notes (non-blocking)

1. Let keys can grow exponentially (`tier.rs:1411`, `classifier.rs:893`). A nested let embeds the full key of everything it references, with no budget, so about 35 levels can exhaust memory. Fix by interning keys to ids or capping key length.
2. The W1 seed set includes context entities outside the footprint (`witness.rs:1230-1237, 1373-1407`). A cvc5 model with `ancs(g2)={g1}` would cause replay to Allow and raise `ReplayMismatch`. This depends on a non-default model.
3. In `validate`, a static defect check that ends in a bounded or narrowed-domain `Proved` only adds a warning (`perimeter.rs:801-808`, `cli.rs:705-706`), so the command prints `Validate: PASS` and exits with `EXIT_OK`. This is outside the CLI surface that P0-8 enumerates and matches the existing handling of Unknown.
4. Ceiling export under CedarRaw writes unguarded cubes (`ceiling.rs:889-893, 972-975`). This is outside the HostStrict promise, but CedarRaw is not refused.
5. `ProofScope::merged` ranks UninterpretedCongruence above ContractOverApprox (`tier.rs:334-341`), the opposite of `combine_provider_tiers` (`verifier.rs:148-156`). It is unreachable today.
6. In the clock monitor, the partition-key LRU reject only runs for groups of size ≥2 (`clock_monitor.rs:2755`). A lone partition key used as a `count_distinct` key needs a regression test.
7. Tag UUFs are not folded in `sa/types.rs:504`. This is an over-approximation.
8. Frame 2 of the new function omits the terminal EventOK guard (`verifier.rs:9350`). The gates make both sides' guards identical, so add a comment or `debug_assert`.
9. The quota-race replay skips the ReplayVerifier clock check (`queries.rs:7187-7234`). The SMT constraint at `queries.rs:6192-6199` keeps the closed bucket newest, so this is unreachable.
10. Smaller items:
    - The one-shot path at `solver.rs:765` does no comment stripping.
    - Benchmark provenance says `7299c15`, but the data comes from the dirty working tree.
    - The benchmark 16 row omits `inconclusive=true`.
    - Export and `project_cond_to_may` accept `proof_scope: None`. Only the budget-cap path produces it, and that path emits a TOP cube.

## Coordinator-verified build facts (not re-run)

- rustfmt and clippy are clean.
- `cargo test`: 353 passed, 0 failed, 2 ignored.
- `phase5_benchmarks`: 1/1.
- `phase5_differential_fuzz`: 6,400 traces, 0 mismatches.


---

## Pass 2 re-verification (2026-12-08 00:55): `PASS`

Scope: only the edits to `verifier.rs`, `queries.rs` and `tier.rs` made since Pass 1. The incremental diff was reconstructed by applying the Pass-1 snapshot diffs to the HEAD files, then diffing that result against the current working tree.

- **Major (false `VerifiedReplay` under ContractOverApprox): FIXED.**
  - All 11 non-test sites in `verifier.rs` that construct `CheckOutcome::Counterexample` are covered:
    - 6 sites are guarded directly: L4694, L5781, L6144, L6730, L7120 and L10047. The `external_provider_symbolic_sat` check runs before the `Ok(witness)` / `Ok(run)` return.
    - L7393 is guarded through `bundle_has_external_provider(bundle)`.
    - The rest only re-wrap a result that is already guarded:
      - L7907 re-wraps a raw output of `solve_single_tier3_or_pure` (guarded), or else goes through `replay_dual_side_with_scope` (guarded).
      - L9951/L9954 re-wrap the result of `replay_dual_side_with_scope`.
      - L7947 is the `combine_live_disjoint_outcomes` passthrough.
  - All 4 non-test sites in `queries.rs` are covered:
    - L1077 (bleed), L3844 (flow) and L7372 (quota) are now preceded by the hoisted guard.
    - L4409 passes through `solve_env_custom_query`, which is guarded.
  - `dogwood-owl/src` has no direct `verify_sides` / `ReplayVerifier` producer.
- **Minor #5: FIXED.** `ProofScope::merged` now ranks UninterpretedCongruence = 3 and ContractOverApprox = 4 (`tier.rs:339-340`). This matches `combine_provider_tiers`.
- **Minor #8: FIXED.** An invariant comment now sits above Frame 2 `dual_effective_relation_assert(..., None)`.
- **Hygiene:** the delta adds no `unwrap`/`expect`/`panic!` in non-test code. All 7 new `.expect(...)` calls are inside `mod tests` (verifier.rs test module starts at L10484).
- **Tier labels in the new guards are consistent.**
  - The incremental session materializes from `zh.k0_meta`, i.e. a zero-history session.
  - The static provider error probe is also zero-history.
  - So `Tier0ZeroHistory` + `BoundCertificate::ZeroHistory` matches the existing `ReplayMismatch` branch next to it.
- No residual findings. Pass-1 Minor notes #1-4, #6, #7, #9 and #10 remain open (non-blocking).
