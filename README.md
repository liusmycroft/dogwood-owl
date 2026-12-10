# dogwood-owl

[![Rust: 1.85+](https://img.shields.io/badge/Rust-1.85%2B-orange.svg)](Cargo.toml)
[![Engine: cedar-policy-symcc 0.8.0 + cvc5](https://img.shields.io/badge/Engine-cedar--policy--symcc%200.8.0%20%2B%20cvc5-2ea44f.svg)](docs/specs/architecture.md)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](Cargo.toml)

English | [中文](README_zh.md)

**Static access analysis and formal verification tool for Dogwood temporal policies**, matching the static analysis capabilities of `cedar-owl` / AWS IAM Access Analyzer and extending them for Dogwood's temporal semantics and Agentic Data Perimeter.

The repository consists of two crates:

- **`dogwood-symcc`** (modeled after `cedar-policy-symcc`): symbolic compilation of Dogwood policies, four-tier decidability classification, in-process `JoinedProxySolver` SMT bridging, and a native `Authorizer::submit` + Rhai replay gate. Every counterexample witness must pass native replay verification before being emitted.
- **`dogwood-owl`** (modeled after `cedar-owl` / AWS IAM Access Analyzer): five-dimensional temporal stratified abstraction (`Sigma_zero` / `Sigma_may` / `Sigma_cond` three-layer exposure summaries), four-dimensional Agentic Data Perimeter verification, 6 Dogwood-specific static defect checks, and a CLI with a CI exit-code contract.

## Core Capabilities

| Crate | Counterpart | Core Capabilities |
| :--- | :--- | :--- |
| `dogwood-symcc` | `cedar-policy-symcc` | Four-tier decidability ladder (Tier-0 zero-history / Tier-1 sound over-approximation / Tier-2 exact decidable fragments / Tier-3 bounded-K unrolling); `JoinedProxySolver` intercepts Cedar SMT scripts with zero copy and appends temporal constraints, driving a persistent `cvc5` process; `ReplayVerifier` steps through each counterexample via native `dogwood_language::Authorizer::submit`, with provider guesses verified by a single native Rhai check (Decision 1A) |
| `dogwood-owl` | `cedar-owl` / AWS IAM Access Analyzer | Five-dimensional (Principal / Action / Resource / Context / Temporal) stratified abstraction with a dual-track oracle; four-dimensional (Identity / Resource / Network / Flow) Agentic Data Perimeter boundary proofs; 6 Dogwood-specific static defect checks; `text` and `json` report formats with `0` / `1` / `2` exit codes |

| CLI Subcommand | Access Analyzer Counterpart | Purpose |
| :--- | :--- | :--- |
| `analyze` | Access Findings (temporal extension) | Outputs `Sigma_zero` / `Sigma_may` / `Sigma_cond` three-layer exposure summaries, with optional `--perimeter` four-dimensional perimeter checks |
| `validate` | ValidatePolicy | Strict validation + non-positive window rejection + 6 Dogwood-specific static defect checks |
| `check-no-new-access` (alias `check-implies`) | CheckNoNewAccess | Proves per `RequestEnv` that a new policy set grants no new access over the old one, supporting `cold` / `live` dual-history rollout schedules |
| `check-equivalent` | — (bidirectional equivalence gate) | Proves per `RequestEnv` that two policy sets are authorization-equivalent under the selected decision mode |
| `check-disjoint` | CheckAccessNotGranted | Proves per `RequestEnv` that the policy's allowed set is disjoint from a target disallowed access policy |

`check_never_errors`, `check_always_allows`, `check_always_denies`, and `check_temporal_satisfiable` are provided as library APIs in `dogwood_symcc` (see [Section 5 of the CLI and Defect Remediation Guide](docs/guide/cli-and-defects-guide.md)); the CLI does not expose them as standalone subcommands.

## System Architecture

```mermaid
flowchart TD
    subgraph L1["Layer 1: CLI Capabilities (crates/dogwood-owl/src/cli.rs)"]
        A["analyze (3-layer exposure summary + optional perimeter)"]
        V["validate (strict validation + 6 defect checks)"]
        C["check-no-new-access / check-equivalent / check-disjoint"]
    end

    subgraph L2["Layer 2: Analysis & Diagnostics Orchestration (dogwood-owl)"]
        SA["sa.rs: 5D coordinate tree + DualOracle + sequential M1/M2 reduction"]
        PE["perimeter.rs: 4D perimeter queries + 6 custom defect checks"]
        RP["report.rs: ValidateReport / AnalyzeReport / ComparisonReport"]
    end

    subgraph L3["Layer 3: Symbolic Compilation & 4-Tier Solving (dogwood-symcc)"]
        BU["bundle.rs: CompiledDogwoodBundle (validation gate + SymEnv cache + dual decision terms)"]
        TI["tier.rs: Tier-0/1/2/3 classification & TierCertificate / ProofScope"]
        VE["verifier.rs: 7 high-level verification APIs"]
        WI["witness.rs: model concretization + ReplayVerifier native replay gate"]
        SO["solver.rs: JoinedProxySolver streaming SMT-LIB2 interception"]
    end

    subgraph L4["Layer 4: Official Authorization & Symbolic Compilation Primitives"]
        DW["dogwood-language / dogwood-ops (path = ../dogwood)"]
        CP["cedar-policy = 4.14.0 / cedar-policy-core = 4.14.0"]
        SY["cedar-policy-symcc = 0.8.0 (experimental)"]
    end

    subgraph L5["Layer 5: SMT Solver Backend"]
        CV["Persistent cvc5 subprocess (--lang smt --tlimit-per, kill_on_drop)"]
    end

    A --> SA
    A --> PE
    V --> PE
    C --> VE
    SA --> VE
    PE --> VE
    SA --> RP
    PE --> RP
    VE --> BU
    VE --> TI
    VE --> WI
    BU --> SY
    TI --> SO
    WI --> DW
    BU --> DW
    SO --> SY
    SY --> CP
    SO --> CV
```

### Four-Tier Decidability Ladder and Pipeline

```mermaid
flowchart LR
    SRC[".dw Policy + Cedar Schema + Event Schema"] --> B["CompiledDogwoodBundle<br/>Validation Gate / Exec-Tree Normalization / SymEnv Cache"]
    B --> CL{"classify_bundle<br/>4-Tier Classification"}
    CL --> T0["Tier-0<br/>Zero-History Algebraic Specialization"]
    CL --> T1["Tier-1<br/>Free Leaves + Global Necessary Lemmas<br/>Sound Over-Approximation"]
    CL --> T2["Tier-2<br/>Flat Multiplicity / Propositional Automata /<br/>Clock-Density Complete Fragments"]
    CL --> T3["Tier-3<br/>Up to K History Slots<br/>Bounded Unrolling + CEGAR"]
    T0 --> J["JoinedProxySolver<br/>In-Process Interception + Incremental Proxy Solving"]
    T1 --> J
    T2 --> J
    T3 --> J
    J --> CV["cvc5<br/>check-sat / get-value / unsat cores"]
    CV -->|"UNSAT + ProofScope"| R["analyze / validate / check-*<br/>Structured Reports"]
    CV -->|"SAT Model"| W["witness.rs Concretization<br/>Native Authorizer::submit Replay"]
    W -->|"Replay Matched"| VR["VerifiedReplay Counterexample"]
    W -->|"Replay Budget Exceeded"| SB["SymbolicSatOverBudget<br/>Symbolic Existence Evidence"]
    VR --> R
    SB --> R
```

- **Tier-0**: Single-point folding over the empty history `tau = {}`, answering cold-start exposure in seconds.
- **Tier-1**: Free-leaf over-approximation. UNSAT yields a global proof; SAT serves only as a candidate and is never emitted directly as a counterexample.
- **Tier-2**: Exact decidable fragments with completeness certificates. Flat multiplicity uses `1 -> d -> J` lazy slot widening (`J = 2d*ceil(log2(4d*Delta))`), handling large rate-limit thresholds without materializing event sequences.
- **Tier-3**: Bounded per-event encoding with at most `K` history slots (`--max-history`, default `8`), explicitly recording the proof boundary in `ProofScope.history_bound = Some(K)`.

## Prerequisites and Installation

1. **Rust >= 1.85** (workspace `edition = "2024"`).
2. **Sibling Dogwood repository**: `dogwood-language` and `dogwood-ops` are pinned as path dependencies at `../dogwood/dogwood-language` and `../dogwood/dogwood-ops`. Directory layout must match:

   ```text
   agent-safety/
   ├── dogwood/        # Upstream Dogwood language & runtime (read-only path dependency)
   └── dogwood-owl/    # This repository
   ```

3. **Local `cvc5` binary** (>= 1.0.5 recommended; tested with 1.4.2). Download a static binary from [cvc5 GitHub Releases](https://github.com/cvc5/cvc5/releases) and place it in `PATH`. Solver discovery follows this priority order:

   `--cvc5 <PATH>` / config `cvc5_path` -> non-empty `CVC5` environment variable -> `PATH` lookup -> fallback `/opt/homebrew/bin/cvc5`.

4. **Version pinning**: `cedar-policy` and `cedar-policy-core` are pinned to `=4.14.0`, and `cedar-policy-symcc` is pinned to `=0.8.0` (`experimental` feature). Evaluate all three together before upgrading.

```bash
cargo build --release
cargo test --workspace
```

## Quick Start (Using Real Fixtures in `fixtures/`)

Every subcommand requires the global `--schema <actions.cedarschema>` flag; when `--event-schema` is omitted, Dogwood's default pinned event schema is used. All commands below run directly from the repository root, with comments noting verified exit codes.

```bash
# 1. Three-layer exposure summary (fixture 01, exit 0; default --summary-mode all outputs zero/may/cond)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  analyze --policy fixtures/01_zero_history_cold_start/policies.dw

# 2. Static defect detection (fixture 10a, exit 1: detects UnsatisfiableTemporalGuard + RedundantTemporalGuard)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/10_phase4_defects_and_sa/10a_unsat_and_redundant_guards/actions.cedarschema \
  --event-schema fixtures/10_phase4_defects_and_sa/10a_unsat_and_redundant_guards/events.dwschema \
  validate --policy fixtures/10_phase4_defects_and_sa/10a_unsat_and_redundant_guards/policies.dw

# 3. Clean validation with explicitly declared static exemptions (fixture 10c, exit 0: bypass downgraded to INFO)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/actions.cedarschema \
  --event-schema fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/events.dwschema \
  validate --policy fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/policies.dw \
  --perimeter fixtures/10_phase4_defects_and_sa/10c_declared_exemption_clean/perimeter.json

# 4. Cross-version no-new-access gate (fixture 05, default host-strict mode, exit 1: overflow fix introduces new access)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-implies \
  --old fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 4b. Same comparison under cedar-raw mode (exit 0: old policy already allowed via fallback permit, no new access)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  --decision-mode cedar-raw \
  check-implies \
  --old fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 5. Authorization equivalence gate (fixture 01 self-comparison, exit 0)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  check-equivalent \
  --left fixtures/01_zero_history_cold_start/policies.dw \
  --right fixtures/01_zero_history_cold_start/policies.dw

# 6. Disjointness check (fixture 05 old and new allowed sets overlap, exit 1 with a replayed counterexample)
cargo run -q -p dogwood-owl -- \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-disjoint \
  --policy fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --access fixtures/05_host_strict_overflow_escalation/new_policies.dw
```

Pass `--format json` for machine-readable structured output. CI exit-code contract: `0` compliant/proved, `1` violation or counterexample detected (including conservative unknown), `2` input or solver error. For all flags and semantic switches, see the [CLI and Defect Remediation Guide](docs/guide/cli-and-defects-guide.md).

## Testing and Benchmarks

| Scenario | Command | Description |
| :--- | :--- | :--- |
| Fast daily regression | `cargo test --workspace` | All unit and integration tests across both crates (including `phase4_e2e_and_properties` and `integration_and_diff`) |
| Large-scale differential fuzzing | `cargo test --release -p dogwood-owl --test phase5_differential_fuzz -- --ignored --nocapture` | 5,500 random multi-event trace differential checks across policy families F1–F6, comparing symbolic verdicts against native replay trace by trace |
| Full-tier performance benchmarks | `cargo test --release -p dogwood-owl --test phase5_benchmarks -- --ignored --nocapture` | Solving latency and query-count benchmarks across Tiers 0–3; results in [phase5-benchmarks.md](docs/benchmarks/phase5-benchmarks.md) |

`--ignored` explicitly enables heavyweight test suites marked as ignored, which are skipped during regular regression runs.

## Repository Layout and Documentation

```text
dogwood-owl/
├── Cargo.toml                  # Workspace root configuration and unified version pinning
├── crates/
│   ├── dogwood-symcc/          # Symbolic compilation, 4-tier solving, SMT proxy bridge, native replay
│   └── dogwood-owl/            # 5D stratified abstraction, perimeter & defect diagnostics, CLI entry point
├── fixtures/                   # 17 golden fixtures (01..10d), all verified via native validate/replay
└── docs/
    ├── specs/                  # Mathematical specification and system architecture contract
    ├── guide/                  # CLI and defect remediation guide
    ├── benchmarks/             # Phase 5 performance benchmark report
    ├── reviews/                # Phase 1..4 review records
    └── research/               # Literature synthesis and background research
```

| Document | Contents |
| :--- | :--- |
| [crates/dogwood-symcc](crates/dogwood-symcc/) | Four-tier decidable solving core library: `CompiledDogwoodBundle`, `JoinedProxySolver`, `ReplayVerifier`, and 7 high-level verification APIs |
| [crates/dogwood-owl](crates/dogwood-owl/) | Analysis library and CLI: `summarize_access`, `check_data_perimeter`, and `run_static_defect_checks` |
| [fixtures/README.md](fixtures/README.md) | Overview of the 17 golden fixtures and verified `manifest.json` records (`01..09d` semantic matrix + `10a..10d` defects and summaries) |
| [docs/specs/math-model.md](docs/specs/math-model.md) | Unified mathematical specification: state space, four-tier completeness, stratified abstraction, 4D perimeter, and formal definitions of the 6 defect classes |
| [docs/specs/architecture.md](docs/specs/architecture.md) | System architecture and minimal engineering contract: module boundaries, dependency pinning, and CLI contract |
| [docs/guide/cli-and-defects-guide.md](docs/guide/cli-and-defects-guide.md) | Full CLI flags, JSON contract, `perimeter.json` schema, Before/After remediation for all 6 defect classes, and Rust library integration |
| [docs/benchmarks/phase5-benchmarks.md](docs/benchmarks/phase5-benchmarks.md) | Phase 5 full-tier performance benchmarks and differential fuzzing results |
| [docs/reviews/](docs/reviews/) | Phase 1 math review, Phase 2 architecture review, Phase 3 `symcc` review, and Phase 4 `owl` review |
