# Professor (`codex/gpt-6.2-astra`) Incremental arXiv/CAV Review Log — `b68128c`

- Baseline commit: `b68128c1c8ab71a34ce7fa0bb138222bb8cd423a` (`master`, pushed to `origin/master`)
- Prior archived audits:
  - `docs/worklog/arxiv-prof-review-7299c15.md` (`19c3b193`, Round 1 review on `7299c15`)
  - `docs/worklog/engineer-arxiv-signoff.md` (`b28f73cb`, `claude-opus-5-5` Pass 1 & Pass 2 `PASS` on Round 1 fixes)
  - `docs/worklog/temporal-analyzer-log.md` (Section 11, lines 642–746)
- Logging discipline: append every candidate/verified finding and every completed module checkpoint immediately as work progresses so zero work is lost if provider quota is reached.

---

## Incremental Checkpoints & Findings

### Checkpoint: Track 1 (induction, entity store, provider outcomes)

Baseline verified at b68128c1c8ab71a34ce7fa0bb138222bb8cd423a. The Dogwood sibling is c7124710, five commits after v1.2.0. Its tag-to-HEAD diff changes CI, documentation and a Lean check script only. Cedar-Owl HEAD is 42d2aaaa5dcb4139451f7f0846db7932560e9d53. Paths starting with sym/ below abbreviate crates/dogwood-symcc/src/, owl/ abbreviates crates/dogwood-owl/src/. VERIFIED denotes a source or mathematical derivation. No live tests form part of this audit.

Checked-OK. sym/verifier.rs:9177-9479,9491-9507 and sym/encoder/tier2.rs:224-250,515-600. The two-stage induction establishes equality of the current contributions separately from equality of one arbitrary historical contribution, for each pair, in the same terminal environment. Summing these identities works for different timestamps, payloads and partition keys within one trace. Each side gets its own visibility test. Both sums take one final clamp, matching ../dogwood/dogwood-language/src/interpreter/eval.rs:489-497. A count over values, an existence test or a nonmatching outer comparison fails extraction. Nonzero updates and divergent decision conformance or shared pins leave the shortcut. Host errors in provider calls enter the second query through the effective relation. This argument assumes the event-slot encoding includes every conforming event.

Checked-OK. sym/encoder/mod.rs:2353-2579,2638-2686,2902-2983,3006-3030,3079-3150,3225-3357,3713-3783. Forgetting an equality for a left-only ancestor function leaves the concrete common store as a model of the bridge. This direction preserves UNSAT for all three negated relations. Depth and pair limits record unsupported reasons. Guarded membership correspondence on observed endpoints suffices for this inclusion argument. It does not on its own prove every SMT store is realizable.

Checked-OK. sym/tier.rs:288-305 excludes the external-contract tier from both proof predicates. Traced guard locations in sym/verifier.rs:4664-4700,5702-5793,6065-6155,6635-6740,7104-7131,8897-8908,9040-9051,9558-9569,10007-10052 and sym/queries.rs:1049-1055,3833-3848,7263-7269,7331-7336. No new finding in this checkpoint.
### R2-01 — The box proof assumes independence across mirrored sum fields

- **Severity**: P3-Paper-Math-Gap
- **Status**: VERIFIED (counterexample to the intermediate lemma)
- **Location**: docs/specs/math-model.md:L218-L223; sym/classifier.rs:L519-L553,L2128-L2185; sym/encoder/mod.rs:L6071-L6284.
- **Mechanism**: The statement claims that the realizable field values in a cell are the entire Cartesian product of their coordinate intervals. The classifier iterates over individual pins with `if pin.field_path() == sf.field_path.as_slice()`. In Strict historical events two required Long fields pinned to the same request source retain an equality constraint, even with the terminal request fixed. Splitting each field against the terminal anchor leaves this equality inside a cell.
- **Minimal Counterexample**: Take historical payload fields a and b, both pinned to the historical context.x, with one sum of a and one sum of b. Fix terminal x=0. Both (1,1) and (2,2) inhabit the positive cell, while (1,2) violates conformance. The product-of-projections lemma admits (1,2). This refutes the published proof step. The diagonal by itself still admits compression, so this example establishes no incorrect solver verdict.
- **Principled Fix**: Quotient same-source coordinates before applying the rounding lemma and prove integer interval realizability in the independent coordinates, including optional-source and per-side visibility cases. Fall back to the joint integer cone where the required factorization lacks a proof.
### Checkpoint: Track 2 (feature identity and support bounds)

Checked-OK. sym/tier.rs:1376-1425,1535-1575,1603-1691 and sym/encoder/tier01.rs:376-453,1301-1314,1414-1438,1449-1505 distinguish literal strings, free variables, lexical let terms and shadowed aggregate binders. Alpha-renaming may produce extra features; this direction enlarges the bound. sym/classifier.rs:1266-1360,1549-1651,1710-1750 takes bounds only from positive conjunctions, separates both sides of equality and disequality, and accepts single-occurrence monotone saturating expressions for cuts. sym/encoder/tier2.rs:340-415,603-703 computes signed total before clipping; non-integer payloads contribute zero, as in native sum_column. Shared events occupy a joint vector and preserve all comparisons of exact totals including in terminal Boolean branches. For the independent box case, divide each coordinate sum by m using Euclidean quotient and remainder. Sort the remainders and choose a nested sequence of coordinates rounded up. This yields at most s+1 vectors with integral multiplicities, including negative input coordinates. sym/classifier.rs:1864-1930,2110-2208 computes the alternative cone and bit-profile bounds. Finding R2-01 limits the paper's use of the box lemma.

### R2-02 — Missing BAPA model values materialize as valid zero counts

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: sym/encoder/bapa_distinct.rs:L3449-L3489,L3699-L3715.
- **Mechanism**: Public materialize_bapa_events accepts an extracted map. Its count reader ends in `.unwrap_or(0)`, and its Boolean reader uses `.is_some_and(|raw| raw.trim() == "true")`. A missing, negative or malformed multiplicity therefore has the same effect as an explicit zero. The function can return a complete event list for an incomplete model.
- **Minimal Counterexample**: Use a plan with one unkeyed class whose multiplicity variable is m. Calling materialize_bapa_events with an empty map and budget 1 returns the same empty history as the map {m: "0"}. The empty map also admits the completion m=1. This is an API counterexample independent of solver failures; native replay separately gates verdicts.
- **Principled Fix**: Require typed values for every queried count and selector used on an active branch. Return a model-decoding error for missing or malformed values and propagate it through witness production.

### R2-03 — Dual BAPA templates can identify different side-admission patterns

- **Severity**: P0-Soundness
- **Status**: HYPOTHESIS
- **Location**: sym/encoder/bapa_distinct.rs:L404-L430,L1921-L1988.
- **Mechanism**: The class key is `(bc.sig_idx, bc.non_key_pred_bits, bc.has_key_field)`. The extra visibility split enumerates optional nonshared pins only. A representative's two side-admission bits can vary inside this class when ordinary requiredness or Strict mirror equalities differ between the sides.
- **Minimal Counterexample**: Semantic fixture: two in-window events of one signature have two distinct String keys. An independent non-key optional field is present on exactly one event. Make that field required only on the right. The true distinct totals are (2,1); any single template which decides visibility for both keys yields (2,2) or (2,0). Admission of this fixture by the dual dispatcher and reachability of a wrong final result require a separate check.
- **Principled Fix**: Refine basic classes by the pair of EventOK bits before building Venn profiles, or restrict routing to identical historical admission predicates.
### R2-04 — A caller-selected physical history cap can certify a global result

- **Severity**: P0-Soundness
- **Status**: VERIFIED
- **Location**: sym/encoder/bapa_distinct.rs:L2086-L2096; sym/tier.rs:L254-L271,L288-L305.
- **Mechanism**: The encoder asserts `(<= {total_history_var} {cap})` with cap taken from config.tier2.max_phys_history. ProofScope stores this limit, then is_unbounded_global_proof checks tier, certificate, requested domain and provider tier only. Lowering a configurable limit below physically possible histories therefore produces a globally consumable restricted proof.
- **Minimal Counterexample**: Set max_phys_history=0. Consider an existence query requiring at least two distinct String keys of one historical event kind within a window, followed by a different terminal kind. Two historical events with keys "a" and "b" and an eligible terminal event satisfy it in the runtime. SMT forces the historical sum to zero. With an unbounded-complete BAPA certificate and default request domain the returned Tier-2 UNSAT scope passes the global-proof predicate. A one-event budget for distinctness three gives the same contradiction. The low cap is part of the recorded scope, which matters to callers that check it explicitly.
- **Principled Fix**: Distinguish a proved machine-wide upper bound from a caller-requested search restriction. Return a bounded scope or Unknown for restricted UNSAT. Check this evidence in every global consumer, including ceiling projection.
### Checkpoint: Track 3 (single and dual Venn pools)

Checked-OK. sym/encoder/bapa_distinct.rs:305-372,455-548,652-692,825-889 excludes closed enum entities on either side, forbids counting two different key paths on one signature, rejects unsupported sorts, and blocks same-source siblings under Strict. For a homogeneous class, sym/encoder/bapa_distinct.rs:1807-1866,3048-3167,3522-3537 implements the Venn construction: distribute one copy of each key to each member class and distribute residual multiplicity to a key already present. Named canonical representatives and current-key overlap avoid double counting. Lines 1921-1988 enforce absence on the negative half of the split. Capacity and timestamp allocation agree at 2028-2096,3638-3660. Findings R2-02, R2-03 and R2-04.

**R2-03 trace update.** sym/verifier.rs:8387-8428 compares the terminal action's request schema and entity types; it never compares a different historical action's context. Use the source fixture crates/dogwood-owl/tests/phase5_differential_fuzz.rs:2895-2910,2927-2935,2975-2976, with the same Release schema, events and entity types on both sides. In the right Approve schema change `badge?: String` to `badge: String`. In the two copies of sat5_src use `d == 2` on the left and `d == 1` on the right. Submit Approve notices at 0 and 1 with input {approver:"a", badge:"x"} and {approver:"b"}, then Release at 2. Use cold-start Disjoint, shared principal/resource and no pins. Both decisions allow if the two conformance outcomes differ as specified. sym/encoder/mod.rs:6088-6097 implements the right-only requiredness guard; sym/encoder/bapa_distinct.rs:2115-2128,3122-3145 takes a single guard for the entire pool. sym/tier.rs:1202-1215, sym/verifier.rs:8210-8228,8983-9003 map UNSAT to Proved. Final status depends on whether the public coordinator rejects or accounts for this schema discrepancy elsewhere. For R2-04, the unchanged sat5 fixture already serves as a full source fixture with five notices, zero history cap and check_always_denies.

### R2-05 — DBM closure equates representational overflow with emptiness

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: sym/encoder/clock_monitor.rs:L4990-L5009,L5017-L5059,L7981-L7988.
- **Mechanism**: `let Some(cand) = ik.checked_add(kj) else { self.mark_empty(); return false; }` executes before comparing the candidate with the existing bound. Two legal, redundant large positive bounds can therefore make a satisfiable DBM empty. The closure checker skips a failed successor closure.
- **Minimal Counterexample**: Construct IntDbm::unconstrained(2). Set D[0,1] and D[1,2] to Bound::MAX_FINITE via Bound::finite. At k=1 the path 0→1→2 overflows the finite range. All clocks zero satisfy both constraints and every diagonal, yet close() returns false and is_empty() becomes true. This is a direct public DBM API defect. Reachability from a compiled Dogwood window has not been established.
- **Principled Fix**: Compute closure in a sufficiently wide exact accumulator or return distinct Empty and ArithmeticFailure results. Propagate the latter to Unknown. Establish a separate range invariant for DBMs synthesized from i64 timestamps.
### Checkpoint: Track 4 (clock quotient and cycle acceleration)

Checked-OK. sym/encoder/clock_monitor.rs:1210-1245 rejects Arrival, and sym/tier.rs:1898-1905 maps the saturating i64::MAX window to the all-past sentinel. Native ../dogwood/dogwood-language/src/interpreter/eval.rs:560-595 tests left on (anchor, terminal] and admits age W. The LRU cut keeps the youngest prefix at age ≤W and discards the suffix from W+1 (sym/encoder/clock_monitor.rs:6168-6248). Among the K youngest distinct keys a hit refreshes recency; an unseen key pushes out the oldest. Any key previously evicted is older than every retained key, which suffices for threshold comparison. Lines 2699-2764,3301-3360 implement partition anchors and pairwise outside-literal intersection. Lines 5460-5486,6432-6519,6522-6561 check invariant control, reset alignment, repeatable LRU actions and monotone endpoint guards. Integer intervals for k and k+1 steps first touch at k(U−L)≥L−1. A constant stride ≥2 admits only multiples. At 7956-8020 the checker executes ordinary successors from the initial state and from every submitted zone; this is an executable DBM check sharing transition code, not a separate SMT implementation of temporal semantics. sym/verifier.rs:6582-6609 requires successful checking before blocking a candidate. Finding R2-05.

### Checkpoint: Track 5 (mem0, Tier-1 and nonzero switch)

Checked-OK. sym/classifier.rs:2398-2448,2480-2585,2838-2958,3058-3137. For positive conjunction both witnesses must survive. For positive disjunction the chosen witness suffices, giving sum and maximum respectively, with dual rules under negation. A negative local previous retains its original predecessor if present; a negative local since retains the last violation of its left operand in the window if needed, preventing older right anchors from becoming witnesses after deletion. The checker inspects both polarities for conditionals with arbitrary branches and promotes guards of fallible rules. Individual costs add across the two streams; retaining the actual first s steps preserves the switch index. sym/verifier.rs:7800-7915,8120-8228 and sym/tier.rs:1163-1228 distinguish pre-switch Disjoint and post-switch searches and restrict the flat/BAPA paths to a zero switch. sym/encoder/tier01.rs:53-134,376-453 imposes monotonicity on occurrences and Boolean windows and gives signed sums independent variables per window. The caller-supplied cap in Tier-1 lines 65-70 is another path to R2-04. No additional finding in this checkpoint.
### R2-06 — Missing proof scope passes the exact-projection gate

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: owl/sa/enhancements.rs:L246-L276,L379-L396,L1137-L1168; owl/sa/ceiling.rs:L789-L807; docs/specs/math-model.md:L529-L538.
- **Mechanism**: Theorem 7 requires an unbounded global scope. Its implementation uses `.is_none_or(ProofScope::is_unbounded_global_proof)`. The source test pairs `proof_scope: None` with `assert!(report.exact_zero_query)`. Ceiling export tests only Some(scope). Missing provenance can thus certify a legacy or caller-supplied summary.
- **Minimal Counterexample**: Use the exact projection fixture at enhancements.rs:1137-1168. Supply a bounded scope and the guard downgrades it. Remove that field or set it to None in the public input and the otherwise identical fixture regains exact_zero_query and global_minimality_certified. The zero-query budget Top at engine.rs:1817-1849 has a separate elementary coverage proof.
- **Principled Fix**: Represent syntactically justified coverage, solver-certified global coverage and unavailable scope separately. Require positive provenance for exact projection and restrictive legacy ceilings.

### R2-07 — The typed-store proof cannot cover every empty-store allowance

- **Severity**: P0-Soundness
- **Status**: HYPOTHESIS (counterexample to the domain extension; end-to-end cube selection under review)
- **Location**: docs/specs/math-model.md:L547-L554; owl/sa/ceiling.rs:L789-L807.
- **Mechanism**: UNSAT pruning over existing typed entities may eliminate an entire request region. Rewriting accesses in the cubes that survive cannot recover a removed region. A Cedar existence test is defined and false on an absent entity, so HostStrict need not report an error.
- **Minimal Counterexample**: Declare User with required Long attribute level and an action with Boolean context.flag. Use `permit(principal, action, resource) when { !(principal has level) || context.flag };`. On the typed image the target equals flag. With Entities::empty(), a User principal and flag=false, the first disjunct is true and the runtime allows. A summary restricted to flag=true exports a ceiling that denies this request and performs no fallible access. One terminal event suffices.
- **Principled Fix**: Carry existence alternatives into the abstraction oracle, or restrict the theorem to the proof domain. An exporter targeting partial stores can widen on missing root and derived entities, with a proof of coverage for each widening.
**R2-03 closure — VERIFIED, P0-Soundness.** The fixture's event schema is exactly crates/dogwood-owl/tests/phase5_differential_fuzz.rs:266-273. Approve's notice uses the spliced input fields. Native ../dogwood/dogwood-language/src/conformance.rs:783-796,877-905,951-964 rejects the missing required field only on the right. The shared universe tracks the right-only requirement at sym/encoder/mod.rs:801-829,924-971. No pins, contracts or nonzero switch apply. sym/encoder/tier01.rs:594-614,664-668 gives independent abstract counts, so both nonzero decisions are satisfiable in Tier-1. sym/tier.rs:1140-1154,1202-1215 and sym/verifier.rs:7960-8037,8174-8228 admit the BAPA query. The Release terminal is not an Approve notice, the sole relevant window contributes one keyed class, and the two decisions can only see counts (n,n), (n,0), (0,n) or (0,0). The pair (2,1) proves a concrete overlap and has no encoding. The per-Release UNSAT branch at verifier.rs:8993-9003 thus proves a false Disjoint verdict.

**R2-07 closure — VERIFIED, P0-Soundness for Theorem 8(2).** A smaller fixture removes the cube-selection dependency. Use schema `entity User { level: Long }; entity Doc; action "Read" appliesTo { principal: [User], resource: [Doc], context: {} };` and policy `permit(principal is User, action == Action::"Read", resource is Doc) when { !(principal has level) };`. Use a conforming Read decision with User::"u", Doc::"d", no supplied entity records and no providers. ../dogwood/dogwood-language/src/api.rs:2091-2111,2158-2168 builds bare scope entities without required attributes. cedar-policy-core/src/evaluator.rs:686-700 returns false for has on both a bare and an absent entity. The negation allows without error. cedar-policy-symcc-0.8.0/src/symcc/compiler.rs:292-310 and symccopt/compiler.rs:490-506 compile the same required-field existence check to literal true. Thus the typed-image allow formula is constant false. owl/sa/engine.rs:1875-1894,1977-2023 produces zero cubes on UNSAT with any number of dimensions. owl/sa/ceiling.rs:1006-1029 exports default deny. No expression survives to the guard synthesizer. This violates the claimed extension to partial or empty stores; the ordinary typed-image implication has a different domain.

### Checkpoint: Track 6 (summary, projection and export)

Checked-OK. All public ceiling entrypoints at owl/sa/ceiling.rs:44-111 funnel into the same option checks at 789-824. Negation of a Less/LessEq term is classified by the original snippet at 677-693. Equality-based != does not enter that branch. The code strips leading whitespace, performs no byte indexing into source snippets, and cannot by itself establish a parser invariant for parenthesis or comment spans. Lines 695-777,907-975 preserve defined truth values by short-circuit guards and omit unsupported HostStrict conjuncts. This local argument does not establish the stronger change of proof domain. owl/sa/static_lattice.rs:122-224 and owl/sa/temporal_lattice.rs:344-403,839-879,917-1001 were checked for environment-sensitive constants, signed interval cuts and binder matching. owl/sa/single_parent.rs:54-101,450-486,562-581 restricts exclusivity to nonrecursive one-hop target types without a contributing intermediate type, with an explicit single-parent assumption. The derived ground instances are necessary consequences, not a complete axiomatization of arbitrary unobserved parents. Findings R2-06 and R2-07.
### Checkpoint: Track 7 (compiled and opaque providers)

Checked-OK. sym/encoder/rhai_compiler.rs:445-526,645-736,905-1054,1148-1234,1423-1456,1649-1676,1894-1932,2012-2034,2151-2194,2303-2378,2779-2815,3082-3144,3197-3257,3428-3465 and native ../dogwood/dogwood-language/src/extension/provider/eval.rs:70-101,249-294,344-375. Division and remainder both error on zero and MIN/−1 in rhai-1.27.0/src/packages/arithmetic.rs:52-68. The Int encoding computes quotient and remainder on absolute values and restores sign; the BV encoding uses signed div and rem with the same guard. Variable unary negation tests MIN. Shifts, general calls, character indexing, mutation and top-level constants leave the compiled fragment. Script literals use decoded UTF-8 byte size. str.len counts code points; every concrete Rust String satisfies the emitted i64 upper bound. Provider identity includes body, signatures, actually called method chain and enum definitions at sym/encoder/mod.rs:5278-5343; the compile cache at 4106-4132 uses that structural string. sym/verifier.rs:350-372,2477-2552,2558-2589 and sym/encoder/mod.rs:5126-5145 support Decimal return observations with representable scalar arguments; concrete Decimal argument observations are skipped. No new finding concerning the four read-only string methods. This source inspection does not establish a full parser-equivalence proof.

### R2-08 — The single-expression parser ignores unconsumed input

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: sym/sexpr.rs:L222-L227,L248-L309.
- **Mechanism**: `parse_single_sexpr` returns `parse_one_sexpr(src, &mut i)` immediately. It never requires the remaining input to consist solely of whitespace or comments.
- **Minimal Counterexample**: The valid single response `()`, the malformed `() )` and the two-item `() (x)` all decode to the same empty list. Thus accepting this parse alone cannot attest that the supplied response was one empty list. A false production UNSAT result would require an additional transport or trust-boundary failure.
- **Principled Fix**: Skip whitespace/comments after the expression, require EOF, and reserve a separate prefix parser for callers that intentionally consume streams.
### Checkpoint: Track 8 (witness and transport)

Checked-OK. sym/encoder/tier3.rs:96-109,162-218 enforces the switch prefix and uses old-side historical admission before the switch. sym/witness.rs:447-497,530-548 checks clock order and selects an actual switch only when the trace reaches it. At 1394-1418,1421-1515 the decoder filters conflicting parent links and removes DFS back edges, sufficient for acyclicity. At 2013-2083 it checks constructor tests and all operands of equality/distinct. A decoded graph remains a candidate until native replay. sym/bundle.rs:452-506 folds empty tags in auxiliary matches and error terms. sym/encoder/mod.rs:2180-2193 and sym/sexpr.rs:1138-1148 gate unsupported remaining tag functions and entity literal scalars. sym/solver.rs:316-389, sym/session.rs:819-890 and sym/sexpr.rs:248-309,1088-1135 track string and quoted-symbol states before treating a semicolon as a comment. Doubled quotes preserve string state. sym/session.rs:96-149,1556-1586 separates solver reason-unknown and strict assumption parsing from a successful proof. Finding R2-08.

### R2-09 — Bucket-product state cardinality can wrap

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: sym/encoder/parikh.rs:L693-L724,L757-L764.
- **Mechanism**: The public constructor uses `num_base_states * r` and `q * r + b` in usize arithmetic. Neither conversion checks representability.
- **Minimal Counterexample**: Supply num_base_states=usize::MAX/2+1, initial=0, empty accepting and edge slices, and two disjoint intervals [0,0] and [1,1]. No large allocation is needed. The mathematical product has usize::MAX+1 states. The constructor panics with overflow checking or reports num_states=0 with initial_state=1 in wrapping arithmetic.
- **Principled Fix**: Check the product before constructing IDs and return a structured cardinality error. The checked product also bounds q*r+b for in-range q and b.

### R2-10 — Linear leaf projection counts node visits but omits dictionary costs

- **Severity**: P3-Paper-Math-Gap
- **Status**: VERIFIED
- **Location**: crates/dogwood-owl/src/perimeter.rs:L2781-L2799,L2802-L2829,L2833-L2848,L2966-L2986.
- **Mechanism**: The traversal memoizes (node, sign), bounding visits. The implementation also constructs a `BTreeSet<&str>` and searches/inserts into ordered maps for each distinct name, including `polarities.get(leaf_id.as_str())`. Treating every such operation as one step omits ordered comparisons.
- **Minimal Counterexample**: A balanced conjunction with k distinct atomic temporal leaves and Θ(k) nodes yields k successful ordered-map searches in the replacement pass. Even for unit-cost interned-name comparisons, the sum of search depths is Ω(k log k) for fixed B-tree node capacity. Real strings can add common-prefix comparison costs.
- **Principled Fix**: State a linear node-visit bound plus collection and term-construction costs. Intern names into dense indices and memoize by node identity to claim expected linear time with a specified representation.

### Checkpoint: Track 9 (perimeter, exemptions, quotas and CLI)

Checked-OK. crates/dogwood-owl/src/perimeter.rs:362-469,949-1131,2327-2374,2577-2679,2781-2946,2961-3032. Existential variables replace all occurrences of one bipolar leaf within the projected rule with one variable. Occurrences in the real permit/forbid decision stay coupled to the actual trace. In the full-shadow branch, unexempted reachability is queried first. Only a global exclusion permits the separate Info branch. After solving with a fixed bipolar assignment, only a global exclusion blocks that assignment, and exhausting the retry budget yields Unknown. At 1714-1867,3794-3845 trace the effective allow target and candidate trusted attributes, including the exclusion of context.output from discovery. crates/dogwood-symcc/src/queries.rs:4353-4449,6906-6998,7093-7103,7290-7301 distinguishes bounded search, prefix obligations and clock-sensitive replay. All uses of the shared global-proof predicate inherit R2-04. The algorithm avoids enumerating 2^k formulas during projection. R2-10 concerns the narrower worst-case running-time claim.
 
### R2-11 — Theorem 5's window-independent search depth excludes ordinary multi-state cycles

- **Severity**: P3-Paper-Math-Gap
- **Status**: VERIFIED (algorithmic depth claim for the stated monitor family)
- **Location**: docs/specs/math-model.md:L268-L276; crates/dogwood-symcc/src/encoder/clock_monitor.rs:L6432-L6462.
- **Mechanism**: `if !letter.can_be_history || branch.post_ctrl != *pre_ctrl { return None; }` permits acceleration only on one control-state self-loop. An inductiveness check after exhausting the worklist cannot shorten a shortest accepting path.
- **Minimal Counterexample**: In the monitor IR use a start proposition, a binary proposition p, StrictTicks, and an accepting endpoint at elapsed time W from the last start. Express the endpoint by “start formerly within W, and no start formerly within W−1”. After the start require at every position a previous position within 1 and p different from previous p. A past since with start as its right operand enforces this invariant on the intervening suffix. Ages are integral, so every suffix step costs exactly one tick. The stored previous p toggles on every step. Every accepting suffix needs W ordinary transitions, none eligible for the macro. Histories before the last start cannot shorten this suffix. This concerns search depth, independent of any false verdict.
- **Principled Fix**: Give the acceleration lemma for eligible self-loops with an explicit speedup bound. Retain termination or a budgeted Unknown as the general statement. A larger theorem requires acceleration of eligible multi-state cycles with all intermediate guards preserved.

### R2-12 — Parikh reconstruction discards edge identity for accepted duplicate IDs

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: crates/dogwood-symcc/src/encoder/parikh.rs:L36-L50,L109-L138,L247-L265,L1208-L1245.
- **Mechanism**: Encoding and reconstruction index flows by position. Validation accepts duplicate user IDs. The final mapping emits `trail_ids.push(edge.id)`, while the public weight decoder rejects duplicates.
- **Minimal Counterexample**: One initial/accepting state, one nonempty age interval, two self-loops with id=7 and weights +1 and −1, no delay restriction. Under Nondecreasing and budget 1 both flows (1,0) and (0,1) are feasible. Both return Exact([7]). The signed results are different and compute_trail_weights returns None on either list. The ambiguity occurs on genuine satisfying flows.
- **Principled Fix**: Require unique IDs in common validation, or retain edge indices in the exact witness and derive human-visible IDs separately.


### R2-13 — Overflow bypasses the Parikh invalid-flow check before the budget decision

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: crates/dogwood-symcc/src/encoder/parikh.rs:L89-L97,L805-L807,L839-L865,L878-L916,L1010-L1018.
- **Mechanism**: The result contract calls OverBudget a valid connected flow. On `total_events.checked_add(flow)` failure the function immediately returns `OverBudget { total_events: u128::MAX }`, before conservation, acceptance and connectivity checks.
- **Minimal Counterexample**: Two states, initial and only accepting state 0. Put two valid self-loops with different IDs on unreachable state 1 in the same bucket, with input flows [u128::MAX, 1]. The graph has no trail from 0. The second addition returns OverBudget, including an inexact total, instead of InvalidFlow. This is a public library input, outside the encoder's u64 model budget.
- **Principled Fix**: Return a distinguished unrepresentable-input error on checked-add failure. Keep OverBudget for validated flow with an exactly representable length.


### R2-14 — A replay record with zero decisions certifies a projected Allow witness

- **Severity**: P1-Precision-or-API
- **Status**: VERIFIED
- **Location**: crates/dogwood-owl/src/sa/enhancements.rs:L320-L329,L345-L359,L379-L389; docs/specs/math-model.md:L529-L534.
- **Mechanism**: The admission test for an Allow witness explicitly accepts `w.verdicts.is_empty()` when the status is VerifiedReplay. A status for a replay by itself cannot identify a terminal Allow decision.
- **Minimal Counterexample**: Call project_cond_to_may with a complete Cond result, an unbounded proof scope, no nontrivial static axes and one VerifiedIrreducible TOP cube. Give the cube a witness labelled VerifiedReplay with an empty verdict vector. The predicate returns true and the projected cube retains VerifiedIrreducible. These public/serialized inputs contain zero Allow verdicts. This defect concerns validation of evidence at the public projection boundary.
- **Principled Fix**: Require a recorded Allow for the appropriate side and terminal decision. Carry a validated residual-witness type, or mark the projection uncertified when that information is absent.

