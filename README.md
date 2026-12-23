# `blackboard_sat` (v26)

Zero-dependency Rust SAT solver and algebraic kernelizer combining a **Restart-to-Top Fixpoint Reduction Ladder (`src/reduce.rs`)** with an explicit, zero-backjumping, zero-lookahead **Reduce-Factor-Split + Bit-Parallel Leaf Engine (`src/rfs.rs`)**, strict `O(P * (n + m + L))` linear space (`TrackingAlloc`), and Rocq-verified soundness (`spec/BlackboardSpec.v`).

## Core Program Blueprint (`T0 + L + S`)

Underneath all of the algebraic and probing passes, the solver is a **stateless, formula-as-memory rewrite + disjoint partition machine** operating on `(F, U)` — the current compacted CNF `F` paired with a chronological model-lifting stack `U`. There is **no persistent trail**, **no backjumping**, and **no global learned-clause database**: the compacted `Formula` itself is both the learned state for the current subtree and the **only interface** between reduction and branching.

```text
Solve_{L, S}(F):
  1. REDUCE to fixpoint on (F, B, U):
       a. Run Tier 0 normalizer T0 to fixpoint (UP + ELS + 2-SAT SCC + binary resolution).
       b. Sweep pluggable ladder L = [R_1, ..., R_k] with DeltaMask gating:
            - Monotone entailment rules (F |= Δ -> publish to B or shrink clauses in F)
            - Equisatisfiable contractions (F ≡_sat F' -> push local lift op onto U)
            - Polynomial Schaefer exits (XOR / AMO / Horn -> immediate SAT/UNSAT)
          Whenever any R_i makes progress with effect mask δ, restart to the top of L
          (skipping monotone passes in O(1) when only clause deletions occurred).
  2. BASE CASES (optional exact shortcuts):
       - Leaf:   if active_vars(F) <= leaf_limit, decide F via SWAR truth-table evaluation.
       - Factor: if F disconnects into F_1 /\ ... /\ F_c, solve smallest-first and merge.
  3. SPLIT behind a compile-time firewall:
       - Query read-only, zero-lookahead rule S(F) -> {K_1, ..., K_d} (pairwise-disjoint
         cubes covering all models of F; S has zero access to B, ReduceScratch, or probes).
       - Recurse on F[K_i = true]; on first SAT(m), apply K_i and replay U in reverse.
```

- **The irreducible core is just `T0 + S` (`--ladder none`).** Every pass in `L` is an independent, pluggable accelerator that can be reordered or ablated at runtime via `--ladder`, and any zero-lookahead partitioning policy can be swapped in via `--split`.
- **What Tier 0 (`T0`) guarantees:** `run_tier0_to_fixpoint` + `unit_and_equiv_reduce` is an idempotent normal-form canonicalizer that runs physical unit/equivalence compaction (ELS), materializes `GlobalBlackboard` binaries into `F` with 1-step binary resolution (`(a \/ b) /\ (a \/ ~b) => a`, `(a \/ b) /\ (~a \/ ~b) => a <-> ~b`), runs level-0 2WL+BIG unit propagation, and collapses 2-SAT Tarjan SCCs. Whenever `T0` returns `Continue`, `F` is guaranteed to be **unit-free, equivalence-collapsed, tautology-free, binary-deduplicated, and 2-SAT-SCC-closed**.
- **Why the formula-as-interface trick works:** Any lemma learned inside a subtree (e.g. a depth-2 retained binary `(~x \/ r)` from Double Lookahead or a vivified shortening) is materialized by `T0` into `F` as a real short clause — automatically strengthening downstream passes and steering `S(F)` without heuristic coupling — and is automatically garbage-collected when that branch closes.

## Key Components

- **Regime I — Restart-to-Top Reduction Ladder (`src/reduce.rs`)**
  - **Tier 0 (`t0`)**: Unit propagation, 2-SAT SCC, physical Unit/ELS compaction (`O(L)`), and one-way BIG failed-literal probing (`oneway_fl`, `src/oneway_bin.rs`).
  - **Tier 1 (`xor`, `amo`, `amk`)**: Single-domain algebraic closure — GF(2) XOR RREF (`src/prop/xor.rs`), AMO/EO packing (`src/prop/amo.rs`), and Sinz/Totalizer At-Most-`k` `CardStab` extraction (`src/amk.rs`).
  - **Tier 2 (`t2`)**: Cross-algebraic pure-entailment closure (`EO -> XOR`, `XOR3 + bin`, `AMO + bin`, `AMO + XOR`, `CardStab` stabilizers).
  - **Tier 3**: Profiled deduction and mass-bounded equisatisfiable contractions, gated by per-pass `DeltaMask` monotonicity tracking (`DELTA_UNITS_EQUIVS`, `DELTA_NEW_BINS`, `DELTA_SHRUNK_OR_ADDED`, `DELTA_DELETED`):
    - One-way BIG subsumption, strengthening, and 2-hop transitive reduction (`oneway_bin`, `src/oneway_bin.rs`).
    - 64-bit signature forward subsumption and asymmetric self-subsuming resolution (`ssr`, `src/subsumption.rs`).
    - Structural gate hashing (`gate`, `src/gates.rs`, root-only).
    - **In-tree 2-clause-filtered Probing (`fl` = `fl1` + `dl`, `src/fl_probe.rs`)**: Depth-1 failed literals, backbone units, equivalences, transient in-pass HBR, zero-extra-UP 3-clause case-split deduction, **Selective Double Lookahead v2** (perturbed-frontier inner candidate ranking from newly shortened `3 -> 2` clauses, inner `(x, +y) \cap (x, -y)` backbone retention, depth-2 `I_2(x)` cross-polarity backbone/equivalence harvesting, and capped retained binaries; `MAX_DL_OUTER = 16`, `MAX_DL_INNER = 64`, `MAX_DL_PROPS = 150_000`), and **Criticality-Gated Selective Triple Lookahead (Depth-3)** (`BlackboardSpec.v` Section 18: escalates inside `F /\ x` whenever depth-2 retained `>= 1` level-1 unit, with level-2 retention, level-2 inner backbone retention, and root-return escalation; `MAX_TL_OUTER = 8`, `MAX_TL_MID = 20`, `MAX_TL_INNER = 40`, `MAX_TL_PROPS = 450_000`).
    - **Binary-touch-filtered 3-order 2WL Vivification (`vivify`, `src/vivify.rs`)**: Runs after `fl`, using 3 literal orders when `bin_touch >= 2`, leading with the binary-touching literal when `bin_touch == 1`, and 1 forward order otherwise.
    - Root-only binary hyper-subsumption (`hbr_sub`) and level-0 Probe HBR (`probe_hbr`).
    - Pure literal elimination (`ple`), `O(L)` polarity-guided maximal autarky peeling (`autarky`, `src/autarky.rs`), unbounded binary-side + gate-aware + **Chisel/Chalk Conservation-of-Mass BVE (`bve`, `--chalk-width W`)**, blocked clause elimination (`bce`, root-only), and post-BVE 1-Var PR binary emission (`cpr`, root-only), all with chronological `UndoStack` witness lifting.
  - **Tier 4 (`horn`)**: Polynomial Schaefer exit (`Horn`, `Dual-Horn`, and `O(L)` Aspvall `Renamable-Horn` in `src/prop/horn.rs`).
  - **`ReduceScratch` & `GlobalBlackboard::reset`**: Reusable per-thread linear-space scratch eliminating per-node heap churn.

- **Explicit Reduce-Factor-Split + Bit-Parallel Leaf Engine (`src/rfs.rs`, `--rfs`)**
  - **Zero persistent trail, zero backjumping, zero lookahead in branching**: Every node holds one explicit compacted `Formula` and lightweight monotonic `SubtreeFlags` (`has_xor`, `has_amo`), with exact `space_closed` (`sum 2^{-depth}`) progress tracking. `NodeScratch` type-isolates `GraphScratch`, `SplitScratch`, and `ReduceWorkspace` so split rules have zero compile-time access to reduction/probe state.
  - **Selectable zero-lookahead split portfolio (`SplitRule`, `--split`)**:
    - `asymm-ms` (default, v24): Asymmetric 2-clause Monien–Speckenmeyer perturbation product `(d(~a)+1)*(d(a)+d(~b)+1)` for `min_len == 2`, balanced product `sum (d(l)+1)*(d(~l)+1)` for `min_len >= 3`.
    - `sym-ms` (v22 baseline): Symmetric weighted-degree Monien–Speckenmeyer for all clause lengths.
    - `vanilla-ms` (control): Pure textbook Monien–Speckenmeyer on the first shortest active clause with zero degree heuristics.
  - **Bit-parallel SWAR leaf solver (`bit_leaf_solve`, `--leaf-limit N`, max 16)**: Evaluates all `2^k` assignments simultaneously in `u128` (`k <= 7`) or cache-hot `u64` chunks (`8 <= k <= 16`).
  - **Dynamic connected-component factoring**: Splits disconnected cores (`F = F_1 /\ ... /\ F_k`) smallest-first at every node.

- **Formal Verification (`spec/BlackboardSpec.v`, `SchaeferCalculus.v`)**
  - `spec/BlackboardSpec.v` verified cleanly with `coqc`: **`95 Qed.`, `0 Admitted.`, `0 Axiom`** (Sections 1–18, including DL v2 inner backbone retention & upgraded `I_k(x)` cross-polarity harvesting in Sections 16f–16g, Monien–Speckenmeyer exact partition/asymmetric shrinkage in Section 17, and Criticality-Gated Depth-3 Triple Lookahead soundness in Section 18).
  - Unit tests and brute-force differential fuzzing in `tests/reduction_and_soundness.rs` (`29` tests).

## Changelog

- **v26**:
  - Formalized DL v2 inner backbone & upgraded `I_k(x)` cross-polarity harvesting (`BlackboardSpec.v` Theorems 16f–16g) and **Criticality-Gated Selective Triple Lookahead (Depth-3)** (`BlackboardSpec.v` Section 18, Theorems 18a–18f; machine-verified `95 Qed., 0 Admitted., 0 Axiom`).
  - Tuned depth-3 criticality gate (`TL_MIN_RETAINED = 1`) and budget (`MAX_TL_OUTER = 8`, `MAX_TL_MID = 20`, `MAX_TL_INNER = 40`, `MAX_TL_PROPS = 450_000`) plus Theorem 18b level-2 inner backbone retention (`src/fl_probe.rs`), cutting 65-instance random 3-SAT (`n=150..200, alpha~4.27`) nodes by **-37.5%** vs v25 (`3758 -> 2347`, **-44.5%** vs v24) and runtime by **-31.8%** vs v25 (`22.39s -> 15.26s`, **-46.6%** vs v24) strictly behind the `reduce`/`split` firewall. Empirical random 3-SAT (`n=120..260, alpha~4.267`) UNSAT scaling: `1.0323^n` (`2^(n/21.81)`) nodes, `1.0413^n` (`2^(n/17.11)`) time, `O(n^1.22)` per-node work.
- **v25**:
  - Removed dead in-tree Check 1 CPR-unit `lit_occ` scan (`src/fl_probe.rs`), added monotonicity-aware per-pass `DeltaMask` gating and guarded tail Tier 0 flush (`src/reduce.rs`), and upgraded Selective Double Lookahead (`DL v2`) with perturbed-frontier inner candidate ranking, inner `(x, +y) \cap (x, -y)` backbone retention, and `I_2(x)` depth-2 cross-polarity harvesting — cutting 65-instance random 3-SAT (`n=150..200, alpha~4.27`) nodes by **-11.1%** (`4227 -> 3758`, **-13.7%** on `n=200`) and runtime by **-21.6%** (`28.55s -> 22.39s`).
  - Added zero-overhead runtime `--ladder <csv|default|none>` (`PassId` / `LadderSpec`, including split `fl1`/`dl`) and `--split <asymm-ms|sym-ms|vanilla-ms>` (`SplitRule`) CLI flags for zero-recompile ordering, ablation, and branching experiments.
- **v24**: Upgraded `pick_split` (`src/rfs.rs`) behind the `reduce`/`split` firewall to **Asymmetric Monien–Speckenmeyer 2-Clause Perturbation (`asymm_ms_2cl`)** (`(d(~a)+1)*(d(a)+d(~b)+1)` for `min_len == 2`, balanced product `sum (d(l)+1)*(d(~l)+1)` for `min_len >= 3`), and formalized Monien–Speckenmeyer exact partition, pairwise disjointness, 2-clause order invariance, and asymmetric branch shrinkage in `spec/BlackboardSpec.v` Section 17 (`84 Qed., 0 Admitted., 0 Axiom`). Cuts random 3-SAT `n=180` nodes by **-37.4%** (`158.1 -> 98.9`) and runtime by **-30.2%** (`490.5ms -> 342.3ms`) vs `v22` while keeping `split` strictly zero-lookahead and firewall-isolated.
- **v23**: Added **Depth-2 Blackboard Harvesting** behind the `reduce`/`split` firewall (`src/fl_probe.rs`, `spec/BlackboardSpec.v` Sections 16c–16e, `78 Qed.`): non-refuting Selective Double Lookahead probes now harvest zero-bloat cross-polarity backbone units (`Theorem 16d`) and equivalences (`Theorem 16e`) against cached depth-1 `I_1(~x)` plus capped depth-2 retained binaries `(~x \/ r)` (`MAX_DL_BINS = 128`, `Theorem 16c`) directly into `GlobalBlackboard` and in-pass `bin_adj` for Tier 0 ELS + 2-SCC harvesting, alongside transient in-pass 2-of-3 3-clause binary enrichment (`MAX_C3_BINS = 32`). Cuts random 3-SAT (`n=120..180, alpha=4.27`) nodes by ~9.2% and runtime by ~8.5% while keeping `src/rfs.rs` (`pick_split`) completely untouched.
- **v22**: Simplified `pick_split` in `src/rfs.rs` to pure Monien–Speckenmeyer shortest-clause splitting, removing the Exactly-One `d`-way clause-selection override and the Schaefer `BackdoorBrancher` split (along with unused `BackdoorBrancher`, `WatchedXor`, `WatchedAmo`, and `Trail` fields in `NodeScratch`). All algebraic and lookahead deduction remains strictly inside `REDUCE_LADDER`. Trade-off note: neutral-to-cleaner on random `k`-SAT and general CNF; may take more splits on near-Horn backdoor instances or `d`-way domain/coloring/PHP formulas where binary exclusion clauses outrank `d`-clauses by length.

## Build & Usage

```bash
# Verify Rocq specification (95 Qed., 0 Admitted.)
coqc spec/BlackboardSpec.v

# Run test suite (29 tests, unit + differential fuzzing)
cargo test --release
cargo build --release --bin blackboard_sat

# Reduce-Factor-Split + Bit-Parallel Leaf + Chisel/Chalk BVE
./target/release/blackboard_sat problem.cnf --rfs --leaf-limit 14 --chalk-width 4 --verify --stats

# Experiment with custom ladder orderings / ablations and split rules (zero recompile)
./target/release/blackboard_sat problem.cnf --rfs --ladder none --split vanilla-ms --verify --stats
./target/release/blackboard_sat problem.cnf --rfs --ladder oneway_fl,oneway_bin,ssr,fl,ple,horn --split asymm-ms --verify --stats

# Standalone algebraic preprocessor / kernelizer
./target/release/blackboard_sat problem.cnf --reduce-only --out reduced.cnf --verify
```
