# `blackboard_sat`

Zero-dependency Rust SAT solver, stateless multi-core engine, standalone algebraic logical compiler, and programmable **Pilot** tactic workbench—combining a **Restart-to-Top Fixpoint Reduction Ladder (`src/reduce.rs`)**, a zero-backjumping **Stateless Reduce–Factor–Split + 3-Tier SWAR Leaf Engine (`src/rfs.rs`)**, strict $O(T \cdot (n + m + L))$ linear space (`TrackingAlloc`), deterministic fuel budgeting (`fuel-v1`), and machine-verified Rocq/Coq soundness (`spec/BlackboardSpec.v`).

## Quick Start & CLI Usage

```bash
# Verify Rocq/Coq specification (0 Admitted., 0 Axiom)
coqc spec/BlackboardSpec.v

# Build and run the full Rust test suite
cargo check --all-targets
cargo test --release
cargo build --release --bin blackboard_sat

# Default stateless RFS solver (sp-cube4 splitter, single-core or multi-core)
./target/release/blackboard_sat problem.cnf --leaf-limit 14 --verify --stats
./target/release/blackboard_sat problem.cnf --threads 4 --leaf-limit 14 --verify --stats

# Opt-in SAT-seeking lightning-rod sniper (bounded pre-pass on 1T, integrated ParOrPool worker on >=2T)
./target/release/blackboard_sat problem.cnf --sat-rod 16 --verify --stats
./target/release/blackboard_sat problem.cnf --threads 4 --sat-rod 16 --verify --stats
./target/release/blackboard_sat problem.cnf --threads 4 --sat-rod ballistic --verify --stats

# Custom reduction ladders, split rules, and FSS gate controls (zero recompile)
./target/release/blackboard_sat problem.cnf --split sp-tau4 --verify --stats
./target/release/blackboard_sat problem.cnf --split beam2-tau4 --verify --stats
./target/release/blackboard_sat problem.cnf --split up-big --verify --stats
./target/release/blackboard_sat problem.cnf --ladder none --split big-ms --verify --stats
./target/release/blackboard_sat problem.cnf --fl-reach off --verify --stats
./target/release/blackboard_sat problem.cnf --fl-metric effective --verify --stats

# Standalone Logical Compiler pipeline with any external CDCL solver (e.g., CaDiCaL / MiniSat / Kissat)
./target/release/blackboard_sat hard.cnf --compile-fast --out compiled.cnf --witness hard.undo --verify
cadical -q compiled.cnf > solver.out
./target/release/blackboard_sat hard.cnf --reconstruct hard.undo solver.out --verify

# Full-fixpoint compiler mode (complete Tier 0-4 ladder before hand-off)
./target/release/blackboard_sat hard.cnf --compile --out compiled.cnf --witness hard.undo --verify

# Record a pass-level JSONL observatory trace and analyze offline
./target/release/blackboard_sat problem.cnf --observe trace.jsonl --obs-level passes --seed 42 --verify --stats
python3 scripts/analyze_observatory.py trace.jsonl
python3 scripts/analyze_observatory.py --compare trace_sp.jsonl trace_ms.jsonl

# Replay to a mid-search node (SHA-256 formula_hash verified at every hop) and run a counterfactual split
./target/release/blackboard_sat --replay problem.cnf trace.jsonl --at-node 0.b0 --strict-replay --out node_0b0.cnf --counterfactual --split vanilla-ms --verify

# Interactive Pilot from root or teleported mid-search node (see PILOT_MANUAL.md)
./target/release/blackboard_sat --pilot problem.cnf --leaf-limit 14
./target/release/blackboard_sat --pilot-solo problem.cnf --leaf-limit 14 --json
./target/release/blackboard_sat --pilot --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14
./target/release/blackboard_sat --pilot-solo --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14

# Run Pilot policy collection sweeps across CNFs or replayed nodes
python3 scripts/eval_collection.py --policy 'def-or1 @top-er ; pass t0' benchmarks/ > report.json
python3 scripts/eval_collection.py --policy 'pass t0' --replay problem.cnf trace.jsonl --depth 1
```

## Core Architecture: Kernel + Tactic Layer

Blackboard-SAT is organized like an LCF-style proof assistant: a **small, sound, stateless CNF kernel** paired with a **programmable tactic layer (Pilot)** and a **compiled default strategy (Native RFS)**.

1. **The Kernel (`Formula`, `UndoStack`, `GlobalBlackboard`, sound passes & partitions):**
   Underneath every solver mode is a **stateless, formula-as-memory rewrite and disjoint-partition machine** operating on `(F, U)`—the current compacted CNF `F` paired with a chronological model-lifting stack `U`. There is **no persistent trail**, **no backjumping**, and **no global learned-clause database**: the compacted `Formula` itself is both the learned state for the current subtree and the only interface between reduction and branching. Inside a node, `GlobalBlackboard` (`src/blackboard.rs`) acts as the shared level-0 entailment bus where algebraic propagators (2-SAT SCC, XOR, AMO, AMK, Horn, probing) publish globally entailed facts before compacting them back into `F`. Every rewrite, contraction, and partition preserves equisatisfiability and logs witness lifting in `U`, backed by `spec/BlackboardSpec.v`.
2. **Pilot (Tactic & Strategy Layer):**
   Pilot (`--pilot` / `--pilot-solo`) sits *above* the kernel. It composes sound kernel primitives—normalizers, algebraic passes, structural splits, symmetry breaking, read-only `probe { ... }` sandboxes, AND-component factoring, and polynomial exits—into interactive commands or reusable macro strategies. Because the kernel primitives are orthogonal, Pilot can even decompose `t0` or full RFS loops into macros for prototyping and strategy discovery; hot strategies that prove themselves can be graduated into native Rust.
3. **Native RFS (`T0 + L + S`):**
   The native solver is simply the **compiled default strategy** over the same kernel—zero interpreter overhead, work-stealing multi-core parallelism (`ParOrPool`), and a compile-time firewall ensuring split rules see strictly `(&Formula, &mut SplitScratch)`.

### Native Reduction and Partition Schedule (`T0 + L + S`)

```text
Solve_{L, S}(F):
  1. REDUCE to fixpoint on (F, B, U):
       a. Run Tier 0 normalizer T0 to fixpoint (UP + ELS + 2-SAT SCC + binary resolution).
       b. Sweep pluggable ladder L = [R_1, ..., R_k] with DeltaMask gating:
            - Monotone entailment rules (F |= Δ -> publish to B or shrink clauses in F)
            - Equisatisfiable contractions (F ≡_sat F' -> push local lift op onto U)
            - Polynomial Schaefer exits & surviving-wave SAT captures (XOR / AMO / 2-SAT / Renamable-Horn)
          Whenever any R_i makes progress with effect mask δ, restart to the top of L
          (skipping monotone passes in O(1) when only clause deletions occurred).
  2. BASE CASES (exact shortcuts):
       - Leaf:   if active_vars(F) <= leaf_limit, decide F via 3-tier SWAR truth-table evaluation (k <= 22).
       - Factor: if F disconnects into F_1 /\ ... /\ F_c, solve smallest-first (or in parallel) and merge.
  3. SPLIT behind a compile-time firewall:
       - Query pure-&Formula rule S(F) -> {K_1, ..., K_d} (pairwise-disjoint cubes covering
         all models of F; S has zero access to B, ReduceScratch, or probe telemetry).
       - Recurse (or offload sibling cubes to idle workers under --threads N) on F[K_i = true];
         on first SAT(m), apply K_i and replay U in reverse.
```

- **The irreducible core is `T0 + S` (`--ladder none`).** Every pass in `L` is an independent accelerator reorderable or ablatable via `--ladder`, and any pure-`&Formula` partitioning policy can be swapped via `--split`.
- **Tier 0 (`T0`) guarantees:** `run_tier0_to_fixpoint` + `unit_and_equiv_reduce` is an idempotent normalizer that runs physical unit/equivalence compaction (ELS), materializes `GlobalBlackboard` binaries with 1-step binary resolution, runs level-0 2WL+BIG unit propagation, and collapses 2-SAT Tarjan SCCs. On `Continue`, `F` is **unit-free, equivalence-collapsed, tautology-free, binary-deduplicated, and 2-SAT-SCC-closed**.
- **Parallel execution** shares immutable formulas and schedules sibling branches and disconnected components across workers. A SAT hit cancels sibling work via `AtomicBool`.

## Deterministic Fuel & Real Performance Measurement (`fuel-v1`)

Resource limits in Blackboard-SAT are split cleanly into two separate concerns:

- **Deterministic Fuel (`src/work.rs`, `fuel-v1`):** A single monotone `u64` tick counter (`Work { pub ticks: u64 }`) accumulated locally with zero hot-path atomics. Passes and Pilot steps charge coarse logical ticks at loop boundaries so `--cutoff`, `cutoff-cost N`, `try/else`, and checkpoint/replay are deterministic and reproducible. `Profile` in `src/pilot/flight.rs` attributes ticks by caller (pass, selector, or `macro:<name>`) for Observatory and JSON diagnostics.
- **Real Performance Measurement:** `ticks` is a deterministic safety fuse, **not** a CPU, cache, or allocator simulator. To compare real speed across solver configurations or Pilot strategies, measure **wall-clock time (`wall_ms`)**, **hardware retired instructions** (`perf stat -e instructions,cycles,cache-misses` on Linux), **peak memory (`TrackingAlloc::peak_bytes()`)**, and **search tree size (`nodes`, `splits`, `leaf_calls`)**.

## Architecture & Module Map

- **Regime I — Restart-to-Top Reduction Ladder (`src/reduce.rs`)**
  - **Tier 0 (`t0`)**: Unit propagation, 2-SAT SCC (`src/prop/binary.rs`), physical Unit/ELS compaction ($O(L)$), and one-way BIG failed-literal probing (`oneway_fl`, `src/oneway_bin.rs`).
  - **Tier 1 (`xor`, `amo`, `amk`)**: Single-domain algebraic closure—GF(2) XOR RREF (`src/prop/xor.rs`), AMO/EO packing (`src/prop/amo.rs`), and Sinz/Totalizer At-Most-$k$ `CardStab` extraction (`src/amk.rs`).
  - **Tier 2 (`t2`)**: Cross-algebraic pure-entailment closure (`EO -> XOR`, `XOR3 + bin`, `AMO + bin`, `AMO + XOR`, `CardStab` stabilizers).
  - **Tier 3**: Profiled deduction and equisatisfiable contractions gated by per-pass `DeltaMask` monotonicity tracking:
    - One-way BIG subsumption, strengthening, and 2-hop transitive reduction (`src/oneway_bin.rs`).
    - 64-bit signature forward subsumption and asymmetric SSR (`src/subsumption.rs`).
    - Structural gate hashing (`src/gates.rs`, root-only).
    - **Multi-Depth Wavefront Probing & SAT Captures (`src/fl_probe.rs`)**: Constant-reach FSS gate (`--fl-reach <R|off>`, default `R = 75`; optional `--fl-metric effective` for `m2_eff`), depth-1 failed literals/backbone/equivs/HBR, selective DL v2, criticality-gated triple lookahead (depth 3), supercritical staircase wavefront dilemma (depths 4–6), and surviving-wave 2-SAT / Renamable-Horn SAT captures.
    - Binary-touch-filtered 3-order 2WL vivification (`src/vivify.rs`), root-only binary hyper-subsumption (`hbr_sub`), and level-0 Probe HBR (`probe_hbr` using `src/prop/cnf_2wl.rs`).
    - Pure literal elimination (`ple`), polarity-guided maximal autarky peeling (`src/autarky.rs`), bridge-protected gate-aware + bounded binary-side BVE (`bve`), blocked clause elimination (`bce`), and post-BVE 1-Var PR binary emission (`cpr`), logged chronologically on `UndoStack`.
  - **Tier 4 (`horn`)**: Polynomial Schaefer exit (`Horn`, `Dual-Horn`, and $O(L)$ Aspvall `Renamable-Horn` in `src/prop/horn.rs`).
- **Regime II — Stateless Multi-Core Reduce–Factor–Split (`src/rfs.rs`, `src/rfs/leaf_stats.rs`)**
  - **Compile-time firewall**: `NodeScratch` type-isolates `GraphScratch`, `SplitScratch`, and `ReduceWorkspace`; every split rule sees strictly `(&Formula, &mut SplitScratch)`.
  - **Split rules (`--split`)**: `sp-cube4` (default: 1-separator Tarjan priority + 6-iter 1-RSB SP + exact 4-leaf Newton Kullmann-$\tau$ 2-ply beam + native 4-way/asym-3 cube-jumping), `sp-tau4`, `beam2-tau4` (`beam-tau2`), `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, and `vanilla-ms`.
  - **Work-stealing pool (`--threads N`)**: Pure `std::thread::scope` (`ParOrPool`) with bounded shallow-first stealing, stack-linked `LocalLift` chains, `AtomicBool` SAT cancellation, and root AND-component parallelism.
  - **3-Tier SWAR Leaf Solver (`--leaf-limit N`, max `22`)**: Evaluates up to $2^{22}$ assignments via 8 top + 7 mid + 7 inner 128-bit SWAR masks, instrumented via `measured_leaf` (`src/rfs/leaf_stats.rs`).
  - **Opt-in SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`)**: Gentle-polarity + `T0` + FSS-gated `FL` surviving-wave SAT sniper (`BlackboardSpec.v` Section 26).
- **Regime III — Standalone Logical Compiler (`--compile`, `--compile-fast`, `--witness`, `--reconstruct`)**
  - Compiles any DIMACS CNF to a fixpoint and emits a densely compacted `1..=k` CNF paired with a self-contained `.undo` witness file (`WitnessFile`). `--reconstruct` lifts external solver models (SAT-Competition, MiniSat, or raw) back to verified original variables.
- **Regime IV — Fuel & Observatory (`src/work.rs`, `src/observatory.rs`, `scripts/analyze_observatory.py`)**
  - Single-counter deterministic `Work { ticks: u64 }` (`fuel-v1`) collected locally per worker with zero hot-path atomics.
  - Zero-dependency JSONL Observatory (`obs-v1`) keyed by pure-Rust SHA-256 `formula_fingerprint` and deterministic structural `node_path` IDs (`"0"`, `"0.b1"`, `"0.b1.c0"`), plus `--replay` / `--strict-replay` / `--counterfactual`.
- **Interactive Pilot (`src/pilot.rs`, `src/pilot/program.rs`, `src/pilot/search.rs`, `src/pilot/selectors.rs`, `src/pilot/steps.rs`, `src/pilot/repl.rs`, `src/pilot_ops.rs`)**
  - Human and AI-driven mid-search tactic workbench with compiled top-level statement AST, AND-component factoring (`factor recurse`), multi-literal cube partitions (`cubesplit @split:<rule>` & RUP-verified explicit covers), read-only `probe { ... }` sandboxes, candidate-model verification (`try-model`), search-wide `restart` & `portfolio --keep-tables`, cached occurrence lists & degree introspection, direct polynomial exits (`solve-2sat`, `solve-horn`), ER/BVA/ITE/bridge/resolution/HBR/RUP/symmetry operators, macros (`macro`, `repeat`, `if`, `while`, `for`, `let`, `try`, `set`/`get`, `scratch[]`/`table.NAME[]`, `after` hooks, `@top-*`, bitwise ops & `hash`), and `ready`-framed NDJSON (`--json`).
  - **Solo mode** (`--pilot-solo` or `solo on`) disables native scoring and fallback search so Pilot strategies execute explicitly with `eval-var`, `eval-seq`, and `solve-leaf`. See `PILOT_MANUAL.md` for full syntax and examples.

## Formal Verification (`spec/BlackboardSpec.v`)

- `spec/BlackboardSpec.v` is machine-checked with `coqc` (**`0 Admitted.`, `0 Axiom`**), covering Tier-0/1/2/3 entailment, BVE/BCE/Autarky equisatisfiability, DL v2, Monien–Speckenmeyer partitions, Depth-3 Triple Lookahead, Supercritical Wavefront Dilemmas (Depths 4–6), Surviving-Wave 2-SAT / Renamable-Horn SAT Captures, BIG collapse bounds, Directed Percolation Energy, Parameter-Bounded Recursion Complexity, the Supercritical Ratchet Collapse Theorem, 2-Ply 4-Way / Asymmetric-3 Cube-Jumping Partitions, SAT-Seeking Lightning-Rod Sniper soundness, policy-independent Pilot soundness & extended partitions (`eqsplit`, `xorsplit`, `clausesplit`, `choicesplit` with ALO precondition), programmable Tier-0 normalization, verified `sym-break` orbit lex-leader prefix equisatisfiability, conflict-driven trail-clause entailment & refutation-tree UNSAT soundness, AND-component factoring, multi-literal cube-cover & RUP verifier soundness, read-only `probe` soundness, `try-model` soundness, and `restart` soundness.
- Compare extracted oracle traces against Rust (requires `ocamlopt`):
  ```bash
  (cd spec && ocamlopt -o /tmp/bb_oracle blackboard_oracle.mli blackboard_oracle.ml oracle_driver.ml)
  python3 spec/diff_fuzz.py
  ```

## Benchmarks (Historical Baselines)

### 1. v31 Split Rule Comparison (Random 3-SAT at $\alpha \approx 4.267$, `--leaf-limit 14`, 100% Verified)

| Suite | Rule | All Nodes | vs `up-big` | All Time | UNSAT AvgN | vs `up-big` | UNSAT AvgMs | MaxD |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 42-inst `n=150..225` (1T) | `up-big` (v28) | `2,559` | — | `8,374ms` | `80.8` | — | `249.5ms` | `13` |
| 42-inst `n=150..225` (1T) | `beam2-tau4` | `2,020` | `-21.1%` | **`6,399ms`** | `71.4` | `-11.6%` | `232.0ms` | `13` |
| 42-inst `n=150..225` (1T) | `sp-tau4` | `2,002` | `-21.8%` | `6,631ms` | `68.3` | `-15.4%` | `230.3ms` | `11` |
| 42-inst `n=150..225` (1T) | **`sp-cube4` (v31)** | **`1,928`** | **`-24.7%`** | `6,865ms` | **`63.1`** | **`-21.9%`** | **`220.8ms`** | **`8`** |
| Unseen 6-inst `n=250` (1T) | `up-big` (v28) | `1,980` | — | `9,748ms` | `404.0` | — | `1,944ms` | `13` |
| Unseen 6-inst `n=250` (1T) | `beam2-tau4` | `1,610` | `-18.7%` | `8,132ms` | `360.0` | `-10.9%` | `1,768ms` | `14` |
| Unseen 6-inst `n=250` (1T) | `sp-tau4` | `1,482` | `-25.2%` | `7,581ms` | `326.0` | `-19.3%` | `1,620ms` | `13` |
| Unseen 6-inst `n=250` (1T) | **`sp-cube4` (v31)** | **`1,361`** | **`-31.3%`** | **`7,524ms`** | **`298.2`** | **`-26.2%`** | **`1,595ms`** | **`10`** |
| Unseen 6-inst `n=250` (4T) | `up-big` (v28) | `2,025` | — | `2,606ms` | `404.0` | — | `505.7ms` | `13` |
| Unseen 6-inst `n=250` (4T) | **`sp-cube4` (v31)** | **`1,303`** | **`-35.7%`** | **`1,885ms`** | **`298.2`** | **`-26.2%`** | **`421.8ms`** | **`10`** |

### 2. Standalone Solver (v30 Structured & Multi-Core Baseline, `--leaf-limit 14`)

- **212-inst SATLIB (17 families, 1T, 6s timeout):** **`183/212` solved (`86.3%`), 0 errors, `53.9s` wall time**.
- **23-inst Synthetic Structured Suite:** `23/23` solved (`42` total nodes, `338.6ms`).

| Size | 1T | 2T | 4T | 4T Speedup (Eff.) | Nodes (1T / 4T) | `space_closed` | 4T Peak RAM |
|---|---:|---:|---:|---:|---:|---:|---:|
| `n = 200` (5 UNSAT) | `496.4ms` | `260.1ms` (`1.91×`) | **`139.1ms`** | **`3.57×` (89.2%)** | `102.6 / 102.6` | `1.000000` | `2.97 MB` |
| `n = 225` (4 UNSAT) | `1,028.4ms` | `529.4ms` (`1.94×`) | **`298.7ms`** | **`3.44×` (86.1%)** | `180.0 / 180.0` | `1.000000` | `3.39 MB` |
| `n = 250` (2 UNSAT) | `3,365.6ms` | `1,727.9ms` (`1.95×`) | **`878.7ms`** | **`3.83×` (95.8%)** | `489.0 / 489.0` | `1.000000` | `4.16 MB` |
| 65-inst R3SAT (`150..200`) | `9.62s` | `6.17s` (`1.56×`) | **`3.46s`** | **`2.78×`** (U `3.49×`) | `1518 / 1518` U | `1.000000` | `2.96 MB` |

### 3. Standalone Logical Compiler (`--compile-fast`) in Front of Conventional CDCL Solvers

173 clean DIMACS instances (`4s` timeout; 0 verification errors):

| Downstream CDCL Solver | Raw Solved | Raw Time | **`BB-Compile-Fast + Solver`** | **Time** | **PHP 6–13 Speedup** | **Alg-Struct Speedup** | **Overall** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **MiniSat 2.2.1** | `152/173` | `96.80s` | **`161/173`** (`+9`) | **`66.21s`** | **`668×`** (`3/9 -> 9/9`) | **`205×`** (`4/7 -> 7/7`) | **`1.46×`** |
| **CaDiCaL 1.7.4** | `152/173` | `104.15s` | **`162/173`** (`+10`) | **`72.05s`** | **`679×`** (`3/9 -> 9/9`) | **`233×`** (`4/7 -> 7/7`) | **`1.45×`** |
| **CryptoMiniSat5** | `150/173` | `125.25s` | **`159/173`** (`+9`) | **`87.51s`** | **`705×`** (`3/9 -> 9/9`) | **`205×`** (`4/7 -> 7/7`) | **`1.43×`** |

### 4. v34 FSS Constant-Reach `fl` Gate (`--fl-reach 75` vs. `--fl-reach off`)

| Size (Instances) | `--fl-reach off` Wall | **`--fl-reach 75` Wall** | **Wall Ratio** |
|---|---:|---:|---:|
| `n = 150` (8 inst) | `196.9ms` | **`162.2ms`** | **`0.824×`** |
| `n = 175` (8 inst) | `444.2ms` | **`341.2ms`** | **`0.768×`** |
| `n = 200` (8 inst) | `1,860.3ms` | **`1,367.5ms`** | **`0.735×`** |
| `n = 225` (6 inst) | `2,851.1ms` | **`1,884.5ms`** | **`0.661×`** |
| `n = 250` (4 inst) | `7,939.1ms` | **`5,726.5ms`** | **`0.721×`** |

### 5. v36 Opt-In SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`)

| Config | `--sat-rod` | SAT Snipes | SAT Wall | UNSAT `n=185` | UNSAT `n=210` | All-20 Wall |
|---|---|---:|---:|---:|---:|---:|
| `--threads 1` | `8` | `3/10` | `0.412×` | `1.101×` | `1.033×` | `0.663×` |
| `--threads 1` | **`16`** | **`5/10`** | **`0.328×`** | `1.201×` | **`1.072×`** | **`0.615×`** |
| `--threads 2` | **`16`** | **`5/10`** | **`0.773×`** | `1.206×` | **`1.076×`** | **`0.944×`** |
| `--threads 4` *(2-core VM)* | **`16`** | `4/10` | `0.791×` | `1.163×` | `1.092×` | `0.947×` |

## Testing

```bash
cargo test --release
python3 scripts/audit_v36.py --trials 100
python3 scripts/test_eval_collection.py --binary target/release/blackboard_sat
python3 scripts/work_guard.py target/release/blackboard_sat
```

## Changelog

### v43 · Kernel + Tactic Layer Reframing & `fuel-v1` Simplification

- Reframed the core architecture around a **stateless CNF rewrite & partition kernel** (`(F, U)` + `GlobalBlackboard`) with **Pilot** as the tactic/strategy layer and **Native RFS** as the compiled default strategy.
- Replaced the 13-counter `work-v12-a` abstract-machine cost model, byte-carry tracking, `CostModel` repricing, `Metered<T>`, raw-access inventory policing (`check_meter.py` / `raw_access.json`), and Pilot-vs-Rust parity tests (`native_equivalence.rs`) with a single monotone `u64` deterministic fuel counter (`fuel-v1`).
- Moved real performance evaluation to wall-clock time, hardware retired instructions (`perf stat -e instructions`), peak memory (`TrackingAlloc`), and tree size (`nodes`, `splits`, `leaf_calls`).

### Earlier Releases

- **v41–v42**: Historical multi-counter `work-v11` / `work-v12-a` accounting experiments (retired in v43 in favor of `fuel-v1`).
- **v40 / v40-a**: Expressiveness completeness—AND-component factoring (`factor recurse`), complete multi-literal cube partitions (`cubesplit`), read-only `probe { ... }` sandboxes, $O(L)$ `try-model`, cached occurrence lists/degrees, search-wide `restart` & `portfolio --keep-tables`, polynomial `solve-2sat`/`solve-horn` exits, and Coq Section 32.
- **v39**: Dense `scratch[]`/`table.NAME[]` arrays, factor-graph & decision-trail introspection, upgraded `after` hooks, budget-governed loops, and Coq Section 31 (enabling pure-Pilot `BP-Decide`, `Pilot-VSIDS`, and UCB1 bandits).
- **v38 / v38.1**: Compiled Pilot AST (`src/pilot/program/ast.rs`), uncapped register banks, `sym-break auto`, Coq Sections 27–30, and modular Pilot split.
- **v37-a – v37-u**: Full Pilot macro language, `--pilot-solo`, checkpoints/resume, `fl-local`, `let`/`active`/`try-else`, block-strided & compact `sym-break`, programmable Tier-0 recipes, and search-time learning.
- **v36 / v36.1**: Opt-in `--sat-rod` SAT-seeking sniper, `SpCube4` credit-assignment fixes, `PARTIAL` verdict for unproven covers, and `obs-v1` append-order consistency.
- **v35**: Interactive Pilot (`--pilot`), `PILOT_MANUAL.md`, and `ready`-framed NDJSON `--json` mode.
- **v34**: FSS constant-reach `fl` gate (`--fl-reach 75`).
- **v33**: JSONL Observatory (`obs-v1`), `--replay`/`--counterfactual`, and `scripts/analyze_observatory.py`.
- **v32**: File-boundary UNSAT round-trip soundness, lazy `O(k)` `SplitBranchCursor`, XOR RREF memory cap, global `ThreadBudget`, and `ReduceStopReason`.
- **v31**: Promoted pure-`&Formula` `SpCube4` default splitter.
- **v30**: Standalone Logical Compiler (`--compile`, `--compile-fast`, `--witness`, `--reconstruct`).
- **v29**: Stateless multi-core work-stealing RFS (`ParOrPool`, `3.83×` on 4 cores at `n = 250` UNSAT).
- **v28–v22**: `UpBig` splitter, 3-tier SWAR `bit_leaf_solve`, DL v2, selective triple lookahead, supercritical staircase dilemma, surviving-wave SAT captures, `DeltaMask` gating, and pure-`&Formula` firewall.
