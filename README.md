# `blackboard_sat` (v42)

Zero-dependency Rust SAT solver, stateless multi-core engine, and standalone algebraic logical compiler combining a **Restart-to-Top Fixpoint Reduction Ladder (`src/reduce.rs`)** with a zero-backjumping **Stateless Reduce–Factor–Split + 3-Tier SWAR Leaf Engine (`src/rfs.rs`)**, strict `O(T * (n + m + L))` linear space (`TrackingAlloc`), machine-independent `MemCost` (`work-v12-a`) accounting, an interactive **Pilot** strategy workbench (`--pilot` / `--pilot-solo`), and machine-verified Rocq/Coq soundness (`spec/BlackboardSpec.v`).

## Quick Start & CLI Usage

```bash
# Verify Rocq/Coq specification (258 Qed., 0 Admitted., 0 Axiom)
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

## Core Program Blueprint

Blackboard-SAT runs a policy that chooses a sound action at each decision point.

$$
\pi(F,H,B) \longrightarrow A
$$

* **F** is the current compacted formula, the logical state of the subtree.
* **H** is explicitly accounted strategic history, such as the productivity of recent SCC calls.
* **B** is the remaining computational budget.
* **A** is a justified rewrite, normalization step, exact partition or terminal decision procedure. A policy may also stop and report an open result.

Two visits to the same formula can legitimately choose different actions. For example, one policy might spend its budget on SCC analysis after productive recent calls. Another might compact and split immediately. History and budget influence the choice. Neither supplies evidence for a logical inference. The kernel checks the transformation or partition and retains the chronological lift information needed to reconstruct witnesses. Exploratory restrictions carry separate status and cannot establish a verdict for the unrestricted input on their own.

Pilot expresses policies directly. The native solver implements a particular policy with a restart-to-top reduction ladder, component factoring and parallel scheduling. Its pure formula-based splitter retains the narrower interface described below. Strategy history belongs to the controller and does not introduce a persistent assignment trail or global learned-clause database.

### Native reduction and partition schedule (`T0 + L + S`)

Underneath all algebraic and probing passes, the solver is a **stateless, formula-as-memory rewrite + disjoint partition machine** operating on `(F, U)` — the current compacted CNF `F` paired with a chronological model-lifting stack `U`. There is **no persistent trail**, **no backjumping**, and **no global learned-clause database**: the compacted `Formula` itself is both the learned state for the current subtree and the **only interface** between reduction and branching.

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

- **The irreducible core is `T0 + S` (`--ladder none`).** Every pass in `L` is an independent accelerator reorderable/ablatable via `--ladder`, and any pure-`&Formula` partitioning policy can be swapped via `--split`.
- **Tier 0 (`T0`) guarantees:** `run_tier0_to_fixpoint` + `unit_and_equiv_reduce` is an idempotent normalizer that runs physical unit/equivalence compaction (ELS), materializes `GlobalBlackboard` binaries with 1-step binary resolution, runs level-0 2WL+BIG unit propagation, and collapses 2-SAT Tarjan SCCs. On `Continue`, `F` is **unit-free, equivalence-collapsed, tautology-free, binary-deduplicated, and 2-SAT-SCC-closed**.
- **Parallel execution** shares immutable formulas and schedules sibling branches and disconnected components across workers. A SAT hit can cancel work, so visited nodes can depend on scheduling.

## Architecture & Module Map

- **Regime I — Restart-to-Top Reduction Ladder (`src/reduce.rs`)**
  - **Tier 0 (`t0`)**: Unit propagation, 2-SAT SCC (`src/prop/binary.rs`), physical Unit/ELS compaction (`O(L)`), and one-way BIG failed-literal probing (`oneway_fl`, `src/oneway_bin.rs`).
  - **Tier 1 (`xor`, `amo`, `amk`)**: Single-domain algebraic closure — GF(2) XOR RREF (`src/prop/xor.rs`), AMO/EO packing (`src/prop/amo.rs`), and Sinz/Totalizer At-Most-`k` `CardStab` extraction (`src/amk.rs`).
  - **Tier 2 (`t2`)**: Cross-algebraic pure-entailment closure (`EO -> XOR`, `XOR3 + bin`, `AMO + bin`, `AMO + XOR`, `CardStab` stabilizers).
  - **Tier 3**: Profiled deduction and equisatisfiable contractions gated by per-pass `DeltaMask` monotonicity tracking:
    - One-way BIG subsumption, strengthening, and 2-hop transitive reduction (`src/oneway_bin.rs`).
    - 64-bit signature forward subsumption and asymmetric SSR (`src/subsumption.rs`).
    - Structural gate hashing (`src/gates.rs`, root-only).
    - **Multi-Depth Wavefront Probing & SAT Captures (`src/fl_probe.rs`)**: Constant-reach FSS gate (`--fl-reach <R|off>`, default `R = 75`; optional `--fl-metric effective` for `m2_eff`), depth-1 failed literals/backbone/equivs/HBR, selective DL v2, criticality-gated triple lookahead (depth 3), supercritical staircase wavefront dilemma (depths 4–6), and surviving-wave 2-SAT / Renamable-Horn SAT captures.
    - Binary-touch-filtered 3-order 2WL vivification (`src/vivify.rs`), root-only binary hyper-subsumption (`hbr_sub`), and level-0 Probe HBR (`probe_hbr` using `src/prop/cnf_2wl.rs`).
    - Pure literal elimination (`ple`), polarity-guided maximal autarky peeling (`src/autarky.rs`), bridge-protected gate-aware + bounded binary-side BVE (`bve`), blocked clause elimination (`bce`), and post-BVE 1-Var PR binary emission (`cpr`), logged chronologically on `UndoStack`.
  - **Tier 4 (`horn`)**: Polynomial Schaefer exit (`Horn`, `Dual-Horn`, and `O(L)` Aspvall `Renamable-Horn` in `src/prop/horn.rs`).
- **Regime II — Stateless Multi-Core Reduce–Factor–Split (`src/rfs.rs`, `src/rfs/leaf_stats.rs`)**
  - **Compile-time firewall**: `NodeScratch` type-isolates `GraphScratch`, `SplitScratch`, and `ReduceWorkspace`; every split rule sees strictly `(&Formula, &mut SplitScratch)`.
  - **Split rules (`--split`)**: `sp-cube4` (default: 1-separator Tarjan priority + 6-iter 1-RSB SP + exact 4-leaf Newton Kullmann-$\tau$ 2-ply beam + native 4-way/asym-3 cube-jumping), `sp-tau4`, `beam2-tau4` (`beam-tau2`), `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, and `vanilla-ms`.
  - **Work-stealing pool (`--threads N`)**: Pure `std::thread::scope` (`ParOrPool`) with bounded shallow-first stealing, stack-linked `LocalLift` chains, `AtomicBool` SAT cancellation, and root AND-component parallelism.
  - **3-Tier SWAR Leaf Solver (`--leaf-limit N`, max `22`)**: Evaluates up to `2^22` assignments via 8 top + 7 mid + 7 inner 128-bit SWAR masks, instrumented via `measured_leaf` (`src/rfs/leaf_stats.rs`).
  - **Opt-in SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`)**: Gentle-polarity + `T0` + FSS-gated `FL` surviving-wave SAT sniper (`BlackboardSpec.v` Section 26).
- **Regime III — Standalone Logical Compiler (`--compile`, `--compile-fast`, `--witness`, `--reconstruct`)**
  - Compiles any DIMACS CNF to a fixpoint and emits a densely compacted `1..=k` CNF paired with a self-contained `.undo` witness file (`WitnessFile`). `--reconstruct` lifts external solver models (SAT-Competition, MiniSat, or raw) back to verified original variables.
- **Regime IV — Accounting & Observatory (`src/work.rs`, `src/observatory.rs`, `scripts/analyze_observatory.py`)**
  - Orthogonal 13-counter `Work` vector (`work-v12-a`) collected locally per worker with zero hot-path atomics, supporting `Uniform`, `MemCost`, and `BusTraffic` cost models.
  - Zero-dependency JSONL Observatory (`obs-v1`) keyed by pure-Rust SHA-256 `formula_fingerprint` and deterministic structural `node_path` IDs (`"0"`, `"0.b1"`, `"0.b1.c0"`), plus `--replay` / `--strict-replay` / `--counterfactual`.
- **Interactive Pilot (`src/pilot.rs`, `src/pilot/program.rs`, `src/pilot/program/ast.rs`, `src/pilot/program/poly.rs`, `src/pilot/search.rs`, `src/pilot/selectors.rs`, `src/pilot/steps.rs`, `src/pilot/repl.rs`, `src/pilot_ops.rs`)**
  - Human and AI-driven mid-search workbench with compiled top-level statement AST, AND-component factoring (`factor recurse`), multi-literal cube partitions (`cubesplit @split:<rule>` & RUP-verified explicit covers), read-only `probe { ... }` sandboxes, candidate-model verification (`try-model`), search-wide `restart` & `portfolio --keep-tables`, cached occurrence lists & degree introspection, direct polynomial exits (`solve-2sat`, `solve-horn`), ER/BVA/ITE/bridge/resolution/HBR/RUP/symmetry operators, macros (`macro`, `repeat`, `if`, `while`, `for`, `let`, `try`, `set`/`get`, `scratch[]`/`table.NAME[]`, `after` hooks, `@top-*`, bitwise ops & `hash`), and `ready`-framed NDJSON (`--json`).
  - **Solo mode** (`--pilot-solo` or `solo on`) disables native scoring and fallback search. Use `eval-var` to inspect a decision or `eval-seq` to run a partial or complete policy. See [Solo flight](PILOT_MANUAL.md#solo-flight-in-v37-b) for branch accounting, explicit leaf solving and residuals.

## How `MemCost` Billing Works (`work-v12-a`)

Every solver pass accumulates a raw `Work` vector locally (zero atomics on the hot path), which maps deterministically to `MemCost`:

```text
cost = 2*clause_scans + 8*clause_jumps + 4*map_probes + 4*watch_visits + 2*literal_writes + 2*scc_vertices + 2*scc_edges
      + literal_reads + binary_edges + trail_pushes + trail_pops + word_ops + bytes_copied/64
```

For macro sweeps, compare semantic work against native Rust loops with `cargo test --test native_equivalence -- --nocapture`. Use fuel and elapsed time to diagnose interpreter overhead. See the [v42 accounting guide](WORK_V12.md) for the operation model, limitations and checks. [Pilot v42](PILOT_MANUAL.md#pilot-v42-and-work-v12-a) reports both the raw vector and the combined cost. The solver and policy draw from the same budget. Use `cutoff-cost N` in Solo.

The Coq development covers carry conservation, admissibility at a budget boundary, checkpoint composition and erasure of instrumentation for cost-independent steps. Section 32g covers restart soundness under the stated transformation obligations. These proofs concern the specification. Rust instrumentation has separate tests.

### Tier 0 walkthrough

For `p cnf 4 3` with clauses `1 2 0`, `2 3 0`, `3 4 0`, both `pass t0` and the [Pilot normalization recipe](PILOT_MANUAL.md#v37-o--programming-tier-0) give SAT in **227 MemCost**.

| Work | Count | Cost |
|---|---:|---:|
| Clause scans for compaction, graph construction and dynamic scan | 3 + 3 + 3 | 18 |
| Binary hash probes | 12 | 48 |
| Literal reads from compaction and graph construction | 6 + 6 | 12 |
| Literal writes to the residual and implication adjacency | 6 + 6 | 24 |
| SCC vertices and edges | 8 + 6 | 28 |
| Word operations including the binary existence check | 88 | 88 |
| Logical copies including scratch and model storage | 606 bytes | 9 |

The other counters are zero. The byte term is rounded once for the aggregate. Every active reduction pass meters its own work directly; `run_metered_pass` asserts loudly instead of falling back to a 1x linear scan.

`work-v12-a` separates header checks, streamed clauses, indexed clauses and map probes. It instruments all reduction passes (XOR, AMO/EO packing, AM-k, Tier-2 cross-algebra, gate hashing/detection, PLE, autarky, BVE, BCE, HBR subsumption, probe HBR, CPR, Horn/Aspvall, and FL setup/FSS gate), meters native RFS component factoring, compaction, active-var checks, and articulation DFS, removes double-counted selector scans, and bills ordered map/set/sort work across selectors. This is a machine-independent cost model, not a hardware instruction or allocator trace. Recompute totals before comparing runs across accounting versions.

## Formal Verification (`spec/BlackboardSpec.v`)

- `spec/BlackboardSpec.v` can be checked with `coqc`. **`258 Qed.`, `0 Admitted.`, `0 Axiom`** (Sections 1–32, covering Tier-0/1/2/3 entailment, BVE/BCE/Autarky equisatisfiability, DL v2, Monien–Speckenmeyer partitions, Depth-3 Triple Lookahead, Supercritical Wavefront Dilemmas Depths 4–6, Surviving-Wave 2-SAT / Renamable-Horn SAT Captures, BIG collapse bounds, Directed Percolation Energy, Parameter-Bounded Recursion Complexity, the Supercritical Ratchet Collapse Theorem, 2-Ply 4-Way / Asymmetric-3 Cube-Jumping Partitions, SAT-Seeking Lightning-Rod Sniper soundness, **Pilot policy-independent soundness ($\pi(F, H, B) \to A$) & extended partitions (`eqsplit`, `xorsplit`, `clausesplit`, `choicesplit` with ALO precondition)**, **programmable Tier-0 normalization & `big_acyclic` no-cycle/pure-literal-SAT theorems**, **verified `sym-break` orbit lex-leader prefix equisatisfiability & `mode=compact` equivalence**, **`work-v12-a` streaming-carry conservation & checkpoint billing invariance**, **Section 31 conflict-driven trail-clause entailment & refutation-tree UNSAT soundness**, and **Section 32 `v40` expressiveness primitives: disjoint AND-component factoring & UNSAT short-circuit, multi-literal cube-cover & RUP verifier soundness, read-only `probe` SAT/failed-literal soundness, `try-model` soundness, and `restart` soundness**).
- Compare extracted oracle traces against Rust (`requires ocamlopt`):
  ```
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

| Size (Instances) | `--fl-reach off` `CacheTicks` | **`--fl-reach 75` `CacheTicks`** | **Work Ratio** | `--fl-reach off` Wall | **`--fl-reach 75` Wall** | **Wall Ratio** |
|---|---:|---:|---:|---:|---:|---:|
| `n = 150` (8 inst) | `46,088,967` | **`35,820,375`** | **`0.777×`** | `196.9ms` | **`162.2ms`** | **`0.824×`** |
| `n = 175` (8 inst) | `107,029,172` | **`72,734,452`** | **`0.680×`** | `444.2ms` | **`341.2ms`** | **`0.768×`** |
| `n = 200` (8 inst) | `450,317,673` | **`302,856,317`** | **`0.673×`** | `1,860.3ms` | **`1,367.5ms`** | **`0.735×`** |
| `n = 225` (6 inst) | `684,710,779` | **`463,945,543`** | **`0.678×`** | `2,851.1ms` | **`1,884.5ms`** | **`0.661×`** |
| `n = 250` (4 inst) | `2,113,039,282` | **`1,371,657,284`** | **`0.649×`** | `7,939.1ms` | **`5,726.5ms`** | **`0.721×`** |

### 5. v36 Opt-In SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`)

| Config | `--sat-rod` | SAT Snipes | SAT `CacheTicks` | SAT Wall | UNSAT `n=185` | UNSAT `n=210` | All-20 `CacheTicks` | All-20 Wall |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `--threads 1` | `8` | `3/10` | `0.351×` | `0.412×` | `1.101×` T | `1.033×` T | `0.614×` | `0.663×` |
| `--threads 1` | **`16`** | **`5/10`** | **`0.286×`** | **`0.328×`** | `1.201×` T | **`1.072×`** T | **`0.573×`** | **`0.615×`** |
| `--threads 2` | **`16`** | **`5/10`** | **`0.644×`** | **`0.773×`** | `1.206×` ms | **`1.076×`** ms | **`0.863×`** | **`0.944×`** |
| `--threads 4` *(2-core VM)* | **`16`** | `4/10` | `0.647×` | `0.791×` | `1.163×` ms | `1.092×` ms | `0.865×` | `0.947×` |

## Testing

```bash
cargo test --release
python3 scripts/audit_v36.py --trials 100
python3 scripts/test_eval_collection.py -v
python3 scripts/check_meter.py
python3 scripts/work_guard.py target/release/blackboard_sat --calibrate
```

Integration test suites in `tests/`: `accounting.rs`, `leaf_v37e.rs`, `pilot_primitives.rs`, `pilot_solo.rs`, `pilot_flight.rs`, `pilot_adaptive.rs`, `pilot_has_and_splits.rs`, `pilot_fl_local.rs`, `pilot_let_try.rs`, `pilot_predicates.rs`, `pilot_selectors.rs`, `pilot_v37a.rs`, `pilot_v37b.rs`, `pilot_v37c.rs`, `pilot_v37d.rs`, `pilot_v37g.rs`, `pilot_v37h.rs`, `pilot_v37i.rs`, `pilot_v38.rs`, `pilot_v39.rs`, `pilot_v40.rs`, `reduction_and_soundness.rs`.

## Changelog

### v42 · Locality-aware work accounting

See [work-v12-a](WORK_V12.md) for the counter migration, checkpoint boundary and calibration commands.

### v41-b · Complete pass instrumentation, native/Pilot parity, and selector calibration

Revision `work-v11-b` (`Pilot-v41-b-work-v11-b` checkpoints) retains the eleven `Work` counters and prices while closing the remaining unbilled native kernels and selector distortions:
- **No silent linear-scan fallbacks:** All reduction passes (`WatchedXor`, `WatchedAmo`, `extract_amk_counters`, `run_tier2_cross_algebra`, `binary_hyper_subsumption`, `probe_hbr_level0`, `gate_structural_hash`/`detect_gate`, `pure_literal_elim`, `polarity_autarky_elim`, `mass_bounded_var_elim`, `blocked_clause_elim`, `HornExit`, `cpr_emit_one_pr_binary`, and `fl_probe` setup/FSS gate) meter their real work directly, and `run_metered_pass` fails loudly with an assertion if any executed pass emits zero work.
- **Native-vs-Pilot parity:** `ArticulationScratch::compute_cut_balance`, native RFS component factoring (`has_multiple_components`, `split_connected_components`), `compact_active_vars`, and active-variable leaf/bailout gates are metered with exact Observatory conservation and deterministic 1/2/4-thread agreement. `scripts/check_meter.py` now checks `src/lit.rs` outside `Formula`/`MeteredFormula`/`MeteredClause`.
- **Selector calibration:** Eliminates redundant `transform_work` double-billing on AMO/EO and self-metered selectors, adds empty-binary fast exits, meters ordered map/set/sort work and `DiscoveryLimit` checks in `@top-bridge`, `@top-xor3`/`@top-xor3-miss`, `@top-bva`, `@top-sim-eq`, `@top-cut-var`, and `@top-wave*`, and replaces the per-pair inner `BTreeMap` in `@top-er` with a fixed `[usize; 4]` table.

### v41-a · Pair discovery and learning from child work

The accounting family remains work-v11. Revision `work-v11-a` preserves all eleven dimensions and prices and changes the events charged during pair discovery. Compare measurements only within one exact revision. Pilot exposes per-child raw work and cumulative replay overhead. See the [example](PILOT_MANUAL.md#reading-child-work-and-replay-overhead) and the [paired calibration tests](scripts/work_guard.py).

### v41 · Metered execution and unified policy budgets

The [new accounting version](WORK_V11.md) retires static split-rule pricing and adds measured verification, propagation, discovery and array work. Pilot checks final costs after solving, merging components and executing hooks. The JSON and checkpoint formats changed. [Old baselines](baselines/work-v10/README.md) remain available for reproduction. Re-run benchmark inputs under the same version and model before comparing costs.


### v40-a · Complete native cube partitions and Pilot search tools

**Recheck prior UNSAT results from Pilot policies using native cube partitions wider than 64 children.** The old queue could omit a satisfying branch. Pilot now covers the entire partition and shares MS prefixes across queued siblings.

The [Pilot v40-a guide](PILOT_MANUAL.md#pilot-v40-a) covers full decision feedback, compact component IDs and witness lifting, configurable fuel and resume, active-variable table operations and incremental candidate flips with full model verification. Accounting stays on `work-v10`. Rebaseline policies that inspect components or use the new operations. Resume older checkpoint files with their original binary.

### v40 · Expressiveness Completeness: AND-Factoring, Cube Partitions, Read-Only `probe { ... }`, `try-model`, Restarts & Poly Exits (`work-v10`, Coq Section 32)

The [Pilot manual](PILOT_MANUAL.md#v40--expressiveness-completeness-and-factoring-cube-partitions-read-only-probe---try-model-restarts--poly-exits-work-v10) closes the seven remaining strategy-expressiveness gaps with honest `work-v10` metering (`Pilot-v40-work-v10` checkpoints) and Coq Section 32 proofs of the underlying rules (`254 Qed.`, `0 Admitted.`, `0 Axiom`): iterative AND-component factoring (`factor recurse NAME [after HOOK]`, `components`) with disjoint witness merging, UNSAT short-circuiting, and checkpoint parity; multi-literal cube partitions (`cubesplit @split:<rule>` and DPLL+RUP-verified explicit cube covers); composable read-only `probe { ... }` sandboxes (`probe_status`, `probe_*_after`, strict read/write separation, and parent-verified SAT shortcut); $O(L)$ candidate-model exits (`try-model scratch|table ...`, `model_unsat`, `model_first_unsat`); lazily cached occurrence lists & variable degrees (`var_pos_deg`, `var_neg_deg`, `var_bin_deg`, `lit_occ_count`, `lit_occ_clause`); search-wide `restart` (preserving `table.*`/`search.*` with post-restart checkpoint replay) and `portfolio --keep-tables`; and algebraic/ergonomic completeness (`binding_len`/`binding_lit`, bitwise `& | ^ << >>` + 52-bit SplitMix64 `hash`, recoverable metered `del-clause --rup`, and direct polynomial `is_2sat`/`solve-2sat` & `is_horn`/`solve-horn` exits).

### v39 · Full-DSL Message Passing, Conflict-Driven Learning Over Stateless RFS, `work-v9` & Coq Section 31

The [Pilot manual](PILOT_MANUAL.md#v39--full-dsl-message-passing--conflict-driven-learning-over-stateless-rfs-work-v9) introduces honestly metered $O(1)$ dense arrays (`scratch[]` node-local, `table.NAME[]` search-global and checkpoint-persisted), factor-graph & decision-trail introspection (`num_vars`, `clause_count`, `unit_count`, `clause_len`, `clause_lit`, `unit_lit`, cached `var_active`, `var`/`lit`, `lit_var`, `lit_sign`, `abs`, `isqrt`, `path_depth`, `path_lit`, `last_child_lit`, `last_child_var`), upgraded `after` hooks (`table.*`, `int`, `for` loops), budget-governed loops (up to `65,536` iterations, separate `262,144` compute fuel pool, empty-range support, mutable `int` accumulators directly usable in guards), `work-v9` / `Pilot-v39-work-v9` checkpoints, and Coq Section 31 (`240 Qed.`, `0 Admitted.`, `0 Axiom`) certifying trail-conflict clause entailment and conflict-driven refutation soundness — enabling pure-Pilot Belief Propagation (`BP-Decide`), Conflict-Driven VSIDS + Phase Saving (`Pilot-VSIDS`), and integer UCB1 bandits directly in macros.

### v38.1 · Pilot Ergonomics, Uncapped Metered Registers, Rich Hooks & `sym-break auto`

The [Pilot manual](PILOT_MANUAL.md#v381--uncapped-metered-registers-rich-hooks-else-try-symbolic-params--sym-break-auto) covers uncapped metered `path`/`search` register banks (linear CoW writes + B-tree lookup billing above 16 entries, arbitrary non-negative indices), richer `after` hooks (`or`, parentheses, `{ set ... ; set ... }` multi-assignment arms), inline right-recursive `else if` / `else try` chains and `{ ... }` statement blocks, symbolic macro parameters (`@selector`, identifiers) and `sweep-param --budget=TICKS`, metered automatic symmetry discovery (`sym-break auto` with $k$-cycles and block mirrors, plus `@top-sym`), `sym-break` composition guidelines, `audit-work` support after `portfolio`, harmonized JSON output schemas, and zero-warning `coqc` builds (`Pilot-v38.1-work-v8`).

### v38 · Certified Pilot Language, Compiled AST, `work-v8`, Coq Sections 27–30 & Modular Pilot

Consolidates the `v37-a` through `v37-u` Pilot macro language development into `main` with full formal certification. The [Pilot manual](PILOT_MANUAL.md#v38--compiled-ast-work-v8-and-coq-certification) details the compiled top-level statement AST (`src/pilot/program/ast.rs`), bound-EO ALO re-verification for `choicesplit`, eager hook and indexed-`get` validation, `work-v8` scan/window reconciliations, Coq Sections 27–30 (`233 Qed.`), and the modular refactoring of `src/pilot.rs`.

### v37-u · Learning during search

The [Pilot manual](PILOT_MANUAL.md#v37-u--learning-during-search) shows how to store policy measurements, update indexed scores from child work and inspect strategy changes with `inspect-learning` (originally released under `work-v7`).

### v37-t · Registers and child feedback

The [Pilot manual](PILOT_MANUAL.md#v37-t--registers-and-child-feedback) covers bounded path and search registers, post-child policies, and path or formula alignment.

### v37-s · Adaptive sweeps and paired diagnostics

The [Pilot manual](PILOT_MANUAL.md#v37-s--adaptive-sweeps-and-paired-diagnostics) covers last-step metrics, SCC history suffixes, early active-variable tests, filtered native traces and paired search diagnostics.

### v37-r · Resampling and decision traces

The [Pilot manual](PILOT_MANUAL.md#v37-r--resampling-and-decision-traces) covers selective residual caches, SCC retry clocks, bounded traces and collection scores with cutoffs.

### v37-q · Comparing search policies

The [Pilot manual](PILOT_MANUAL.md#v37-q--comparing-search-policies) shows how to cache residual counts, choose SCC actions with arithmetic and Boolean guards, and compare complete policies across collections.

### v37-p · Adaptive normalization

The [Pilot manual](PILOT_MANUAL.md#v37-p--adaptive-normalization) covers conditional recipes, implication graph checks, normalization counters, rolling SCC history and isolated comparisons.

### v37-o · Programmable Tier 0

Use [Pilot normalization recipes](PILOT_MANUAL.md#v37-o--programming-tier-0) to compose compaction and SCC fixpoints, or omit individual stages for experiments.

### v37-n · Bounded programs and compact symmetry chains

The [Pilot manual](PILOT_MANUAL.md#v37-n--bounded-programs-and-compact-symmetry-chains) covers checked integer bindings, bounded loops, verified compact symmetry chains, cached liveness, fallback diagnostics and adaptive policy counters.

### v37-m · Compact & block-strided `sym-break`

The [Pilot manual](PILOT_MANUAL.md#v37-m--compact-and-block-strided-sym-break) adds `blocks=COUNTxSTRIDE [skip=K]` template expansion, `mode=compact` (enforcing zero helper variables, auto-capping to at most 8 comparisons, and failing cleanly when binary exclusions are absent), and fail-fast `prefix=K` bounds validation before multiset sorting. Pilot validates block bounds before expansion. Only recoverable target or verification failures before any move or binding write in the attempted step can trigger `else`.

### v37-l · Lexical bindings, liveness checks and pre-commit `try`

The [Pilot manual](PILOT_MANUAL.md#v37-l--lexical-bindings-liveness-checks-and-pre-commit-try) adds `let NAME = EXPR`, the `active NAME_OR_ID` condition predicate, `try STEP else FALLBACK`, and `choicesplit` support for bound exactly-one handles (`@smallest-eo`, `@tightest-eo`). Bindings are lexically scoped per node, failed pre-commit attempts keep all spent ticks without refunds, and tick/depth cutoffs always punch through `try`.

### v37-k · Adaptive Solo search

The [Pilot manual](PILOT_MANUAL.md#v37-k--adaptive-budgets-portfolios-and-verified-symmetry) covers remaining-budget predicates, open residual statistics, `portfolio --stats --keep=INDEX:NAME`, `sample-total` and `sym-break`. Pilot verifies proposed variable cycles against the current CNF before applying a lexicographic symmetry constraint.

### v37-j · Budgeted discovery and flight diagnostics

See the [Pilot manual](PILOT_MANUAL.md#v37-j--budgeted-discovery-and-flight-diagnostics) for wave and BVA trial limits, cutoff attribution, `portfolio --stats`, checkpoint coverage and `audit-work`.

### v37-i · Work-v5 accounting

See the [Pilot accounting guide](PILOT_MANUAL.md#v37-i--reconciling-work-v5) for predicate costs, structural discovery, cone remapping and profile reconciliation. Recompute older baselines and use the original solver for older checkpoints.

### v37-h · Adaptive policies and accounting

The [Pilot manual](PILOT_MANUAL.md#v37-h--adaptive-policies-and-accounting) covers reusable structural measurements, range portfolios and budget schedules, arithmetic guards, rolling probe history, and ordered choice splits. Use the current build for new checkpoints. Pilot reports additional scratch, memory and word operations under the `work-v7` model (unified `extended = true` predicate billing, unified `Profile::bill` selector & cache-hit billing, and `fl-local cone` lift-back writes).

### v37-g · Adaptive Solo search

See the [Pilot manual](PILOT_MANUAL.md#v37-g--adaptive-solo-search) for budgeted portfolios, probing metrics, cone and cut measurements, group selectors, multiway `choicesplit`, and cost profiles. The disk format changed to preserve multiway frontiers and profiling counters.

### v37-f · Locally-Scoped Failed-Literal Probing (`fl-local`) & Multi-Level FL Caching

- Added `fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]` for locally-scoped depth-1 failed-literal probing in both REPL and `seq`/`eval-seq`/Solo/`while` policies:
  - **`cands` mode (default):** restricts candidate variables to the `hops`-radius neighborhood around seed variables while running full-formula 2WL UP (catching global cascades triggered by local seeds).
  - **`cone` mode:** extracts the compact induced `hops`-hop sub-formula `C_local ⊆ F`, builds watchlists strictly on `O(|C_local|)` clauses, and imports published facts into `F` with `UndoStack` witness lifting. A local contradiction proves UNSAT. SAT requires a witness for the parent formula.
- Local probe statistics separate selected candidates, actual probes and polarities, and distinguish transient binary implications from published and retained clauses.
- Documented multi-level FL probing tiers (`pass oneway_fl`, `pass fl1`, `pass dl` [depth 2 + criticality-gated depth 3 + wavefront dilemma depths 4..=6], `pass fl`) and warm-cache comma-ladder invocation (`pass fl1,dl` vs separate `pass fl1 ; pass dl`).
- Updated `.pilotcp` checkpoint format header to `Pilot-v37-f-work-v4` and added `tests/pilot_fl_local.rs`.
- See the [Pilot manual](PILOT_MANUAL.md#v37-f--locally-scoped-failed-literal-probing-fl-local-and-multi-level-fl) for full syntax, soundness rules, and `work-v4` billing.

### v37-e · Portable Selector Guards, Structural Recursion & Full Selector Suite

- Added compound boolean predicates (`and`, `or`, `not`/`!`, parentheses), inline `else if` chains, and selector availability guards (`has @SELECTOR` / `!has @SELECTOR`) with up-front AST validation, left-to-right short-circuiting, with per-formula selector caching (invalidated on formula mutation) so guarded probes never double-count or zero-count `selector_ticks`.
- Generalized recursive policy branching to structural splits: `eqsplit <v1> <v2> recurse NAME`, `xorsplit <v1> <v2> [v3 ...] recurse NAME`, and `clausesplit <l1> [l2 ...] recurse NAME`, with full witness lifting and `.pilotcp` (`Pilot-v37-e-work-v4`) checkpoint persistence.
- Added `while [N] EXPR do STEP` conditional fixpoint loops, `noop`, and `lits`/`max_len`/`m4`/`avg_len` condition metrics.
- Added 11 new symbolic selectors (`@top-jw`, `@top-bal-var`, `@top-big-var`, `@top-bve-var`, `@top-bve-shrink`, `@top-cut-var`, `@top-eq`, `@top-sim-eq`, `@top-xor3`, `@top-xor3-miss`, `@split:<rule>`) with proportional `work-v4` discovery billing, unit-literal safety on BVE selectors, and strict progress filtering on complete XOR3 triples.
- See the [Pilot manual](PILOT_MANUAL.md#v37-e--selector-guards-structural-recursion-and-full-selector-suite) for full syntax, billing rules, and portable Solo macro examples.

### v37-d · Adaptive Solo policies

- Parameterize recursive policies and compare combinations with `sweep-param`.
- Budget selector and combined work, change decision depth, and branch on recent conflicts or cumulative costs.
- Save and restore Solo checkpoints across sessions. Resume timing now reports both cumulative and per-command durations.
- See the [Pilot manual](PILOT_MANUAL.md#v37-d--adaptive-solo-policies) for commands and examples.

### v37-c · Solo search results and checkpoints

- Evaluate a policy with `eval-seq --model`, then inspect, verify or save its assignment.
- Save the Solo frontier at a tick cutoff with `checkpoint NAME` and continue with `resume NAME EXTRA_TICKS`.
- Reverse ranked literal polarity with `-@top-var`, `-@top-wave-var` or `-@top-wave`.
- Compare `selector_ticks` separately from solver work and inspect the `by_depth` profile. See the [Pilot manual](PILOT_MANUAL.md#v37-c--finishing-and-resuming-a-solo-flight) for examples and limitations.

### v37-b · `CacheTicks` Accounting Fixes & `--pilot-solo` Mode
- **`CacheTicks` (`work-v4`) P0 fixes (`src/rfs.rs`, `src/rfs/leaf_stats.rs`, `src/reduce.rs`, `src/oneway_bin.rs`, `src/subsumption.rs`, `src/vivify.rs`, `src/prop/cnf_2wl.rs`, `src/prop/xor.rs`):**
  - Fixed SWAR leaf over-counting: `partition_leaf_vars_greedy` now bills contiguous 8-byte `(u32, u32)` tuple streaming per 64-byte cache line via `bytes_copied` instead of 1 `word_ops` per `(step, candidate, clause)` tuple (**8×** reduction); `bit_leaf_inner` drops 2 redundant cold `clause_visits` charges and duplicate scalar `u8` shift `mask_unions`; `measured_leaf` bills `clause_checks` at `(clause_checks + 3) / 4`. Documented `estimate_leaf_work` (`legacy_ticks`) as a worst-case no-sieve upper bound.
  - Eliminated double-counting in `run_metered_pass`: `unit_and_equiv_reduce` meters `clause_visits`/`literal_reads`/`literal_writes` directly, and the 1× fallback clause scan runs only when no direct pass writer (`T0`, `XOR`, `ProbeHbr`) or engine scratch delta (`fl_probe`, `oneway`, `subsumption`, `vivify`) fired.
  - Added `pub work: Work` deltas to `OnewayBinScratch`, `SubsumptionScratch`, `VivifyScratch`, and `Cnf2WL` (folded into `pass_tier3_probe_hbr`), and flushed `rref_word_ops` on the memory-budget skip early return in `src/prop/xor.rs`.
  - Added regression tests in `tests/accounting.rs` verifying non-double-counted `pass_tier0_up_scc`, fair SWAR leaf early-exit/partition billing, and proportional `oneway_bin`/`subsumption` work.
- **Pilot Solo Mode (`--pilot-solo`, `src/main.rs`, `src/pilot.rs`, `src/pilot/program.rs`, `src/pilot/search.rs`):**
  - Added `--pilot-solo` CLI flag (both direct and `--replay` modes) and REPL `solo [on|off]` toggle.
  - Closed all 7 implicit RFS autopilot fallbacks (`solve`, `auto`/`autopilot`, `Search::finish` without `Finish::Leaf`, `Search::evaluate` root/policy exit without finish, one-shot `eval-var`, and non-recursive `eval-seq`).
  - Added first-class partial termination with `incomplete`, `stop_reason`, `open_branches`, and `residual` summary (`vars`, `clauses`, `lits`, `bins`, `max_len`, `depth`, `ticks`) in both JSON and text `eval-seq` output, returning `INCOMPLETE`/`UNKNOWN` (or `CUTOFF`/`STOPPED` on limits) instead of `UNSAT`.
  - Added `tests/pilot_solo.rs` covering partial root macros, recursive macros without `solve-leaf`, explicit `solve`/`auto` rejection, `eval-var` boundaries, cutoffs, complete `solve-leaf` trees, and REPL toggling.

### v37-a · Pilot Suite, Deterministic Work Counts & Leaf Instrumentation (previous branch)
- **Pilot Fixes & Collection Runs:** Added `scripts/eval_collection.py` for batch policy evaluation over CNFs and replayed nodes (`--policy`, `--replay`, `--depth`, geometric mean CacheTicks ratio, win rate, five largest regressions; see [PILOT_MANUAL.md](PILOT_MANUAL.md#7-evaluating-a-collection)). Hardened `explain` error handling, strict `--rup` checking (`T0_VERIFIED` vs. `RUP`), and optional `m2_eff` binary metric filtering.
- **Stable Rankings & Repeatable Work Counts:** Wave and balanced wave rankings consider up to 32 high-degree variables; BVA/bridge rankings use fixed 128-pair shortlists. Pilot rejects inactive variables in assumptions and probes. Ordered traversal for cardinality merge targets and overlapping subsumption candidates ensures repeatable single-thread work counts.
- **Programmable Pilot Openings:** Named macros (`macro NAME = STEPS`), `expand-seq` previews, bounded/fixpoint `repeat`, metric-gated `if ... then ... else`, and symbolic `@top-*` selectors (see [scripts/choose.pilot](scripts/choose.pilot) and [PILOT_MANUAL.md](PILOT_MANUAL.md#8-programming-a-search-opening-in-v37-c)).
- **Recursive Pilot Search:** Named strategy recursion on both children of a decision (`split LITERAL recurse NAME`) with depth guards, shared cutoffs, and `policy_nodes`/`policy_splits`/`leaf_calls`/`native_calls` counters (see [scripts/recursive.pilot](scripts/recursive.pilot) and [PILOT_MANUAL.md](PILOT_MANUAL.md#9-recursive-search-in-v37-d)).
- **Leaf Instrumentation & Threshold Experiments:** Real block visits, sieve eliminations, early breaks, and packed op counters in `LeafStats` alongside `--root-leaf`, [scripts/adaptive-leaf.pilot](scripts/adaptive-leaf.pilot), and [scripts/bench_leaf.py](scripts/bench_leaf.py) (see [PILOT_MANUAL.md](PILOT_MANUAL.md#10-measuring-leaf-work-in-v37-e)).

### Earlier Releases
- **v36.1**: Epoch-wrap scratch clearing, full sibling-branch visitation in Pilot, `PARTIAL` verdict for unproven manual covers, `work-v2` accounting, single-worker cooperative `--cutoff N`, AND-component `space_closed` preservation, and `obs-v1` append-order consistency.
- **v36**: Audited `SpCube4` credit-assignment overlaps, added mild 4-clause-aware scoring, and introduced opt-in `--sat-rod <N|ballistic|off>` sniper (`spec/BlackboardSpec.v` Section 26; `186 Qed.`).
- **v35**: Added Interactive Pilot (`--pilot`), `PILOT_MANUAL.md`, `ready`-framed NDJSON `--json` mode, deterministic `BTreeMap` grouping in `amk.rs`/`prop/xor.rs`.
- **v34**: Promoted FSS constant-reach `fl` gate (`--fl-reach 75`, cutting random 3-SAT `CacheTicks` by 22.3%–35.1%).
- **v33**: Added machine-independent `Work` vector (`work-v1`), JSONL Observatory (`obs-v1`), `--replay`/`--counterfactual`, and `scripts/analyze_observatory.py`.
- **v32**: File-boundary UNSAT round-trip soundness, lazy `O(k)` `SplitBranchCursor`, XOR RREF memory cap, global `ThreadBudget`, reserve-before-build `ParOrPool`, exact AND-component `space_closed`, and `ReduceStopReason`.
- **v31**: Promoted pure-`&Formula` `SpCube4` default splitter (`-24.7%` nodes on 42-inst suite, `-31.3%` 1T / `-35.7%` 4T on `n = 250`).
- **v30**: Standalone Logical Compiler (`--compile`, `--compile-fast`, `--witness`, `--reconstruct`).
- **v29**: Stateless multi-core work-stealing RFS (`ParOrPool`, `3.83×` on 4 cores at `n = 250` UNSAT).
- **v28–v22**: `UpBig` splitter, 3-tier SWAR `bit_leaf_solve`, DL v2, selective triple lookahead, supercritical staircase dilemma, surviving-wave SAT captures, `DeltaMask` gating, and pure-`&Formula` firewall.
