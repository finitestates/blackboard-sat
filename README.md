# `blackboard_sat` (v37-e)

Zero-dependency Rust SAT solver, stateless multi-core engine, and standalone algebraic logical compiler combining a **Restart-to-Top Fixpoint Reduction Ladder (`src/reduce.rs`)** with a zero-backjumping **Stateless Reduce–Factor–Split + 3-Tier SWAR Leaf Engine (`src/rfs.rs`)**, strict `O(T * (n + m + L))` linear space (`TrackingAlloc`), and machine-verified Rocq/Coq soundness (`spec/BlackboardSpec.v`).

## v37-e · Leaf instrumentation and threshold experiments

Pilot now reports actual block visits, sieve eliminations, early termination and packed operations. The previous estimate remains available as `leaf.legacy_ticks`. For the optional `--root-leaf` shortcut, [adaptive policy](scripts/adaptive-leaf.pilot) and [benchmark](scripts/bench_leaf.py), see [section 10](PILOT_MANUAL.md#10-measuring-leaf-work-in-v37-e). Native defaults are unchanged.

## v37-d · Recursive Pilot search

Run a named strategy on both children of each decision. The [recursive example](scripts/recursive.pilot) uses T0 reduction, degree-based splitting and direct bit solving. See [section 9](PILOT_MANUAL.md#9-recursive-search-in-v37-d) for depth guards, shared cutoffs and search counters.

## v37-c · Programmable Pilot openings

Define named macros, preview concrete instructions with `expand-seq`, repeat steps to a bound or fixed point, and select a final two-way split using current formula metrics. See [section 8](PILOT_MANUAL.md#8-programming-a-search-opening-in-v37-c) and [the runnable policy](scripts/choose.pilot).

## v37-b · Stable rankings and repeatable work counts

- Wave and balanced wave rankings consider up to 32 high-degree variables. BVA and bridge rankings take a fixed shortlist of up to 128 pairs. Asking for a longer list preserves its prefix. Selectors still rerank after each formula change. Short previews can take more time than in v37-a.
- Pilot rejects inactive variables in assumptions and probes, including inside macros and explanations. An inactive variable occurs in neither a unit nor a remaining clause. Apply related assumptions together before reduction if they must refer to the original frame. An error discards the entire pending macro.
- Cardinality merge targets and overlapping subsumption candidates now use ordered traversal. Earlier scores can change. This change targets repeated single-thread work counts. Wall time and parallel scheduling can still vary.

## v37-a · Pilot fixes and collection runs

Use a single policy across CNFs or replayed nodes with Python 3 and the release binary.

```bash
cargo build --release --bin blackboard_sat
python3 scripts/eval_collection.py --policy 'def-or1 @top-er ; pass t0' benchmarks/ > report.json
python3 scripts/eval_collection.py --policy 'pass t0' --replay problem.cnf trace.jsonl --depth 1
```

The report includes per-case scores, selector discovery time, geometric mean of policy-to-baseline CacheTicks, win rate, and the five largest regressions. See [the Pilot manual](PILOT_MANUAL.md#7-evaluating-a-collection) for exclusions and options.

- `explain` rejects invalid or unavailable definitions and suppresses savings for incomplete or incompatible runs. A profile change clears cached baselines and rankings.
- Strict `--rup` only accepts unit-propagation conflicts and tautologies. Non-strict operations distinguish `T0_VERIFIED` from `RUP`. Clause checks now contribute to the opening cost.
- The optional effective binary metric filters recognized OR/AND definition edges. Raw binary count remains the default. Recompute affected v37 results before comparing these scores.

## v36.1 accounting and correctness changes

- Probe and search scratch buffers clear all retained epoch marks on wrap, including entries outside a smaller active formula.
- Pilot can visit every branch even when the displayed preview is truncated. A missing split plan produces an error. An unsuccessful manual search over an unproven cover returns `PARTIAL`. See [PILOT_MANUAL.md](PILOT_MANUAL.md) for scoring and navigation.
- `work-v2` charges logical payload lengths, branch restrictions, final T0 passes, SCC traversals and terminal XOR work. CacheTicks are a reproducible cost model with estimates for some operations. Add the raw counters before evaluating ticks to avoid rounding each delta separately. The benchmark tables below are historical. Collect fresh baselines before comparing costs with v36.1.
- `--cutoff N` uses one worker even with `--threads N` so all work draws on the same budget. Zero stops before dispatch. A positive cutoff is cooperative and a running operation can finish over budget. Omit the cutoff for parallel solving.
- Satisfied AND components preserve the union of their refuted space. A worker that finishes locally with outstanding offloads reports `delegated`. Cancellation reports `interrupted`. Use the footer for the run verdict. The `sat_rod` event distinguishes DFS visits and failed-literal attempts from RFS nodes.
- Observatory steps, exclusive `work_delta` counters and cumulative work share one append order. The analyzer checks the journal against the footer, labels pass and whole-run shares separately, and suppresses ratios for incomplete or incompatible traces. Count `work_delta` once even if a legacy alias such as `split_work` is present.

## Core Program Blueprint (`T0 + L + S`)

Underneath all of the algebraic and probing passes, the solver is a **stateless, formula-as-memory rewrite + disjoint partition machine** operating on `(F, U)` — the current compacted CNF `F` paired with a chronological model-lifting stack `U`. There is **no persistent trail**, **no backjumping**, and **no global learned-clause database**: the compacted `Formula` itself is both the learned state for the current subtree and the **only interface** between reduction and branching (the "corpus callosum").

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

- **The irreducible core is just `T0 + S` (`--ladder none`).** Every pass in `L` is an independent, pluggable accelerator that can be reordered or ablated at runtime via `--ladder`, and any pure-`&Formula` partitioning policy can be swapped in via `--split`.
- **What Tier 0 (`T0`) guarantees:** `run_tier0_to_fixpoint` + `unit_and_equiv_reduce` is an idempotent normal-form canonicalizer that runs physical unit/equivalence compaction (ELS), materializes `GlobalBlackboard` binaries into `F` with 1-step binary resolution (`(a \/ b) /\ (a \/ ~b) => a`, `(a \/ b) /\ (~a \/ ~b) => a <-> ~b`), runs level-0 2WL+BIG unit propagation, and collapses 2-SAT Tarjan SCCs. Whenever `T0` returns `Continue`, `F` is guaranteed to be **unit-free, equivalence-collapsed, tautology-free, binary-deduplicated, and 2-SAT-SCC-closed**.
- **Parallel execution** shares immutable formulas and schedules sibling branches and disconnected components across workers. A SAT hit can cancel work, so the set of visited nodes can depend on scheduling.

## Key Components

- **Regime I — Restart-to-Top Reduction Ladder (`src/reduce.rs`)**
  - **Tier 0 (`t0`)**: Unit propagation, 2-SAT SCC, physical Unit/ELS compaction (`O(L)`), and one-way BIG failed-literal probing (`oneway_fl`, `src/oneway_bin.rs`).
  - **Tier 1 (`xor`, `amo`, `amk`)**: Single-domain algebraic closure — GF(2) XOR RREF (`src/prop/xor.rs`), AMO/EO packing (`src/prop/amo.rs`), and Sinz/Totalizer At-Most-`k` `CardStab` extraction (`src/amk.rs`).
  - **Tier 2 (`t2`)**: Cross-algebraic pure-entailment closure (`EO -> XOR`, `XOR3 + bin`, `AMO + bin`, `AMO + XOR`, `CardStab` stabilizers).
  - **Tier 3**: Profiled deduction and equisatisfiable contractions, gated by per-pass `DeltaMask` monotonicity tracking and a root **low-structure discriminant** (switches in-tree reduction on pure expanders to fast `T0 + oneway_fl + fl + ple + autarky + horn` mode):
    - One-way BIG subsumption, strengthening, and 2-hop transitive reduction (`oneway_bin`, `src/oneway_bin.rs`).
    - 64-bit signature forward subsumption and asymmetric self-subsuming resolution (`ssr`, `src/subsumption.rs`).
    - Structural gate hashing (`gate`, `src/gates.rs`, root-only).
    - **Multi-Depth Wavefront Probing & SAT Captures (`fl` = `fl1` + `dl`, `src/fl_probe.rs`)**:
      - **Finite-Size-Scaling (FSS) Constant-Reach Gate (`fl_passes_fss_gate`, `--fl-reach <R|off>`, default `R = 75`)**: Skips `PassId::Fl` in subcritical flat water whenever the binary-clause deficit below the depth-5 staircase threshold exceeds the bounded depth 1..6 reach (`0.85 * n_active - m_2 > 75`, equivalently `alpha_2 < 0.85 - 75 / n_active`). Formulas with `n_active <= 88` always pass even at `m_2 = 0`.
      - Depth-1 failed literals, backbone units, equivalences, transient HBR, zero-extra-UP 3-clause case-split deduction.
      - **Selective Double Lookahead v2** (perturbed-frontier inner ranking, inner `(x, +y) \cap (x, -y)` backbone retention, depth-2 `I_2(x)` cross-polarity backbone/equiv harvesting, capped retained binaries).
      - **Criticality-Gated Triple Lookahead (Depth-3)** (`BlackboardSpec.v` Section 18) and **Supercritical Staircase Wavefront Dilemma (Depths 4–6)** (`BlackboardSpec.v` Sections 20, 22–24: parameter-bounded `O(1)`-call dive gated on wavefront binary-to-variable density `r = wf_bins / wf_vars >= 0.75 / 0.85 / 0.95`).
      - **Surviving-Wave Polynomial SAT Captures** (`BlackboardSpec.v` Section 21: `t3_fl_trail_sat`, `t3_fl_2sat_capture`, and `t3_fl_renhorn_capture` via Lewis/Aspvall 2-SAT renaming inversion — closing large structured/SAT instances in 0 splits).
    - **Binary-touch-filtered 3-order 2WL Vivification (`vivify`, `src/vivify.rs`)**.
    - Root-only binary hyper-subsumption (`hbr_sub`) and level-0 Probe HBR (`probe_hbr`).
    - Pure literal elimination (`ple`), `O(L)` polarity-guided maximal autarky peeling (`autarky`, `src/autarky.rs`), bridge-protected gate-aware + bounded binary-side BVE (`bve`), blocked clause elimination (`bce`, root-only), and post-BVE 1-Var PR binary emission (`cpr`, root-only), all logged chronologically on `UndoStack`.
  - **Tier 4 (`horn`)**: Polynomial Schaefer exit (`Horn`, `Dual-Horn`, and `O(L)` Aspvall `Renamable-Horn` in `src/prop/horn.rs`).
  - **`ReduceScratch` & `GlobalBlackboard::reset`**: Reusable per-worker linear-space scratch eliminating per-node heap churn.

- **Regime II — Stateless Multi-Core Reduce–Factor–Split (`src/rfs.rs`, default solver)**
  - **Compile-time firewall**: `NodeScratch` type-isolates `GraphScratch`, `SplitScratch`, and `ReduceWorkspace`; every split rule sees strictly `(&Formula, &mut SplitScratch)` with zero access to `GlobalBlackboard`, `ReduceScratch`, or lookahead probe telemetry.
  - **Selectable pure-`&Formula` split rules (`SplitRule`, `--split`)**:
    - `sp-cube4` (**default, v31/v36**): 1-separator Tarjan articulation-vertex priority (`min_side >= 4`) + 6-iteration pure-product **1-RSB Survey Propagation** (zero inner `exp`/`ln`) feeding dynamic SP clause tightness and contradiction pressure into read-only UP + 8-word bitset BIG transitive-closure dilemma + `8×8` shallow 2-ply micro-beam (`m_2 * 4 < active_vars`) scored by exact **4-leaf Newton Kullmann-$\tau$** (`kullmann_eff_red4`) with log-calibrated reductions + **native 4-way / asymmetric 3-branch disjoint cube-jumping** (`BlackboardSpec.v` Section 25).
    - `sp-tau4`: Same 1-RSB SP + 4-leaf Newton Kullmann-$\tau$ 2-ply beam with pure 2-way branching (no 4-way/asym-3 cube-jumping).
    - `beam2-tau4` (alias `beam-tau2`): Zero-SP `UpBig` + bitset BIG dilemma + `8×8` shallow 2-ply beam scored by exact 4-leaf Newton Kullmann-$\tau$.
    - `up-big` (v28 baseline): Top-32 static Full-BIG prefilter + read-only UP scoring `3 -> 1` unit cascades, BIG-welding transitive gain, and `/rem_vars` shrinkage, smooth 2-way `min_len == 3` splitting, and asymmetric heavy-first polarity (`>= 1.5x`).
    - `big-ms` (v27 zero-UP baseline), `polar-heavy` (always-heavier-first `big-ms`), `asymm-ms` (v24), `sym-ms` (v22), and `vanilla-ms` (textbook MS control).
  - **Stateless multi-core work-stealing (`solve_rfs_parallel`, `--threads N`)**: Pure `std::thread::scope` (`ParOrPool`) with bounded shallow-first stealing, lock-free hot-path recursion when saturated, zero-alloc stack-linked `LocalLift` chains materialized only on offload, instant `AtomicBool` SAT cancellation, and root AND-component parallelism. Zero overhead when `threads <= 1` or on 0-split algebraic solves.
  - **3-Tier Bit-Parallel SWAR Leaf Solver (`bit_leaf_solve`, `--leaf-limit N`, max `22`)**: Evaluates up to `2^22` assignments via 8 top + 7 mid + 7 inner 128-bit SWAR masks, with mid-reduction bailout once `active_vars <= leaf_limit`.
  - **Dynamic connected-component factoring**: Zero-allocation multi-component detection splitting disconnected cores (`F = F_1 /\ ... /\ F_k`) smallest-first at every node.
  - **Opt-in SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`, default `off`)**: Incomplete gentle-polarity (`max satisfied 3-clauses`) + `T0` + FSS-gated `FL` surviving-wave SAT sniper (`sat_rod_sniper_stoppable` / `solve_rfs_parallel_obs_with_rod`, `BlackboardSpec.v` Section 26). On `--threads 1`, runs as a bounded `N`-FL pre-pass before RFS; on `--threads >= 2`, runs on helper worker `0` inside `ParOrPool` concurrently with RFS (`pool.stop` cooperative cancellation), immediately joining the RFS work-stealing pool if a bounded budget misses, or firing diversified strikes continuously under `--sat-rod ballistic`.

- **Regime III — Standalone Logical Compiler / Preprocessor (`--compile`, `--compile-fast`, `--witness`, `--reconstruct`)**
  - Compiles any DIMACS CNF to a fixpoint: solves algebraic/Schaefer instances outright at level 0, or emits a densely compacted `1..=k` CNF (`Formula::compact_dense`) paired with a self-contained `.undo` witness file (`WitnessFile`).
  - Two profiles: `--compile` / `--reduce-only` (full fixpoint `ReduceConfig::full()`) and `--compile-fast` (`ReduceConfig::compiler_algebraic()`: full T0 + T1 XOR/AMO/AM-k + T2 Cross-Theory Exchange + Gate Hashing + PLE/Autarky/BVE/Horn without heavy deep FL/DL/TL, optimized as a CDCL front-end).
  - `--reconstruct <file.undo> <solver.out> [--verify]` parses SAT-Competition `v ... 0`, MiniSat `SAT\n...`, or raw literal outputs from any external solver and lifts them back to a verified model of the original variables.

- **Regime IV — Machine-Independent Computational Accounting & Observatory (`src/work.rs`, `src/observatory.rs`, `scripts/analyze_observatory.py`)**
  - **Raw `Work` vector (`work-v3`)**: Collects 11 cost counters locally per worker with zero atomics on the hot path (`literal_reads`, `literal_writes`, `binary_edges`, `watch_visits`, `clause_visits`, `scc_vertices`, `scc_edges`, `trail_pushes`, `trail_pops`, `word_ops`, `bytes_copied`), decoupled from internal `fl_probe` budgets. Supports retrospective evaluation across multiple abstract-machine cost models (`CostModel::Uniform`, `CostModel::CacheTicks`, `CostModel::MemTraffic`).
  - **Zero-dependency JSONL Observatory (`obs-v1`)**: Streams self-contained JSONL events (`run_header`, `node_enter`, `pass_end`, `factor_split`, `branch_split`, `leaf_solve`, `node_exit`, `run_footer`) keyed by pure-Rust SHA-256 `formula_fingerprint` and deterministic structural `node_path` IDs (`"0"`, `"0.b1"`, `"0.b1.c0"`) so matching nodes can be compared across schedules. Non-deterministic host measurements (`wall_ms`, `peak_live_bytes`, `peak_os_threads`) are isolated inside `host_telemetry` on `run_footer`.
  - **Deterministic Replay & Counterfactuals (`--replay`, `--at-node`, `--counterfactual`)**: Reconstructs the exact `Formula` at any `node_path` from `<orig.cnf>` + `<trace.jsonl>`, checking every available hash and distinguishing `reconstructed` from `fully_verified=true`. Use `--strict-replay` to require a recorded hash at every hop, optionally dumping the node CNF (`--out`) or running a counterfactual solve with an alternative `--split`, `--ladder`, or `--leaf-limit`.
  - **Offline Analyzer (`scripts/analyze_observatory.py`)**: Zero-dependency Python 3 stdlib analyzer reporting multi-machine work models, per-pass computational expenditure vs. mathematical yield & speculative retention rate, mathematical-clock percolation-cliff metrics (`active_vars` vs. cumulative `CacheTicks`), and `--compare <traceA.jsonl> <traceB.jsonl>` side-by-side diffs.

- **Formal Verification (`spec/BlackboardSpec.v`)**
  - `spec/BlackboardSpec.v` verified cleanly with `coqc`: **`186 Qed.`, `0 Admitted.`, `0 Axiom`** (Sections 1–26, covering Tier-0/1/2/3 entailment, BVE/BCE/Autarky equisatisfiability, DL v2, Monien–Speckenmeyer exact partitions, Depth-3 Triple Lookahead, Supercritical Wavefront Dilemmas Depths 4–6, Surviving-Wave 2-SAT / Renamable-Horn SAT Captures, Concrete BIG Bicycle/Pigeonhole-SCC/Closed-Core Collapse Bounds, Directed Percolation Energy `Lambda_BIG = E_perc / m_2`, Parameter-Bounded Recursion Complexity, the Supercritical Ratchet Collapse Theorem, 2-Ply 4-Way / Asymmetric-3 Disjoint Cube-Jumping Partitions, and SAT-Seeking Lightning-Rod Sniper Gentle-Polarity Clause-Density Drop, Basin-Capture Completeness & Parallel/Ballistic Race Soundness).
  - Rust regressions live in `tests/` and `src/fl_probe.rs`. The CLI and trace checks live in `scripts/audit_v36.py`.

## Benchmarks (v31)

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
- **212-inst SATLIB (17 families, 1T, 6s timeout):** **`183/212` solved (`86.3%`), 0 errors, `53.9s` wall time** — 100% solved on `phole`, `dubois`, `pret`, `aim`, `ssa`, `bf`, `jnh`, `ais`, `flat100`, `flat200`, `uf200`, `uuf200`, and `par8+par16` (`20/20`, max `364ms`).
- **23-inst Synthetic Structured Suite:** `23/23` solved (`42` total nodes, `338.6ms`).
- **Stateless Multi-Core Scaling (4-Core VM, Pure UNSAT Random 3-SAT, `up-big` baseline):**

| Size | 1T | 2T | 4T | 4T Speedup (Eff.) | Nodes (1T / 4T) | `space_closed` | 4T Peak RAM |
|---|---:|---:|---:|---:|---:|---:|---:|
| `n = 200` (5 UNSAT) | `496.4ms` | `260.1ms` (`1.91×`) | **`139.1ms`** | **`3.57×` (89.2%)** | `102.6 / 102.6` | `1.000000` | `2.97 MB` |
| `n = 225` (4 UNSAT) | `1,028.4ms` | `529.4ms` (`1.94×`) | **`298.7ms`** | **`3.44×` (86.1%)** | `180.0 / 180.0` | `1.000000` | `3.39 MB` |
| `n = 250` (2 UNSAT) | `3,365.6ms` | `1,727.9ms` (`1.95×`) | **`878.7ms`** | **`3.83×` (95.8%)** | `489.0 / 489.0` | `1.000000` | `4.16 MB` |
| 65-inst R3SAT (`150..200`) | `9.62s` | `6.17s` (`1.56×`) | **`3.46s`** | **`2.78×`** (U `3.49×`) | `1518 / 1518` U | `1.000000` | `2.96 MB` |

### 3. Standalone Logical Compiler (`--compile-fast`) in Front of Conventional CDCL Solvers
173 clean DIMACS instances (`phole` + PHP 10–13, Mutilated Chessboard, Tseitin, Urquhart, `dubois`, `pret`, `parity`, `ssa`, `bf`, `jnh`, `ais`, `logistics`, `blocks`, `qg`, `flat200`, `uf200`, `uuf200`, `r3-250`; 4s timeout; every SAT model reconstructed and verified against the original CNF with **0 errors**):

| Downstream CDCL Solver | Raw Solved | Raw Time | **`BB-Compile-Fast + Solver`** | **Time** | **PHP 6–13 Speedup** | **Alg-Struct Speedup** | **Overall** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **MiniSat 2.2.1** | `152/173` | `96.80s` | **`161/173`** (`+9`) | **`66.21s`** | **`668×`** (`3/9 -> 9/9`) | **`205×`** (`4/7 -> 7/7`) | **`1.46×`** |
| **CaDiCaL 1.7.4** | `152/173` | `104.15s` | **`162/173`** (`+10`) | **`72.05s`** | **`679×`** (`3/9 -> 9/9`) | **`233×`** (`4/7 -> 7/7`) | **`1.45×`** |
| **CryptoMiniSat5** | `150/173` | `125.25s` | **`159/173`** (`+9`) | **`87.51s`** | **`705×`** (`3/9 -> 9/9`) | **`205×`** (`4/7 -> 7/7`) | **`1.43×`** |

### 4. v34 Finite-Size-Scaling (FSS) Constant-Reach `fl` Gate (`--fl-reach 75` vs. `--fl-reach off`)
34-instance random 3-SAT scaling sweep at $\alpha \approx 4.267$ (`--threads 1 --leaf-limit 14 --verify`, `sp-cube4` default splitter):

| Size (Instances) | `--fl-reach off` (v33) `CacheTicks` | **`--fl-reach 75` (v34) `CacheTicks`** | **Work Ratio** | `--fl-reach off` Wall | **`--fl-reach 75` Wall** | **Wall Ratio** |
|---|---:|---:|---:|---:|---:|---:|
| `n = 150` (8 inst) | `46,088,967` | **`35,820,375`** | **`0.777×`** | `196.9ms` | **`162.2ms`** | **`0.824×`** |
| `n = 175` (8 inst) | `107,029,172` | **`72,734,452`** | **`0.680×`** | `444.2ms` | **`341.2ms`** | **`0.768×`** |
| `n = 200` (8 inst) | `450,317,673` | **`302,856,317`** | **`0.673×`** | `1,860.3ms` | **`1,367.5ms`** | **`0.735×`** |
| `n = 225` (6 inst) | `684,710,779` | **`463,945,543`** | **`0.678×`** | `2,851.1ms` | **`1,884.5ms`** | **`0.661×`** |
| `n = 250` (4 inst) | `2,113,039,282` | **`1,371,657,284`** | **`0.649×`** | `7,939.1ms` | **`5,726.5ms`** | **`0.721×`** |

### 5. v36 Opt-In SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`, 20-inst Mixed SAT + UNSAT)
10 hard SAT (5 quiet-planted `n=180` + 5 random 3-SAT `n=185`) + 10 hard UNSAT (6 random 3-SAT `n=185` + 4 random 3-SAT `n=210`), `--verify`, ratios vs. `--sat-rod off` at matching thread count:

| Config | `--sat-rod` | SAT Snipes | SAT `CacheTicks` | SAT Wall | UNSAT `n=185` | UNSAT `n=210` | All-20 `CacheTicks` | All-20 Wall |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `--threads 1` | `8` | `3/10` | `0.351×` | `0.412×` | `1.101×` T | `1.033×` T | `0.614×` | `0.663×` |
| `--threads 1` | **`16`** | **`5/10`** | **`0.286×`** | **`0.328×`** | `1.201×` T | **`1.072×`** T | **`0.573×`** | **`0.615×`** |
| `--threads 2` | **`16`** | **`5/10`** | **`0.644×`** | **`0.773×`** | `1.206×` ms | **`1.076×`** ms | **`0.863×`** | **`0.944×`** |
| `--threads 4` *(2-core VM)* | **`16`** | `4/10` | `0.647×` | `0.791×` | `1.163×` ms | `1.092×` ms | `0.865×` | `0.947×` |

- `ballistic` dedicates worker `0` to unbounded diversified strikes on `--threads >= 2` until SAT or RFS UNSAT (sniping deep basins like `qsat_180_s502` at `83fl` and `r3sat_185_s106` at `45fl`, with expected UNSAT overhead scaling as $T/(T-1)$ on $T$-core hardware).

## Interactive Pilot (`--pilot`)

Drop into the root of any CNF—or teleport to any mid-search `node_path` from an Observatory trace—to inspect the wavefront (`n`, `m2`, `m2_eff`, `a2`, `fss_deficit = 0.85n - m2`, `fl=OPEN/CLOSED`), discover structural targets (`pairs`, `motifs`, `wave`, `inspect`, `clauses`, `components`, `cut-check`), preview built-in splitters and ER/BVA/bridge candidates (`preview-er`, `preview-bva`, `preview-bridge`), inject **arbitrary manual cube partitions** (`branch` / `eval-branch` with automatic exact-cover checking), **2-var equivalence cuts** (`eqsplit` / `eval-eq`), **generalized $k$-XOR parity cuts** (`xorsplit` / `eval-xor` / `eval-xor3`), **cardinality cuts** (`card-split` / `eval-card`), **semantic clause/lemma cuts** (`clausesplit` / `eval-clause`), **RUP-checked direct lemmas & clause deletion** (`add-clause`/`del-clause` with `--rup`), **single-pair resolution, HBR & bipolar bridge compression** (`res-pair`, `hbr`, `bridge`), **autarky-checked single-branch restrictions & substitutions** (`assume`, `subst`), **Extended-Resolution & BVA definitions** (`def-or`, `def-or1`, `def-and`, `def-xor`, `def-ite`, `bva`), or **manual Davis-Putnam / BVE elimination** (`resolve`). Adjust solver knobs live (`set-split`, `set-fl-reach`, `set-fl-metric`, `set-ladder`, `set-leaf-limit`), chain multi-step macros with dynamic `@top-*` symbolic selectors (`seq`, `eval-seq`), run ranked **batch counterfactual sweeps** (`sweep`, `sweep-ops`, `--eval-all`), and drive multi-step agent exploration over deterministic `ready`-framed NDJSON (`--json`, `mark`/`goto`/`marks`, `undo [N|all]`). See **[`PILOT_MANUAL.md`](PILOT_MANUAL.md)** for the full crash-course user's manual and worked syntax examples.

## Changelog

- **v37**: Added the **effective binary count FSS metric (`FlFssMetric` / `m2_eff`)** and the **complete Interactive Pilot primitive operator suite** (subsumes v36 PR #7 and v36.1 PR #8):
  - Added directed Molloy–Reed effective binary count `m2_eff = n * sum_v(pos_bin[v] * neg_bin[v]) / m2` (`FlFssMetric::Raw | Effective`, `--fl-metric raw|effective`) wired consistently through `src/reduce.rs`, `src/rfs.rs`, `src/main.rs`, and all `pilot` metrics/dashboards. See v37-a for the correction to definition handling.
  - Added pure formula operator module `src/pilot_ops.rs` (registered in both `src/lib.rs` and `src/main.rs`) implementing audited one-sided ER OR (`def-or1`), BVA (`bva` / `preview-bva`, consuming duplicate biclique copies cleanly), 3-input ITE (`def-ite`), RUP-checked lemma injection & clause deletion (`add-clause`, `del-clause` with `--rup`), single-pair resolution (`res-pair`), targeted/global HBR (`hbr`), bipolar bridge compression (`bridge` / `preview-bridge`, switching between explicit HBR and factorized `z`), autarky-checked `assume` & `subst`, generalized $k$-XOR parity encodings (`k = 2, 3, 4` `WatchedXor`-native; $k \ge 5$ Tseitin 3-XOR chain), triangular Sinz cardinality splits (`card-split`), and primal-graph connected-component / structural cut analysis (`components`, `cut-check`).
  - Added live Pilot solver knobs (`set-split`, `set-fl-reach`, `set-fl-metric`, `set-ladder`, `set-leaf-limit`), `seq`/`eval-seq` macros with dynamic `@top-*` symbolic selectors and inter-step cooperative cutoffs, `clauses` listing & `cid` fields on `inspect`, extended `explain`/`help`/`cutoff 0` coverage, and updated `PILOT_MANUAL.md`.
  - Bumped `SOLVER_VERSION` to `"v37"` and added `tests/pilot_primitives.rs` (**`91` Rust tests passing, 0 warnings**).
- **v36**: Audited and pruned **`SpCube4` (`src/rfs.rs`)** credit-assignment overlaps and added 4-clause-aware scoring:
  - Fixed single-vertex double-counting in `eval_sp_up_beam::chord2` (per-vertex `in_nucleus || ply1_nuc_deg > 0` OR instead of summing both flags), removed duplicate binary-degree weighting in `sp_weld` (`long_deg` instead of `lit_deg`, which overlapped `new_e_perc * 8.0`), stopped squaring variable-level `contra` across `sp * sn`, aligned 2-ply log-space polarity comparisons (`+ ln(1.5)` instead of `* 1.5` in both `pick_split_sp_beam` and `pick_split_beam2_tau4`), and aligned ply-2 conflict leaf reduction (`d2 = 100.0`) with ply-1 conflicts.
  - Added a mild 4-clause-aware term (`cl.len() == 4` susceptibility `0.25 * (0.5 + sum q_other)` in `run_survey_prop::sp_chi` and deduplicated `unass == 3 && cl.len() == 4` `sp_weld += 8.0` in `eval_sp_up_beam`), zero-overhead on pure 3-SAT while lifting 4-XOR / 4-coloring hubs.
  - Cuts Tseitin Goldreich $P_5$ $n=56$ `CacheTicks` to **`0.908×` gmean** (`8/12` wins), $n=64$ Tseitin (`s=7`) to **`0.702×`** (`63 -> 43` nodes), and Mycielski 4-coloring (`m5_0b1`) to **`0.965×`** while staying **`1.000×`** on `SOLS(6)` and `pxor_75`.
  - Added opt-in SAT-seeking lightning-rod sniper `--sat-rod <N|ballistic|off>` (default `off`) integrated directly into `ParOrPool` worker `0` on `--threads >= 2` with `pool.stop` cooperative cancellation, formalized in `spec/BlackboardSpec.v` Section 26 (**`186 Qed., 0 Admitted., 0 Axiom`**), and bumped `SOLVER_VERSION` to `"v36"` (**`57` tests, 0 warnings**).
- **v35**: Added **Interactive Pilot (`--pilot`)** (`src/pilot.rs`) and crash-course manual (`PILOT_MANUAL.md`) for human and AI-driven mid-search exploration:
  - Supports launching from root (`--pilot <file.cnf>`) or hash-verified Observatory replay (`--pilot --replay <orig.cnf> <trace.jsonl> --at-node <node_path>`), with strict `ready`-framed NDJSON `--json` output across every command (`replay_ok`, `status`, `cands`, `inspect`, `pairs`, `motifs`, `wave`, `probe`, `pass`, `eval-*`, `sweep`, `sweep-ops`, `autopilot`, `mark`/`marks`, errors, and `ready`) plus stack bookmarks (`mark`/`goto`/`marks`) and `undo [N|all]` for script/agent driving.
  - Exposes wavefront dashboard (`status`), built-in splitter & top-$K$ `T0` previews (`cands`), structural discovery (`pairs` over 3..6-clauses + binary-bridge Zykov pairs, `motifs` partial XOR3 triples + BIG triangles/diamonds, `wave` $T_0$ `fss_deficit` ranking, `inspect` with full long clauses), non-mutating multi-literal dry-runs (`probe`), single-pass triggers (`pass <name>`, bypassing the FSS gate on explicit `pass fl`), undo/sibling stack (`split`, `next`, `undo`, `save`), `--eval-all` / `eval-all [on|off]` unbiased branch evaluation, ranked counterfactual sweeps (`sweep [K]`, `sweep-ops [K]`), and per-move `CacheTicks` evaluators (`autopilot`, `eval-pass`, `eval-split`, `eval-var`, `eval-branch`, `eval-eq`, `eval-xor3`, `eval-clause`, `eval-def-or`, `eval-def-and`, `eval-def-xor`, `eval-resolve`).
  - Supports arbitrary manual disjoint cube partitions (`branch <c1> | <c2> ...` with exact $2^k$ cover/overlap verification up to 12 variables), 2-var equivalence/parity cuts (`eqsplit <v1> <v2>`), 3-var XOR parity partitions (`xorsplit <v1> <v2> <v3>`), semantic clause/lemma cuts (`clausesplit <l1> [l2 ...]`), Extended-Resolution Tseitin definitions (`def-or`, `def-and`, `def-xor`), and manual single-variable Davis-Putnam / BVE (`resolve <v> [max_res]`).
  - Switched `src/amk.rs` and `src/prop/xor.rs` clause-grouping maps from `HashMap` to `BTreeMap` for 100% deterministic `CacheTicks` across runs.
  - Bumped `SOLVER_VERSION` to `"v35"` and expanded `tests/reduction_and_soundness.rs` to **`56` tests (0 warnings)**.
- **v34**: Promoted the **Finite-Size-Scaling (FSS) Constant-Reach `fl` Gate** (`fl_passes_fss_gate`, default `DEFAULT_FL_FSS_REACH = 75.0`) into the default reduction ladder:
  - Gates `PassId::Fl` in both `is_pass_active` (zero wasted fallback ticks or spurious `fl` observatory entries) and `pass_tier3_fl_probe` via the constant-reach scaling law $0.85\,n_{\text{active}} - m_2 \le R$ ($\alpha_2 \ge 0.85 - R / n_{\text{active}}$), where `0.85` is the depth-5 staircase threshold and `R = 75` is the constant reach of bounded depth 1..6 wavefront diving. Small formulas ($n_{\text{active}} \le 88$) always pass even at $m_2 = 0$.
  - Cuts `CacheTicks` across $n \in \{150, 175, 200, 225, 250\}$ to **`0.777×` → `0.649×`** (**-22.3% to -35.1%**) and wall time to **`0.824×` → `0.661×`**, with zero impact on structured suites or soundness.
  - Added `--fl-reach <R|off>` CLI flag across solve, `--compile`/`--reduce-only`, and `--replay --counterfactual`, plus `fl_reach` recording in `obs-v1` `run_header` (`solver_version: "v34"`) and backward-compatible `ParsedTrace` replay support.
  - Expanded `tests/reduction_and_soundness.rs` to **`49` tests (0 warnings)** covering FSS gate boundaries, small-formula passthrough, gated-vs-ungated verdict/model parity, and v34 Observatory replay.
- **v33**: Added **Machine-Independent Computational Accounting (`work-v1`)** and the **Zero-Dependency JSONL Observatory (`obs-v1`)** with deterministic replay and counterfactual analysis:
  - Added orthogonal 11-counter `Work` vector (`src/work.rs`) with `Uniform`, `CacheTicks` (Kissat-style), and `MemTraffic` (Knuth-style) cost models; instrumented `fl_probe`, `prop/xor` RREF, `reduce`, and `rfs` with batched local accumulation (zero hot-path atomics).
  - Added zero-dependency JSONL `Observatory` (`src/observatory.rs`) with pure-Rust SHA-256 `formula_fingerprint`, structural `node_path` IDs (`"0.b1.c0"`), `--observe <path.jsonl>`, `--obs-level <nodes|passes>`, `--seed <u64>`, and `host_telemetry` isolation on `run_footer`.
  - Added `rfs::replay_to_node` and CLI `--replay <orig.cnf> <trace.jsonl> --at-node <node_path> [--out <node.cnf>] [--counterfactual]` for hash-verified mid-search reconstruction and counterfactual split/ladder experiments.
  - Added zero-dependency offline Python 3 analyzer (`scripts/analyze_observatory.py`) for multi-machine cost modeling, per-pass expenditure vs. mathematical yield, mathematical-clock percolation-cliff profiling, and `--compare` diffs.
  - Expanded `tests/reduction_and_soundness.rs` to **`47` tests (0 warnings)**.
- **v32**: Remediated all six structural findings from the v31 control-flow review while preserving formula-only `&Formula` splitting, node-local reasoning, and reverse undo replay:
  - **File-boundary soundness**: `Formula::to_dimacs` now serializes an explicit empty clause (`0`) whenever `unsat_on_load` is set (preserving UNSAT on DIMACS round-trips); `parse_solver_model` now rejects out-of-range variable IDs, contradictory literal signs, and `UNKNOWN`/`INDETERMINATE`/malformed status lines before model reconstruction.
  - **Linear live memory & budgets**: Replaced eager $O(k^2)$ Monien–Speckenmeyer prefix vectors in `SplitPlan` with a lazy $O(k)$ `SplitBranchCursor` (cutting 4,096-literal single-clause peak heap from `36.88 MiB` to `4.76 MiB`, strictly linear scaling), added slack-capacity shrinking in `restrict_lits` + tail-drop of parent `Formula` slabs, and gated dense GF(2) XOR RREF pivot allocation in `WatchedXor::run_gauss_exit` (`DEFAULT_MAX_XOR_RREF_BYTES = 16 MiB`).
  - **Strict thread & queue caps**: Added a global `ThreadBudget` bounding total OS threads across nested AND-components and OR-pools to `--threads` (`peak_os_threads <= threads`), and reserve-before-build `ParOrPool::try_reserve` / `commit_reserved` enforcing both `max_queue` and `DEFAULT_MAX_QUEUED_BYTES` (32 MiB) before materializing sibling formulas.
  - **Exact AND-component weight accounting**: Tracked each AND-component's `space_closed` locally (`merge_without_space`) and credited a refuted parent node's weight once, eliminating `space_closed > 1.0` over-counting across 1, 2, and $T$ threads.
  - **Visible stop reasons & reduction history**: Added `ReduceStopReason` (`fixpoint`, `leaf_bailout`, `round_limit`, `terminal_sat`, `terminal_unsat`), populated `final_vars`/`final_clauses`/`final_lits` on every terminal exit, aggregated descendant pass counters (`RfsStats::tree_reduce`), wired structured `(depth, profile, round, pass, delta, vars/cls)` trace logging under `--trace-depth`, and aligned the `src/prop/horn.rs` violation threshold comment (`<= 3`).
  - Expanded `tests/reduction_and_soundness.rs` to **`43` tests (0 warnings)** covering all six remediations.
- **v31**: Promoted pure-`&Formula` **`SplitRule::SpCube4`** (`--split sp-cube4`, fusing 6-iteration pure-product 1-RSB Survey Propagation + exact 4-leaf Newton Kullmann-$\tau$ 2-ply micro-beam + native 4-way / asymmetric 3-branch disjoint cube-jumping) as the default splitter, with `--split sp-tau4` and `--split beam2-tau4` (`beam-tau2`) retained behind flags. Cuts 42-instance random 3-SAT nodes by **-24.7%** (`2559 -> 1928`, UNSAT **-21.9%**) and unseen `n = 250` nodes by **-31.3%** (1T) / **-35.7%** (4T, UNSAT `404.0 -> 298.2` nodes, `1.89s` wall time). Formalized the Supercriticality Conjecture, directed percolation energy `Lambda_BIG = E_perc / m_2`, parameter-bounded staircase recursion (`85`-call bound), the Supercritical Ratchet Collapse Theorem, and 4-way/asymmetric-3 cube-jumping soundness in `spec/BlackboardSpec.v` (Sections 22–25; **`173 Qed., 0 Admitted., 0 Axiom`**).
- **v30**: Added standalone Logical Compiler / Preprocessor pipeline (`--compile`, `--compile-fast` / `ReduceConfig::compiler_algebraic()`, `--witness <file.undo>`, `--reconstruct <file.undo> <solver.out>`, `--model`) with dense `1..=k` variable compaction (`Formula::compact_dense`) and multi-format solver model parsing (`WitnessFile`, `parse_solver_model`). Accelerates MiniSat (`+9` solves, `1.46×`), CaDiCaL (`+10` solves, `1.45×`), and CryptoMiniSat5 (`+9` solves, `1.43×`) across 173 benchmarks (`668×–705×` on PHP 6–13, `205×–233×` on Chessboard/Tseitin/Urquhart) with 0 verification errors.
- **v29**: Implemented stateless multi-core work-stealing RFS (`solve_rfs_parallel`, `--threads N`) in pure `std::thread::scope` (`ParOrPool`, stack-linked `LocalLift`, lock-free `AtomicBool` SAT cancellation, root AND-component parallelism). Achieves **`3.83×` on 4 cores (`95.8%` efficiency)** at `n = 250` pure UNSAT (`3.37s -> 0.88s`, `4.16 MB` peak, exact `489.0` nodes, `space_closed = 1.000000`) and `4.88×` superlinear SAT speedup on `par16-5-c`.
- **v28**: Promoted pure-`&Formula` **`SplitRule::UpBig`** (`--split up-big`) as the default splitter behind the `(&Formula, &mut SplitScratch)` firewall (read-only top-32 UP scoring `3 -> 1` unit cascades + BIG-welding `|BIG(r0)|*|BIG(r1)|` + `/rem_vars`, smooth 2-way `min_len == 3` splitting, and asymmetric heavy-first polarity `>= 1.5x`) and retained zero-UP `SplitRule::PolarHeavy` behind `--split polar-heavy`. Lifted SATLIB to **`183/212` in `53.9s`** (`par16` **46.3× fewer nodes**, `ais` **10.9×**, new `bmc-ibm-5` solve) and improved pure-UNSAT scaling to **`2^(n/24.50)`**.
- **v27**: Promoted RFS to the default CLI solver (deprecating `--legacy-scheduler`); added 3-tier SWAR `bit_leaf_solve` (`MAX_LEAF_LIMIT = 22`) with mid-reduction leaf bailout, 1-separator Tarjan articulation-vertex cut priority + bridge-protected BVE, `SplitRule::BigMs`, root low-structure discriminant, **Supercritical Staircase Wavefront Dilemma (Depths 4–6)** (`BlackboardSpec.v` Section 20), and **Surviving-Wave 2-SAT / Renamable-Horn SAT Captures** (`BlackboardSpec.v` Section 21; **`109 Qed., 0 Admitted., 0 Axiom`**).
- **v26**: Formalized DL v2 inner backbone & upgraded `I_k(x)` cross-polarity harvesting (`BlackboardSpec.v` Theorems 16f–16g) and **Criticality-Gated Selective Triple Lookahead (Depth-3)** (`BlackboardSpec.v` Section 18; `95 Qed.`), cutting 65-instance random 3-SAT nodes by **-37.5%** vs v25 (`3758 -> 2347`) and runtime by **-31.8%** (`22.39s -> 15.26s`).
- **v25**: Added monotonicity-aware per-pass `DeltaMask` gating, DL v2 perturbed-frontier inner ranking, and runtime `--ladder` / `--split` CLI flags.
- **v24**: Added Asymmetric Monien–Speckenmeyer 2-Clause Perturbation (`asymm-ms`, `BlackboardSpec.v` Section 17).
- **v23**: Added Depth-2 Blackboard Harvesting (`I_1(~x)` cross-polarity backbone/equiv + capped retained binaries).
- **v22**: Simplified `pick_split` to pure Monien–Speckenmeyer behind the strict `reduce`/`split` firewall.

## Build & Usage

```bash
# Verify Rocq/Coq specification (186 Qed., 0 Admitted., 0 Axiom)
coqc spec/BlackboardSpec.v

# Run the Rust tests and the CLI and trace regressions
cargo test
cargo test --release
cargo build --release --bin blackboard_sat
python3 scripts/audit_v36.py --trials 100
python3 scripts/test_eval_collection.py -v

# Compare 4,000 traces with the extracted oracle (requires ocamlopt)
(cd spec && ocamlopt -o /tmp/bb_oracle blackboard_oracle.mli blackboard_oracle.ml oracle_driver.ml)
python3 spec/diff_fuzz.py

# Default stateless RFS solver (sp-cube4 splitter, single-core or multi-core)
./target/release/blackboard_sat problem.cnf --leaf-limit 14 --verify --stats
./target/release/blackboard_sat problem.cnf --threads 4 --leaf-limit 14 --verify --stats

# Opt-in SAT-seeking lightning-rod sniper (bounded pre-pass on 1T, integrated ParOrPool worker on >=2T)
./target/release/blackboard_sat problem.cnf --sat-rod 16 --verify --stats
./target/release/blackboard_sat problem.cnf --threads 4 --sat-rod 16 --verify --stats
./target/release/blackboard_sat problem.cnf --threads 4 --sat-rod ballistic --verify --stats

# Experiment with custom reduction ladders and pure-&Formula split rules (zero recompile)
./target/release/blackboard_sat problem.cnf --split sp-tau4 --verify --stats
./target/release/blackboard_sat problem.cnf --split beam2-tau4 --verify --stats
./target/release/blackboard_sat problem.cnf --split up-big --verify --stats
./target/release/blackboard_sat problem.cnf --ladder none --split big-ms --verify --stats
./target/release/blackboard_sat problem.cnf --fl-reach off --verify --stats   # disable v34 FSS gate for v33 ablation

# Standalone Logical Compiler pipeline with any external CDCL solver (e.g., CaDiCaL / MiniSat / Kissat)
./target/release/blackboard_sat hard.cnf --compile-fast --out compiled.cnf --witness hard.undo --verify
cadical -q compiled.cnf > solver.out
./target/release/blackboard_sat hard.cnf --reconstruct hard.undo solver.out --verify

# Full-fixpoint compiler mode (runs complete Tier 0-4 reduction ladder before hand-off)
./target/release/blackboard_sat hard.cnf --compile --out compiled.cnf --witness hard.undo --verify

# Record a pass-level JSONL observatory trace and analyze offline
./target/release/blackboard_sat problem.cnf --observe trace.jsonl --obs-level passes --seed 42 --verify --stats
python3 scripts/analyze_observatory.py trace.jsonl
python3 scripts/analyze_observatory.py --compare trace_sp.jsonl trace_ms.jsonl

# Replay to a mid-search node (verifying SHA-256 formula_hash at every hop) and run a counterfactual split
./target/release/blackboard_sat --replay problem.cnf trace.jsonl --at-node 0.b0 --strict-replay --out node_0b0.cnf --counterfactual --split vanilla-ms --verify

# Interactive Pilot from root or teleported mid-search node (see PILOT_MANUAL.md)
./target/release/blackboard_sat --pilot problem.cnf --leaf-limit 14
./target/release/blackboard_sat --pilot --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14
```
