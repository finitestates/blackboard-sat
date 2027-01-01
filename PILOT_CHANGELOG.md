# Pilot changelog

Use the [language specification](PILOT_MANUAL.md) for current syntax, limits and behavior. This archive preserves the release notes and examples from the manual at [1dd2b2d](https://github.com/finitestates/blackboard-sat/blob/1dd2b2d8b88daa598288882549ea248f9ea81fe5/PILOT_MANUAL.md). Commands, checkpoint formats and measurement rules in older entries describe their own versions.

## v48 · Breaking change to fuel accounting

- `fuel-v2` replaces `fuel-v1` for all runs. Interrupted statements now post their own work exactly once. Guard evaluation includes completed operands and partial work, even when the comparison is never reached.
- The four interrupted regression cases change from 12, 12, 0 and 7 ticks to 6, 6, 15 and 7 ticks. Recheck tight budgets and regenerate historical baselines. The [verification notes](PILOT_V48.md) explain each case.
- The new `Pilot-v48-fuel-v2` checkpoint format always saves both hook and storage settings. Older saves require [exp/v47](https://github.com/finitestates/blackboard-sat/tree/exp/v47) or their original binary. There is no compatibility switch.
- Collection and comparison tools exclude incompatible accounting versions. See [migration guidance](PILOT_MANUAL.md#moving-from-v47-to-v48).

## v47 · Stack-safe Pilot evaluation

- Compiled integer expressions, conditions, statement blocks and normalization recipes use indexed nodes. Explicit continuations handle function calls, macro helpers, scoped loops and lazy reduction keys.
- Recursive hook helpers share the configured return allowance. Hook register and table changes commit on success. Formula access remains unavailable on return.
- Inclusive ranges stream to completion, short circuit or interruption. Wide parameters, captures and ranked tuples use dynamic storage. Static normalization cycles fail at compilation.
- Default saves keep the v46 layout. Nondefault hook or storage settings select a versioned extension. Search decision depth and `fuel-v1` remain separate controls.
- Live accounting includes retained expression capacity, nested scores, control stacks, guard temporaries, copy-on-write banks, selector results and the pending search frontier. Session source, expansion, diagnostic and checkpoint decoding limits protect separate pools.
- See [compatibility and resource measurements](PILOT_V47.md) before merging.

## Release guide

| Release | Changes |
| --- | --- |
| v48 | Exactly-once interrupted billing and versioned checkpoint break |
| v47 | Stack-safe execution and explicit resource limits |
| v43 | Single tick counter, cumulative caps, subtree ticks and checkpoint replay |
| v40-a | Full partition enumeration, compact components, adjustable fuel, active scans and incremental candidate models |
| v40 | Factoring, cube covers, probes, verification, restarts and polynomial exits |
| v39 | Arrays, graph and trail queries, learned clauses and hook computation |
| v38–38.1 | Compiled statements, register expansion, symbolic parameters and symmetry discovery |
| v37 | Recursive policies, Solo, selectors, adaptive normalization, diagnostics, feedback and learning |

### Migrating policies to v43

Remove references to `scc_vertices`, `scc_edges`, `last_scc_vertices` and `last_scc_edges`. There is no equivalent traversal-count operand. For budget decisions use `scc_cost` or `last_scc_cost`. For outcomes use the [SCC history metrics](PILOT_MANUAL.md#metrics-and-history). Update fuel-stop handling to recognize `control_fuel` and `compute_fuel`. Recreate checkpoints with the current binary.

## Archived release notes and original reference

Pilot lets you inspect a compacted CNF, navigate branches, and evaluate alternative moves. Each frame keeps the formula, depth, sibling cursor and cumulative fuel (`ticks`). A terminal pass saves an undoable checkpoint with the verdict and cost. Repeated `next` commands continue through the remaining siblings.

## Pilot v43 and `fuel-v1`

`fuel-v1` replaces the historical 13-counter `work-v12-a` model and byte-carry tracking with a **single monotone `u64` deterministic fuel counter (`Work { pub ticks: u64 }`)**. `ticks` exists for deterministic cutoffs (`cutoff-cost`), `try/else`, and checkpoint/replay conservation—**not** as a CPU/cache simulator. To compare real speed across strategies, measure **wall-clock time (`wall_ms`)**, **hardware retired instructions** (`perf stat -e instructions`), **peak memory (`TrackingAlloc`)**, and **search-tree size (`nodes`, `splits`, `leaf_calls`)**. These rules supersede the historical billing notes in earlier versioned chapters below.

### Run a budgeted experiment

```text
macro fly = pass t0 ; if n <= 14 then solve-leaf else split @top-var recurse fly
cutoff-cost 1000000
eval-seq --model fly
audit-work
```

Start with `blackboard_sat --pilot-solo --json problem.cnf`. A positive cap admits a completed answer at exactly that cost (`ticks <= limit`). A zero cap stops before the first instruction. Over-budget completion gives `CUTOFF` and `complete: false`. Check `complete` before comparing results. In exhaustive mode a prior branch may have a logical witness while the requested traversal remains incomplete.

Use `cutoff-cost` alone to inspect the setting and `cutoff-cost off` to clear it. The older `cutoff-total` spelling sets the same slot. The `cutoff` and `cutoff-selector` compatibility settings also constrain combined expenditure. The lowest enabled cap wins. Clear all three settings when switching experiments in the same session. The stop reason identifies the originating setting. The diagnostic scope is total.

### Read the result

| Field | Meaning |
| --- | --- |
| `accounting_version` | `fuel-v1` |
| `total_work` | Deterministic fuel object `{"ticks": N}` across solver and policy |
| `solver_cost`, `mem_cost` | The solver contribution (`ticks`). Includes restrictions and downstream solves |
| `selector_cost` | Discovery, policy computation, and hook work (`ticks`) |
| `total_cost` | Combined fuel (`solver_cost + selector_cost == total_work.ticks`) |
| `cutoff_info` | Effective budget, expenditure, overshoot, depth and last operation |
| `policy_profile.costs` | Operation and `macro:<name>` caller attribution. Sum each view separately |

Because `fuel-v1` is a single additive `u64` counter, there is no byte-carry rounding or `stream-carry` adjustment: `solver_cost + selector_cost == total_cost == total_work.ticks` holds identically at every step and depth.

Use `remaining_total_cost` to steer a policy. The old solver and selector remaining-cost names read the same effective cap. Spend on selectors, probes, failed attempts and verification competes with spend on solving. `solver_cost` and `selector_cost` still explain the allocation.

### Interruptions and replay

* Scalar operations are atomic. Native reductions, leaf calls and several discovery and rewrite kernels also finish their current operation before the next budget check. Overshoot is measured. A cap controls admission of a result and does not enforce a wall-time limit.
* `sum` and active array reductions check compute fuel per element. Node-level `decay` processes up to 64 entries between budget checks, with one compute unit per entry. Hooks have their own bounded operation allowance.
* Solo keeps completed search progress where a frontier is available. It replays an interrupted node from its input. An interrupted opening or final return without a frontier can rerun from the root. Scratch, an array cursor and partially executed updates do not form a continuation. A resumed cost describes the logical run. Timing also includes replay overhead.
* Use `checkpoint a`, `save-checkpoint a FILE`, `load-checkpoint a FILE` and `resume a EXTRA_COST`. Raise fuel first for a fuel stop. The file header is `Pilot-v43-fuel-v1`. Files from older binaries require their original reader.

### Reading child work and replay overhead

In a completed child's return hook, read `last_child_ticks` (or alias `last_child_work`) to obtain the completed child subtree's `Work.ticks` delta. For example, run this on a formula with active variable 1 and leaf-sized children:

```text
macro child = solve-leaf
macro learn = set search.ticks = last_child_ticks
eval-seq split 1 recurse child after learn
registers
```

The delta covers solver and policy ticks from entry through the completed subtree, including descendant hooks and excluding the current return hook. Before any return the counter is zero. The JSON `last_child.work` emits `{"ticks": N}`.

For `eval-seq` and `resume`, `logical_cost` equals `total_cost` and controls admission. On resume, add the previous attempt's cost above the retained frontier to `replay_cost`. With no frontier that entire attempt is discarded. `physical_total_cost` adds cumulative discarded work to logical cost along this checkpoint lineage. Disk checkpoints preserve accumulated replay.

Discovery selectors (`@top-er`, `@top-eq`, `@top-bridge`, `@top-xor3`, `@top-xor3-miss`, `@top-bva`, `@top-sim-eq`, `@top-cut-var`, `@top-wave`, `@top-wave-var`, and AMO/EO selectors) check the cap during setup, scanning, candidate construction, ranking and output. An overrun bills the consumed prefix and leaves no reusable partial ranking. Resume can rebuild the interrupted discovery. Other native operations can still overshoot by an atomic call.

### Policy migration from `work-v12-a` to `fuel-v1`

Replace the retired 13 `last_child_work_*` registers (`last_child_work_literal_reads`, ..., `last_child_work_bytes_copied`) with `last_child_ticks` (or `last_child_work`). JSON `work`, `total_work`, `policy_work`, and `planning_work` objects now contain `{"ticks": N}` instead of 13-field counter maps. Recompute numeric cutoff thresholds under `v43` / `fuel-v1`.

Earlier release notes and examples are preserved in the [pinned manual at 1dd2b2d](https://github.com/finitestates/blackboard-sat/blob/1dd2b2d8b88daa598288882549ea248f9ea81fe5/PILOT_MANUAL.md).
