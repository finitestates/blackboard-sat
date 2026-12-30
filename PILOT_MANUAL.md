# `blackboard_sat` Interactive Pilot Manual (`--pilot`, v42)

Pilot lets you inspect a compacted CNF, navigate branches, and evaluate alternative moves. Each frame keeps the formula, depth, sibling cursor and cumulative work. A terminal pass saves an undoable checkpoint with the verdict and cost. Repeated `next` commands continue through the remaining siblings.

## Pilot v42 and work-v12-a

When sweeping macros, compare `total_cost` on the same formula, accounting version and cost model. Pilot estimates the algorithmic work of an equivalent Rust implementation. Use `control_fuel_used`, `compute_fuel_used` and wall time separately to spot expensive interpretation. See the [native comparison rules](WORK_V12.md#comparing-macros-with-rust) for loop indexing and examples. These rules supersede the historical billing notes below.

### Run a budgeted experiment

```text
macro fly = pass t0 ; if n <= 14 then solve-leaf else split @top-var recurse fly
cutoff-cost 1000000
eval-seq --model fly
audit-work
```

Start with `blackboard_sat --pilot-solo --json problem.cnf`. A positive cap admits a completed answer at exactly that cost. A zero cap stops before the first instruction. Over-budget completion gives `CUTOFF` and `complete: false`. Check `complete` before comparing results. In exhaustive mode a prior branch may have a logical witness while the requested traversal remains incomplete.

Use `cutoff-cost` alone to inspect the setting and `cutoff-cost off` to clear it. The older `cutoff-total` spelling sets the same slot. The `cutoff` and `cutoff-selector` compatibility settings now also constrain combined expenditure. The lowest enabled cap wins. Clear all three settings when switching experiments in the same session. The stop reason identifies the originating setting. The diagnostic scope is total.

### Read the result

| Field | Meaning |
| --- | --- |
| `accounting_version`, `cost_model` | `work-v12-a` and `MemCost` for policy evaluation |
| `total_work` | Eleven additive counters across the solver and policy, plus the projected `cost` |
| `solver_cost`, `mem_cost` | The solver contribution. Includes restrictions and downstream solves |
| `selector_cost` | Discovery, policy computation, hook work and any final shared line |
| `total_cost` | Projected combined work. Use this for policy comparisons |
| `cutoff_info` | Effective budget, expenditure, overshoot, depth and last operation |
| `policy_profile.costs` | Operation and macro attribution. Sum each view separately |

A 40-byte solver write and a 40-byte table write together complete one 64-byte line. The `stream-carry` row assigns this extra unit to the policy side at reporting time. The per-category byte remainders are recoverable from solver work and policy carry at checkpoints. The combined raw vector is authoritative. Summing independent projections can lose one unit. During a policy, reported prefix metrics use category projections and can differ from the final combined projection by this unit.

Use `remaining_total_cost` to steer a policy. The old solver and selector remaining-cost names read the same effective cap. Spend on selectors, probes, failed attempts and verification competes with spend on solving. `solver_cost` and `selector_cost` still explain the allocation.

### Interruptions and replay

* Scalar operations are atomic. Native reductions, leaf calls and several discovery and rewrite kernels also finish their current operation before the next budget check. Overshoot is measured. A cap controls admission of a result and does not enforce a wall-time limit.
* `sum` and active array reductions check compute fuel per element. Node-level `decay` processes up to 64 entries between budget checks, with one compute unit per entry. Hooks have their own bounded operation allowance.
* Solo keeps completed search progress where a frontier is available. It replays an interrupted node from its input. An interrupted opening or final return without a frontier can rerun from the root. Scratch, an array cursor and partially executed updates do not form a continuation. A resumed cost describes the logical run. Timing also includes replay overhead.
* Use `checkpoint a`, `save-checkpoint a FILE`, `load-checkpoint a FILE` and `resume a EXTRA_COST`. Raise fuel first for a fuel stop. The file header is `Pilot-v42-work-v12-a`. Files from older binaries require their original reader.

### Reading child work and replay overhead

In a completed child's return hook, read any of the thirteen counters with the prefix `last_child_work_`. The suffixes are `literal_reads`, `literal_writes`, `binary_edges`, `watch_visits`, `clause_scans`, `clause_jumps`, `map_probes`, `scc_vertices`, `scc_edges`, `trail_pushes`, `trail_pops`, `word_ops` and `bytes_copied`. For example, run this on a formula with active variable 1 and leaf-sized children.

```text
macro child = solve-leaf
macro learn = set search.reads = last_child_work_literal_reads ; set search.ops = last_child_work_word_ops
eval-seq split 1 recurse child after learn
registers
```

The delta covers solver and policy work from entry through the completed subtree, including descendant hooks and excluding the current return hook. Before any return the counters are zero. The JSON `last_child.work` uses the short raw counter names. Its standalone projection can differ from the incremental bill when a partial line crosses the child boundary.

For `eval-seq` and `resume`, `logical_cost` equals `total_cost` and controls admission. On resume, add the previous attempt's cost above the retained frontier to `replay_cost`. With no frontier that entire attempt is discarded. `physical_total_cost` adds cumulative discarded work to logical cost along this checkpoint lineage. These are modeled charges. They exclude wall time, checkpoint I/O and other runs forked from the same checkpoint. Disk checkpoints preserve accumulated replay.

Discovery selectors (`@top-er`, `@top-eq`, `@top-bridge`, `@top-xor3`, `@top-xor3-miss`, `@top-bva`, `@top-sim-eq`, `@top-cut-var`, `@top-wave`, `@top-wave-var`, and AMO/EO selectors) check the cap during setup, scanning, candidate construction, ranking and output. An overrun bills the consumed prefix and leaves no reusable partial ranking. Resume can rebuild the interrupted discovery. Other native operations can still overshoot by an atomic call.

### Policy migration

Replace `last_child_work_clause_visits` with the scan and jump registers. Use their sum for total body accesses. Read `last_child_work_map_probes` separately. Header checks contribute to `last_child_work_word_ops`.

Rename scalar fields ending in `_ticks` to `_cost`, including hook feedback. Replace `cache_ticks` with `mem_cost`. For policy comparisons use `total_cost`. Both `try-model` and `candidate-init` require exactly one entry per variable. `try-model` counts all falsified constraints. `candidate-verify` stops at the first failure. A strict RUP refusal stops after propagation. Exploratory checks may still request stronger T0 evidence.

The following versioned chapters retain earlier examples and historical measurements. Recompute numeric thresholds under v42. See the [archived v10 evidence](baselines/work-v10/README.md) and [accounting guide](WORK_V12.md).

## Pilot v40-a

### Complete partitions and decision feedback

`cubesplit @split:RULE recurse NAME` now queues the whole native partition. Earlier releases could stop at 64 children and report UNSAT when only a later child was satisfiable. Recheck old UNSAT results that relied on wide native partitions. An MS split shares one clause across queued siblings and expands each prefix on demand. Exploring every prefix can still take quadratic work in clause width.

Use zero-based depth `d` from the root edge and zero-based offset `j`. Read `path_kind(d)`, `path_cube_len(d)` and `path_cube_lit(d,j)` inside a child. In an `after` hook the parent path has been restored. Use `last_child_kind`, `last_child_cube_len` and `last_child_cube_lit(j)` for the completed edge. JSON `registers` includes `last_child.kind` and `last_child.cube`. Invalid indices raise an error. Guard reads with a length test.

| Kind | Decision | Signed DIMACS literals |
| --- | --- | --- |
| 0 | No completed child | Empty |
| 1 | Literal or choice | One literal |
| 2 | Cube, including MS | All assumptions in order |
| 3 | Component | Empty |
| 4, 5 | Equality, XOR | Empty |
| 6 | Clause | Negated literals on the falsifying edge, empty on the added-clause edge |

### Compact components

`component_count` (alias `components`), `largest_component_n` and `largest_component_lits` share the decomposition with `factor`. The two maxima are independent. Units contribute to connectivity and size.

```text
macro part = solve-leaf
eval-seq if component_count > 1 and largest_component_n <= 14 then factor compact recurse part else pass t0
```

`factor compact recurse NAME [after HOOK]` numbers each component from 1 in ascending parent ID order. Pilot lifts the witness back through each enclosing component. Ordinary `factor` retains parent IDs. Inside compact children use `original_var(v)` to index a shared table by root variable and `local_var(v)` to translate back. Both compose nested component maps. A positive ID absent from a compact map yields zero. The maps describe component renumbering only. Newly introduced auxiliary variables have no guaranteed root identity.

### Fuel and resuming a Solo run

`set-fuel` prints the current per-node control and compute allowances. `set-fuel CONTROL COMPUTE` accepts integers from 1 through 100000000. `set-fuel default` restores 4096 and 262144. Inspect `remaining_control_fuel` and `remaining_compute_fuel` before optional work. These instruction limits are independent of MemCost.

```text
set-fuel 5 3
eval-seq for i = 1..8 do set search.x = i ; solve-leaf
checkpoint low
set-fuel default
resume low 100000
audit-work
```

Fuel exhaustion reports `STOPPED` with `control_fuel` or `compute_fuel`. Solo can save this point just like a cost cutoff. Resume uses the larger of the saved and current allowances for each pool. It re-executes the interrupted node from its input. Loop counters, scratch and candidate state inside an interrupted instruction are not serialized. Raise the exhausted limit before resuming. Checkpoint files require `Pilot-v42-work-v12-a`.

### Active variables and table operations

```text
eval-seq for v = active do set table.score[v] = var_pos_deg(v) ; decay table.score 1/2 ; set search.best = argmax_active(score) ; set search.mass = sum(score,1,num_vars) ; pass t0
```

`for v = active do STEP` snapshots distinct active IDs in ascending order, including units. `argmax_active(name)` and `argmin_active(name)` scan those IDs, select the lowest ID on ties and return zero on an empty set. `sum(name,lo,hi)` includes both endpoints and inactive slots. These reductions take a bare table name and run in node programs. `decay table.name A/B` updates all allocated entries, including index zero, using checked signed multiplication followed by division toward zero. Overflow and division by zero are errors. Decay is also available in an `after` hook. Scans, arithmetic and writes consume work.

### Incremental candidate models

Initialize with `candidate-init scratch LO..HI` or `candidate-init table NAME LO..HI`. Supply exactly one value per variable in ID order. Positive is true. Pilot copies the values, indexes occurrences and counts satisfied literals. `candidate-flip v` updates affected clauses and leaves the source array alone. `candidate_value(v)` returns 0 or 1. `candidate_break(v)` counts clauses that would become unsatisfied and `candidate_make(v)` counts clauses that would become satisfied.

`candidate_unsat` counts unsatisfied clauses and units. For `0 <= i < candidate_unsat`, `candidate_unsat_clause(i)` returns a clause ID or `-1-u` for unit index `u`. Decode a negative ID with `unit_lit(-1 - id)`. Order can change on each flip. A formula change invalidates the candidate. A probe has private state. Only `candidate-verify` performs the final full check and accepts a candidate as SAT. A failed check raises recoverable `unsat_model`. See the [bounded walk](#incremental-greedy-local-search) below.

## v40 · Expressiveness Completeness: AND-Factoring, Cube Partitions, Read-Only `probe { ... }`, `try-model`, Restarts & Poly Exits (`work-v10`)

Pilot v40 adds the following operations under `work-v10`. The replay rules and accounting details follow the command list.

- **AND-component factoring (`factor recurse NAME [after HOOK]`) & `components`:**
  - `components` returns the number of variable-connected components of the current formula (lazily cached per formula generation).
  - `factor recurse NAME [after HOOK]` splits `F` into pairwise variable-disjoint connected components preserving original variable IDs `1..=num_vars`, sorted smallest-first. Pilot solves components iteratively on an AND–OR stack: each SAT component merges its disjoint variables into the parent witness (discarding inner OR-siblings), and any UNSAT component immediately short-circuits the entire AND-group without visiting remaining components. Returns recoverable `single_component` if `F` has $\le 1$ component. Fully supported across `.pilotcp` checkpoint/resume with exact cost parity.
- **Multi-literal cube partitions (`cubesplit`):**
  - `cubesplit @split:<rule> recurse NAME [after HOOK]` exposes all native multi-literal splitters (`@split:sp-cube4`, `@split:sp-tau4`, `@split:beam2-tau4`, `@split:big-ms`, etc.) directly as $d$-way cube partitions.
  - `cubesplit L1 ... | L2 ... recurse NAME [after HOOK]` accepts arbitrary user-constructed cube covers (up to 16 cubes, 12 distinct variables; supports `let` bindings and `@selectors`) and verifies exhaustiveness (`F |= K_1 \/ ... \/ K_d`) with a metered DPLL + RUP kernel verifier (accepting both pure tautologies like 2-ply covers and RUP-entailed covers like Monien–Speckenmeyer). Incomplete covers return recoverable `incomplete_cover`.
- **Composable read-only `probe { ... }` block:**
  - `probe { STEPS }` snapshots the current formula, undo stack, and caches, runs `STEPS` on the isolated copy (e.g., `probe { assume {l} ; normalize fixpoint compact plain }` or `probe { assume {l} }` with zero UP baked in), records `probe_status` (`1` SAT, `-1` UNSAT, `0` open), `probe_lits_after`, `probe_m_after`, `probe_m2_after`, and `probe_n_after`, and restores the parent formula untouched.
  - **Strict read/write separation:** Inside `probe { ... }`, persistent memory writes (`set path.*`, `set search.*`, `set table.*`) and control exits (`split`, `factor`, `cubesplit`, `solve`, `solve-leaf`, `restart`) are rejected; `int` locals and `scratch[]` carry telemetry out cleanly.
  - **Verified-model SAT shortcut:** If a probe finds a SAT assignment whose lifted model passes `parent_formula.verify_model(&m)` against the unrestricted parent formula, the parent node immediately terminates `SAT` with that kernel-verified witness (preventing exploratory steps like `del-clause` inside `probe` from causing false SAT).
- **Candidate-model verification exit (`try-model`):**
  - `try-model scratch LO..HI` and `try-model table NAME LO..HI` evaluate a candidate assignment (`> 0` = true, `<= 0` = false for variables `1..=k`) in metered $O(L)$ time. If every clause and unit is satisfied, the node immediately terminates `SAT` with the verified model; otherwise it sets `model_unsat` and `model_first_unsat` (`cid`, or `-1` if only a unit failed) and returns recoverable `unsat_model` for pure-Pilot WalkSAT / ProbSAT / BP-rounding loops.
- **Cached occurrence lists & degree introspection (node-only, lazily built per formula generation):**
  - `var_pos_deg(v)`, `var_neg_deg(v)`, `var_bin_deg(v)`, `lit_occ_count(l)`, and `lit_occ_clause(l, idx)` give $O(1)$ amortized access to literal incidence lists and variable degrees (automatically invalidated on formula mutation or `probe` restore).
- **Search-wide restarts (`restart` & `portfolio --keep-tables`):**
  - In-policy `restart` aborts the current DFS/AND–OR frontier (`stack`, `visits`, `and_stack`, `path.*`, `path_depth`), preserves `table.*`, `search.*`, and cumulative work, and restarts cleanly from the root policy (capped at `1024` restarts per run; `.pilotcp` checkpoints record `root_prior` for exact post-restart replay).
  - `portfolio --keep-tables ...` threads `table.*` and `search.*` across cutoff attempts (default without `--keep-tables` resets between attempts as before).
- **Algebraic & ergonomic completeness:**
  - `binding_len(b)` and `binding_lit(b, idx)` inspect multi-literal `let` bindings (`@smallest-eo`, `@tightest-eo`, `@top-er`, etc.).
  - Bitwise operators `|` (prec 1), `^` (prec 2), `&` (prec 3), `<<` / `>>` (prec 4, checked shift `0..=63`) in both integer expressions and `if`/`while` conditions, plus deterministic 52-bit SplitMix64 `hash(x)` (available in both nodes and `after` hooks).
  - Recoverable metered `del-clause --rup <cid>` (bills RUP verification work and returns recoverable `not_rup` on refusal, matching `add-clause --rup`).
  - Direct polynomial exits: `is_2sat`, `is_horn` (node-only cached predicates) and `solve-2sat` / `solve-horn` (exact metered Tarjan 2-SAT and linear Horn-SAT exits, returning recoverable `not_2sat` / `not_horn` outside their class).

### Restarts, component feedback and replay

A restarted attempt starts on the original formula with an empty decision trail. It retains search registers, tables and work already spent. The root must preserve the problem even when the next instruction would immediately solve a leaf. Pilot rejects a restarted root that uses an exploratory move such as an unproved `assume`. To try a literal speculatively, use `probe`. To commit to a case split, use a covering split.

The following example changes the root policy once. It uses the same input on both attempts.

```text
macro descend = pass t0 ; if active-at-most 16 then solve-leaf else split @top-var recurse descend
macro fly = if get(search.started) == 0 then { set search.started = 1 ; restart } else descend
eval-seq fly
registers
audit-work
```

* **Component feedback.** A component's own hook can see a successful witness. A hook above the AND group sees success only after all required components succeed. If a later component refutes the group, the parent receives `last_child_conflict == 1`. An unfinished child still sends no completion hook.
* **Probe isolation.** A probe starts with private formula caches. Returning restores the parent caches, SCC and local-probe windows, and SCC retry timestamps. Policy work and elapsed cost still advance. The probe exports local integers, scratch values and its documented result metrics. A verified witness can finish the parent.
* **Portfolio replay.** With `portfolio --keep-tables --keep=2:pick first:100 second:200`, a cutoff in attempt two saves the registers and tables it inherited. Both `resume` and disk replay can rerun an interrupted opening with those initial values. The retained checkpoint covers the selected attempt. It does not rerun the preceding portfolio.
* **Candidate bounds.** Both endpoints of a `try-model` slice must be valid array indices in 0–1,048,575. Reversed ranges and overflowing inclusive lengths fail before allocation.

### Comparing work-v12-a runs

Use the same cost model and version. The [v42 guide](#pilot-v42-and-work-v12-a) defines checkpoint compatibility.

| Operation | What the work counters include |
|---|---|
| `factor` | One decomposition per decision, including union-find scratch, clause redistribution, component ordering, variable lists and the merged model buffer. Each visited edge copies just its selected formula. |
| `factor:merge` | Per-component witness writes and index checks, attributed to the splitting policy with the current selector byte carry. |
| `probe` | Input snapshot reads and writes, binding and metric copies, telemetry, and a full-scan estimate for parent witness verification. |
| `try-model` | Range checks, source reads, the temporary candidate vector, and model construction and verification. |
| Explicit `cubesplit` | Cover setup, variable searches, assignment scratch writes, blocking clauses and attempted RUP checks. |
| Polynomial exits and integer operations | Graph and queue scratch writes, occurrence degree updates, and ten word operations per SplitMix64 hash in addition to expression evaluation. |
| `restart` | Dispatch, reset and one word operation per discarded edge, visit and AND group. |

`audit-work` checks that ledgers agree. The regression tests also check raw work on fixed examples because a missing charge can leave every ledger in agreement.

Section 32g of the Coq specification models decisions, root reset and transformations that preserve satisfiability and lift witnesses. The proof derives sound SAT and UNSAT conclusions at an empty trail. The Rust tests separately check that Pilot enforces those premises.

### Incremental greedy local search

This bounded walk selects a variable in an unsatisfied clause by net improvement. Units have their own index space. A walk can cycle, so budget exhaustion gives no logical conclusion.

```text
macro walksat = int seed = 42 ; for v = 1..num_vars do { int seed = hash(seed + v) ; set scratch[v] = seed & 1 } ; candidate-init scratch 1..num_vars ; for step = 1..800 do { if candidate_unsat == 0 then candidate-verify else { int cid = candidate_unsat_clause(0) ; int pick = 0 ; if cid < 0 then int pick = lit_var(unit_lit(-1 - cid)) else { int best = 9999999 ; for j = 0..clause_len(cid) - 1 do { int v = lit_var(clause_lit(cid,j)) ; int score = candidate_break(v) - candidate_make(v) ; if score <= best then { int best = score ; int pick = v } } } ; candidate-flip pick } } ; try candidate-verify else noop
eval-seq walksat
verify-model
audit-work
```

## v39 · Full-DSL Message Passing & Conflict-Driven Learning Over Stateless RFS (`work-v9`)

`v39` upgrades Pilot into a general, honestly metered strategy workbench where message-passing solvers (Belief Propagation / Survey Propagation), conflict-driven learners (VSIDS, phase-saving, trail-based learning), and true UCB1 bandits can be written directly in Pilot macros without touching the Rust kernel:

- **$O(1)$ metered dense arrays (`scratch[]` & `table.NAME[]`):**
  - **Node-local `scratch[EXPR]`:** Contiguous `Vec<i64>` reset at the start of every policy node (`set scratch[i] = val`, direct read `scratch[i]` or `get(scratch, i)`, `scratch_len`, `clear scratch`). Out-of-bounds reads past current length return `0`; writes grow linearly and bill the newly allocated words (`grow` word ops + `8 * grow` bytes) plus `O(1)` per element read/write (`2`–`3` word ops + `8` bytes). Capped at `1,048,576` elements.
  - **Search-global `table.NAME[EXPR]`:** Persistent across backtracking and siblings within an evaluation and serialized in `Pilot-v39-work-v9` checkpoints (`set table.act[v] = val`, direct read `table.act[v]` or `get(table.act, v)`, `table_len(act)`). Direct bracket reads also work for `path[EXPR]` and `search[EXPR]`. Up to `64` distinct named tables per run, each up to `1,048,576` elements, backed by copy-on-write `Arc<Vec<i64>>` for fast in-place updates while keeping `History` snapshots isolated and billing deterministically independent of host refcounts. `registers` JSON omits `"tables"` when unused and reports `"tables":{"NAME":{"len":N}}` when non-empty.
- **Factor-graph, binding, math & decision-trail introspection:**
  - **Formula structure (node-only, rejected in `after` hooks):** `num_vars`, `clause_count`, `unit_count`, `clause_len(c)` (bills `1` `clause_visit`), `clause_lit(c, j)` (bills `1` `literal_read`), `unit_lit(i)` (bills `1` `literal_read`), and `var_active(v)` (populates a node-local bitmap once on first call, invalidated automatically whenever a pass mutates `F`, then $O(1)$ per lookup).
  - **Bindings & integer math:** `var(binding)` / `lit(binding)` extract a single variable ID or signed DIMACS literal from a `let` binding; `lit_var(l)`, `lit_sign(l)` (`-1`/`0`/`+1`), `abs(x)`, and exact floor integer square root `isqrt(x)` (for true integer UCB1 exploration terms).
  - **Decision-trail introspection (available in both nodes and `after` hooks):** `path_depth`, `path_lit(d)` (`0 <= d < path_depth`, signed DIMACS literal for `split`/`choicesplit` steps, `0` for non-literal splits), `last_child_lit`, and `last_child_var` (`last_child_lit` is also included in `last_child` JSON).
- **Dynamic-length RUP clause learning & shared ranked selector cache:**
  - `add-clause --rup-scratch LO..HI` and `add-clause --rup-table NAME LO..HI` read a variable-length slice of signed DIMACS literals (skipping `0` sentinels, up to 4,096 elements) and verify it with the kernel RUP checker. Rejected `--rup*` clauses honestly bill RUP verification work and return a recoverable `not_rup` target error for `try add-clause --rup-table conf 0..len - 1 else noop`.
  - Ranked `@top-*` selectors (`@top-var`, `@top-jw`, `@top-bal-var`, `@top-big-var`, `@top-bve-var`, `@top-bve-shrink`, `@top-cut-var`, `@top-sim-eq`) share their discovered ranked list across `#1..#k` within a formula generation, so multi-candidate re-ranking (e.g., `TopK + VSIDS`) pays full discovery once and $O(1)$ cache hits for subsequent ranks.
- **Upgraded `after` hooks:** Now support `set table.NAME[EXPR] = VAL`, direct `table.NAME[EXPR]` / `path[EXPR]` / `search[EXPR]` reads, local `int NAME = EXPR`, `for VAR = LO..HI do { ... }` loops, and nested `if ... then ... else ...` arms (still strictly non-recursive, validated eagerly at split time, rejecting formula/`scratch`-only functions, and bounded by `MAX_HOOK_OPS = 65_536`).
- **Budget-governed loops & mutable local `int` accumulators:**
  - `int NAME = EXPR` can rebind existing local integers (except active `for` loop variables, which are locked until loop exit) and is directly usable in `if` / `while` conditions alongside DSL calls (`var_active(v)`, `scratch[i]`, `table.act[v]`, `abs(x)`, `isqrt(x)`). Locals bound in both arms of an `if ... else ...` remain visible in subsequent guards, and helper macros inherit active caller `int` locals.
  - `for VAR = LO..HI do ...` supports up to `65,536` iterations (empty ranges `HI < LO` execute `0` iterations cleanly). Pure compute instructions (`int`, `set`, `clear scratch`, `for`, `{ ... }`, and `if`/`noop` inside `for` loops) draw from a `262,144`-step compute fuel pool governed by cost budgets, while formula/control instructions and `while` retain a default `4,096` control fuel cap.
- **`work-v9` & Coq Section 31 (`240 Qed.`, `0 Admitted.`, `0 Axiom`):** Checkpoints use `Pilot-v39-work-v9`. Section 31 of `spec/BlackboardSpec.v` certifies trail-conflict clause entailment (`trail_conflict_clause_entailed`), learned-clause equisatisfiability (`trail_learned_clause_equisat`), sibling-unit implication (`trail_conflict_forces_sibling_unit`), and conflict-driven refutation-tree UNSAT soundness (`conflict_driven_root_unsat_sound`) for arbitrary stateful Pilot strategies over the stateless RFS kernel.

### Example: Pure-Pilot Belief Propagation Decimation (`BP-Decide`)

```text
macro bp_decide = pass t0 ; if active-at-most 12 then solve-leaf else { clear scratch ; int nv = num_vars ; for iter = 1..2 do { for v = 1..nv do set scratch[nv + v] = 0 ; for c = 0..clause_count - 1 do { int k = clause_len(c) ; for j = 0..k - 1 do { int lj = clause_lit(c, j) ; int vj = lit_var(lj) ; int sj = lit_sign(lj) ; int pf = 1000 ; for r = 0..k - 1 do { if r != j then { int lr = clause_lit(c, r) ; int vr = lit_var(lr) ; int sr = lit_sign(lr) ; int pf = (pf * (1000 - sr * get(scratch, vr))) / 2000 } } ; set scratch[nv + vj] = get(scratch, nv + vj) + sj * pf } } ; for v = 1..nv do { if var_active(v) == 1 then { int raw = clamp(get(scratch, nv + v), -1000, 1000) ; set scratch[v] = clamp((get(scratch, v) + raw) / 2, -950, 950) } } } ; int best_v = 0 ; int best_mag = -1 ; int best_lit = 0 ; for v = 1..nv do { if var_active(v) == 1 then { int b = get(scratch, v) ; int mag = abs(b) ; if mag > best_mag then { int best_mag = mag ; int best_v = v ; if b < 0 then int best_lit = -v else int best_lit = v } } } ; split {best_lit} recurse bp_decide }
eval-seq bp_decide
audit-work
```

### Example: Pure-Pilot Conflict-Driven VSIDS + Phase Saving (`Pilot-VSIDS`)

```text
macro bump = if last_child_conflict == 1 then { set search.conflicts = get(search.conflicts) + 1 ; if last_child_var > 0 then { set table.act[last_child_var] = get(table.act, last_child_var) + 200 ; set table.phase[last_child_var] = -lit_sign(last_child_lit) } ; for d = 0..path_depth - 1 do { int tv = lit_var(path_lit(d)) ; if tv > 0 then set table.act[tv] = get(table.act, tv) + 100 } ; if get(search.conflicts) % 4 == 0 then { for v = 1..table_len(act) - 1 do { set table.act[v] = (get(table.act, v) * 3) / 4 } } } else { if last_child_var > 0 then set table.phase[last_child_var] = lit_sign(last_child_lit) }
macro vsids = pass t0 ; if active-at-most 12 then solve-leaf else { int nv = num_vars ; int best_v = 0 ; int best_score = -1 ; for v = 1..nv do { if var_active(v) == 1 then { int sc = get(table.act, v) ; if sc > best_score then { int best_score = sc ; int best_v = v } } } ; int ph = get(table.phase, best_v) ; if ph < 0 then int best_lit = -best_v else int best_lit = best_v ; split {best_lit} recurse vsids after bump }
eval-seq vsids
registers
audit-work
```

## v38.1 · Uncapped Metered Registers, Rich Hooks, `else try`, Symbolic Params & `sym-break auto`

- **Uncapped metered register banks (`path` and `search`):** Removed the 16-register ceiling and 0..15 index limit. Policies can initialize any number of named registers and any non-negative indexed slot (`search[EXPR]`, `path[EXPR]`, `get(search, EXPR)`). Every write copies on write and charges work linearly in bank size (`3 + key_len + bank.len()` word ops + full bank bytes copied); reads on banks larger than 16 entries additionally charge B-tree lookup depth (`ceil(log2(len))` word ops and 8 bytes/level). Negative indices are rejected cleanly.
- **Richer `after` return hooks:** Hook guards now support `or`, `and`, and parentheses `(...)` with left-to-right short-circuiting. `then` and `else` arms accept either a single `set` or a brace-grouped sequence `{ set search.a = ... ; set search.b = ... }` (up to 64 total `set` assignments across a hook, still strictly non-recursive and restricted to `search` registers).
- **Right-recursive `else if` / `else try` chains & `{ ... }` statement blocks:** Inline chains like `if active-at-most 14 then solve-leaf else try choicesplit @smallest-eo recurse go else split @top-bal-var recurse go` parse cleanly without boilerplate helper macros. Brace-grouped blocks `{ step1 ; step2 }` work inside `if`/`try`/`while`/`repeat`/`for` arms — enabling multi-statement arms and unambiguous nested conditionals like `if active x then { try sym-break auto else split x recurse leaf } else solve-leaf` and `try { if n > 0 then ... } else ...` (while unbraced dangling-`else` forms like `if C then try A else B` are still rejected eagerly).
- **Symbolic macro parameters & `sweep-param --budget=COST`:** Parameterized macros (`macro arm(ID, SEL) = ...`), `sweep-param`, and `portfolio` now accept `@selector`, `-@selector`, and identifier arguments in addition to finite numbers (while still rejecting `NaN`/`inf` and syntax-smuggling characters). `sweep-param --budget=COST NAME ...` caps each trial independently so slow selectors hit `CUTOFF` cleanly without stalling the sweep.
- **Metered automatic symmetry discovery (`sym-break auto` and `@top-sym`):**
  - `sym-break [mode=compact|auto] [prefix=K] [limit=L] auto` (default `limit=32`, range `1..=256`) deterministically discovers verified direct transpositions (locally pre-filtered in $O(\deg)$), uniform-stride and contiguous $k$-cycles ($3 \le k \le 8$, e.g., 3-color cycles on Schur/VdW/Grötzsch and cyclic pigeon shifts on PHP), uniform-stride block involutions, intra-block mirrors (N-Queens), and block-reversal mirrors (palindromic VdW reversal), verifying every candidate against the exact sorted clause multiset before emitting lex clauses. If no verified symmetry is found within `limit`, it returns recoverable target error `no_symmetry` (use with `try sym-break auto else noop`).
  - The `@top-sym` selector returns the leading variable pair of a discovered verified symmetry (usable with `has @top-sym` to guard probes or `sym-break auto`).
  - **Composing multiple `sym-break` steps:** Because lex-leader clauses added by a first `sym-break` break any subsequent permutation that does not preserve those new clauses, compose multiple breaks using (1) **disjoint cycles/pairs** (e.g., `(0↔1)`, `(2↔3)`), (2) a **single multi-element cycle** (`1:2:3` or `blocks=Hx1 1:7:13:...`), or (3) **orthogonal axes via `skip=` + `prefix=`** (e.g., breaking color symmetry on a graph-automorphism fixed point first with `skip=10 prefix=2`, leaving the dihedral vertex symmetry intact for the next `sym-break`).
- **JSON schema consistency & `.pilotcp` framing (`Pilot-v38.1-work-v8`):**
  - `autopilot`, `eval-seq`/`resume`, and `portfolio` (including per-attempt entries) now consistently include `verdict`, `logical_verdict`, `mem_cost`, `solver_cost`, `selector_cost`, and `total_cost`.
  - `portfolio` populates `audit-work` (verifying `planning_cost + attempts_total_cost == total_cost` and per-attempt consistency).
  - `inspect-learning` emits `hook_overhead_cost` alongside `hook_overhead` (integer cost spent in hook dispatch/guards outside per-register writes).
  - Note: `.pilotcp` files begin with an ASCII header line (`Pilot-v38.1-work-v8\n`) followed by binary-framed checksum/payload data; read them as binary bytes rather than raw UTF-8 text.

| Command (`--json`) | Verdict fields | Work fields | `audit-work` |
|---|---|---|---|
| `autopilot` | `verdict`, `logical_verdict` | `mem_cost`, `solver_cost`, `selector_cost` (`0`), `total_cost` | — |
| `eval-seq` / `resume` | `verdict`, `logical_verdict` | `mem_cost`, `solver_cost`, `selector_cost`, `total_cost` | Yes |
| `portfolio` (+ attempts) | `verdict`, `logical_verdict` | `mem_cost`, `solver_cost`, `selector_cost`, `total_cost`, `planning_work` | Yes |
| `inspect-learning` | `verdict` | `total_cost`, `hook_cost`, `hook_overhead`, `hook_overhead_cost` | Embedded (`audit`) |

## v38 · Compiled AST, `work-v8`, and Coq certification

- **Compiled top-level AST (`src/pilot/program/ast.rs`):** Sequences and called policy macros are parsed once into a typed `Stmt` tree before execution (with per-macro AST caching across calls). Syntax errors in untaken `if`/`else`/`try` arms, invalid loop bounds, malformed conditions, and ambiguous nested `if ... then try ... else ...` / `try if ...` blocks fail eagerly instead of silently stealing `else` or failing late.
- **Eager hook & indexed-`get` validation:** `split ... after HOOK` statically validates every condition, comparison, indexed LHS `search[EXPR]`, and RHS integer expression at split time while still permitting runtime-guarded expressions (such as short-circuited division by zero). Indexed `get(scope, expr)` inside guards is likewise validated at parse time.
- **Bound-EO `choicesplit` ALO re-verification:** Binding `let g = @smallest-eo` records the formula generation. If an intervening formula-mutating step (such as `pass bce`) runs before `choicesplit g recurse ...`, Pilot runs a metered `choicesplit:verify` check to ensure the At-Least-One clause $\bigvee g$ is still present in the current formula, recovering cleanly via `try` (`non_eo`) if it was removed.
- **`work-v8` reconciliations & `Pilot-v38.1-work-v8` checkpoints:**
  - Outer `m2`, `m3` (length ≥ 3; distinct from strictly ternary `residual_m3`), `m4` (length ≥ 4), and `max_len` now use direct clause-header scans (matching normalization recipe `m2` cost-for-cost), and `avg_len` runs in $O(1)$.
  - `adaptive::Window::push` now always copies on write and charges `32 + 32 * len` logical bytes independently of host `Arc` reference counts, matching `Memory::assign` and preserving exact cost across checkpoint save/resume.
  - Budget stops in `and`/`or`/`not` guards now return immediately without emitting spurious `short_circuit` trace events.
- **Rocq/Coq certification (`spec/BlackboardSpec.v`, Sections 27–30, 233 `Qed.`, 0 `Admitted.`, 0 `Axiom`):** Formally certifies Pilot policy-independent soundness ($\pi(F, H, B) \to A$) and extended partitions (`eqsplit`, `xorsplit`, `clausesplit`, `choicesplit` under ALO entailment), programmable Tier-0 recipes and `big_acyclic` (no 2-hop chain, no directed cycle, no nontrivial SCC, pure-literal SAT), verified `sym-break` orbit lex-leader prefix equisatisfiability and `mode=compact` equivalence, and `work-v8` streaming-carry conservation / checkpoint billing invariance.

## v37-u · Learning during search

A split can choose a strategy, remember its index on the path and update that strategy's score when each child returns. Try this in Solo mode on a formula large enough to split.

```text
macro sail = fixpoint compact ; if scc_calls == 0 then scc
macro learn = if last_child_conflict == 1 and last_child_depth <= 8 then set search[get(path.arm)] = clamp((4 * get(search,get(path.arm)) + last_child_cost) / 5,0,1000000000) else set search.skipped = get(search.skipped) + 1
macro balanced = set path.arm = 0 ; try split @top-bal-var recurse fly after learn else split @top-var recurse fly after learn
macro big = set path.arm = 1 ; try split @top-big-var recurse fly after learn else split @top-var recurse fly after learn
macro choose = if get(search,1) < get(search,0) then big else balanced
macro fly = normalize track fixpoint sail ; set path.yield = recent_scc_equivs(4) ; if m <= 100 and active-at-most 22 then solve-leaf else choose
eval-seq fly
audit-work
inspect-learning fly register=search._1 tail=4
```

Slot 0 follows the balanced selector and slot 1 follows BIG. Both start at zero, so ties choose balanced. Each refuted child through depth eight contributes one fifth of the new score. Other returns increment `search.skipped`. The hook updates the **parent's** chosen slot even if a descendant used another strategy. The fallback belongs to the same strategy. The `path.yield` write makes recent SCC productivity visible for inspection. Remove that write to save its cost when you have finished observing it.

### Store measurements and address slots

* In an ordinary `set`, use scalar policy metrics directly. Examples include `set search.size = n`, `set search.y = last_scc_equivs`, `set search.cost = recent_scc_cost` and `set path.bins = residual_m2` after caching the required field. Recent SCC windows accept 1–32 attempts. A local integer of the same name takes precedence. The metric must be available, finite, integral and strictly between −2^53 and 2^53. A fractional result fails before integer arithmetic. Integer literals, registers and feedback retain checked signed 64-bit arithmetic.
* Write `set search[EXPR] = VALUE` and read `get(search,EXPR)`. The same syntax works for `path`. Indices are checked from 0 through 15, with no wraparound. The canonical names `_0` through `_15` identify these slots in reports, filters and checkpoints. For example, `get(path._2)` reads slot 2. Named and indexed writes share the 16-entry limit in each bank. An unwritten slot reads as zero. In guards, use an integer index, register or child feedback expression. Compute metric-dependent indices in an ordinary assignment first.
* Use `min(a,b)`, `max(a,b)` or `clamp(value,low,high)` in integer expressions. All arguments are checked before selection. Inverted bounds and intermediate overflow fail.
* A hook instruction accepts `if A OP B and C OP D then set search.x = E else set search.y = F`. Additional comparisons are allowed. Tests short-circuit left to right and only the selected arm executes. Both destinations must be search registers. A conditional counts as one instruction. Hooks have access to the parent's path, search state and child feedback. Use a path register to capture a node metric before splitting.

### Measure a return

The following values describe the entire decided child, including restriction and completed descendants. They exclude its own return hook. `last_child_removed` still measures only the initial restriction. Values start at zero and are also available in `last_child` JSON without the prefix.

| Operand | Measurement |
|---|---|
| `last_child_solver_cost`, `last_child_selector_cost` | Their sum is `last_child_cost`. Inner hooks contribute to selector work. |
| `last_child_leaf_cost`, `last_child_leaf_calls` | Solver cost and calls for explicit Pilot leaf solves |
| `last_child_scc_cost`, `last_child_equivs` | Explicit normalization SCC work and equivalences published by those steps |
| `last_child_splits` | Change in the solver split counter after entering the edge |

Leaf and SCC cost are breakdowns. Adding them to the solver total would count that work twice.

### Inspect a learning run

`inspect-learning NAME [arm=path.arm] [register=search.NAME] [tail=N]` evaluates a fresh policy and emits a JSON report. The command leaves the previous evaluation and its registers intact. The diagnostic bookkeeping adds no policy cost.

* `registers` reports writes, value changes, minimum and maximum written values, last write and hook cost by destination. A path's last write can differ from its restored value. The trajectory retains the last 32 matching writes by default, with a range of 1–1024. The register filter applies only to this trajectory. Check `truncated` before interpreting it.
* `arm` chooses the register sampled at each split. `transitions` counts changes between consecutive decisions in DFS order. For each strategy, `decisions` counts splits and `children` counts decided returns. `mean_reward` is mean input literals removed by the initial restriction, zero if there are no returns. A policy can use a different score internally.
* Strategy `total_cost` sums inclusive child costs. `direct_cost` subtracts nested child costs to avoid overlap. These measure work inside completed edges. Root policy work and root return hooks lie outside the edges. Use the report's top-level `total_cost` for the entire run.
* `hook_cost` at the top level equals the sum of the per-register instruction charges and `hook_overhead` for dispatch and skipped instructions. `trace-policy fly only=register` includes individual hook writes. Use `only=after` to see grouped returns.

Accounting remains **work-v7**. Metric reads include the ordinary traversal and scratch charges plus checked conversion. Indexed access pays for index evaluation and bounds checks in addition to bank access. Comparisons, arithmetic, selected writes and bank copies use the same streaming carry as the surrounding policy. Disk checkpoints use `Pilot-v37-u-work-v7` to preserve the new subtree counters. Resume older checkpoints with the binary that wrote them.

## v37-t · Registers and child feedback

Start with `--pilot-solo`. The following policy counts completed children and switches which polarity it visits first after three refuted children. The switch illustrates feedback. It is not a recommended threshold for every formula.

```text
macro learn = set search.children = get(search.children) + 1 ; if last_child_conflict == 1 then set search.failures = get(search.failures) + 1
macro branch = if get(search.failures) >= 3 then split -@top-var recurse fly after learn else split @top-var recurse fly after learn
macro fly = set path.level = get(path.level) + 1 ; pass t0 ; if active-at-most 16 then solve-leaf else branch
eval-seq fly
registers
audit-work
trace-policy fly only=after tail=3
```

### Choose a lifetime

| Syntax | Lifetime |
|---|---|
| `int k = 1` | Local to one policy node. Read with `{k}`. |
| `set path.k = get(path.k) + 1` | Children inherit the parent's snapshot. Each return restores that snapshot before the hook runs. |
| `set search.k = get(search.k) + 1` | Persists across backtracking and siblings in one DFS evaluation. |

Each persistent bank holds up to 16 written names. Unwritten names read as zero without consuming a slot. Use a letter followed by letters, digits or underscores, with at most 32 ASCII characters in total. The two banks have independent names. A fresh evaluation, trace, or comparison side starts with empty banks. A checkpoint resumes its own banks, pending callbacks and histories.

Use checked signed 64-bit integer arithmetic for assignments, including local integers, `get(scope.name)`, child measurements, parentheses and `+ - * / %`. Integer division truncates toward zero. Overflow and division by zero fail. For example, `set search.limit = get(search.limit) * 2` doubles a limit. Initialize it first if you need a positive value. Register reads also work in ordinary and normalization guards. Those guards use Pilot's numeric expressions and reject register operands outside ±2^53. A normalization recipe can read registers. Put assignments in the enclosing policy.

```text
macro test = fixpoint compact ; if scc_calls == 0 or last_scc_equivs >= get(path.threshold) then scc
eval-seq set path.threshold = 8 ; normalize track fixpoint test
registers
```

`registers` shows the final banks and last child of the most recent evaluation or resume. JSON also exposes `policy_profile.registers` and `policy_profile.last_child`. A cutoff report may show partial node work. Replay starts at the saved frontier, so discarded partial writes never accumulate twice. `trace-policy fly only=register` shows ordinary assignments and hook writes. Use `only=after` for grouped hook updates.

### Learn from a completed child

Append `after NAME` to a recursive `split`, `eqsplit`, `xorsplit`, `clausesplit` or `choicesplit`. The named hook runs once on return from each decided child, including immediate conflicts. Inner returns run first. On an early SAT exit the successful path unwinds. Unvisited siblings, partial children and unresolved subtrees do not generate completion updates.

Hooks contain 1–32 semicolon-separated assignments within 4096 bytes. The simplest forms are `set search.NAME = EXPR` or `if A OP B then set search.NAME = EXPR`, where OP is one integer comparison. Chained comparisons and an optional else arm are described above. The hook reads the restored parent path, current search registers and returning child's measurements. It has no node-local variables. Later assignments see earlier writes. Hooks cannot change the formula, choose a branch, override a verdict or launch more search. A return and its hook finish atomically before the next edge budget check. Allow for overshoot when sizing a tight budget.

The latest completed child is readable in subsequent nodes, including without a hook. Before the first completion these values are zero.

| Metric | Meaning |
|---|---|
| `last_child_cost` | Solver and selector cost from restriction through the subtree, including nested hooks and excluding this return's hook |
| `last_child_nodes` | Change in solver-reported search nodes over the subtree. An immediate conflict can use zero nodes. |
| `last_child_removed` | Input literals removed by the initial branch restriction, clamped at zero |
| `last_child_conflict` | 1 for a refuted child, 0 for a successful child |
| `last_child_depth` | Child depth relative to the evaluation root |
| `last_split_imbalance` | Absolute gap in restricted input literal counts for the second child of each consecutive sibling pair, zero on the first |

Do not add subtree cost across all depths to reconstruct the total. Ancestors include descendants. For a nonoverlapping sum, filter by depth, for example `if last_child_depth == 1 then set search.cost = get(search.cost) + last_child_cost`.

### Match search contexts

```text
macro plain = pass t0 ; if active-at-most 16 then solve-leaf else split @top-var recurse plain
diff-policy fly plain align=path count=128
diff-policy fly plain align=residual count=128
```

`align=dfs` keeps the original traversal-order comparison. `align=path` matches ordered decision labels from the root, so reversing sibling order still matches the same signed decisions. `align=residual` matches the ordered **incoming** formula fingerprint before running the policy. Repeated keys pair in encounter order without reuse. Each side retains at most the requested prefix (1–1024 nodes). Check `paired_nodes` and `truncated`. Unmatched nodes can occur even when the prefix fits. Matching a path does not establish equal formulas. Matching a fingerprint does not establish identical history.

* `left_node` and `right_node` identify the paired DFS indices. First differences follow left traversal order. `first_state` reports post-policy register, feedback and SCC history differences independently of the structural differences that define the work boundary.
* `selector_delta` and `operation_deltas` are right minus left over the full runs. Each side includes `operations`, `selector_cost`, `leaf_sizes`, final registers and the audit. Operations already include selector charges.
* `common_nodes` counts pairs with equal incoming fingerprint, post-policy residual or terminal result, and branch or finish decision. `common_node_cost` and `other_node_cost` measure recorded nodes in and outside that set. A split owns its restrictions and hooks. A node owns its explicit leaf solve. `outside_node_cost` accounts for the remaining work, including beyond the prefix. The three cost fields sum to the side's total.

### Accounting migration

Use **work-v7** baselines and `Pilot-v37-u-work-v7` checkpoints. Resume old checkpoints with their original binary. The cost weights are unchanged. The active-variable audit found that identical `n` scans received different charges inside and outside recipes. Both now use the same bitmap traversal as `active-at-most` and cached active marking.

* Bitmap initialization costs one logical byte per slot. Each visited occurrence bills one literal read and two word operations. A first mark adds one byte and one increment. A bounded scan additionally bills its bound checks and stops on the first excess variable. Cached accumulation also initializes an eight-byte counter.
* Empty banks have implicit zero values. Register access bills name handling and an eight-byte value. A write copies the occupied bank's logical names and values and charges the new write. Snapshot sharing across siblings costs no payload copy. This rule is independent of host reference counts.
* Arithmetic, feedback reads and hook updates bill selector work. Hook dispatch includes eight word operations and 48 logical bytes for the feedback snapshot. Profile reporting, trace formatting and alignment are diagnostic work outside the strategy clock.

## v37-s · Adaptive sweeps and paired diagnostics

In `--pilot-solo`, try a policy that allows another SCC traversal when the preceding traversal published at least eight equivalences. On a new node, sample until there are three graphs in the last four attempts. Thereafter, recent equivalences or the retry clock can trigger a new sample.

```text
macro full = pass t0 ; if n <= 16 then solve-leaf else split @top-var recurse full
macro sweep = fixpoint compact ; if last_scc_equivs >= 8 or ( scc_calls == 0 and ( recent_scc_graphs(4) < 3 or recent_scc_equivs(4) > 0 or cost_since_scc >= 40000 ) ) then scc
macro glide = normalize track fixpoint sweep ; if active-at-most 16 then solve-leaf else split @top-var recurse glide
compare-policy full glide
diff-policy full glide count=128
trace-policy glide from=1000 count=50 only=guard
trace-policy full only=scc tail=8
```

Each command runs its own searches under the current limits. The thresholds are examples. The two trace commands show how to inspect a late range of the adaptive run and the final eight SCC events of native T0. Short searches can have an empty late range.

### Measure the last sweep

The following numeric operands work inside normalization guards and in subsequent policy conditions. They start at zero for each `normalize`. Each primitive updates its own group, so a compact sweep preserves the last SCC measurements. Existing counters such as `scc_equivs` still sum over the entire scope. Use `scc_calls > 0` to distinguish a zero result from no invocation.

| Last primitive | Measurements |
|---|---|
| `compact` or `compact plain` | `last_compact_cost`, `last_compact_removed` (input literals), `last_compact_units`, `last_compact_equivs` |
| Any SCC mode | `last_scc_cost`, `last_scc_vertices`, `last_scc_edges`, `last_scc_units`, `last_scc_equivs`, `last_scc_productive` |

Productive is 1 for a traversal that publishes new facts and continues. A skipped call replaces the prior SCC measurements. These values reuse the deltas from the operation profile. Metric reads, arithmetic and comparisons follow normal predicate billing. `pass t0` can be traced but does not populate recipe counters or history.

### Query a shorter history

Add a literal width from 1 through 32 to any `recent_scc_*` metric. For example, `recent_scc_equivs(4)` counts equivalences on the newest four attempts and `recent_scc_graph_cost(8)` sums graph work within the newest eight attempts. A skip occupies a slot. A partial window uses every available sample up to the width. No samples give zero. Unqualified metrics retain their previous meaning and cost.

Use `normalize track` to write history. A suffix query reads the existing circular buffer directly. It charges for the width and available length, then for indexing and aggregating visited entries. Attempt counts need no scan. No additional window is stored.

### Test the leaf bound

`if active-at-most 16 then solve-leaf` tests the same property as `n <= 16`. Supply a nonnegative integer. It works in a recipe or a policy and can be combined with Boolean operators. The bound can be established immediately when the declared variable range fits. Otherwise Pilot initializes a bitmap and scans units followed by clause literals until the first excess distinct variable. It bills initialization, literal reads, tests, marks, increments and comparisons. Traces show the number of reads. An exact count can be cheaper on a small or repetitive residual, so measure both on your collection.

### Navigate traces

Use `trace-policy NAME [from=I] [count=N] [only=FILTER] [tail=K]`. The original `trace-policy N NAME` also works. Supply the count only once.

* `from` is a zero-based DFS policy node index. `count` selects 1–1024 nodes, default 1024. These options restrict output. The search continues under the session limits.
* `only=scc` selects SCC primitives, outcomes and history updates. `only=productive` retains productive outcomes. `only=guard` includes policy and recipe comparisons, short circuits and recipe branches. Exact event kinds such as `primitive` and `history` are also accepted.
* `tail=K` retains the last 1–4096 matching events. Without an explicit node count the tail ranges over the rest of the run. Filtering precedes tail selection. Check `truncated` for omitted ranges or capped output.
* Native `pass t0` emits compact and SCC steps from its actual loop. Its primitive cost are local work deltas. Initialization, other policy operations and rounding can affect totals. Use the returned audit for the entire run.

### Compare two search prefixes

`diff-policy LEFT RIGHT [count=N]` runs two named policies independently. It prints a JSON object in both output modes. The default prefix is 1024 policy nodes per side, with allowed counts of 1–1024. The bound controls diagnostic storage. To cap search work, set a cutoff separately.

* `first_normalization` reports the first different executed compact or SCC step. Step indices start at zero. A guard with the same resulting steps requires a guard trace to distinguish it.
* `first_residual` compares ordered formula fingerprints after the policy at each node, or the terminal verdict. A different fingerprint need not mean a different solution set.
* `first_branch` compares depth and ordered split or finish decisions. `same_decisions` describes those decisions only. A null comparison means insufficient coverage. Inspect `truncated`, `paired_nodes` and both verdicts before drawing conclusions.
* By default nodes are paired by DFS index. After paths separate, subsequent pairs can represent different subproblems. A null first difference means none was observed among paired nodes.
* `before_cost` is work entering the earliest differing node. `from_divergence_cost` includes that whole node and the rest of the run. Both are null if no difference was observed. Full-run totals include selector work. SCC and leaf figures describe their individual components. Check each side's audit for reconciliation.

Tracing and fingerprinting are diagnostic overhead outside logical policy work. Accounting remains `work-v7`. Save new checkpoints as `Pilot-v37-u-work-v7` and use the original binary for older files.

### Local counters

For checked increments and decrements, reassign a node-local integer and read it with braces. For example, `eval-seq int k = 1 ; int k = k + 1 ; int k = k - 1 ; if {k} == 1 then noop`. Use persistent registers or tracked history for decisions across nodes.

## v37-r · Resampling and decision traces

Use `--pilot-solo` to compare independent strategies. The policy below skips empty binary graphs, samples the first eligible mixed residual, and retries after 16 policy nodes even if recent yield was poor. A productive window also permits an earlier retry. When the guard is false, the stable compact sweep already suffices. There is no second sweep.

```text
macro round = fixpoint compact ; if residual_all_binary == 1 then scc solve else mixed
macro mixed = if residual_m2 > 0 and ( recent_scc_graphs == 0 or nodes_since_scc >= 16 or recent_scc_equivs * 10000 > recent_scc_graph_cost ) then scc equiv
macro adaptive = normalize track cached=lengths fixpoint round ; if n <= 16 then solve-leaf else split @top-var recurse adaptive
macro full = pass t0 ; if n <= 16 then solve-leaf else split @top-var recurse full
macro cheap = normalize fixpoint compact ; if n <= 16 then solve-leaf else split @top-var recurse cheap
trace-policy 4 adaptive
compare-policy full cheap adaptive
```

The thresholds are illustrative. On a pure binary residual the example always requests a decision. On a mixed residual, a skipped attempt cannot suppress the first real sample.

### Select only the fields you read

Write `normalize`, optional `track`, optional cache selection, then the recipe. Combine selections with commas and no spaces.

| Option | Available after stable compaction | Maintenance |
|---|---|---|
| `cached=binary` | `residual_all_binary` | One flag updated for each emitted clause |
| `cached=lengths` | `residual_m2`, `residual_m3`, `residual_long`, `residual_all_binary` | Three length counts, no active bitmap |
| `cached=active` | `residual_n` | Active-variable bitmap and distinct count |
| `cached` or `cached=active,lengths` | All five fields | Both sets of costs |

The latest normalization replaces the previous snapshot. Evaluating an unavailable residual field fails in recipe and outer policy expressions. A measured zero remains valid. A short-circuited operand is never read. For example, after `normalize cached=binary fixpoint compact`, use `n` for an ordinary scan or add `active` to the selection before reading `residual_n`.

### Sample again after an idle graph

Only `normalize track` updates the 32-attempt window and the two clocks. These metrics work in outer numeric predicates and normalization guards.

| Metric | Meaning |
|---|---|
| `recent_scc_attempts` | Alias for `recent_scc_calls`, including skips |
| `recent_scc_graphs` | Attempts that actually traversed a graph, including idle traversals |
| `recent_scc_graph_cost` | SCC cost for those traversals alone |
| `nodes_since_scc` | Difference in DFS policy node indices since the last tracked graph |
| `cost_since_scc` | Solver plus selector cost elapsed since that graph finished, including its history write |

Before the first tracked graph both clocks measure from search start. Skips enter the window but leave the clocks running. The clocks span siblings and survive resume. Accounting stays at `work-v7`. History writes include the two 64-bit clock values on a graph traversal. Read costs include the clock arithmetic or the window scan. Use `Pilot-v37-u-work-v7` checkpoints with this build and resume older files with their original binary.

### Inspect a decision

`trace-policy N NAME` runs one named policy from the current frame with fresh history and the session limits. N is 1 through 1024. It limits recorded DFS policy nodes, starting at node 0. The search itself continues under the usual cutoffs. To limit search work set `cutoff-cost` separately.

In JSON mode, inspect the `trace_policy` event. Rows give node, depth, kind, charged cost and detail. They show evaluated numeric comparisons, Boolean shortcuts, normalization branches, primitive costs, SCC outcomes and history writes. The trace covers policy comparisons and normalization decisions. Use the full audit for costs such as splits or leaf work. Output is capped at 4096 rows and 512 bytes of detail per row before a truncation marker. Check `truncated` for omitted information. Formatting may affect elapsed time. It adds no policy cost, changes no decisions and preserves the previous evaluation and audit.

### Compare runs with cutoffs

`compare-policy` reports `completed`, `agreement` among completed verdicts, and `complete_agreement` only when everyone decides and agrees. Each row gives `ratio` for cost and `node_ratio` for nodes relative to the first policy. Missing decisions or a zero denominator produce null.

For collections, add `--penalty 2 --cutoff-cost 25000000` to score every undecided case as 50 million cost. This optional arithmetic mean uses actual work for decisions, including any primitive overshoot. Choose a multiplier large enough for your workload.

* `sat`, `unsat`, `cutoff` and `incomplete` count outcomes. Wins, ties and losses compare cost against the first policy on jointly decided cases.
* `geomean_ratio` and `geomean_node_ratio` use positive paired values. The `common_` versions require agreement and positive values across all policies on the same cases. Empty samples yield null. Inspect the corresponding pair counts before comparing policies.

## v37-q · Comparing search policies

### Read the residual cheaply

Write `normalize [track] [cached] fixpoint RECIPE` in that order. With `cached`, each compact sweep counts active variables (`residual_n`), binary and ternary clauses (`residual_m2`, `residual_m3`) and clauses of length four or more (`residual_long`). `residual_all_binary` is 1 when both longer counts are zero and 0 otherwise. These describe the latest sweep. Use them after stable compaction. The counters reset at the next normalization.

The compact cost includes scratch initialization, literal reads, marking variables and updating counts. Repeated reads avoid rescanning the formula. For one cheap decision, the extra bookkeeping can outweigh the savings. Ordinary compaction and native T0 keep their previous costs.

### Choose an SCC action

| Step | Effect |
|---|---|
| `scc solve` | Decide a binary residual without publishing equivalences. Skip mixed inputs. Without caching, checking eligibility incurs clause visits. |
| `scc equiv` | Check for conflicts and publish equivalences. Leave model construction to another step. |
| `scc` | Keep the combined behavior. |

All three use the SCC cost row. Each call increments one of `scc_models`, `scc_conflicts`, `scc_skipped` (no graph), `scc_idle` (graph without publications) or `scc_productive` (new facts, search continues). A guard that bypasses the step makes no call. Prefix each with `recent_` to query the rolling window populated by `track`. The probing profile reports aggregate outcomes.

Normalization guards support `not`, `and`, `or` and numeric expressions with `+ - * / %`. Use spaces around operators. Boolean evaluation short-circuits from left to right. Each evaluated comparison charges for operands, arithmetic, comparison and any scans. Nonfinite arithmetic fails. For example, `residual_all_binary == 1 or big_acyclic == 0` avoids the graph check on binary inputs.

### Compare on one frame or a collection

`compare-policy` takes at least two named policies. Each starts on the current frame with independent history and the same limits. The command preserves the previous evaluation and audit. JSON rows include verdict, SAT witness verification, nodes, splits, solver and selector cost, total, profile and audit. Agreement considers decided rows only, so one decision counts as consistent and zero yields null. Check verdicts for incomplete runs. Ratios divide total cost by the first policy's total and require a decided pair and a positive baseline.

```sh
python3 scripts/compare_policies.py --binary target/release/blackboard_sat \
  --macro 'full = pass t0 ; solve-leaf' \
  --macro 'cheap = normalize fixpoint compact ; solve-leaf' \
  --policies 'full cheap' --cutoff-cost 1000000 puzzles/
```

Use small inputs for this leaf-only example. Files and directories are accepted. Directories include nested *.cnf files. The script emits JSON with per-case rows and geometric mean ratios over positive decided pairs. Compare pair counts before interpreting means. Disagreement, a failed witness check or an inconsistent audit gives a nonzero exit.

## v37-p · Adaptive normalization

The accounting model remains `work-v7`. The checkpoint header is `Pilot-v37-u-work-v7`. Resume old checkpoints with their original build.

### Decide after compaction

```text
macro round = fixpoint compact ; if m2 > n then scc
macro fly = normalize track fixpoint round ; if n <= 16 then solve-leaf else split @top-var recurse fly
eval-seq --model fly
audit-work
```

The guard sees the compacted residual. It requires stable compaction first. A skipped SCC step leaves a clean residual for branching or leaf evaluation. A productive SCC step causes the enclosing fixpoint to repeat. The density test above is a heuristic and can miss useful SCCs.

Inside a recipe use `if A OP B then STEP [else STEP]` with spaces around operators. Operands may be unsigned integers, the counters below, `n`, `m`, `m2`, `big_dual` or `big_acyclic`. Both arms must be valid normalization steps. Use a named recipe for a sequence or nested decision. Combine comparisons as described above. Conditions cannot publish facts or make search decisions.

### Read the most recent scope

These numeric predicates start at zero and accumulate across all sweeps of one `normalize` instruction. They remain readable in that node until the next normalization. The separate `pass t0` instruction does not populate them.

| Metrics | Interpretation |
|---|---|
| `compact_rounds`, `compact_cost` | Number and aggregate solver cost of compact sweeps, including plain sweeps |
| `compact_units`, `compact_equivs` | New publications during compaction, excluding initial input units |
| `compact_removed` | Sum of positive decreases in literal count over sweeps |
| `scc_calls`, `scc_cost` | SCC instructions and solver cost, including fast exits without binaries |
| `scc_units`, `scc_equivs` | New publications from SCC analysis |
| `scc_vertices`, `scc_edges` | Tarjan traversal counts |

### Check implication graph viability

`big_dual` counts variables with both signs in binary clauses. `big_acyclic` returns 1 when no such variable exists. Each literal on a directed cycle needs both incoming and outgoing implications, which require opposite signs of its variable in the binary clauses. The check returns 0 as soon as it finds both signs. **Zero means inconclusive.** Neither metric builds a graph. They inspect binary clauses and use one byte of flags per variable plus the index-zero slot. Both are also ordinary policy operands.

```text
macro gated = fixpoint compact ; if big_acyclic == 0 then scc
eval-seq normalize fixpoint gated ; solve-leaf
```

Use this leaf example only for small residuals. Even an acyclic graph can benefit from the direct binary SAT exit. Skipping SCC can therefore cost more overall. Compare the guard's own cost before adopting it.

### Track recent productivity

`normalize track` records the last 32 SCC instructions in DFS order across nodes and completed siblings. Plain `normalize` reads the same history without adding samples. History starts empty per evaluation and survives disk replay. `recent_scc_calls` is the window length. The sums are `recent_scc_cost`, `recent_scc_equivs`, `recent_scc_units` and `recent_scc_conflicts`.

```text
macro thorough = normalize track fixpoint round
macro round = fixpoint compact ; scc
macro choose = if recent_scc_calls >= 8 and recent_scc_equivs == 0 and depth % 4 != 0 then normalize fixpoint compact else thorough
macro search = choose ; if n <= 16 then solve-leaf else split @top-var recurse search
eval-seq --model search
audit-work
```

Periodic resampling prevents an empty streak from disabling analysis permanently. History writes and copies appear under `scc-history`. In-scope comparisons, scans and scratch appear under `normalize:guard`. These operations use the selector clock. Ordinary unguarded, untracked T0 recipes retain native work parity. Reporting counters have no separate cost charge.

### Compare reductions on the current frame

```text
compare-normalize plain compact full
```

Omit the arguments for all three or supply a subset. Each trial starts on the same frame with a fresh board, no search handoff and no session cost caps. The instruction limit still applies. The command preserves the last policy score, witness and checkpoints. It compares reduction costs only. `plain` and `compact` run to compaction stability. `full` adds the SCC fixpoint. Here `full` means full T0, distinct from the complete optional reduction ladder.

JSON event `compare_normalize` includes one row per trial with built-in name, verdict, units, equivalences, cost, raw work and scope metrics. Unexecuted metrics may be absent. Open residuals include active variables, literal count and fingerprint. A terminal result has a null residual. Identical fingerprints are useful for checking identical outputs. Distinct fingerprints alone say nothing about logical equivalence.


## v37-o · Programming Tier 0

The following Solo policy implements the native T0 schedule, then solves by recursive partitioning. It uses no `pass`, `solve`, `solve-leaf` or Autopilot call. Try it on a small instance first. The ordinary flight limits still apply.

```text
macro round = fixpoint compact ; scc
macro norm = normalize fixpoint round
macro core = norm ; split @top-var recurse core
eval-seq --model core
audit-work
```

Run [the example](scripts/tier0.pilot) directly with `blackboard_sat --pilot-solo problem.cnf < scripts/tier0.pilot`. For an isolated comparison, define the macros above and run these commands on the same frame.

```text
eval-seq --model pass t0
audit-work
eval-seq --model norm
audit-work
```

A nonterminal normalization can leave an open residual. Append the same decision policy to both evaluations if you want a complete search comparison.

### What the macro controls

`normalize STEP` gives a recipe one private blackboard, working formula, scratch area and chronological lift stack. Use a named macro for a sequence. The entire recipe is checked before running it. The following instructions are scoped to normalization.

| Instruction | Effect |
|---|---|
| `compact` | Sweep the formula once. Apply known units and signed equivalences, simplify clauses, deduplicate binaries, materialize published pairs, detect complementary binary patterns and record model lifts. Newly discovered facts can affect clauses already visited. |
| `compact plain` | Perform the same sweep with complementary-pair inference disabled. Unit simplification, equivalence substitution and deduplication still run. |
| `scc` | After a stable sweep, inspect binary implications with Tarjan's algorithm. Detect contradictions, publish signed equivalences and return a lifted model when the residual is entirely binary. Skip graph construction if there are no binaries. |
| `fixpoint STEP` | Execute at least once. Repeat while the most recent primitive published facts that still need compaction. The convergence signal is the blackboard epoch, independent of the formula fingerprint. |
| Named recipe macro | Sequence these instructions on the same board. Use ordinary parameterless macro names inside the recipe. |

In `round`, the inner loop keeps compacting until there are no pending facts. The SCC step can then discover a new equivalence. The outer loop sends it back through compaction. The inner loop has already consumed its own changes, so a stable SCC step ends the outer loop immediately.

For a cheaper experiment, try `eval-seq normalize fixpoint compact` to omit graph analysis, or `eval-seq normalize fixpoint compact plain` to omit pair inference as well. These are weaker reductions. Their residual formulas may differ from T0.

### Safety and budgets

A recipe cannot insert arbitrary facts, make assumptions, split, or call other reduction passes. Calling `scc` without a stable compact sweep, leaving pending facts at scope exit, and cyclic or oversized macro expansion are errors. Write `normalize fixpoint compact` when a single sweep could leave facts pending. Only a clean residual and its lift records can become the next formula. Terminal SAT models are reconstructed inside the scope before earlier Pilot transformations are lifted.

Recipes use the normal nesting limit of 24 and share the node's configured control budget. Pilot checks the solver and combined budgets at primitive boundaries. A stopped recipe keeps the work already performed and discards its private partial state. A checkpoint replays the interrupted node from its input. A native `pass t0` is a single Pilot operation, so low cutoffs can yield different stopping points.

### Comparing work

Accounting is now `work-v7`. Recompute baselines and tune cutoffs again. The checkpoint header is `Pilot-v37-u-work-v7`. Use the original binary for older checkpoints.

For the complete recipe above, native T0 and Pilot use the same initialization, sweep and SCC implementations. They have separate control loops. With sufficient budget, the raw work vectors and MemCost match. The native profile has a `pass:t0` row. The recipe instead reports `normalize:init`, `compact` and `scc`, with charges attributed to the calling macros. Add the operation rows once. The macro rows are an alternative grouping. An early exit can omit later rows. A `compact plain` sweep has its own `compact:plain` row.

Epoch reads and comparisons are included in the shared primitive costs. Pilot dispatch and profile reporting follow the existing macro convention. Explicit policy arithmetic, predicates, selectors and cache invalidations still carry their usual costs. The [accounting walkthrough](README.md#how-cachecost-billing-works-work-v7) gives the complete four-variable example.

## v37-n · Bounded programs and compact symmetry chains

The current accounting version is `work-v7`. Disk checkpoints use `Pilot-v37-u-work-v7`. Resume earlier checkpoints with the build that created them. New policy work can change cost totals, so measure a fresh baseline.

### Integer bindings and bounded iteration

`int NAME = EXPR` stores a checked integer in the current node. Assign the same name again to update it. This namespace is separate from `let` handles. Integers persist through macro calls at that node and start empty at each recursive child and each new evaluation.

```text
macro add = int total = total + i * 2
eval-seq int total = 0 ; for i = 1..2 do add ; if {total} == 6 then def-or {total-1} {total} ; solve-leaf
audit-work
```

This example needs variables 5 and 6. Use bare names inside integer expressions and `{expression}` to insert a decimal result in a target, selector rank, macro call, symmetry option or `if` condition. For example, `blocks={k+1}x{k}` with `k = 10` produces `blocks=11x10`. Arithmetic uses checked signed 64-bit operations, parentheses, unary minus and the usual precedence for `+ - * / %`. Division truncates toward zero. Overflow, undefined names and division by zero are program errors. Ordinary numeric policy comparisons still use the existing numeric evaluator.

`for NAME = LOW..HIGH do STEP` evaluates both bounds once. Use an ascending inclusive range of up to 65,536 values and a fresh index name. The index goes out of scope after the loop. Put multiple steps in a macro. A split, solve, terminal outcome or budget stop ends iteration. Nested calls share the node’s configured fuel pools. A completed integer write inside a `try` primary commits that primary, just as a `let` write does.

### Compact symmetry chains

For the standard pigeonhole CNF with exactly one hole per pigeon and pairwise exclusions down each column, number variables in row-major order starting at 1. For 31 pigeons and 30 holes run the following in Solo.

```text
eval-seq int k = 30 ; sym-chain mode=compact blocks={k+1}x{k} 1..{k} ; solve-leaf
audit-work
```

`sym-chain [mode=compact] blocks=ROWSxSTRIDE [leave=N] CYCLE` accepts one ordered list of distinct first-block IDs, such as `1:2:3:4`, or an inclusive contiguous range such as `1..10`. A cycle contains at most 4096 IDs. The default leaves three columns. Choose a positive leave count smaller than the cycle length.

Each stage uses the first remaining ID as an anchor. While more than eight alternatives remain, Pilot verifies single swaps with prefix 1. It then verifies one cycle through the remaining alternatives with a prefix of at most eight and runs `pass t0`. The next stage advances by one block and drops the leading ID. The final residual still needs a decision policy such as `solve-leaf` if it fits the leaf limit.

Every permutation is checked against the current formula. Pilot also checks explicit binary exclusions and uses no helper variables. A mismatch before any committed step can enter `try` recovery. A later failure propagates, since preceding transformations have already committed. A cutoff or fuel stop cannot turn partial work into a proof. Inspect `expanded` for the concrete instructions.

### Adaptive counters and fallback diagnostics

```text
macro pick = let g = @smallest-eo ; try choicesplit g recurse fly else split @top-var recurse fly
macro choose = if misses(@smallest-eo) >= 8 and fallback_rate(pick) > 80 then split @top-var recurse fly else pick
macro fly = pass t0 ; if n <= 16 then solve-leaf else choose
eval-seq --model fly
fallbacks
audit-work
```

* `misses(@selector#R)` counts no-candidate results for that selector and rank, including cached negative results. The default rank is 1. A successful lookup that had to discover its target contributes zero.
* `fallback_rate(NAME)` is the percentage of completed `try` decisions owned by that macro that chose recovery. Zero decisions give zero. Parameterized calls share the base macro's counter. Use `root` for top-level decisions.
* These counters include the current node and earlier nodes in deterministic traversal order, including completed siblings. They reset for a new evaluation. Checkpoints preserve cumulative totals and historical inputs for replay of each pending decision.
* `fallbacks` reports the latest individual evaluation or resume. JSON includes `total` and `reasons`. The reason keys are `missing_candidate`, `inactive`, `out_of_range`, `non_eo`, `negation`, `permutation` and `missing_exclusion`. Fatal program errors and stops do not count as recoveries.

### Liveness and work accounting

`if active g then choicesplit g recurse fly` can reuse the liveness result for the same bound group. Positive and negative checks are cached by name within a formula revision. Rebinding evicts that name. Changing the formula clears the cache. Look at `active.cache_hits` in `policy_profile.costs`. A hit still pays for lookup.

The selector clock includes integer arithmetic, loop control, substitution, chain construction, validation and invalidation, counter access, history copies and their scratch traffic. Profile rows include `integer`, `int`, `for`, `interpolate`, `sym-chain`, `active`, `invalidate` and `history`. Recovery counter updates are billed together in `try:fallback`. The reason and owner rows count events without duplicating those cost. Actual verification and reduction stay on the solver clock. Use `audit-work` to reconcile both clocks.

## v37-m · Compact and block-strided `sym-break`

Current accounting is `work-v7`. Checkpoints start with `Pilot-v37-u-work-v7`. Resume older checkpoints with their original build.

### Block-strided permutations and `mode=compact`

`sym-break` accepts optional flags before the cycle list in any order:

* `blocks=COUNTxSTRIDE` repeats the template cycle(s) `COUNT` times, shifting every variable ID by `b * STRIDE` for `b = 0..COUNT`.
* `skip=K` (requires `blocks=`) rotates the block order so blocks `K..COUNT` come first and `0..K` come last. All `COUNT` blocks are still permuted and verified, while `prefix=` compares the unskipped blocks first.
* `mode=compact` enforces the zero-helper-variable binary-exclusion encoding. If `prefix=` is omitted, Pilot caps the comparison prefix to `min(pairs, 8)` after verifying the full permutation. A missing binary exclusion `-x -y` is recoverable with `try`. An explicit compact prefix above 8 is an argument error.
* Specify each option once, including `mode=auto`. Pilot checks the available variable count and offset arithmetic before streaming the block offsets. Impossible expansions and duplicate options are argument errors.
* Out-of-range `prefix=` values now fail fast during argument validation before running multiset verification.

For Schur-45 with four variables per integer and integers 1 and 2 fixed, the 45-pair color 3↔4 swap collapses from 300+ characters to:

```text
macro start = sym-break mode=compact prefix=3 blocks=45x4 skip=2 3:4 ; fly
```

And for PHP(10,9), a 10-pigeon rotation capped automatically to the 8-comparison zero-helper path is:

```text
macro start = sym-break mode=compact blocks=9x1 1:10:19:28:37:46:55:64:73:82 ; eo_fly
```

## v37-l · Lexical bindings, liveness checks and pre-commit `try`

Current accounting is `work-v7`. Checkpoints start with `Pilot-v37-u-work-v7`. Resume older checkpoints with their original build.

### Bind a selector or target once with `let`

Use `let NAME = EXPR` inside a sequence or macro to capture a target for later steps without repeating selector discovery or hardcoding variable IDs.

```text
macro leaf = solve-leaf
macro fly = pass t0 ; let p = @top-var ; if active p then split p recurse fly else solve-leaf
eval-seq --model fly
audit-work
```

* Bind a signed nonzero DIMACS literal, a space-separated list of literals in range, a selector or an existing binding. Aliases preserve exactly-one provenance and ER polarity. For example, `def-or` consumes the dominant signed pair and `def-xor` consumes variable IDs. Negation requires a single literal.
* Binding a single `@selector` or `-@selector` token stores `None` if no candidate exists instead of aborting. Checking `active NAME` returns `false` on `None` or eliminated variables; passing a `None` binding to a step returns a target error that `try` can catch.
* Bindings are lexically scoped to the current node and cleared on node exit, so they never leak across siblings, consecutive `eval-seq` calls, or checkpoints.
* Bound handles from `@smallest-eo` or `@tightest-eo` can be passed directly to `choicesplit`:

```text
macro eo_step = let g = @tightest-eo ; try choicesplit g recurse eo_fly else split @top-var recurse eo_fly
macro eo_fly = pass t0 ; if n <= 22 then solve-leaf else eo_step
eval-seq eo_fly
audit-work
```

Pilot preserves EO provenance on `let` bindings and rejects non-EO bindings in `choicesplit`. When `choicesplit` consumes a bound EO handle, it verifies that every literal in the handle is still active before splitting.

### Guard pre-commit steps with `try STEP else FALLBACK`

```text
macro start = try sym-break 1:2 else noop ; solve-leaf
eval-seq --model start
audit-work
```

* `try` recovers only from pre-commit failures (missing/inactive targets, non-EO bindings, unverified `sym-break` permutations). It does **not** refund work already spent: failed `sym-break` verification cost stay billed on the solver clock, and selector cost stay billed on the selector clock.
* A macro that has already completed a move or written a binding cannot fall back. Place `try` around the individual step that can fail. Syntax errors, unknown commands and Solo restrictions always propagate.
* Failed reads, scratch storage and comparisons during liveness checks count toward selector work. Bound exactly-one splits also pay for rechecking liveness. Pilot checks the solver budget after failed verification before charging the caller for entering the fallback.
* Budget exhaustion (`CUTOFF`) and depth/instruction stops (`STOPPED`) never enter the `else` arm.
* All five `audit-work` deltas remain `0`. New `policy_profile.costs` rows track `let` (binding write), `let-read` (substitution), `active` (liveness check), and `try:fallback` (entering `else`).

## v37-k · Adaptive budgets, portfolios and verified symmetry

Current accounting is `work-v7`. Checkpoints start with `Pilot-v37-u-work-v7` and store the limits that governed earlier decisions. Resume older checkpoints with their original build.

### Keep one attempt and measure open residuals

Start `blackboard_sat --pilot-solo --json chain.cnf` with the seven binary clauses `1 2`, `2 3`, …, `7 8` over eight variables.

```text
eval-all on
macro leaf = solve-leaf
macro go(R) = split @top-var#R recurse leaf
sample-total 50
portfolio --stats --keep=2:pick go R=1..2 budget=150,10000
checkpoint-info pick
save-checkpoint pick pick.pilotcp
resume pick 10000
audit-work
sample-total off
```

The second attempt uses rank 2 with 150 combined cost. A later success leaves its saved cutoff intact. Use the same options with explicit attempts, for example `portfolio --keep=1:short --stats go(1):150 go(2):10000`.

* `--stats` adds a `frontier` object to each Solo cutoff attempt. It uses the same fields and weighting as `checkpoint-info`. For per-attempt sampling enable `sample-total` as well.
* `--keep=INDEX:NAME` selects one **1-based** Solo attempt in schedule order. Supply one flag before the policy and a fresh single-token name. Retention is available with fewer than eight named snapshots already in the session. Use `drop-checkpoint NAME` to release one. A name collision, duplicate flag or out-of-range index is an error.
* Only an executed cost cutoff creates a snapshot. Look for `checkpoint` on that attempt. A solved, stopped, skipped or incomplete attempt creates none. A policy error aborts publication. Named retention is independent of `resume-latest`. Use `resume NAME COST`.
* The checkpoint carries that attempt's effective budgets, policy and accumulated work. Portfolio planning and other attempts remain in the portfolio total. Adding a cumulative resume score to that total would count the selected prefix twice.

The original `min_residual_vars` still includes closed reductions. The following `attempts[].stats` fields describe policy outputs separately. Each nonempty unresolved output contributes once, including the input to a leaf solve before it runs. A terminal reduction or immediate contradiction contributes no open observation.

| Field | Meaning |
|---|---|
| `open_observations` | Number of nonterminal policy outputs sampled |
| `min_open_residual_vars` | Fewest active variables among those outputs |
| `min_open_residual_lits` | Fewest literal occurrences, including units |
| `mean_open_residual_vars` | Arithmetic mean of active variables over observations |
| `terminal_branches` | Disjoint completed terminal branches, including a solved root |

Both minima and the mean are JSON `null` when there are no open observations. The minima can come from different nodes.

### Sample a search

`sample-total N` enables sampling for a positive integer interval in combined cost. Enter `sample-total` to query the setting or `sample-total off` to disable it. Individual evaluations, resumes and detailed portfolio attempts include `sample_interval`, `progress_samples` and `samples_dropped` in their results.

Pilot records the first DFS boundary observed after crossing an interval and always includes a final point. The actual `total_cost` can cross several thresholds in one operation. Each point gives cumulative solver and selector cost, completed subtrees, weighted tree coverage, pending branches including the next child, next decision depth and maximum visited depth. A final SAT can leave coverage below one because the first witness can end the search. Use `final` and the verdict to interpret the last point.

Samples are buffered and returned with the command. At most 1,024 rows are stored per evaluation or attempt, including the final point. `samples_dropped` counts omitted observations after the buffer fills. A resume reports its own samples on the cumulative clock. Checkpoints retain the interval and search state. Sampling, frontier inspection and stats remain diagnostic and can cost wall time without changing modeled cost.

### Branch on remaining work

```text
cutoff-cost 10000000
macro budgeted = pass t0 ; if n <= 16 then solve-leaf else choose
macro choose = if remaining_total_cost > 5000000 and remaining_selector_cost > 1000000 and has @top-wave then split @top-wave recurse budgeted else split @top-var recurse budgeted
eval-seq budgeted
```

`remaining_solver_cost`, `remaining_selector_cost` and `remaining_total_cost` read the effective combined cap less expenditure, clamped at zero. Each clock uses its own cap. A disabled cap reads as `u64::MAX` converted to Pilot's floating-point numeric representation. Check the combined clock as well as any individual clock that matters. Portfolio policies see their local effective allowances.

Each comparison reads the clock before charging that comparison. A remaining-budget operand costs one word operation for the operand and one for subtraction, plus the usual enclosing arithmetic and comparison charges. A short-circuited operand costs nothing. Guards cannot bound the cost of an indivisible operation.

On resume, larger allowances can change future choices, including a replayed interrupted node. Completed ancestors retain their original decisions. When loading from disk Pilot reconstructs those decisions under the budgets saved for each ancestor. A budget-sensitive policy need not follow the same path as a fresh run that started with the larger cap.

### Verify and break a variable symmetry

Use `sym-break` inside a sequence or macro. Supply **one permutation** as disjoint cycles of positive active variable IDs. A colon separates entries in a cycle. Spaces separate cycles. Unlisted variables stay fixed. For a four-variable formula containing `1 2 3 4` and `-1 -2 -3 -4`, try the following.

```text
eval-seq --model sym-break 1:2 3:4 ; solve-leaf
audit-work
eval-seq --model sym-break 1:2:3:4 ; solve-leaf
```

The first proposal exchanges 1 with 2 and 3 with 4 simultaneously. The second rotates four variables. For a coloring problem with four consecutive variables per integer, exchanging colors three and four requires all the corresponding pairs in **one** instruction, beginning with `3:4 7:8 11:12` and continuing through the last integer. Put this instruction in an opening macro before recursive search. A symmetry of the input can disappear in a restricted child.

Pilot rejects malformed, overlapping, inactive and out-of-range cycles. It maps literal IDs while retaining signs, sorts each clause and compares the entire sorted clause multiset, including units and repeated clauses. An unequal image raises a policy error and leaves the input unchanged. The error includes the verification work for a failed multiset comparison.

For a verified permutation, Pilot requires the truth vector in the specified cycle order to be lexicographically at least its permuted vector, with true preferred. Equal earlier coordinates activate the next comparison via fresh prefix flags. The last coordinate of each cycle is redundant when the earlier coordinates agree. Each orbit of satisfying assignments has a lexicographic maximum, so some satisfying representative survives whenever one exists. Added constraints can remove other models. Use the operation for SAT/UNSAT search, not enumeration of every original model. Pilot projects witnesses onto the original variables and checks the input formula.

#### Compare a short prefix

Use `sym-break prefix=K CYCLES` to apply the first K nonredundant comparisons. A cycle of length L contributes L−1 comparisons in the order written. Pilot verifies the **entire** permutation before shortening the ordering. K must be positive and at most the comparison count. A shorter prefix can leave more symmetry, but still preserves satisfiability.

For up to eight comparisons, Pilot looks for an explicit binary exclusion `-x -y` for every compared pair. If all are present, the first true member of the ordered pairs must lie on the left. Pilot adds one clause per pair without helper variables. Otherwise it uses the general prefix flags. For example, with three exclusive pairs `1:2 3:4 5:6`, the compact ordering adds `-2`, `1 -4` and `1 3 -6`.

On the Schur-45 encoding with four consecutive variables per integer and the first two colors fixed at integers 1 and 2, this opening verifies a simultaneous exchange of colors 3 and 4. The comparison starts at integer 3, skips the two fixed positions until the end of the permutation list and orders only integers 3 through 5.

```text
macro fly = pass t0 ; if n <= 16 then solve-leaf else if has @top-bal-var then split @top-bal-var recurse fly else split @top-var recurse fly
macro start = sym-break prefix=3 11:12 15:16 19:20 23:24 27:28 31:32 35:36 39:40 43:44 47:48 51:52 55:56 59:60 63:64 67:68 71:72 75:76 79:80 83:84 87:88 91:92 95:96 99:100 103:104 107:108 111:112 115:116 119:120 123:124 127:128 131:132 135:136 139:140 143:144 147:148 151:152 155:156 159:160 163:164 167:168 171:172 175:176 179:180 3:4 7:8 ; fly
sample-total 100000000
eval-seq start
audit-work
```

Verification and construction are atomic solver work under `sym-break`. The work-v7 charge includes permutation and activity scratch, copied and mapped literals, deterministic sorting comparisons and exchanges, clause visits, prefix construction and the output formula payload. Verification may exceed a small cap. Pilot checks a user-supplied permutation and does not search for generators or certify arbitrary signed permutations.

## v37-j · Budgeted discovery and flight diagnostics

These diagnostics remain available in v37-o.

### Interrupt a selector and audit the result

Start `blackboard_sat --pilot-solo --json chain.cnf` on eight variables with the seven binary clauses `1 2`, `2 3`, …, `7 8`. Try the following commands.

```text
macro leaf = solve-leaf
cutoff-cost 80
eval-seq split @top-wave recurse leaf
audit-work
checkpoint trial
checkpoint-info trial
resume trial 100000
audit-work
```

Inspect the first trial’s `cutoff_info` for actual expenditure and overshoot. Resume with enough budget to finish discovery.

* `@top-wave` and `@top-wave-var` check the remaining selector and combined budgets before each polarity probe. `@top-bva` checks before each candidate transformation. The projected price includes the inherited partial cache line. Pilot commits the scan and completed trials in one selector charge. It discards an interrupted ranking without recording a missing candidate or executing a fallback.
* A scan, an individual trial, a restriction, a reduction or a leaf call can still overshoot. These limits bound work at safe boundaries. On resume, Pilot may repeat the interrupted node physically. Its final logical score includes the interrupted prefix once. Completed subtrees stay closed.
* A cost cutoff on an individual evaluation or resume reports `cutoff_info`. Its `kind` selects the solver, selector or total clock. `budget`, `spent` and `overshoot` use that clock. `last_operation_cost` is the charge for the final named operation at the reported decision `depth`, relative to the evaluation root. For discovery it includes the selector's scan and trials. A terminal result can exceed a cap without a cutoff. Check `policy_profile.overshoot_cost` for the largest excess across active limits.

### Read the frontier

Solo cost cutoffs and `checkpoint-info NAME` report the same `frontier`, including after saving and loading a checkpoint.

| Field | Meaning |
|---|---|
| `completed_subtrees` | Count of disjoint terminal branches closed so far. Ancestors do not add a second count. |
| `pending_siblings` | Other queued branches, excluding the next branch to resume. |
| `max_pending_depth` | Deepest queued decision relative to the evaluation root. |
| `min_pending_vars`, `max_pending_vars` | Active variables at queued child inputs, including the next branch. Immediate contradictions count as zero. An interrupted opening restarts at the frame input. |
| `unknown_sizes` | Pending inputs that could not be reconstructed for inspection. The extrema exclude these inputs and are null if none could be measured. |
| `tree_coverage` | Sum of completed branch weights. The root has weight one. A split divides its weight equally among its children, so binary paths contribute 2 raised to the negative decision depth. |

Coverage describes the decision tree only. One remaining branch may cost more than all completed branches combined. Coverage uses floating point and may round at extreme depths. Frontier inspection materializes at most one additional child at a time and can add wall time.

### Compare attempts

```text
macro fly(R) = pass t0 ; if n <= 16 then solve-leaf else split @top-var#R recurse fly(R)
portfolio --stats fly R=1..3 budget=5000,50000
portfolio --stats fly(1):5000 fly(2):50000
```

Place `--stats` before the first call or grid name. Each attempt gains `stats` with the minimum active variable count observed at frame, restricted child and policy output boundaries (`min_residual_vars`), `max_depth`, `leaf_calls`, aggregate `probe_results` and a `selector_costs` map in cost by ranked selector. Terminal reductions and immediate contradictions count as zero. The existing profile gives full operation rows. Cutoff attempts also include `cutoff_info`. The flag leaves attempt ordering, planning charges and budgets unchanged.

### Check the work ledger

`audit-work` returns an `audit_work` record for the most recent successful individual evaluation or resume, including cutoffs. It reports the accounting version, total cost, `consistent` and five signed differences. Repeated audits, sweeps and portfolios leave the retained individual result intact.

| Difference | Calculation |
|---|---|
| `total_delta` | Reported total minus solver and selector cost |
| `policy_delta` | Repriced combined raw policy work minus selector cost |
| `depth_delta` | Sum of billed depth charges minus selector cost |
| `operation_delta` | Sum of non-macro cost rows minus total cost |
| `macro_delta` | Sum of macro cost rows minus total cost |

All five differences must be zero for consistency. This checks reconciliation. A missing charge that all ledgers omit requires a separate pricing test. Reporting scans, diagnostic counters and output formatting remain outside the modeled policy score. Policy instructions, probe history and scratch operations retain work-v7 billing.

## v37-i · Reconciling work-v5

Use a fresh baseline when comparing against earlier releases. The solver version is `v37-u`, the accounting version is `work-v7`, and saved checkpoints start with `Pilot-v37-u-work-v7`. Resume older files with the build that wrote them.

### Check a policy's costs

Try this on the four binary clauses `1 2`, `2 3`, `3 4` and `4 5` in a five-variable formula.

```text
macro inspect_wave = if has @top-wave then solve-leaf else solve-leaf
eval-seq inspect_wave
cutoff-cost 2575
eval-seq inspect_wave
cutoff-cost off
```

The two arms isolate discovery. With work-v11-b the ten trials, degree setup, ranking sort, and survivor metrics together cost 2576. The 2575 limit interrupts before either arm.

For a completed `eval_seq` JSON record, check these identities.

* `total_cost = mem_cost + selector_cost`
* `selector_cost = policy_profile.billed_policy_cost`
* The sum of operation and selector rows in `policy_profile.costs` equals `total_cost`. The sum of the `macro:` rows gives the same total independently. Counting both would duplicate the expenditure.

A depth can inherit a partial cache line from a different depth. Sum each depth's `billed_policy_cost` to obtain the run total for policy work. Repricing each depth's raw bytes in isolation can give a different answer. Profile aggregation sums charges already made during execution. Only the execution stream advances the carry.

### What gets charged

Every executed numeric comparison pays one word operation for each operand, arithmetic operator and final comparison, plus the modeled work of obtaining the metrics. For example, `depth < 4` costs three word operations. `n < 4` also scans the active variables. A skipped Boolean operand incurs no execution cost.

Discovery includes internal cut, simulation, BVA preview and wave work. A cache hit charges one word operation plus the following logical copy sizes.

| Cached value | Bytes |
|---|---:|
| No candidate | 0 |
| Variable or literal | 8 |
| ER pair | 32 |
| Literal vector | 8 per element |

Register-only conversions between integers and internal literals carry no separate charge. Building a compact cone visits each selected clause, reads its literals and writes the remapped literals. The compact payload also contributes copied bytes. When probing proceeds, the degree and watchlist setup scans are charged separately. Lifting a unit back to the parent counts one literal write and four bytes. Each lifted equivalence or binary counts two writes and eight bytes.

The Observatory analyzer checks journal ordering and cumulative work through work-v7, including the footer. It also includes the final snapshot in the run-wide clock when the footer advances beyond the last recorded point.

## v37-h · Adaptive policies and accounting

### Run a grid of ranked restarts

```text
macro place(R) = pass t0 ; if n <= 22 then solve-leaf else if has @top-bve-var#R then split @top-bve-var#R recurse place(R) else split @top-var recurse place(R)
portfolio place R=1..5 budget=1000000,100000000
```

Pilot tries ranks 1 through 5 with one million combined cost each. If every attempt is inconclusive and the session has budget left, it repeats those ranks with 100 million cost each. A definitive answer ends the entire schedule. Use `model` or `verify-model` after SAT.

* Use a single positive integer, a comma list or an ascending inclusive integer range with optional step for `budget`. For instance, `budget=1000..5000:2000` gives 1000, 3000 and 5000.
* Supply each numeric macro parameter once. Parameters use the same lists and ranges as `sweep-param`. The first declared parameter varies slowest. Budgets form the outermost loop. The full schedule may contain at most 1,024 attempts. The name `budget` is reserved in this shorthand.
* The explicit `portfolio place(1):1000 place(3):2000` form still supports different policies and budgets in any order. Each attempt starts with fresh scratch and history. Use `--keep=INDEX:NAME` to save one Solo cutoff.

The JSON field `planning_work` records range expansion, construction of the Cartesian product, and storage for the generated call and budget list. Pilot charges that work once against the session selector and combined limits before the first attempt. Each attempt has its own combined limit, capped by remaining session budgets. Add `planning_work.cost` to the sum of attempt totals to reproduce the portfolio total. Explicit call lists have no range expansion charge.

### Compare metrics and use recent probe results

```text
macro inspect = if recent_probe_calls < 4 or recent_probe_forced * 100 > recent_probe_calls * 5 then fl-local cands hops=1 limit=8 @top-big-var
macro fly = pass t0 ; if has @top-big-var then inspect ; if n <= 16 then solve-leaf else split @top-var recurse fly
eval-seq fly
```

Both operands of a comparison in `if` or `while` may be numeric expressions. Put spaces around operators. In a `while` guard, wrap an expression starting with an integer in parentheses to distinguish it from a loop bound. Multiplication, division and remainder (`* / %`) bind more tightly than addition and subtraction (`+ -`). Equal-precedence operators associate left to right. Parentheses and unary minus are supported. Examples include `cut_largest_component * 2 < n`, `probe_cost < solver_cost / 10` and `(m2 + m4) * 2 >= m`.

Values use finite double precision. Division keeps fractions. Division or remainder by zero and non-finite results raise an error when evaluated. Use `probe_candidates > 0 and probe_forced / probe_candidates > 0.2` to guard a denominator. Pilot checks syntax and metric names before evaluation, then short-circuits Boolean arms. A condition accepts at most 512 tokens.

| Metric | Scope |
|---|---|
| `recent_probe_calls` | Number of completed local probes in the window, up to 32 |
| `recent_probe_conflicts` | Failed literals found in those calls |
| `recent_probe_forced` | Unit deductions from those calls |
| `recent_probe_cost` | Solver cost of those probes, excluding selector and history work |
| `recent_probe_lits_removed` | Sum of nonnegative drops in literal count |

The window follows execution order across nested macros, children and siblings. It includes the most recent `fl-local` as soon as that operation finishes, including calls with no candidates. A full window drops the oldest call. All five values start at zero for a fresh evaluation. A policy that stops probing completely will retain its previous window. Allow periodic retries, for example with `depth % 4 == 0`. The separate `probe_*` metrics describe the last call in the current node.

### Reuse measured structures

```text
macro focus = measure-cone hops=1 @top-big-var ; if cone_fraction < 0.25 then fl-local cone hops=1 limit=8 @top-big-var else fl-local cands hops=1 limit=8 @top-big-var
expand-seq if has @top-big-var then focus
```

Each program keeps one measured cone, one measured cut and one exactly-one catalog. They can coexist. A matching cone reuses the variable distances, induced clause mask and membership counts. Match the ordered seed variables and radius. Changing the candidate limit preserves the match. A candidate-scoped probe still builds its own neighborhood. A repeated cut with the same ordered variable list reuses its component summary. EO group rankings and EO variable rankings share the catalog and pay for their own ranking work.

A different measurement of the same kind replaces that slot. Formula-producing steps invalidate scratch conservatively, except a local probe known to return the unchanged formula. Scratch is released at node exit. Child nodes, other commands and portfolio attempts cannot accidentally reuse a parent's masks. Inspect `cache_hits` under `measure-cone`, `measure-cut`, `cone-lookup` or a ranked selector. A hit can still charge key comparisons, output copies or ranking work.

### Choose the order of a multiway split

```text
macro cover = pass t0 ; if n <= 16 then solve-leaf else if has @tightest-eo then choicesplit @tightest-eo order=least-constraining recurse cover else split @top-var recurse cover
eval-seq --model cover
```

Use `choicesplit SELECTOR [order=MODE] recurse NAME`. The selector must identify a verified exactly-one group. All modes preserve every signed choice and use the original literal order for ties.

| Mode | First child |
|---|---|
| `natural` (default) | First literal in the group's canonical order |
| `reverse` | Last literal, then the rest in reverse |
| `degree` | Variable with the most occurrences across both signs |
| `least-constraining` | Literal with the fewest occurrences of its complement, a proxy for the number of clauses shortened by setting it true |

The two scored modes include units in their counts. `expand-seq` shows the resulting concrete literal order. `eval-all on` explores all siblings subject to the configured limits.

### Audit the work

Use the work-v7 accounting rules above for all policies.

* All numeric comparisons charge one word operation per evaluated operand, arithmetic operation and final comparison. This includes integer-valued expressions. Reading recent sums also charges the visited entries. Formula-derived expressions pay modeled scan and scratch costs. Skipped arms incur no execution charge.
* Scratch initialization, copies, group ranking, child ordering and history maintenance use the existing Work counters. Byte counts describe logical payload, independent of allocator capacity. The model charges a cost per 64 copied bytes and carries the remainder across operations and recursive nodes in each work stream. Probes charge neighborhood work on the solver side when built there. An explicit measurement charges it on the selector side. Reusing the measurement avoids the second construction.
* `policy_profile.policy_work` reports the metered policy counters. They are already included in `selector_cost`. Use `billed_policy_cost` for a depth's actual contribution because a cache line may span two depths. At run level the metered counters reconcile with that contribution. Macro rows and operation rows are two views of the same costs.
* `cutoff-cost` applies to this work. Wave and BVA discovery also check between trials. `expand-seq` reports the local profile without launching children. Use `eval-seq` for the full search.

Disk checkpoints use `Pilot-v37-u-work-v7`. They preserve the history window, accounting carry, ordered pending branches and profile. Scratch is rebuilt during path reconstruction. Finish older checkpoints with the version that wrote them.

## v37-g · Adaptive Solo search

Each line below is one Pilot command. Run these examples from a fresh Solo session. Macros may call one another and use the same parameters in recursive calls.

### Restart a portfolio from the current frame

```text
macro place(R) = pass t0 ; if n <= 22 then solve-leaf else if has @top-bve-var#R then split @top-bve-var#R recurse place(R) else split @top-var recurse place(R)
portfolio place(1):100000000 place(2):200000000 place(3):100000000
```

`portfolio CALL:COST [CALL:COST ...]` tries named policies in order. Each positive integer is a combined solver and selector budget for that attempt. The session's solver, selector and combined limits also apply across the entire command. Each attempt starts with the same formula, fresh history and fresh selector cache. Pilot charges actual work, including any excess from the final atomic operation. A stopped or incomplete attempt allows the next attempt while budget remains.

The first definitive SAT or UNSAT ends the portfolio. Use `verify-model` after SAT. Otherwise the command reports the last attempt's status, or CUTOFF when a session limit blocks another attempt. JSON includes cumulative `mem_cost`, `selector_cost`, `total_cost`, `native_calls` and ordered `attempts` with effective budgets, costs, verdicts and profiles. Policy errors abort the command. Use problem-preserving steps. Each attempted policy obeys the current Solo setting. Use `--keep=INDEX:NAME` for one named Solo cutoff or `eval-seq` for individual resumable search.

### Inspect a neighborhood before probing

```text
macro local = measure-cone hops=1 @top-cut-var ; measure-cut @top-cut-var ; if cone_fraction < 0.25 and cut_components >= 2 then fl-local cone hops=1 limit=4 @top-cut-var else fl-local cands hops=1 limit=4 @top-cut-var
macro fly = pass t0 ; if has @top-cut-var then local ; if n <= 16 then solve-leaf else split @top-var recurse fly
eval-seq fly
```

Both measurements preserve the formula and charge selector cost. A matching cone probe reuses the measured neighborhood. Repeated selector lookups can reuse cached candidates.

| Step | Values available in conditions |
|---|---|
| `measure-cone [hops=0..4] SEED ...` | `cone_vars` counts distinct variables in selected clauses. `cone_clauses` counts selected non-unit clauses. `cone_fraction` divides that count by all non-unit clauses, with zero for an empty denominator. |
| `measure-cut LIT ...` | `cut_components` counts components after structural removal. `cut_largest_component` counts variables in the largest remaining component. |

Cone selection follows the same incidence expansion and induced closure as `fl-local cone`, defaulting to one hop. A zero-hop cone includes clauses incident to the seeds. A structural cut uses the same analysis as `cut-check` without T0. Either step accepts selectors. Use `expand-seq measure-cone hops=1 @top-var` to inspect values directly in `metrics`.

### React to probing yield

```text
macro probe = fl-local cands hops=1 limit=8 @top-big-var ; if probe_conflicts > 0 and has @top-big-var then fl-local cands hops=2 limit=32 @top-big-var
macro adaptive = pass t0 ; if has @top-big-var then probe ; if n <= 16 then solve-leaf else split @top-var recurse adaptive
eval-seq adaptive
```

The following values describe the last completed `fl-local` in the current policy node. Nested macros share that node. Probe and measurement values start at zero in each child. Values are snapshots and persist across intervening steps. Measure again after changing the formula when current coverage matters.

| Metric | Meaning |
|---|---|
| `probe_selected`, `probe_candidates`, `probe_polarities` | Candidates selected, actually probed, and polarities attempted |
| `probe_forced`, `probe_conflicts`, `probe_equivs` | Unit deductions, failed literals, and equivalences |
| `probe_transient_bins`, `probe_published_bins`, `probe_bins` | Temporary, published and materialized binaries |
| `probe_cost` | Solver cost charged by the operation, excluding seed selection |
| `probe_lits_removed` | Nonnegative drop in input literals, counting all remaining literals on terminal results |

### Split on an explicit exactly-one group

```text
macro choose = pass t0 ; if n <= 14 then solve-leaf else if has @smallest-eo then choicesplit @smallest-eo recurse choose else split @top-var recurse choose
eval-seq --model choose
```

A group requires a clause of at least two distinct variables and a binary exclusion for every pair of its signed literals. For example, the clause `1 -2 3` requires `-1 2`, `-1 -3` and `2 -3`. Duplicate groups count once. Auxiliary encodings without those explicit edges may go undetected.

| Selector | Ranking |
|---|---|
| `@top-amo-var` | Most signed exclusion triangles containing the variable, across both signs |
| `@top-eo-var` | Most distinct exactly-one groups containing the variable |
| `@smallest-eo` | Fewest choices first |
| `@tightest-eo` | Fewest choices first, then highest summed variable occurrence count |

Use `#k` for one-based ranks. Remaining ties use ascending variable ID or lexicographic internal literal order. Only the variable selectors support a minus prefix. Detection charges a formula scan and the pair checks used for recognition.

`choicesplit @smallest-eo[#k] recurse NAME` and its `@tightest-eo` form create one child per signed choice. Every model selects exactly one of these children. Pilot rejects arbitrary lists and unverified groups. As with other splits, use `if has` for a fallback. `eval-all on` visits all children, subject to limits. The decision counts as one split regardless of group size.

### Read a policy profile

JSON for `eval-seq`, `resume` and `sweep-param` includes `policy_profile`. Each `by_depth` row and portfolio attempt has its own `profile` object. The existing top-level solver profile name stays intact.

* `costs` reports calls and cost by operation and ranked selector. Selector rows include `cache_hits` and `no_candidate`. An exact cached negative lookup increments both and costs one word operation. A catalog hit can still require ranking work. Child restriction costs appear at the child depth under the split name.
* `macro:NAME` rows group the same charges by the innermost macro, with `macro:root` for direct steps. Count either operations or macro rows when summing cost. `macro_calls` counts actual macro entries separately.
* `probing` sums probe metrics over all probes in scope. Read the depth rows to see where larger candidate limits pay off.
* `last_operation` identifies the final profiled operation. Run-level `overshoot_cost` gives the largest excess over an active cost limit. Limits are checked between atomic operations, so a terminal result may also report an excess.

The checkpoint format is now `Pilot-v37-u-work-v7`. It preserves pending multiway decisions and profile counters. Finish older checkpoints using their original Pilot version. The accounting version is `work-v7`.

## Solo flight in v37-b

Launch with `blackboard_sat --pilot-solo problem.cnf --json` or use `solo on` in a Pilot session. The flag also works with replay. Enter `solo` to inspect the mode and `solo off` to restore native scoring. Solo lets you measure how far a policy gets before it needs help. It never hands an unfinished branch to native search.

Try these commands on a CNF containing the single clause `1 2 3 0`.

```text
solo on
eval-var 1
eval-all on
eval-seq eval-var 1
eval-all off
macro fly = pass t0 ; if n <= 14 then solve-leaf else split @top-var recurse fly
eval-seq fly
solo off
```

The first evaluation satisfies the clause on the positive branch and stops. The second keeps that SAT evidence and visits the negative branch, which leaves a two-variable clause open. The final evaluation permits explicit bit solving. An ordinary policy ending without a finish instruction leaves its residual open.

- Standalone `eval-var` and terminal `eval-seq eval-var` both restrict the first literal and then its complement as needed. Each visited restriction costs cost, including immediate contradictions and satisfied children. An empty satisfied child is SAT. A contradicted child is UNSAT. A nonterminal child is INCOMPLETE. Each branch row describes only that child.
- `auto`, `autopilot`, explicit `solve`, `sweep`, `sweep-ops`, `explain` and other standalone native scoring commands are disabled. For example, use `eval-seq pass t0` in place of `eval-pass t0`. Inspection, manual transformations, named policies, `eval-all` and `solve-leaf` remain available.
- Read `complete` and `logical_verdict` together. A model can establish SAT even when exhaustive evaluation is unfinished. An open child prevents an UNSAT conclusion. `open_branches` counts unfinished branches and `residual` describes one representative formula, with its depth and cumulative cost at the boundary. Use the separate `checkpoint` command after a Solo cost cutoff.
- Normal boundaries use `no_finish` or `eval_var_boundary`. A cost limit gives CUTOFF. Solo instruction or decision-depth exhaustion gives STOPPED. Use an absolute cost limit for a fresh Solo session because a relative cutoff needs a matching Autopilot baseline.

## v37-f · Locally-scoped failed-literal probing (`fl-local`) and multi-level FL

### Locally-scoped depth-1 FL (`fl-local`)

```text
fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]
```

`fl-local` runs depth-1 failed-literal probing (including backbone units, equivalences, transient HBR, 3-clause case-split deductions, and transient binary SCC) anchored to one or more seed variables/literals or `@selectors` (e.g., `fl-local cone @top-sim-eq`, `fl-local cands hops=0 @top-bal-var`). It works directly in the REPL and inside `seq`, `eval-seq`, Solo macros, `if`, and `while`, with full `UndoStack` SAT witness lifting and exact `work-v7` billing:

- **Candidate-scoped (`cands`, default):** Expands `hops` BFS hops from the seeds (default `hops=1`, `0..=4`), ranks active non-unit neighborhood variables with binary degree `> 0` by `(hop_dist asc, bin_deg desc, var asc)` up to `limit` (default `16`, `1..=64`), and runs full-formula 2WL UP. Because propagation uses the full formula, `cands` catches distant global cascades triggered by the local seeds while avoiding probing unrelated hubs.
- **Cone-scoped (`cone`):** Extracts the compact induced `hops`-hop sub-formula `C_local ⊆ F` (for `hops >= 1`, all clauses whose variables lie within distance `<= hops`; for `hops=0`, all clauses touching any seed), remaps its variables to `1..=k`, builds 2WL watchlists strictly over `O(|C_local|)` clauses, and passes published units, equivalences and binary clauses to T0 in the original variable numbering. Temporary binary edges stay in the probe graph.
  - **Soundness:** Because `C_local ⊆ F`, any UNSAT refutation, unit, equivalence, or binary clause entailed by `C_local` is globally valid for `F`. Conversely, a satisfying trail on `C_local` never claims `SAT` for `F`.
- **Billing (`work-v7`):** Bills exact BFS scan clauses/literals, cone `bytes_copied` (in `cone` mode), watchlist setup on `F` (`cands`) or `C_local` (`cone`), all 2WL probe/SCC work, and T0 materialization work only when new facts are derived. Selector resolution in `eval-seq`/Solo bills into `selector_cost` with `total_cost = mem_cost + selector_cost = move_cost + downstream_cost + selector_cost`.

### Reading a local probe result

Pilot checks for an input empty clause before either mode starts, even when the ordinary clause list is empty. A captured assignment must satisfy the whole current formula, including separate unit clauses. A satisfying cone assignment alone cannot close the parent. These rules apply to direct `fl-local`, committed `seq` steps and counterfactual `eval-seq` steps.

Use the standalone `fl_local` JSON event to distinguish the shortlist from actual work.

| Field | What it counts |
| --- | --- |
| `cands_selected` | Ranked candidates retained after applying `limit` |
| `cands_probed` | Candidates for which at least one signed probe started |
| `polarities_probed` | Individual positive and negative probes started |
| `transient_bins` | Temporary binary implications from HBR and three-clause case analysis in the probe graph |
| `published_bins` | Binary clauses published to the parent blackboard before T0 |
| `materialized_bins` | Published literal pairs present in the returned residual, ignoring order and excluding unrelated clauses shortened by T0 |
| `bins` | Alias for `materialized_bins` in this event |

An early SAT trail, contradiction, propagation cap or already assigned variable can reduce the number of probes. For example, the first positive trail can solve a formula with three shortlisted variables. The counters then read 3 selected, 1 probed and 1 polarity. A positive `transient_bins` count can coexist with zero published and materialized clauses. Temporary edges support implication and SCC deductions and expire with the scratch graph. A terminal result has no residual, so `materialized_bins` is zero. For an open result, check the formula fingerprint or the reported size deltas to see whether `REDUCED` changed the formula.

### Multi-level FL passes and warm-cache ladders

Pilot exposes four global failed-literal passes via `pass <name>`:
- `pass oneway_fl`: fast binary-implication-graph (BIG) failed literals only.
- `pass fl1`: depth-1 2WL failed-literal probing over the top 64 binary-degree hubs (`MAX_FL_PROPS = 40,000`).
- `pass dl`: depth-2 double lookahead (`16 × 64` outer/inner hubs, `150,000` props) with automatic criticality-gated escalation to depth-3 triple lookahead (`8 × 20 × 40`, `450,000` props) and supercritical wavefront dilemma dives (depths 4..=6).
- `pass fl`: runs `fl1` and immediately escalates to `dl` on the same warm watchlists and implied-literal cache (`imp_slab`) only when `fl1` derived zero units/equivalences.

**Warm-cache note:** Each standalone `pass <name>` call runs in its own `reduce_with_config` scratch workspace, so writing `pass fl1 ; pass dl` as two separate steps forces `pass dl` to redo depth-1 probing to repopulate `imp_slab`. To share warm watchlists and `imp_slab` across passes without teardown, use `pass fl` or a comma-separated ladder in a single `pass` call (e.g., `pass fl1,dl` or `pass t0,fl1,dl`).

## v37-e · Selector guards, structural recursion, and full selector suite

Pilot policies can now probe whether a structural or heuristic target exists before acting, combine predicates with boolean connectives and `while [N] EXPR do STEP` loops, recurse across structural parity and clause splits, and address 17 built-in `@selectors` from the same portable macro.

### Compound boolean predicates, `if has @SELECTOR`, and `else if`

```text
macro solve_any = pass t0 ; if n <= 18 then solve-leaf else if n >= 24 and selector_fraction < 0.15 and has @top-cut-var then split @top-cut-var recurse solve_any else if has @top-xor3-miss and not has @top-eq then clausesplit @top-xor3-miss recurse solve_any else if has @top-eq then eqsplit @top-eq recurse solve_any else split @split:sp-tau4 recurse solve_any
eval-seq --model solve_any
verify-model
```

- **Compound boolean expressions:** `if EXPR then STEP [else if EXPR then STEP ...] [else STEP]` supports `and`, `or`, `not` / `!`, and parentheses `( ... )` with standard precedence (`not`/`!` > `and` > `or`), mixing numeric comparisons (`EXPR OP EXPR`) and selector probes (`has @SELECTOR` / `!has @SELECTOR`). Nested `if` inside a `then` arm still requires a named macro to prevent dangling-`else` ambiguity.
- **Up-front validation & strict short-circuiting:** The entire condition AST before `then` is parsed and validated before evaluation (so malformed metrics, operators, or selectors on a short-circuited right-hand side always error cleanly). Evaluation short-circuits left-to-right: in `if selector_fraction < 0.15 and has @top-cut-var then ...`, a false left-hand side still pays for the comparison and skips the cut lookup.
- **No double counting, no zero counting:** Every executed `has @SELECTOR` atom bills its `work-v7` discovery cost into `selector_cost` (even when empty) and immediately checks `cutoff-cost` / `cutoff-cost` before evaluating subsequent atoms or arms. Results are cached per `(selector, rank)` for the current unchanged formula, so `if has @top-jw then split -@top-jw recurse go` pays only the cache-hit cost for the second lookup. Any formula-mutating step clears the cache.
- Leading `-` is rejected on `has` itself (write `if has @top-jw then split -@top-jw`, not `if has -@top-jw`) and on multi-token selectors (`@top-er`, `@top-bva`, `@top-bridge`, `@top-eq`, `@top-sim-eq`, `@top-xor3`, `@top-xor3-miss`).
- **Conditional loops (`while`) and `noop`:** `while [N] EXPR do STEP` repeats `STEP` while `EXPR` is true, up to `N` iterations (`1..=256`, default `256`), stopping early on a terminal verdict, cutoff, or unchanged formula fingerprint. Put search instructions (`split`, `solve-leaf`, etc.) after `while`. Each guard evaluation consumes one instruction, including a false first check. Each body step also uses the same 4,096-instruction allowance. In Solo, exhausting it returns STOPPED with reason `fuel`. A `noop` consumes one instruction and zero solver cost.
- **Additional size/blowup metrics:** `lits` (total active literals), `max_len` (longest active clause, 1 for unit-only formulas and 0 when there are no clauses), `m4` (clauses of length ≥ 4), and `avg_len` (`lits / m`) are available in all `if` and `while` conditions.

### Recursive structural splits (`eqsplit`, `xorsplit`, `clausesplit` `recurse`)

Recursive policies are no longer limited to single-literal `split LIT recurse NAME`. Any of these final instructions may end a macro inside `eval-seq`:

| Instruction | Partition | Witness lifting & persistence |
| --- | --- | --- |
| `split LIT recurse NAME` | `F[+LIT]` \| `F[-LIT]` | Restores decision literal on SAT; checkpoints as `Lit`. |
| `eqsplit V1 V2 recurse NAME` | `F[V2 := +V1]` \| `F[V2 := -V1]` | Lifts `model[V2]` from `model[V1]` (with parity); strictly reduces active `n` by 1 on both branches. |
| `xorsplit V1 V2 [V3 ...] recurse NAME` | `V1 ^ ... == 0` \| `V1 ^ ... == 1` | Exact CNF clauses for `k = 2..4`, Tseitin 3-XOR chain for `k >= 5` (aux vars truncated on witness lift). |
| `clausesplit L1 [L2 ...] recurse NAME` | `F /\ (L1 v ... v Lk)` \| `F[~L1, ..., ~Lk]` | Falsified-literal branch restores all `~Li`; clause-added branch preserves original variables. |

Recursive `clausesplit` checks variable identity after selector expansion. Both `1 1` and `1 -1` fail this check. A single literal is valid.

These four binary split kinds require active, distinct variables, support symbolic selectors (`eqsplit @top-eq recurse ...`, `xorsplit @top-xor3 recurse ...`, `clausesplit @top-xor3-miss recurse ...`), share `set-max-depth`, `cutoff`, `cutoff-cost`, and `cutoff-cost`, and serialize cleanly to disk in `.pilotcp` checkpoints (`Pilot-v37-u-work-v7`).

### Complete `@selector` reference

All selectors accept an optional 1-based `#k` rank suffix (e.g. `@top-cut-var#2`, `@split:sp-tau4#2`, or parameterized `@top-jw#K`). Single-literal selectors accept a leading `-` to negate the chosen literal after ranking and cache lookup.

| Selector | Emits | `-`? | Ranking & semantics | `selector_cost` billing |
| --- | --- | --- | --- | --- |
| `@top-var` | `v` | yes | Highest active total degree `(deg desc, var asc)` | Base formula scan |
| `@top-jw` | `lit` | yes | Fixed-point Jeroslow–Wang signed literal `sum 2^(16 - min(len, 16))` `(score desc, var asc, + before -)` | Base formula scan |
| `@top-bal-var` | `v` | yes | Weighted polarity product `pos_w[v] * neg_w[v]` `(prod desc, deg desc, var asc)`; skips pure vars | Base formula scan |
| `@top-big-var` | `v` | yes | Binary implication graph degree `(bdeg desc, bpos*bneg desc, deg desc, var asc)`; empty when `m2 == 0` | Base formula scan |
| `@top-bve-var` | `v` | yes | Lowest resolvent-product active non-unit variable `(pos*neg asc, pos+neg asc, var asc)` for `resolve @top-bve-var` | Base formula scan |
| `@top-bve-shrink` | `v` | yes | Same as `@top-bve-var`, filtered strictly to non-increasing eliminations (`pos*neg <= pos+neg`); empty when no shrinking elimination exists | Base formula scan |
| `@top-cut-var` | `v` | yes | Balanced articulation point via iterative Tarjan DFS on the clause-variable incidence graph `(min_side desc, pieces desc, deg desc, var asc)`; empty on biconnected graphs | Base scan + `Work { scc_vertices: n + m, scc_edges: 2 * lits }` |
| `@top-wave` | `lit` | yes | Top literal by T0 `fss_deficit` drop (32-var shortlist) | Base scan + T0 probe work |
| `@top-wave-var` | `v` | yes | Balanced cliff-crosser `(both_open, worst_deficit)` (32-var shortlist) | Base scan + both-polarity T0 probes |
| `@split:<rule>` | `lit` | yes | Leading literal(s) from built-in `SplitRule` (`sp-cube4`, `sp-tau4`, `beam2-tau4`, `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, `vanilla-ms`) | `max(base_scan, estimate_split_work(cur, rule))` |
| `@top-er` | `l1 l2` or `v1 v2` | no | Top 3..6-clause co-occurring pair; emits unsigned `v1 v2` for `def-xor`/`eqsplit`/`xorsplit` and signed `dom_l1 dom_l2` otherwise | Base formula scan |
| `@top-bva` | `l1 l2 [l3]` | no | Top one-sided BVA biclique (128-pair shortlist) | Base scan + candidate BVA transforms |
| `@top-bridge` | `l1 l2` | no | Top bipolar bridge pair ranked by `Delta m2_eff` (128-pair shortlist) | Base scan + candidate bridge checks |
| `@top-eq` | `v1 v2` | no | Top non-adjacent binary-bridge pair ranked by shared binary neighbors (Zykov `eqsplit` target) | Base formula scan |
| `@top-sim-eq` | `v1 v2` | no | Cross-circuit miter equivalence pair via gate extraction (AND/OR/NAND/NOR + 3-XOR) and 128-bit deterministic SWAR simulation, ranked bottom-up `(max_depth asc, min_depth asc, deg desc)`; empty on gate-free CNFs | Base scan + gate extraction & 128-bit SWAR simulation work |
| `@top-xor3` | `v1 v2 v3` | no | Top 2/4 or 3/4 partial XOR3 triple; skips triples whose XOR3 parity is already completely present in either polarity so recursive `xorsplit` always makes strict progress | Base formula scan |
| `@top-xor3-miss` | `l1 l2 l3` | no | First missing 3-clause of the top unresolved partial XOR3 (`clausesplit @top-xor3-miss recurse ...`) | Base formula scan |

## v37-d · Adaptive Solo policies

### Parameterize a strategy

Start `blackboard_sat --pilot-solo problem.cnf --json`. Each definition occupies one line. The example changes polarity after D decisions on a root flight and uses the bit solver at L active variables.

```text
macro mix(D,L) = pass t0 ; if n <= L then solve-leaf else choose(D,L)
macro choose(D,L) = if depth < D then split -@top-var recurse mix(D,L) else split @top-var recurse mix(D,L)
set-max-depth 1024
cutoff-cost 200000000
sweep-param mix D=25..125:25 L=14,18,22
eval-seq --model mix(100,22)
```

A call binds up to 16 distinct, case-sensitive names to finite numbers. Omit spaces inside a call. Parameters substitute whole identifiers, including rank arguments such as `@top-var#K`. Use parameter names distinct from commands, policy names and metric names. Arguments can pass through helpers and recursive calls. Integer-only instructions still require integers. Definitions replace earlier macros of the same name. Bare macros still work.

`sweep-param` takes one assignment for each parameter in any order. Use a constant, a comma-separated list, or an inclusive ascending integer range with optional positive step. The example runs 15 independent trials in declaration order, varying L fastest. A grid is limited to 1,024 calls. All trials start on the same frame with fresh work, history and budgets. A JSON `sweep_param` row includes the concrete `call`, verdict, completion status, solver and selector costs, total cost, policy nodes, native calls and timings. Invalid grids fail before evaluation. An invalid individual trial emits an error identifying the call and the sweep continues. Compare complete results, then run a selected call with `eval-seq` to retain a model or checkpoint. Sweeps leave the previous individual result intact.

### Limit the search

| Command | Scope |
| --- | --- |
| `cutoff-cost N` | Combined policy and solver budget |
| `set-max-depth N` | Maximum decisions below the current frame, 1 through 4096, default 256 |

See [budgeted experiments](#run-a-budgeted-experiment) for compatibility settings. Expansion previews and manual transformations ignore scoring caps.

### Branch on observed work

```text
macro adapt = pass t0 ; if n <= 18 then solve-leaf else decide
macro decide = if selector_fraction > 0.20 then cheap else probe_next
macro probe_next = if recent_conflict_rate < 0.05 then split @top-wave-var recurse adapt else cheap
macro cheap = split @top-var recurse adapt
eval-seq adapt
```

| Metric | Value immediately before the condition |
| --- | --- |
| `remaining_solver_cost`, `remaining_selector_cost`, `remaining_total_cost` | Remaining work under the tightest cap. Disabled clocks return the numeric maximum described above |
| `solver_cost`, `selector_cost`, `total_cost` | Cumulative costs including the current prefix |
| `selector_fraction` | Selector cost divided by total cost, initially zero |
| `policy_nodes` | Prior policy invocations, excluding the current invocation |
| `recent_samples` | Number of observations in the current window, up to 32 |
| `recent_conflict_rate` | Fraction of those child visits ending in conflict, initially zero |

The window follows DFS visit order across siblings. An immediate contradiction, terminal UNSAT pass or UNSAT leaf counts as a conflict. A child that splits contributes a nonconflict before either descendant runs. A cutoff before evaluating a pending child leaves that child unobserved. A new evaluation resets history. Resume preserves it. These conditions depend on search outcomes and modeled work, so machine timing cannot change their decisions.

### Manage and persist a flight

After a Solo cost cutoff, use any of the following. A named snapshot is immutable until replaced. `resume-latest` uses the pending cutoff from the most recent individual evaluation or resume.

```text
checkpoint morning
checkpoints
checkpoint-info morning
save-checkpoint morning morning.pilotcp
resume-latest 1000000
drop-checkpoint morning
```

In a fresh session on the same formula and frame, run the following.

```text
load-checkpoint restored morning.pilotcp
resume restored 100000000
```

Saving replaces the target file. Loading creates or replaces a named snapshot. Dropping a name leaves its file and any pending cutoff intact. Each resume increases every enabled saved cost cap by the supplied amount, measured from the greater of the cap and actual spend. With a single exhausted cap this grants the requested additional work even after an overshoot. Live session settings stay unchanged.

The `.pilotcp` format (`Pilot-v39-work-v9`, ASCII header line followed by binary-framed payload/checksum) stores the macros, Solo settings, counters, timing, history, tables, trail, witness and pending decisions. Loading checks version, checksum, formula fingerprint, frame depth and subtree flags, then rebuilds the active path to recover formulas and undo records. Completed subtrees are skipped. Load only trusted checkpoints, since loading executes saved policy steps. Files are limited to 64 MiB. A checksum detects damage and does not authenticate a file.

### Interpret resumed timing

On `eval_seq` and `resume`, `wall_ms`, `wall_ns` and `selector_ns` cover the cumulative flight. For the latest command alone use `command_wall_ms`, `command_wall_ns` and `command_selector_ns`. Divide selector nanoseconds by wall nanoseconds of the same scope. Timings include any interrupted prefix executed again on resume. They exclude idle time and separate save/load commands. Logical cost count the prefix once.

## v37-c · Finishing and resuming a Solo flight

Start with `blackboard_sat --pilot-solo --json problem.cnf`. This policy tries the negative branch first. It uses the bit solver when at most 14 active variables remain.

```text
macro fly = pass t0 ; if n <= 14 then solve-leaf else split -@top-var recurse fly
cutoff 100000
eval-seq --model fly
```

### Get a solution

After SAT, run `model` to print the assignment, `verify-model` to check it again, or `save-model solution.txt` to write a DIMACS `v` line with a terminating zero. Saving replaces an existing file. JSON `model` events contain a signed integer array without the zero. The optional `--model` on `eval-seq` includes the array in the score itself. Without it, check `model_available`. Model access also works after a resumed search and when exhaustive search has found a witness but consumed its budget.

Pilot reverses decision literals, reduction undo records, assumptions, substitutions and variable elimination. It removes auxiliary variables introduced during evaluation and checks the result against **the frame where evaluation started**. At the initial frame this is the loaded CNF. After manual moves or replay it is the current subproblem. An exploratory move can yield SAT locally without a valid input witness. Pilot withholds such a model. A new evaluation replaces the previous result. Model commands reject a different formula.

### Continue after CUTOFF

If the score above says CUTOFF, use the following commands in the same session.

```text
checkpoint morning
resume morning 100000000
```

With only a solver cutoff, the positive integer adds solver cost to the **actual cost spent** at the checkpoint. The session cutoff stays unchanged. A JSON `resume` event reports cumulative work and branch results. Use `command_wall_ms` for the resume command alone. Return to the same formula, depth and subtree flags before resuming. A checkpoint keeps the original macros, profile, Solo setting, branch coverage mode, witness, completed work and pending siblings. Editing a macro later leaves the saved search unchanged.

Each name refers to an in-memory snapshot. Resuming leaves it available for another trial. After another cutoff, use `checkpoint morning` again to advance that name. Each distinct snapshot can retain substantial memory until Pilot exits. If interrupted inside a macro, Pilot reruns that node from its restricted input, counting the interrupted prefix once in the final logical work. A cutoff during the opening can rerun the opening. Completed subtrees are never searched again. Only Solo cost cutoffs are resumable. An unfinished policy, fuel exhaustion or the decision-depth guard needs a policy change.

### Control polarity and measure discovery

A leading minus flips the selected literal **after** ranking. For example, `split -@top-var#2 recurse fly` tries the negative of the second-ranked variable first. `-@top-wave-var` selects a negative variable and `-@top-wave` reverses the signed recommendation. This also works with `eval-var`. Pair and multi-literal selectors reject a leading minus.

Policy cost covers discovery, computation, scratch and arithmetic. Compare `total_cost` across runs. Use `selector_ns` for timing diagnostics.

### Read the depth profile

Each `by_depth` row uses depth relative to this evaluation. Depth zero is the opening. A restriction can end a child before the policy runs there.

| Field | Meaning |
| --- | --- |
| `policy_nodes`, `splits` | Policy executions and two-way decisions at this depth |
| `immediate_conflicts` | Child restrictions that immediately contradict the formula |
| `terminal_sat`, `terminal_unsat` | Policy instructions that end the node before a solver call |
| `t0_sat`, `t0_unsat` | Terminal results specifically from `pass t0` |
| `pass_lits_removed` | Sum of literal-count decreases across passes, counting a terminal pass as clearing its input |
| `leaf_sizes` | Histogram mapping active variable counts to explicit `solve-leaf` calls |
| `sibling_pairs`, `sibling_lit_gap_sum` | Pairs with both restrictions visited and the sum of absolute differences in remaining literal counts, with conflicts counted as zero literals |

Divide the gap sum by the pair count for average sibling imbalance. A zero pair count means there was no comparison at that depth.

## v37-e · Leaf instrumentation and threshold experiments

Pilot now reports actual block visits, sieve eliminations, early termination and packed operations. The previous estimate remains available as `leaf.legacy_cost`. For the optional `--root-leaf` shortcut, [adaptive policy](scripts/adaptive-leaf.pilot) and [benchmark](scripts/bench_leaf.py), see [section 10](#10-measuring-leaf-work-in-v37-e). Native defaults are unchanged.

## v37-d · Recursive Pilot search

Run a named strategy on both children of each decision. The [recursive example](scripts/recursive.pilot) uses T0 reduction, degree-based splitting and direct bit solving. See [section 9](#9-recursive-search-in-v37-d) for depth guards, shared cutoffs and search counters.

## v37-c · Programmable Pilot openings

Define named macros, preview concrete instructions with `expand-seq`, repeat steps to a bound or fixed point, and select a final two-way split using current formula metrics. See [section 8](#8-programming-a-search-opening-in-v37-c) and [the runnable policy](scripts/choose.pilot).

## v37-b · Stable rankings and repeatable work counts

- Wave and balanced wave rankings consider up to 32 high-degree variables. BVA and bridge rankings take a fixed shortlist of up to 128 pairs. Asking for a longer list preserves its prefix. Selectors still rerank after each formula change. Short previews can take more time than in v37-a.
- Pilot rejects inactive variables in assumptions and probes, including inside macros and explanations. An inactive variable occurs in neither a unit nor a remaining clause. Apply related assumptions together before reduction if they must refer to the original frame. An error discards the entire pending macro.
- Cardinality merge targets and overlapping subsumption candidates now use ordered traversal. Earlier scores can change. This change targets repeated single-thread work counts. Wall time and parallel scheduling can still vary.

### Reading a v37-b score

- `mem_cost` measures modeled work. Pilot sums the raw counters before rounding. `move_cost` includes the opening decision or rewrite, and `downstream_cost` is the remainder. Compare scores within the same accounting version.
- Every score (`autopilot`, `eval-*`, `sweep`, `sweep-ops`) reports its effective reduction `profile` (and `child_profile` for branching moves), so root (`full`) vs. in-tree (`tree`/`low`) differences are always explicit.
- A preview can show only a prefix. Evaluation uses the full plan and normally stops on the first model. Use `eval-all on` to measure every branch. A missing plan is an error. An unsuccessful search of a manual partition with unproven coverage reports `PARTIAL`.
- `complete` describes whether the requested evaluation finished. If an all-branch evaluation finds a model and then hits the budget, it reports `verdict=CUTOFF`, `complete=false`, and `logical_verdict=SAT`. Use `cutoff 0` for a zero budget and `cutoff off` to remove it.
- Sweeps separate `ranked`, `incomplete` and exhaustive SAT `all_branch_scores`. A null ratio means the score has no comparable baseline. Use `--strict-replay` when a replay needs a recorded hash at every hop.

---

## 1. Launching `--pilot`

### From the root of a CNF
```bash
./target/release/blackboard_sat --pilot problem.cnf --leaf-limit 14 [--split <rule>] [--ladder <spec>]
```

### Teleporting to any mid-search node from an Observatory trace
First record an `obs-v1` trace, then jump straight to any `node_path` (e.g. `0.b0`, `0.b1.c0`), verifying the SHA-256 `formula_hash` at every hop:
```bash
./target/release/blackboard_sat problem.cnf --leaf-limit 14 --observe trace.jsonl
./target/release/blackboard_sat --pilot --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14
```

Add `--json` for strict line-delimited JSON (NDJSON) output across **every** command (`status`, `cands`, `inspect`, `probe`, `pass`, `eval-*`, `sweep`, `autopilot`, and errors) when driving `--pilot` from a script or AI agent.

---

## 2. Reading the Wavefront Dashboard

Every step prints a 1-line status bar:
```text
[step 0 | replay:0.b0 | hash=2c3a8e54d48a] n=146 m=604 (m2=15, m3=589) | a_tot=4.137 a2=0.103 p=0.975 | fss_deficit=109.1 (fl=CLOSED) | cum_cost=0 | siblings=0
```

- `n`, `m`, `m2`, `m3`: active variables, total clauses, binary clauses, and length $\ge 3$ clauses.
- `a_tot = m / n`, `a2 = m2 / n`, `p = m3 / m`: `(2+p)`-SAT regime coordinates.
- `fss_deficit = 0.85 * n - m2`: binary-clause distance below the depth-5 staircase threshold. When `fss_deficit <= 75.0` (or `--fl-reach R`), `fl=OPEN` and full depth 1..6 wavefront diving activates; above `75.0`, `fl=CLOSED` (flat water).
- `siblings`: number of remaining sibling branches saved on the current frame (switch to them with `next`, or step back with `undo`).

---

## 3. Command Reference

### Inspect & Dry-Run (read-only)
| Command | What it does |
| :--- | :--- |
| `status` (`s`) | Reprint the current wavefront dashboard. |
| `cands [K]` | Show what `sp-cube4`, `sp-tau4`, `up-big`, and `big-ms` propose right now, plus the top-$K$ degree variables (default 8) with 1-step `T0` previews for both `+v` and `-v`. |
| `inspect <var>` | List binary neighbors and long-clause counts for `+<var>` and `-<var>`. |
| `probe <l1> [l2 ...]` | Dry-run assuming literals `l1, l2, ...` followed by `T0` (UP + 2-SAT SCC + ELS) **without** changing state; prints `UNDECIDED`/`SAT`/`UNSAT`, `Δn`, `Δm2`, `Δa2`, new `fss_deficit`, and `fl=OPEN/CLOSED`. |

### Step Forward / Rewind
| Command | What it does |
| :--- | :--- |
| `pass <name>` | Run one reduction pass (`t0`, `oneway_fl`, `fl`, `fl1`, `dl`, `vivify`, `ssr`, `bve`, `ple`, `autarky`, `xor`, `amo`, `horn`, or `full`). Explicit single passes like `pass fl` **bypass** the FSS gate so you can measure what `fl` would have cost or found in flat water. |
| `split <rule> [idx]` | Commit a built-in pure-`&Formula` splitter (`sp-cube4`, `sp-tau4`, `beam2-tau4`, `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, `vanilla-ms`), enter branch `idx` (default `0`), and save the other branches as siblings. |
| `branch <c1> \| <c2> ...` | Commit a manual disjoint cube partition and enter branch 0 (saving the rest as siblings). |
| `eqsplit <v1> <v2>` | Commit a 2-variable equivalence/parity cut `(v1 == v2) \| (v1 != v2)`. |
| `xorsplit <v1> <v2> <v3>` | Commit a 3-variable XOR parity cut `(v1 ^ v2 ^ v3 == 0) \| (v1 ^ v2 ^ v3 == 1)`. |
| `clausesplit <l1> [l2 ...]` | Commit a semantic clause cut `(F /\ (l1 v ... v lk)) \| F[~l1, ..., ~lk]`. |
| `next` | Pop and enter the next saved sibling branch on the current frame. |
| `ascend` | Walk up the stack to the nearest ancestor frame with remaining siblings and enter its next sibling (preserving `undo`). |
| `path` | Show the full ancestry stack from step 0 to the current frame (`depth`, `label`, `hash`, `n/m/m2`, `fl_gate`, `siblings`). |
| `siblings` | Show explored and remaining sibling branches (with assumption labels) on the current frame. |
| `diff [bookmark]` | Structural diff against `<bookmark>` (or the previous step when omitted): metric deltas, eliminated/new vars, added/removed binaries, new 2-clause equivalences, shortened clauses, BIG triangles/diamonds, and new XOR3 blocks. |
| `undo` (`u`) | Pop back to the previous formula state. |
| `save <path.cnf>` | Export the current formula to a DIMACS file. |

### Counterfactual Scoring (read-only, modeled `MemCost`)
| Command | What it does |
| :--- | :--- |
| `autopilot` (`auto`) | Solve the current formula to completion with the configured solver and report `Nodes`, `Splits`, `MemCost`, and wall time. |
| `eval-split <rule>` | Evaluate `<rule>` until SAT, exhaustion or cutoff. Use `eval-all on` to keep going after SAT. |
| `eval-var <v>` | Counterfactual 2-way split `[+v] \| [-v]`. |
| `eval-eq <v1> <v2>` | Counterfactual 2-variable equivalence/parity cut `(v1 == v2) \| (v1 != v2)`. |
| `eval-xor3 <v1> <v2> <v3>` | Counterfactual 3-variable XOR parity cut `(v1 ^ v2 ^ v3 == 0) \| (v1 ^ v2 ^ v3 == 1)`. |
| `eval-clause <l1> [l2 ...]` | Counterfactual semantic clause cut `(F /\ C) \| F[~C]`. |
| `eval-branch <c1> \| <c2> ...` | Counterfactual arbitrary manual cube partition (see Section 4). |
| `sweep [K]` | Batch counterfactual: evaluate `autopilot`, `sp-tau4`, `up-big`, `big-ms`, and the top-$K$ degree variables (default 6), ranked by `MemCost` and ratio vs. `autopilot`. |

---

## 4. Inserting Arbitrary Manual Moves (`branch`, `eqsplit`, `xorsplit`, `clausesplit`)

The main research payoff of `--pilot` is testing moves that **do not exist** in the solver's built-in menu before writing any heuristic code.

### A. Arbitrary Cube Partitions (`branch` and `eval-branch`)
- **Syntax**: signed DIMACS literals separated by spaces inside each cube, and cubes separated by `|`:
  ```text
  <lit ...> | <lit ...> [| <lit ...> ...]
  ```
- Positive integer `12` means $x_{12} = \text{true}$; negative integer `-12` means $x_{12} = \text{false}$.
- **Automatic Cover Verification**: for partitions touching $\le 12$ distinct variables, `--pilot` automatically checks all $2^k$ truth assignments and prints:
  - `cover=EXACT` when your cubes are **complete and pairwise-disjoint** (a sound DPLL/RFS partition), or
  - `cover=WARNING(missing=..., overlap=...)` if you accidentally omitted an assignment or created overlapping cubes (it still runs so you can explore partial slices intentionally).

**Worked examples:**
```text
# Standard 2-way split on variable 108
eval-branch 108 | -108

# Exact 3-way asymmetric partition covering all 4 assignments of (12, 17)
eval-branch 12 | -12 17 | -12 -17

# Exact 4-way 2-variable cube jump on (8, 108)
eval-branch 8 108 | 8 -108 | -8 108 | -8 -108

# Commit a manual 3-way partition and step into branch 0 (saving branches 1 & 2 as siblings)
branch 12 | -12 17 | -12 -17
```

### B. 2-Variable Equivalence / Parity Cuts (`eqsplit` and `eval-eq`)
`blackboard_sat` does not have a built-in equivalence-splitting rule, so `--pilot` provides one directly:
```text
eval-eq 53 108
eqsplit 53 108
```
This partitions $F$ into two strictly disjoint branches:
1. $F[x_{108} := +x_{53}]$ (enforcing $x_{53} = x_{108}$), and
2. $F[x_{108} := -x_{53}]$ (enforcing $x_{53} \ne x_{108}$).

Both branches simplify tautologies, duplicate literals, and unit clauses immediately, letting you test whether a parity cut accelerates collapse on a given formula family.

### C. 3-Variable XOR Parity Partitions (`xorsplit` and `eval-xor3`)
Test whether injecting a 3-variable GF(2) parity constraint unlocks Tier-1 XOR RREF and Tier-2 `XOR3 + bin` exchange:
```text
eval-xor3 12 45 108
xorsplit 12 45 108
```
This partitions $F$ into two strictly disjoint, exhaustive branches by appending the 4 CNF 3-clauses encoding:
1. $x_{12} \oplus x_{45} \oplus x_{108} = 0$ (even parity), and
2. $x_{12} \oplus x_{45} \oplus x_{108} = 1$ (odd parity).

### D. Semantic Clause / Lemma Cuts (`clausesplit` and `eval-clause`)
Test whether adding a candidate binary edge or lemma $C = (l_1 \lor \dots \lor l_k)$ triggers a `T0` / `fl` cascade while preserving exact completeness:
```text
eval-clause 12 -45
clausesplit 12 -45
```
This partitions $F$ into two strictly disjoint, exhaustive branches:
1. $F \land (l_1 \lor \dots \lor l_k)$ (adds the candidate clause directly, e.g. adding a binary edge to BIG), and
2. $F[\neg l_1, \dots, \neg l_k]$ (restricts by falsifying every literal in $C$; collapses immediately if $C$ is entailed or near-entailed).

### E. Multi-Literal Dry-Run Probing (`probe`)
Want to see if a specific 2- or 3-literal assignment punches into supercritical water before committing?
```text
probe -108
probe -108 45
```
`probe` restricts the formula, runs `T0` (UP + 2-SAT SCC + ELS), reports exact `Δn`, `Δm2`, `Δa2`, and whether `fl` flips to `OPEN`, and discards the temporary state.

---

## 5. Typical Research Workflow (Scripted, Batch, or Interactive)

You can pipe an investigation or batch `sweep` script straight into `--pilot` (add `--json` for machine-parseable NDJSON records on every line):
```bash
./target/release/blackboard_sat --pilot --json --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14 << 'EOF'
sweep 8
eval-branch -108 | 108 45 | 108 -45
eval-eq 108 45
eval-xor3 108 45 78
eval-clause 108 -45
quit
EOF
```

Compare `MemCost` across `sweep`, `eval-split`, `eval-var`, `eval-branch`, `eval-eq`, `eval-xor3`, and `eval-clause`:
- If `eval-var` (or `sweep`'s top variable) beats `autopilot` / `eval-split`, you have a **ranking/scoring blind spot** ("solver did X instead of Y because of Z").
- If `eval-branch`, `eval-eq`, `eval-xor3`, or `eval-clause` beats every built-in rule and single-variable split, you have quantitative evidence for a **missing solver operator**.

---

## 6. Broad Discovery, Rewriting & Extended-Resolution Ops (Pilot+)

### Structural Discovery (read-only)
| Command | What it does |
| :--- | :--- |
| `pairs [K]` | List top-$K$ 3..6-clause co-occurring pairs (inverse-length weighted) (with dominant literal pair for `clausesplit`/`def-or`) and top-$K$ non-adjacent binary-bridge pairs ranked by shared binary neighbors (Zykov `eqsplit` targets). |
| `motifs [K]` (`xors`) | Find 2/4 and 3/4 partial XOR3 triples (printing exact missing clauses for `clausesplit`/`xorsplit`) plus BIG triangle/diamond counts. |
| `wave [--balanced] [K]` | Probe top candidate variables via `T0` and rank single literals (or balanced variables with `--balanced`) by $\Delta\text{fss\_deficit}$ drop toward `fl=OPEN`. |
| `wave-vars [K]` | Balanced cliff-crosser ranking: probes both `+v` and `-v` via `T0`, ranking variables by `(both_open, worst_deficit = max(def(+v), def(-v)))`. |
| `preview-er [K]` | Cheap read-only ER dry-run on top-$K$ co-occurring pairs (`def-or`/`def-xor`), reporting `rewritten_clauses`, `dn`, `dm2`, `d_fss_deficit`, and `fl_gate` without solving. |
| `preview-bva [K]` | Cheap read-only one-sided BVA biclique scan (2- and 3-literal bicliques with $q \ge 2$), ranked by net clause reduction (`matched_clauses` vs. `p + q`). |
| `preview-bridge [K]` (`preview-hbr`) | Cheap read-only bipolar bridge scan (`c_+ >= 1` and `c_- >= 1`), recommending `hbr` vs. `factorize` and reporting exact $\Delta m_{2,\text{eff}}$. |
| `clauses [var\|lit\|--len L\|--limit K]` | List clauses with their `cid` indices (`0..m-1`) for `res-pair` and `del-clause` (default limit 32). |
| `components` | Report connected components of the clause-variable primal graph (`num_components`, `disconnected`, `largest_var_frac`, sizes, sample vars). |
| `cut-check [--t0] <v\|l ...>` | Analyze whether removing variables (or restricting literals + `T0` with `--t0`) disconnects the primal graph. |
| `inspect <var>` | Shows binary neighbors, clause IDs (`pos_bin_cids`, `neg_bin_cids`, `pos_long_cids`, `neg_long_cids`), **and** actual long clauses touching `+<var>` and `-<var>`. |

### Rewriting, Extended-Resolution (ER), Proof & Structural Primitives
| Command | What it does |
| :--- | :--- |
| `add-clause [--rup] <l1> [l2 ...]` | Check and add a clause. Use `--rup` to require strict reverse unit propagation or a tautology. |
| `del-clause [--rup] <cid>` | Check redundancy against the remaining formula before deleting the clause. Use `--rup` to require strict RUP or a tautology. |
| `res-pair <cid1> <cid2>` | Resolve two clauses on their unique complementary pivot literal without global BVE blowup (reports `UNSAT` on empty resolvent). |
| `hbr [<l1> <l2> \| all [limit]]` | Apply targeted Hyper-Binary Resolution on `(l1, l2)` or globally across 3..6-clauses (up to `limit`, default 256). |
| `bridge <l1> <l2>` | Bipolar bridge compression: emits explicit HBR when $c_+ c_- \le c_+ + c_-$, else factorizes through one-sided ER variable `z => (l1 v l2)` with `(~z v u)` binaries. |
| `assume <l1> [l2 ...]` | Commit a single-branch literal restriction (no siblings), automatically reporting `autarky=true/false`. |
| `subst <v> <lit>` | Commit a single-branch variable substitution $x_v := \text{lit}$ (no siblings). |
| `def-or <l1> <l2>` | Commit Tseitin ER definition $z \leftrightarrow (l_1 \lor l_2)$ and rewrite clauses containing $\{l_1, l_2\}$. |
| `def-or1 <l1> <l2>` | Commit one-sided ER OR ($z \Rightarrow l_1 \lor l_2$): rewrites clauses containing $\{l_1, l_2\}$ to $z$ and appends only `(~z v l1 v l2)` (omitting redundant definitional binaries so `m2` / `fss_deficit` is not spoofed). |
| `def-and <l1> <l2>` | Commit Tseitin ER definition $z \leftrightarrow (l_1 \land l_2)$ and rewrite clauses containing $\{\neg l_1, \neg l_2\}$ to $\neg z$. |
| `def-xor <v1> <v2>` | Commit Tseitin ER definition $z \leftrightarrow (v_1 \oplus v_2)$ and compress matching XOR-pair clauses `(v1 v v2 v R) /\ (~v1 v ~v2 v R) -> (z v R)` (and odd pairs to `~z v R`). |
| `def-ite <c> <t> <e>` | Commit 3-input ER multiplexer $z \leftrightarrow \text{ITE}(c, t, e)$ and compress matching ITE-pair clauses `(~c v t v R) /\ (c v e v R) -> (z v R)` (and `~t`/`~e` pairs to `~z v R`). |
| `bva <l1> <l2> [l3 ...]` | Commit one-sided Bounded Variable Addition (Manthey–Heule–Biere) replacing all complete biclique clauses $L \times R$ (including duplicates) with `(~z v l)` and `(z v R)`. |
| `fl-local [cands\|cone] [hops=H] [limit=K] <v\|lit\|@sel> [...]` | Locally-scoped depth-1 failed-literal probing (candidate-scoped on `F` or compact induced `hops`-hop cone `C_local ⊆ F`; see [v37-f](#v37-f--locally-scoped-failed-literal-probing-fl-local-and-multi-level-fl)). |
| `resolve <v> [max_res]` | Commit manual single-variable Davis-Putnam / BVE elimination of `<v>` (default cap `2048` resolvents). |
| `xorsplit <v1> <v2> [v3 ...]` | Generalized $k$-XOR parity partition ($k \ge 2$): exact clauses for $k=2,3,4$ (`WatchedXor`-compatible); Tseitin 3-XOR chain for $k \ge 5$. |
| `card-split <l1..lk> <= <b>` | Cardinality partition ($\sum l_i \le b \mid \sum l_i \ge b+1$) using direct pairwise encoding for small `b=1` or triangular Sinz sequential counters. |
| `seq <c1> ; <c2> [; ...]` | Commit a multi-step macro chain onto the undo stack (supports all 17 `@top-*` and `@split:<rule>` selectors, optionally `#k`; see [v37-e selector reference](#complete-selector-reference)). |

### Extended Counterfactuals, Live Knobs & Broad Sweeps
| Command | What it does |
| :--- | :--- |
| `eval-pass <name>` | Read-only counterfactual: apply `pass <name>` (bypassing FSS gate) + `autopilot`, reporting `pass_cost + downstream_cost`. |
| `eval-add-clause`, `eval-del-clause`, `eval-res-pair`, `eval-hbr`, `eval-bridge`, `eval-assume`, `eval-subst` | Read-only `MemCost` counterfactuals for each proof/structural/restriction operator above. |
| `eval-def-or`, `eval-def-or1`, `eval-def-and`, `eval-def-xor`, `eval-def-ite`, `eval-bva`, `eval-resolve` | Read-only `MemCost` counterfactuals for each ER/BVA/rewriting operator above. |
| `eval-xor <v1> <v2> [v3 ...]` | Read-only generalized $k$-XOR parity split counterfactual (alongside `eval-xor3`). |
| `eval-card <l1..lk> <= <b>` | Read-only cardinality split counterfactual ($\sum l_i \le b \mid \sum l_i \ge b+1$). |
| `eval-seq <c1> ; <c2> [; ...]` | Read-only multi-step macro counterfactual chaining any sequence of `sym-break`, `def-or`, `def-or1`, `def-and`, `def-xor`, `def-ite`, `bva`, `add-clause`, `res-pair`, `hbr`, `bridge`, `del-clause`, `assume`, `subst`, `resolve`, and `pass <name>` followed by `autopilot` (supports `@top-*` symbolic selectors and cooperative cutoffs). |
| `set-split [rule]` | Show or live-override the active `SplitRule` (`sp-cube4`, `up-big`, `sp-tau4`, `big-ms`, etc.) inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `set-fl-reach [R\|off\|default]` | Show or live-override the active FSS `fl` gate reach inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `set-fl-metric [raw\|effective]` | Show or live-switch the FSS `fl` gate metric between raw `m2` (`raw`, default) and the filtered directed Molloy–Reed estimate `m2_eff` (`effective`; also `--fl-metric raw\|effective` on the CLI). |
| `set-ladder [spec\|default]` | Show or live-override the active reduction ladder spec inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `set-leaf-limit [N]` | Show or live-override the active `bit_leaf_solve` limit (`0..=22`) inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `eval-all [on\|off]` | Toggle evaluating **all** branches on SAT formulas (disables short-circuit branch-order bias; also `--eval-all` CLI flag). |
| `profile [auto\|full\|in-tree\|low]` | Show or override the reduction profile (`auto` uses `full` at root `depth=0` and exact `in-tree` `SubtreeFlags` at replayed mid-search nodes and child branches; also `--profile` CLI flag). |
| `cutoff [off\|<cost>\|<R>x]` | Set a cooperative `MemCost` cutoff (absolute cost or multiplier of the current formula hash's `autopilot` baseline, with the same active reduction flags, e.g. `cutoff 1.5x`) to abort losing `eval-*`/`sweep` counterfactuals early with `verdict=CUTOFF` (also `--cutoff <cost>` CLI flag). |
| `sweep-ops [K]` | Broad operator discovery sweep ranking `autopilot`, built-in splitters, top-$K$ vars, co-occurring & binary-bridge `eqsplit`/`clausesplit`, partial-XOR3 `xorsplit`/`clausesplit`, and `def-or`/`def-xor` by `MemCost`. |
| `explain [auto\|<rank>\|<op> ...]` | Pass-level attribution and decisive-pass breakdown (`fl:unsat`, `t0:unsat`, `leaf:unsat`, etc.) using an in-memory Observatory trace. Supports `auto`, sweep `<rank>`, and direct operator forms including all new primitives. |
| `apply <rank> [branch_idx]` | Commit ranked move `#<rank>` (1-based) from the last `sweep`/`sweep-ops` directly on the current formula state (entering `branch_idx`, default `0`, for branching moves). |

### Comparison and proof semantics

- The JSON explanation for a move reports `comparable=false`, `saved_percent=null` and `delta_cost=null` for a cutoff, a verdict mismatch, a zero baseline, or incompatible work such as exhaustive SAT against first-model search. Individual pass counts remain available. Missing BVA matches and malformed definitions produce command errors.
- Pilot stores relative cutoff baselines by full formula fingerprint and active search flags. A new profile or changed solver setting clears stale comparisons. If `cutoff` reports a null effective budget, run `auto` on that frame before evaluating with a multiplier. Absolute budgets work immediately.
- `RUP` means assigning the negation of the clause led to a conflict by restriction or unit propagation alone. `TAUTOLOGY` is also accepted. `T0_VERIFIED` means the stronger T0 reduction found a contradiction after propagation stalled. `UNVERIFIED` means neither test proved redundancy. Strict mode refuses the last two. Without `--rup`, an unverified edit can change the problem. `rup_cost` reports the modeled check cost already included in the opening cost.
- The effective metric recognizes the signed pattern `(~z OR x OR y), (z OR ~x), (z OR ~y)` when the output has a single binary polarity. It excludes the two defining edges at **both** endpoints, and excludes unused outputs from the estimate's normalization. AND uses the dual signed pattern. Genuine rewritten clauses and bipolar bridges still contribute. The gate continues to use the full active-variable count for its threshold. This structural heuristic cannot identify every possible encoding.

### Python / Agent Scripting Ergonomics (`--json`)
- **Deterministic framing:** In `--json` mode, startup and **every** command (including errors and multi-line mutating commands) ends with `{"event":"ready","step":<depth>}`. A Python client simply reads lines until `ev["event"] == "ready"` with zero per-command special cases.
- **Stack navigation & bookmarks:** Use `undo [N|all]` to pop multiple frames at once, and `mark <name>` / `goto <name>` / `marks` to snapshot and jump back to any formula state during multi-step tree search.


## 7. Evaluating a collection

Build the release solver, then pass CNFs, directories, or repeatable `--replay CNF TRACE` pairs. Directories are searched recursively for `*.cnf`. Each pair selects every distinct recorded node at `--depth` (default 1). Pilot checks every replay hop and the runner checks the target hash. Use `--binary PATH` to select another build.

```bash
python3 scripts/eval_collection.py --policy 'def-or1 @top-er ; pass t0' cases/ > roots.json
python3 scripts/eval_collection.py --policy 'pass t0' --cutoff 1.5x --depth 1 \
    --replay a.cnf a.jsonl --replay b.cnf b.jsonl > children.json
```

Each case gets a fresh JSON session with the chosen `--profile` and `--fl-metric`. The runner measures unbounded autopilot before applying the policy cutoff. The trace locates the starting formula. Both solves use the current Pilot configuration. Selectors resolve again on each intermediate formula. A sample contributes once per input occurrence.

- Each row reports baseline and policy details. `ratio` is policy MemCost divided by baseline MemCost. Below 1 is a win. The summary calculates the geometric mean, win fraction, ties, losses and five worst regressions over comparable rows.
- Selector discovery is measured separately as elapsed `selector_ns`, included in policy wall time. MemCost measure modeled transforms, checks and solves. Timing depends on the host. Do not add nanoseconds to cost.
- Cutoffs, zero costs, mismatched profiles or verdicts and errors are excluded from ratios. A policy containing `assume`, `subst` or a non-strict clause edit is exploratory even if the verdict happens to agree.
- An unavailable selector, failed replay or timeout produces an error row. The rest of the collection continues. Errors and verdict/profile mismatches give exit status 1 after printing the report. Invalid input lists give status 2. Always check `summary.compared` and `summary.counts`. If no rows qualify, win rate and geometric mean are null.

## 8. Programming a search opening in v37-c

Try the included example from the repository root.

```bash
./target/release/blackboard_sat --pilot --json problem.cnf < scripts/choose.pilot
```

Or paste these lines into an interactive session.

```text
macro clean = pass t0
macro pick = if m2 > 0 then eval-var @top-wave-var else eval-var @top-var
macro play = repeat 4 clean ; pick
macros
expand-seq play
auto
eval-seq play
```

Pilot repeats T0 until the formula stops changing or four iterations finish. If reduction decides the problem, execution ends immediately. Otherwise the macro selects a balanced wave variable when binary clauses remain and a high-degree variable otherwise. The solver searches the resulting branches with its configured child profile. The program controls the opening at the selected frame. Descendants use the normal solver strategy.

### Definitions, preview and undo

| Command | Effect |
|---|---|
| `macro NAME = STEPS` | Define or replace a session macro. Separate steps with semicolons on one line. |
| `macros` | List names and bodies in name order. |
| `expand-seq STEPS` | Run the reached transforms on a scratch formula, showing concrete instructions without launching downstream search. |
| `seq STEPS` | Commit one undoable frame for the whole program. A command error discards pending changes. |
| `eval-seq STEPS` | Score the opening and downstream search without changing the current frame. |
| `repeat N STEP` | Shorthand for committing `seq repeat N STEP`. |

Use a name as a complete step, as in `seq clean ; clean`. Names are case-sensitive, start with an ASCII letter and continue with ASCII letters, digits, underscores or hyphens. Avoid command names. Bodies resolve at invocation, so redefining a helper changes callers. The session retains definitions across undo and bookmark jumps. To reuse them in a new process, save the command lines in a text file like the supplied example. Use one definition per line and put comments on separate lines starting with #.

With JSON output, `expand_seq` and `eval_seq` include `expanded` (literal commands in execution order), `steps` (result labels), `selector_ns` and `exploratory`. An expansion reports `outcome` as OPEN, SAT or UNSAT. OPEN means the program left work for the solver. A terminal split appears in the expansion without visiting either child. The preview performs actual reduction and discovery on a copy, so it can cost time. Only evaluation uses the scoring cutoff.

### Control flow

- `repeat N STEP` accepts 1 through 256 iterations. Use a macro name to repeat several actions. Each iteration reranks candidates on the current formula. The loop stops after an unchanged formula fingerprint, a terminal result, a cutoff or the bound. An unavailable selector is an error. There is a limit of 24 nesting levels and 4096 executed instructions per invocation, including control steps and macro calls.
- `if [!]has @SELECTOR then STEP else STEP` probes whether a selector yields a candidate on the current formula (with per-formula caching; see [v37-e](#guard-steps-on-selector-availability-if-has-selector)).
- `if METRIC OP VALUE then STEP else STEP` reads the intermediate formula at that point. The else arm is optional. Only the chosen arm executes. Use spaces around the operator. Choose from `<`, `<=`, `==`, `!=`, `>=`, `>`. See [adaptive policies](#v37-d--adaptive-solo-policies) for search history and cost metrics. Frame and formula metrics are `depth`, `n`, `m`, `m2`, `m3`, `a_tot`, `a2`, `m2_eff`, `fss_deficit` and `fl_gate`. Compare against finite numbers or use `fl_gate == OPEN` and `fl_gate == CLOSED`. Comparisons use unrounded values.
- Each arm or loop body takes one step. A semicolon starts the next outer step. Wrap multi-step bodies and nested conditions in named macros.

```text
macro compress = def-or1 @top-er ; pass t0
macro gated = if fl_gate == CLOSED then compress else pass t0
expand-seq repeat 3 gated
```

This example needs an eligible pair whenever the gate is closed. Inspect the preview before committing. A rewrite that introduces a new variable can keep changing the fingerprint even when little is gained, so keep the bound small.

### Relative branching and accounting

End an `eval-seq` with `eval-var LITERAL` for an exact two-way partition. A signed literal selects the first polarity. The complement is second. Use `@top-wave` for a signed choice, or `@top-var#2` for the second highest-degree active variable. The standalone `eval-var` takes selectors too. Put the split after any repetition. Committing a branching program with `seq` is rejected.

```text
eval-all on
eval-seq pass t0 ; eval-var @top-var#2
eval-all off
```

Default evaluation stops at the first model. With `eval-all on`, all children are measured unless the budget is exhausted. JSON reports the visited `branches`, `child_profile` and `eval_all`. The prefix is charged once, then child construction and solving share the remaining budget. Compare like search modes. An exhaustive SAT cost includes work beyond the first model. A branch verdict after `assume` or `subst` only describes the restricted problem.

### Reuse across collections

```bash
python3 scripts/eval_collection.py \
  --macro 'clean = pass t0' \
  --macro 'pick = if m2 > 0 then eval-var @top-wave-var else eval-var @top-var' \
  --policy 'repeat 4 clean ; pick' cases/
```

Each fresh Pilot session receives all definitions. The report retains the definitions and each actual expansion. Executed assumptions, substitutions and non-strict edits mark a completed row exploratory even inside a nested macro. The runner excludes these rows from speed comparisons.

## 9. Recursive search in v37-d

Run [scripts/recursive.pilot](scripts/recursive.pilot) from the repository root.

```bash
./target/release/blackboard_sat --pilot --json problem.cnf < scripts/recursive.pilot
```

The same policy fits on one definition line in an interactive session.

```text
macro strategy = pass t0 ; if n <= 14 then solve-leaf else split @top-var recurse strategy
expand-seq strategy
eval-seq strategy
```

At each node the policy runs T0. A terminal reduction ends that subtree. Otherwise the policy counts the remaining active variables. At 14 or fewer it solves the residual formula directly with the bit solver. Above 14 it chooses the highest-degree active variable, restricts the formula to its positive polarity and starts the strategy again. If that subtree fails, Pilot searches the negative sibling from the same parent. This example controls every branching decision. Its `native_calls` count is zero when a recursive search runs.

### Instructions and stopping rules

| Instruction inside a program | Behavior |
|---|---|
| `split LITERAL recurse NAME` | Evaluate a complete two-way literal partition. Apply the named macro in each nonterminal child. Use a signed literal or a single-literal selector. |
| `eqsplit` / `xorsplit` / `clausesplit ... recurse NAME` | Evaluate a complete two-way structural partition (equivalence, k-XOR parity, or semantic clause cut) and recurse into `NAME` on both children (see [v37-e](#recursive-structural-splits-eqsplit-xorsplit-clausesplit-recurse)). |
| `choicesplit SELECTOR [order=MODE] recurse NAME` | Explore one child per member of a verified exactly-one group. See [value ordering](#choose-the-order-of-a-multiway-split). |
| `solve-leaf` | Use the exact bit solver on up to 22 active variables. This explicit instruction works independently of the native solver's leaf threshold. Larger residuals produce an error. |
| `solve` | Hand the current formula to the configured native solver. |
| `eval-var LITERAL` | Make one partition and use the native solver on its children, as in section 8. |

These are final instructions. Put them after any repeat loop. Ordinary macro calls still expand in the current frame and have a 24-level nesting limit. A recursive branch starts a fresh program in a child. The child may run a different named macro. Its fuel allowances are fresh, while the work budget belongs to the entire evaluation. If a program ends without a decision, split or explicit solver instruction, native mode solves the residual and Solo leaves it open.

The `depth` condition metric counts decisions from the original root, including the starting depth of a replayed frame. The following hybrid policy lets Pilot control the first six levels and delegates deeper nodes.

```text
macro decide = if m2 > 0 then split @top-wave-var recurse hybrid else split @top-var recurse hybrid
macro hybrid = pass t0 ; if depth >= 6 then solve else decide
eval-seq hybrid
```

A signed choice such as `@top-wave` tries the selected polarity first. Numeric IDs can become inactive after restriction. Selectors resolve against the current child after each transformation. Empty satisfied children and immediate contradictions require no macro call. Auto profile uses the parent frame's subtree settings for descendants. The depth-first stack defaults to 256 decisions below the starting frame. Use `set-max-depth` to change the limit. Hitting the guard produces STOPPED in Solo and an error in native mode. Use a depth guard for policies that can grow the formula.

### Correctness and accounting

- Use problem-preserving operations in recursive search. Pilot rejects executed assumptions, substitutions and non-strict clause edits in recursive children and in a prefix that reaches a recursive split. This prevents a failed restricted slice from closing a whole subtree. A command error discards the evaluation. The current formula, siblings and undo stack stay unchanged.
- `expand-seq` previews the current node through its next split or solver instruction. It never descends the tree. `eval-seq` runs the search and reports a verdict and costs. It does not export a model or proof. Use the ordinary solver's model and verification options for a witness.
- Pilot stops on the first model by default. `eval-all on` visits both polarities at every policy decision. This measures exhaustive policy work, not a model count. One cooperative cutoff covers the whole search. A cutoff after a model preserves `logical_verdict=SAT` alongside `verdict=CUTOFF` and `complete=false`.
- The root prefix and construction of visited root children contribute to `move_cost`. Deeper work and solver calls contribute to `downstream_cost`. Pilot sums raw work before rounding. Root branch rows use incremental cost and omit the shared prefix. Selector time accumulates separately across the tree in `selector_ns`.

### Reading a recursive score

The `eval_seq` JSON event retains the root expansion. When execution reaches a recursive split or explicit solve instruction, it also reports these counters.

| Field | Meaning |
|---|---|
| `policy_nodes` | Program invocations at search nodes, including the root. Helper macros in the same frame do not add nodes. |
| `policy_splits` | Partition decisions made by the program. |
| `leaf_calls` | Explicit bit-solver calls. |
| `native_calls` | Handoffs to the native search engine. A zero count confirms the policy handled the search itself. |
| `max_policy_depth` | Deepest edge visited relative to the starting frame. |

`nodes` and `splits` include policy work and native solver counts. The `branches` array summarizes the visited root subtrees. A reduction that settles the root before a search instruction uses the ordinary terminal sequence report.

### Run a collection

```bash
python3 scripts/eval_collection.py \
  --macro 'strategy = pass t0 ; if n <= 14 then solve-leaf else split @top-var recurse strategy' \
  --policy strategy cases/
```

Check the number of comparable rows, verdicts and native calls together. For repeatable comparisons use the same starting frames, solver settings and search mode.

## 10. Measuring leaf work in v37-e

### Compare the two root paths

Start Pilot with `--leaf-limit 22` on a small CNF. The native solver normally runs root reduction before considering the leaf solver. Enable the shortcut to try the bit solver first when the root fits the configured limit.

```text
set-root-leaf off
auto
set-root-leaf on
auto
eval-seq solve-leaf
```

The equivalent command-line experiment is `blackboard_sat problem.cnf --root-leaf --leaf-limit 22 --verify --stats`. The shortcut is off by default. Zero disables automatic leaf selection. Larger roots follow the existing search path. An explicit `solve-leaf` in a policy still uses the hard cap of 22 regardless of the native limit. Switching root mode clears the cached cutoff baselines and sweep rankings, so run `auto` again before applying a relative cutoff.

### Read the counters

The human output of `auto` and `eval-seq` includes a leaf summary. Their JSON reports include a nested `leaf` object. The same counters cover direct bit solves and those reached through native solver calls. In a recursive policy, the existing top-level `leaf_calls` counts explicit instructions only.

| Field under `leaf` | Meaning |
|---|---|
| `calls`, `sat`, `unsat` | All leaf invocations and their outcomes |
| `tiers` | Calls entering the 1–7, 8–14 and 15–22 active-variable kernels. Empty and already contradictory inputs may finish before tier selection. |
| `possible_blocks` | One block of up to 128 assignments for tier A, otherwise 2^(active variables − 7) per call |
| `tested_blocks` | Inner blocks actually visited |
| `sieved_blocks` | Blocks ruled out by the sieve, including entire rejected top assignments |
| `unvisited_blocks` | Blocks left unexplored after success. They have no recorded refutation. |
| `top_visited`, `mid_survivors` | Top assignments entered and surviving middle bits in masks prepared for search |
| `partition_checks` | Candidate versus clause-mask checks during greedy variable placement |
| `clause_checks` | Packed mixed-clause predicates tested during enumeration |
| `mask_unions`, `intersections` | Mask construction and intersection operations instrumented in the kernel |
| `early_breaks` | Empty masks that end a scan or terminate preprocessing |
| `word_ops`, `work` | Counted word events and the raw leaf work vector |
| `mem_cost`, `legacy_cost` | Charged leaf work and the old full-enumeration estimate for reference |

Check that `possible_blocks = tested_blocks + sieved_blocks + unvisited_blocks`. A SAT exit may leave valid blocks untouched. An UNSAT exit has no unvisited blocks.

The current accounting version is `work-v7`. Partition checks stream eight-byte tuples and contribute to `bytes_copied` at one cost per 64 bytes. Each leaf call bills one word operation per four packed clause checks, rounded up. The counters still report the raw number of checks. T0 and instrumented reduction engines contribute their measured work directly. The fallback scan applies only when no instrumented writer contributed. These are modeled costs, not CPU cycles. The legacy leaf estimate is never charged. The analyzer validates work journals from v2 through v5 and suppresses ratios across accounting versions. Recompute older baselines before comparing them with v37-i.

### Experiment with adaptive limits

The supplied [adaptive policy](scripts/adaptive-leaf.pilot) recomputes clauses per active variable after T0 in every child. It allows larger leaves on denser residuals, where the extra constraints may eliminate more blocks before testing.

```text
macro high = if n <= 22 then solve-leaf else split @top-var recurse adaptive
macro low = if n <= 14 then solve-leaf else split @top-var recurse adaptive
macro adaptive = pass t0 ; if a_tot >= 3 then high else low
eval-seq adaptive
```

The density threshold of 3 is an experimental choice. Edit the macro to test another boundary. It does not change Autopilot defaults.

### Reproduce the comparison

```bash
cargo build --release --bin blackboard_sat
python3 scripts/bench_leaf.py --random-suite --repeats 10 > random-leaves.jsonl
python3 scripts/bench_leaf.py --repeats 10 cases/*.cnf > my-leaves.jsonl
```

The runner compares native search with the root shortcut off and on at the same limit of 22, plus three recursive T0 policies with fixed limits of 14 and 22 or adaptive selection. It rotates command order, drops one warm-up per mode and reports median milliseconds and cost with the first measured leaf counters. The random suite checks 12 seeded formulas at each even size from 12 to 22 against an independent Python truth table. User-supplied formulas are checked for verdict agreement between modes. The runner stops on an inconsistent verdict, error, timeout or unexpected native handoff in a policy. Keep wall time and modeled work separate when interpreting results.
