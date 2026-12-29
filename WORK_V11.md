# Accounting in v41-b

Use the [Pilot manual](PILOT_MANUAL.md#pilot-v41-b-and-work-v11-b) for commands, checkpoint compatibility and JSON examples. The [v10 archive](baselines/work-v10/README.md) preserves the old measurements. Compare completed runs with matching accounting version, projection and task.

## What a cost measures

`Work` counts logical events. Add the eleven counters first, then project the sum. These weights describe the abstract machine. They do not measure CPU instructions, resident memory or elapsed time.

| Event | MemCost | Uniform | BusTraffic |
| --- | ---: | ---: | ---: |
| Literal read, trail pop or word operation | 1 | 1 | 1 |
| Literal write, SCC vertex or SCC edge | 2 | 1 | 2 |
| Binary edge or trail push | 1 | 1 | 2 |
| Watch visit | 4 | 1 | 2 |
| Clause visit | 8 | 1 | 2 |
| Copied payload | 1 per 64 bytes | 1 per 64 bytes | 1 per 8 bytes |

Pilot uses MemCost. Retain partial lines across calls. A combined 64-byte copy costs one even if split into 63 bytes of solver work and one byte of policy work. Repricing a saved vector answers what that execution would cost under a different projection. A budget-aware policy might choose a different execution under those prices.

## What is enforced

* Metered clause iterators charge the consumed prefix. Native splits return a value and its work together. Settle child work before testing success, failure or absence of a plan. Strict RUP includes watched propagation even on rejection.
* Active summaries belong to a formula generation. Structural edits invalidate the summary. Repeated reads on one generation reuse the bitmap and IDs. A transient residual must have its own summary.
* The statement and search return gates include policy and solver work. Test equality, overshoot and the zero limit separately. Atomic calls can overshoot. The [manual](PILOT_MANUAL.md#interruptions-and-replay) describes the replay boundary.
* Every active reduction pass in `src/reduce.rs` must meter its own real work; `run_metered_pass` asserts loudly on zero work delta instead of falling back to a 1x linear scan.
* The Rocq development states conditions on abstract commits and replay. It does not prove that the Rust implementation emits all events or that prices predict time.

## Revision work-v11-b

Revision `work-v11-b` (`Pilot-v41-b-work-v11-b` checkpoints) preserves all eleven counters and weights while closing the remaining pass, native-vs-Pilot, and selector accounting distortions:

* **Complete reduction-pass metering & no linear fallback:** `WatchedXor`, `WatchedAmo`, `extract_amk_counters`, `run_tier2_cross_algebra`, `binary_hyper_subsumption`, `probe_hbr_level0`, `gate_structural_hash`/`detect_gate`, `pure_literal_elim`, `polarity_autarky_elim`, `mass_bounded_var_elim`, `blocked_clause_elim`, `HornExit` (classification, Aspvall 2-SAT SCC, and Horn fixpoint), `cpr_emit_one_pr_binary`, and `fl_probe` setup/FSS-gate scans are directly metered. The silent `!instrumented` 1x fallback in `run_metered_pass` is deleted and replaced with an explicit assertion.
* **Native-vs-Pilot parity:** `ArticulationScratch::compute_cut_balance`, native RFS component factoring (`has_multiple_components`, `split_connected_components`), `compact_active_vars`, and active-variable leaf/bailout gates are metered with exact Observatory conservation and deterministic 1/2/4-thread agreement. `scripts/check_meter.py` scans `src/lit.rs` outside `Formula`, `MeteredFormula`, and `MeteredClause` impls.
* **Selector calibration:** Removes redundant upfront `transform_work` double-billing on AMO/EO and self-metered selectors, adds zero-binary short-circuits, bills ordered map/set accesses (`Work::tree_access`) and comparison sorts (`Work::sort_work`) with `DiscoveryLimit` checks in `@top-bridge`, `@top-xor3`/`@top-xor3-miss`, `@top-bva`, `@top-sim-eq`, `@top-cut-var`, and `@top-wave*`, and replaces the per-pair inner `BTreeMap` in `@top-er` with a fixed `[usize; 4]` table.

## Revision work-v11-a

Use the complete revision string as the compatibility key. The analyzer also reads original work-v11 and work-v11-a journals. The checkpoint layout changed to retain child work snapshots and discarded expenditure. The Rocq theorem `replay_conservation` splits the old bill at the saved prefix and charges the abandoned suffix with its original byte carry. The new suffix starts with the saved prefix carry.

Pair discovery charges an ordered access as one word operation plus the bit length of the current collection size. This convention is independent of host tree layout. An ER record uses 40 logical bytes plus 16 per signed key and 24 per frequency update. Ranking uses an ordered key with descending weight, count and dominant frequency followed by ascending variable IDs. A ranked key and record cost 88 bytes together and emitting a record costs 48 bytes. EQ uses 24 bytes per distinct shared pair, 8 per count update, 48 per ranked entry and 24 per emitted record. The paired calibration holds clause volume constant and varies pair diversity and graph connectivity. These are logical payloads, excluding host allocation and deallocation.

## Review and tests

Run `sh scripts/check_v41.sh` with Rust, Python 3, Coq and OCaml available. The deterministic checks fail on accounting drift or an inadmissible completion. The timing report is diagnostic. It compares the median of three runs per selector on seeded random 3-SAT and structured-mix formulas to the median across selectors. A tenfold deviation warrants investigation on representative inputs before changing any weights.

In the v41-b release calibration, the selector spread dropped from ~51x (under v41-a) to ~12.5x on seeded random 3-SAT and ~12.5x on the structured-mix fixture (AMO/EO cliques, XOR3 blocks, BVA shared remainders, and bridges), with zero 10x outliers across all 30 selectors on both fixtures. The pure Pilot all-false check agreed with the native count at 9.66 times the cost. This compares one task and includes interpreter work.

The source inventory limits raw access counts by file, function and member. It includes existing hand-metered kernels, diagnostics and test code. It cannot detect a change in loop multiplicity at an existing site. Some formula storage remains crate-visible. Bulk rewrite charges and logical payload counts still abstract over allocator, sort and map internals. Ledger conservation alone cannot detect missing events.

### Contributor checklist

1. Meter each new loop through a metered view or an explicit work accumulator. Avoid new estimate functions.
2. Inspect raw access changes with `python3 scripts/check_meter.py`. Document any exemption before changing the inventory.
3. Settle child work on every return path. Test a failed attempt and an early exit against a full scan.
4. Route terminal results through budget checks after verification, hooks and merges. Test the exact cost and both neighbors.
5. Extend `scripts/work_guard.py` with the operation and a reproducible fixture. Check cache hits, replay and scaling as applicable. Keep timing observations separate from deterministic assertions.
