# Work accounting in v42

Use `work-v12-a` for new runs. Recompute policy budgets and thresholds before comparing runs. The [previous guide](WORK_V11.md) documents the archived schedule.

## Reading a vector

All counters add across operations. The tables give cost per event. Bytes accumulate across operation boundaries and only whole units are billed. For example, two 32-byte copies together cost one MemCost unit. Keep the carry when resuming a checkpoint.

| JSON counters | MemCost | Uniform | BusTraffic |
|---|---:|---:|---:|
| `wops`, `lit_r`, `t_pop` | 1 | 1 | 1 |
| `bin_e`, `t_push` | 1 | 1 | 2 |
| `cl_s`, `lit_w`, `scc_v`, `scc_e` | 2 | 1 | 2 |
| `watch_v`, `map_p` | 4 | 1 | 2 |
| `cl_j` | 8 | 1 | 4 |
| `bytes` | 1 per 64 B | 1 per 64 B | 1 per 8 B |

A header check through `MeteredFormula::clause_len` costs one word operation. When filtering a stream, charge a scan only for a body that is opened. A scan of 100 headers that consumes three binary clauses costs 100 + 3 × 2 + 6 = 112 before doing any other work. Use `scan_clause` for a streamed body and `clause_jump` for indexed retrieval. Both charge literal reads as the iterator advances. A satisfied watch blocker costs 4. Following the watch into the clause adds 8 before literal reads.

A hash operation charges one probe and at least one word of key work. For a tree with n entries, let b be the bit length of n (zero for an empty tree). The logical depth is 1 + floor(b / 3). Charge that many probes plus 1 + b word operations. A heap-backed slice key adds one probe plus key length in words times the logical depth. These deterministic conventions avoid dependencies on the host allocator and tree layout. Sort billing is unchanged.

Existing bulk transformation estimates, graph counters and explicit copies remain part of the model. A probe counts a modeled associative access. It does not measure cache misses. An active reduction pass with zero work still fails loudly.

## Comparing macros with Rust

Use the same traversal and stopping condition on both sides. A loop that counts falsified clauses by scanning every literal can cost more than a Rust loop that stops at the first true literal in each clause. Both return the same count.

- Count executed arithmetic, comparisons, loop iterations, indexed accesses, vector initialization and writes. Scalar moves, identifier lengths, macro expansion and expression parsing add no semantic work. Fuel limits still apply. The policy profile reports `control_fuel_used` and `compute_fuel_used` separately.
- In a numeric range loop, `clause_lit(i,0)` opens a scan when the clause index is the loop variable directly. Consecutive positions on that row reuse the opening. Reading a skipped position or indexing through an expression or scalar alias counts as a jump. Loop boundaries and residual changes clear the cursor. This conservative source-level rule does not infer arbitrary index equivalences.
- Run `cargo test --test native_equivalence -- --nocapture`. Seven Pilot routines compare their results or array checksums, access counts and MemCost with separately metered Rust loops on 64, 512 and 2,000 clauses. The allowed Pilot/Rust interval is 0.80–1.25. A composed fixpoint also checks the verdict and full vector against the native Tier 0 pass on three inputs.
- These comparisons check deterministic operation counts. Predicting elapsed time across machines, data structures or different cache footprints remains approximate.

## Migration

- Replace `last_child_work_clause_visits` with `last_child_work_clause_scans` and `last_child_work_clause_jumps`. Their sum counts body accesses. Old counts also included length checks. Use `last_child_work_map_probes` for associative work.
- Checkpoints require the exact `Pilot-v42-work-v12-a` header. The original work-v12 journals remain readable with the same weights. Resume older checkpoints using their original binary.
- Observatory keeps the journal envelope. The analyzer validates the declared counter set and applies the old `cl_v` prices to work-v11, work-v11-a and work-v11-b. Historical vectors lack the locality information needed for conversion.

## Reproduce

```sh
cargo test
cargo build --release
python3 scripts/check_meter.py
python3 scripts/test_eval_collection.py --binary target/release/blackboard_sat
python3 scripts/work_guard.py target/release/blackboard_sat --calibrate
coqc spec/BlackboardSpec.v
```

The guard checks exact cutoff boundaries. Calibration reports median cost per millisecond over three samples. Selectors use selector time on random ternaries. Passes use wall time on the same data with every tenth clause shortened to a binary so failed-literal probing builds watch lists. The guard checks that watches, indexed reads and map lookups actually occur. The all-false model comparison checks equal results and compares a full traversal with a short-circuiting traversal. Timing is diagnostic and never gates CI.
