# Reversible Pilot v52

**All four engines agreed on 79 of 79 inputs.** The unchanged v51 policy used 61 median allocations per solve, down 94% from 1,013. It ran faster on 67 inputs than the freshly built v51 control and on 71 inputs than production RFS. All SAT witnesses passed verification against their original CNFs.

The biggest cost is reserved memory. Median peak heap rose from 86,531 to 188,337 bytes. The board reserves fresh IDs, derived clauses, a full witness and undo storage. Pilot reserves selector and graph buffers even on instances settled by root propagation. Reducing those reservations for policies that never request the corresponding operations is worth testing next.

## Paired comparison

The [v51 control](reversible-v52-control.csv) uses parent `d9c2d7e`. The [v52 results](reversible-v52.csv) use the same input generator and benchmark policy. Each row summarizes 27 measured solves per engine. The two builds produced identical verdicts, RFS ticks, decision counts, propagation counts, backtracks and recorded visit counts. Timing includes setup and varies with system load. The median of the 79 paired Pilot time ratios was 0.612.

| Engine | Sum of median times | Median allocations | Median peak bytes |
|---|---:|---:|---:|
| v51 Pilot control | 65.99 ms | 1,013 | 86,531 |
| v52 Pilot | 56.19 ms | 61 | 188,337 |
| v52 plain reversible DFS | 84.97 ms | 17 | 75,274 |
| v52 BVE and DFS | 98.76 ms | 17 | 70,634 |
| Production RFS in the v52 run | 84.50 ms | 4,303 | 176,670 |

The aggregate Pilot time fell 14.8%. Random 3-SAT improved from 20.46 to 13.76 ms and planted 3-SAT from 18.12 to 13.07 ms. Chains combined rose from 0.19 to 0.51 ms. Pigeonhole cases rose from 27.22 to 28.85 ms and still used 1,085 median allocations. PHP-7 alone took 25.59 ms against 23.65 ms for v51 Pilot and 0.138 ms for production RFS. Keep the production default. This comparison isolates the implementation changes under the old policy. It does not estimate the benefit of a new branching strategy.

## Scale transfer

The [sweep policy](transfer-v52.pilot) runs binary normalization, probes an AND definition on a frequent pair with local failed-literal testing, then tries the binary solver before DFS. All 18 inputs reached one speculative extension variable. The three groups use seeds 101 through 106, five clauses per variable for planted inputs and 4.25 for random inputs. The split tests the harness without tuning on held-out answers.

| Split | Family | SAT | UNSAT | Total fuel | Sum of median times |
|---|---|---:|---:|---:|---:|
| [Train](transfer-v52-train.jsonl) | planted3, 80 | 6 | 0 | 18,733 | 3.212 ms |
| [Held out](transfer-v52-held.jsonl) | planted3, 96 | 6 | 0 | 121,144 | 55.120 ms |
| Held out | random3, 64 | 5 | 1 | 20,769 | 4.319 ms |

All 18 verdicts agreed with RFS. The increase in planted search cost merits a larger sample before drawing conclusions about scale.

## Correctness checks

- Both Coq 8.16.1 and 8.20.1 passed a clean build with zero warnings. All 11 new assumption checks reported a closed global context. The source gate found no proof escapes.
- The extracted Coq 8.20.1 oracle and Rust agreed on 12,288 new forward and inverse transitions and 12,288 policy comparisons over 2,048 seeded formulas. For substitution and both gates, the check covers every residual model and its lifted witness. For compact, SCC, equality branching and bounded probing, the check compares verdicts with extracted DFS and verifies Rust witnesses. Rust snapshot tests independently check rollback. See the [proof notes](../spec/reversible/README.md).
- The earlier suite passed on 8,970 formulas, including 478,510 search transitions, 29,083 eliminations and their inverses, 13,676 rejections and 2,089 failed literals.
- All 365 regular Rust tests passed. The two extraction tests ran separately and passed. The allocation test covers gate creation, mixed elimination, search, projection and undo after setup. Clippy reported the same 573 source diagnostics as the parent when grouped by file and message.
- CLI checks exercised directories and manifests, CSV and JSON Lines, a bounded probe, a committed BVA macro, a rejected extension with zero capacity and a timeout inside DFS. The timeout retained the decisions already made.

## Using the reversible policy commands

A bare `subst 1 -2` restricts variable 1 to the negation of variable 2. A model of that restriction lifts to the input. A negative answer triggers a fresh search on the restored input, as it does for explicit assumptions. Use `eqsplit 1 2 recurse leaf` to explore both signs with a macro named `leaf`. Each branch restores assignments, derived clauses, fresh variable IDs, status registers and the mixed BVE/substitution lift stack before its sibling runs.

- `compact` and `compact plain` remove duplicate binaries and infer complementary units. `scc` and `scc equiv` collapse signed equivalences. `scc solve` also decides a binary residual using Tarjan component order. On a wider residual it continues after equivalence processing.
- `pass t0` or `normalize` repeats compact to stability, applies SCC reduction and repeats until stable. The individual forms include `normalize compact` and `normalize scc solve`.
- `ext-def a b` defines an AND gate. `ext-xor a b` defines XOR. Read the fresh DIMACS ID in `last_ext`. The default slab holds the larger of 64 and half the original variable count, rounded down. Both gates preflight space. Use `try ... else ...` to handle a rejected target.
- `@top-pair` chooses the most frequent signed pair in binary and ternary rows among the first 4,096 active clauses. Ties use ascending internal literal order. The selector leaves the board unchanged.
- `probe budget=K { ... }` spends at most the smaller of K and the remaining parent budget. Omitting K inherits the parent budget. Outcomes 0, 1, 2 and 3 mean normal exit, conflict, exhausted fuel and rejected target. Read `probe.outcome`, `probe.fuel`, `probe.dvars`, `probe.dclauses` and `probe.dlits`, or use the corresponding `last_probe_*` names. Deltas subtract the final active counts inside the probe from the starting counts. Negative deltas mean growth. Persistent writes remain prohibited inside probes. As in v51, local integers and scratch can carry observations out.

For example, when clauses 0 and 1 are `(1 ∨ 3)` and `(2 ∨ 3)`, this macro replaces them with `(last_ext ∨ 3)` and an AND definition. The second deletion uses index 0 because hiding the first clause swaps in the second. Both deletions require RUP checks.

```text
macro factor_pair = ext-def 1 2 ; add-clause --rup last_ext 3 ; del-clause --rup 0 ; del-clause --rup 0
probe budget=200 { factor_pair } ;
if probe.outcome == 0 then factor_pair ;
solve-leaf
```

### Sweep accounting

The evaluator charges one unit per statement, loop iteration and DFS iteration. Normalization additionally charges the active clause count per round and pair selection charges the size of its scan. Individual primitives run atomically with respect to this budget. Fuel is a deterministic policy counter, distinct from elapsed time and production RFS ticks. Existing interpreter limits still apply.

The suite can be a directory of `.cnf` files sorted by path or a manifest of paths relative to the manifest, one per line. Blank lines and lines starting with `#` are skipped. The evaluator compiles once and measures three fresh sessions per input. It checks that status, fuel, decisions and peaks agree. Time and allocation count are separate medians across the three runs. `ext_vars_used` and `peak_slots` are high-water counts of fresh variables and derived clause headers, including speculative work. Timing varies across runs.

Every reported SAT witness is lifted, projected and verified on the original formula. An untimed single-worker RFS solve checks each completed verdict. A mismatch stops the evaluator. The agreement flag covers completed answers only and is false if none completed. Inspect `solved` alongside it. `TIMEOUT` and `REJECTED` do not assert a verdict. Use `--json` for JSON Lines or omit it for CSV.

## Reproduction

Build both examples with Rust 1.88.0 and the repository release profile. Run the benchmark three times per version, pinning each run to CPU 2. Alternate which version runs first. Generate the v51 control from the unmodified parent. The regular benchmark has one warmup and nine measured rounds per engine per input.

```sh
cargo test
cargo clippy --all-targets
make -C spec/reversible clean check
make -C spec/reversible correspondence
cargo build --release --example reversible_bench --example eval-policy
for run in 1 2 3; do
  taskset -c 2 target/release/examples/reversible_bench > "target/v52-$run.csv"
done
python3 scripts/summarize_reversible.py target/v52-{1,2,3}.csv
target/release/examples/reversible_bench target/transfer52
for split in train held; do
  taskset -c 2 target/release/examples/eval-policy \
    --policy benchmarks/transfer-v52.pilot --suite "target/transfer52/$split" \
    --fuel-cap 10000000 --ext-cap 64 --json
done
```
