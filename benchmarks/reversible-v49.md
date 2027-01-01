# Reversible search against production RFS

**Keep RFS as the default.** On these 79 synthetic inputs, plain reversible DFS used less incremental peak heap every time and won 54 head-to-head timing comparisons. A few expensive searches reversed the aggregate result. Summing one median time per input gives 256.2 ms for DFS and 88.3 ms for production.

All three paths agreed on 52 SAT and 27 UNSAT verdicts. Every SAT model passed the original formula checker, including after lifting. The structured instances also matched their known verdicts. Solver agreement on random UNSAT inputs is differential evidence, not an independently checked UNSAT certificate.

## Results

Times and memory ratios below use the [per-input medians](reversible-v49.csv). For each ratio, divide first on the same formula, then take the median across formulas. A ratio below 1 favors the reversible path. The fastest column counts outright wins among all three engines.

| Engine | Fastest | Sum of medians | Time / RFS | Peak heap / RFS | Allocation calls / RFS |
|---|---:|---:|---:|---:|---:|
| Production RFS | 24 | 88.3 ms | 1.000 | 1.000 | 1.000 |
| Reversible DFS | 51 | 256.2 ms | 0.343 | 0.157 | 0.049 |
| BVE then DFS | 4 | 285.8 ms | 0.702 | 0.392 | 0.098 |

The table below reports median microseconds per formula within each group. Chain and pigeonhole rows each represent a single formula at that size.

| Family | Variables | SAT / total | RFS µs | DFS µs | BVE + DFS µs |
|---|---:|---:|---:|---:|---:|
| Random 3-SAT | 16 | 8 / 12 | 229.6 | 19.3 | 47.2 |
| Random 3-SAT | 32 | 6 / 12 | 1,248.5 | 134.9 | 241.3 |
| Random 3-SAT | 48 | 7 / 12 | 1,444.7 | 723.6 | 1,103.5 |
| Random 3-SAT | 64 | 9 / 12 | 2,046.7 | 2,582.7 | 2,495.7 |
| Planted 3-SAT | 32 | 6 / 6 | 862.2 | 76.8 | 197.5 |
| Planted 3-SAT | 64 | 6 / 6 | 1,419.0 | 1,276.2 | 1,324.3 |
| Planted 3-SAT | 96 | 6 / 6 | 1,804.8 | 28,686.1 | 24,963.4 |
| Chain | 32 | 1 / 1 | 6.6 | 3.2 | 12.0 |
| Conflicting chain | 32 | 0 / 1 | 6.0 | 3.2 | 12.2 |
| Chain | 128 | 1 / 1 | 13.1 | 25.7 | 121.9 |
| Conflicting chain | 128 | 0 / 1 | 11.9 | 25.6 | 122.0 |
| Chain | 512 | 1 / 1 | 131.2 | 348.1 | 1,974.6 |
| Conflicting chain | 512 | 0 / 1 | 150.3 | 366.9 | 2,313.2 |
| Chain | 1024 | 1 / 1 | 320.4 | 1,763.7 | 9,765.7 |
| Conflicting chain | 1024 | 0 / 1 | 266.9 | 1,682.1 | 9,136.1 |
| Pigeonhole | 12 | 0 / 1 | 13.5 | 4.6 | 9.5 |
| Pigeonhole | 20 | 0 / 1 | 21.2 | 31.4 | 41.4 |
| Pigeonhole | 30 | 0 / 1 | 56.6 | 483.1 | 464.5 |
| Pigeonhole | 42 | 0 / 1 | 128.6 | 4,311.6 | 4,096.3 |
| Pigeonhole | 56 | 0 / 1 | 146.2 | 43,886.7 | 43,048.9 |

## Interpretation

- Random 3-SAT favored DFS through 48 variables in these groups. At 64 variables RFS had the lowest median. The sample does not establish a universal switching threshold.
- The six planted 96-variable cases and the largest pigeonhole instance consumed about three quarters of aggregate DFS time. On eight pigeons and seven holes DFS took 43.9 ms against 0.146 ms for RFS. Lower memory use did not prevent a search blowup.
- The ascending BVE pass beat plain DFS on 13 inputs. Its median paired time was 1.99 times DFS and its peak heap was 2.49 times DFS. This includes building a separate board for the residual. It does not isolate the cost of the copy.
- For the next experiment, count clause and literal inspections separately from decisions. On a chain, DFS scans the active clauses on each assignment even without branching. That gives a controlled workload for testing propagation changes before changing branching or BVE policy.

## Reproduce

Run from the repository root with Rust and Python 3. The measured host used Rust 1.88.0 on Linux x86-64, an AMD EPYC 9V74 virtual CPU, and the repository release profile. The runs used one logical CPU with no other build or test running in the workspace. Remove the affinity prefix if CPU 2 is unavailable.

```sh
cargo build --release --example reversible_bench
for run in 1 2 3; do
    taskset -c 2 target/release/examples/reversible_bench > "target/run-$run.csv" || exit 1
done
python3 scripts/summarize_reversible.py target/run-{1,2,3}.csv > target/medians.csv
```

[The runner](../examples/reversible_bench/main.rs) rotates the three engines, discards one warmup per engine per input, and measures nine rounds per process. The CSV pools 27 measurements per engine and input across three processes, or 6,399 timed solves. The sum of per-input medians varied across processes from 85.8 to 100.2 ms for RFS, 243.2 to 269.9 ms for DFS, and 270.5 to 296.7 ms for BVE + DFS. Treat small timing differences cautiously.

- **Production** uses the default single-threaded reduce–factor–split path with the SAT rod disabled. The older scheduler used by the differential test is a different baseline.
- **DFS** includes model allocation, board construction, search and exact unwind. **BVE + DFS** also attempts each variable once in ascending order, skips rejected steps, constructs the residual board, lifts SAT models and undoes all accepted steps. The budgets are non-unit clause count plus variable count for derived headers, input literal count for literal slots, and one frame per variable.
- **Measurement** excludes input generation, parsing, verdict comparison, output and model verification. Peak heap is the increase above live bytes immediately before the solve, as measured by the repository's tracking allocator. It excludes thread stacks and is distinct from process RSS. Allocation calls include reallocations. The CSV records native RFS work ticks. DFS has no equivalent fuel meter, so no cross-engine tick ratio is reported.
- **Inputs** come from the [deterministic generator](../examples/reversible_bench/inputs.rs). Random formulas have 4.25 clauses per variable and three distinct variables per clause. Planted cases have five clauses per variable and flip the first sign in all-negative clauses to guarantee the all-true witness. Chains force the first variable true and propagate forward, optionally contradicting the final variable. Pigeonhole cases use one more pigeon than holes. The CSV ID is the random seed, hole count, or zero for chains.
