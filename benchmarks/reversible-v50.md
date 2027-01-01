# Unified reversible search against production RFS

Indexed DFS beat production RFS on 69 of 79 inputs. BVE followed by DFS beat RFS on 62. **Keep RFS as the default.** The largest pigeonhole instance took 0.174 ms in production, 18.2 ms with DFS and 32.9 ms with BVE followed by DFS. DFS made 11,831 decisions there. Indexing reduces propagation work but does little to limit that search tree.

All engines agreed on 52 SAT and 27 UNSAT cases. Every returned model passed the original input checker, including after lifting. All verdicts and RFS work counts matched [v49](reversible-v49.csv).

## Results

Each ratio is the median of 79 paired ratios from the [v50 CSV](reversible-v50.csv). The first three compare each engine with its own v49 measurements. Lower is better. The sum adds one median per input. Production also ran faster on this occasion, so small cross-run timing differences should be interpreted cautiously.

| Engine | Time vs v49 | Peak heap vs v49 | Allocations vs v49 | Sum of times | Time vs RFS | Peak heap vs RFS | Allocations vs RFS |
|---|---:|---:|---:|---:|---:|---:|---:|
| RFS | 88.1% | 100% | 100% | 77.1 ms | 100% | 100% | 100% |
| DFS | 40.9% | 85.6% | 4.81% | 65.6 ms | 17.0% | 13.46% | 0.232% |
| BVE + DFS | 33.1% | 72.3% | 3.17% | 84.3 ms | 21.2% | 28.55% | 0.302% |

BVE and DFS now share a literal slab and undo trail. The BVE path used less peak heap and fewer allocations than v49 on every input. Its median shares of RFS fell from 39.2% to 28.55% for peak heap and from 9.8% to 0.302% for allocation calls. DFS used 10 allocation calls and BVE + DFS used 13 on each input, including setup.

## Forced chains

Each row has one propagation per variable and zero decisions. Doubling the chain from 512 to 1,024 variables roughly doubled both the visit count and the measured DFS time. BVE also uses the original occurrence buckets to find parents, though attempting all variables remains more expensive here than running DFS alone.

| Chain | Variables | v49 DFS µs | v50 DFS µs | DFS speedup | DFS clause visits | v50 BVE + DFS µs | RFS µs |
|---|---:|---:|---:|---:|---:|---:|---:|
| SAT | 512 | 348.13 | 24.06 | 14.47× | 1,535 | 122.45 | 93.06 |
| UNSAT | 512 | 366.88 | 23.68 | 15.50× | 1,537 | 104.59 | 86.64 |
| SAT | 1,024 | 1,763.67 | 49.42 | 35.68× | 3,071 | 264.23 | 262.46 |
| UNSAT | 1,024 | 1,682.08 | 45.74 | 36.78× | 3,073 | 229.29 | 196.89 |

## What the counters measure

The [runner](../examples/reversible_bench/main.rs) times board construction, model allocation, search and rollback. BVE also includes a single ascending elimination pass, lifting on SAT and undo of every accepted step. The caps match v49. Header capacity is the non-unit clause count plus the variable count, literal capacity is the input literal count, and each variable has one frame. All SAT models are checked against the input outside the timer. The production path uses single-threaded RFS defaults.

The DFS and BVE counter columns describe **search only**. A decision starts a split, a backtrack tries its second side, and a propagation assigns a previously unset variable from a unit. Clause visits include initial checks, shortest-clause selection, original index entries (including inactive IDs) and active derived headers visited during propagation. Literal inspections count comparisons during propagation and reads of units and decision literals. RFS ticks retain their native fuel-v2 meaning.

The static index avoids scanning unrelated original clauses. Finding a false literal still takes a search within the affected slice. Derived headers are scanned, and hiding or restoring one can shift subsequent headers. The measurements include a change in unit scheduling and sparse iteration order, so runtime differences cannot be attributed to indexing alone.

## Reproduce

Use the same [79 deterministic inputs](../examples/reversible_bench/inputs.rs) and rotation as [v49](reversible-v49.md). Each process discards one warmup per engine and formula. The CSV pools nine timed rounds from each of three processes for 6,399 timed solves. The host used Rust 1.88.0 on Linux x86-64 with an AMD EPYC 9V74 virtual CPU. No other workspace build or test ran during measurement.

```sh
cargo build --release --example reversible_bench
for run in 1 2 3; do
    taskset -c 2 target/release/examples/reversible_bench > "target/v50-$run.csv" || exit 1
done
python3 scripts/summarize_reversible.py target/v50-{1,2,3}.csv > target/medians.csv
```

Peak heap measures the increase above live allocated bytes just before each solve. It excludes stack memory. Allocation counts include reallocations. The [summarizer](../scripts/summarize_reversible.py) checks round coverage, verdict consistency and deterministic work counts. Agreement on UNSAT here is differential evidence. For independent small-case truth tables and exact operation traces, see the [extracted oracle](../spec/reversible/README.md#compare-rust-with-extracted-coq).
