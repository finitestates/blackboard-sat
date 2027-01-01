# Reversible Pilot and indexed derived clauses

**Reversible Pilot beat production RFS on 71 of 79 inputs and plain DFS on 15.** Its sum of median times was the lowest of the four engines. Six planted cases explain that result. On those six, Pilot saved 20.14 ms against DFS. Across the other 73, it cost an extra 9.52 ms. Plain DFS won the typical head-to-head comparison by 2.18×.

Keep RFS as the default. PHP-7 took RFS 0.176 ms and Pilot 27.86 ms. Pilot still made 12,044 decisions, slightly more than the 11,831 for DFS. Improving the branching policy or recognizing the structure matters more here than cutting the cost of individual propagations.

## Results

All four engines agreed on 52 SAT and 27 UNSAT inputs. Every SAT model was checked on the original formula, including after BVE lifting. Verdicts and RFS fuel counts matched the [v50 CSV](reversible-v50.csv). The [v51 CSV](reversible-v51.csv) has one row per formula. Time and heap ratios are medians of paired ratios against production. The time sum adds one median per formula.

| Engine | Faster than RFS | Sum of times | Time / RFS | Peak heap / RFS | Median allocations |
|---|---:|---:|---:|---:|---:|
| Production RFS | — | 87.15 ms | 1.000 | 1.000 | 4,303 |
| Indexed DFS | 69 | 77.58 ms | 0.166 | 0.137 | 11 |
| BVE + DFS | 62 | 89.52 ms | 0.209 | 0.302 | 16 |
| Reversible Pilot | 71 | 66.96 ms | 0.259 | 0.446 | 1,013 |

The following rows give median microseconds per input. Each PHP and chain row is a single input. The final two columns give median decision counts.

| Family | Size | RFS µs | DFS µs | BVE + DFS µs | Pilot µs | DFS decisions | Pilot decisions |
|---|---:|---:|---:|---:|---:|---:|---:|
| PHP, holes | 3 | 14.75 | 4.89 | 10.39 | 20.41 | 5 | 0 |
| PHP, holes | 4 | 25.92 | 27.96 | 38.70 | 61.75 | 30 | 16 |
| PHP, holes | 5 | 47.67 | 199.31 | 242.31 | 286.68 | 195 | 181 |
| PHP, holes | 6 | 115.37 | 2,648.11 | 2,998.61 | 2,974.25 | 1,341 | 1,360 |
| PHP, holes | 7 | 176.22 | 25,191.72 | 34,198.65 | 27,855.41 | 11,831 | 12,044 |
| Planted 3-SAT, variables | 96 | 1,838.26 | 5,789.61 | 5,541.17 | 1,143.97 | 614.5 | 89 |
| Chain SAT, variables | 512 | 92.68 | 25.64 | 177.88 | 26.68 | 0 | 0 |
| Chain UNSAT, variables | 512 | 62.44 | 24.07 | 164.62 | 24.67 | 0 | 0 |
| Chain SAT, variables | 1,024 | 235.46 | 47.21 | 442.14 | 61.06 | 0 | 0 |
| Chain UNSAT, variables | 1,024 | 184.83 | 46.51 | 363.12 | 56.48 | 0 | 0 |

On planted 96, Pilot beat production on four seeds. The two remaining seeds took 2.39 and 5.76 ms. Their cost put the six-case total just above RFS despite the lower median. The chains finish during initial propagation in Pilot. The benchmark PHP generator requires each pigeon to occupy **at least** one hole. The separate PHP-7 unit test adds within-pigeon exclusions to exercise guaranteed exactly-one groups. Those extra clauses are absent from the benchmark.

## What the derived index changed

BVE + DFS retained exactly the v50 decision, propagation and backtrack counts on all 79 inputs. Summed literal inspections dropped from 5,641,768 to 2,136,430 (62.1%). The median speedup against archived v50 was **0.93×**, a 7.0% increase in elapsed time. Only 15 inputs got faster. PHP-5 improved 1.38×. The 1,024-variable SAT chain fell to 0.60×. These times include index construction, BVE and undo. The counters cover the search phase only.

The index trades extra storage and link updates for less scanning. Median paired BVE peak heap grew 5.9% and allocation calls rose from 13 to 16. The board itself still requires no new allocations during elimination, search, lifting or rollback. Pilot has separate allocations for its interpreter, expression caches, selectors, memory and branch stack.

### Same-host control

To check for host drift, I rebuilt v50 at `c424926` and alternated its runner with v51 on CPU 2. The [paired medians](reversible-v51-control.csv) show a **4.8% increase in typical BVE time**. The sum of BVE times fell from 96.98 to 81.39 ms, with speedups of 1.34×, 1.36× and 1.24× on PHP-5 through PHP-7. BVE won 28 of the 79 comparisons. In the same control, median paired RFS time rose 4.2% and plain DFS time fell 1.3%. The index reduces literal inspections reliably. These runs give mixed evidence for a wall-time benefit.

The control uses the same commands below in separate builds. I ran v50 then v51, reversed their order, then ran v50 then v51 again. I summarized each version separately and joined the three common timing columns by family, variable count and ID. The main table above uses only the initial three v51 runs. No control samples enter its medians.

## Policy and measurement

The [benchmark runner](../examples/reversible_bench/main.rs) compiles this policy once per input outside the solve timer.

```text
if depth == 0 then {
    try sym-break mode=compact auto else noop ;
    try fl-local cands hops=1 limit=4 @top-var else noop
} ;
if depth >= 2 or n <= 22 then solve-leaf else {
    try choicesplit @tightest-eo else split @top-jw
}
```

The policy spends at most two levels on explicit partitions and uses in-place DFS for leaf search. The timer includes model and board allocation, policy execution and restoration. Pilot verifies a lifted witness before returning. The common harness checks all witnesses again outside timing. BVE uses the same ascending single pass and budgets as [v50](reversible-v50.md). Peak heap is the allocator high-water mark above live bytes at solve entry. Stack bytes are excluded.

For reversible engines, decisions start partitions, propagations assign units and backtracks try siblings. Clause visits count unit seeding, occurrence entries and DFS selection. Pilot includes probe and leaf propagation. Discovery scans, polynomial solvers, symmetry checks and BVE planning are outside those counters.

**RFS counters have narrower meanings.** Production exposes split counts, root plus descendant unit removals, and bit-leaf clause checks. These populate the decision, propagation and clause-visit columns respectively. The backtrack column estimates later child entries as nodes minus the root and one first child for each split or component decomposition, floored at zero. A zero clause count can mean no bit-leaf checks. Whole-solver clause visits and literal inspections are unavailable from production. Use RFS ticks for comparisons within RFS and elapsed time across engines.

## Reproduction

Rust 1.88.0, Linux x86-64, AMD EPYC 9V74 virtual CPU. Each run rotates the four engines, drops one warmup and keeps nine rounds per input. The pooled medians use 27 samples per engine and input, or 8,532 timed solves. Use an idle workspace and an available CPU.

```sh
cargo build --release --example reversible_bench
for run in 1 2 3; do
    taskset -c 2 target/release/examples/reversible_bench > "target/v51-$run.csv" || exit 1
done
python3 scripts/summarize_reversible.py target/v51-{1,2,3}.csv > target/medians.csv
```

The [summarizer](../scripts/summarize_reversible.py) checks complete rounds, verdict consistency and deterministic counters. Solver agreement is differential evidence. For exhaustive small-input checks and extracted Coq traces, see [the proof suite](../spec/reversible/README.md#reversible-pilot-correspondence).
