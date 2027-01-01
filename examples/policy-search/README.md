# Seeded Pilot policy search

From the repository root, run the included experiment and its two BVE controls.

```sh
cargo run --release --example policy-search -- --spec examples/policy-search/smoke.spec --out target/v54-smoke
cargo run --release --example policy-search -- --spec examples/policy-search/smoke.spec --out target/no-bve --forbid-ops bve
cargo run --release --example policy-search -- --spec examples/policy-search/smoke.spec --out target/with-bve --require-ops bve --min-op-fires bve:1
```

Use one `key = value` per line. A hash starts a comment. Any key can be overridden on the command line with `--key value` (hyphens and underscores both work). Use a fresh output directory per experiment.

## Inputs

- `train` and `held_out` are required. Separate multiple sources with a semicolon. Each source can be a directory of CNFs, one CNF, a manifest with one path per line relative to the manifest, or a generator. Other paths are relative to the working directory. File families use the stem before the first dash or underscore.
- `random3:24:100:1..8`, `planted3:32:160:4,7,9` and `php:3..5` accept an optional `generator:` prefix. Ranges include both endpoints. A single seed denotes one instance. Planted formulas admit the all-true assignment.
- `engine` defaults to `reversible`. The `regular` engine runs in solo mode with explicit leaves. `fuel_cap` defaults to 1000000 per instance. `live_slots` defaults to 262144. `der_cap` and `ext_cap` set reversible derived headers and fresh variable capacity independently. Omitting either preserves the session default.
- `trials` defaults to 16. `seed` and `threads` default to 1. Optional `policies` lists comma-separated Pilot files to evaluate first, one per trial. Remaining trials sample selectors, depth, probe budgets, thresholds, elimination and failed-literal tactics. Use one line per macro definition followed by the entry sequence.
- Production RFS solves each distinct DIMACS input once before search. Candidate SAT models must satisfy the original CNF. Every decisive answer must agree with the cache. Held-out data only affects reporting.

## Scoring

- `objectives = fuel, decisions:2, solved:-1000` minimizes the weighted sum in `mode = scalar`. Negative weights favor larger values. The best `top_k` (default 3) survive. In `mode = pareto`, each weighted coordinate is minimized independently. Equal vectors stay in the archive.
- Metrics are `fuel`, `decisions`, `us`, `peak_slots`, `ext_vars_used`, `used_live_slots`, `allocs`, `solved`, `timeout_count` and `fires.OP`. The operation name `bve` means Pilot's `resolve`. A caught target miss does not count as a fire. Operations completed within a probe do count. Times include the solve and witness checking and can vary across runs. The CLI counts successful allocations and reallocations on each worker separately. Concurrent trials do not contribute to one another’s `allocs` or `max_allocs` checks. Library callers should install `harness::CountingAllocator` when measuring allocations.
- Reversible peak slots count retained derived headers. Regular peak slots count interpreter reservations. Used live slots report the high-water mark of deterministic held slots at statement boundaries. The three space metrics in trial totals are maxima. Other totals are sums. Aggregation for objectives operates on individual instance measurements.
- `aggregate` accepts `sum` (default), `median`, `per_family_mean` (equal weight per family) or `geomean_ratio:rfs`, `geomean_ratio:dfs`, or `geomean_ratio:path.pilot`. Ratios use (candidate + 1) / (baseline + 1) to handle zeros.
- `forbid_ops` and `require_ops` are comma-separated lists checked across compiled statement nodes, including untaken arms. `max_ast_nodes` bounds the number of those nodes. `allow_introspect` accepts true, false, or a list such as `probe.*,free_ext`.
- `max_fuel`, `max_peak_slots`, `max_ext_vars` and `max_allocs` are per-instance upper bounds. `require_solved_all` defaults to true. `min_op_fires = bve:1,probe:2` checks totals over training instances. A failed constraint excludes the trial.

## Reading results

`spec.txt` records effective settings. `baseline.csv` includes both splits. `trials.jsonl` includes rejected trials and reasons. `pareto.csv` identifies finalist files and weighted scores. For telemetry users, `ablation.md` and `ablation.json` compare the original with zero and one substituted for telemetry and with direct telemetry guards forced true and false. The delta is the best control's weighted sum minus the original's on held-out instances. Verification requires a positive delta and complete solves for all five runs. A zero delta and false flag also identify policies without telemetry, which have empty control lists.
