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
- `random3:24:100:1..8`, `planted3:32:160:4,7,9`, `php:3..5` and `fphp:4..5` (functional pigeonhole with pairwise pigeon exclusions so `@tightest-eo` / `choicesplit` can fire) accept an optional `generator:` prefix. Ranges include both endpoints. A single seed or comma-separated list denotes specific instances. Planted formulas admit the all-true assignment.
- `engine` defaults to `reversible`. The `regular` engine runs in solo mode with explicit leaves. `fuel_cap` defaults to 1000000 per instance. `live_slots` defaults to 262144. `der_cap` and `ext_cap` set reversible derived headers and fresh variable capacity independently. Omitting either preserves the session default.
- `trials` defaults to 16. `seed` and `threads` default to 1. Optional `policies` lists comma-separated Pilot files to evaluate first, one per trial. Remaining trials sample selectors, depth, probe budgets, thresholds, elimination and failed-literal tactics. Use one line per macro definition followed by the entry sequence.
- Production RFS solves each distinct DIMACS input once before search. Candidate SAT models must satisfy the original CNF. Every decisive answer must agree with the cache. Held-out data only affects reporting.

## Parity suites

Both generators accept the optional `generator:` prefix and the same inclusive seed ranges or comma-separated seeds as `random3`.

- `xor3:16:20:1..3` draws 20 equations per seed on 16 variables. Each equation has three distinct variables and a random right-hand side. Four ternary clauses exclude assignments of the wrong parity. Use at least three variables and one equation.
- `tseitin:3x4:11..12` uses a torus with three rows and four columns. Both dimensions must be at least two. Each vertex has four incident edges and eight clauses. A dimension of two uses distinct parallel edges. Odd seeds give odd total charge (UNSAT) and even seeds give even total charge (SAT).

## Search and branch activity

Run the mixed random, functional pigeonhole and parity experiment with

```sh
cargo run --release --example policy-search -- --spec examples/policy-search/alien.spec --out target/v56-alien
```

Reversible search defaults to `search = random` through 16 trials and `search = evolve` above 16. Small random runs preserve the v54 templates and seed sequence. Larger random runs draw independent programs with one to four actions, a depth and size cutoff, and either a fixed or guarded branching tail (`split`, `choicesplit @tightest-eo order=...`, or `eqsplit @top-pair`). Regular Pilot keeps its random generator and does not support evolution.

Evolution starts with up to `min(trials / 4, 16)` random programs. Each subsequent batch of eight trials draws parents uniformly from the preceding Pareto archive or scalar top-K pool. One or two edits nudge or resample cutoffs, actions, probe bodies/budgets, selectors, guards or branching tails, or cross over actions or tails from another parent. A probe travels with its guard, and probe fuel thresholds stay strictly below the probe's budget. Arena and formula thresholds stay within the configured `der_cap`, `ext_cap` and training suite bounds, and leaf cutoffs stay below the largest training variable count so recursive branching is exercised. Generated probes exclude `noop` and node-only exits (`solve-2sat`, `solve-horn`), and repeats exclude idempotent primitives. The mutator reserves equality tests for `depth` and `probe.outcome`. Generated programs are deduplicated by printed source, and Pareto archive ties on identical objective vectors keep the shorter source (breaking ties by earlier trial ID). Supplied files can win but only generated programs can be mutation parents. Without an eligible parent the search samples fresh programs. The log records the primary parent trial ID or `null`. Workers pull jobs dynamically within each batch and commit results in trial order. Use deterministic objectives for repeatable evolution because `us` depends on wall time.

Each action or branching guard contributes to its own true and false counts across the entire training split. Both engines exclude any `if` whose then arm contains only `solve-leaf`, including braced arms. These cutoffs still contribute to `fires.if`. Two trial metrics are available as objectives directly, independent of `aggregate`.

- `active_branches` counts sites taking both arms. Set `require_active_branch = true` to require at least one. An active structural guard also qualifies.
- `branch_balance_ppm` is the largest minority fraction at any site, rounded down in parts per million. It is zero if no site flips. Set `min_branch_balance` from 0 to 500000 to require a minimum fraction. Use a negative objective weight to reward higher activity or balance.

Both boolean filters default to false and both numerical thresholds default to zero. With `require_ablation_gain = true`, a telemetry user must solve every training instance along with controls that force direct telemetry guards true or false—and, when probes are present, `bare_true` and `bare_false` controls that strip probes completely so speculative probe costs cannot hide behind forced controls. Ablation comparisons evaluate only performance objectives (excluding `active_branches` and `branch_balance_ppm`). In scalar mode, the performance weighted sum must strictly improve on each control by at least `min_ablation_margin` times the absolute control score. In Pareto mode, the candidate must not be dominated by any control on performance objectives and must improve at least one performance objective by at least `min_ablation_margin` times that control coordinate. Policies without telemetry remain eligible. The held-out ablation report is separate.

When the strict archive is empty, evolution can mutate the best `top_k` generated policies that passed the other constraints and solved the training suite along with all forced/bare controls. The bootstrap pool ranks them by descending `train_ablation_gain`, breaking ties by earlier trial ID. A negative or zero gain can seed mutations. Only strict acceptances can enter `pareto.csv`. The next batch uses the strict archive as soon as it has a winner.

In `trials.jsonl`, `bootstrap_parent = true` identifies a mutation drawn from this fallback pool. A null `train_ablation_gain` means there was no complete comparison. To exercise the fallback with required probes, run

```sh
cargo run --release --example policy-search -- --spec examples/policy-search/alien.spec --require-ops probe --trials 128 --out target/v56-alien-probe
```

## Scoring

- `objectives = fuel, decisions:2, solved:-1000` minimizes the weighted sum in `mode = scalar`. Negative weights favor larger values. The best `top_k` (default 3) survive. In `mode = pareto`, each weighted coordinate is minimized independently, deduplicating equal vectors by shorter source.
- Metrics are `fuel`, `decisions`, `us`, `peak_slots`, `ext_vars_used`, `used_live_slots`, `allocs`, `solved`, `timeout_count` and `fires.OP`. Reversible Pilot bills fuel proportionally across statements, selectors, `fl-local` probe visits, `sym-break` verification, BVE resolution pairs, RUP checks, normalization, polynomial exits, and DFS steps. The operation name `bve` means Pilot's `resolve`. A caught target miss does not count as a fire. Operations completed within a probe do count. Times include the solve and witness checking and can vary across runs. The CLI counts successful allocations and reallocations on each worker separately. Concurrent trials do not contribute to one another’s `allocs` or `max_allocs` checks. Library callers should install `harness::CountingAllocator` when measuring allocations.
- Reversible peak slots count retained derived headers. Regular peak slots count interpreter reservations. Used live slots report the high-water mark of deterministic held slots at statement boundaries. The three space metrics in trial totals are maxima. Other per-instance metrics are summed in trial totals. Aggregation for objectives operates on individual instance measurements.
- `aggregate` accepts `sum` (default), `median`, `per_family_mean` (equal weight per family) or `geomean_ratio:rfs`, `geomean_ratio:dfs`, or `geomean_ratio:path.pilot`. Ratios use (candidate + 1) / (baseline + 1) to handle zeros.
- `forbid_ops` and `require_ops` are comma-separated lists checked across compiled statement nodes, including untaken arms. `max_ast_nodes` bounds the number of those nodes. `allow_introspect` accepts true, false, or a list such as `probe.*,free_ext`.
- `max_fuel`, `max_peak_slots`, `max_ext_vars` and `max_allocs` are per-instance upper bounds. `require_solved_all` defaults to true. `min_op_fires = bve:1,probe:2` checks totals over training instances. A failed constraint excludes the trial.

## Reading results

`spec.txt` records effective settings. `baseline.csv` includes both splits. `trials.jsonl` includes rejected trials and reasons. `pareto.csv` identifies finalist files and weighted scores. For telemetry users, `ablation.md` and `ablation.json` compare the original with `zero`, `constant`, `force_true`, `force_false`, and (when probes are present) probe-stripped `bare_true` and `bare_false`. Verification requires complete solves for all runs and non-dominated performance improvement over every control. A zero delta and false flag also identify policies without telemetry, which have empty control lists.
