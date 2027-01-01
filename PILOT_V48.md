# Pilot v48 · Fuel accounting migration

[exp/v47](https://github.com/finitestates/blackboard-sat/tree/exp/v47) ends at [f3da9a5](https://github.com/finitestates/blackboard-sat/commit/f3da9a51327ba0064e5d0fad3fbd943e39ae3d05). Use that build for old checkpoints and historical measurements. [exp/v48](https://github.com/finitestates/blackboard-sat/tree/exp/v48) uses `fuel-v2` unconditionally. Re-run each side of an experiment with the same accounting version before comparing costs.

## What changed

The integer evaluator returns its work to its caller on every exit. An integer declaration posts that work once under `integer`. A memory assignment posts the index, value and any completed write under `set`. A numeric guard posts both operands, including a partial operand, under `arithmetic`. The stop handler only receives an interruption flag. It cannot post a second work delta.

A hook continues to collect work in the return’s own counter. Search charges that counter once under `after` before propagating a failure. A failed hook discards its writes. The execution allowances, logical call charge, atomic cutoff checks and solver operations retain their previous rules.

The four cases in [the original script](tests/v46/interrupted) use five compute units. The [v46 golden output](tests/v46/interrupted.json) is unchanged. The [migration comparison](tests/v46/compare.py) applies explicit deltas to the expected records and checks the resulting logical output, including operation and depth profiles.

| Interrupted expression | v1 ticks | v2 ticks | Work recorded in v2 |
| --- | ---: | ---: | --- |
| Integer declaration with a reduction | 12 | 6 | Two visits, two calls and two additions |
| Register assignment with the same reduction | 12 | 6 | Same work. The write is never reached |
| Six function calls in a numeric guard | 0 | 15 | Five numeric operator dispatches, five admitted calls and five function-body additions |
| Reduction in a guard | 7 | 7 | Three visits, two calls and two additions. Attribution moves to the guard |

The numeric evaluator charges a binary operator when entering its node, before evaluating its operands. The sixth call is refused. The comparison itself earns no tick because both operands must finish first. In the reduction guard, the third visit uses the final compute unit, so the third call is refused.

At a combined limit of seven, the first two cases now stop for compute fuel. The third stops for total cost. The fourth still stops for compute fuel. Increasing the wrong allowance will not clear a stop. Check `stop_reason`, then increase the corresponding limit.

## Checkpoints and replay

Every save starts with `Pilot-v48-fuel-v2`, followed by the hook allowance, live slot limit and the layout marker. Both default and custom saves use this layout. The reader rejects the [old default checkpoint](tests/v46/legacy.cp) and the [v47 custom checkpoint](tests/v48/v47.cp) before reconstructing policy state. The custom fixture was generated with the v47 binary from the script in `tests/v46/policy`, preceded by `set-hook-fuel 120000` and `set-live-slots 30000`. Changing a header cannot reconstruct missed or duplicated work.

| Replay case | Logical ticks | Replay ticks | Physical ticks |
| --- | ---: | ---: | ---: |
| Table sum under a 50-tick cap, v47 | 2079 | 104 | 2183 |
| Same table sum, v48 | 2079 | 52 | 2131 |
| v48 interrupted assignment, memory and disk | 85 | 6 | 91 |

The table scan spends two ticks per element. At 50 ticks the next visit is still admitted. At 52 the next check stops the scan. The resumed cost includes those 52 ticks as physical replay overhead. The logical total matches uninterrupted execution.

## Reproduce

Run the following commands from the repository root. The standard Rust tests invoke the migration comparison and the v48 interruption suite. The Python commands also allow running them directly against a chosen binary.

```sh
cargo check --all-targets
cargo test --no-run
cargo test
cargo test --release
cargo build --release --bin blackboard_sat
python3 scripts/work_guard.py target/release/blackboard_sat
python3 scripts/test_eval_collection.py --binary target/release/blackboard_sat
python3 scripts/audit_cli.py --trials 100
git diff --check
python3 tests/v46/compare.py target/release/blackboard_sat
python3 tests/v48/verify.py target/release/blackboard_sat
```

[Boundary tests](tests/v46/billing_boundaries.py) cover four statements at ten cutoffs. [Ownership tests](tests/v48/verify.py) cover array growth, interrupted indexing and assignment, both sides of a guard, while loops, probes, tail calls and nested reductions. They compare uninterrupted, memory-resumed and disk-resumed profiles after changing the session definition. The [v47 storage analysis](PILOT_V47.md#live-space-and-measurement) still applies.

## Verification results

All nine release commands passed on x86_64 Linux with Rust 1.91.1. The compiler emitted no Rust warnings.

| Check | Result |
| --- | --- |
| All-target check, test compilation, optimized binary and whitespace | Passed |
| Debug and release suites | 327 tests passed in each profile, plus a second execution of the small-stack test in its child process |
| Work guard | Corrected interruption costs and replay conservation passed |
| Python collection suite | 103 tests passed in each profile |
| CLI audit | 100 trials, zero failed checks |
| Additional differential run | 1000 seeded expressions agreed with v47 after removing timing and accounting labels |
| Storage admission | All nine measured boundaries matched v47 |
| Extracted oracle | 4000 traces and 51951 operations, zero model-set mismatches |

Coq 8.20.1 checked an isolated copy of the unchanged specification. It warned about deprecated `map_length` notation and the default extraction directory. OCaml 5.3.0 compiled the extracted oracle. No proof or solver algorithm changed.
