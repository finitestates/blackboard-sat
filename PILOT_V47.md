# Pilot v47 implementation and verification

## Reproduce the comparison

The input was the GitHub source archive for `finitestates/blackboard-sat` at `d4743bf80c1b3d24f21765378d248111665cafab` on `exp/46-c`. The v46 reference was built before source edits with Rust 1.91.1 on x86_64 Linux, using the repository release profile (optimization level 3, thin LTO, one codegen unit). Its binary SHA-256 was `6a5d7144a869c5bf96d6bf0c3228ccde2ce1407ec1a8f03e501954c621893979`. No kernel, proof, dependency or Cargo profile changes are required.

```sh
cargo build --release --bin blackboard_sat
python3 tests/v46/compare.py target/release/blackboard_sat
cargo test --test pilot_v47 -- --test-threads=1 --nocapture
cargo test --release --test pilot_v47 -- --test-threads=1 --nocapture
```

The fixture directory contains the CNFs, command files, JSON event sequences and a 467-byte v46 checkpoint. The comparison excludes elapsed timing fields and keeps model, verdict, completeness, expansion, policy profiles, per-category ticks, memory and replay fields. Each script starts a separate process. The resume case reads the new default-format save and then the archived save. The latter has SHA-256 `1227de610b81beb50e6cf16b584318e5fd5293d33ce5d666c62f0321e75d5210`.

| Fixture | v46 and v47 logical result | Solver | Selector | Total | Replay |
| --- | --- | ---: | ---: | ---: | ---: |
| SAT leaf, model verified | SAT, complete | 19 | 11 | 30 | 0 |
| Two returns, register and table both 6 | UNSAT, complete | 40 | 53 | 93 | 0 |
| Typed miss, one `not_horn` recovery | UNSAT, complete | 44 | 19 | 63 | 0 |
| Interrupted opening | CUTOFF, incomplete | 0 | 2 | 2 | 0 |
| Fresh-process resume | UNSAT, complete | 40 | 53 | 93 | 2 |
| Ordered child returns, register 21, log [4, 2] | UNSAT, complete | 40 | 72 | 112 | 0 |

The opening example in `scripts/pilot-recursion.pilot` returns 10000, 100000 and 333338333350000 in each context. The intrinsic cost test subtracts a constant-expression wrapper in each mode. Its recursive function with a sum at the base case adds 109 ticks per invocation in all three contexts. Two completed returns add 218. An independent seeded differential run of 1000 small arithmetic, ternary, function and selection expressions matched v46.

### Billing issue for review

The original interpreter bills some interrupted work twice. With the script in `tests/v46/interrupted` the partial reduction performs six ticks. Both `int` and `set` bill those six ticks at their own evaluation site and again in `array-reduction`. The reference totals for the four interrupted statements are 12, 12, 0 and 7. Removing the interruption charge changes the totals to 6, 6, 0 and 0 because a failed condition can exit before its local work is posted. This patch preserves the original sites and totals. A single-charge rule for these cases requires a decision about changing historical cutoff and replay costs. The regression fixture makes that decision visible.

## Execution and progress

The parser builds integer nodes in completion order. IDs index an immutable array. Condition and numeric guard nodes use a similar representation. Statement children address blocks in the same compiled unit. The normalization compiler checks the active expansion path, including unreachable branches, and rejects a static cycle. Dropping a unit does not recurse through child pointers.

Expression tasks explicitly retain pending arithmetic, choices, call arguments, table reads and fold visits. The local base hides caller parameters. A call immediately followed by a return reuses that return. A pending operation blocks reuse. Every runtime call passes the same compute gate. An inspection without a gate allows at most 262144 user calls per evaluation. Reductions require a gate, advance inclusive cursors and meter each visited element before filtering. A rank-one comparison asks for the next key only on ties. Larger ranks retain at most K complete score vectors in a heap. Later equal scores lose. New ranked forms pay the formula in the manual.

Statement tasks restore scopes, loop state, ownership and captures on unwind. Ordinary calls, tests and loop bodies consume enclosing instruction allowances. A repeat or while back edge consumes compute fuel even for an empty operation. For loops have finite cursors and every body contains an instruction. Hook loop visits additionally consume the existing hook charge. Static fixpoint rechecks schedule a body that consumes an instruction. Search recursion stays in the existing scheduler.

Hooks start from copy-on-write search memory, fresh scratch and frozen captures. Only a successful return publishes the memory. Search bills return work before propagating a hook failure. Sibling edges share the immutable captured call. The hook uses its own allowance so a search cutoff cannot commit the first part of a return. The combined budget is checked at the search boundary. Trace write details retain the first 512 entries and then a truncation marker.

## Limit inventory

| Owner | v46 | v47 and protected invariant |
| --- | --- | --- |
| Integer evaluator | 24 calls | Explicit continuations and locals, bounded by live slots and compute fuel |
| Statement parser and runner | 24 levels | Flat block IDs, explicit tasks, finite source scan and live slots |
| Integer parser | 32 levels | 1048576 source bytes per unit and 524288 compilation slots, including five slots of dispatch headroom |
| Conditions and numeric operands | 32 and 40 levels, 512 tokens | Iterative precedence and traversal, 262144 tokens per condition |
| Normalization | 24 levels, 4096 expanded operations | 262144 operations, 67108864 scan bytes, cycle check. A fixpoint prefix consumes nine bytes |
| Ranges and for loops | 65536 visits | Stream under execution and work limits. Empty descending ranges visit nothing |
| Functions, macros, captures | 8, 16, 16 | Source and storage checks, unique names and exact arity. Numeric macro argument tokens still have a 64-byte representation check |
| Tuple keys and rank | 8 keys, rank 16 | Positive representable rank, dynamically retained keys and candidates under the same slot pool |
| Hook helpers | No recursion, 65536 operations | Recursive helpers, shared per-return allowance, same default |
| REPL and batch | Dynamic input | 1048576 bytes per logical command, batch reads through a buffered reader |
| Block compiler and macro substitution | 1048576 substitution bytes | Same substitution bound checked before append. Statement compiler counts up to 268435456 scanned block bytes |
| Definition caches | Clear at 1024 entries | Also clear at 1048576 aggregate source-key bytes per cache. Blocks with visible locals bypass the statement cache |
| Registers and arrays | 32-byte register keys, 64 tables, 1048576 elements per array | Retained for key validation, table count and address bounds. Growth still consumes execution fuel and logical ticks |
| Diagnostic output | Trace row and text bounds | Existing 4096 trace rows, 512 detail bytes and 1024-node comparison prefix. Error stack shows the last 12 names with up to 128 characters each |
| Algorithm controls | Clause slices and symmetry chains 4096, cube covers 16 cubes and 12 variables, SCC windows 32 | Retained to bound verifier input, enumeration and history. Portfolio and parameter grids remain at 1024 trials |
| Search | 256 decisions by default, 1–4096 configurable, 1024 restarts | Unchanged scheduler and replay controls |
| Disk | 64 MiB, 65536 registers per bank, 4096 trail entries, 32 samples, 1000000 frontier entries | Retained validation, checksum and frame identity. Hook strings are checked against 8 MiB. Default saves use the old header. The versioned extension puts two positive integer fields before the existing layout marker |

## Live space and measurement

The configured slot ceiling is `min(live_slots, 262144)` per interpreter, independent of fuel. It is a fixed base for small formulas. It also bounds the tracked part on larger formulas. Slot admission uses logical counts rather than allocator measurements.

- At statement dispatch, sum suspended charges, pending tasks, integer declarations, scratch and table lengths rounded up separately in groups of 32 elements, path and search register counts, retained hook write entries and macro profile charges. Reserve six slots of dispatch headroom. A declaration costs one plus its name bytes rounded up in units of 128. A new macro invocation profile key uses the same rule.
- Suspended calls retain caller locals, name bytes rounded up in units of 64 and, for a parameter expansion, expanded source bytes rounded up in groups of four. A saved topic adds its binding payload rounded up in units of 256 bytes. A direct final call can reuse the pending return. Scheduling captures adds one slot per value while evaluating arguments.
- Expression admission adds the lengths of the task, local, intermediate value and fold stacks, plus all retained scores and heap candidates across nested folds. An insertion reserves its candidate before replacing the worst. Each expression owns its transient vectors and releases them on every exit. The public per-thread peak counter is diagnostic only.
- The limit leaves more than six times the measured slot requirement of the 10000-deep non-tail example. The default hook allowance is intentionally smaller than the work in the full example. The script raises it to 500000.

For original input size `F = 1 + n + m + L`, workers T and admitted policy data P, the native bound stays O(T·F). Shared code contributes O(P). The tracked worker stacks, formula views, tables and locals target O(F + P + S) for slot ceiling S. With fixed S this gives O(P + T·(F + P)) including the native solver. Fixed P reduces this to O(T·F). Caller-retained output and explicitly saved checkpoints are additional. A higher execution allowance alone cannot raise the slot ceiling.

**Coverage limitation.** This is a logical high-water counter, not a complete allocator reservation system. Compilation and cache checks are separate from runtime slots. Spare vector capacity, all string copies, every copy-on-write clone, some guard temporaries, solver undo records, pending frontier payloads, trace data and error construction do not all pass through one fallible reservation. Source checks apply per unit, not to the sum of session definitions. Consequently the measurements below do not establish an aggregate pre-allocation guarantee for every interpreter allocation or a proof of the full worker bound under adversarial input.

### Measurements

The integration test installs `TrackingAlloc`, resets the peak immediately before each REPL run and subtracts the initial live bytes. Run it single-threaded to avoid concurrent tests contaminating process-wide allocator counters. Measurements include parsing, REPL state, the CNF and JSON output. Slot counts omit these fixed costs. Capacity growth explains the jumps in bytes for large continuations.

| Workload | Logical peak slots | Debug peak bytes above entry |
| --- | ---: | ---: |
| Tail calls 100 / 100000 | 9 / 9 | 19253 / 19328 |
| Squares 100 / 100000 | 9 / 9 | 19175 / 19250 |
| Non-tail depth 100 / 1000 / 10000 | 407 / 4007 / 40007 | 28342 / 171705 / 2629308 |
| Rank 17 / 500 on 1000 elements | 39 / 1005 | 19391 / 49639 |
| Expression terms 100 / 1000 / 10000 | 204 / 2004 / 20004 | 33640 / 254774 / 3282854 |
| 4 or 1000 variables, depth 100 / 1000 | 407 / 4007 | 28254 / 171617 |
| 10000 variables, depth 100 / 1000 | 407 / 4007 | 240380 / 240380 |

The formula test uses one clause containing variables 1 and n. The startup peak dominates both depths at n = 10000. The 75-byte difference between short and long streams includes the longer input spelling. The stack subprocess uses a 1048576-byte Rust thread stack. It compiles 10000 nested `abs` calls, evaluates deep non-tail recursion, handles 1024 nested blocks and 2000 Boolean negations, rejects malformed input and executes another command before dropping the session. The stack size is a tested upper bound on required space for this fixture, not a direct measurement of bytes used.

For an allocator baseline, the same standalone driver linked each debug library, parsed `tests/v46/u.cnf` and defined the three opening functions. The driver recorded the peak immediately after `run_pilot_io` returned, with a new output buffer for each row.

| Admitted v46 expression | v46 bytes | v47 bytes |
| --- | ---: | ---: |
| `down(20)` | 21380 | 19156 |
| `tally_steps(20,0)` | 21414 | 19246 |
| `squares(100)` | 21399 | 19175 |
| `squares(65536)` | 21467 | 19243 |
| `>/#16[1..1000](_)` | 21471 | 19391 |

The checkpoint comparison additionally exercises combined cutoffs 1, 45, 55, 90 and 92 on the 93-tick fixture with nondefault settings. It compares uninterrupted, memory-resumed and fresh disk-resumed verdicts, completion, costs, work, registers and table entries after changing both the hook and function definitions in the session.

## Release commands

All commands below exited zero on x86_64 Linux with Rust 1.91.1. No compiler warnings were emitted. The release measurements matched the debug table in every row. The test results include a second execution of the small-stack test in a child process.

| Command | Result |
| --- | --- |
| `cargo check --all-targets` | Passed |
| `cargo test --no-run` | Passed |
| `cargo test` | 323 tests passed, plus the child process |
| `cargo test --release` | 323 tests passed, plus the child process |
| `cargo build --release --bin blackboard_sat` | Passed |
| `python3 scripts/work_guard.py target/release/blackboard_sat` | Passed, including 2079 logical + 104 replay = 2183 physical ticks |
| `python3 scripts/test_eval_collection.py --binary target/release/blackboard_sat` | 102 tests passed |
| `python3 scripts/audit_cli.py --trials 100` | Zero failed checks |
| `git diff --check` | Passed |

The distribution includes a full source directory and a Linux x86_64 executable. From the extracted source directory, run `python3 ../verification/differential.py target/release/blackboard_sat /path/to/v46` to repeat the additional seeded comparison. The standalone patch includes the binary checkpoint fixture. Apply it with `git apply Pilot-v47.patch` at the pinned revision. The passing checks leave the allocation coverage and interrupted billing issues above open for review.
