# Pilot v47 implementation and verification

> Historical report for [exp/v47](https://github.com/finitestates/blackboard-sat/tree/exp/v47). Run the commands below on that branch. See [v48](PILOT_V48.md) for the billing change.

## Reproduce the comparison

The input was the GitHub source archive for `finitestates/blackboard-sat` at `d4743bf80c1b3d24f21765378d248111665cafab` on `exp/46-c`. The v46 reference was built before source edits with Rust 1.91.1 on x86_64 Linux, using the repository release profile (optimization level 3, thin LTO, one codegen unit). Its binary SHA-256 was `6a5d7144a869c5bf96d6bf0c3228ccde2ce1407ec1a8f03e501954c621893979`. No kernel, proof, dependency or Cargo profile changes are required.

```sh
cargo build --release --bin blackboard_sat
python3 tests/v46/compare.py target/release/blackboard_sat
python3 tests/v46/storage.py target/release/blackboard_sat
python3 tests/v46/billing_boundaries.py target/release/blackboard_sat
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

### Options for interrupted billing

No change to `fuel-v1` is included in the storage follow-up. The four fixtures expose different ownership of the work counter. An expression used by `int` or `set` posts its work on the way out. A failed guard can skip the normal posting site. The interruption handler cannot assume every caller has already posted.

| Option | Effect on old runs | Implication for evaluation |
| --- | --- | --- |
| Keep `fuel-v1` | Preserves the recorded 12, 12, 0, 7 totals, profile categories and cutoff boundaries | Comparisons with v46 remain valid. Interrupted costs can include duplicate work or omit work. |
| Change existing billing in place | Old scripts and checkpoints could spend a different amount before a cutoff | A resumed run could combine costs from two rules. Reusing the same accounting label would obscure that difference. |
| Introduce a separate accounting version | Old checkpoints and scripts retain their current rule. Experiments explicitly select the new rule | Use one posting site per expression, including errors. Keep the interruption signal separate from the work delta. Version the persisted setting and refuse incompatible comparisons. |

The third option is the recommended route if exactly-once billing takes priority. The first two reductions would each contribute six ticks instead of twelve. The read-only comparison in `tests/v46/billing_boundaries.py` checks seven combined cutoffs. At cutoff 7 both binaries report 12 ticks and `total_cutoff` for the first two statements. At cutoff 12 they report the same 12 ticks and `compute_fuel`. With a six-tick charge and cutoff 7 the total would fit, but the compute allowance would still be exhausted. That distinction matters to anyone choosing which budget to increase on resume. The two guard cases require independent attribution tests. Dropping the interruption charge alone loses all seven ticks of the last guard. Before switching defaults, compare both versions around each cutoff, check profile row totals, and replay old and new saves in fresh processes.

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

The baseline for this accounting revision is [6fac4c8](https://github.com/finitestates/blackboard-sat/commit/6fac4c8b425e9e3505912d6ad8843c683b0fb35c). The execution pool has S = min(live_slots, 262144) slots. Budget decisions use counts, with no RSS sample or global allocator counter. The diagnostic high-water mark is the largest accepted request on the current thread. A reservation uses the sum of retained charges and the proposed growth. An expression drops its buffers on exit. Scope and call cleanup restore the previous counters on unwinding.

| Object | Slot rule |
| --- | --- |
| Expression continuations, values, locals and folds | Sum allocated capacities. Each starts empty and doubles from one. A pop keeps capacity charged. |
| Ranking | Add the capacities of all active key prefixes, retained score vectors and candidate heaps. Heap capacity doubles up to K. A truncated prefix stays charged. |
| Statement stack | Reserve room for six entries beyond the pending length. Round up to a power of two when growing. Include suspended caller locals and scope payloads. |
| Integers, output lines, profile invocation keys | One plus the byte length of the name or line rounded up in groups of 128. Caller names use 64-byte groups and parameterized code uses four-byte groups. |
| Arrays and registers | Round each positive length to a power of two, then divide by 32 and round up. Add one per table, register and decision frame, plus the trail length in groups of 32. The first hook or child dispatch includes the incoming and working banks even when both still share backing memory. |
| Bindings and cached selectors | One plus the key length in groups of 128 bytes and the tuple length in groups of 32 values. The suspended scope also retains the saved topic. |
| Conditions | One per eight Boolean nodes plus one per 16 nodes of the largest numeric operand, rounded up separately. Nested evaluation inherits the charge. |
| Normalization | One per expanded operation plus one per four bytes of guard text, rounded up per guard. |
| Undo allowance | One per four assumptions, one per substitution. For resolution, pass, local probing and normalization reserve 1 + ceil(n/4) + ceil(m/4) + ceil(L/32) using the current formula before execution. Retain the estimate even if the step has no undo output. |
| Search | Count edges, visits, owned policy name chunks, shared sibling path and capture payloads, trail snapshots and reconstruction allowances. Rebuild derived charges on replay without adding fields to the wire format. |
| Hook | Add the frozen call in 128-byte groups, the declared parameters and the retained write count. Include parent frontier charges in the return budget. |

Separate limits bound compilation and diagnostics. The session admits 8 MiB of definition source with 64 bytes per entry, including the outgoing definition during replacement. Scope snapshot copies have 16 MiB per compilation with 64 bytes plus spelling per key. Expansion of interpolated targets, bindings and selector operands stops at 1 MiB. Sweeps allow 524288 argument slots and 8 MiB of expanded calls. Trace comparison and retained row accounting have a 16 MiB pool. A 256-byte thread-local reserve carries a slot exhaustion message. The 64 MiB disk reader has a 256 MiB logical decode budget, with 32 bytes per generic vector entry, 128 per map entry or frontier record, eight per table or trail element, and the actual lengths of strings. Register and table counts also use the saved slot bound.

For formula size F, admitted policy size P, workers T, slot ceiling S and the sum B of fixed compilation and diagnostic allowances, the native solver stays O(T·F). The accounted storage targets O(P + T·(F + P + S + B)). The fixed pools do not grow with fuel. Explicitly saved checkpoints and caller-retained output are additional.

**Scope of the guarantee.** The accounting units describe admission, not exact resident bytes. Some Rust collections still allocate internally, including ordered-map nodes, reference-counted headers and formatting buffers. The fixed decode and reconstruction charges are estimates. They do not establish a fallible reservation before every allocation or prove the whole-worker bound for arbitrary scripts. Large transformations and tight replay settings can now be refused even if v46 accepted them. The checkpoint headers and work categories are unchanged.

### Boundary checks

`tests/v46/storage.py` finds the first successful setting in fresh processes. Each smaller test checks for a storage error, then executes a valid command in the same session. It repeats the first successful setting and the next higher value. The thresholds below refer to that script, which uses different expressions from the opening example.

| Fixture | First admitted slots |
| --- | ---: |
| Tail recurrence, 2000 steps | 19 |
| Scalar stream, 5000 visits | 16 |
| Non-tail recursion at depth 200 | 1032 |
| Same recursion inside a probe | 1040 |
| Nested ranked selection | 224 |
| Scratch index 1024 | 72 |
| Guard with 600 negations | 87 |
| Normalization with 80 fixpoints | 100 |
| Two child returns with a 1024-entry table | 90 |

### Measurements

The integration test installs `TrackingAlloc`, resets the peak immediately before each REPL run and subtracts the initial live bytes. Run it single-threaded to avoid concurrent tests contaminating process-wide allocator counters. Measurements include parsing, REPL state, the CNF and JSON output. Slot counts omit these fixed costs. Capacity growth explains the jumps in bytes for large continuations.

| Workload | Logical peak slots | Debug peak bytes above entry |
| --- | ---: | ---: |
| Tail calls 100 / 100000 | 22 / 22 | 19509 / 19328 |
| Squares 100 / 100000 | 21 / 21 | 19175 / 19250 |
| Non-tail depth 100 / 1000 / 10000 | 520 / 4104 / 65544 | 28742 / 172105 / 2629708 |
| Rank 17 / 500 on 1000 elements | 50 / 1016 | 19391 / 36919 |
| Expression terms 100 / 1000 / 10000 | 267 / 2059 / 32779 | 33952 / 255086 / 3283166 |
| 4 variables, depth 100 / 1000 | 520 / 4104 | 28910 / 172017 |
| 1000 variables, depth 100 / 1000 | 520 / 4104 | 28654 / 172017 |
| 10000 variables, depth 100 / 1000 | 520 / 4104 | 240380 / 240380 |

The formula test uses one clause containing variables 1 and n. The startup peak dominates both depths at n = 10000. The first invocation on each test thread also reserves 256 bytes for diagnostic text. This explains the difference between the first two small-formula measurements at depth 100. The 75-byte difference between the short and long streams includes the longer input spelling. The stack subprocess uses a 1048576-byte Rust thread stack. It compiles 10000 nested `abs` calls, evaluates deep non-tail recursion, handles 1024 nested blocks and 2000 Boolean negations, rejects malformed input and executes another command before dropping the session. The stack size is a tested upper bound on required space for this fixture, not a direct measurement of bytes used.

For an allocator baseline, the same standalone driver linked each debug library, parsed `tests/v46/u.cnf` and defined the three opening functions. The driver recorded the peak immediately after `run_pilot_io` returned, with a new output buffer for each row.

| Admitted v46 expression | v46 bytes | v47 bytes |
| --- | ---: | ---: |
| `down(20)` | 21380 | 19412 |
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
| `cargo test` | 326 tests passed, plus the child process |
| `cargo test --release` | 326 tests passed, plus the child process |
| `cargo build --release --bin blackboard_sat` | Passed |
| `python3 scripts/work_guard.py target/release/blackboard_sat` | Passed, including 2079 logical + 104 replay = 2183 physical ticks |
| `python3 scripts/test_eval_collection.py --binary target/release/blackboard_sat` | 102 tests passed |
| `python3 scripts/audit_cli.py --trials 100` | Zero failed checks |
| `git diff --check` | Passed |

The branch contains the source and test fixtures. The previous packaged build corresponds to the baseline commit. Rebuild from this branch to test the revised limits.
