# Pilot language specification · v48

Pilot programs inspect a CNF, transform it and decide how to search its residual formula. This reference describes the `fuel-v2` interpreter. See [Pilot changelog](PILOT_CHANGELOG.md) for release notes, migration guidance and the original experiments.

[Start](#start) · [Syntax](#syntax) · [Values and storage](#values-and-storage) · [Control flow](#control-flow) · [Selectors](#selectors) · [Formula operations](#formula-operations) · [Normalization](#normalization) · [Search](#search) · [Return hooks](#return-hooks) · [Resource limits](#resource-limits) · [Experiments](#experiments) · [Interactive commands](#interactive-commands)

## Start

Save this example as `tiny.cnf`.

```text
p cnf 3 3
1 2 0
-1 3 0
-2 -3 0
```

Run `cargo build --release` from the repository root, then `./target/release/blackboard_sat --pilot-solo tiny.cnf`. Enter one command per line.

```text
macro fly = if active-at-most 2 then solve-leaf else split @top-var recurse fly
eval-seq --model fly
verify-model
registers
```

The root has three active variables. Pilot ranks them by degree and branches on one. Each restricted child has at most two active variables. The exact leaf solver can finish it. Expect SAT and a witness satisfying all three clauses. The parent frame remains available for another experiment.

### Execution model

A **session** owns macros, settings and interactive frames. A **frame** holds a formula, its depth, sibling cursor and accumulated work. An **evaluation** starts at a frame. A **node** runs a sequence against one residual formula. Ordinary calls share that node. A recursive partition schedules fresh child nodes. A return hook observes a completed child after restoring the parent path.

Launch with `blackboard_sat --pilot-solo problem.cnf --json` or use `solo on` in a Pilot session. The flag also works with replay. Enter `solo` to inspect the mode and `solo off` to restore native scoring. Solo lets you measure how far a policy gets before it needs help. It never hands an unfinished branch to native search.

- `auto`, `autopilot`, explicit `solve`, `sweep`, `sweep-ops`, `explain` and other standalone native scoring commands are disabled. For example, use `eval-seq pass t0` in place of `eval-pass t0`. Inspection, manual transformations, named policies, `eval-all` and `solve-leaf` remain available.
- Read `complete` and `logical_verdict` together. A model can establish SAT even when exhaustive evaluation is unfinished. An open child prevents an UNSAT conclusion. `open_branches` counts unfinished branches and `residual` describes one representative formula, with its depth and cumulative cost at the boundary. Use the separate `checkpoint` command after a Solo cost cutoff.
- Normal boundaries use `no_finish` or `eval_var_boundary`. A cost limit gives CUTOFF. Solo instruction or decision-depth exhaustion gives STOPPED. Use an absolute cost limit for a fresh Solo session because a relative cutoff needs a matching Autopilot baseline.

For a machine-readable transcript add `--json`. To start at a recorded node use `blackboard_sat --pilot --replay problem.cnf trace.jsonl --at-node 0.b0`. Use the same CNF and solver settings as the recording.

| Command | Effect |
|---|---|
| `macro NAME = STEPS` | Define or replace a session macro. Separate steps with semicolons; wrap multi-line blocks in `{ ... }` or end lines with `\`. |
| `macros` | List names and bodies in name order. |
| `fn NAME(p1, p2) = EXPR` | Define or replace a pure integer function. |
| `fns` | List function definitions in name order. JSON returns a `definitions` array. |
| `expand-seq STEPS` | Run the reached transforms on a scratch formula, showing concrete instructions without launching downstream search. |
| `seq STEPS` | Commit one undoable frame for the whole program. A command error discards pending changes. |
| `eval-seq STEPS` | Score the opening and downstream search without changing the current frame. |
| `repeat N do STEP` | Shorthand for committing `seq repeat N do STEP`. |

### Recursive functions and streams

Run the [complete example](scripts/pilot-recursion.pilot) with a small contradictory formula. The script performs the same computation in a node, in a probe and on both child returns.

```bash
target/release/blackboard_sat --pilot-solo --json tests/v46/u.cnf < scripts/pilot-recursion.pilot
```

```text
fn down(x) = x == 0 ? 0 : 1 + down(x-1)
fn tally_steps(x,a) = x == 0 ? a : tally_steps(x-1,a+1)
fn squares(n) = +/[1..n](_*_)
set-hook-fuel 500000
eval-seq set search.a = down(10000) ; set search.b = tally_steps(100000,0) ; set search.c = squares(100000)
registers
```

The three registers should contain 10000, 100000 and 333338333350000. Each call to `down` leaves a pending addition. The selected recursive arm in `tally_steps` can reuse the current return location. Each call still costs a tick. The sum in `squares` advances a cursor without building an array.

| Operation | Node | Probe | Return hook |
| --- | --- | --- | --- |
| Arithmetic, functions, recursion, ranges and local control | Yes | Yes | Yes |
| Local integers and scratch | Node scope | Scoped locals, scratch results available to the caller | Fresh per return |
| Search registers and tables | Read and write | Read only | Read and write |
| Path | Node rules | Read only | Restored parent, read only |
| Formula queries and domains | Current residual | Probe residual | Unavailable |
| Formula changes | Node permissions | Sandbox only | Forbidden |
| Scheduling and verdicts | Node permissions | Probe restrictions | Forbidden |

A called function inherits the active context. An untaken arm never queries the formula. Probe code can publish computed values through scratch. The probe restores the residual formula when it exits. Hooks see the completed child's feedback and the parent's path.

## Syntax

The grammar below describes program structure. Quoted text is literal, square brackets mark an optional part, braces indicate repetition and `|` separates alternatives. Uppercase names stand for tokens or operands described in the following sections. A block counts as one step.

```ebnf
definition = "macro" NAME [ "(" PARAM { "," PARAM } ")" ] "=" sequence ;
call       = NAME [ "(" ARG { "," ARG } ")" ] ;
sequence   = step { ";" step } ;
block      = "{" sequence "}" ;
step       = block | call | primitive | partition | exit | update
           | "noop" | "break" | "continue" | "return" | "if" condition "then" step [ "else" step ]
           | "try" step "else" step
           | "repeat" expression "do" step | "while" condition "do" step | "loop" step
           | "for" NAME "=" ( range | "active" ) "do" step
           | "probe" block | "normalize" [ "track" ] [ CACHE ] recipe ;
range      = integer ".." integer ;
primitive  = "candidate-init" SOURCE | "candidate-flip" integer
           | "candidate-verify" | "sym-chain" OPTIONS | OPERATOR [ ARGUMENTS ] ;
update     = "int" NAME "=" integer | "let" NAME "=" TARGET
           | "set" LOCATION "=" integer | "clear" "scratch"
           | "decay" TABLE RATIO ;
partition  = SPLITTER OPERANDS [ ("recurse" | "->") call ] [ "after" NAME [ "(" expression { "," expression } ")" ] ]
           | "factor" [ "compact" ] [ ("recurse" | "->") call ] [ "after" NAME [ "(" expression { "," expression } ")" ] ] ;
exit       = "solve" | "solve-leaf" | "solve-2sat" | "solve-horn"
           | "restart" | "eval-var" LITERAL | "try-model" SOURCE ;
condition  = conjunction { "or" conjunction } ;
conjunction = predicate { "and" predicate } ;
predicate  = ("not" | "!") predicate | "(" condition ")"
           | "has" SELECTOR | "active" ( NAME | ID ) | "active-at-most" LIMIT
           | expression COMPARATOR expression ;
```

Use a name as a complete step, as in `seq clean ; clean`. Names are case-sensitive, start with an ASCII letter and continue with ASCII letters, digits, underscores or hyphens. Avoid command names. Bodies resolve at invocation, so redefining a helper changes callers. The session retains definitions across undo and bookmark jumps. To reuse them in a new process, save the commands in a text file and pipe it to `--pilot` or `--pilot-solo`. Multi-line commands are supported in both the REPL and piped files whenever `{ ... }` braces remain open across lines or a line ends with `\`; blank lines and full-line `#` comments are skipped even inside multi-line blocks (while mid-line `#` remains part of selector rank tokens like `@top-var#2`).

Except for the special `let _` topic, integer, loop and `let` names begin with an ASCII letter and continue with letters, digits or underscores. Reserve hyphens for macro names. Avoid keywords as binding names. `active` also accepts a numeric variable ID. `active-at-most` takes a nonnegative integer bound.

A semicolon outside braces ends the current step, including a one-step conditional arm. Use `if C then { A ; B } else D` to guard both A and B. An `else if` or `else try` chain associates to the right. Enclose a nested `if` or `try` in the first arm in braces to disambiguate its `else`. Use spaces around control keywords. Numeric caps on `while` are no longer accepted.

### One-Liner Shorthands

Run a sequence directly from the shell. Quote it so the shell leaves the operators alone.

```bash
blackboard_sat problem.cnf -e 't0 ; n<=14 ? leaf : solve-2sat || choicesplit @tightest-eo || split >/(bdeg(_)>0 ? pos(_)*neg(_) : -1)'
```

`-e` (also `--pilot-eval`) runs one `eval-seq --model`. Use `--pilot-file PATH` for a script of REPL commands, including macro definitions and multiple evaluations. Both default to Solo. Pass `--pilot` to enable native solving. In text and JSON modes any command error gives exit code 2. Otherwise the last `eval-seq` gives 10 for SAT, 20 for UNSAT and 0 for any other outcome or no evaluation.

Within a semicolon-delimited step, the operators below run from lowest to highest precedence.

| Form | Meaning |
|---|---|
| `C ? A : B` | Evaluate only the chosen arm, as in `if C then A else B`. Put spaces around the question mark and colon. Comparisons allow `n<=14`. |
| `A \|\| B` | Try A and run B only on a recoverable target miss. Chains group to the right. As with `try`, work and completed changes are retained. |
| `TARGET \|> STEP` | Bind the target once as `_` for STEP. The previous topic returns when the step exits, even on a miss. Use braces for multiple steps. |
| `split L -> NAME` | Same as `split L recurse NAME`. All splitters and `factor` accept either spelling. |

Omitting the recursive target means `-> rec`. This calls the innermost macro again with its arguments, or reruns the original anonymous sequence on each child. An explicitly defined macro named `rec` takes precedence. Likewise `t0` and `leaf` stand for `pass t0` and `solve-leaf` unless shadowed by macros.

```text
macro go(K) = t0 ; n<=K ? leaf : @tightest-eo |> choicesplit _ -> rec || split {max_active(v,pos(v)*neg(v))} -> rec
eval-seq --model go(14)
```

Here `||` stays inside the false arm. If the exactly-one selector misses, the fallback scores each active variable. `argmax(v,expr)`, `max_active(v,expr)` and `argmax_active(v,expr)` all return the **variable ID** with the highest score. Use `argmin`, `min_active` or `argmin_active` for the lowest. Ties select the lowest ID, and an empty active set returns zero. The scoring variable is local to the expression. All six names also accept a single table name. `pos(v)`, `neg(v)` and `bdeg(v)` abbreviate `var_pos_deg(v)`, `var_neg_deg(v)` and `var_bin_deg(v)`.

### Choosing a split with an expression

Use `split EXPR` to compute a signed literal directly. For example, `split argmax(v, pos(v) * neg(v))` selects the highest product, and `split -argmax(v, pos(v))` reverses the initial polarity. A zero expression result is a recoverable inactive target, so `split (0) || leaf` runs the leaf solver. Existing literal, selector, binding and interpolation forms still work, including `split -p`, `split -_` and `split {k}`. A bare name refers to a target binding. Use `split (k)` to read a local integer.

### Pure integer functions

```text
fn jw(v) = pos(v)*neg(v) + 4*bdeg(v)
eval-seq --model t0 ; n<=14 ? leaf : split >/(jw(_))
verify-model
```

Use these commands in a session or a `--pilot-file` script. A function accepts distinct parameter names, including the empty list in `fn limit() = 14`. Pilot parses the body at definition time. Arguments evaluate in the caller, and the function gets fresh integer locals for its parameters. Pass local values explicitly. The body can read available metrics and registers, call other functions and return a signed integer. It cannot run statements or change caller locals. Built-in names are reserved. Calls consume one tick and one unit of compute fuel when metered, including tail calls. Hook restrictions also apply inside functions called by a hook.

Checkpoints save the function definitions in effect at cutoff. Resuming uses the saved definitions even after a session redefinition. Existing v46-a checkpoints load with no functions.

### Parameters and interpolation

A call binds distinct, case-sensitive names to finite numbers, identifiers or selector tokens (including signed selectors). Omit spaces inside a call. Parameters substitute whole identifiers, including rank arguments such as `@top-var#K`. Use parameter names distinct from commands, policy names and metric names. Arguments can pass through helpers and recursive calls. Integer-only instructions still require integers. Definitions replace earlier macros of the same name. Bare macros still work.

```text
macro choose(SEL) = split SEL recurse fly
macro fly = {
  # solve small residuals directly, otherwise branch via choose
  if active-at-most 14 then solve-leaf
  else choose(@top-var)
}
eval-seq fly
```

`SEL` is substituted on invocation. By contrast `{k}` inserts the decimal value of a node integer into instruction text at execution. Use bare `k` in arithmetic. A selector rank such as `@top-var#2` is part of the token. Put comments on separate lines starting with `#`.

## Values and storage

Variable IDs are positive and DIMACS literals are signed. Zero is reserved. Clause, unit, occurrence and array offsets start at zero. Use `num_vars` for the ID space and `active-at-most K` for a leaf test. IDs can have gaps.

| Write | Lifetime and read form |
| --- | --- |
| `let p = @top-var` | Node target. Use `active p` before consuming a possibly stale handle. |
| `int k = 1` / `set k = 2` | Lexically scoped node integer (`int` declares in the current block; `set` mutates the nearest enclosing `int`). Helpers and recursive children start with fresh integer locals. |
| `set scratch[i] = k` | Dense node array. Read `scratch[i]` or `get(scratch,i)`. Inspect `scratch_len` or reset with `clear scratch`. |
| `set path.k = 1` | Inherited by descendants. Restored on backtracking. Read `get(path.k)`. |
| `set search.k = 1` | Shared across the search, including siblings. Read `get(search.k)`. |
| `set table.score[i] = k` | Dense search array. Read `table.score[i]` or `get(table.score,i)`. Inspect `table_len(score)` inside macros, or `tables` / `table NAME [LO..HI] [--nonzero] [--top N]` after `eval-seq` or `resume`. |

Use nonnegative indices with `set search[i] = value` and `get(search,i)`, or the equivalent path forms. Use `path[i]` and `search[i]` for indexed register slots. Unwritten registers read as zero. The named banks have no fixed 16-name limit. Scratch and each of up to 64 named tables hold at most 1,048,576 elements. A valid index beyond allocated storage reads zero. Writes grow storage and consume ticks. Negative indices and indices at or above the hard limit fail.

### Integer expressions

Use signed 64-bit integers. From loose to tight, precedence is the conditional `c ? a : b`, comparisons `== != < <= > >=`, bitwise `|`, `^`, `&`, shifts `<< >>`, `+ -`, `* / %`, then unary `-` and `!`. Binary operators at a level associate left. The conditional associates right.

Comparisons produce 1 for true and 0 for false (Iverson convention). Logical `!x` returns 1 exactly when `x` is zero. A conditional evaluates only the selected arm and charges one branch tick. For example, `int safe = k != 0 ? 100 / k : 0` skips the division when `k` is zero. Parentheses override precedence. Arithmetic overflow, zero divisors and shift counts outside 0–63 are errors. Integer division truncates toward zero.

| Function | Result |
| --- | --- |
| `min(a,b)`, `max(a,b)`, `clamp(x,lo,hi)` | Smaller, larger or bounded value |
| `abs(x)`, `isqrt(x)` | Magnitude or floor square root of a nonnegative integer |
| `hash(x)` | Deterministic 52-bit SplitMix64 result |
| `lit_var(l)`, `lit_sign(l)` | Absolute ID and sign (−1, 0 or 1) |
| `var(p)`, `lit(p)` | Variable or signed literal of a scalar binding |
| `binding_len(p)`, `binding_lit(p,i)` | Width and indexed literal of a bound target |

In an ordinary `set`, use scalar policy metrics directly. Examples include `set search.size = n`, `set search.y = last_scc_equivs`, `set search.cost = recent_scc_cost` and `set path.bins = residual_m2` after caching the required field. Recent SCC windows accept 1–32 attempts. A local integer of the same name takes precedence. The metric must be available, finite, integral and strictly between −2^53 and 2^53. A fractional result fails before integer arithmetic. Integer literals, registers and feedback retain checked signed 64-bit arithmetic.

A brace expression such as `{k+1}` can also compute an operand at execution time.

### Reduction domains

A reduction visits one element at a time and returns one signed integer. Put the domain between the operator and the opening parenthesis. Without a domain, Pilot visits active variable IDs in ascending order.

| Domain | Elements in visit order | Example |
| --- | --- | --- |
| `[active]` | Active variable IDs | `>/(pos(_)*neg(_))` |
| `[clauses]` | Zero-based clause IDs, excluding the separate unit list | `+/[clauses](clause_len(_))` |
| `[occ(l)]` | Clause IDs in the occurrence list for signed literal `l` | `#/[occ(-1)](clause_len(_)==2)` |
| `[clause(c)]` | Signed DIMACS literals in clause `c`, in stored order | `#/[clause(0)](lit_sign(_)>0)` |
| `[lo..hi]` | Inclusive ascending integers, streamed under compute fuel | `+/[1..10](_*_)` returns 385 |

Pilot evaluates domain arguments once, before binding the current element. A descending range is empty. Ranges work in nodes, probes and return hooks. The four formula domains are unavailable in hooks. Occurrence literals must be nonzero and within the formula's variable space. Clause IDs must be in `0..clause_count-1`.

The implicit topic `_` refers to the innermost implicit reduction. In `+/[clauses](#/[clause(_)](1))`, the inner domain reads the outer clause ID and the inner count visits that clause's literals. Use an explicit name to keep both elements visible, as in `+/[clauses](c, #/[clause(c)](lit_sign(_)>0))`. Outside an implicit reduction, `_` alone has no integer value. Pipeline bindings still work with `var(_)` and `lit(_)`.

### Operators and filters

| Operator | Named examples | Result |
| --- | --- | --- |
| `>/(pos(_))` | `argmax(v, pos(v))` | Element with the largest score |
| `</(neg(_))` | `argmin(v, neg(v))` | Element with the smallest score |
| `>>/(pos(_))` | | Largest score |
| `<</(neg(_))` | | Smallest score |
| `+/(pos(_))` | `sum(v, pos(v))`, `sum_active(v, pos(v))` | Checked signed sum |
| `#/(bdeg(_)>0)` | `count(v, bdeg(v)>0)`, `cnt(v, bdeg(v)>0)` | Number of nonzero results |
| `&/(_>0)` | `all[1..5](_>0)` | 1 if every result is nonzero, stops at the first zero |
| `\|/(bdeg(_)>0)` | `any(bdeg(_)>0)` | 1 if any result is nonzero, stops at the first nonzero |

Use `PRED => BODY` to skip the body when the predicate is zero. Each visited element consumes one compute fuel unit and one tick, plus the cost of the expressions actually evaluated. An empty or fully filtered domain returns 0 except for `&/` and `all`, which return 1.

```text
eval-seq n<=14 ? leaf : split >/(bdeg(_)>0 => pos(_)*neg(_)) || split @top-var
```

If no variable occurs in a binary clause, the filtered selector returns zero and the fallback runs. Assigning a score of `-1` instead would still select the first variable when all scores are equal. Zero is also a valid clause ID or range element. Check eligibility separately with `any` if that distinction matters.

### Tie-breaking and ranked selection

Use one or more keys in brackets with `>/` or `</`. Pilot compares the keys left to right. The first difference decides, and a complete tie preserves visit order. For example, `>/([bdeg(_), pos(_)*neg(_), -_])` prefers a high binary degree, then a high polarity product, then a low ID. With the default rank of 1, Pilot evaluates later keys only to resolve ties. The tuple belongs to the selector and cannot be stored as a value.

Append `#K` directly to the operator, before the domain. K must be a positive integer. Rank storage grows only as candidates qualify. For example, `>/#2[active](v, bdeg(v)>0 => [pos(v)*neg(v), -v])` returns the second eligible variable in score order, or zero if fewer than two qualify. Equal scores occupy separate ranks. For ranks above 1 Pilot evaluates every eligible key and keeps only the best K candidates. Named forms also accept modifiers, as in `argmin#2[1..5](_)`. The original one-name table selectors and three-argument table sum keep their meanings.

### A weighted occurrence heuristic

Run these lines in a session or a `--pilot-file` script. The integer Jeroslow–Wang-style score gives a binary clause weight 256 and a ternary clause weight 128. The shift is capped at 10, so every longer clause contributes at least 1.

```text
fn p(l) = +/[occ(l)](1024 >> min(10, clause_len(_)))
fn jw(v) = p(v) + p(-v)
eval-seq --model t0 ; n<=14 ? leaf : solve-2sat || choicesplit @tightest-eo || split >/(bdeg(_)>0 => [jw(_), bdeg(_)]) || split >/(jw(_))
```

The first scored split considers only variables in binary clauses. If that set is empty, the second scored split considers all active variables.

### Active iteration and table reductions

```text
eval-seq for v = active do set table.score[v] = var_pos_deg(v) ; decay table.score 1/2 ; set search.best = argmax_active(score) ; set search.mass = sum(score,1,num_vars) ; pass t0
```

`for v = active do STEP` snapshots distinct active IDs in ascending order, including units. `argmax_active(name)` and `argmin_active(name)` scan those active local IDs, look up each variable in search-global `table.name[]` using `original_var(v)` (so they work seamlessly inside `factor compact`, treating freshly introduced auxiliary variables with `original_var(v) == 0` as score `0`), select the lowest local ID on ties, and return that local ID (or zero on an empty set). `sum(name,lo,hi)` includes both endpoints and inactive slots. The table forms take a bare table name. Active reductions require formula access; table sums work in hooks as well. `decay table.name A/B` updates all allocated entries, including index zero, using checked signed multiplication followed by division toward zero. Overflow and division by zero are errors. Decay is also available in an `after` hook. Scans, arithmetic and writes consume fuel ticks.

## Control flow

Numeric policy comparisons use finite double precision, so division retains fractions. Conditions allow up to 512 tokens. Guards support `==`, `!=`, `<`, `<=`, `>` and `>=`, including fractional metric thresholds. `not` and `!` bind more tightly than `and`, which binds more tightly than `or`. Pilot validates the condition before evaluation, then short-circuits from left to right. `has @selector` tests availability and pays for the reached lookup. `noop` performs no transformation.

| Construct | Bound | Continuation |
| --- | --- | --- |
| `for i = lo..hi do STEP` | Inclusive, streamed under the node or hook allowance | Evaluate bounds once. A descending range is empty. |
| `for v = active do STEP` | Snapshot of active IDs | Visit each ID once in ascending order. |
| `repeat E do STEP` | Integer count | Evaluate once. Zero skips the body and negative values fail. |
| `while C do STEP` | Fuel and work limits | Test before each iteration. |
| `loop STEP` | Fuel and work limits | Continue until an exit or cutoff. |
| `fixpoint STEP` | Inside normalization | Follow blackboard publication progress. |

Computational loops consume fuel on every iteration, including `continue`. They have no formula-progress requirement. `break` exits the nearest loop without another guard evaluation. `continue` advances a counted loop or rechecks a while guard. Neither can cross a macro or probe boundary. `return` exits the current named macro and resumes its caller. A node entry returns to the node driver. Anonymous sequences and returns across a probe boundary are rejected.

```text
repeat 4 do clean

int i = 0 ; while i < 300 do set i = i + 1
```

**Lexical scoping.** An initializer is evaluated before the new name is bound. Duplicate declarations in one scope fail. Blocks, arms, probes and iterations each introduce a scope. `set` updates the nearest declared writable integer. Loop indices are read-only and cannot be reused by nested loops in the same macro. A helper has fresh integer locals and cannot read or update its caller's integers. Pass a value with interpolation and an ordinary parameter.

```text
macro record(v) = set search.saved = v
macro caller = { int x = 6 ; record({x}) }
```

Scratch belongs to the node or hook invocation and is shared with its helpers. A probe shares scratch and can update enclosing integers. Its local declarations disappear on exit. Formula state, bindings, candidate and caches are restored on every probe exit. Work and fuel remain charged. A verified witness can still establish SAT.

| Resource | Node | Probe | Hook |
| --- | --- | --- | --- |
| Arithmetic, scopes, helpers and loops | Yes | Yes | Yes |
| Integer locals | Fresh per call | Enclosing scope | Fresh per call |
| Scratch | Read/write | Read/write | Read/write |
| Search registers and tables | Read/write | Read only | Read/write |
| Path registers | Read/write | Read only | Read only |
| Trail and child metadata | Read | Read | Read restored path and completed edge |
| Formula, selectors, bindings and candidate | Available | Isolated | Unavailable |
| Enter probe or schedule search | Yes | No | No |

The reserved integer predicates `is_node`, `is_probe` and `is_hook` identify the current context. Exactly one is 1. Helpers inherit their caller's context. Availability is checked when an operation is reached. Boolean guards short-circuit.

### Failure and recovery

`try STEP else FALLBACK` catches a recoverable target failure. Completed moves and writes remain visible to the fallback. Each arm has its own scope. A transfer or terminal result bypasses the fallback. In a node, def-or, def-or1 and bva report no_match when no matching clauses or biclique exist. Invalid literals and an unsatisfiable loaded formula remain hard errors. A failed attempt still spends ticks. The budget is checked before the fallback. Syntax errors, invalid arithmetic, unknown commands, mode violations, CUTOFF and STOPPED propagate. Put `try` directly around the operation that can fail.

| Reason | Trigger |
| --- | --- |
| `missing_candidate`, `inactive`, `out_of_range`, `negation` | Missing, stale, invalid or incorrectly negated target |
| `non_eo`, `missing_exclusion` | Missing exactly-one evidence or a required exclusion |
| `no_symmetry`, `permutation` | Discovery failed or a permutation failed verification |
| `no_match` | No applicable pattern for `bva`, `def-or` or `def-or1` |
| `no_cubes`, `incomplete_cover` | Empty native partition or an unverified explicit cover |
| `single_component` | Factoring cannot separate the formula |
| `empty_clause` | Reversed RUP slice bounds or no literals left after skipping zeros |
| `not_rup` | Clause verification refused the change |
| `not_2sat`, `not_horn` | Polynomial exit outside its class |
| `unsat_model` | Candidate failed verification. This says nothing about other assignments. |

```text
macro brancher = try choicesplit @smallest-eo recurse fly else split @top-var recurse fly
macro fly = pass t0 ; if active-at-most 14 then solve-leaf else brancher
```

## Selectors

A selector ranks targets on the current formula. A scalar result can supply a split literal. A tuple supplies several operands to a compatible primitive. Use `has @top-eq` to guard a lookup. Put negation on the use, never inside `has`. Results may be cached until the formula changes.

All selectors accept an optional 1-based `#k` rank suffix (e.g. `@top-cut-var#2`, `@split:sp-tau4#2`, or parameterized `@top-jw#K`). Single-literal selectors accept a leading `-` to negate the chosen literal after ranking and cache lookup.

| Selector | Emits | `-`? | Ranking & semantics |
| --- | --- | --- | --- |
| `@top-var` | `v` | yes | Highest active total degree `(deg desc, var asc)` |
| `@top-jw` | `lit` | yes | Fixed-point Jeroslow–Wang signed literal `sum 2^(16 - min(len, 16))` `(score desc, var asc, + before -)` |
| `@top-bal-var` | `v` | yes | Weighted polarity product `pos_w[v] * neg_w[v]` `(prod desc, deg desc, var asc)`; skips pure vars |
| `@top-big-var` | `v` | yes | Binary implication graph degree `(bdeg desc, bpos*bneg desc, deg desc, var asc)`; empty when `m2 == 0` |
| `@top-bve-var` | `v` | yes | Lowest resolvent-product active non-unit variable `(pos*neg asc, pos+neg asc, var asc)` for `resolve @top-bve-var` |
| `@top-bve-shrink` | `v` | yes | Same as `@top-bve-var`, filtered strictly to non-increasing eliminations (`pos*neg <= pos+neg`); empty when no shrinking elimination exists |
| `@top-cut-var` | `v` | yes | Balanced articulation point via iterative Tarjan DFS on the clause-variable incidence graph `(min_side desc, pieces desc, deg desc, var asc)`; empty on biconnected graphs |
| `@top-wave` | `lit` | yes | Top literal by T0 `fss_deficit` drop (32-var shortlist) |
| `@top-wave-var` | `v` | yes | Balanced cliff-crosser `(both_open, worst_deficit)` (32-var shortlist) |
| `@split:<rule>` | `lit` | yes | Leading literal(s) from built-in `SplitRule` (`sp-cube4`, `sp-tau4`, `beam2-tau4`, `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, `vanilla-ms`) |
| `@top-er` | `l1 l2` or `v1 v2` | no | Top 3..6-clause co-occurring pair; emits unsigned `v1 v2` for `def-xor`/`eqsplit`/`xorsplit` and signed `dom_l1 dom_l2` otherwise |
| `@top-bva` | `l1 l2 [l3]` | no | Top one-sided BVA biclique (128-pair shortlist) |
| `@top-bridge` | `l1 l2` | no | Top bipolar bridge pair ranked by `Delta m2_eff` (128-pair shortlist) |
| `@top-eq` | `v1 v2` | no | Top non-adjacent binary-bridge pair ranked by shared binary neighbors (Zykov `eqsplit` target) |
| `@top-sim-eq` | `v1 v2` | no | Cross-circuit miter equivalence pair via gate extraction (AND/OR/NAND/NOR + 3-XOR) and 128-bit deterministic SWAR simulation, ranked bottom-up `(max_depth asc, min_depth asc, deg desc)`; empty on gate-free CNFs |
| `@top-xor3` | `v1 v2 v3` | no | Top 2/4 or 3/4 partial XOR3 triple; skips triples whose XOR3 parity is already completely present in either polarity so recursive `xorsplit` always makes strict progress |
| `@top-xor3-miss` | `l1 l2 l3` | no | First missing 3-clause of the top unresolved partial XOR3 (`clausesplit @top-xor3-miss recurse ...`) |
| `@top-sym` | `v1 v2` | no | Leading pair of a verified symmetry |

### Exactly-one groups

A group requires a clause of at least two distinct variables and a binary exclusion for every pair of its signed literals. For example, the clause `1 -2 3` requires `-1 2`, `-1 -3` and `2 -3`. Duplicate groups count once. Auxiliary encodings without those explicit edges may go undetected.

| Selector | Ranking |
|---|---|
| `@top-amo-var` | Most signed exclusion triangles containing the variable, across both signs |
| `@top-eo-var` | Most distinct exactly-one groups containing the variable |
| `@smallest-eo` | Fewest choices first |
| `@tightest-eo` | Fewest choices first, then highest summed variable occurrence count |

### Binding and reuse

* Bind a signed nonzero DIMACS literal, a space-separated list of literals in range, a selector or an existing binding. Aliases preserve exactly-one provenance and ER polarity. For example, `def-or` consumes the dominant signed pair and `def-xor` consumes variable IDs. Negation requires a single literal.
* Binding a single `@selector` or `-@selector` token stores `None` if no candidate exists instead of aborting. Checking `active NAME` returns `false` on `None` or eliminated variables; passing a `None` binding to a step returns a target error that `try` can catch.
* Bindings are lexically scoped to the current node and cleared on node exit, so they never leak across siblings, consecutive `eval-seq` calls, or checkpoints.

```text
macro eo_step = let g = @tightest-eo ; try choicesplit g recurse eo_fly else split @top-var recurse eo_fly
macro eo_fly = pass t0 ; if n <= 22 then solve-leaf else eo_step
eval-seq eo_fly
audit-work
```

Pilot preserves EO provenance on `let` bindings and rejects non-EO bindings in `choicesplit`. When `choicesplit` consumes a bound EO handle, it verifies that every literal in the handle is still active before splitting.

## Formula operations

### Structural queries

Use these operands in node programs. Guard indices before reading. Formula-dependent queries are unavailable to return hooks.

| Operands | Meaning |
| --- | --- |
| `num_vars`, `clause_count`, `unit_count` | Variable ID bound, stored clause count and separate unit count |
| `clause_len(c)`, `clause_lit(c,j)`, `unit_lit(i)` | Clause width and signed literal access |
| `var_active(v)` | Membership in the active set |
| `var_pos_deg(v)`, `var_neg_deg(v)`, `var_bin_deg(v)` | Positive, negative and binary degrees |
| `lit_occ_count(l)`, `lit_occ_clause(l,i)` | Occurrence count and indexed clause ID |
| `n`, `m`, `lits`, `m2`, `m3`, `m4` | Formula size and counts by width |
| `max_len`, `avg_len`, `a_tot`, `a2`, `fss_deficit`, `m2_eff`, `fl_gate` | Dashboard statistics and failed-literal gate. Use `fl_gate == CLOSED` or `fl_gate == OPEN`. |
| `is_2sat`, `is_horn` | Cached class predicates |
| `depth`, `policy_nodes`, `recent_samples`, `recent_conflict_rate` | Decision depth, visited policy nodes and recent search outcomes |

Both measurements preserve the formula and charge selector cost. A matching cone probe reuses the measured neighborhood. Repeated selector lookups can reuse cached candidates.

| Step | Values available in conditions |
|---|---|
| `measure-cone [hops=0..4] SEED ...` | `cone_vars` counts distinct variables in selected clauses. `cone_clauses` counts selected non-unit clauses. `cone_fraction` divides that count by all non-unit clauses, with zero for an empty denominator. |
| `measure-cut LIT ...` | `cut_components` counts components after structural removal. `cut_largest_component` counts variables in the largest remaining component. |

```text
macro focus = measure-cone hops=1 @top-big-var ; if cone_fraction < 0.25 then fl-local cone hops=1 limit=8 @top-big-var else fl-local cands hops=1 limit=8 @top-big-var
expand-seq if has @top-big-var then focus
```

### Passes and clause operations

`pass t0` runs native Tier 0. Use `normalize` for a programmable recipe. The [interactive operator table](#interactive-commands) lists the operand forms for clause edits, assumptions, substitutions, definitions, resolution and BVA. Manual branch commands and scoring commands have their own REPL syntax.

`RUP` means assigning the negation of the clause led to a conflict by restriction or unit propagation alone. `TAUTOLOGY` is also accepted. `T0_VERIFIED` means the stronger T0 reduction found a contradiction after propagation stalled. `UNVERIFIED` means neither test proved redundancy. Strict mode refuses the last two. Without `--rup`, an unverified edit can change the problem. `rup_cost` reports the verification cost already included in the opening cost.

`add-clause --rup-scratch LO..HI` and `add-clause --rup-table NAME LO..HI` read a variable-length slice of signed DIMACS literals (skipping `0` sentinels, up to 4,096 elements) and verify it with the kernel RUP checker. Rejected `--rup*` clauses bill RUP verification work and return a recoverable `not_rup` target error for `try add-clause --rup-table conf 0..len - 1 else noop`.

A slice that spans more than 4,096 positions fails before filtering. `del-clause --rup CID` also supports recovery on refusal. Use strict verification when preserving the problem is required. A single assumption explores only a restriction. To reason about every alternative, schedule a complete partition.

### Local failed-literal probing

```text
fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]
```

`fl-local` runs depth-1 failed-literal probing (including backbone units, equivalences, transient HBR, 3-clause case-split deductions, and transient binary SCC) anchored to one or more seed variables/literals or `@selectors` (e.g., `fl-local cone @top-sim-eq`, `fl-local cands hops=0 @top-bal-var`). It works directly in the REPL and inside `seq`, `eval-seq`, Solo macros, `if`, and `while`, with full `UndoStack` SAT witness lifting.

- **Candidate-scoped (`cands`, default):** Expands `hops` BFS hops from the seeds (default `hops=1`, `0..=4`), ranks active non-unit neighborhood variables with binary degree `> 0` by `(hop_dist asc, bin_deg desc, var asc)` up to `limit` (default `16`, `1..=64`), and runs full-formula 2WL UP. Because propagation uses the full formula, `cands` catches distant global cascades triggered by the local seeds while avoiding probing unrelated hubs.
- **Cone-scoped (`cone`):** Extracts the compact induced `hops`-hop sub-formula `C_local ⊆ F` (for `hops >= 1`, all clauses whose variables lie within distance `<= hops`; for `hops=0`, all clauses touching any seed), remaps its variables to `1..=k`, builds 2WL watchlists strictly over `O(|C_local|)` clauses, and passes published units, equivalences and binary clauses to T0 in the original variable numbering. Temporary binary edges stay in the probe graph.
  - **Soundness:** Because `C_local ⊆ F`, any UNSAT refutation, unit, equivalence, or binary clause entailed by `C_local` is globally valid for `F`. Conversely, a satisfying trail on `C_local` never claims `SAT` for `F`.

The following values describe the last completed `fl-local` in the current policy node. Nested macros share that node. Probe and measurement values start at zero in each child. Values are snapshots and persist across intervening steps. Measure again after changing the formula when current coverage matters.

| Metric | Meaning |
|---|---|
| `probe_selected`, `probe_candidates`, `probe_polarities` | Candidates selected, actually probed, and polarities attempted |
| `probe_forced`, `probe_conflicts`, `probe_equivs` | Unit deductions, failed literals, and equivalences |
| `probe_transient_bins`, `probe_published_bins`, `probe_bins` | Temporary, published and materialized binaries |
| `probe_cost` | Solver cost charged by the operation, excluding seed selection |
| `probe_lits_removed` | Nonnegative drop in input literals, counting all remaining literals on terminal results |

| Metric | Scope |
|---|---|
| `recent_probe_calls` | Number of completed local probes in the window, up to 32 |
| `recent_probe_conflicts` | Failed literals found in those calls |
| `recent_probe_forced` | Unit deductions from those calls |
| `recent_probe_cost` | Solver cost of those probes, excluding selector and history work |
| `recent_probe_lits_removed` | Sum of nonnegative drops in literal count |

The window follows execution order across nested macros, children and siblings. It includes the most recent `fl-local` as soon as that operation finishes, including calls with no candidates. A full window drops the oldest call. All five values start at zero for a fresh evaluation. A policy that stops probing completely will retain its previous window. Allow periodic retries, for example with `depth % 4 == 0`. The separate `probe_*` metrics describe the last call in the current node.

### Speculative execution

`probe { STEPS }` isolates formula changes. It saves the formula, undo data, generation, bindings, candidate, occurrence and selector caches, metrics and histories. The parent regains these on return. Updates to outer integer locals (`set name = value`) and `scratch[]` writes can carry observations out; `int` declarations inside `probe` remain scoped to the probe. Consumed fuel remains spent.

- Nested probes, `eval-var`, recursive partitions, `solve`, `solve-leaf` and `restart` are forbidden.
- Persistent `set` (`path.*`, `search.*`, `table.*`) and `decay` are forbidden. Use `set local = value` or `set scratch[i] = value` for telemetry.
- `probe_status` is 1 for SAT, −1 for UNSAT and 0 for open. `probe_lits_after`, `probe_m_after`, `probe_m2_after` and `probe_n_after` describe the open residual and are zero for terminal outcomes.
- A lifted witness that verifies against the unrestricted parent can end the parent with SAT. A contradiction under an assumption does not refute the parent.

```text
macro look = let p = @top-var ; if active p then { probe { assume p } ; set search.result = probe_status }
```

### Candidate assignments

`try-model scratch LO..HI` and `try-model table NAME LO..HI` verify a complete assignment. Positive values mean true. Success terminates with SAT. Failure records `model_unsat` and `model_first_unsat` (−1 when only units failed) and raises `unsat_model`.

Initialize with `candidate-init scratch LO..HI` or `candidate-init table NAME LO..HI`. Supply exactly one value per variable in ID order. Positive is true. Pilot copies the values, indexes occurrences and counts satisfied literals. `candidate-flip v` updates affected clauses and leaves the source array alone. `candidate_value(v)` returns 0 or 1. `candidate_break(v)` counts clauses that would become unsatisfied and `candidate_make(v)` counts clauses that would become satisfied.

`candidate_unsat` counts unsatisfied clauses and units. For `0 <= i < candidate_unsat`, `candidate_unsat_clause(i)` returns a clause ID or `-1-u` for unit index `u`. Decode a negative ID with `unit_lit(-1 - id)`. Order can change on each flip. A formula change invalidates the candidate. A probe has private state. Only `candidate-verify` performs the final full check and accepts a candidate as SAT. A failed check raises recoverable `unsat_model`.

**Candidate bounds.** Both endpoints of a `try-model` slice must be valid array indices in 0–1,048,575. Reversed ranges and overflowing inclusive lengths fail before allocation.

A bounded local search can leave an open node. Follow it with a complete policy if a decision is required.

```text
macro walksat = int seed = 42 ; for v = 1..num_vars do { set seed = hash(seed + v) ; set scratch[v] = seed & 1 } ; candidate-init scratch 1..num_vars ; for step = 1..800 do { if candidate_unsat == 0 then candidate-verify else { int cid = candidate_unsat_clause(0) ; int pick = 0 ; if cid < 0 then set pick = lit_var(unit_lit(-1 - cid)) else { int best = 9999999 ; for j = 0..clause_len(cid) - 1 do { int v = lit_var(clause_lit(cid,j)) ; int score = candidate_break(v) - candidate_make(v) ; if score <= best then { set best = score ; set pick = v } } } ; candidate-flip pick } } ; try candidate-verify else noop
```

### Symmetry

`sym-break 1:2` proposes swapping variables 1 and 2. List disjoint cycles using colon-separated IDs within each cycle. Pilot verifies the signed clause multiset before adding a lex-leader prefix. Every subsequent symmetry must hold on the modified formula.

`sym-break` accepts optional flags before the cycle list in any order:

* `blocks=COUNTxSTRIDE` repeats the template cycle(s) `COUNT` times, shifting every variable ID by `b * STRIDE` for `b = 0..COUNT`.
* `skip=K` (requires `blocks=`) rotates the block order so blocks `K..COUNT` come first and `0..K` come last. All `COUNT` blocks are still permuted and verified, while `prefix=` compares the unskipped blocks first.
* `mode=compact` enforces the zero-helper-variable binary-exclusion encoding. If `prefix=` is omitted, Pilot caps the comparison prefix to `min(pairs, 8)` after verifying the full permutation. A missing binary exclusion `-x -y` is recoverable with `try`. An explicit compact prefix above 8 is an argument error.
* Specify each option once, including `mode=auto`. Pilot checks the available variable count and offset arithmetic before streaming the block offsets. Impossible expansions and duplicate options are argument errors.
* Out-of-range `prefix=` values fail fast during argument validation before running multiset verification.

`sym-break [mode=compact|auto] [prefix=K] [limit=L] auto` (default `limit=32`, range `1..=256`) deterministically discovers verified direct transpositions (locally pre-filtered in $O(\deg)$), uniform-stride and contiguous $k$-cycles ($3 \le k \le 8$, e.g., 3-color cycles on Schur/VdW/Grötzsch and cyclic pigeon shifts on PHP), uniform-stride block involutions, intra-block mirrors (N-Queens), and block-reversal mirrors (palindromic VdW reversal), verifying every candidate against the exact sorted clause multiset before emitting lex clauses. If no verified symmetry is found within `limit`, it returns recoverable target error `no_symmetry` (use with `try sym-break auto else noop`).

`sym-chain [mode=compact] blocks=ROWSxSTRIDE [leave=N] CYCLE` accepts one ordered list of distinct first-block IDs, such as `1:2:3:4`, or an inclusive contiguous range such as `1..10`. A cycle contains at most 4096 IDs. The default leaves three columns. Choose a positive leave count smaller than the cycle length.

Each stage uses the first remaining ID as an anchor. While more than eight alternatives remain, Pilot verifies single swaps with prefix 1. It then verifies one cycle through the remaining alternatives with a prefix of at most eight and runs `pass t0`. The next stage advances by one block and drops the leading ID. The final residual still needs a decision policy such as `solve-leaf` if it fits the leaf limit.

Every permutation is checked against the current formula. Pilot also checks explicit binary exclusions and uses no helper variables. A mismatch can enter `try` recovery. Completed preceding transformations remain visible. A cutoff or fuel stop cannot turn partial work into a proof. Inspect `expanded` for the concrete instructions.

## Normalization

`normalize [track] [cached[=FIELDS]] STEP` executes one recipe on a private blackboard. A helper names a sequence in this restricted instruction set. For example, repeat sweeps until stable before running SCC analysis.

```text
macro round = fixpoint compact ; scc
macro reduce_policy = normalize track cached fixpoint round
eval-seq reduce_policy
```

| Instruction | Effect |
|---|---|
| `compact` | Sweep the formula once. Apply known units and signed equivalences, simplify clauses, deduplicate binaries, materialize published pairs, detect complementary binary patterns and record model lifts. Newly discovered facts can affect clauses already visited. |
| `compact plain` | Perform the same sweep with complementary-pair inference disabled. Unit simplification, equivalence substitution and deduplication still run. |
| `scc` | After a stable sweep, inspect binary implications with Tarjan's algorithm. Detect contradictions, publish signed equivalences and return a lifted model when the residual is entirely binary. Skip graph construction if there are no binaries. |
| `fixpoint STEP` | Execute at least once. Repeat while the most recent primitive published facts that still need compaction. The convergence signal is the blackboard epoch, independent of the formula fingerprint. |
| Named recipe macro | Sequence these instructions on the same board. Use ordinary parameterless macro names inside the recipe. |

### Choose an SCC action

| Step | Effect |
|---|---|
| `scc solve` | Decide a binary residual without publishing equivalences. Skip mixed inputs. Without caching, checking eligibility incurs clause visits. |
| `scc equiv` | Check for conflicts and publish equivalences. Leave model construction to another step. |
| `scc` | Keep the combined behavior. |

All three use the SCC cost row. Each call increments one of `scc_models`, `scc_conflicts`, `scc_skipped` (no graph), `scc_idle` (graph without publications) or `scc_productive` (new facts, search continues). A guard that bypasses the step makes no call. Prefix each with `recent_` to query the rolling window populated by `track`. The probing profile reports aggregate outcomes.

Normalization guards support `not`, `and`, `or` and numeric expressions with `+ - * / %`. Use spaces around operators. Boolean evaluation short-circuits from left to right. Each evaluated comparison charges for operands, arithmetic, comparison and any scans. Nonfinite arithmetic fails. For example, `residual_all_binary == 1 or big_acyclic == 0` avoids the graph check on binary inputs.

### Select only the fields you read

Write `normalize`, optional `track`, optional cache selection, then the recipe. Combine selections with commas and no spaces.

| Option | Available after stable compaction | Maintenance |
|---|---|---|
| `cached=binary` | `residual_all_binary` | One flag updated for each emitted clause |
| `cached=lengths` | `residual_m2`, `residual_m3`, `residual_long`, `residual_all_binary` | Three length counts, no active bitmap |
| `cached=active` | `residual_n` | Active-variable bitmap and distinct count |
| `cached` or `cached=active,lengths` | All five fields | Both sets of costs |

The latest normalization replaces the previous snapshot. Evaluating an unavailable residual field fails in recipe and outer policy expressions. A measured zero remains valid. A short-circuited operand is never read. For example, after `normalize cached=binary fixpoint compact`, use `n` for an ordinary scan or add `active` to the selection before reading `residual_n`.

### Metrics and history

| Metrics | Interpretation |
|---|---|
| `compact_rounds`, `compact_cost` | Number and aggregate solver cost of compact sweeps, including plain sweeps |
| `compact_units`, `compact_equivs` | New publications during compaction, excluding initial input units |
| `compact_removed` | Sum of positive decreases in literal count over sweeps |
| `scc_calls`, `scc_cost` | SCC instructions and solver cost, including fast exits without binaries |
| `scc_units`, `scc_equivs` | New publications from SCC analysis |

`last_compact_cost`, `last_compact_removed`, `last_compact_units` and `last_compact_equivs` describe the latest sweep. `last_scc_cost`, `last_scc_units`, `last_scc_equivs` and `last_scc_productive` describe the latest SCC call.

### Check implication graph viability

`big_dual` counts variables with both signs in binary clauses. `big_acyclic` returns 1 when no such variable exists. Each literal on a directed cycle needs both incoming and outgoing implications, which require opposite signs of its variable in the binary clauses. The check returns 0 as soon as it finds both signs. **Zero means inconclusive.** Neither metric builds a graph. They inspect binary clauses and use one byte of flags per variable plus the index-zero slot. Both are also ordinary policy operands.

### Track recent productivity

`normalize track` records the last 32 SCC instructions in DFS order across nodes and completed siblings. Plain `normalize` reads the same history without adding samples. History starts empty per evaluation and survives disk replay. `recent_scc_calls` is the window length. The sums are `recent_scc_cost`, `recent_scc_equivs`, `recent_scc_units` and `recent_scc_conflicts`.

| Metric | Meaning |
|---|---|
| `recent_scc_attempts` | Alias for `recent_scc_calls`, including skips |
| `recent_scc_graphs` | Attempts that actually traversed a graph, including idle traversals |
| `recent_scc_graph_cost` | SCC cost for those traversals alone |
| `nodes_since_scc` | Difference in DFS policy node indices since the last tracked graph |
| `cost_since_scc` | Solver plus selector cost elapsed since that graph finished, including its history write |
| `recent_scc_models` | Attempts that found a model |
| `recent_scc_skipped` | Attempts that skipped graph traversal |
| `recent_scc_idle` | Traversals with no publications or decision |
| `recent_scc_productive` | Attempts publishing facts and continuing search |

Add a literal width from 1 through 32 to any `recent_scc_*` metric. For example, `recent_scc_equivs(4)` counts equivalences on the newest four attempts and `recent_scc_graph_cost(8)` sums graph work within the newest eight attempts. A skip occupies a slot. A partial window uses every available sample up to the width. No samples give zero. Unqualified metrics retain their previous meaning and cost.

Before the first tracked graph both clocks measure from search start. Skips occupy history slots and leave the clocks running. For example, `if recent_scc_idle(8) >= 6 then compact else scc` inside a recipe avoids a repeatedly idle traversal.

## Search

### Exits and recursive decisions

| Instruction inside a program | Behavior |
|---|---|
| `split LITERAL recurse NAME` | Evaluate a complete two-way literal partition. Apply the named macro in each nonterminal child. Use a signed literal or a single-literal selector. |
| `eqsplit` / `xorsplit` / `clausesplit ... recurse NAME` | Evaluate a complete two-way structural partition (equivalence, k-XOR parity, or semantic clause cut) and recurse into `NAME` on both children. |
| `choicesplit SELECTOR [order=MODE] recurse NAME` | Explore one child per member of a verified exactly-one group. See [value ordering](#choose-the-order-of-a-multiway-split). |
| `solve-leaf` | Use the exact bit solver on up to 22 active variables. This explicit instruction works independently of the native solver's leaf threshold. Larger residuals produce an error. |
| `solve` | Hand the current formula to the configured native solver. |
| `eval-var LITERAL` | Make one partition and use the native solver on its children, in native mode. |
| `solve-2sat`, `solve-horn` | Decide the corresponding class or raise a recoverable target failure. |
| `restart` | Discard the current frontier and start the root policy again. |

A taken search instruction transfers control to the node driver immediately, even inside a helper or loop. Remaining statements and guards are skipped. Untaken instructions have no effect. Ordinary macro calls share the formula. Helper calls use fresh integer locals and the enclosing execution allowance. A recursive branch starts a fresh program in a child. The child may run a different named macro. Its fuel allowances are fresh, while the work budget belongs to the entire evaluation. If a program ends without a decision, split or explicit solver instruction, native mode solves the residual and Solo leaves it open.

The `depth` condition metric counts decisions from the original root, including the starting depth of a replayed frame. The following hybrid policy lets Pilot control the first six levels and delegates deeper nodes.

```text
macro decide = if m2 > 0 then split @top-wave-var recurse hybrid else split @top-var recurse hybrid
macro hybrid = pass t0 ; if depth >= 6 then solve else decide
eval-seq hybrid
```

A signed literal chooses the first polarity. `eqsplit V1 V2` partitions equality and inequality. `xorsplit V1 V2 [V3 ...]` partitions parity. `clausesplit L1 ...` separates a clause from its falsifying cube. Each takes `recurse NAME [after HOOK]`. Use a guard or fallback if discovery can return no target.

### Choose the order of a multiway split

Use `choicesplit SELECTOR [order=MODE] recurse NAME`. The selector must identify a verified exactly-one group. All modes preserve every signed choice and use the original literal order for ties.

| Mode | First child |
|---|---|
| `natural` (default) | First literal in the group's canonical order |
| `reverse` | Last literal, then the rest in reverse |
| `degree` | Variable with the most occurrences across both signs |
| `least-constraining` | Literal with the fewest occurrences of its complement, a proxy for the number of clauses shortened by setting it true |

### Cube covers

- `cubesplit @split:<rule> recurse NAME [after HOOK]` exposes all native multi-literal splitters (`@split:sp-cube4`, `@split:sp-tau4`, `@split:beam2-tau4`, `@split:big-ms`, etc.) directly as $d$-way cube partitions.
  - `cubesplit L1 ... | L2 ... recurse NAME [after HOOK]` accepts arbitrary user-constructed cube covers (up to 16 cubes, 12 distinct variables; supports `let` bindings and `@selectors`) and verifies exhaustiveness (`F |= K_1 \/ ... \/ K_d`) with a metered DPLL + RUP kernel verifier (accepting both pure tautologies like 2-ply covers and RUP-entailed covers like Monien–Speckenmeyer). Incomplete covers return recoverable `incomplete_cover`.

A native partition queues the full result, including partitions wider than 64 children. MS siblings share a clause and expand prefixes on demand. Traversing all prefixes can take quadratic work in clause width.

### Compact components

`factor recurse NAME [after HOOK]` splits `F` into pairwise variable-disjoint connected components preserving original variable IDs `1..=num_vars`, sorted smallest-first. Pilot solves components iteratively on an AND–OR stack: each SAT component merges its disjoint variables into the parent witness (discarding inner OR-siblings), and any UNSAT component immediately short-circuits the entire AND-group without visiting remaining components. Returns recoverable `single_component` if `F` has $\le 1$ component.

`component_count` (alias `components`), `largest_component_n` and `largest_component_lits` share the decomposition with `factor`. The two maxima are independent. Units contribute to connectivity and size.

```text
macro part = solve-leaf
eval-seq if component_count > 1 and largest_component_n <= 14 then factor compact recurse part else pass t0
```

`factor compact recurse NAME [after HOOK]` numbers each component from 1 in ascending parent ID order. Pilot lifts the witness back through each enclosing component. Ordinary `factor` retains parent IDs. Inside compact children use `original_var(v)` to index a shared table by root variable and `local_var(v)` to translate back. Both compose nested component maps. A positive ID absent from a compact map yields zero. The maps describe component renumbering only. Newly introduced auxiliary variables have no guaranteed root identity.

**Component feedback.** A component's own hook can see a successful witness. A hook above the AND group sees success only after all required components succeed. If a later component refutes the group, the parent receives `last_child_conflict == 1`. An unfinished child still sends no completion hook.

### Restart

`restart` aborts the current DFS/AND–OR frontier (`stack`, `visits`, `and_stack`, `path.*`, `path_depth`), preserves `table.*`, `search.*`, and cumulative work, and restarts cleanly from the root policy (capped at `1,024` restarts per run; `.pilotcp` checkpoints record `root_prior` for exact post-restart replay).

Set a persistent guard before restarting so the next root invocation can take another path.

```text
macro descend = if active-at-most 14 then solve-leaf else split @top-var recurse descend
macro start = if get(search.started) == 0 then { set search.started = 1 ; restart } else descend
eval-seq start
```

## Return hooks

Append `after NAME` to a recursive `split`, `eqsplit`, `xorsplit`, `clausesplit` `choicesplit`, `cubesplit` or `factor`. The named hook runs once on return from each decided child, including immediate conflicts. Inner returns run first. On an early SAT exit the successful path unwinds. Unvisited siblings, partial children and unresolved subtrees do not generate completion updates.

The hook uses Pilot statements and can call ordinary helpers. Helpers may recurse. A failed hook discards its writes to registers and tables. Search scheduling is unavailable. The default shared allowance is 65,536 operations per return. Read path state but do not write it. Formula inspection is unavailable.

Use `after NAME(E1,E2,...)` to capture integer expressions once, from left to right, when scheduling. A hook accepts read-only entry integers. All siblings receive the same captured values and each return has fresh locals and scratch. Search memory is read live on return.

```text
macro report(saved) = {
  set search.total = get(search.total) + saved ;
  set search.calls = get(search.calls) + 1
}
macro child = solve-leaf
macro parent = { int x = 6 ; split 1 recurse child after report(max(x,2)+1) }
```

| Metric | Meaning |
|---|---|
| `last_child_cost` | Solver and selector cost from restriction through the subtree, including nested hooks and excluding this return's hook |
| `last_child_nodes` | Change in solver-reported search nodes over the subtree. An immediate conflict can use zero nodes. |
| `last_child_removed` | Input literals removed by the initial branch restriction, clamped at zero |
| `last_child_conflict` | 1 for a refuted child, 0 for a successful child |
| `last_child_depth` | Child depth relative to the evaluation root |
| `last_split_imbalance` | Absolute gap in restricted input literal counts for the second child of each consecutive sibling pair, zero on the first |

Use `last_child_solver_cost`, `last_child_selector_cost`, `last_child_leaf_cost` and `last_child_scc_cost` for attribution. `last_child_equivs`, `last_child_splits` and `last_child_leaf_calls` report activity. `path_depth` counts edges. `path_lit(d)` is zero on a nonliteral edge. Read `last_child_lit` and `last_child_var` for a completed literal decision.

Use zero-based depth `d` from the root edge and zero-based offset `j`. Read `path_kind(d)`, `path_cube_len(d)` and `path_cube_lit(d,j)` inside a child. In an `after` hook the parent path has been restored. Use `last_child_kind`, `last_child_cube_len` and `last_child_cube_lit(j)` for the completed edge. JSON `registers` includes `last_child.kind` and `last_child.cube`. Invalid indices raise an error. Guard reads with a length test.

| Kind | Decision | Signed DIMACS literals |
| --- | --- | --- |
| 0 | No completed child | Empty |
| 1 | Literal or choice | One literal |
| 2 | Cube, including MS | All assumptions in order |
| 3 | Component | Empty |
| 4, 5 | Equality, XOR | Empty |
| 6 | Clause | Negated literals on the falsifying edge, empty on the added-clause edge |

### Learning from conflicts

This activity policy increments the variable on a refuted edge and periodically decays the entire table. A tie selects the smallest active variable. The threshold protects the empty case before the reduction.

```text
macro bump = if last_child_conflict == 1 and last_child_var > 0 then { set table.act[last_child_var] = table.act[last_child_var] + 100 ; set search.conflicts = get(search.conflicts) + 1 ; if get(search.conflicts) % 4 == 0 then decay table.act 3/4 }
macro activity = pass t0 ; if active-at-most 12 then solve-leaf else { int pick = argmax_active(act) ; split {pick} recurse activity after bump }
eval-seq activity
```

### Subtree ticks

In a completed child's return hook, read `last_child_ticks` (or alias `last_child_work`) to obtain the completed child subtree's `Work.ticks` delta. For example, run this on a formula with active variable 1 and leaf-sized children:

```text
macro child = solve-leaf
macro learn = set search.ticks = last_child_ticks
eval-seq split 1 recurse child after learn
registers
```

The delta covers solver and policy ticks from entry through the completed subtree, including descendant hooks and excluding the current return hook. Before any return the counter is zero. The JSON `last_child.work` emits `{"ticks": N}`.

## Resource limits

Pilot separately limits logical work, execution and live storage. Compilation has its own source and expansion checks. See [v47 measurements and limits](PILOT_V47.md) for the slot formula and its coverage.

| Command | Effect |
| --- | --- |
| `set-hook-fuel N` | Set a positive operation allowance shared by statements, calls, array growth and stream visits on one child return. Each sibling receives a fresh allowance. |
| `set-hook-fuel` or `set-hook-fuel default` | Show the current allowance or restore 65536. |
| `set-live-slots N` | Tighten the live interpreter limit to 1 through 262144 slots. Raising fuel leaves this limit unchanged. |
| `set-live-slots` or `set-live-slots default` | Show the limit or restore 262144. |

Use the same commands in a batch script. Rust callers can set `PilotConfig.hook_fuel`, `PilotConfig.live_slots`, `flight.control` and `flight.compute`. The slot limit applies to the interpreter's tracked state. The cost includes capacity retained after popping a frame, scores in nested rankings, caller state, pending returns, register and array snapshots, guards, output and reconstruction allowances. A return hook reserves one undo slot on its first write to each search register or table cell. Repeated writes to the same location reuse that slot. Table growth and the hook write trace have separate storage costs. A successful hook releases the undo slots and keeps its writes. A failed hook restores the original values and table lengths, removes newly created registers and tables, and releases the slots. An interrupted probe still holds the parent state. Raising fuel leaves these costs unchanged.

Definitions share 8 MiB including 64 bytes per entry. A replacement must fit alongside the old definition so that rejection preserves the original. One command and one substituted target each have a 1 MiB limit. A scope-copy budget of 16 MiB bounds compilation. See [the resource report](PILOT_V47.md#live-space-and-measurement) for the formulas, measured boundaries and coverage limits. Replaying an older checkpoint can fail admission under the stricter storage checks. A storage refusal does not select the fallback arm of `try`.

```text
fn down(x) = x == 0 ? 0 : 1 + down(x-1)
set-live-slots 64
eval-seq int x = down(1000)
set-live-slots default
eval-seq set search.ok = down(10)
registers
```

The first evaluation reports the requested and available slots. The second writes 10. Storage errors, arithmetic errors and hook exhaustion bypass `try` fallback. A hook that exceeds the default prints `Hook exceeded 65536 operations`. The enclosing evaluation fails. Use a larger allowance for a verified terminating helper.

For ranked selection with K greater than one, the interpreter keeps a heap whose root is the worst retained candidate. If K exceeds 16 or the tuple has more than eight keys, an eligible candidate adds `keys × (1 + floor(log2(retained + 1)))` ticks, where `retained` is the heap size before insertion. Rank one uses lazy prefix comparison. Equal candidates keep their input order.

### Fuel and resuming a Solo run

`set-fuel` prints the current per-node control and compute allowances. `set-fuel CONTROL COMPUTE` accepts integers from 1 through 100000000. `set-fuel default` restores 4096 and 262144. Inspect `remaining_control_fuel` and `remaining_compute_fuel` before optional work. These instruction limits are independent of `fuel-v2` ticks.

```text
set-fuel 5 3
eval-seq for i = 1..8 do set search.x = i ; solve-leaf
checkpoint low
set-fuel default
resume low 100000
audit-work
```

Fuel exhaustion reports `STOPPED` with `control_fuel` or `compute_fuel`. Solo can save this point just like a cost cutoff. Resume uses the larger of the saved and current allowances for each pool. It re-executes the interrupted node from its input. Loop counters, scratch and candidate state inside an interrupted instruction are not serialized. Raise the exhausted limit before resuming. Every v48 checkpoint stores the hook and live storage allowances explicitly, including their defaults. A resume restores both settings and the saved definitions.

| Command | Scope |
| --- | --- |
| `cutoff-cost N` | Combined policy and solver budget |
| `set-max-depth N` | Maximum decisions below the current frame, 1 through 4096, default 256 |

See [budgeted experiments](#run-a-budgeted-experiment) for compatibility settings. Expansion previews and manual transformations ignore scoring caps.

### Run a budgeted experiment

```text
macro fly = pass t0 ; if n <= 14 then solve-leaf else split @top-var recurse fly
cutoff-cost 1000000
eval-seq --model fly
audit-work
```

Start with `blackboard_sat --pilot-solo --json problem.cnf`. A positive cap admits a completed answer at exactly that cost (`ticks <= limit`). A zero cap stops before the first instruction. Over-budget completion gives `CUTOFF` and `complete: false`. Check `complete` before comparing results. In exhaustive mode a prior branch may have a logical witness while the requested traversal remains incomplete.

Use `cutoff-cost` alone to inspect the setting and `cutoff-cost off` to clear it. The `cutoff` command also supports a baseline-relative ratio and sets the same cap. The diagnostic scope is total.

### Read the result

| Field | Meaning |
| --- | --- |
| `accounting_version` | `fuel-v2` |
| `total_work` | Deterministic fuel object `{"ticks": N}` across solver and policy |
| `solver_cost` | The solver contribution (`ticks`). Includes restrictions and downstream solves |
| `selector_cost` | Discovery, policy computation, and hook work (`ticks`) |
| `total_cost` | Combined fuel (`solver_cost + selector_cost == total_work.ticks`) |
| `cutoff_info` | Effective budget, expenditure, overshoot, depth and last operation |
| `policy_profile.costs` | Operation and `macro:<name>` caller attribution. Sum each view separately |

Because `fuel-v2` is a single additive `u64` counter, there is no byte-carry rounding or `stream-carry` adjustment: `solver_cost + selector_cost == total_cost == total_work.ticks` holds identically at every step and depth.

Use `remaining_total_cost` to steer a policy. The old solver and selector remaining-cost names read the same effective cap. Spend on selectors, probes, failed attempts and verification competes with spend on solving. `solver_cost` and `selector_cost` still explain the allocation.

### Interruptions and replay

Pilot v48 uses `fuel-v2` for every run. The operation that evaluates an expression owns its ticks on completion, interruption and failure. The stop handler reports the reason without adding work. The `integer` profile row owns an integer declaration’s expression. An assignment’s `set` row includes the index and value. The `arithmetic` row includes guard operands and each numeric operator dispatched. A comparison costs one tick only after both operands complete. An interrupted operation no longer creates a second `array-reduction` row.

Scalar operations are atomic. Native reductions, leaf calls and several discovery and rewrite kernels finish their current operation before the next budget check. `sum` and active reductions check compute fuel per element. Node-level `decay` processes up to 64 entries between checks. Hooks share their own bounded allowance. A combined cost above the limit takes precedence over a compute stop. The cost limit admits equality.

Run this example with `blackboard_sat --pilot-solo --json tests/v46/u.cnf`.

```text
fn f(x) = x+1
set-fuel 200 5
eval-seq set search.x = +/[1..10](f(_)) ; solve-leaf
checkpoint low
save-checkpoint low low.cp
set-fuel default
resume low 100000
audit-work
```

One compute unit enters the assignment. Two visits and two function calls consume the other four. Each visit, call and addition costs one tick, so the interrupted prefix costs six ticks. The register write never happens in that attempt. The resumed run costs 85 logical ticks, with six replay ticks and 91 physical ticks. A fresh process can use `load-checkpoint low low.cp` followed by `resume low 100000`.

Solo retains completed search progress where a frontier is available. An interrupted opening or final return without a frontier can rerun from the root. Scratch, cursors and incomplete writes are discarded. Each resumed run reports `logical_cost + replay_cost == physical_total_cost`.

### Moving from v47 to v48

All saves use `Pilot-v48-fuel-v2`. To finish an old checkpoint, use the [v47 branch](https://github.com/finitestates/blackboard-sat/tree/exp/v47) with its original inputs. To migrate a policy, rerun the original CNF and script in v48, then create a new checkpoint. Editing an old header cannot recover the missing work. Keep historical results labeled `fuel-v1`. Recompute baselines under `fuel-v2` before comparing costs.

Interpret the work object using `accounting_version`. A tick is a deterministic unit of work, with no conversion to time or bytes.

| Metric | Value immediately before the condition |
| --- | --- |
| `remaining_total_cost` | Remaining work under the tightest cap. Disabled clocks return a large sentinel value |
| `solver_cost`, `selector_cost`, `total_cost` | Cumulative costs including the current prefix |
| `selector_fraction` | Selector cost divided by total cost, initially zero |
| `policy_nodes` | Prior policy invocations, excluding the current invocation |
| `recent_samples` | Number of observations in the current window, up to 32 |
| `recent_conflict_rate` | Fraction of those child visits ending in conflict, initially zero |

The window follows DFS visit order across siblings. An immediate contradiction, terminal UNSAT pass or UNSAT leaf counts as a conflict. A child that splits contributes a nonconflict before either descendant runs. A cutoff before evaluating a pending child leaves that child unobserved. A new evaluation resets history. Resume preserves it. These conditions depend on search outcomes and ticks, so machine timing cannot change their decisions.

### Checkpoint commands

After a Solo cost cutoff, use any of the following. A named snapshot is immutable until replaced. `resume-latest` uses the pending cutoff from the most recent individual evaluation or resume.

```text
checkpoint morning
checkpoints
checkpoint-info morning
save-checkpoint morning morning.pilotcp
resume-latest 1000000
drop-checkpoint morning
```

In a fresh session on the same formula and frame, run the following.

```text
load-checkpoint restored morning.pilotcp
resume restored 100000000
```

Saving replaces the target file. Loading creates or replaces a named snapshot. Dropping a name leaves its file and any pending cutoff intact. Each resume increases every enabled saved cost cap by the supplied amount, measured from the greater of the cap and actual spend. With a single exhausted cap this grants the requested additional work even after an overshoot. Live session settings stay unchanged.

For `eval-seq` and `resume`, `logical_cost` equals `total_cost` and controls admission. On resume, add the previous attempt's cost above the retained frontier to `replay_cost`. With no frontier that entire attempt is discarded. `physical_total_cost` adds cumulative discarded work to logical cost along this checkpoint lineage. Disk checkpoints preserve accumulated replay.

### Witnesses

After SAT, run `model` to print the assignment, `verify-model` to check it again, or `save-model solution.txt` to write a DIMACS `v` line with a terminating zero. Saving replaces an existing file. JSON `model` events contain a signed integer array without the zero. The optional `--model` on `eval-seq` includes the array in the score itself. Without it, check `model_available`. Model access also works after a resumed search and when exhaustive search has found a witness but consumed its budget.

## Experiments

### Parameter grids

```text
macro mix(D,L) = pass t0 ; if n <= L then solve-leaf else choose(D,L)
macro choose(D,L) = if depth < D then split -@top-var recurse mix(D,L) else split @top-var recurse mix(D,L)
set-max-depth 1024
cutoff-cost 200000000
sweep-param mix D=25..125:25 L=14,18,22
eval-seq --model mix(100,22)
```

`sweep-param` takes one assignment for each parameter in any order. Use a constant, a comma-separated list, or an inclusive ascending integer range with optional positive step. The example runs 15 independent trials in declaration order, varying L fastest. A grid is limited to 1,024 calls. All trials start on the same frame with fresh work, history and budgets. A JSON `sweep_param` row includes the concrete `call`, verdict, completion status, solver and selector costs, total cost, policy nodes, native calls and timings. Invalid grids fail before evaluation. An invalid individual trial emits an error identifying the call and the sweep continues. Compare complete results, then run a selected call with `eval-seq` to retain a model or checkpoint. Sweeps leave the previous individual result intact.

Use `sweep-param --budget=COST NAME ...` for an independent cap on each trial. Finite numeric arguments, identifiers and selectors are supported. Keep macro definitions and their uses in one session.

### Portfolios

```text
macro place(R) = pass t0 ; if n <= 22 then solve-leaf else if has @top-bve-var#R then split @top-bve-var#R recurse place(R) else split @top-var recurse place(R)
portfolio place(1):100000000 place(2):200000000 place(3):100000000
```

`portfolio CALL:COST [CALL:COST ...]` tries named policies in order. Each positive integer is a combined solver and selector budget for that attempt. The session's solver, selector and combined limits also apply across the entire command. Each attempt starts with the same formula, fresh history and fresh selector cache. Pilot charges actual work, including any excess from the final atomic operation. A stopped or incomplete attempt allows the next attempt while budget remains.

The first definitive SAT or UNSAT ends the portfolio. Use `verify-model` after SAT. Otherwise the command reports the last attempt's status, or CUTOFF when a session limit blocks another attempt. JSON includes cumulative `solver_cost`, `selector_cost`, `total_cost`, `native_calls` and ordered `attempts` with effective budgets, costs, verdicts and profiles. Policy errors abort the command. Use problem-preserving steps. Each attempted policy obeys the current Solo setting. Use `--keep=INDEX:NAME` for one named Solo cutoff or `eval-seq` for individual resumable search.

`portfolio --keep-tables ...` threads `table.*` and `search.*` across cutoff attempts (without `--keep-tables` resets between attempts by default).

For a grid use `portfolio --stats --keep=2:pick go R=1..2 budget=150,10000` with a parameterized policy `go(R)`. This keeps a resumable cutoff from attempt 2 under the name `pick`. Use `sample-total N` for progress samples and `sample-total off` to disable them.

**Portfolio replay.** With `portfolio --keep-tables --keep=2:pick first:100 second:200`, a cutoff in attempt two saves the registers and tables it inherited. Both `resume` and disk replay can rerun an interrupted opening with those initial values. The retained checkpoint covers the selected attempt. It does not rerun the preceding portfolio.

### Diagnostics

| Command | Question |
| --- | --- |
| `registers` | What state and child feedback survived the run? |
| `fallbacks` | Which recoverable failures selected another arm? |
| `audit-work` | Do reported costs reconcile with the latest evaluation? |
| `inspect-learning fly register=search._1 tail=4` | Which updates affected a register? |
| `trace-policy fly only=guard tail=8` | Which tests selected the latest actions? |
| `diff-policy fly plain align=path count=128` | Where did two policies diverge on corresponding paths? Use `align=residual` to match formulas. |
| `compare-policy full glide` | How do whole policies compare on one frame? |
| `compare-normalize plain compact full` | What did different normalization recipes achieve? |

For `trace-policy` the following filters apply.

* `from` is a zero-based DFS policy node index. `count` selects 1–1024 nodes, default 1024. These options restrict output. The search continues under the session limits.
* `guards=top` (default) omits `policy_guard` and `short_circuit` rows evaluated inside `for` loops so inner computational loops do not flood the 4,096-row trace buffer. Pass `guards=all` to record inner-loop guards as well.
* `only=search` selects the high-level search-tree stream (`node_enter`, `split`, `factor`, `restart`, and `after`), each carrying a structured JSON `"data"` object alongside `"detail"` (`vars`/`clauses`/`lits`/`bins` on `node_enter`, `split_kind`/`branches` on `split`/`factor`, `restart`/`discarded` on `restart`, and `hook`/`child`/`writes` on `after`).
* `only=scc` selects SCC primitives, outcomes and history updates. `only=productive` retains productive outcomes. `only=guard` includes policy and recipe comparisons, short circuits and recipe branches. Exact event kinds such as `primitive`, `history`, `node_enter`, `split`, `factor`, `restart`, `register`, and `after` are also accepted.
* `tail=K` retains the last 1–4096 matching events. Without an explicit node count the tail ranges over the rest of the run. Filtering precedes tail selection. Check `truncated` for omitted ranges or capped output.

### Collections

Build the release solver, then pass CNFs, directories, or repeatable `--replay CNF TRACE` pairs. Directories are searched recursively for `*.cnf`. Each pair selects every distinct recorded node at `--depth` (default 1). Pilot checks every replay hop and the runner checks the target hash. Use `--binary PATH` to select another build.

```bash
python3 scripts/eval_collection.py --policy 'def-or1 @top-er ; pass t0' cases/ > roots.json
python3 scripts/eval_collection.py --policy 'pass t0' --cutoff 1.5x --depth 1 \
    --replay a.cnf a.jsonl --replay b.cnf b.jsonl > children.json
```

Each case gets a fresh JSON session with the chosen `--profile` and `--fl-metric`. The runner measures unbounded autopilot before applying the policy cutoff. The trace locates the starting formula. Both solves use the current Pilot configuration. Selectors resolve again on each intermediate formula. A sample contributes once per input occurrence.

## Interactive commands

Use `help` for the session command list. `mark NAME` records a frame, `marks` lists bookmarks and `goto NAME` restores one. Inside a policy, `probe { ... }` executes a sandbox and `split LITERAL recurse NAME` schedules search. The bare REPL commands `probe` and `split` below have different operands.

### Inspect & Dry-Run (read-only)
| Command | What it does |
| :--- | :--- |
| `status` (`s`) | Reprint the current wavefront dashboard. |
| `cands [K]` | Show what `sp-cube4`, `sp-tau4`, `up-big`, and `big-ms` propose right now, plus the top-$K$ degree variables (default 8) with 1-step `T0` previews for both `+v` and `-v`. |
| `inspect <var>` | List binary neighbors and long-clause counts for `+<var>` and `-<var>`. |
| `probe <l1> [l2 ...]` | Dry-run assuming literals `l1, l2, ...` followed by `T0` (UP + 2-SAT SCC + ELS) **without** changing state; prints `UNDECIDED`/`SAT`/`UNSAT`, `Δn`, `Δm2`, `Δa2`, new `fss_deficit`, and `fl=OPEN/CLOSED`. |
| `registers` | Print the final `path`, `search`, `tables` lengths, and `last_child` summary from the last `eval-seq` or `resume`. |
| `tables` | List every dense `table.NAME[]` populated by the last `eval-seq` or `resume`, with length and non-zero entry count. |
| `table <NAME> [LO..HI] [--nonzero] [--top N]` | Inspect entries of dense table `NAME` from the last `eval-seq` or `resume` (optional inclusive range, `--nonzero` filter, and `--top N` sorted descending by value, `1..=256`). |

### Step Forward / Rewind
| Command | What it does |
| :--- | :--- |
| `pass <name>` | Run one reduction pass (`t0`, `oneway_fl`, `fl`, `fl1`, `dl`, `vivify`, `ssr`, `bve`, `ple`, `autarky`, `xor`, `amo`, `horn`, or `full`). Explicit single passes like `pass fl` **bypass** the FSS gate so you can measure what `fl` would have cost or found in flat water. |
| `split <rule> [idx]` | Commit a built-in pure-`&Formula` splitter (`sp-cube4`, `sp-tau4`, `beam2-tau4`, `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, `vanilla-ms`), enter branch `idx` (default `0`), and save the other branches as siblings. |
| `branch <c1> \| <c2> ...` | Commit a manual disjoint cube partition and enter branch 0 (saving the rest as siblings). |
| `eqsplit <v1> <v2>` | Commit a 2-variable equivalence/parity cut `(v1 == v2) \| (v1 != v2)`. |
| `xorsplit <v1> <v2> <v3>` | Commit a 3-variable XOR parity cut `(v1 ^ v2 ^ v3 == 0) \| (v1 ^ v2 ^ v3 == 1)`. |
| `clausesplit <l1> [l2 ...]` | Commit a semantic clause cut `(F /\ (l1 v ... v lk)) \| F[~l1, ..., ~lk]`. |
| `next` | Pop and enter the next saved sibling branch on the current frame. |
| `ascend` | Walk up the stack to the nearest ancestor frame with remaining siblings and enter its next sibling (preserving `undo`). |
| `path` | Show the full ancestry stack from step 0 to the current frame (`depth`, `label`, `hash`, `n/m/m2`, `fl_gate`, `siblings`). |
| `siblings` | Show explored and remaining sibling branches (with assumption labels) on the current frame. |
| `diff [bookmark]` | Structural diff against `<bookmark>` (or the previous step when omitted): metric deltas, eliminated/new vars, added/removed binaries, new 2-clause equivalences, shortened clauses, BIG triangles/diamonds, and new XOR3 blocks. |
| `undo` (`u`) | Pop back to the previous formula state. |
| `save <path.cnf>` | Export the current formula to a DIMACS file. |

### Counterfactual scoring

| Command | What it does |
| :--- | :--- |
| `autopilot` (`auto`) | Solve the current formula to completion with the configured solver and report `Nodes`, `Splits`, ticks and wall time. |
| `eval-split <rule>` | Evaluate `<rule>` until SAT, exhaustion or cutoff. Use `eval-all on` to keep going after SAT. |
| `eval-var <v>` | Counterfactual 2-way split `[+v] \| [-v]`. |
| `eval-eq <v1> <v2>` | Counterfactual 2-variable equivalence/parity cut `(v1 == v2) \| (v1 != v2)`. |
| `eval-xor3 <v1> <v2> <v3>` | Counterfactual 3-variable XOR parity cut `(v1 ^ v2 ^ v3 == 0) \| (v1 ^ v2 ^ v3 == 1)`. |
| `eval-clause <l1> [l2 ...]` | Counterfactual semantic clause cut `(F /\ C) \| F[~C]`. |
| `eval-branch <c1> \| <c2> ...` | Counterfactual arbitrary manual cube partition. |
| `sweep [K]` | Batch counterfactual: evaluate `autopilot`, `sp-tau4`, `up-big`, `big-ms`, and the top-$K$ degree variables (default 6), ranked by total ticks and ratio vs. `autopilot`. |

### Structural Discovery (read-only)
| Command | What it does |
| :--- | :--- |
| `pairs [K]` | List top-$K$ 3..6-clause co-occurring pairs (inverse-length weighted) (with dominant literal pair for `clausesplit`/`def-or`) and top-$K$ non-adjacent binary-bridge pairs ranked by shared binary neighbors (Zykov `eqsplit` targets). |
| `motifs [K]` (`xors`) | Find 2/4 and 3/4 partial XOR3 triples (printing exact missing clauses for `clausesplit`/`xorsplit`) plus BIG triangle/diamond counts. |
| `wave [--balanced] [K]` | Probe top candidate variables via `T0` and rank single literals (or balanced variables with `--balanced`) by $\Delta\text{fss\_deficit}$ drop toward `fl=OPEN`. |
| `wave-vars [K]` | Balanced cliff-crosser ranking: probes both `+v` and `-v` via `T0`, ranking variables by `(both_open, worst_deficit = max(def(+v), def(-v)))`. |
| `preview-er [K]` | Cheap read-only ER dry-run on top-$K$ co-occurring pairs (`def-or`/`def-xor`), reporting `rewritten_clauses`, `dn`, `dm2`, `d_fss_deficit`, and `fl_gate` without solving. |
| `preview-bva [K]` | Cheap read-only one-sided BVA biclique scan (2- and 3-literal bicliques with $q \ge 2$), ranked by net clause reduction (`matched_clauses` vs. `p + q`). |
| `preview-bridge [K]` (`preview-hbr`) | Cheap read-only bipolar bridge scan (`c_+ >= 1` and `c_- >= 1`), recommending `hbr` vs. `factorize` and reporting exact $\Delta m_{2,\text{eff}}$. |
| `clauses [var\|lit\|--len L\|--limit K]` | List clauses with their `cid` indices (`0..m-1`) for `res-pair` and `del-clause` (default limit 32). |
| `components` | Report connected components of the clause-variable primal graph (`num_components`, `disconnected`, `largest_var_frac`, sizes, sample vars). |
| `cut-check [--t0] <v\|l ...>` | Analyze whether removing variables (or restricting literals + `T0` with `--t0`) disconnects the primal graph. |
| `inspect <var>` | Shows binary neighbors, clause IDs (`pos_bin_cids`, `neg_bin_cids`, `pos_long_cids`, `neg_long_cids`), **and** actual long clauses touching `+<var>` and `-<var>`. |

### Rewriting, Extended-Resolution (ER), Proof & Structural Primitives
| Command | What it does |
| :--- | :--- |
| `add-clause [--rup] <l1> [l2 ...]` | Check and add a clause. Use `--rup` to require strict reverse unit propagation or a tautology. |
| `del-clause [--rup] <cid>` | Check redundancy against the remaining formula before deleting the clause. Use `--rup` to require strict RUP or a tautology. |
| `res-pair <cid1> <cid2>` | Resolve two clauses on their unique complementary pivot literal without global BVE blowup (reports `UNSAT` on empty resolvent). |
| `hbr [<l1> <l2> \| all [limit]]` | Apply targeted Hyper-Binary Resolution on `(l1, l2)` or globally across 3..6-clauses (up to `limit`, default 256). |
| `bridge <l1> <l2>` | Bipolar bridge compression: emits explicit HBR when $c_+ c_- \le c_+ + c_-$, else factorizes through one-sided ER variable `z => (l1 v l2)` with `(~z v u)` binaries. |
| `assume <l1> [l2 ...]` | Commit a single-branch literal restriction (no siblings), automatically reporting `autarky=true/false`. |
| `subst <v> <lit>` | Commit a single-branch variable substitution $x_v := \text{lit}$ (no siblings). |
| `def-or <l1> <l2>` | Commit Tseitin ER definition $z \leftrightarrow (l_1 \lor l_2)$ and rewrite clauses containing $\{l_1, l_2\}$. |
| `def-or1 <l1> <l2>` | Commit one-sided ER OR ($z \Rightarrow l_1 \lor l_2$): rewrites clauses containing $\{l_1, l_2\}$ to $z$ and appends only `(~z v l1 v l2)` (omitting redundant definitional binaries so `m2` / `fss_deficit` is not spoofed). |
| `def-and <l1> <l2>` | Commit Tseitin ER definition $z \leftrightarrow (l_1 \land l_2)$ and rewrite clauses containing $\{\neg l_1, \neg l_2\}$ to $\neg z$. |
| `def-xor <v1> <v2>` | Commit Tseitin ER definition $z \leftrightarrow (v_1 \oplus v_2)$ and compress matching XOR-pair clauses `(v1 v v2 v R) /\ (~v1 v ~v2 v R) -> (z v R)` (and odd pairs to `~z v R`). |
| `def-ite <c> <t> <e>` | Commit 3-input ER multiplexer $z \leftrightarrow \text{ITE}(c, t, e)$ and compress matching ITE-pair clauses `(~c v t v R) /\ (c v e v R) -> (z v R)` (and `~t`/`~e` pairs to `~z v R`). |
| `bva <l1> <l2> [l3 ...]` | Commit one-sided Bounded Variable Addition (Manthey–Heule–Biere) replacing all complete biclique clauses $L \times R$ (including duplicates) with `(~z v l)` and `(z v R)`. |
| `fl-local [cands\|cone] [hops=H] [limit=K] <v\|lit\|@sel> [...]` | Locally-scoped depth-1 failed-literal probing (candidate-scoped on `F` or compact induced `hops`-hop cone `C_local ⊆ F`). |
| `resolve <v> [max_res]` | Commit manual single-variable Davis-Putnam / BVE elimination of `<v>` (default cap `2048` resolvents). |
| `xorsplit <v1> <v2> [v3 ...]` | Generalized $k$-XOR parity partition ($k \ge 2$): exact clauses for $k=2,3,4$ (`WatchedXor`-compatible); Tseitin 3-XOR chain for $k \ge 5$. |
| `card-split <l1..lk> <= <b>` | Cardinality partition ($\sum l_i \le b \mid \sum l_i \ge b+1$) using direct pairwise encoding for small `b=1` or triangular Sinz sequential counters. |
| `seq <c1> ; <c2> [; ...]` | Commit a multi-step macro chain onto the undo stack. See [selectors](#selectors). |

### Extended Counterfactuals, Live Knobs & Broad Sweeps
| Command | What it does |
| :--- | :--- |
| `eval-pass <name>` | Read-only counterfactual: apply `pass <name>` (bypassing FSS gate) + `autopilot`, reporting `pass_cost + downstream_cost`. |
| `eval-add-clause`, `eval-del-clause`, `eval-res-pair`, `eval-hbr`, `eval-bridge`, `eval-assume`, `eval-subst` | Read-only counterfactuals for each proof/structural/restriction operator above. |
| `eval-def-or`, `eval-def-or1`, `eval-def-and`, `eval-def-xor`, `eval-def-ite`, `eval-bva`, `eval-resolve` | Read-only counterfactuals for each ER/BVA/rewriting operator above. |
| `eval-xor <v1> <v2> [v3 ...]` | Read-only generalized $k$-XOR parity split counterfactual (alongside `eval-xor3`). |
| `eval-card <l1..lk> <= <b>` | Read-only cardinality split counterfactual ($\sum l_i \le b \mid \sum l_i \ge b+1$). |
| `eval-seq [--model] STEPS` | Evaluate a node program and its search without committing the frame. Native mode can finish an open residual. Solo reports it as open. |
| `set-split [rule]` | Show or live-override the active `SplitRule` (`sp-cube4`, `up-big`, `sp-tau4`, `big-ms`, etc.) inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `set-fl-reach [R\|off\|default]` | Show or live-override the active FSS `fl` gate reach inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `set-fl-metric [raw\|effective]` | Show or live-switch the FSS `fl` gate metric between raw `m2` (`raw`, default) and the filtered directed Molloy–Reed estimate `m2_eff` (`effective`; also `--fl-metric raw\|effective` on the CLI). |
| `set-ladder [spec\|default]` | Show or live-override the active reduction ladder spec inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `set-leaf-limit [N]` | Show or live-override the active `bit_leaf_solve` limit (`0..=22`) inside the current pilot session (clears cached per-hash cutoff baselines on change). |
| `eval-all [on\|off]` | Toggle evaluating **all** branches on SAT formulas (disables short-circuit branch-order bias; also `--eval-all` CLI flag). |
| `profile [auto\|full\|in-tree\|low]` | Show or override the reduction profile (`auto` uses `full` at root `depth=0` and exact `in-tree` `SubtreeFlags` at replayed mid-search nodes and child branches; also `--profile` CLI flag). |
| `cutoff [off\|<cost>\|<R>x]` | Set a cooperative tick cutoff (absolute cost or multiplier of the current formula hash's `autopilot` baseline, with the same active reduction flags, e.g. `cutoff 1.5x`) to abort losing `eval-*`/`sweep` counterfactuals early with `verdict=CUTOFF` (also `--cutoff <cost>` CLI flag). |
| `sweep-ops [K]` | Broad operator discovery sweep ranking `autopilot`, built-in splitters, top-$K$ vars, co-occurring & binary-bridge `eqsplit`/`clausesplit`, partial-XOR3 `xorsplit`/`clausesplit`, and `def-or`/`def-xor` by tick cost. |
| `explain [auto\|<rank>\|<op> ...]` | Pass-level attribution and decisive-pass breakdown (`fl:unsat`, `t0:unsat`, `leaf:unsat`, etc.) using an in-memory Observatory trace. Supports `auto`, sweep `<rank>`, and direct operator forms including all new primitives. |
| `apply <rank> [branch_idx]` | Commit ranked move `#<rank>` (1-based) from the last `sweep`/`sweep-ops` directly on the current formula state (entering `branch_idx`, default `0`, for branching moves). |

### Comparison and proof semantics

- The JSON explanation for a move reports `comparable=false`, `saved_percent=null` and `delta_cost=null` for a cutoff, a verdict mismatch, a zero baseline, or incompatible work such as exhaustive SAT against first-model search. Individual pass counts remain available. Missing BVA matches and malformed definitions produce command errors.
- Pilot stores relative cutoff baselines by full formula fingerprint and active search flags. A new profile or changed solver setting clears stale comparisons. If `cutoff` reports a null effective budget, run `auto` on that frame before evaluating with a multiplier. Absolute budgets work immediately.

### Native leaf threshold

Start Pilot with `--leaf-limit 22` on a small CNF. The native solver normally runs root reduction before considering the leaf solver. Enable the shortcut to try the bit solver first when the root fits the configured limit.

```text
set-root-leaf off
auto
set-root-leaf on
auto
eval-seq solve-leaf
```

The equivalent command-line experiment is `blackboard_sat problem.cnf --root-leaf --leaf-limit 22 --verify --stats`. The shortcut is off by default. Zero disables automatic leaf selection. Larger roots follow the existing search path. An explicit `solve-leaf` in a policy still uses the hard cap of 22 regardless of the native limit. Switching root mode clears the cached cutoff baselines and sweep rankings, so run `auto` again before applying a relative cutoff.

## Implementation map

| Subject | Source |
| --- | --- |
| Statement parsing and execution | [AST](src/pilot/program/ast.rs), [interpreter](src/pilot/program.rs), [parameters](src/pilot/params.rs) |
| Expressions, storage and hooks | [Integer evaluator](src/pilot/program/control.rs), [memory](src/pilot/memory.rs) |
| Discovery and transformation | [Selectors](src/pilot/selectors.rs), [steps](src/pilot/steps.rs), [symmetry](src/pilot/symmetry.rs) |
| Specialized operations | [Normalization](src/pilot/program/normal.rs), [candidate state](src/pilot/program/extra.rs), [polynomial exits](src/pilot/program/poly.rs) |
| Search and persistence | [DFS](src/pilot/search.rs), [checkpoints](src/pilot/search/checkpoint.rs), [REPL](src/pilot/repl.rs) |

## Reversible Pilot

Run `blackboard_sat --reversible-pilot FILE.cnf PROGRAM [--model]`. Exit codes are 10 for SAT, 20 for UNSAT and 2 for errors. In Rust, use `pilot::ReversiblePilot::compile(source)` followed by `solve_into(&formula, &mut model, &mut stats)`. The model has one slot per declared variable plus slot zero. The caller can reuse the compiled policy. This mode does not load or write normal Pilot checkpoints.

The program is a sequence, optionally preceded by one macro definition per line. A recursive target of `rec` repeats the entry sequence. The following policy counts child returns and tries both polarity and multiway splits.

```text
macro done(v) = set search.returns = get(search.returns) + 1 ; set table.visits[v] = table.visits[v] + 1
if n <= 22 then solve-leaf else {
    try choicesplit @tightest-eo order=degree recurse rec after done(0)
    else split @top-jw recurse rec after done(1)
}
```

- **Control.** Use `if`, `else`, `while`, `for`, `repeat`, `loop`, `break`, `continue`, `return`, `try`, `restart`, integer locals and selector bindings. The interpreter shares the Pilot statement parser, checked integer evaluator and Iverson reduction cursors. `set`, `get`, indexed reads and `decay table.NAME A/B` use Pilot memory. Outer integer updates and scratch writes survive a probe. Persistent writes, nested probes, restarts and search transfers are forbidden inside probes.
- **Scope.** A branch restores its parent board, elimination depth and path bank. An `after NAME(args)` hook runs on each completed child, including immediate conflict. It can commit search and table updates. An error rolls back its writes. Hooks cannot change the board. A restart clears unfinished branches. Search and table state carry over.
- **Selection.** Use `@top-var`, `@top-jw`, `@top-bal-var`, `@top-big-var`, `@top-bve-shrink`, `@top-amo-var`, `@top-eo-var`, `@smallest-eo`, `@tightest-eo` or `@top-sym`. Branches include literal `split`, `clausesplit`, explicit `cubesplit` covers and `choicesplit` with all four value orders. Cube covers are limited to 16 cubes over 12 variables. Uncovered assignments must conflict under unit propagation. A choice group is rechecked against its positive row and binary exclusions.
- **Moves.** Use `resolve`, `res-pair`, `add-clause --rup`, `del-clause --rup`, `assume`, `sym-break mode=compact` and `fl-local cands`. Compact symmetry requires a verified permutation and binary exclusions. Failed-literal probing tests each sign in a bounded breadth-first neighborhood and forces the opposite of a conflicting trial. The default is one hop and four variables in the benchmark, eight variables in the interpreter. A negative search result reached using an explicit node assumption is rechecked on the restored input before reporting UNSAT.
- **Exits.** `solve-2sat`, `solve-horn` and `try-model` read the current residual. In this mode `solve-leaf` and falling off a sequence use indexed DFS on the same board, including above 22 variables. SAT witnesses are completed, lifted and checked against the input. A capability error names unsupported operations such as fresh-variable definitions, substitution, noncompact symmetry, cone probing and component factoring.
- **Resources.** For n variables the board reserves n BVE frames and 2n + 8 marks. Derived budgets are the initial active clause count plus n + 8 headers and the initial literal count plus 4n + 36 literals. The policy has one million statement and loop steps, ten million compute units, a 262,144-slot expression budget and a 32-level block and helper nesting limit. OR search uses an explicit stack. The fixed board buffers are separate from allocations for policy evaluation, selectors and return frames.
