# Two-Sided Blackboard Coq Proof Suite

These eight Coq modules model a reversible SAT machine and Pilot runtime.
Their theorems and corollaries concern the abstract machine. They do
not establish that the Rust solver implements it.

## Verification

Run from the repository root with Coq 8.16.1 or 8.20.1, Make and Python 3.

```sh
make -C spec/reversible clean
make -C spec/reversible check
```

Clean before switching Coq versions. The check scans all local proof files
for axiom declarations, parameters and admitted proofs, then builds the
modules. `ListLengths.v` proves four list identities whose standard library
names changed in Coq 8.20. The suite builds independently of
[`BlackboardSpec.v`](../BlackboardSpec.v).

## Compare Rust with extracted Coq

Run `make -C spec/reversible correspondence` from the repository root with
Cargo, Coq, `ocamldep` and `ocamlopt` on the path. The target builds the proofs,
extracts OCaml under `target/reversible-oracle/`, and runs the one Rust test
that requires the external oracle. Ordinary `cargo test` skips this test.
After changing Coq versions, run `make -C spec/reversible clean` first.

[Extract.v](oracle/Extract.v) selects the proof suite's executable definitions.
The [OCaml driver](oracle/driver.ml) converts signed DIMACS literals to
zero-based variables and calls those definitions. The [Rust test](../../src/reversible/correspondence.rs)
sends the canonical input after DIMACS parsing. Case IDs are zero-based and
deterministic. A failure reports the case and the mismatching operation.

- **Solving.** Both DFS verdicts must agree with exhaustive truth tables.
  Each SAT witness must satisfy the original formula. The solvers can
  branch in different orders. Each must restore its own initial state.
- **Unified transitions.** Rust adds two derived slices on nonempty variable
  domains, then assigns variables in ascending order. The test replays the
  indexed propagation trace step by step against extracted `ustep_fwd`.
  It compares both sparse permutations, active boundaries, complete literal
  order, hidden headers and positions, budgets, assignments and every undo
  entry. Rollback covers individual inverses and entire marked scopes.
  Rust also checks the trail address and capacity across each trace.
- **BVE.** Both implementations must agree on admission. After each accepted
  step and inverse, the test compares free budgets, the residual clause
  multiset and the lifted value of every residual model. Sorting preserves
  duplicates while allowing Rust's swap removal and Coq's list removal
  to produce different orders.

The historical v49 run used Coq 8.20.1 and 8.16.1 with OCaml 5.3.0. Both passed the
same 8,970 cases, including all clause subsets on zero to two variables,
all subsets of the eight full-width clauses on three variables and 8,192
generated mixed-width formulas with three to seven variables. Each run
covered 5,008 SAT and 3,962 UNSAT cases, 373,888 forward and backward search
operations, 29,083 eliminations with matching inverses and 13,676 rejected
attempts. Coq 8.16.1 warns that the extraction output directory option is
unknown and writes to the current build directory, which is the intended
destination. The proof builds themselves were warning-free.

These are finite checks of reversible search and BVE. They do not establish
a Rust refinement proof or cover the Pilot interpreter. See the
[production comparison](../../benchmarks/reversible-v50.md) for separate
performance measurements.

The v50 run compared 8,970 formulas with Coq 8.20.1 and OCaml 5.3.0.
It covered 481,508 forward and inverse board operations, counting each
entry popped during a mark unwind. The independent DFS and BVE comparisons
retained the same verdict and elimination counts as v49. Both Coq versions
checked the expanded proof suite without warnings.

## Reversible Pilot correspondence

The v51 proof build includes the 17 theorems in `ReversiblePilot.v`. Both
Coq 8.16.1 and 8.20.1 passed the source and proof gates without warnings.
The extracted test used Coq 8.20.1 and OCaml 5.3.0 on the same 8,970 inputs.
It checked 478,510 forward and inverse transitions, 29,083 accepted
eliminations and their inverses, and 13,676 rejections. A third of the
case IDs exercise adding a derived clause across a hidden boundary when
the variable domain is nonempty.

The oracle tracks the permanent-ID arena and projects it onto the older
newest-first logical clause list. Rust and Coq compare sparse permutations,
every backing slice, the occurrence multiset including duplicates, all
three arena masses and the inverse positions. Transaction traces compare
a repeatedly written register, board restoration and hook write protection.
Rust checks its own full board and memory snapshots on abort. The extracted
DFS also checked that adding each of 2,089 literals reported as failed
made the input unsatisfiable. This checks the implication used by probing.
The theorem assumes a valid propagation trace, and the tests do not prove
the Rust interpreter correct.

## Signed substitution and extensions

The v52 build checks all eleven results in `ReversibleSubstExt.v` with
`Print Assumptions`. The extension proof numbers variables from zero.
Rust exposes signed DIMACS literals starting at one, so the first fresh
variable is `orig_vars + 1`. The proof uses the local `len_append` lemma
to avoid the Coq 8.20 deprecation of `app_length`.

The extracted oracle enumerates all models after each signed substitution,
AND gate and XOR gate on 2,048 seeded inputs. Rust compares the entire
mapping from residual assignments to lifted assignments. This accounts
for duplicate removal, tautology deletion and propagated values. Each
inverse is checked against a complete Rust board snapshot. The same inputs
also exercise six policies against the extracted DFS verdict. Tarjan,
compact and the interpreter are Rust implementations. The oracle checks
their results, not an instruction trace of those implementations.

The probe theorem assumes that rollback restores the starting state.
Rust separately checks this premise on mixed frames and a BVA macro.
See the [v52 report](../../benchmarks/reversible-v52.md) for the policy
syntax, budget units and benchmark procedure.

## Proof modules

- `ReversibleSubstExt.v` — Substitution, binary implications, equality branching, conservative gates, watermark restoration and probe telemetry.

- `ReversiblePilot.v` — Indexed derived arena, transaction isolation, failed literals, RUP, symmetry and OR partitions.
- `UnifiedReversibleBoard.v` — Sparse original IDs, occurrence index invariance, derived storage, five conservation laws, trail bound and exact rollback.
- `TwoSidedBlackboard.v` — Fixed-buffer two-sided clause/literal board, chalk conservation, mark-scoped unwind, and `BlackboardSpec.v` `SoundRewrite` bridge.
- `ReversibleMemory.v` — Generation-stamped first-touch undo memory (`<= N` undo entries), nested rollback, and atomic top-level hook commit.
- `UnifiedPilotState.v` — Couples `TwoSidedBlackboard` + `ReversibleMemory` across `M_Node`, `M_Probe`, and `M_Hook`.
- `PilotCESK.v` — Token-conserving explicit-continuation CESK stack with constant-space tail-call reuse and probe-scope composition.
- `ReversibleSearch.v` — Reversible `SO_Assign`, in-place propagation, and zero-OOS reversible DFS (`nvars + 1` mark tokens) with full SAT/UNSAT soundness and exact exit restoration.
- `ReversibleBVE.v` — Dual-trail bounded variable elimination (`|R| <= |P| + |N|`), four-channel conservation, and `SoundRewrite` with executable `lift_bve`.

The [original prospectus](CODEX_PROSPECTUS.md) records the v48 baseline and
the original source counts. This directory implements WO-1. WO-2 through
WO-5 describe proposed Rust changes.
