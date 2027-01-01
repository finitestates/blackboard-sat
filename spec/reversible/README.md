# Two-Sided Blackboard Coq Proof Suite

These six Coq modules model a reversible SAT machine and Pilot runtime.
Their 34 theorems and corollaries concern the abstract machine. They do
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

## Proof modules

- `TwoSidedBlackboard.v` — Fixed-buffer two-sided clause/literal board, chalk conservation, mark-scoped unwind, and `BlackboardSpec.v` `SoundRewrite` bridge.
- `ReversibleMemory.v` — Generation-stamped first-touch undo memory (`<= N` undo entries), nested rollback, and atomic top-level hook commit.
- `UnifiedPilotState.v` — Couples `TwoSidedBlackboard` + `ReversibleMemory` across `M_Node`, `M_Probe`, and `M_Hook`.
- `PilotCESK.v` — Token-conserving explicit-continuation CESK stack with constant-space tail-call reuse and probe-scope composition.
- `ReversibleSearch.v` — Reversible `SO_Assign`, in-place propagation, and zero-OOS reversible DFS (`nvars + 1` mark tokens) with full SAT/UNSAT soundness and exact exit restoration.
- `ReversibleBVE.v` — Dual-trail bounded variable elimination (`|R| <= |P| + |N|`), four-channel conservation, and `SoundRewrite` with executable `lift_bve`.

The [original prospectus](CODEX_PROSPECTUS.md) records the v48 baseline and
the original source counts. This directory implements WO-1. WO-2 through
WO-5 describe proposed Rust changes.
