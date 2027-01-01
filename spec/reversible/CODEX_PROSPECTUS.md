# Codex Prospectus: Integrating the Two-Sided Blackboard Coq Proofs into `blackboard_sat`

**Baseline Repo Commit:** `ec09364a651cdf0bd589540486086727a1b6aec8` (`exp/v48` — `Replace fuel-v1 with exactly-once Pilot billing and v48 checkpoints`)
**Proof Suite Status:** 6 Coq modules, 5,126 lines total, **34 theorems/corollaries**, **0 Axioms**, **0 `Admitted`**, **0 compiler warnings** (verified on Coq 8.16.1; compatible with Coq 8.20+).

---

## 1. Purpose & Architectural Summary

This proof suite establishes a verified linear-space abstract machine for `blackboard_sat` built on a single organizing principle: **conservation of memory tokens across a two-sided reversible state**. Every forward mutation moves existing state from the active "front" side to an in-place hidden "back" side or a fixed-capacity undo ledger, so:

1. **Backing buffers never grow** (`length b_clauses`, `total_backing_lits`, `length ss_assign`, `length m_slots` are strictly invariant).
2. **Rollback is exact Leibniz equality** (`step_bwd (step_fwd s) = Some s`), eliminating allocation churn and atomic-overshoot leaks on `probe` exits and `hook` aborts.
3. **Every subsystem is coupled on equal proof footing** (`M_Node`, `M_Probe`, `M_Hook`, and the Pilot CESK stack) via a conserved total mass potential.

### Verified Coq Modules (`two_sided_blackboard_proofs/`)

| File | Lines | Core Theorems | Role |
| :--- | ---: | :--- | :--- |
| `TwoSidedBlackboard.v` | 1,180 | `flip_roundtrip`, `chalk_mass_conserved`, `trail_linear_space_bound`, `probe_scope_zero_net_chalk`, `valid_trace_sound_and_linear` | Fixed-buffer two-sided clause/literal board, chalk conservation, `BlackboardSpec.v` `SoundRewrite` bridge. |
| `ReversibleMemory.v` | 569 | `tx_first_touch_bound`, `active_tx_undo_bounded_by_slots`, `rollback_tx_exact`, `tx_writes_rollback_exact`, `commit_top_tx_sound` | Generation-stamped first-touch undo memory (`<= N` undo entries regardless of write count), nested rollback, atomic top-level commit. |
| `UnifiedPilotState.v` | 538 | `probe_exact_isolation`, `hook_abort_exact_rollback`, `hook_commit_atomic_and_board_invariant`, `node_macro_step_unified` | Couples `TwoSidedBlackboard` + `ReversibleMemory` across `M_Node`, `M_Probe`, `M_Hook` with conserved `world_mass`. |
| `PilotCESK.v` | 528 | `cesk_step_conserves_mass`, `cesk_run_space_bound`, `init_cesk_hard_space_bound`, `tail_call_constant_space`, `cesk_eval_inside_probe_isolated` | Token-conserving explicit-continuation CESK machine with constant-space tail-call frame reuse and probe-scope composition. |
| `ReversibleSearch.v` | 1,337 | `search_step_roundtrip`, `search_trail_linear_bound`, `valid_search_op_equiv`, `dfs_core_spec`, `dfs_solve_sound_complete_and_reversible` | Reversible `SO_Assign`, in-place propagation, zero-OOS DFS (`unassigned_count <= b_free` with `nvars + 1` marks), SAT/UNSAT soundness + exact exit restoration. |
| `ReversibleBVE.v` | 974 | `bve_sound_rewrite_core`, `bve_step_roundtrip`, `bve_step_conserves_mass`, `bve_step_sound_rewrite`, `bve_multi_step_all` | Dual-trail bounded variable elimination (`|R| <= |P| + |N|`), four-channel mass conservation, and `SoundRewrite` with executable `lift_bve`. |

---

## 2. Hard Guardrails & Non-Goals for Codex

- **Exact requested scope only:** Execute one work order at a time; do not bundle unrequested refactors across modules.
- **Zero external dependencies:** Do not add any crate to `Cargo.toml` or `Cargo.lock`.
- **Preserve v48 invariants:** Do not alter existing `Pilot-v48-fuel-v2` checkpoint serialization (`src/pilot/search/checkpoint.rs`) or exactly-once fuel-v2 billing (`src/pilot/program/control.rs:961,977`) unless a work order explicitly scopes a version bump.
- **Git hygiene:** Never run destructive git/history commands, never commit/push/open PRs without explicit user approval, and never touch `.env`, keys, or tokens.
- **Honest verification:** Run the exact verification gates listed under each work order and report any failure verbatim without masking or relaxing assertions.

---

## 3. Staged Work Orders

### WO-1: Vendor the Verified Proof Suite & Add CI Gate (Zero Rust Risk)
- **Target paths:** `spec/reversible/{TwoSidedBlackboard.v,ReversibleMemory.v,UnifiedPilotState.v,PilotCESK.v,ReversibleSearch.v,ReversibleBVE.v,_CoqProject,Makefile}`
- **Task:**
  1. Unpack the 6 `.v` files, `_CoqProject`, and `Makefile` into `spec/reversible/`.
  2. Do **not** modify `spec/BlackboardSpec.v` (which currently targets Coq 8.20+ via `Nat.Div0.div_le_mono`); keep `spec/reversible/` self-contained so it compiles cleanly on both Coq 8.16 and Coq 8.20+.
  3. Add a CI step (or document in `Makefile`) running `make -C spec/reversible check`.
- **Edge cases:** Ensure `spec/reversible/Makefile` cleans `.vo/.vok/.vos/.glob/.*.aux/.lia.cache` on `make clean` and fails if any `Axiom`, `Parameter`, or `Admitted` appears outside comments.
- **Non-goals:** No Rust edits; no changes to `spec/BlackboardSpec.v`.
- **Verification gate:**
  - `make -C spec/reversible check` exits 0 with zero warnings.
  - `cargo test` remains green and untouched.

### WO-2: Generation-Stamped First-Touch Undo for Pilot `Memory` & `IntScopes`
- **Target paths & anchors:**
  - `src/pilot/memory.rs`: `IntScopes` (line 19), `Memory` (line 146), `table_set` (line 348), `charge_growth` (line 450), `assign` (line 471).
  - `src/pilot/program/dispatch.rs`: `hook_iteration` (line 356).
- **Spec mapping (`ReversibleMemory.v` + `UnifiedPilotState.v`):**
  - Replace full-map cloning or unbounded per-write undo logs during `probe` and `hook` transactions with a generation-stamped first-touch undo log:
    - Each fixed slot `(val, gen)` records the transaction generation of its last logged write.
    - Writing slot `i` in active transaction generation `g` pushes `(i, old_val, old_gen)` **iff** `old_gen != g` and deducts 1 undo token; repeated writes to slot `i` in the same generation `g` consume **0** undo tokens (`tx_first_touch_bound`: undo entries `<= N` slots).
    - `rollback_tx` restores `(old_val, old_gen)` in reverse order and returns tokens (`rollback_tx_exact`).
    - `commit_top_tx` (allowed only in `M_Hook` at depth 1; forbidden in `M_Probe`) discards the undo frame and returns all undo tokens (`hook_commit_atomic_and_board_invariant`).
- **Precedence & edge cases:**
  - Nested probes inside hooks (or nested scopes) must bump a monotonically increasing generation counter (never reuse a rolled-back generation id) so outer-transaction slots touched in an inner transaction still log once per nesting level.
  - Existing `live_slots` admission checks (`charge_growth`, line 450) remain authoritative for user-visible allocation errors; undo-token admission must be checked *before* mutating the slot so OOS leaves state bit-for-bit unchanged (zero atomic overshoot).
- **Non-goals:** Do not change Pilot surface syntax or `Memory::json` output format (line 583).
- **Verification gate:**
  - Unit tests verifying: (a) 10,000 repeated writes to `N` slots inside a probe/hook allocate at most `N` undo entries; (b) `probe` exit restores exact pre-probe `Memory` state; (c) `hook` abort restores exact pre-hook state while `hook` commit preserves writes and frees all undo tokens; (d) OOS on undo budget leaves state untouched.
  - `cargo test && cargo clippy --all-targets`.

### WO-3: Token-Conserving CESK Stack Budget & Tail-Call Frame Reuse
- **Target paths & anchors:**
  - `src/pilot/program/control.rs`: `EvalEnv` (line 21), `eval_expr` (line 925), `eval_expr_ast` (line 1027).
  - `src/pilot/program/dispatch.rs`: `Caller` (line 20), `Pending` (line 31), `enter_macro` (line 60), `settle` (line 122), `execute_stmts` (line 145).
- **Spec mapping (`PilotCESK.v`):**
  - Introduce a single unified `stack_tokens_free: usize` counter alongside the continuation, value, and local-frame stacks such that `kont.len() + vals.len() + locals.len() + stack_tokens_free == initial_budget` is a debug-asserted invariant on every machine transition (`cesk_step_conserves_mass`).
  - Verify tail-call frame reuse (`enter_macro` / `Task::Invoke` when top continuation is `Return`): overwrite the active local slice in-place without pushing a new `Return` frame or deducting net tokens (`tail_call_constant_space`).
- **Precedence & edge cases:**
  - Check token availability *before* pushing frames (`OOS` returns cleanly without partial stack mutation).
  - Ensure `probe` entry/exit preserves `stack_tokens_free` identically (`cesk_eval_inside_probe_isolated`).
- **Non-goals:** Do not reintroduce fixed recursion-depth caps removed in v47 (`PILOT_V47.md`); depth remains bounded solely by conserved stack tokens + fuel-v2.
- **Verification gate:**
  - Unit tests for: (a) deep tail-recursive Pilot macro running in constant stack tokens; (b) non-tail recursion hitting deterministic OOS cleanly at exact budget; (c) conservation assertion enabled across the entire existing Pilot test suite.
  - `cargo test && cargo clippy --all-targets`.

### WO-4: Opt-In Two-Sided Clause/Literal Board & Zero-OOS DFS Engine
- **Target paths:** New isolated module `src/reversible/{mod.rs,board.rs,search.rs}` (wired behind an opt-in CLI flag or subcommand, leaving `src/pilot/program.rs` `BranchStep::apply` at line 186 untouched).
- **Spec mapping (`TwoSidedBlackboard.v` + `ReversibleSearch.v`):**
  - `ClauseSlice { lits: Vec<Lit>, active: usize }` inside fixed `clauses: Vec<ClauseSlice>` + `active_clauses: usize` + `trail: Vec<UndoOp>` + `free_marks: usize`.
  - Swap-to-boundary `shorten(cid, idx)` and `hide_clause(cid)` with exact inverse `step_bwd`.
  - Fixed `assign: Vec<Option<bool>>` (`len == nvars`) with `free_marks = nvars + 1` so `unassigned_count <= free_marks` guarantees zero-OOS DFS completion (`dfs_solve_sound_complete_and_reversible`).
  - Unwind outer mark on both SAT and UNSAT exit so the board returns to its exact initial bit-pattern.
- **Precedence & edge cases:**
  - Pre-allocate `trail` with capacity `M0 + L0 + 2 * nvars + 1` (`search_trail_linear_bound`) and assert `trail.capacity()` never reallocates during solving.
  - Validate that all input literals satisfy `var < nvars` up front (`cnf_vars_lt`).
- **Non-goals:** Do not replace the production CDCL/Pilot search loop in this work order; keep it isolated for differential testing and benchmarking.
- **Verification gate:**
  - Differential test suite against existing `blackboard_sat` solver on random 3-SAT (SAT + UNSAT) instances verifying: (a) identical SAT/UNSAT verdict; (b) every SAT model satisfies original CNF; (c) post-solve board equals pre-solve board byte-for-byte; (d) zero reallocations of `clauses`, `lits`, `assign`, and `trail`.
  - `cargo test && cargo clippy --all-targets`.

### WO-5: Dual-Trail Bounded Variable Elimination (BVE) with Verified Model Lifting
- **Target paths:** `src/reversible/bve.rs` (extending WO-4).
- **Spec mapping (`ReversibleBVE.v`):**
  - Couple `Board` (original clauses hidden via `R_HideClause`) with fixed-budget derived arena (`derived`, `der_hidden`, `free_cl`, `free_lits`) and `bve_trail` (`free_frames`).
  - Enforce all four admission gates before committing an elimination of `x`: `|R| <= orig_hidden + der_hidden`, `|R| <= free_cl`, `lits(R) <= free_lits`, `free_frames >= 1`.
  - Implement `lift_bve(x, pos_cls, model)` to reconstruct models of the pre-BVE CNF (`bve_sound_rewrite_core`), plus `bve_step_bwd` to unwind arbitrary multi-variable BVE prefixes back to the exact initial state (`bve_multi_step_all`).
- **Precedence & edge cases:**
  - Tautological resolvents must be filtered out before checking `|R| <= orig_hidden + der_hidden` and before charging `free_cl`/`free_lits`.
  - Clauses containing both `+x` and `-x` are hidden along with `Pos`/`Neg` without breaking `lift_bve`.
- **Verification gate:**
  - Property tests verifying: (a) multi-variable BVE followed by `bve_steps_bwd` restores exact initial state; (b) solving post-BVE formula + `lift_bve` always yields a valid model of the original CNF; (c) all four conservation totals remain constant across every forward and backward step.
  - `cargo test && cargo clippy --all-targets`.

---

## 4. Recommended Execution Order

1. **WO-1** first (establishes the verified Coq baseline in-repo and CI).
2. **WO-2** and **WO-3** next (immediately eliminates atomic memory overshoots in the live Pilot runtime).
3. **WO-4** and **WO-5** after (builds the zero-heap reversible SAT + BVE engine behind an opt-in path for differential verification and benchmarking before any integration into `exp/v49`).
