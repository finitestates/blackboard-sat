(* ========================================================================= *)
(* ReversibleSearch.v — Phase 1: Reversible Assignment, In-Place BCP, and    *)
(*                      Linear-Space Reversible DFS on TwoSidedBlackboard    *)
(*                                                                           *)
(* Architecture:                                                             *)
(*   Pairs `TwoSidedBlackboard.Board` with a fixed-length partial assignment *)
(*   array `ss_assign : list (option bool)` and a unified LIFO undo trail    *)
(*   `ss_utrail : list SearchUndo`.                                          *)
(*                                                                           *)
(* Core Theorems (0 Axioms, 0 Admitted):                                     *)
(*   1. Exact Invertibility:  `search_step_roundtrip` and                    *)
(*      `search_scope_unwind_exact` (Leibniz equality on single steps and    *)
(*      mark-delimited scopes).                                              *)
(*   2. Exact Mass Conservation & Linear Space:                              *)
(*      `search_mass s := chalk_mass (ss_board s) + unassigned_count +       *)
(*      count_assign_undos` is strictly invariant across every step, giving  *)
(*      fixed backing buffers and `length ss_utrail <= M0 + L0 + 2 * N`.     *)
(*   3. Semantic Equivalence of In-Place Propagation:                        *)
(*      `valid_search_op_equiv` and `propagate_spec` prove that in-place     *)
(*      literal shortening, satisfied-clause hiding, and unit propagation    *)
(*      preserve `sat_state rho` pointwise for every `rho : Env`.            *)
(*   4. Zero-OOS Reversible DFS (`dfs_solve`):                               *)
(*      Under the budget invariant `unassigned_count <= b_free` (satisfied   *)
(*      initially by `init_search F N` with `S0 = N`), `dfs_solve`:          *)
(*        - never runs out of mark tokens (`dfs_solve_complete`),            *)
(*        - restores the exact initial state by Leibniz equality upon exit   *)
(*          whether SAT or UNSAT (`dfs_solve_spec`),                         *)
(*        - is sound for both SAT and UNSAT (`solve_cnf_sound`).             *)
(* ========================================================================= *)

Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.micromega.Lia.

Import ListNotations.
Require Import ListLengths.

Require TwoSidedBlackboard.
Module B := TwoSidedBlackboard.

(* ========================================================================= *)
(* 1. Partial Assignments, Variable Mass, and Semantic Extension             *)
(* ========================================================================= *)

Definition Assign := list (option bool).

Definition eval_partial (a : Assign) (l : B.Lit) : option bool :=
  match nth_error a (fst l) with
  | Some (Some b) => Some (if snd l then b else negb b)
  | _ => None
  end.

Definition unassigned_count (a : Assign) : nat :=
  B.sum_by (fun o => match o with None => 1 | Some _ => 0 end) a.

Definition extends_env (a : Assign) (rho : B.Env) : Prop :=
  forall v b, nth_error a v = Some (Some b) -> rho v = b.

Definition complete_env (a : Assign) : B.Env :=
  fun v =>
    match nth_error a v with
    | Some (Some b) => b
    | _ => false
    end.

Lemma complete_env_extends : forall a, extends_env a (complete_env a).
Proof.
  intros a v b H. unfold complete_env. rewrite H. reflexivity.
Qed.

Lemma eval_partial_sound : forall a rho l b,
  extends_env a rho ->
  eval_partial a l = Some b ->
  B.eval_lit rho l = b.
Proof.
  intros a rho [v s] b Hext Heval.
  unfold eval_partial in Heval; simpl in Heval.
  destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
  injection Heval as <-.
  unfold B.eval_lit; simpl.
  rewrite (Hext v vb Ev). reflexivity.
Qed.

Lemma unassigned_count_set_some : forall a v b,
  nth_error a v = Some None ->
  unassigned_count (B.list_set a v (Some b)) + 1 = unassigned_count a.
Proof.
  intros a v b Hv. unfold unassigned_count.
  pose proof (B.sum_by_list_set
    (fun o => match o with None => 1 | Some _ => 0 end) a v None (Some b) Hv) as H.
  simpl in H. lia.
Qed.

Lemma unassigned_count_set_none : forall a v b,
  nth_error a v = Some (Some b) ->
  unassigned_count (B.list_set a v None) = unassigned_count a + 1.
Proof.
  intros a v b Hv. unfold unassigned_count.
  pose proof (B.sum_by_list_set
    (fun o => match o with None => 1 | Some _ => 0 end) a v (Some b) None Hv) as H.
  simpl in H. lia.
Qed.

Lemma unassigned_count_repeat_none : forall n,
  unassigned_count (repeat None n) = n.
Proof.
  induction n as [| n IH]; simpl; [reflexivity | unfold unassigned_count in *; simpl; lia].
Qed.

Lemma unassigned_count_pos_of_none : forall a v,
  nth_error a v = Some None ->
  1 <= unassigned_count a.
Proof.
  intros a v Hv.
  pose proof (unassigned_count_set_some a v true Hv) as H. lia.
Qed.

Lemma extends_env_set : forall a rho v b,
  v < length a ->
  extends_env a rho ->
  rho v = b ->
  extends_env (B.list_set a v (Some b)) rho.
Proof.
  intros a rho v b Hv Hext Hrv u bu Hu.
  destruct (Nat.eq_dec u v) as [-> | Hne].
  - rewrite B.nth_error_list_set_eq in Hu by exact Hv.
    injection Hu as <-. exact Hrv.
  - rewrite B.nth_error_list_set_neq in Hu by auto.
    exact (Hext u bu Hu).
Qed.

Lemma extends_env_set_inv : forall a rho v b,
  nth_error a v = Some None ->
  extends_env (B.list_set a v (Some b)) rho ->
  extends_env a rho /\ rho v = b.
Proof.
  intros a rho v b Hv Hext.
  assert (Hlt : v < length a) by (apply nth_error_Some; congruence).
  split.
  - intros u bu Hu.
    destruct (Nat.eq_dec u v) as [-> | Hne]; [congruence |].
    apply (Hext u bu). rewrite B.nth_error_list_set_neq by auto. exact Hu.
  - apply (Hext v b). apply B.nth_error_list_set_eq. exact Hlt.
Qed.

(* ========================================================================= *)
(* 2. Reversible Search State, Operations, and Mass Conservation             *)
(* ========================================================================= *)

Inductive SearchOp : Type :=
| SO_Shorten (cid idx : nat)
| SO_Hide    (cid : nat)
| SO_Assign  (v : B.Var) (val : bool)
| SO_Mark.

Inductive SearchUndo : Type :=
| SU_Board
| SU_Assign (v : B.Var)
| SU_Mark.

Record SearchState := mkSearch {
  ss_board  : B.Board;
  ss_assign : Assign;
  ss_utrail : list SearchUndo;
}.

Definition count_assign_undos (u : list SearchUndo) : nat :=
  B.sum_by (fun e => match e with SU_Assign _ => 1 | _ => 0 end) u.

Definition wf_search (s : SearchState) : Prop :=
  B.wf_board (ss_board s) /\
  length (ss_utrail s) = length (B.b_trail (ss_board s)) + count_assign_undos (ss_utrail s).

Definition assign_mass (s : SearchState) : nat :=
  unassigned_count (ss_assign s) + count_assign_undos (ss_utrail s).

Definition search_mass (s : SearchState) : nat :=
  B.chalk_mass (ss_board s) + assign_mass s.

Definition init_search (F : list (list B.Lit)) (nvars : nat) : SearchState :=
  mkSearch (B.init_board F (S nvars)) (repeat None nvars) [].

Lemma init_search_wf : forall F nvars, wf_search (init_search F nvars).
Proof.
  intros F nvars. split; [apply B.init_board_wf | reflexivity].
Qed.

Lemma init_search_mass : forall F nvars,
  search_mass (init_search F nvars) =
  B.chalk_mass (B.init_board F (S nvars)) + nvars.
Proof.
  intros F nvars. unfold search_mass, assign_mass, count_assign_undos, init_search; simpl.
  rewrite unassigned_count_repeat_none. lia.
Qed.

(* Forward and backward single-step transitions. *)
Definition search_step_fwd (s : SearchState) (op : SearchOp) : option SearchState :=
  match op with
  | SO_Shorten cid idx =>
      match B.step_fwd (ss_board s) (B.R_Shorten cid idx) with
      | Some b' => Some (mkSearch b' (ss_assign s) (SU_Board :: ss_utrail s))
      | None => None
      end
  | SO_Hide cid =>
      match B.step_fwd (ss_board s) (B.R_HideClause cid) with
      | Some b' => Some (mkSearch b' (ss_assign s) (SU_Board :: ss_utrail s))
      | None => None
      end
  | SO_Mark =>
      match B.step_fwd (ss_board s) B.R_Mark with
      | Some b' => Some (mkSearch b' (ss_assign s) (SU_Mark :: ss_utrail s))
      | None => None
      end
  | SO_Assign v val =>
      match nth_error (ss_assign s) v with
      | Some None =>
          Some (mkSearch (ss_board s) (B.list_set (ss_assign s) v (Some val))
                         (SU_Assign v :: ss_utrail s))
      | _ => None
      end
  end.

Definition search_step_bwd (s : SearchState) : option SearchState :=
  match ss_utrail s with
  | [] => None
  | SU_Board :: rest | SU_Mark :: rest =>
      match B.step_bwd (ss_board s) with
      | Some b' => Some (mkSearch b' (ss_assign s) rest)
      | None => None
      end
  | SU_Assign v :: rest =>
      match nth_error (ss_assign s) v with
      | Some (Some _) =>
          Some (mkSearch (ss_board s) (B.list_set (ss_assign s) v None) rest)
      | _ => None
      end
  end.

Fixpoint search_steps_fwd (s : SearchState) (ops : list SearchOp) : option SearchState :=
  match ops with
  | [] => Some s
  | op :: rest =>
      match search_step_fwd s op with
      | Some s' => search_steps_fwd s' rest
      | None => None
      end
  end.

(* ------------------------------------------------------------------------- *)
(* Helper: `B.step_fwd` increments `length (B.b_trail b)` by exactly 1.      *)
(* ------------------------------------------------------------------------- *)

Lemma board_step_fwd_trail_len : forall b r b',
  B.step_fwd b r = Some b' ->
  length (B.b_trail b') = S (length (B.b_trail b)).
Proof.
  intros [cs act tr fr] r b' H.
  destruct r as [cid idx | cid |]; simpl in H.
  - destruct (Nat.ltb cid act); [| discriminate].
    destruct (nth_error cs cid) as [c |]; [| discriminate].
    destruct (Nat.ltb idx (B.cs_active c)); [| discriminate].
    injection H as <-. reflexivity.
  - destruct (Nat.ltb cid act); [| discriminate].
    injection H as <-. reflexivity.
  - destruct fr as [| fr']; [discriminate |].
    injection H as <-. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. Theorem 1 & 2: Exact Invertibility, Mass Conservation, & Linear Space  *)
(* ========================================================================= *)

Theorem search_step_roundtrip : forall s op s',
  wf_search s ->
  search_step_fwd s op = Some s' ->
  search_step_bwd s' = Some s.
Proof.
  intros [b a u] op s' [Hwfb Hlen] Hfwd. simpl in Hwfb, Hlen.
  destruct op as [cid idx | cid | v val |]; cbn [search_step_fwd ss_board ss_assign ss_utrail] in Hfwd.
  - destruct (B.step_fwd b (B.R_Shorten cid idx)) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-. unfold search_step_bwd; simpl.
    rewrite (B.flip_roundtrip b (B.R_Shorten cid idx) b' Hwfb Eb). reflexivity.
  - destruct (B.step_fwd b (B.R_HideClause cid)) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-. unfold search_step_bwd; simpl.
    rewrite (B.flip_roundtrip b (B.R_HideClause cid) b' Hwfb Eb). reflexivity.
  - destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
    injection Hfwd as <-.
    assert (Hv : v < length a) by (apply nth_error_Some; congruence).
    unfold search_step_bwd; simpl.
    rewrite B.nth_error_list_set_eq by exact Hv.
    f_equal. f_equal.
    apply B.list_eq_nth_error. intro k.
    destruct (Nat.eq_dec k v) as [-> | Hne].
    + rewrite B.nth_error_list_set_eq by (rewrite B.list_set_length; exact Hv).
      symmetry. exact Ev.
    + rewrite B.nth_error_list_set_neq by (try rewrite B.list_set_length; auto).
      apply B.nth_error_list_set_neq; auto.
  - destruct (B.step_fwd b B.R_Mark) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-. unfold search_step_bwd; simpl.
    rewrite (B.flip_roundtrip b B.R_Mark b' Hwfb Eb). reflexivity.
Qed.

Theorem search_step_conserves_mass : forall s op s',
  wf_search s ->
  search_step_fwd s op = Some s' ->
  wf_search s' /\
  search_mass s' = search_mass s /\
  length (ss_assign s') = length (ss_assign s) /\
  length (B.b_clauses (ss_board s')) = length (B.b_clauses (ss_board s)) /\
  B.total_backing_lits (ss_board s') = B.total_backing_lits (ss_board s).
Proof.
  intros [b a u] op s' [Hwfb Hlen] Hfwd. simpl in Hwfb, Hlen.
  destruct op as [cid idx | cid | v val |]; cbn [search_step_fwd ss_board ss_assign ss_utrail] in Hfwd.
  - destruct (B.step_fwd b (B.R_Shorten cid idx)) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-.
    pose proof (B.step_fwd_wf _ _ _ Hwfb Eb) as Hwf'.
    pose proof (B.chalk_mass_conserved _ _ _ Hwfb Eb) as Hcm.
    pose proof (B.step_fwd_fixed_buffers _ _ _ Hwfb Eb) as [Hcl Hlt].
    pose proof (board_step_fwd_trail_len _ _ _ Eb) as Htl.
    unfold wf_search, search_mass, assign_mass, count_assign_undos in *; simpl in *.
    split; [split; [exact Hwf' | lia] | repeat split; try reflexivity; lia].
  - destruct (B.step_fwd b (B.R_HideClause cid)) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-.
    pose proof (B.step_fwd_wf _ _ _ Hwfb Eb) as Hwf'.
    pose proof (B.chalk_mass_conserved _ _ _ Hwfb Eb) as Hcm.
    pose proof (B.step_fwd_fixed_buffers _ _ _ Hwfb Eb) as [Hcl Hlt].
    pose proof (board_step_fwd_trail_len _ _ _ Eb) as Htl.
    unfold wf_search, search_mass, assign_mass, count_assign_undos in *; simpl in *.
    split; [split; [exact Hwf' | lia] | repeat split; try reflexivity; lia].
  - destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
    injection Hfwd as <-.
    assert (Hv : v < length a) by (apply nth_error_Some; congruence).
    pose proof (unassigned_count_set_some a v val Ev) as Huc.
    unfold wf_search, search_mass, assign_mass, count_assign_undos in *; simpl in *.
    split; [split; [exact Hwfb | lia] | split; [lia | split; [apply B.list_set_length; exact Hv | split; reflexivity]]].
  - destruct (B.step_fwd b B.R_Mark) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-.
    pose proof (B.step_fwd_wf _ _ _ Hwfb Eb) as Hwf'.
    pose proof (B.chalk_mass_conserved _ _ _ Hwfb Eb) as Hcm.
    pose proof (B.step_fwd_fixed_buffers _ _ _ Hwfb Eb) as [Hcl Hlt].
    pose proof (board_step_fwd_trail_len _ _ _ Eb) as Htl.
    unfold wf_search, search_mass, assign_mass, count_assign_undos in *; simpl in *.
    split; [split; [exact Hwf' | lia] | repeat split; try reflexivity; lia].
Qed.

Theorem search_steps_conserve_mass : forall ops s0 sn,
  wf_search s0 ->
  search_steps_fwd s0 ops = Some sn ->
  wf_search sn /\
  search_mass sn = search_mass s0 /\
  length (ss_assign sn) = length (ss_assign s0) /\
  length (B.b_clauses (ss_board sn)) = length (B.b_clauses (ss_board s0)) /\
  B.total_backing_lits (ss_board sn) = B.total_backing_lits (ss_board s0).
Proof.
  induction ops as [| op rest IH]; intros s0 sn Hwf0 Hsteps; simpl in Hsteps.
  - injection Hsteps as <-. split; [exact Hwf0 | repeat split; reflexivity].
  - destruct (search_step_fwd s0 op) as [s1 |] eqn:E1; [| discriminate].
    destruct (search_step_conserves_mass s0 op s1 Hwf0 E1) as [Hwf1 [Hm1 [Ha1 [Hc1 Hl1]]]].
    destruct (IH s1 sn Hwf1 Hsteps) as [Hwfn [Hmn [Han [Hcn Hln]]]].
    split; [exact Hwfn | repeat split; lia].
Qed.

(* Strict linear-space bound on the unified undo trail. *)
Theorem search_trail_linear_bound : forall s,
  wf_search s ->
  length (ss_utrail s) <= search_mass s.
Proof.
  intros s [_ Hlen].
  unfold search_mass, assign_mass, B.chalk_mass. lia.
Qed.

(* ========================================================================= *)
(* 4. Mark-Scoped Unwinding (`unwind_search_to_mark`)                        *)
(* ========================================================================= *)

Fixpoint unwind_search_fuel (fuel : nat) (s : SearchState) : option SearchState :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match ss_utrail s with
      | [] => None
      | SU_Mark :: _ => search_step_bwd s
      | _ :: _ =>
          match search_step_bwd s with
          | Some s' => unwind_search_fuel fuel' s'
          | None => None
          end
      end
  end.

Definition unwind_search_to_mark (s : SearchState) : option SearchState :=
  unwind_search_fuel (S (length (ss_utrail s))) s.

Definition no_search_mark (ops : list SearchOp) : Prop :=
  Forall (fun op => op <> SO_Mark) ops.

Lemma search_step_fwd_non_mark : forall s op s',
  op <> SO_Mark ->
  search_step_fwd s op = Some s' ->
  exists u, u <> SU_Mark /\ ss_utrail s' = u :: ss_utrail s.
Proof.
  intros [b a tr] op s' Hnm Hfwd.
  destruct op as [cid idx | cid | v val |]; cbn [search_step_fwd ss_board ss_assign ss_utrail] in Hfwd.
  - destruct (B.step_fwd b (B.R_Shorten cid idx)); [| discriminate].
    injection Hfwd as <-. exists SU_Board. split; [discriminate | reflexivity].
  - destruct (B.step_fwd b (B.R_HideClause cid)); [| discriminate].
    injection Hfwd as <-. exists SU_Board. split; [discriminate | reflexivity].
  - destruct (nth_error a v) as [[vb |] |]; try discriminate.
    injection Hfwd as <-. exists (SU_Assign v). split; [discriminate | reflexivity].
  - exfalso. apply Hnm. reflexivity.
Qed.

Lemma unwind_search_non_mark_steps : forall ops s_start sn fuel s0,
  wf_search s_start ->
  no_search_mark ops ->
  search_steps_fwd s_start ops = Some sn ->
  ss_utrail s_start = SU_Mark :: ss_utrail s0 ->
  search_step_bwd s_start = Some s0 ->
  S (length ops) <= fuel ->
  unwind_search_fuel fuel sn = Some s0.
Proof.
  intros ops. induction ops as [| op ops IH] using rev_ind;
    intros s_start sn fuel s0 Hwf Hnm Hsteps Htr Hbwd Hfuel.
  - simpl in Hsteps. injection Hsteps as <-.
    destruct fuel as [| fuel']; [simpl in Hfuel; lia |].
    simpl. rewrite Htr. exact Hbwd.
  - assert (Hsplit : exists s_mid,
      search_steps_fwd s_start ops = Some s_mid /\
      search_step_fwd s_mid op = Some sn).
    { clear - Hsteps. revert s_start Hsteps.
      induction ops as [| x xs IHx]; intros s H; simpl in *.
      - destruct (search_step_fwd s op) as [s' |] eqn:E; [| discriminate].
        injection H as <-. exists s. auto.
      - destruct (search_step_fwd s x) as [s1 |] eqn:E; [| discriminate].
        exact (IHx s1 H). }
    destruct Hsplit as [s_mid [Hmid Hlast]].
    assert (Hnm_ops : no_search_mark ops)
      by (unfold no_search_mark in *; rewrite Forall_app in Hnm; tauto).
    assert (Hop_nm : op <> SO_Mark)
      by (unfold no_search_mark in *; rewrite Forall_app in Hnm;
          destruct Hnm as [_ H]; inversion H; auto).
    destruct (search_steps_conserve_mass ops s_start s_mid Hwf Hmid) as [Hwf_mid _].
    pose proof (search_step_roundtrip s_mid op sn Hwf_mid Hlast) as Hinv.
    destruct (search_step_fwd_non_mark s_mid op sn Hop_nm Hlast) as [u [Hu_nm Htr_sn]].
    destruct fuel as [| fuel']; [rewrite len_append in Hfuel; simpl in Hfuel; lia |].
    simpl. rewrite Htr_sn.
    destruct u as [| v |]; [| | contradiction].
    + rewrite Hinv.
      apply (IH s_start s_mid fuel' s0 Hwf Hnm_ops Hmid Htr Hbwd).
      rewrite len_append in Hfuel; simpl in Hfuel; lia.
    + rewrite Hinv.
      apply (IH s_start s_mid fuel' s0 Hwf Hnm_ops Hmid Htr Hbwd).
      rewrite len_append in Hfuel; simpl in Hfuel; lia.
Qed.

Theorem search_scope_unwind_exact : forall s0 s_m ops sn,
  wf_search s0 ->
  search_step_fwd s0 SO_Mark = Some s_m ->
  no_search_mark ops ->
  search_steps_fwd s_m ops = Some sn ->
  unwind_search_to_mark sn = Some s0 /\
  search_mass sn = search_mass s0.
Proof.
  intros s0 s_m ops sn Hwf0 Hmark Hnm Hsteps.
  destruct (search_step_conserves_mass s0 SO_Mark s_m Hwf0 Hmark) as [Hwf_m [Hm_m _]].
  pose proof (search_step_roundtrip s0 SO_Mark s_m Hwf0 Hmark) as Hinv_m.
  destruct (search_steps_conserve_mass ops s_m sn Hwf_m Hsteps) as [_ [Hm_n _]].
  assert (Htr_m : ss_utrail s_m = SU_Mark :: ss_utrail s0).
  { cbn [search_step_fwd] in Hmark. destruct (B.step_fwd (ss_board s0) B.R_Mark); [| discriminate].
    injection Hmark as <-. reflexivity. }
  assert (Htr_len : length (ss_utrail sn) = length ops + length (ss_utrail s_m)).
  { clear - Hsteps Hnm. revert s_m Hsteps.
    induction ops as [| op ops IH]; intros s Hsteps; simpl in *.
    - injection Hsteps as <-. lia.
    - destruct (search_step_fwd s op) as [s1 |] eqn:E; [| discriminate].
      inversion Hnm as [| ? ? Hop Hnm']; subst.
      destruct (search_step_fwd_non_mark s op s1 Hop E) as [u [_ Htr1]].
      rewrite (IH Hnm' s1 Hsteps), Htr1; simpl; lia. }
  split; [| lia].
  unfold unwind_search_to_mark.
  apply (unwind_search_non_mark_steps ops s_m sn _ s0 Hwf_m Hnm Hsteps Htr_m Hinv_m).
  lia.
Qed.

(* ========================================================================= *)
(* 5. Semantic Soundness of In-Place Propagation                             *)
(* ========================================================================= *)

Definition sat_state (rho : B.Env) (s : SearchState) : Prop :=
  extends_env (ss_assign s) rho /\
  B.sat_cnf rho (B.front_cnf (ss_board s)).

Inductive ValidSearchOp (s : SearchState) : SearchOp -> Prop :=
| VSO_Shorten : forall cid idx c l,
    cid < B.b_active (ss_board s) ->
    nth_error (B.b_clauses (ss_board s)) cid = Some c ->
    idx < B.cs_active c ->
    nth_error (B.cs_lits c) idx = Some l ->
    eval_partial (ss_assign s) l = Some false ->
    ValidSearchOp s (SO_Shorten cid idx)
| VSO_Hide : forall cid c l,
    cid < B.b_active (ss_board s) ->
    nth_error (B.b_clauses (ss_board s)) cid = Some c ->
    In l (B.slice_front c) ->
    eval_partial (ss_assign s) l = Some true ->
    ValidSearchOp s (SO_Hide cid)
| VSO_Unit : forall cid c l,
    cid < B.b_active (ss_board s) ->
    nth_error (B.b_clauses (ss_board s)) cid = Some c ->
    B.slice_front c = [l] ->
    nth_error (ss_assign s) (fst l) = Some None ->
    ValidSearchOp s (SO_Assign (fst l) (snd l))
| VSO_Mark :
    ValidSearchOp s SO_Mark.

Theorem valid_search_op_equiv : forall s op s',
  wf_search s ->
  ValidSearchOp s op ->
  search_step_fwd s op = Some s' ->
  forall rho, sat_state rho s <-> sat_state rho s'.
Proof.
  intros [b a u] op s' [[Hact Hwfc] _] Hval Hfwd rho.
  destruct Hval as
    [cid idx c l Hcid Ec Hidx El Hfalse
    | cid c l Hcid Ec Hinl Htrue
    | cid c l Hcid Ec Hunit Hnone
    |]; simpl in *.
  - (* VSO_Shorten: removing a literal falsified by `a` *)
    destruct b as [cs act tr fr]; simpl in *.
    rewrite (proj2 (Nat.ltb_lt _ _) Hcid), Ec, (proj2 (Nat.ltb_lt _ _) Hidx) in Hfwd.
    injection Hfwd as <-.
    assert (Hcid_len : cid < length cs) by lia.
    assert (Hwfc_c : B.wf_slice c)
      by (eapply Forall_forall; [exact Hwfc | eapply nth_error_In; exact Ec]).
    set (c' := B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1)).
    unfold sat_state; simpl.
    rewrite !B.sat_cnf_forall_nth by (simpl; try rewrite B.list_set_length; lia).
    split; intros [Hext Hsat]; split; try exact Hext; intros k ck Hk Eck; simpl in *.
    + destruct (Nat.eq_dec k cid) as [-> | Hne].
      * rewrite B.nth_error_list_set_eq in Eck by exact Hcid_len.
        injection Eck as <-.
        pose proof (Hsat cid c Hcid Ec) as Hsat_c.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat_c as [x [Hinx Hx]].
        apply (B.slice_front_shorten_split c idx l Hwfc_c Hidx El x) in Hinx.
        destruct Hinx as [-> | Hinx'].
        -- pose proof (eval_partial_sound a rho l false Hext Hfalse) as Hf.
           congruence.
        -- exists x. split; [exact Hinx' | exact Hx].
      * rewrite B.nth_error_list_set_neq in Eck by auto.
        exact (Hsat k ck Hk Eck).
    + destruct (Nat.eq_dec k cid) as [-> | Hne].
      * rewrite Ec in Eck; injection Eck as <-.
        pose proof (Hsat cid c' Hcid (B.nth_error_list_set_eq cs cid c' Hcid_len)) as Hsat_c'.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat_c' as [x [Hinx' Hx]].
        exists x. split; [| exact Hx].
        apply (B.slice_front_shorten_split c idx l Hwfc_c Hidx El x). right. exact Hinx'.
      * apply (Hsat k ck Hk). rewrite B.nth_error_list_set_neq by auto. exact Eck.
  - (* VSO_Hide: hiding a clause already satisfied by `a` *)
    destruct b as [cs act tr fr]; simpl in *.
    rewrite (proj2 (Nat.ltb_lt _ _) Hcid) in Hfwd.
    injection Hfwd as <-.
    unfold sat_state; simpl.
    rewrite !B.sat_cnf_forall_nth by (simpl; try rewrite B.list_swap_length; lia).
    split; intros [Hext Hsat]; split; try exact Hext; intros k ck Hk Eck; simpl in *.
    + destruct (Nat.eq_dec k cid) as [-> | Hne].
      * rewrite B.nth_error_list_swap_i in Eck by lia.
        apply (Hsat (act - 1) ck); [lia | exact Eck].
      * rewrite B.nth_error_list_swap_other in Eck by lia.
        apply (Hsat k ck); [lia | exact Eck].
    + destruct (Nat.eq_dec k cid) as [-> | Hne].
      * rewrite Ec in Eck; injection Eck as <-.
        unfold B.sat_clause; rewrite Exists_exists.
        exists l. split; [exact Hinl | exact (eval_partial_sound a rho l true Hext Htrue)].
      * destruct (Nat.eq_dec k (act - 1)) as [-> | Hne2].
        -- apply (Hsat cid ck); [lia |].
           rewrite B.nth_error_list_swap_i by lia. exact Eck.
        -- apply (Hsat k ck); [lia |].
           rewrite B.nth_error_list_swap_other by lia. exact Eck.
  - (* VSO_Unit: assigning the sole literal of an active unit clause *)
    rewrite Hnone in Hfwd. injection Hfwd as <-.
    assert (Hlt : fst l < length a) by (apply nth_error_Some; congruence).
    unfold sat_state; simpl. split; intros [Hext Hsat].
    + split; [| exact Hsat].
      apply extends_env_set; [exact Hlt | exact Hext |].
      rewrite B.sat_cnf_forall_nth in Hsat by exact Hact.
      pose proof (Hsat cid c Hcid Ec) as Hsat_c.
      rewrite Hunit in Hsat_c.
      unfold B.sat_clause in Hsat_c; rewrite Exists_exists in Hsat_c.
      destruct Hsat_c as [x [Hinx Hx]].
      simpl in Hinx; destruct Hinx as [<- | []].
      unfold B.eval_lit in Hx.
      destruct (snd l); [exact Hx | destruct (rho (fst l)); simpl in Hx; congruence].
    + destruct (extends_env_set_inv a rho (fst l) (snd l) Hnone Hext) as [Hext0 _].
      split; assumption.
  - (* VSO_Mark *)
    destruct b as [cs act tr [| fr']]; simpl in Hfwd; [discriminate |].
    injection Hfwd as <-. unfold sat_state; simpl. reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Executable In-Place Propagator (`propagate`)                           *)
(* ========================================================================= *)

Fixpoint find_sat_lit_in (a : Assign) (ls : list B.Lit) : bool :=
  match ls with
  | [] => false
  | l :: rest =>
      match eval_partial a l with
      | Some true => true
      | _ => find_sat_lit_in a rest
      end
  end.

Lemma find_sat_lit_in_spec : forall a ls,
  find_sat_lit_in a ls = true ->
  exists l, In l ls /\ eval_partial a l = Some true.
Proof.
  intros a ls. induction ls as [| l rest IH]; simpl; [discriminate |].
  destruct (eval_partial a l) as [[|] |] eqn:E.
  - intros _. exists l. auto.
  - intro H. destruct (IH H) as [x [Hinx Hx]]. exists x. auto.
  - intro H. destruct (IH H) as [x [Hinx Hx]]. exists x. auto.
Qed.

Fixpoint find_false_lit_idx (a : Assign) (ls : list B.Lit) (idx : nat) : option nat :=
  match ls with
  | [] => None
  | l :: rest =>
      match eval_partial a l with
      | Some false => Some idx
      | _ => find_false_lit_idx a rest (S idx)
      end
  end.

Lemma find_false_lit_idx_spec : forall a ls base idx,
  find_false_lit_idx a ls base = Some idx ->
  base <= idx /\
  exists l, nth_error ls (idx - base) = Some l /\ eval_partial a l = Some false.
Proof.
  induction ls as [| l rest IH]; intros base idx H; simpl in H; [discriminate |].
  destruct (eval_partial a l) as [[|] |] eqn:E.
  - destruct (IH (S base) idx H) as [Hle [x [Hx Hfx]]].
    split; [lia |]. exists x.
    replace (idx - base) with (S (idx - S base)) by lia. simpl. auto.
  - injection H as <-. split; [lia |].
    rewrite Nat.sub_diag. simpl. exists l. auto.
  - destruct (IH (S base) idx H) as [Hle [x [Hx Hfx]]].
    split; [lia |]. exists x.
    replace (idx - base) with (S (idx - S base)) by lia. simpl. auto.
Qed.

Definition inspect_clause (a : Assign) (cid : nat) (c : B.ClauseSlice) : option SearchOp :=
  let front := B.slice_front c in
  if find_sat_lit_in a front then Some (SO_Hide cid)
  else match find_false_lit_idx a front 0 with
       | Some idx => Some (SO_Shorten cid idx)
       | None =>
           match front with
           | [l] =>
               match nth_error a (fst l) with
               | Some None => Some (SO_Assign (fst l) (snd l))
               | _ => None
               end
           | _ => None
           end
       end.

Fixpoint find_prop_in (a : Assign) (cs : list B.ClauseSlice) (cid : nat) : option SearchOp :=
  match cs with
  | [] => None
  | c :: rest =>
      match inspect_clause a cid c with
      | Some op => Some op
      | None => find_prop_in a rest (S cid)
      end
  end.

Definition find_prop_op (s : SearchState) : option SearchOp :=
  find_prop_in (ss_assign s) (firstn (B.b_active (ss_board s)) (B.b_clauses (ss_board s))) 0.

Lemma find_prop_in_spec : forall a cs base op,
  find_prop_in a cs base = Some op ->
  exists k c, nth_error cs k = Some c /\ inspect_clause a (base + k) c = Some op.
Proof.
  induction cs as [| c rest IH]; intros base op H; simpl in H; [discriminate |].
  destruct (inspect_clause a base c) as [op0 |] eqn:E.
  - injection H as <-. exists 0, c. rewrite Nat.add_0_r. auto.
  - destruct (IH (S base) op H) as [k [ck [Hk Hinsp]]].
    exists (S k), ck. replace (base + S k) with (S base + k) by lia. auto.
Qed.

Lemma find_prop_op_valid : forall s op,
  wf_search s ->
  find_prop_op s = Some op ->
  ValidSearchOp s op /\ op <> SO_Mark /\
  exists s', search_step_fwd s op = Some s'.
Proof.
  intros [b a u] op [[Hact Hwfc] Hlen] Hfind.
  unfold find_prop_op in Hfind; simpl in *.
  destruct (find_prop_in_spec a (firstn (B.b_active b) (B.b_clauses b)) 0 op Hfind)
    as [k [c [Hk Hinsp]]].
  simpl in Hinsp.
  assert (Hk_lt : k < B.b_active b)
    by (rewrite <- (firstn_length_le (B.b_clauses b) Hact); apply nth_error_Some; congruence).
  rewrite B.nth_error_firstn_lt in Hk by exact Hk_lt.
  assert (Hwfc_c : B.wf_slice c)
    by (eapply Forall_forall; [exact Hwfc | eapply nth_error_In; exact Hk]).
  unfold B.wf_slice in Hwfc_c.
  unfold inspect_clause in Hinsp.
  destruct (find_sat_lit_in a (B.slice_front c)) eqn:Esat.
  - injection Hinsp as <-.
    destruct (find_sat_lit_in_spec a (B.slice_front c) Esat) as [l [Hinl Htrue]].
    repeat split.
    + eapply VSO_Hide; eauto.
    + discriminate.
    + simpl. rewrite (proj2 (Nat.ltb_lt _ _) Hk_lt). eexists; reflexivity.
  - destruct (find_false_lit_idx a (B.slice_front c) 0) as [idx |] eqn:Ef.
    + injection Hinsp as <-.
      destruct (find_false_lit_idx_spec a (B.slice_front c) 0 idx Ef) as [_ [l [Hl Hfl]]].
      rewrite Nat.sub_0_r in Hl.
      assert (Hidx_lt : idx < B.cs_active c).
      { unfold B.slice_front in Hl.
        rewrite <- (firstn_length_le (B.cs_lits c) Hwfc_c).
        apply nth_error_Some; congruence. }
      unfold B.slice_front in Hl.
      rewrite B.nth_error_firstn_lt in Hl by exact Hidx_lt.
      repeat split.
      * eapply VSO_Shorten; eauto.
      * discriminate.
      * simpl. rewrite (proj2 (Nat.ltb_lt _ _) Hk_lt), Hk, (proj2 (Nat.ltb_lt _ _) Hidx_lt).
        eexists; reflexivity.
    + destruct (B.slice_front c) as [| l [| l2 ls']] eqn:Efr; try discriminate.
      destruct (nth_error a (fst l)) as [[vb |] |] eqn:Ev; try discriminate.
      injection Hinsp as <-.
      repeat split.
      * eapply VSO_Unit; eauto.
      * discriminate.
      * simpl. rewrite Ev. eexists; reflexivity.
Qed.

(* Budget-preserving property of non-mark steps: `b_free` does not decrease, *)
(* and `unassigned_count` does not increase.                                 *)
Lemma non_mark_preserves_budget_inv : forall s op s',
  op <> SO_Mark ->
  search_step_fwd s op = Some s' ->
  B.b_free (ss_board s') = B.b_free (ss_board s) /\
  unassigned_count (ss_assign s') <= unassigned_count (ss_assign s).
Proof.
  intros [b a u] op s' Hnm Hfwd.
  destruct op as [cid idx | cid | v val |]; simpl in Hfwd; [| | | contradiction].
  - destruct b as [cs act tr fr]; simpl in *.
    destruct (Nat.ltb cid act); [| discriminate].
    destruct (nth_error cs cid) as [c |]; [| discriminate].
    destruct (Nat.ltb idx (B.cs_active c)); [| discriminate].
    injection Hfwd as <-. simpl. lia.
  - destruct b as [cs act tr fr]; simpl in *.
    destruct (Nat.ltb cid act); [| discriminate].
    injection Hfwd as <-. simpl. lia.
  - destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
    injection Hfwd as <-. simpl.
    pose proof (unassigned_count_set_some a v val Ev) as Huc. lia.
Qed.

Fixpoint propagate_fuel (fuel : nat) (s : SearchState) : list SearchOp * SearchState :=
  match fuel with
  | 0 => ([], s)
  | S fuel' =>
      match find_prop_op s with
      | Some op =>
          match search_step_fwd s op with
          | Some s1 =>
              let '(ops, s2) := propagate_fuel fuel' s1 in
              (op :: ops, s2)
          | None => ([], s)
          end
      | None => ([], s)
      end
  end.

Definition propagate (s : SearchState) : list SearchOp * SearchState :=
  propagate_fuel (B.front_potential (ss_board s) + unassigned_count (ss_assign s)) s.

Lemma propagate_fuel_spec : forall fuel s ops s',
  wf_search s ->
  propagate_fuel fuel s = (ops, s') ->
  no_search_mark ops /\
  search_steps_fwd s ops = Some s' /\
  wf_search s' /\
  B.b_free (ss_board s') = B.b_free (ss_board s) /\
  unassigned_count (ss_assign s') <= unassigned_count (ss_assign s) /\
  (forall rho, sat_state rho s <-> sat_state rho s').
Proof.
  induction fuel as [| fuel' IH]; intros s ops s' Hwf Hprop; simpl in Hprop.
  - injection Hprop as <- <-.
    split; [constructor | split; [reflexivity | split; [exact Hwf | split; [reflexivity | split; [lia | intro rho; reflexivity]]]]].
  - destruct (find_prop_op s) as [op |] eqn:Efind.
    + destruct (find_prop_op_valid s op Hwf Efind) as [Hval [Hnm [s1 Es1]]].
      rewrite Es1 in Hprop.
      destruct (propagate_fuel fuel' s1) as [ops1 s2] eqn:Erec.
      injection Hprop as <- <-.
      destruct (search_step_conserves_mass s op s1 Hwf Es1) as [Hwf1 _].
      destruct (non_mark_preserves_budget_inv s op s1 Hnm Es1) as [Hfr1 Huc1].
      pose proof (valid_search_op_equiv s op s1 Hwf Hval Es1) as Heq1.
      destruct (IH s1 ops1 s2 Hwf1 Erec) as [Hnm1 [Hst1 [Hwf2 [Hfr2 [Huc2 Heq2]]]]].
      split; [constructor; assumption |
      split; [simpl; rewrite Es1; exact Hst1 |
      split; [exact Hwf2 |
      split; [lia |
      split; [lia | intro rho; rewrite Heq1, Heq2; reflexivity]]]]].
    + injection Hprop as <- <-.
      split; [constructor | split; [reflexivity | split; [exact Hwf | split; [reflexivity | split; [lia | intro rho; reflexivity]]]]].
Qed.

(* ========================================================================= *)
(* 7. Conflict Detection, Clause Evaluation, and Variable Selection          *)
(* ========================================================================= *)

Fixpoint has_empty_in (cs : list B.ClauseSlice) : bool :=
  match cs with
  | [] => false
  | c :: rest => Nat.eqb (B.cs_active c) 0 || has_empty_in rest
  end.

Definition has_empty_clause (b : B.Board) : bool :=
  has_empty_in (firstn (B.b_active b) (B.b_clauses b)).

Lemma has_empty_clause_unsat : forall b rho,
  B.wf_board b ->
  has_empty_clause b = true ->
  ~ B.sat_cnf rho (B.front_cnf b).
Proof.
  intros b rho [Hact _] Hemp Hsat.
  unfold has_empty_clause in Hemp.
  assert (Hex : exists c, In c (firstn (B.b_active b) (B.b_clauses b)) /\ B.cs_active c = 0).
  { clear - Hemp. induction (firstn (B.b_active b) (B.b_clauses b)) as [| c rest IH];
      simpl in Hemp; [discriminate |].
    apply orb_true_iff in Hemp. destruct Hemp as [Hz | Hr].
    - apply Nat.eqb_eq in Hz. exists c. split; [left; reflexivity | exact Hz].
    - destruct (IH Hr) as [c' [Hin Hz]]. exists c'. split; [right; exact Hin | exact Hz]. }
  destruct Hex as [c [Hinc Hz]].
  unfold B.sat_cnf, B.front_cnf in Hsat.
  rewrite Forall_forall in Hsat.
  assert (Hsat_c : B.sat_clause rho (B.slice_front c)).
  { apply Hsat. apply in_map_iff. exists c. auto. }
  unfold B.slice_front in Hsat_c. rewrite Hz in Hsat_c. simpl in Hsat_c.
  inversion Hsat_c.
Qed.

Fixpoint find_unassigned_from (a : Assign) (v : nat) : option B.Var :=
  match a with
  | [] => None
  | None :: _ => Some v
  | Some _ :: rest => find_unassigned_from rest (S v)
  end.

Definition find_unassigned (a : Assign) : option B.Var :=
  find_unassigned_from a 0.

Lemma find_unassigned_from_some : forall a base v,
  find_unassigned_from a base = Some v ->
  base <= v /\ nth_error a (v - base) = Some None.
Proof.
  induction a as [| [b |] rest IH]; intros base v H; simpl in H; try discriminate.
  - destruct (IH (S base) v H) as [Hle Hnth].
    split; [lia |].
    replace (v - base) with (S (v - S base)) by lia. exact Hnth.
  - injection H as <-. rewrite Nat.sub_diag. simpl. auto.
Qed.

Lemma find_unassigned_some : forall a v,
  find_unassigned a = Some v ->
  nth_error a v = Some None.
Proof.
  intros a v H.
  destruct (find_unassigned_from_some a 0 v H) as [_ Hnth].
  rewrite Nat.sub_0_r in Hnth. exact Hnth.
Qed.

Lemma find_unassigned_from_none : forall a base,
  find_unassigned_from a base = None ->
  forall k, k < length a -> exists b, nth_error a k = Some (Some b).
Proof.
  induction a as [| [b |] rest IH]; intros base H k Hk; simpl in *; try lia; try discriminate.
  destruct k as [| k']; [exists b; reflexivity |].
  apply (IH (S base) H k'); lia.
Qed.

Lemma find_unassigned_none : forall a,
  find_unassigned a = None ->
  forall k, k < length a -> exists b, nth_error a k = Some (Some b).
Proof.
  intros a H. exact (find_unassigned_from_none a 0 H).
Qed.

(* Total boolean evaluator for checking a completely assigned board. *)
Definition eval_clause_bool (rho : B.Env) (cl : list B.Lit) : bool :=
  existsb (B.eval_lit rho) cl.

Definition eval_cnf_bool (rho : B.Env) (F : list (list B.Lit)) : bool :=
  forallb (eval_clause_bool rho) F.

Lemma eval_cnf_bool_true_iff : forall rho F,
  eval_cnf_bool rho F = true <-> B.sat_cnf rho F.
Proof.
  intros rho F. unfold eval_cnf_bool, B.sat_cnf.
  rewrite forallb_forall, Forall_forall.
  split; intros H cl Hin; specialize (H cl Hin);
    unfold eval_clause_bool, B.sat_clause in *;
    rewrite existsb_exists, Exists_exists in *; exact H.
Qed.

Definition cnf_vars_lt (n : nat) (F : list (list B.Lit)) : Prop :=
  Forall (Forall (fun l => fst l < n)) F.

Lemma sat_cnf_env_ext : forall n F rho1 rho2,
  cnf_vars_lt n F ->
  (forall v, v < n -> rho1 v = rho2 v) ->
  B.sat_cnf rho1 F <-> B.sat_cnf rho2 F.
Proof.
  intros n F rho1 rho2 Hvars Hext.
  unfold B.sat_cnf, cnf_vars_lt in *.
  rewrite !Forall_forall in *.
  split; intros H cl Hin; specialize (H cl Hin); specialize (Hvars cl Hin);
    unfold B.sat_clause in *; rewrite !Exists_exists in *;
    rewrite Forall_forall in Hvars;
    destruct H as [l [Hinl Hl]]; exists l; split; try exact Hinl;
    specialize (Hvars l Hinl); unfold B.eval_lit in *;
    [rewrite <- Hext by exact Hvars | rewrite Hext by exact Hvars]; exact Hl.
Qed.

(* Variable-range preservation across `search_step_fwd`. *)
Lemma board_vars_lt_step_fwd : forall n b r b',
  B.wf_board b ->
  Forall (fun c => Forall (fun l => fst l < n) (B.cs_lits c)) (B.b_clauses b) ->
  B.step_fwd b r = Some b' ->
  Forall (fun c => Forall (fun l => fst l < n) (B.cs_lits c)) (B.b_clauses b').
Proof.
  intros n [cs act tr fr] r b' [Hact Hwfc] Hvars Hfwd. simpl in Hact, Hwfc, Hvars.
  destruct r as [cid idx | cid |]; simpl in Hfwd.
  - destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    destruct (nth_error cs cid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (B.cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-. simpl.
    assert (Hcid_len : cid < length cs) by lia.
    assert (Hwfc_c : B.wf_slice c)
      by (eapply Forall_forall; [exact Hwfc | eapply nth_error_In; exact Ec]).
    assert (Hvc : Forall (fun l => fst l < n) (B.cs_lits c))
      by (rewrite Forall_forall in Hvars; apply Hvars; eapply nth_error_In; exact Ec).
    rewrite Forall_forall in *. intros x Hinx.
    apply In_nth_error in Hinx. destruct Hinx as [k Hk].
    destruct (Nat.eq_dec k cid) as [-> | Hne].
    + rewrite B.nth_error_list_set_eq in Hk by exact Hcid_len.
      injection Hk as <-. simpl. rewrite Forall_forall.
      intros l Hinl.
      unfold B.wf_slice in Hwfc_c.
      apply (proj1 (B.in_list_swap_iff (B.cs_lits c) idx (B.cs_active c - 1) l ltac:(lia) ltac:(lia))) in Hinl.
      exact (Hvc l Hinl).
    + rewrite B.nth_error_list_set_neq in Hk by auto.
      apply Hvars. eapply nth_error_In; exact Hk.
  - destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    injection Hfwd as <-. simpl.
    rewrite Forall_forall in *. intros x Hinx.
    apply (proj1 (B.in_list_swap_iff cs cid (act - 1) x ltac:(lia) ltac:(lia))) in Hinx.
    exact (Hvars x Hinx).
  - destruct fr as [| fr']; [discriminate |].
    injection Hfwd as <-. exact Hvars.
Qed.

Definition state_vars_lt (n : nat) (s : SearchState) : Prop :=
  length (ss_assign s) = n /\
  Forall (fun c => Forall (fun l => fst l < n) (B.cs_lits c)) (B.b_clauses (ss_board s)).

Lemma in_firstn_in : forall {A : Type} (n : nat) (xs : list A) (x : A),
  In x (firstn n xs) -> In x xs.
Proof.
  intros A n xs x Hin. rewrite <- (firstn_skipn n xs). apply in_or_app; left; exact Hin.
Qed.

Lemma state_vars_lt_front : forall n s,
  state_vars_lt n s ->
  cnf_vars_lt n (B.front_cnf (ss_board s)).
Proof.
  intros n s [_ Hvars]. unfold cnf_vars_lt, B.front_cnf.
  rewrite Forall_forall. intros cl Hin.
  apply in_map_iff in Hin. destruct Hin as [c [<- Hinc]].
  assert (Hinc' : In c (B.b_clauses (ss_board s))) by (eapply in_firstn_in; exact Hinc).
  rewrite Forall_forall in Hvars. specialize (Hvars c Hinc').
  rewrite Forall_forall in *. intros l Hinl.
  apply Hvars. unfold B.slice_front in Hinl. eapply in_firstn_in; exact Hinl.
Qed.

Lemma state_vars_lt_step : forall n s op s',
  wf_search s ->
  state_vars_lt n s ->
  search_step_fwd s op = Some s' ->
  state_vars_lt n s'.
Proof.
  intros n [b a u] op s' [Hwfb _] [Hlen Hvars] Hfwd.
  destruct op as [cid idx | cid | v val |]; cbn [search_step_fwd ss_board ss_assign ss_utrail] in Hfwd.
  - destruct (B.step_fwd b (B.R_Shorten cid idx)) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-. split; [exact Hlen | eapply board_vars_lt_step_fwd; eauto].
  - destruct (B.step_fwd b (B.R_HideClause cid)) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-. split; [exact Hlen | eapply board_vars_lt_step_fwd; eauto].
  - destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
    injection Hfwd as <-.
    assert (Hv : v < length a) by (apply nth_error_Some; congruence).
    split; [simpl; rewrite B.list_set_length by exact Hv; exact Hlen | exact Hvars].
  - destruct (B.step_fwd b B.R_Mark) as [b' |] eqn:Eb; [| discriminate].
    injection Hfwd as <-. split; [exact Hlen | eapply board_vars_lt_step_fwd; eauto].
Qed.

Lemma state_vars_lt_steps : forall n ops s0 sn,
  wf_search s0 ->
  state_vars_lt n s0 ->
  search_steps_fwd s0 ops = Some sn ->
  state_vars_lt n sn.
Proof.
  induction ops as [| op rest IH]; intros s0 sn Hwf Hvl Hst; simpl in Hst.
  - injection Hst as <-. exact Hvl.
  - destruct (search_step_fwd s0 op) as [s1 |] eqn:E1; [| discriminate].
    destruct (search_step_conserves_mass s0 op s1 Hwf E1) as [Hwf1 _].
    apply (IH s1 sn Hwf1 (state_vars_lt_step n s0 op s1 Hwf Hvl E1) Hst).
Qed.

(* ========================================================================= *)
(* 8. Theorem 4: Zero-OOS Reversible DFS Solver (`dfs_solve`)                *)
(* ========================================================================= *)

Inductive SolveResult : Type :=
| ResSat   (rho : B.Env)
| ResUnsat
| ResAbort. (* Unreachable under `unassigned_count <= b_free`! *)

(* Helper: try one branch `v := val` inside a mark-delimited scope,          *)
(* unconditionally unwinding back to `s0` on return.                         *)
Definition run_branch
    (rec : SearchState -> SolveResult * SearchState)
    (s0 : SearchState) (v : B.Var) (val : bool) : SolveResult * SearchState :=
  match search_step_fwd s0 SO_Mark with
  | None => (ResAbort, s0)
  | Some s_m =>
      match search_step_fwd s_m (SO_Assign v val) with
      | None => (ResAbort, s0)
      | Some s_a =>
          let '(res, s_after) := rec s_a in
          match unwind_search_to_mark s_after with
          | Some s_restored => (res, s_restored)
          | None => (ResAbort, s_after)
          end
      end
  end.

(* Structural recursion on `depth : nat` (bounded by `unassigned_count s`).  *)
(* Every call propagates in-place, checks SAT/UNSAT, branches in-place on an *)
(* unassigned variable with `run_branch`, and unwinds its own propagation    *)
(* via `unwind_search_to_mark` when called from a branch!                    *)
Fixpoint dfs_core (depth : nat) (s : SearchState) : SolveResult * SearchState :=
  let '(_, s_p) := propagate s in
  if has_empty_clause (ss_board s_p) then
    (ResUnsat, s_p)
  else if Nat.eqb (B.b_active (ss_board s_p)) 0 then
    (ResSat (complete_env (ss_assign s_p)), s_p)
  else
    match find_unassigned (ss_assign s_p) with
    | None =>
        if eval_cnf_bool (complete_env (ss_assign s_p)) (B.front_cnf (ss_board s_p)) then
          (ResSat (complete_env (ss_assign s_p)), s_p)
        else
          (ResUnsat, s_p)
    | Some v =>
        match depth with
        | 0 => (ResAbort, s_p)
        | S depth' =>
            let '(res_t, s1) := run_branch (dfs_core depth') s_p v true in
            match res_t with
            | ResSat rho => (ResSat rho, s1)
            | ResAbort   => (ResAbort, s1)
            | ResUnsat   => run_branch (dfs_core depth') s1 v false
            end
        end
    end.

(* Master Inductive Theorem for `dfs_core`:                                  *)
(*   1. Never aborts (`res <> ResAbort`) whenever `unassigned_count <= depth`*)
(*      and `unassigned_count <= b_free`.                                    *)
(*   2. Produces a valid non-mark propagation trace `ops` from `s` to `s'`   *)
(*      (so an enclosing `unwind_search_to_mark` restores the exact caller). *)
(*   3. Sound for SAT (`ResSat rho -> sat_state rho s`) and                  *)
(*      sound for UNSAT (`ResUnsat -> forall rho, ~ sat_state rho s`).       *)
Theorem dfs_core_spec : forall depth n s res s_out,
  wf_search s ->
  state_vars_lt n s ->
  unassigned_count (ss_assign s) <= depth ->
  unassigned_count (ss_assign s) <= B.b_free (ss_board s) ->
  dfs_core depth s = (res, s_out) ->
  res <> ResAbort /\
  (exists ops, no_search_mark ops /\ search_steps_fwd s ops = Some s_out) /\
  match res with
  | ResSat rho => sat_state rho s
  | ResUnsat   => forall rho, ~ sat_state rho s
  | ResAbort   => False
  end.
Proof.
  induction depth as [| depth' IH]; intros n s res s_out Hwf Hvl Hdep Hbud Hcall.
  - (* depth = 0: unassigned_count = 0, so no branching is needed *)
    simpl in Hcall.
    destruct (propagate s) as [ops_p s_p] eqn:Eprop.
    destruct (propagate_fuel_spec _ s ops_p s_p Hwf Eprop)
      as [Hnm_p [Hst_p [Hwf_p [Hfr_p [Huc_p Heq_p]]]]].
    destruct (has_empty_clause (ss_board s_p)) eqn:Eemp.
    + injection Hcall as <- <-.
      split; [discriminate | split; [exists ops_p; auto |]].
      intros rho Hsat. apply Heq_p in Hsat. destruct Hsat as [_ Hcnf].
      exact (has_empty_clause_unsat (ss_board s_p) rho (proj1 Hwf_p) Eemp Hcnf).
    + destruct (Nat.eqb_spec (B.b_active (ss_board s_p)) 0) as [Hact0 | Hact_nz].
      * injection Hcall as <- <-.
        split; [discriminate | split; [exists ops_p; auto |]].
        apply Heq_p. split; [apply complete_env_extends |].
        unfold B.sat_cnf, B.front_cnf. rewrite Hact0. simpl. constructor.
      * destruct (find_unassigned (ss_assign s_p)) as [v |] eqn:Ev.
        -- (* Impossible: v unassigned -> unassigned_count >= 1, contradicting <= 0 *)
           pose proof (unassigned_count_pos_of_none _ _ (find_unassigned_some _ _ Ev)) as Hpos.
           lia.
        -- destruct (eval_cnf_bool (complete_env (ss_assign s_p)) (B.front_cnf (ss_board s_p))) eqn:Eev.
           ++ injection Hcall as <- <-.
              split; [discriminate | split; [exists ops_p; auto |]].
              apply Heq_p. split; [apply complete_env_extends |].
              apply eval_cnf_bool_true_iff. exact Eev.
           ++ injection Hcall as <- <-.
              split; [discriminate | split; [exists ops_p; auto |]].
              intros rho Hsat. apply Heq_p in Hsat. destruct Hsat as [Hext Hcnf].
              assert (Hvl_p : state_vars_lt n s_p) by (exact (state_vars_lt_steps n ops_p s s_p Hwf Hvl Hst_p)).
              assert (Hagree : forall v, v < n -> rho v = complete_env (ss_assign s_p) v).
              { intros v Hv. destruct Hvl_p as [Hlen_p _].
                destruct (find_unassigned_none (ss_assign s_p) Ev v ltac:(lia)) as [b Hb].
                unfold complete_env. rewrite Hb. exact (Hext v b Hb). }
              apply (sat_cnf_env_ext n _ rho (complete_env (ss_assign s_p))
                (state_vars_lt_front n s_p Hvl_p) Hagree) in Hcnf.
              apply eval_cnf_bool_true_iff in Hcnf. congruence.
  - (* depth = S depth' *)
    simpl in Hcall.
    destruct (propagate s) as [ops_p s_p] eqn:Eprop.
    destruct (propagate_fuel_spec _ s ops_p s_p Hwf Eprop)
      as [Hnm_p [Hst_p [Hwf_p [Hfr_p [Huc_p Heq_p]]]]].
    assert (Hvl_p : state_vars_lt n s_p) by (exact (state_vars_lt_steps n ops_p s s_p Hwf Hvl Hst_p)).
    destruct (has_empty_clause (ss_board s_p)) eqn:Eemp.
    + injection Hcall as <- <-.
      split; [discriminate | split; [exists ops_p; auto |]].
      intros rho Hsat. apply Heq_p in Hsat. destruct Hsat as [_ Hcnf].
      exact (has_empty_clause_unsat (ss_board s_p) rho (proj1 Hwf_p) Eemp Hcnf).
    + destruct (Nat.eqb_spec (B.b_active (ss_board s_p)) 0) as [Hact0 | Hact_nz].
      * injection Hcall as <- <-.
        split; [discriminate | split; [exists ops_p; auto |]].
        apply Heq_p. split; [apply complete_env_extends |].
        unfold B.sat_cnf, B.front_cnf. rewrite Hact0. simpl. constructor.
      * destruct (find_unassigned (ss_assign s_p)) as [v |] eqn:Ev.
        -- (* Branching on unassigned variable `v` *)
           pose proof (find_unassigned_some _ _ Ev) as Hv_none.
           pose proof (unassigned_count_pos_of_none _ _ Hv_none) as Huc_pos.
           assert (Hfr_pos : 1 <= B.b_free (ss_board s_p)) by lia.
           (* Step 1: `SO_Mark` succeeds because `b_free >= 1` *)
           assert (Hmark_ex : exists s_m, search_step_fwd s_p SO_Mark = Some s_m /\
                                          B.b_free (ss_board s_m) + 1 = B.b_free (ss_board s_p) /\
                                          ss_assign s_m = ss_assign s_p).
           { destruct (ss_board s_p) as [cs act tr [| fr']] eqn:Eb; simpl in Hfr_pos; [lia |].
             unfold search_step_fwd; rewrite Eb; simpl.
             eexists; repeat split; simpl; lia. }
           destruct Hmark_ex as [s_m [Emark [Hfr_m Ha_m]]].
           destruct (search_step_conserves_mass s_p SO_Mark s_m Hwf_p Emark) as [Hwf_m _].
           assert (Hvl_m : state_vars_lt n s_m) by (exact (state_vars_lt_step n s_p SO_Mark s_m Hwf_p Hvl_p Emark)).
           (* Helper lemma for one branch `val : bool` from `s_p` *)
           assert (Hbranch : forall val,
             exists res_b,
               run_branch (dfs_core depth') s_p v val = (res_b, s_p) /\
               res_b <> ResAbort /\
               match res_b with
               | ResSat rho => sat_state rho s_p
               | ResUnsat   => forall rho, sat_state rho s_p -> rho v <> val
               | ResAbort   => False
               end).
           { intro val. unfold run_branch. rewrite Emark.
             assert (Ea : exists s_a, search_step_fwd s_m (SO_Assign v val) = Some s_a).
             { unfold search_step_fwd. rewrite Ha_m, Hv_none. eexists; reflexivity. }
             destruct Ea as [s_a Eass]. rewrite Eass.
             destruct (search_step_conserves_mass s_m (SO_Assign v val) s_a Hwf_m Eass)
               as [Hwf_a _].
             assert (Hvl_a : state_vars_lt n s_a) by (exact (state_vars_lt_step n s_m (SO_Assign v val) s_a Hwf_m Hvl_m Eass)).
             assert (Huc_a : unassigned_count (ss_assign s_a) + 1 = unassigned_count (ss_assign s_p)).
             { unfold search_step_fwd in Eass. rewrite Ha_m, Hv_none in Eass.
               injection Eass as <-. simpl.
               apply unassigned_count_set_some. exact Hv_none. }
             assert (Hfr_a : B.b_free (ss_board s_a) = B.b_free (ss_board s_m)).
             { unfold search_step_fwd in Eass. rewrite Ha_m, Hv_none in Eass.
               injection Eass as <-. reflexivity. }
             destruct (dfs_core depth' s_a) as [res_b s_after] eqn:Erec.
             destruct (IH n s_a res_b s_after Hwf_a Hvl_a ltac:(lia) ltac:(lia) Erec)
               as [Hnab [[ops_b [Hnm_b Hst_b]] Hsem_b]].
             assert (Hst_full : search_steps_fwd s_m (SO_Assign v val :: ops_b) = Some s_after)
               by (cbn [search_steps_fwd]; rewrite Eass; exact Hst_b).
             assert (Hnm_full : no_search_mark (SO_Assign v val :: ops_b))
               by (constructor; [discriminate | exact Hnm_b]).
             destruct (search_scope_unwind_exact s_p s_m (SO_Assign v val :: ops_b) s_after
               Hwf_p Emark Hnm_full Hst_full) as [Hunw _].
             rewrite Hunw. exists res_b. split; [reflexivity | split; [exact Hnab |]].
             assert (Hsat_a : forall rho, sat_state rho s_a <-> (sat_state rho s_p /\ rho v = val)).
             { intro rho. unfold search_step_fwd in Eass, Emark.
               destruct (ss_board s_p) as [cs act tr [| fr']] eqn:Eb; simpl in Emark; [discriminate |].
               injection Emark as <-. simpl in Eass. rewrite Hv_none in Eass.
               injection Eass as <-. unfold sat_state; simpl. rewrite Eb. simpl.
               split.
               - intros [Hext Hcnf].
                 destruct (extends_env_set_inv _ _ _ _ Hv_none Hext) as [Hext0 Hrv].
                 auto.
               - intros [[Hext0 Hcnf] Hrv]. split; [| exact Hcnf].
                 apply extends_env_set; [apply nth_error_Some; congruence | exact Hext0 | exact Hrv]. }
             destruct res_b as [rho | |]; [| | contradiction].
             - apply Hsat_a in Hsem_b. exact (proj1 Hsem_b).
             - intros rho Hsat_p Hrv. apply (Hsem_b rho). apply Hsat_a. auto. }
           (* Combine the true and false branches *)
           destruct (Hbranch true) as [res_t [Ebt [Hnab_t Hsem_t]]].
           rewrite Ebt in Hcall.
           destruct res_t as [rho | |]; [| | contradiction].
           ++ injection Hcall as <- <-.
              split; [discriminate | split; [exists ops_p; auto |]].
              apply Heq_p. exact Hsem_t.
           ++ destruct (Hbranch false) as [res_f [Ebf [Hnab_f Hsem_f]]].
              rewrite Ebf in Hcall. injection Hcall as <- <-.
              split; [exact Hnab_f | split; [exists ops_p; auto |]].
              destruct res_f as [rho | |]; [| | contradiction].
              ** apply Heq_p. exact Hsem_f.
              ** intros rho Hsat. apply Heq_p in Hsat.
                 destruct (rho v) eqn:Erv.
                 --- exact (Hsem_t rho Hsat Erv).
                 --- exact (Hsem_f rho Hsat Erv).
        -- (* No unassigned variables left *)
           destruct (eval_cnf_bool (complete_env (ss_assign s_p)) (B.front_cnf (ss_board s_p))) eqn:Eev.
           ++ injection Hcall as <- <-.
              split; [discriminate | split; [exists ops_p; auto |]].
              apply Heq_p. split; [apply complete_env_extends |].
              apply eval_cnf_bool_true_iff. exact Eev.
           ++ injection Hcall as <- <-.
              split; [discriminate | split; [exists ops_p; auto |]].
              intros rho Hsat. apply Heq_p in Hsat. destruct Hsat as [Hext Hcnf].
              assert (Hagree : forall v, v < n -> rho v = complete_env (ss_assign s_p) v).
              { intros v Hv. destruct Hvl_p as [Hlen_p _].
                destruct (find_unassigned_none (ss_assign s_p) Ev v ltac:(lia)) as [b Hb].
                unfold complete_env. rewrite Hb. exact (Hext v b Hb). }
              apply (sat_cnf_env_ext n _ rho (complete_env (ss_assign s_p))
                (state_vars_lt_front n s_p Hvl_p) Hagree) in Hcnf.
              apply eval_cnf_bool_true_iff in Hcnf. congruence.
Qed.

(* Top-level reversible solver with outer mark scope so even root-level      *)
(* propagation is unwound back to the exact initial state `s0`.              *)
Definition dfs_solve (F : list (list B.Lit)) (nvars : nat)
  : SolveResult * SearchState :=
  let s0 := init_search F nvars in
  match search_step_fwd s0 SO_Mark with
  | None => (ResAbort, s0)
  | Some s_m =>
      let '(res, s_after) := dfs_core nvars s_m in
      match unwind_search_to_mark s_after with
      | Some s_restored => (res, s_restored)
      | None => (ResAbort, s_after)
      end
  end.

(* ========================================================================= *)
(* 9. Top-Level Soundness, Completeness, Exact Restoration & Linear Space    *)
(* ========================================================================= *)

Lemma init_search_vars_lt : forall F nvars,
  cnf_vars_lt nvars F ->
  state_vars_lt nvars (init_search F nvars).
Proof.
  intros F nvars Hvars. unfold state_vars_lt, init_search; simpl.
  split; [apply repeat_length |].
  unfold cnf_vars_lt in Hvars.
  rewrite Forall_forall in *. intros c Hinc.
  apply in_map_iff in Hinc. destruct Hinc as [cl [<- Hincl]].
  simpl. exact (Hvars cl Hincl).
Qed.

Theorem dfs_solve_sound_complete_and_reversible : forall F nvars res s_final,
  cnf_vars_lt nvars F ->
  dfs_solve F nvars = (res, s_final) ->
  (* 1. Exact Leibniz restoration of the initial board and assignment *)
  s_final = init_search F nvars /\
  (* 2. Zero-OOS completeness: never aborts *)
  res <> ResAbort /\
  (* 3. Full SAT & UNSAT soundness *)
  match res with
  | ResSat rho => B.sat_cnf rho F
  | ResUnsat   => forall rho, ~ B.sat_cnf rho F
  | ResAbort   => False
  end.
Proof.
  intros F nvars res s_final Hvars Hsolve.
  unfold dfs_solve in Hsolve.
  set (s0 := init_search F nvars) in *.
  assert (Hwf0 : wf_search s0) by apply init_search_wf.
  assert (Hvl0 : state_vars_lt nvars s0) by (apply init_search_vars_lt; exact Hvars).
  assert (Emark : search_step_fwd s0 SO_Mark =
                  Some (mkSearch (B.mkBoard (map (fun cl => B.mkSlice cl (length cl)) F)
                                            (length F) [B.U_Mark] nvars)
                                 (repeat None nvars) [SU_Mark]))
    by reflexivity.
  rewrite Emark in Hsolve.
  set (s_m := mkSearch (B.mkBoard (map (fun cl => B.mkSlice cl (length cl)) F)
                                  (length F) [B.U_Mark] nvars)
                       (repeat None nvars) [SU_Mark]) in *.
  destruct (search_step_conserves_mass s0 SO_Mark s_m Hwf0 Emark) as [Hwf_m _].
  assert (Hvl_m : state_vars_lt nvars s_m) by (exact (state_vars_lt_step nvars s0 SO_Mark s_m Hwf0 Hvl0 Emark)).
  assert (Huc_m : unassigned_count (ss_assign s_m) = nvars)
    by (simpl; apply unassigned_count_repeat_none).
  assert (Hfr_m : B.b_free (ss_board s_m) = nvars) by reflexivity.
  destruct (dfs_core nvars s_m) as [res_c s_after] eqn:Ecore.
  destruct (dfs_core_spec nvars nvars s_m res_c s_after Hwf_m Hvl_m ltac:(lia) ltac:(lia) Ecore)
    as [Hnab [[ops [Hnm Hst]] Hsem]].
  destruct (search_scope_unwind_exact s0 s_m ops s_after Hwf0 Emark Hnm Hst) as [Hunw _].
  rewrite Hunw in Hsolve.
  injection Hsolve as <- <-.
  assert (Hfront_m : B.front_cnf (ss_board s_m) = F).
  { change (B.front_cnf (ss_board s_m)) with (B.front_cnf (B.init_board F (S nvars))).
    apply B.init_board_front. }
  assert (Hext_m : forall rho, extends_env (ss_assign s_m) rho).
  { intros rho v b Hv. simpl in Hv.
    apply nth_error_In in Hv. apply repeat_spec in Hv. discriminate. }
  split; [reflexivity | split; [exact Hnab |]].
  destruct res_c as [rho | |]; [| | contradiction].
  - destruct Hsem as [_ Hcnf]. rewrite Hfront_m in Hcnf. exact Hcnf.
  - intros rho Hcnf. apply (Hsem rho).
    split; [apply Hext_m | rewrite Hfront_m; exact Hcnf].
Qed.
