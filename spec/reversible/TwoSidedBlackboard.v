(* ========================================================================= *)
(* TwoSidedBlackboard.v — Reversible In-Place SAT Blackboard Prototype       *)
(*                                                                           *)
(* Metaphor & Architecture:                                                  *)
(*   The blackboard has two sides backed by fixed-size buffers:              *)
(*     - Front side: active clauses (0 .. b_active - 1), each with active    *)
(*       literals (0 .. cs_active - 1).                                      *)
(*     - Back side:  hidden clauses (b_active .. N - 1), falsified literals  *)
(*       sitting in-place in each clause slice (cs_active .. len - 1),       *)
(*       and the reversible undo ledger `b_trail`.                           *)
(*                                                                           *)
(* Core Theorems (0 Axioms, 0 Admitted):                                     *)
(*   1. Exact Invertibility:  `step_fwd b r = Some b' -> step_bwd b' = Some b` *)
(*      and multi-step exact round-trip (Leibniz equality).                  *)
(*   2. Chalk Conservation:   `chalk_mass b' = chalk_mass b` across every    *)
(*      forward and backward step, yielding a strict linear-space bound:     *)
(*      backing buffers never grow, and `length b_trail <= M0 + L0 + S0`.    *)
(*   3. Composable Scopes:    `R_Mark` + arbitrary steps + `unwind_to_mark`  *)
(*      recovers the exact pre-scope board with zero net chalk loss.         *)
(*   4. SoundRewrite Bridge:  Valid `R_Shorten` (unit falsification) and     *)
(*      `R_HideClause` (tautology / forward subsumption) satisfy the exact   *)
(*      `SoundRewrite` interface from `spec/BlackboardSpec.v`.               *)
(* ========================================================================= *)

Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.micromega.Lia.

Import ListNotations.
Require Import ListLengths.

(* ========================================================================= *)
(* 1. Core SAT Syntax & Semantics (aligned verbatim with BlackboardSpec.v)   *)
(* ========================================================================= *)

Definition Var := nat.
Definition Lit := (Var * bool)%type. (* (var, true = pos, false = neg) *)
Definition Env := Var -> bool.

Definition neg_lit (l : Lit) : Lit := (fst l, negb (snd l)).

Definition lit_eqb (a b : Lit) : bool :=
  Nat.eqb (fst a) (fst b) && Bool.eqb (snd a) (snd b).

Definition eval_lit (rho : Env) (l : Lit) : bool :=
  if snd l then rho (fst l) else negb (rho (fst l)).

Definition sat_clause (rho : Env) (cl : list Lit) : Prop :=
  Exists (fun l => eval_lit rho l = true) cl.

Definition sat_cnf (rho : Env) (F : list (list Lit)) : Prop :=
  Forall (sat_clause rho) F.

(* Exact `SoundRewrite` contract from `BlackboardSpec.v` (line 4151). *)
Definition SoundRewrite (F F' : list (list Lit)) (lift : Env -> Env) : Prop :=
  (forall r, sat_cnf r F' -> sat_cnf (lift r) F) /\
  ((exists r, sat_cnf r F) -> (exists r', sat_cnf r' F')).

Lemma lit_eqb_eq : forall a b, lit_eqb a b = true <-> a = b.
Proof.
  intros [v1 s1] [v2 s2]. unfold lit_eqb; simpl.
  rewrite andb_true_iff, Nat.eqb_eq, eqb_true_iff.
  split; [intros [Hv Hs]; subst; reflexivity | intro H; inversion H; auto].
Qed.

Lemma eval_neg_lit : forall rho l,
  eval_lit rho (neg_lit l) = negb (eval_lit rho l).
Proof.
  intros rho [v [|]]; unfold eval_lit, neg_lit; simpl;
    [reflexivity | rewrite negb_involutive; reflexivity].
Qed.

Lemma sound_rewrite_id : forall F, SoundRewrite F F (fun r => r).
Proof.
  intro F. split; auto.
Qed.

Lemma sound_rewrite_comp : forall F F1 F2 l1 l2,
  SoundRewrite F F1 l1 ->
  SoundRewrite F1 F2 l2 ->
  SoundRewrite F F2 (fun r => l1 (l2 r)).
Proof.
  intros F F1 F2 l1 l2 [H1s H1c] [H2s H2c]. split.
  - intros r Hr. exact (H1s _ (H2s _ Hr)).
  - intro Hsat. exact (H2c (H1c Hsat)).
Qed.

(* ========================================================================= *)
(* 2. Fixed-Buffer In-Place Primitives: `list_set` and `list_swap`           *)
(* ========================================================================= *)

Definition list_set {A : Type} (xs : list A) (i : nat) (v : A) : list A :=
  firstn i xs ++ [v] ++ skipn (S i) xs.

Definition list_swap {A : Type} (xs : list A) (i j : nat) : list A :=
  match nth_error xs i, nth_error xs j with
  | Some vi, Some vj =>
      if Nat.eqb i j then xs
      else list_set (list_set xs i vj) j vi
  | _, _ => xs
  end.

Lemma list_eq_nth_error : forall {A : Type} (xs ys : list A),
  (forall k, nth_error xs k = nth_error ys k) -> xs = ys.
Proof.
  induction xs as [| x xs IH]; intros [| y ys] H.
  - reflexivity.
  - specialize (H 0); simpl in H; discriminate.
  - specialize (H 0); simpl in H; discriminate.
  - pose proof (H 0) as H0; simpl in H0; injection H0 as ->.
    f_equal. apply IH. intro k. exact (H (S k)).
Qed.

Lemma list_split_nth_error : forall {A : Type} (xs : list A) i v,
  nth_error xs i = Some v ->
  xs = firstn i xs ++ [v] ++ skipn (S i) xs.
Proof.
  induction xs as [| x xs IH]; intros [| i] v H; simpl in H.
  - discriminate.
  - discriminate.
  - injection H as ->. reflexivity.
  - simpl. f_equal. apply IH. exact H.
Qed.


Lemma nth_error_firstn_lt : forall {A : Type} (xs : list A) n k,
  k < n -> nth_error (firstn n xs) k = nth_error xs k.
Proof.
  induction xs as [| x xs IH]; intros [| n] [| k] H; simpl; try lia; auto.
  apply IH; lia.
Qed.

Lemma nth_error_skipn_eq : forall {A : Type} (xs : list A) n k,
  nth_error (skipn n xs) k = nth_error xs (n + k).
Proof.
  induction xs as [| x xs IH]; intros [| n] k; simpl; auto.
  destruct k; reflexivity.
Qed.

Lemma list_set_length : forall {A : Type} (xs : list A) i v,
  i < length xs -> length (list_set xs i v) = length xs.
Proof.
  intros A xs i v Hi. unfold list_set.
  rewrite !len_append, firstn_length_le, len_skip by lia.
  simpl. lia.
Qed.

Lemma nth_error_list_set_eq : forall {A : Type} (xs : list A) i v,
  i < length xs -> nth_error (list_set xs i v) i = Some v.
Proof.
  intros A xs i v Hi. unfold list_set.
  rewrite nth_error_app2 by (rewrite firstn_length_le; lia).
  rewrite firstn_length_le by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma nth_error_list_set_neq : forall {A : Type} (xs : list A) i j v,
  i < length xs -> j <> i -> nth_error (list_set xs i v) j = nth_error xs j.
Proof.
  intros A xs i j v Hi Hne. unfold list_set.
  destruct (Nat.lt_ge_cases j i) as [Hlt | Hge].
  - rewrite nth_error_app1 by (rewrite firstn_length_le; lia).
    rewrite nth_error_firstn_lt by lia. reflexivity.
  - rewrite nth_error_app2 by (rewrite firstn_length_le; lia).
    rewrite firstn_length_le by lia.
    replace (j - i) with (S (j - S i)) by lia.
    cbn [app nth_error]. rewrite nth_error_skipn_eq.
    f_equal. lia.
Qed.

Lemma list_swap_length : forall {A : Type} (xs : list A) i j,
  length (list_swap xs i j) = length xs.
Proof.
  intros A xs i j. unfold list_swap.
  destruct (nth_error xs i) as [vi |] eqn:Hi; [| reflexivity].
  destruct (nth_error xs j) as [vj |] eqn:Hj; [| reflexivity].
  destruct (Nat.eqb i j); [reflexivity |].
  assert (Hi' : i < length xs) by (apply nth_error_Some; congruence).
  assert (Hj' : j < length xs) by (apply nth_error_Some; congruence).
  rewrite list_set_length; [apply list_set_length; exact Hi' |].
  rewrite list_set_length; assumption.
Qed.

Lemma nth_error_list_swap_i : forall {A : Type} (xs : list A) i j,
  i < length xs -> j < length xs ->
  nth_error (list_swap xs i j) i = nth_error xs j.
Proof.
  intros A xs i j Hi Hj. unfold list_swap.
  destruct (nth_error xs i) as [vi |] eqn:Evi;
    [| apply nth_error_None in Evi; lia].
  destruct (nth_error xs j) as [vj |] eqn:Evj;
    [| apply nth_error_None in Evj; lia].
  destruct (Nat.eqb_spec i j) as [-> | Hne].
  - congruence.
  - rewrite nth_error_list_set_neq; [| rewrite list_set_length; lia | auto].
    apply nth_error_list_set_eq; exact Hi.
Qed.

Lemma nth_error_list_swap_j : forall {A : Type} (xs : list A) i j,
  i < length xs -> j < length xs ->
  nth_error (list_swap xs i j) j = nth_error xs i.
Proof.
  intros A xs i j Hi Hj. unfold list_swap.
  destruct (nth_error xs i) as [vi |] eqn:Evi;
    [| apply nth_error_None in Evi; lia].
  destruct (nth_error xs j) as [vj |] eqn:Evj;
    [| apply nth_error_None in Evj; lia].
  destruct (Nat.eqb_spec i j) as [-> | Hne].
  - congruence.
  - apply nth_error_list_set_eq. rewrite list_set_length; assumption.
Qed.

Lemma nth_error_list_swap_other : forall {A : Type} (xs : list A) i j k,
  i < length xs -> j < length xs -> k <> i -> k <> j ->
  nth_error (list_swap xs i j) k = nth_error xs k.
Proof.
  intros A xs i j k Hi Hj Hki Hkj. unfold list_swap.
  destruct (nth_error xs i) as [vi |] eqn:Evi;
    [| apply nth_error_None in Evi; lia].
  destruct (nth_error xs j) as [vj |] eqn:Evj;
    [| apply nth_error_None in Evj; lia].
  destruct (Nat.eqb_spec i j) as [-> | Hne]; [reflexivity |].
  rewrite nth_error_list_set_neq; [| rewrite list_set_length; lia | exact Hkj].
  apply nth_error_list_set_neq; assumption.
Qed.

Lemma list_swap_involutive : forall {A : Type} (xs : list A) i j,
  i < length xs -> j < length xs ->
  list_swap (list_swap xs i j) i j = xs.
Proof.
  intros A xs i j Hi Hj.
  apply list_eq_nth_error. intro k.
  pose proof (list_swap_length xs i j) as Hlen.
  destruct (Nat.eq_dec k i) as [-> | Hki].
  - rewrite nth_error_list_swap_i by lia.
    apply nth_error_list_swap_j; assumption.
  - destruct (Nat.eq_dec k j) as [-> | Hkj].
    + rewrite nth_error_list_swap_j by lia.
      apply nth_error_list_swap_i; assumption.
    + rewrite nth_error_list_swap_other by lia.
      apply nth_error_list_swap_other; assumption.
Qed.

Lemma list_set_id : forall {A : Type} (xs : list A) i v,
  nth_error xs i = Some v -> list_set xs i v = xs.
Proof.
  intros A xs i v H. symmetry. apply list_split_nth_error. exact H.
Qed.

(* Prefix-preserving swap: swapping within `0 .. n-1` preserves `skipn n`. *)
Lemma firstn_list_swap_inside : forall {A : Type} (xs : list A) n i j,
  i < n -> j < n -> n <= length xs ->
  firstn n (list_swap xs i j) = list_swap (firstn n xs) i j.
Proof.
  intros A xs n i j Hi Hj Hn.
  apply list_eq_nth_error. intro k.
  assert (Hlen_f : length (firstn n xs) = n) by (apply firstn_length_le; lia).
  destruct (Nat.lt_ge_cases k n) as [Hkn | Hkn].
  - rewrite nth_error_firstn_lt by lia.
    destruct (Nat.eq_dec k i) as [-> | Hki].
    + rewrite !nth_error_list_swap_i by lia.
      rewrite nth_error_firstn_lt by lia. reflexivity.
    + destruct (Nat.eq_dec k j) as [-> | Hkj].
      * rewrite !nth_error_list_swap_j by lia.
        rewrite nth_error_firstn_lt by lia. reflexivity.
      * rewrite !nth_error_list_swap_other by lia.
        rewrite nth_error_firstn_lt by lia. reflexivity.
  - rewrite (proj2 (nth_error_None (firstn n (list_swap xs i j)) _))
      by (rewrite firstn_length_le; [lia | rewrite list_swap_length; lia]).
    rewrite (proj2 (nth_error_None (list_swap (firstn n xs) i j) _))
      by (rewrite list_swap_length; lia).
    reflexivity.
Qed.

(* Summing a weight function over a list — invariant under swaps. *)
Fixpoint sum_by {A : Type} (f : A -> nat) (xs : list A) : nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sum_by f rest
  end.

Lemma sum_by_app : forall {A : Type} (f : A -> nat) xs ys,
  sum_by f (xs ++ ys) = sum_by f xs + sum_by f ys.
Proof.
  induction xs as [| x xs IH]; intro ys; simpl; [reflexivity | rewrite IH; lia].
Qed.

Lemma sum_by_list_set : forall {A : Type} (f : A -> nat) xs i old v,
  nth_error xs i = Some old ->
  sum_by f (list_set xs i v) + f old = sum_by f xs + f v.
Proof.
  intros A f xs i old v Hold.
  unfold list_set.
  pose proof (list_split_nth_error xs i old Hold) as Hsplit.
  rewrite Hsplit at 3.
  rewrite !sum_by_app. simpl. lia.
Qed.

Lemma sum_by_list_swap : forall {A : Type} (f : A -> nat) xs i j,
  sum_by f (list_swap xs i j) = sum_by f xs.
Proof.
  intros A f xs i j. unfold list_swap.
  destruct (nth_error xs i) as [vi |] eqn:Hi; [| reflexivity].
  destruct (nth_error xs j) as [vj |] eqn:Hj; [| reflexivity].
  destruct (Nat.eqb_spec i j) as [-> | Hne]; [reflexivity |].
  assert (Hi' : i < length xs) by (apply nth_error_Some; congruence).
  assert (Hj' : j < length xs) by (apply nth_error_Some; congruence).
  assert (H1 : sum_by f (list_set xs i vj) + f vi = sum_by f xs + f vj)
    by (apply sum_by_list_set; exact Hi).
  assert (Hj2 : nth_error (list_set xs i vj) j = Some vj)
    by (rewrite nth_error_list_set_neq by lia; exact Hj).
  assert (H2 : sum_by f (list_set (list_set xs i vj) j vi) + f vj =
               sum_by f (list_set xs i vj) + f vi)
    by (apply sum_by_list_set; exact Hj2).
  lia.
Qed.

Lemma sum_by_firstn_S : forall {A : Type} (f : A -> nat) xs n x,
  nth_error xs n = Some x ->
  sum_by f (firstn (S n) xs) = sum_by f (firstn n xs) + f x.
Proof.
  induction xs as [| y xs IH]; intros [| n] x H; simpl in *.
  - discriminate.
  - discriminate.
  - injection H as ->. lia.
  - rewrite (IH n x H). lia.
Qed.

Lemma sum_by_skipn_S : forall {A : Type} (f : A -> nat) xs n x,
  nth_error xs n = Some x ->
  sum_by f (skipn n xs) = f x + sum_by f (skipn (S n) xs).
Proof.
  induction xs as [| y xs IH]; intros [| n] x H; simpl in *.
  - discriminate.
  - discriminate.
  - injection H as ->. reflexivity.
  - apply IH. exact H.
Qed.

Lemma sum_by_firstn_skipn : forall {A : Type} (f : A -> nat) xs n,
  sum_by f (firstn n xs) + sum_by f (skipn n xs) = sum_by f xs.
Proof.
  intros A f xs n. rewrite <- sum_by_app, firstn_skipn. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. Two-Sided Blackboard State, Well-Formedness, and Chalk Mass            *)
(* ========================================================================= *)

Record ClauseSlice := mkSlice {
  cs_lits   : list Lit;
  cs_active : nat;
}.

Definition wf_slice (c : ClauseSlice) : Prop :=
  cs_active c <= length (cs_lits c).

Inductive UndoOp : Type :=
| U_Shorten    (cid idx : nat)
| U_HideClause (cid : nat)
| U_Mark.

Inductive Rule : Type :=
| R_Shorten    (cid idx : nat)
| R_HideClause (cid : nat)
| R_Mark.

Record Board := mkBoard {
  b_clauses : list ClauseSlice;
  b_active  : nat;
  b_trail   : list UndoOp;
  b_free    : nat;
}.

Definition wf_board (b : Board) : Prop :=
  b_active b <= length (b_clauses b) /\
  Forall wf_slice (b_clauses b).

(* Front-side projection to the exact CNF type of `BlackboardSpec.v`. *)
Definition slice_front (c : ClauseSlice) : list Lit :=
  firstn (cs_active c) (cs_lits c).

Definition front_cnf (b : Board) : list (list Lit) :=
  map slice_front (firstn (b_active b) (b_clauses b)).

(* Initialize a two-sided board from a CNF `F` and a scope-mark budget `S`. *)
Definition init_board (F : list (list Lit)) (S : nat) : Board :=
  mkBoard (map (fun cl => mkSlice cl (length cl)) F) (length F) [] S.

Lemma init_board_wf : forall F S, wf_board (init_board F S).
Proof.
  intros F S. unfold wf_board, init_board; simpl. split.
  - rewrite len_map. lia.
  - rewrite Forall_forall. intros c Hin.
    apply in_map_iff in Hin. destruct Hin as [cl [<- _]].
    unfold wf_slice; simpl. lia.
Qed.

Lemma init_board_front : forall F S, front_cnf (init_board F S) = F.
Proof.
  intros F S. unfold front_cnf, init_board; simpl.
  rewrite firstn_all2 by (rewrite len_map; lia).
  rewrite map_map. induction F as [| cl F IH]; simpl; [reflexivity |].
  f_equal; [unfold slice_front; simpl; apply firstn_all | exact IH].
Qed.

(* ------------------------------------------------------------------------- *)
(* Chalk Mass: exact conservation potential across front, back, and free     *)
(*                                                                           *)
(* - Active clause `c` contributes `1 + cs_active c` to the front side.      *)
(* - Hidden clause `c` retains `cs_active c` on the back side (its header    *)
(*   unit moved into `U_HideClause` on `b_trail`).                           *)
(* - Every `U_Shorten` moves 1 active lit from front to `b_trail`.           *)
(* - Every `U_HideClause` moves 1 active clause header from front to         *)
(*   `b_trail` and shifts its `cs_active` lits from front to hidden-back.    *)
(* - Every `U_Mark` moves 1 token from `b_free` to `b_trail`.                *)
(* ------------------------------------------------------------------------- *)

Definition front_potential (b : Board) : nat :=
  sum_by (fun c => 1 + cs_active c) (firstn (b_active b) (b_clauses b)).

Definition hidden_active_lits (b : Board) : nat :=
  sum_by cs_active (skipn (b_active b) (b_clauses b)).

Definition chalk_mass (b : Board) : nat :=
  front_potential b + hidden_active_lits b + length (b_trail b) + b_free b.

Definition total_backing_lits (b : Board) : nat :=
  sum_by (fun c => length (cs_lits c)) (b_clauses b).

(* ========================================================================= *)
(* 4. Forward and Backward Transitions                                       *)
(* ========================================================================= *)

Definition step_fwd (b : Board) (r : Rule) : option Board :=
  match r with
  | R_Shorten cid idx =>
      if Nat.ltb cid (b_active b) then
        match nth_error (b_clauses b) cid with
        | Some c =>
            if Nat.ltb idx (cs_active c) then
              let last := cs_active c - 1 in
              let c' := mkSlice (list_swap (cs_lits c) idx last) last in
              Some (mkBoard
                (list_set (b_clauses b) cid c')
                (b_active b)
                (U_Shorten cid idx :: b_trail b)
                (b_free b))
            else None
        | None => None
        end
      else None
  | R_HideClause cid =>
      if Nat.ltb cid (b_active b) then
        let last := b_active b - 1 in
        Some (mkBoard
          (list_swap (b_clauses b) cid last)
          last
          (U_HideClause cid :: b_trail b)
          (b_free b))
      else None
  | R_Mark =>
      match b_free b with
      | 0 => None
      | S f' => Some (mkBoard (b_clauses b) (b_active b) (U_Mark :: b_trail b) f')
      end
  end.

Definition step_bwd (b : Board) : option Board :=
  match b_trail b with
  | [] => None
  | U_Shorten cid idx :: rest =>
      if Nat.ltb cid (b_active b) then
        match nth_error (b_clauses b) cid with
        | Some c =>
            let pos := cs_active c in
            if Nat.ltb pos (length (cs_lits c)) then
              if Nat.leb idx pos then
                let c' := mkSlice (list_swap (cs_lits c) idx pos) (S pos) in
                Some (mkBoard
                  (list_set (b_clauses b) cid c')
                  (b_active b)
                  rest
                  (b_free b))
              else None
            else None
        | None => None
        end
      else None
  | U_HideClause cid :: rest =>
      let pos := b_active b in
      if Nat.ltb pos (length (b_clauses b)) then
        if Nat.leb cid pos then
          Some (mkBoard
            (list_swap (b_clauses b) cid pos)
            (S pos)
            rest
            (b_free b))
        else None
      else None
  | U_Mark :: rest =>
      Some (mkBoard (b_clauses b) (b_active b) rest (S (b_free b)))
  end.

(* Multi-step forward and backward drivers. *)
Fixpoint steps_fwd (b : Board) (rs : list Rule) : option Board :=
  match rs with
  | [] => Some b
  | r :: rest =>
      match step_fwd b r with
      | Some b' => steps_fwd b' rest
      | None => None
      end
  end.

Fixpoint steps_bwd (b : Board) (k : nat) : option Board :=
  match k with
  | 0 => Some b
  | S k' =>
      match step_bwd b with
      | Some b' => steps_bwd b' k'
      | None => None
      end
  end.

(* ========================================================================= *)
(* 5. Rung 1: Exact Structural Invertibility (Leibniz Equality)              *)
(* ========================================================================= *)

Theorem flip_roundtrip : forall b r b',
  wf_board b ->
  step_fwd b r = Some b' ->
  step_bwd b' = Some b.
Proof.
  intros [cs act tr fr] r b' [Hact Hwf] Hfwd. simpl in Hact, Hwf.
  destruct r as [cid idx | cid |]; simpl in Hfwd.
  - (* R_Shorten *)
    destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    destruct (nth_error cs cid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hcid_len : cid < length cs) by lia.
    assert (Hwfc : wf_slice c) by (eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Ec]).
    unfold wf_slice in Hwfc.
    unfold step_bwd; simpl.
    rewrite (proj2 (Nat.ltb_lt cid act) Hcid).
    rewrite nth_error_list_set_eq by exact Hcid_len.
    simpl. rewrite list_swap_length.
    assert (Hpos_lt : cs_active c - 1 < length (cs_lits c)) by lia.
    assert (Hidx_le : idx <= cs_active c - 1) by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) Hpos_lt).
    rewrite (proj2 (Nat.leb_le _ _) Hidx_le).
    f_equal. f_equal.
    + replace (S (cs_active c - 1)) with (cs_active c) by lia.
      rewrite list_swap_involutive by lia.
      destruct c as [ls k]; simpl in *.
      (* list_set (list_set cs cid c') cid (mkSlice ls k) = cs *)
      apply list_eq_nth_error. intro q.
      destruct (Nat.eq_dec q cid) as [-> | Hq].
      * rewrite nth_error_list_set_eq by (rewrite list_set_length; exact Hcid_len).
        symmetry. exact Ec.
      * rewrite nth_error_list_set_neq by (try rewrite list_set_length; lia).
        rewrite nth_error_list_set_neq by auto.
        reflexivity.
  - (* R_HideClause *)
    destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    injection Hfwd as <-.
    unfold step_bwd; simpl.
    rewrite list_swap_length.
    assert (Hpos_lt : act - 1 < length cs) by lia.
    assert (Hcid_le : cid <= act - 1) by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) Hpos_lt).
    rewrite (proj2 (Nat.leb_le _ _) Hcid_le).
    f_equal. f_equal.
    + apply list_swap_involutive; lia.
    + lia.
  - (* R_Mark *)
    destruct fr as [| fr']; [discriminate |].
    injection Hfwd as <-.
    reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Rung 2: Well-Formedness, Fixed Buffers, and Exact Chalk Conservation   *)
(* ========================================================================= *)

Lemma step_fwd_wf : forall b r b',
  wf_board b ->
  step_fwd b r = Some b' ->
  wf_board b'.
Proof.
  intros [cs act tr fr] r b' [Hact Hwf] Hfwd. simpl in Hact, Hwf.
  destruct r as [cid idx | cid |]; simpl in Hfwd.
  - destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    destruct (nth_error cs cid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hcid_len : cid < length cs) by lia.
    assert (Hwfc : wf_slice c) by (eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Ec]).
    unfold wf_slice in Hwfc.
    unfold wf_board; simpl. split.
    + rewrite list_set_length by lia. exact Hact.
    + rewrite Forall_forall. intros x Hin.
      apply In_nth_error in Hin. destruct Hin as [k Hk].
      destruct (Nat.eq_dec k cid) as [-> | Hk_ne].
      * rewrite nth_error_list_set_eq in Hk by exact Hcid_len.
        injection Hk as <-. unfold wf_slice; simpl.
        rewrite list_swap_length. lia.
      * rewrite nth_error_list_set_neq in Hk by auto.
        eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Hk].
  - destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    injection Hfwd as <-.
    unfold wf_board; simpl. split.
    + rewrite list_swap_length. lia.
    + rewrite Forall_forall. intros x Hin.
      apply In_nth_error in Hin. destruct Hin as [k Hk].
      assert (Hk_len : k < length cs)
        by (rewrite <- (list_swap_length cs cid (act - 1)); apply nth_error_Some; congruence).
      destruct (Nat.eq_dec k cid) as [-> | Hk1].
      * rewrite nth_error_list_swap_i in Hk by lia.
        eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Hk].
      * destruct (Nat.eq_dec k (act - 1)) as [-> | Hk2].
        -- rewrite nth_error_list_swap_j in Hk by lia.
           eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Hk].
        -- rewrite nth_error_list_swap_other in Hk by lia.
           eapply Forall_forall; [exact Hwf | eapply nth_error_In; exact Hk].
  - destruct fr as [| fr']; [discriminate |].
    injection Hfwd as <-. split; assumption.
Qed.

Lemma step_fwd_fixed_buffers : forall b r b',
  wf_board b ->
  step_fwd b r = Some b' ->
  length (b_clauses b') = length (b_clauses b) /\
  total_backing_lits b' = total_backing_lits b.
Proof.
  intros [cs act tr fr] r b' [Hact Hwf] Hfwd. simpl in Hact, Hwf.
  destruct r as [cid idx | cid |]; simpl in Hfwd.
  - destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    destruct (nth_error cs cid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    unfold total_backing_lits; simpl. split.
    + apply list_set_length. lia.
    + pose proof (sum_by_list_set (fun x => length (cs_lits x)) cs cid c
        (mkSlice (list_swap (cs_lits c) idx (cs_active c - 1)) (cs_active c - 1)) Ec) as Hsum.
      simpl in Hsum. rewrite list_swap_length in Hsum. lia.
  - destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    injection Hfwd as <-.
    unfold total_backing_lits; simpl. split.
    + apply list_swap_length.
    + apply sum_by_list_swap.
  - destruct fr as [| fr']; [discriminate |].
    injection Hfwd as <-. split; reflexivity.
Qed.

Lemma firstn_list_set_inside : forall {A : Type} (xs : list A) n i v,
  i < n -> n <= length xs ->
  firstn n (list_set xs i v) = list_set (firstn n xs) i v.
Proof.
  intros A xs n i v Hi Hn.
  apply list_eq_nth_error. intro k.
  assert (Hlen_f : length (firstn n xs) = n) by (apply firstn_length_le; lia).
  destruct (Nat.lt_ge_cases k n) as [Hkn | Hkn].
  - rewrite nth_error_firstn_lt by lia.
    destruct (Nat.eq_dec k i) as [-> | Hki].
    + rewrite !nth_error_list_set_eq by lia. reflexivity.
    + rewrite !nth_error_list_set_neq by lia.
      rewrite nth_error_firstn_lt by lia. reflexivity.
  - rewrite (proj2 (nth_error_None (firstn n (list_set xs i v)) _))
      by (rewrite firstn_length_le; [lia | rewrite list_set_length; lia]).
    rewrite (proj2 (nth_error_None (list_set (firstn n xs) i v) _))
      by (rewrite list_set_length; lia).
    reflexivity.
Qed.

Lemma skipn_list_set_before : forall {A : Type} (xs : list A) n i v,
  i < n -> n <= length xs ->
  skipn n (list_set xs i v) = skipn n xs.
Proof.
  intros A xs n i v Hi Hn.
  apply list_eq_nth_error. intro k.
  rewrite !nth_error_skipn_eq.
  apply nth_error_list_set_neq; lia.
Qed.

Lemma sum_by_const_plus : forall {A : Type} (f : A -> nat) xs,
  sum_by (fun x => 1 + f x) xs = length xs + sum_by f xs.
Proof.
  induction xs as [| x xs IH]; cbn [sum_by length]; [reflexivity | rewrite IH; lia].
Qed.

Theorem chalk_mass_conserved : forall b r b',
  wf_board b ->
  step_fwd b r = Some b' ->
  chalk_mass b' = chalk_mass b.
Proof.
  intros [cs act tr fr] r b' [Hact Hwf] Hfwd. simpl in Hact, Hwf.
  unfold chalk_mass, front_potential, hidden_active_lits.
  destruct r as [cid idx | cid |]; simpl in Hfwd.
  - (* R_Shorten: front active lits drop by 1, trail grows by 1 *)
    destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    destruct (nth_error cs cid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-. simpl.
    rewrite firstn_list_set_inside by lia.
    rewrite skipn_list_set_before by lia.
    assert (Ec_f : nth_error (firstn act cs) cid = Some c)
      by (rewrite nth_error_firstn_lt by lia; exact Ec).
    pose proof (sum_by_list_set (fun x => 1 + cs_active x) (firstn act cs) cid c
      (mkSlice (list_swap (cs_lits c) idx (cs_active c - 1)) (cs_active c - 1)) Ec_f) as Hsum.
    simpl in Hsum. lia.
  - (* R_HideClause: active count drops by 1, trail grows by 1, total cs_active invariant *)
    destruct (Nat.ltb_spec cid act) as [Hcid |]; [| discriminate].
    injection Hfwd as <-. simpl.
    rewrite !sum_by_const_plus.
    rewrite !firstn_length_le by (try rewrite list_swap_length; lia).
    pose proof (sum_by_firstn_skipn cs_active (list_swap cs cid (act - 1)) (act - 1)) as H1.
    pose proof (sum_by_firstn_skipn cs_active cs act) as H2.
    pose proof (sum_by_list_swap cs_active cs cid (act - 1)) as H3.
    lia.
  - (* R_Mark: free drops by 1, trail grows by 1 *)
    destruct fr as [| fr']; [discriminate |].
    injection Hfwd as <-. simpl. lia.
Qed.

Theorem multi_step_roundtrip_and_space : forall rs b0 bn,
  wf_board b0 ->
  steps_fwd b0 rs = Some bn ->
  wf_board bn /\
  steps_bwd bn (length rs) = Some b0 /\
  length (b_clauses bn) = length (b_clauses b0) /\
  total_backing_lits bn = total_backing_lits b0 /\
  chalk_mass bn = chalk_mass b0.
Proof.
  induction rs as [| r rs IH]; intros b0 bn Hwf Hsteps; simpl in *.
  - injection Hsteps as <-. split; [exact Hwf | repeat split; reflexivity].
  - destruct (step_fwd b0 r) as [b1 |] eqn:H1; [| discriminate].
    pose proof (step_fwd_wf b0 r b1 Hwf H1) as Hwf1.
    pose proof (step_fwd_fixed_buffers b0 r b1 Hwf H1) as [Hlen1 Hlits1].
    pose proof (chalk_mass_conserved b0 r b1 Hwf H1) as Hmass1.
    pose proof (flip_roundtrip b0 r b1 Hwf H1) as Hinv1.
    destruct (IH b1 bn Hwf1 Hsteps) as [Hwfn [Hrev [Hlenn [Hlitsn Hmassn]]]].
    split; [exact Hwfn | split; [| split; [lia | split; lia]]].
    (* steps_bwd bn (S (length rs)) = Some b0 *)
    clear - Hrev Hinv1.
    revert bn Hrev.
    induction (length rs) as [| k IHk]; intros bn Hrev; simpl in *.
    + injection Hrev as ->. rewrite Hinv1. reflexivity.
    + destruct (step_bwd bn) as [b' |] eqn:Eb; [| discriminate].
      exact (IHk b' Hrev).
Qed.

(* Immediate linear-space corollary: trail length is bounded by M0 + L0 + S0. *)
Corollary trail_linear_space_bound : forall F S rs bn,
  steps_fwd (init_board F S) rs = Some bn ->
  length (b_clauses bn) = length F /\
  total_backing_lits bn = sum_by (@length Lit) F /\
  length (b_trail bn) <= length F + sum_by (@length Lit) F + S.
Proof.
  intros F S rs bn Hsteps.
  pose proof (init_board_wf F S) as Hwf0.
  destruct (multi_step_roundtrip_and_space rs _ bn Hwf0 Hsteps)
    as [_ [_ [Hlen [Hlits Hmass]]]].
  assert (Hlen0 : length (b_clauses (init_board F S)) = length F)
    by (unfold init_board; simpl; apply len_map).
  assert (Hlits0 : total_backing_lits (init_board F S) = sum_by (@length Lit) F).
  { unfold total_backing_lits, init_board; simpl.
    clear; induction F as [| cl F' IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
  assert (Hmass0 : chalk_mass (init_board F S) = length F + sum_by (@length Lit) F + S).
  { unfold chalk_mass, front_potential, hidden_active_lits, init_board; simpl.
    rewrite firstn_all2 by (rewrite len_map; lia).
    rewrite skipn_all2 by (rewrite len_map; lia). simpl.
    rewrite sum_by_const_plus, len_map.
    assert (Hact : sum_by cs_active (map (fun cl => mkSlice cl (length cl)) F) =
                   sum_by (@length Lit) F).
    { clear; induction F as [| cl F' IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
    rewrite Hact. lia. }
  rewrite Hmass0 in Hmass. unfold chalk_mass in Hmass. lia.
Qed.

(* ========================================================================= *)
(* 7. Rung 3: Composable Scopes (`probe` / `branch` Mark & Unwind)           *)
(* ========================================================================= *)

(* Unwind all steps back to and including the nearest `U_Mark`. *)
Fixpoint unwind_fuel (fuel : nat) (b : Board) : option Board :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match b_trail b with
      | [] => None
      | U_Mark :: _ => step_bwd b
      | _ =>
          match step_bwd b with
          | Some b' => unwind_fuel fuel' b'
          | None => None
          end
      end
  end.

Definition unwind_to_mark (b : Board) : option Board :=
  unwind_fuel (S (length (b_trail b))) b.

Definition no_mark (rs : list Rule) : Prop :=
  Forall (fun r => r <> R_Mark) rs.

Lemma step_fwd_non_mark_trail : forall b r b',
  r <> R_Mark ->
  step_fwd b r = Some b' ->
  exists u, u <> U_Mark /\ b_trail b' = u :: b_trail b.
Proof.
  intros [cs act tr fr] r b' Hnm Hfwd.
  destruct r as [cid idx | cid |]; simpl in Hfwd.
  - destruct (Nat.ltb cid act); [| discriminate].
    destruct (nth_error cs cid) as [c |]; [| discriminate].
    destruct (Nat.ltb idx (cs_active c)); [| discriminate].
    injection Hfwd as <-. exists (U_Shorten cid idx). split; [discriminate | reflexivity].
  - destruct (Nat.ltb cid act); [| discriminate].
    injection Hfwd as <-. exists (U_HideClause cid). split; [discriminate | reflexivity].
  - exfalso. apply Hnm. reflexivity.
Qed.


(* Cleanest proof of `unwind_to_mark`: unwind `k` non-mark steps to reach `b_marked`. *)
Lemma unwind_non_mark_steps : forall rs b_start bn fuel b0,
  wf_board b_start ->
  no_mark rs ->
  steps_fwd b_start rs = Some bn ->
  b_trail b_start = U_Mark :: b_trail b0 ->
  step_bwd b_start = Some b0 ->
  S (length rs) <= fuel ->
  unwind_fuel fuel bn = Some b0.
Proof.
  (* Induct on `rev rs` so each new step is at the top of `bn`'s trail! *)
  intros rs. induction rs as [| r rs IH] using rev_ind;
    intros b_start bn fuel b0 Hwf Hnm Hsteps Htr Hbwd Hfuel.
  - simpl in Hsteps. injection Hsteps as <-.
    destruct fuel as [| fuel']; [simpl in Hfuel; lia |].
    simpl. rewrite Htr. exact Hbwd.
  - (* Split `steps_fwd b_start (rs ++ [r]) = Some bn` *)
    assert (Hsplit : exists b_mid, steps_fwd b_start rs = Some b_mid /\ step_fwd b_mid r = Some bn).
    { clear - Hsteps. revert b_start Hsteps.
      induction rs as [| x xs IHx]; intros b H; simpl in *.
      - destruct (step_fwd b r) as [b' |] eqn:E; [| discriminate].
        injection H as <-. exists b. auto.
      - destruct (step_fwd b x) as [b1 |] eqn:E; [| discriminate].
        exact (IHx b1 H). }
    destruct Hsplit as [b_mid [Hmid Hlast]].
    assert (Hnm_rs : no_mark rs)
      by (unfold no_mark in *; rewrite Forall_app in Hnm; tauto).
    assert (Hr_nm : r <> R_Mark)
      by (unfold no_mark in *; rewrite Forall_app in Hnm; destruct Hnm as [_ H]; inversion H; auto).
    destruct (multi_step_roundtrip_and_space rs b_start b_mid Hwf Hmid) as [Hwf_mid _].
    pose proof (flip_roundtrip b_mid r bn Hwf_mid Hlast) as Hinv_last.
    destruct (step_fwd_non_mark_trail b_mid r bn Hr_nm Hlast) as [u [Hu_nm Htr_bn]].
    destruct fuel as [| fuel']; [rewrite len_append in Hfuel; simpl in Hfuel; lia |].
    simpl. rewrite Htr_bn.
    destruct u as [cid idx | cid |]; [| | contradiction].
    + rewrite Hinv_last.
      apply (IH b_start b_mid fuel' b0 Hwf Hnm_rs Hmid Htr Hbwd).
      rewrite len_append in Hfuel; simpl in Hfuel; lia.
    + rewrite Hinv_last.
      apply (IH b_start b_mid fuel' b0 Hwf Hnm_rs Hmid Htr Hbwd).
      rewrite len_append in Hfuel; simpl in Hfuel; lia.
Qed.

Theorem probe_scope_zero_net_chalk : forall b0 b_marked rs bn,
  wf_board b0 ->
  step_fwd b0 R_Mark = Some b_marked ->
  no_mark rs ->
  steps_fwd b_marked rs = Some bn ->
  unwind_to_mark bn = Some b0 /\
  chalk_mass bn = chalk_mass b0.
Proof.
  intros b0 b_marked rs bn Hwf0 Hmark Hnm Hsteps.
  pose proof (step_fwd_wf b0 R_Mark b_marked Hwf0 Hmark) as Hwf_m.
  pose proof (chalk_mass_conserved b0 R_Mark b_marked Hwf0 Hmark) as Hmass_m.
  pose proof (flip_roundtrip b0 R_Mark b_marked Hwf0 Hmark) as Hinv_m.
  destruct (multi_step_roundtrip_and_space rs b_marked bn Hwf_m Hsteps)
    as [_ [_ [_ [_ Hmass_n]]]].
  assert (Htr_m : b_trail b_marked = U_Mark :: b_trail b0).
  { destruct b0 as [cs act tr [| fr']]; simpl in Hmark; [discriminate |].
    injection Hmark as <-. reflexivity. }
  assert (Htr_len : length (b_trail bn) = length rs + length (b_trail b_marked)).
  { clear - Hsteps Hnm. revert b_marked Hsteps.
    induction rs as [| r rs IH]; intros b Hsteps; simpl in *.
    - injection Hsteps as <-. lia.
    - destruct (step_fwd b r) as [b1 |] eqn:E; [| discriminate].
      inversion Hnm as [| ? ? Hr Hnm']; subst.
      destruct (step_fwd_non_mark_trail b r b1 Hr E) as [u [_ Htr1]].
      rewrite (IH Hnm' b1 Hsteps), Htr1; simpl; lia. }
  split; [| lia].
  unfold unwind_to_mark.
  apply (unwind_non_mark_steps rs b_marked bn _ b0 Hwf_m Hnm Hsteps Htr_m Hinv_m).
  lia.
Qed.

(* ========================================================================= *)
(* 8. Rung 4: Semantic Soundness Bridge to `BlackboardSpec.v` (`SoundRewrite`) *)
(* ========================================================================= *)

(* Swapping two elements of a list preserves `In` and `sat_clause`. *)
Lemma in_list_swap_iff : forall {A : Type} (xs : list A) i j x,
  i < length xs -> j < length xs ->
  In x (list_swap xs i j) <-> In x xs.
Proof.
  intros A xs i j x Hi Hj.
  split; intro Hin; apply In_nth_error in Hin; destruct Hin as [k Hk].
  - assert (Hlen : length (list_swap xs i j) = length xs) by apply list_swap_length.
    destruct (Nat.eq_dec k i) as [-> | Hki].
    + rewrite nth_error_list_swap_i in Hk by lia. eapply nth_error_In; exact Hk.
    + destruct (Nat.eq_dec k j) as [-> | Hkj].
      * rewrite nth_error_list_swap_j in Hk by lia. eapply nth_error_In; exact Hk.
      * rewrite nth_error_list_swap_other in Hk by lia. eapply nth_error_In; exact Hk.
  - destruct (Nat.eq_dec k i) as [-> | Hki].
    + apply (nth_error_In _ j). rewrite nth_error_list_swap_j by lia. exact Hk.
    + destruct (Nat.eq_dec k j) as [-> | Hkj].
      * apply (nth_error_In _ i). rewrite nth_error_list_swap_i by lia. exact Hk.
      * apply (nth_error_In _ k). rewrite nth_error_list_swap_other by lia. exact Hk.
Qed.

Lemma sat_clause_iff_in : forall rho c1 c2,
  (forall l, In l c1 <-> In l c2) ->
  (sat_clause rho c1 <-> sat_clause rho c2).
Proof.
  intros rho c1 c2 Hiff. unfold sat_clause.
  rewrite !Exists_exists. firstorder.
Qed.

Lemma sat_cnf_forall_nth : forall rho b,
  b_active b <= length (b_clauses b) ->
  sat_cnf rho (front_cnf b) <->
  (forall k c, k < b_active b -> nth_error (b_clauses b) k = Some c ->
    sat_clause rho (slice_front c)).
Proof.
  intros rho [cs act tr fr] Hact; simpl in *.
  unfold sat_cnf, front_cnf; simpl.
  rewrite Forall_forall. split.
  - intros H k c Hk Ec. apply H.
    apply in_map_iff. exists c. split; [reflexivity |].
    apply (nth_error_In _ k). rewrite nth_error_firstn_lt by lia. exact Ec.
  - intros H cl Hin.
    apply in_map_iff in Hin. destruct Hin as [c [<- Hinc]].
    apply In_nth_error in Hinc. destruct Hinc as [k Hk].
    assert (Hkl : k < act)
      by (rewrite <- (firstn_length_le cs Hact); apply nth_error_Some; congruence).
    rewrite nth_error_firstn_lt in Hk by lia.
    exact (H k c Hkl Hk).
Qed.

(* Semantic validity predicate for reversible rules on `Board`:              *)
(*   - `R_Shorten cid idx`: the literal being retired is `neg_lit u` for     *)
(*     some active unit clause `[u]` on the front of the board.              *)
(*   - `R_HideClause cid`: either the clause is a tautology (contains both   *)
(*     `l` and `neg_lit l` on its front), OR it is subsumed by another       *)
(*     active clause `cid2 <> cid` on the front.                             *)
(*   - `R_Mark`: always semantically valid (front CNF is unchanged).         *)
Inductive ValidRule (b : Board) : Rule -> Prop :=
| VR_Shorten_Unit : forall cid idx c l,
    cid < b_active b ->
    nth_error (b_clauses b) cid = Some c ->
    idx < cs_active c ->
    nth_error (cs_lits c) idx = Some l ->
    In [neg_lit l] (front_cnf b) ->
    ValidRule b (R_Shorten cid idx)
| VR_Hide_Tautology : forall cid c l,
    cid < b_active b ->
    nth_error (b_clauses b) cid = Some c ->
    In l (slice_front c) ->
    In (neg_lit l) (slice_front c) ->
    ValidRule b (R_HideClause cid)
| VR_Hide_Subsumed : forall cid cid2 c c2,
    cid < b_active b ->
    cid2 < b_active b ->
    cid2 <> cid ->
    nth_error (b_clauses b) cid = Some c ->
    nth_error (b_clauses b) cid2 = Some c2 ->
    (forall l, In l (slice_front c2) -> In l (slice_front c)) ->
    ValidRule b (R_HideClause cid)
| VR_Mark :
    ValidRule b R_Mark.

Lemma slice_front_shorten_split : forall c idx l,
  wf_slice c ->
  idx < cs_active c ->
  nth_error (cs_lits c) idx = Some l ->
  let last := cs_active c - 1 in
  let c' := mkSlice (list_swap (cs_lits c) idx last) last in
  forall x, In x (slice_front c) <-> (x = l \/ In x (slice_front c')).
Proof.
  intros [ls k] idx l Hwf Hidx El last c' x.
  unfold wf_slice in Hwf; simpl in *.
  unfold slice_front; simpl.
  assert (Hlast : last < k) by lia.
  assert (Hk_len : k <= length ls) by lia.
  assert (Hswap_f : firstn k (list_swap ls idx last) = list_swap (firstn k ls) idx last)
    by (apply firstn_list_swap_inside; lia).
  assert (Hsplit : firstn k (list_swap ls idx last) =
                   firstn last (list_swap ls idx last) ++ [l]).
  { apply list_eq_nth_error. intro q.
    assert (Hl1 : length (firstn last (list_swap ls idx last)) = last)
      by (rewrite firstn_length_le; [reflexivity | rewrite list_swap_length; lia]).
    destruct (Nat.lt_ge_cases q last) as [Hql | Hql].
    - rewrite nth_error_app1 by lia.
      rewrite !nth_error_firstn_lt by lia. reflexivity.
    - destruct (Nat.eq_dec q last) as [-> | Hqne].
      + rewrite nth_error_app2 by lia. rewrite Hl1, Nat.sub_diag. simpl.
        rewrite nth_error_firstn_lt by lia.
        rewrite nth_error_list_swap_j by lia. exact El.
      + rewrite (proj2 (nth_error_None (firstn k (list_swap ls idx last)) _))
          by (rewrite firstn_length_le; [lia | rewrite list_swap_length; lia]).
        rewrite (proj2 (nth_error_None (firstn last (list_swap ls idx last) ++ [l]) _))
          by (rewrite len_append, Hl1; simpl; lia).
        reflexivity. }
  assert (Hperm : In x (firstn k ls) <-> In x (firstn k (list_swap ls idx last))).
  { rewrite Hswap_f. symmetry. apply in_list_swap_iff;
      rewrite firstn_length_le; lia. }
  rewrite Hperm, Hsplit, in_app_iff. simpl. firstorder congruence.
Qed.

Theorem valid_step_sound_rewrite : forall b r b',
  wf_board b ->
  ValidRule b r ->
  step_fwd b r = Some b' ->
  SoundRewrite (front_cnf b) (front_cnf b') (fun rho => rho).
Proof.
  intros b r b' Hwf Hvalid Hfwd.
  pose proof (step_fwd_wf b r b' Hwf Hfwd) as Hwf'.
  destruct Hvalid.
  - (* VR_Shorten_Unit *)
    destruct b as [cs act tr fr]; simpl in *.
    rewrite (proj2 (Nat.ltb_lt cid act) H) in Hfwd.
    rewrite H0 in Hfwd.
    rewrite (proj2 (Nat.ltb_lt idx (cs_active c)) H1) in Hfwd.
    injection Hfwd as <-.
    assert (Hwfc : wf_slice c)
      by (destruct Hwf as [_ Hf]; eapply Forall_forall; [exact Hf | eapply nth_error_In; exact H0]).
    assert (Hact_le : act <= length cs) by (destruct Hwf; exact H4).
    set (last := cs_active c - 1).
    set (c' := mkSlice (list_swap (cs_lits c) idx last) last).
    pose proof (slice_front_shorten_split c idx l Hwfc H1 H2) as Hsplit.
    (* Every model of front_cnf b satisfies [neg_lit l], so eval_lit rho l = false. *)
    assert (Hiff : forall rho, sat_cnf rho (front_cnf (mkBoard cs act tr fr)) <->
                               sat_cnf rho (front_cnf (mkBoard (list_set cs cid c') act
                                 (U_Shorten cid idx :: tr) fr))).
    { intro rho.
      rewrite !sat_cnf_forall_nth by (simpl; try rewrite list_set_length; lia).
      split; intros Hsat k ck Hk Eck; simpl in *.
      - destruct (Nat.eq_dec k cid) as [-> | Hkne].
        + rewrite nth_error_list_set_eq in Eck by lia.
          injection Eck as <-.
          pose proof (Hsat cid c H H0) as Hsc.
          assert (Hunit : eval_lit rho (neg_lit l) = true).
          { assert (Hsat0 : sat_cnf rho (front_cnf (mkBoard cs act tr fr)))
              by (apply sat_cnf_forall_nth; simpl; assumption).
            unfold sat_cnf in Hsat0. rewrite Forall_forall in Hsat0.
            specialize (Hsat0 [neg_lit l] H3).
            unfold sat_clause in Hsat0. inversion Hsat0; [assumption | inversion H5]. }
          rewrite eval_neg_lit in Hunit.
          unfold sat_clause in *. rewrite Exists_exists in *.
          destruct Hsc as [x [Hx Htx]].
          apply Hsplit in Hx. destruct Hx as [-> | Hx'].
          * rewrite Htx in Hunit; discriminate.
          * exists x; auto.
        + rewrite nth_error_list_set_neq in Eck by lia.
          exact (Hsat k ck Hk Eck).
      - destruct (Nat.eq_dec k cid) as [-> | Hkne].
        + rewrite H0 in Eck; injection Eck as <-.
          assert (Ec' : nth_error (list_set cs cid c') cid = Some c')
            by (apply nth_error_list_set_eq; lia).
          pose proof (Hsat cid c' H Ec') as Hsc'.
          unfold sat_clause in *. rewrite Exists_exists in *.
          destruct Hsc' as [x [Hx' Htx]].
          exists x. split; [apply Hsplit; right; exact Hx' | exact Htx].
        + apply (Hsat k ck Hk). rewrite nth_error_list_set_neq by lia. exact Eck. }
    split.
    + intros rho Hr. apply Hiff. exact Hr.
    + intros [rho Hr]. exists rho. apply Hiff. exact Hr.
  - (* VR_Hide_Tautology *)
    destruct b as [cs act tr fr]; simpl in *.
    rewrite (proj2 (Nat.ltb_lt cid act) H) in Hfwd.
    injection Hfwd as <-.
    assert (Hact_le : act <= length cs) by (destruct Hwf; exact H3).
    assert (Hiff : forall rho, sat_cnf rho (front_cnf (mkBoard cs act tr fr)) <->
                               sat_cnf rho (front_cnf (mkBoard (list_swap cs cid (act - 1))
                                 (act - 1) (U_HideClause cid :: tr) fr))).
    { intro rho.
      rewrite !sat_cnf_forall_nth by (simpl; try rewrite list_swap_length; lia).
      split; intros Hsat k ck Hk Eck; simpl in *.
      - destruct (Nat.eq_dec k cid) as [-> | Hkne].
        + rewrite nth_error_list_swap_i in Eck by lia.
          exact (Hsat (act - 1) ck ltac:(lia) Eck).
        + rewrite nth_error_list_swap_other in Eck by lia.
          exact (Hsat k ck ltac:(lia) Eck).
      - destruct (Nat.eq_dec k cid) as [-> | Hkne].
        + rewrite H0 in Eck; injection Eck as <-.
          unfold sat_clause. rewrite Exists_exists.
          destruct (eval_lit rho l) eqn:El.
          * exists l; auto.
          * exists (neg_lit l). rewrite eval_neg_lit, El. auto.
        + destruct (Nat.eq_dec k (act - 1)) as [-> | Hklast].
          * apply (Hsat cid ck ltac:(lia)).
            rewrite nth_error_list_swap_i by lia. exact Eck.
          * apply (Hsat k ck ltac:(lia)).
            rewrite nth_error_list_swap_other by lia. exact Eck. }
    split.
    + intros rho Hr. apply Hiff. exact Hr.
    + intros [rho Hr]. exists rho. apply Hiff. exact Hr.
  - (* VR_Hide_Subsumed *)
    destruct b as [cs act tr fr]; simpl in *.
    rewrite (proj2 (Nat.ltb_lt cid act) H) in Hfwd.
    injection Hfwd as <-.
    assert (Hact_le : act <= length cs) by (destruct Hwf; exact H5).
    assert (Hiff : forall rho, sat_cnf rho (front_cnf (mkBoard cs act tr fr)) <->
                               sat_cnf rho (front_cnf (mkBoard (list_swap cs cid (act - 1))
                                 (act - 1) (U_HideClause cid :: tr) fr))).
    { intro rho.
      rewrite !sat_cnf_forall_nth by (simpl; try rewrite list_swap_length; lia).
      split; intros Hsat k ck Hk Eck; simpl in *.
      - destruct (Nat.eq_dec k cid) as [-> | Hkne].
        + rewrite nth_error_list_swap_i in Eck by lia.
          exact (Hsat (act - 1) ck ltac:(lia) Eck).
        + rewrite nth_error_list_swap_other in Eck by lia.
          exact (Hsat k ck ltac:(lia) Eck).
      - destruct (Nat.eq_dec k cid) as [-> | Hkne].
        + rewrite H2 in Eck; injection Eck as <-.
          assert (Hsc2 : sat_clause rho (slice_front c2)).
          { destruct (Nat.eq_dec cid2 (act - 1)) as [Heq | Hne].
            - apply (Hsat cid c2 ltac:(lia)).
              rewrite nth_error_list_swap_i by lia. subst cid2. exact H3.
            - apply (Hsat cid2 c2 ltac:(lia)).
              rewrite nth_error_list_swap_other by lia. exact H3. }
          unfold sat_clause in *. rewrite Exists_exists in *.
          destruct Hsc2 as [x [Hx Htx]]. exists x; auto.
        + destruct (Nat.eq_dec k (act - 1)) as [-> | Hklast].
          * apply (Hsat cid ck ltac:(lia)).
            rewrite nth_error_list_swap_i by lia. exact Eck.
          * apply (Hsat k ck ltac:(lia)).
            rewrite nth_error_list_swap_other by lia. exact Eck. }
    split.
    + intros rho Hr. apply Hiff. exact Hr.
    + intros [rho Hr]. exists rho. apply Hiff. exact Hr.
  - (* VR_Mark *)
    destruct b as [cs act tr [| fr']]; simpl in Hfwd; [discriminate |].
    injection Hfwd as <-.
    apply sound_rewrite_id.
Qed.

(* Trace-level semantic soundness for any sequence of valid reversible rules. *)
Inductive ValidTrace : Board -> list Rule -> Board -> Prop :=
| VT_Nil  : forall b, ValidTrace b [] b
| VT_Cons : forall b r b1 rs bn,
    ValidRule b r ->
    step_fwd b r = Some b1 ->
    ValidTrace b1 rs bn ->
    ValidTrace b (r :: rs) bn.

Theorem valid_trace_sound_and_linear : forall b0 rs bn,
  wf_board b0 ->
  ValidTrace b0 rs bn ->
  SoundRewrite (front_cnf b0) (front_cnf bn) (fun rho => rho) /\
  steps_bwd bn (length rs) = Some b0 /\
  length (b_clauses bn) = length (b_clauses b0) /\
  total_backing_lits bn = total_backing_lits b0 /\
  chalk_mass bn = chalk_mass b0.
Proof.
  intros b0 rs bn Hwf Hvt.
  assert (Hsteps : steps_fwd b0 rs = Some bn).
  { clear Hwf; induction Hvt; simpl; [reflexivity | rewrite H0; exact IHHvt]. }
  destruct (multi_step_roundtrip_and_space rs b0 bn Hwf Hsteps)
    as [_ [Hrev [Hlen [Hlits Hmass]]]].
  split; [| repeat split; auto].
  - clear Hsteps Hrev Hlen Hlits Hmass. induction Hvt.
    + apply sound_rewrite_id.
    + pose proof (step_fwd_wf b r b1 Hwf H0) as Hwf1.
      pose proof (valid_step_sound_rewrite b r b1 Hwf H H0) as Hsr1.
      exact (sound_rewrite_comp _ _ _ _ _ Hsr1 (IHHvt Hwf1)).
Qed.
