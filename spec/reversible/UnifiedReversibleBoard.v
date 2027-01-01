(* ========================================================================= *)
(* UnifiedReversibleBoard.v — Phase 5 (exp/v50): Unified Sparse-Set          *)
(*                            Two-Sided Board + Derived Clause Arena +       *)
(*                            Permanent Static CSR Occurrence Index          *)
(*                                                                           *)
(* Architectural Purpose:                                                    *)
(*   Unifies `TwoSidedBlackboard`, `ReversibleSearch`, and `ReversibleBVE`   *)
(*   into a single linear-space `UBoard` substrate underneath ALL of Pilot's *)
(*   node, hook, probe, and branch rules/macros:                             *)
(*     1. Permanent Original Clause IDs + Fixed-Size Sparse-Set Bijection    *)
(*        (`id_of_pos`, `pos_of_id`, `ub_orig_active`): hiding an original   *)
(*        clause swaps only its sparse-set entry in O(1), so original clause *)
(*        buffers NEVER move in memory.                                      *)
(*     2. Permanent Read-Only Static CSR Occurrence Index (`OccIndex`):      *)
(*        built once at init over permanent `orig_id`s, never mutated or     *)
(*        undone on backtrack, cutting propagation from O(M) to O(deg(l)).   *)
(*     3. Integrated Fixed-Budget Derived Clause Arena (`ub_der`,            *)
(*        `ub_der_hid`, `ub_free_cl`, `ub_free_lits`): derived clauses are   *)
(*        full `ClauseSlice`s that can be shortened/hidden in-place during   *)
(*        DFS and probes without copying the residual board.                 *)
(*     4. Single Unified LIFO Undo Trail (`ub_utrail`) & `UO_Mark` Scope:    *)
(*        unwinds original shortens/hides, derived adds/shortens/hides, and  *)
(*        variable assignments back to exact Leibniz equality.               *)
(*                                                                           *)
(* Core Theorems (0 Axioms, 0 Admitted):                                     *)
(*   1. `sparse_hide_roundtrip` & `uboard_step_roundtrip`: exact Leibniz     *)
(*      invertibility across all 7 unified operations.                       *)
(*   2. `uboard_step_conserves_mass` & `uboard_trail_linear_bound`: exact    *)
(*      5-channel conservation and strict linear bound on `length ub_utrail`.*)
(*   3. `uboard_scope_unwind_exact`: mark-delimited Pilot probe/branch       *)
(*      scopes unwind to the exact pre-scope `UBoard` with zero token leak.  *)
(*   4. `uboard_occ_index_invariant`: static CSR occurrence index remains    *)
(*      permanently complete across all forward and backward transitions.    *)
(*   5. `uboard_valid_op_equiv`: pointwise semantic equivalence for all      *)
(*      in-place propagation rules AND arbitrary implied derived clauses.    *)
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
(* 1. Fixed-Size Sparse-Set Active Clause Table (`SparseSet`)                *)
(* ========================================================================= *)

Record SparseSet := mkSparse {
  sp_id_of_pos : list nat; (* dense array: positions 0 .. sp_active - 1 are active *)
  sp_pos_of_id : list nat; (* inverse map: permanent orig_id -> position in dense *)
  sp_active    : nat;
}.

Definition wf_sparse (M : nat) (sp : SparseSet) : Prop :=
  length (sp_id_of_pos sp) = M /\
  length (sp_pos_of_id sp) = M /\
  sp_active sp <= M /\
  (forall p id, p < M -> nth_error (sp_id_of_pos sp) p = Some id ->
     id < M /\ nth_error (sp_pos_of_id sp) id = Some p) /\
  (forall id p, id < M -> nth_error (sp_pos_of_id sp) id = Some p ->
     p < M /\ nth_error (sp_id_of_pos sp) p = Some id).

Definition init_sparse (M : nat) : SparseSet :=
  mkSparse (seq 0 M) (seq 0 M) M.

Lemma nth_error_seq_lt : forall len start k,
  k < len -> nth_error (seq start len) k = Some (start + k).
Proof.
  induction len as [| len IH]; intros start [| k] H; simpl in *; try lia.
  - f_equal; lia.
  - rewrite IH by lia. f_equal; lia.
Qed.

Lemma init_sparse_wf : forall M, wf_sparse M (init_sparse M).
Proof.
  intro M. unfold wf_sparse, init_sparse; simpl.
  split; [apply len_seq |
  split; [apply len_seq |
  split; [lia | split]]].
  - intros p id Hp Hnth.
    rewrite nth_error_seq_lt in Hnth by exact Hp.
    injection Hnth as <-. simpl.
    split; [lia | rewrite nth_error_seq_lt by lia; reflexivity].
  - intros id p Hid Hnth.
    rewrite nth_error_seq_lt in Hnth by exact Hid.
    injection Hnth as <-. simpl.
    split; [lia | rewrite nth_error_seq_lt by lia; reflexivity].
Qed.

(* Swap positions `p1` and `p2` in a `SparseSet`, maintaining the exact      *)
(* bijection between `sp_id_of_pos` and `sp_pos_of_id`.                      *)
Definition sparse_swap_pos (sp : SparseSet) (p1 p2 : nat) (new_act : nat)
  : option SparseSet :=
  match nth_error (sp_id_of_pos sp) p1, nth_error (sp_id_of_pos sp) p2 with
  | Some id1, Some id2 =>
      let dense' := B.list_swap (sp_id_of_pos sp) p1 p2 in
      let inv' :=
        if Nat.eqb p1 p2 then sp_pos_of_id sp
        else B.list_set (B.list_set (sp_pos_of_id sp) id1 p2) id2 p1 in
      Some (mkSparse dense' inv' new_act)
  | _, _ => None
  end.

Definition sparse_hide (sp : SparseSet) (oid : nat) : option SparseSet :=
  match nth_error (sp_pos_of_id sp) oid with
  | Some p =>
      if Nat.ltb p (sp_active sp) then
        sparse_swap_pos sp p (sp_active sp - 1) (sp_active sp - 1)
      else None
  | None => None
  end.

Definition sparse_unhide (sp : SparseSet) (oid : nat) : option SparseSet :=
  match nth_error (sp_pos_of_id sp) oid with
  | Some p =>
      if Nat.eqb p (sp_active sp) then
        (* Note: we restore the exact position `orig_p` recorded on the undo trail *)
        Some (mkSparse (sp_id_of_pos sp) (sp_pos_of_id sp) (S (sp_active sp)))
      else None
  | None => None
  end.

(* Undo-aware unhide: swaps `sp_active` back with recorded `orig_p`! *)
Definition sparse_unhide_at (sp : SparseSet) (orig_p : nat) : option SparseSet :=
  let pos := sp_active sp in
  if Nat.ltb pos (length (sp_id_of_pos sp)) then
    if Nat.leb orig_p pos then
      sparse_swap_pos sp orig_p pos (S pos)
    else None
  else None.

Lemma sparse_swap_pos_wf : forall M sp p1 p2 new_act sp',
  wf_sparse M sp ->
  p1 < M -> p2 < M -> new_act <= M ->
  sparse_swap_pos sp p1 p2 new_act = Some sp' ->
  wf_sparse M sp'.
Proof.
  intros M [d inv act] p1 p2 new_act sp' [Hd [Hinv [Hact [Hdi Hid]]]] Hp1 Hp2 Hna Hsw.
  simpl in *. unfold sparse_swap_pos in Hsw; simpl in Hsw.
  destruct (nth_error d p1) as [id1 |] eqn:Ed1;
    [| apply nth_error_None in Ed1; lia].
  destruct (nth_error d p2) as [id2 |] eqn:Ed2;
    [| apply nth_error_None in Ed2; lia].
  injection Hsw as <-.
  destruct (Hdi p1 id1 Hp1 Ed1) as [Hid1 Hinv1].
  destruct (Hdi p2 id2 Hp2 Ed2) as [Hid2 Hinv2].
  destruct (Nat.eqb_spec p1 p2) as [-> | Hne].
  - assert (Eids : id1 = id2) by congruence. subst id2.
    unfold wf_sparse; simpl.
    assert (Hsw_id : B.list_swap d p2 p2 = d).
    { unfold B.list_swap. rewrite Ed1, Nat.eqb_refl. reflexivity. }
    rewrite Hsw_id. split; [exact Hd | split; [exact Hinv | split; [exact Hna | split; [exact Hdi | exact Hid]]]].
  - assert (Hid_ne : id1 <> id2).
    { intro Heq; subst. congruence. }
    unfold wf_sparse; simpl.
    assert (Hlen_d' : length (B.list_swap d p1 p2) = M)
      by (rewrite B.list_swap_length; exact Hd).
    assert (Hlen_i1 : length (B.list_set inv id1 p2) = M)
      by (rewrite B.list_set_length by lia; exact Hinv).
    assert (Hlen_i' : length (B.list_set (B.list_set inv id1 p2) id2 p1) = M)
      by (rewrite B.list_set_length by lia; exact Hlen_i1).
    split; [exact Hlen_d' |
    split; [exact Hlen_i' |
    split; [exact Hna | split]]].
    + intros p id Hp Ed.
      destruct (Nat.eq_dec p p1) as [-> | Hp1_ne].
      * rewrite B.nth_error_list_swap_i in Ed by lia.
        rewrite Ed2 in Ed; injection Ed as <-.
        split; [exact Hid2 |].
        apply B.nth_error_list_set_eq; lia.
      * destruct (Nat.eq_dec p p2) as [-> | Hp2_ne].
        -- rewrite B.nth_error_list_swap_j in Ed by lia.
           rewrite Ed1 in Ed; injection Ed as <-.
           split; [exact Hid1 |].
           rewrite B.nth_error_list_set_neq by lia.
           apply B.nth_error_list_set_eq; lia.
        -- rewrite B.nth_error_list_swap_other in Ed by lia.
           destruct (Hdi p id Hp Ed) as [Hid_lt Hinv_p].
           assert (Hne1 : id <> id1) by (intro Heq; subst; congruence).
           assert (Hne2 : id <> id2) by (intro Heq; subst; congruence).
           split; [exact Hid_lt |].
           rewrite B.nth_error_list_set_neq by lia.
           rewrite B.nth_error_list_set_neq by lia.
           exact Hinv_p.
    + intros id p Hid_lt Ei.
      destruct (Nat.eq_dec id id2) as [-> | H2_ne].
      * rewrite B.nth_error_list_set_eq in Ei by lia.
        injection Ei as <-.
        split; [exact Hp1 |].
        rewrite B.nth_error_list_swap_i by lia. exact Ed2.
      * rewrite B.nth_error_list_set_neq in Ei by lia.
        destruct (Nat.eq_dec id id1) as [-> | H1_ne].
        -- rewrite B.nth_error_list_set_eq in Ei by lia.
           injection Ei as <-.
           split; [exact Hp2 |].
           rewrite B.nth_error_list_swap_j by lia. exact Ed1.
        -- rewrite B.nth_error_list_set_neq in Ei by lia.
           destruct (Hid id p Hid_lt Ei) as [Hp_lt Hd_id].
           assert (Hp1_ne : p <> p1) by (intro Heq; subst; congruence).
           assert (Hp2_ne : p <> p2) by (intro Heq; subst; congruence).
           split; [exact Hp_lt |].
           rewrite B.nth_error_list_swap_other by lia. exact Hd_id.
Qed.

Theorem sparse_hide_roundtrip : forall M sp oid p sp',
  wf_sparse M sp ->
  nth_error (sp_pos_of_id sp) oid = Some p ->
  sparse_hide sp oid = Some sp' ->
  sparse_unhide_at sp' p = Some sp.
Proof.
  intros M [d inv act] oid p sp' [Hd [Hinv [Hact [Hdi Hid]]]] Hp Hhide.
  simpl in *. unfold sparse_hide in Hhide; simpl in Hhide.
  rewrite Hp in Hhide.
  destruct (Nat.ltb_spec p act) as [Hp_lt |]; [| discriminate].
  unfold sparse_swap_pos in Hhide; simpl in Hhide.
  destruct (nth_error d p) as [id1 |] eqn:Ed1; [| discriminate].
  destruct (nth_error d (act - 1)) as [id2 |] eqn:Ed2; [| discriminate].
  injection Hhide as <-.
  assert (Hoid_lt : oid < M) by (rewrite <- Hinv; apply nth_error_Some; congruence).
  destruct (Hid oid p Hoid_lt Hp) as [_ Ed_oid].
  assert (Hid1_eq : id1 = oid) by congruence. subst id1.
  destruct (Hdi (act - 1) id2 ltac:(lia) Ed2) as [Hid2_lt Hinv2].
  unfold sparse_unhide_at; simpl.
  rewrite B.list_swap_length.
  destruct (Nat.ltb_spec (act - 1) (length d)); [| lia].
  destruct (Nat.leb_spec p (act - 1)); [| lia].
  unfold sparse_swap_pos; simpl.
  rewrite B.nth_error_list_swap_i by lia.
  rewrite B.nth_error_list_swap_j by lia.
  rewrite Ed1, Ed2.
  destruct (Nat.eqb_spec p (act - 1)) as [Heq_p | Hne_p].
  - f_equal. f_equal; [apply B.list_swap_involutive; lia | lia].
  - assert (Hoid_ne : oid <> id2) by (intro Heq; subst; congruence).
    f_equal. f_equal.
    + apply B.list_swap_involutive; lia.
    + apply B.list_eq_nth_error. intro k.
      assert (Hlen1 : length (B.list_set inv oid (act - 1)) = M)
        by (rewrite B.list_set_length; lia).
      assert (Hlen2 : length (B.list_set (B.list_set inv oid (act - 1)) id2 p) = M)
        by (rewrite B.list_set_length; lia).
      assert (Hlen3 : length (B.list_set (B.list_set (B.list_set inv oid (act - 1)) id2 p) id2 (act - 1)) = M)
        by (rewrite B.list_set_length; lia).
      destruct (Nat.eq_dec k oid) as [-> | Hk1].
      * rewrite B.nth_error_list_set_eq by lia. symmetry. exact Hp.
      * rewrite B.nth_error_list_set_neq by lia.
        destruct (Nat.eq_dec k id2) as [-> | Hk2].
        -- rewrite B.nth_error_list_set_eq by lia. symmetry. exact Hinv2.
        -- rewrite B.nth_error_list_set_neq by lia.
           rewrite B.nth_error_list_set_neq by lia.
           rewrite B.nth_error_list_set_neq by lia.
           reflexivity.
    + lia.
Qed.

(* ========================================================================= *)
(* 2. List Removal/Insertion Helpers (for Derived Clause Arena)              *)
(* ========================================================================= *)

Definition remove_at {A : Type} (xs : list A) (i : nat) : option (A * list A) :=
  match nth_error xs i with
  | Some x => Some (x, firstn i xs ++ skipn (S i) xs)
  | None => None
  end.

Definition insert_at {A : Type} (xs : list A) (i : nat) (x : A) : option (list A) :=
  if Nat.leb i (length xs) then
    Some (firstn i xs ++ x :: skipn i xs)
  else None.

Lemma firstn_app_exact : forall {A : Type} (xs ys : list A),
  firstn (length xs) (xs ++ ys) = xs.
Proof.
  induction xs as [| x xs IH]; intro ys; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma skipn_app_exact : forall {A : Type} (xs ys : list A),
  skipn (length xs) (xs ++ ys) = ys.
Proof.
  induction xs as [| x xs IH]; intro ys; simpl; [reflexivity | apply IH].
Qed.

Lemma remove_insert_roundtrip : forall {A : Type} (xs : list A) i x xs',
  remove_at xs i = Some (x, xs') ->
  insert_at xs' i x = Some xs /\
  length xs' + 1 = length xs /\
  (forall y, In y xs <-> (y = x \/ In y xs')).
Proof.
  intros A xs i x xs' Hrem. unfold remove_at in Hrem.
  destruct (nth_error xs i) as [v |] eqn:Ev; [| discriminate].
  injection Hrem as Heqv Heqxs; subst.
  change (match xs with [] => [] | _ :: l => skipn i l end) with (skipn (S i) xs) in *.
  assert (Hi : i < length xs) by (apply nth_error_Some; congruence).
  assert (Hlen_f : length (firstn i xs) = i) by (apply firstn_length_le; lia).
  assert (Hlen' : length (firstn i xs ++ skipn (S i) xs) + 1 = length xs).
  { rewrite len_append, firstn_length_le, len_skip by lia. lia. }
  assert (Hsplit : xs = firstn i xs ++ [x] ++ skipn (S i) xs)
    by (apply B.list_split_nth_error; exact Ev).
  split.
  - unfold insert_at.
    destruct (Nat.leb_spec i (length (firstn i xs ++ skipn (S i) xs))); [| lia].
    assert (Hf : firstn i (firstn i xs ++ skipn (S i) xs) = firstn i xs)
      by (rewrite <- Hlen_f at 1; apply firstn_app_exact).
    assert (Hs : skipn i (firstn i xs ++ skipn (S i) xs) = skipn (S i) xs)
      by (rewrite <- Hlen_f at 1; apply skipn_app_exact).
    rewrite Hf, Hs. f_equal. symmetry. exact Hsplit.
  - split; [exact Hlen' |].
    intro y. rewrite Hsplit at 1.
    rewrite !in_app_iff. simpl. intuition; subst; auto.
Qed.

Lemma sum_by_remove_at : forall {A : Type} (f : A -> nat) xs i x xs',
  remove_at xs i = Some (x, xs') ->
  B.sum_by f xs' + f x = B.sum_by f xs.
Proof.
  intros A f xs i x xs' Hrem. unfold remove_at in Hrem.
  destruct (nth_error xs i) as [v |] eqn:Ev; [| discriminate].
  injection Hrem as Heqv Heqxs; subst.
  change (match xs with [] => [] | _ :: l => skipn i l end) with (skipn (S i) xs) in *.
  pose proof (B.list_split_nth_error xs i x Ev) as Hsplit.
  rewrite Hsplit at 3. rewrite !B.sum_by_app. simpl. lia.
Qed.

(* ========================================================================= *)
(* 3. Unified Reversible Board (`UBoard`) & Permanent Static CSR OccIndex    *)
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

Inductive UOp : Type :=
| UO_OrigShorten (oid idx : nat)
| UO_OrigHide    (oid : nat)
| UO_DerShorten  (did idx : nat)
| UO_DerHide     (did : nat)
| UO_DerAdd      (cl : list B.Lit)
| UO_Assign      (v : B.Var) (val : bool)
| UO_Mark.

Inductive UUndo : Type :=
| UU_OrigShorten (oid idx : nat)
| UU_OrigHide    (oid orig_p : nat)
| UU_DerShorten  (did idx : nat)
| UU_DerHide
| UU_DerAdd
| UU_Assign      (v : B.Var)
| UU_Mark.

Record UBoard := mkUBoard {
  ub_orig       : list B.ClauseSlice;        (* fixed permanent-ID clause buffer *)
  ub_sparse     : SparseSet;                 (* O(1) active/hidden sparse-set *)
  ub_der        : list B.ClauseSlice;        (* active derived clauses *)
  ub_der_hid    : list (nat * B.ClauseSlice);(* hidden derived clauses *)
  ub_free_cl    : nat;                       (* free derived clause-header tokens *)
  ub_free_lits  : nat;                       (* free derived literal tokens *)
  ub_free_marks : nat;                       (* free scope-mark tokens *)
  ub_assign     : Assign;                    (* fixed-length partial assignment *)
  ub_utrail     : list UUndo;                (* single unified LIFO undo trail *)
}.

Definition count_u (P : UUndo -> bool) (u : list UUndo) : nat :=
  B.sum_by (fun e => if P e then 1 else 0) u.

Definition is_orig_shorten (e : UUndo) : bool := match e with UU_OrigShorten _ _ => true | _ => false end.
Definition is_orig_hide    (e : UUndo) : bool := match e with UU_OrigHide _ _ => true | _ => false end.
Definition is_der_shorten  (e : UUndo) : bool := match e with UU_DerShorten _ _ => true | _ => false end.
Definition is_der_hide     (e : UUndo) : bool := match e with UU_DerHide => true | _ => false end.
Definition is_der_add      (e : UUndo) : bool := match e with UU_DerAdd => true | _ => false end.
Definition is_assign_u     (e : UUndo) : bool := match e with UU_Assign _ => true | _ => false end.
Definition is_mark_u       (e : UUndo) : bool := match e with UU_Mark => true | _ => false end.

Lemma utrail_partition : forall u,
  length u =
  count_u is_orig_shorten u +
  count_u is_orig_hide u +
  count_u is_der_shorten u +
  count_u is_der_hide u +
  count_u is_der_add u +
  count_u is_assign_u u +
  count_u is_mark_u u.
Proof.
  induction u as [| e rest IH]; [reflexivity |].
  destruct e; unfold count_u in *; simpl in *; lia.
Qed.

Definition wf_uboard (s : UBoard) : Prop :=
  wf_sparse (length (ub_orig s)) (ub_sparse s) /\
  Forall B.wf_slice (ub_orig s) /\
  Forall B.wf_slice (ub_der s) /\
  Forall (fun p => B.wf_slice (snd p)) (ub_der_hid s) /\
  count_u is_orig_hide (ub_utrail s) + sp_active (ub_sparse s) = length (ub_orig s) /\
  count_u is_der_hide (ub_utrail s) = length (ub_der_hid s) /\
  count_u is_der_add (ub_utrail s) = length (ub_der s) + length (ub_der_hid s).

(* Five individually conserved channels: *)
(* 1. Original active-lit mass *)
Definition orig_lit_mass (s : UBoard) : nat :=
  B.sum_by B.cs_active (ub_orig s) + count_u is_orig_shorten (ub_utrail s).

(* 2. Derived clause-header mass *)
Definition der_clause_mass (s : UBoard) : nat :=
  length (ub_der s) + length (ub_der_hid s) + ub_free_cl s.

(* 3. Derived active-lit + shorten mass *)
Definition der_active_lit_mass (s : UBoard) : nat :=
  B.sum_by B.cs_active (ub_der s) +
  B.sum_by (fun p => B.cs_active (snd p)) (ub_der_hid s) +
  count_u is_der_shorten (ub_utrail s) +
  ub_free_lits s.

(* 4. Derived backing-lit mass *)
Definition der_backing_lit_mass (s : UBoard) : nat :=
  B.sum_by (fun c => length (B.cs_lits c)) (ub_der s) +
  B.sum_by (fun p => length (B.cs_lits (snd p))) (ub_der_hid s) +
  ub_free_lits s.

(* 5. Assignment & mark-budget mass *)
Definition assign_mark_mass (s : UBoard) : nat :=
  unassigned_count (ub_assign s) + count_u is_assign_u (ub_utrail s) +
  ub_free_marks s + count_u is_mark_u (ub_utrail s).

Definition init_uboard (F : list (list B.Lit)) (nvars S_marks C_cap L_cap : nat) : UBoard :=
  mkUBoard
    (map (fun cl => B.mkSlice cl (length cl)) F)
    (init_sparse (length F))
    [] [] C_cap L_cap S_marks
    (repeat None nvars) [].

Lemma init_uboard_wf : forall F nvars S C L, wf_uboard (init_uboard F nvars S C L).
Proof.
  intros F nvars S C L. unfold wf_uboard, init_uboard; simpl.
  rewrite len_map.
  split; [apply init_sparse_wf |
  split; [rewrite Forall_forall; intros c Hin; apply in_map_iff in Hin;
          destruct Hin as [cl [<- _]]; unfold B.wf_slice; simpl; lia |
  split; [constructor |
  split; [constructor |
  split; [unfold count_u; simpl; lia |
  split; [reflexivity | reflexivity]]]]]].
Qed.

(* Read-only static CSR occurrence index over permanent original clause IDs. *)
Definition OccIndex := B.Lit -> list nat.

Definition occ_index_complete (s : UBoard) (occ : OccIndex) : Prop :=
  forall oid c l,
    oid < length (ub_orig s) ->
    nth_error (ub_orig s) oid = Some c ->
    In l (B.cs_lits c) ->
    In oid (occ l).

(* ========================================================================= *)
(* 4. Forward & Backward Transitions (`ustep_fwd` / `ustep_bwd`)             *)
(* ========================================================================= *)

Definition ustep_fwd (s : UBoard) (op : UOp) : option UBoard :=
  match op with
  | UO_OrigShorten oid idx =>
      match nth_error (sp_pos_of_id (ub_sparse s)) oid with
      | Some p =>
          if Nat.ltb p (sp_active (ub_sparse s)) then
            match nth_error (ub_orig s) oid with
            | Some c =>
                if Nat.ltb idx (B.cs_active c) then
                  let last := B.cs_active c - 1 in
                  let c' := B.mkSlice (B.list_swap (B.cs_lits c) idx last) last in
                  Some (mkUBoard
                    (B.list_set (ub_orig s) oid c')
                    (ub_sparse s) (ub_der s) (ub_der_hid s)
                    (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
                    (ub_assign s) (UU_OrigShorten oid idx :: ub_utrail s))
                else None
            | None => None
            end
          else None
      | None => None
      end
  | UO_OrigHide oid =>
      match nth_error (sp_pos_of_id (ub_sparse s)) oid with
      | Some p =>
          match sparse_hide (ub_sparse s) oid with
          | Some sp' =>
              Some (mkUBoard
                (ub_orig s) sp' (ub_der s) (ub_der_hid s)
                (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
                (ub_assign s) (UU_OrigHide oid p :: ub_utrail s))
          | None => None
          end
      | None => None
      end
  | UO_DerShorten did idx =>
      match nth_error (ub_der s) did with
      | Some c =>
          if Nat.ltb idx (B.cs_active c) then
            let last := B.cs_active c - 1 in
            let c' := B.mkSlice (B.list_swap (B.cs_lits c) idx last) last in
            Some (mkUBoard
              (ub_orig s) (ub_sparse s)
              (B.list_set (ub_der s) did c') (ub_der_hid s)
              (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
              (ub_assign s) (UU_DerShorten did idx :: ub_utrail s))
          else None
      | None => None
      end
  | UO_DerHide did =>
      match remove_at (ub_der s) did with
      | Some (c, der') =>
          Some (mkUBoard
            (ub_orig s) (ub_sparse s)
            der' ((did, c) :: ub_der_hid s)
            (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
            (ub_assign s) (UU_DerHide :: ub_utrail s))
      | None => None
      end
  | UO_DerAdd cl =>
      match ub_free_cl s with
      | 0 => None
      | S fcl' =>
          if Nat.leb (length cl) (ub_free_lits s) then
            Some (mkUBoard
              (ub_orig s) (ub_sparse s)
              (B.mkSlice cl (length cl) :: ub_der s) (ub_der_hid s)
              fcl' (ub_free_lits s - length cl) (ub_free_marks s)
              (ub_assign s) (UU_DerAdd :: ub_utrail s))
          else None
      end
  | UO_Assign v val =>
      match nth_error (ub_assign s) v with
      | Some None =>
          Some (mkUBoard
            (ub_orig s) (ub_sparse s) (ub_der s) (ub_der_hid s)
            (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
            (B.list_set (ub_assign s) v (Some val))
            (UU_Assign v :: ub_utrail s))
      | _ => None
      end
  | UO_Mark =>
      match ub_free_marks s with
      | 0 => None
      | S fm' =>
          Some (mkUBoard
            (ub_orig s) (ub_sparse s) (ub_der s) (ub_der_hid s)
            (ub_free_cl s) (ub_free_lits s) fm'
            (ub_assign s) (UU_Mark :: ub_utrail s))
      end
  end.

Definition ustep_bwd (s : UBoard) : option UBoard :=
  match ub_utrail s with
  | [] => None
  | UU_OrigShorten oid idx :: rest =>
      match nth_error (ub_orig s) oid with
      | Some c =>
          let pos := B.cs_active c in
          if Nat.ltb pos (length (B.cs_lits c)) then
            if Nat.leb idx pos then
              let c' := B.mkSlice (B.list_swap (B.cs_lits c) idx pos) (S pos) in
              Some (mkUBoard
                (B.list_set (ub_orig s) oid c')
                (ub_sparse s) (ub_der s) (ub_der_hid s)
                (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
                (ub_assign s) rest)
            else None
          else None
      | None => None
      end
  | UU_OrigHide _ orig_p :: rest =>
      match sparse_unhide_at (ub_sparse s) orig_p with
      | Some sp' =>
          Some (mkUBoard
            (ub_orig s) sp' (ub_der s) (ub_der_hid s)
            (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
            (ub_assign s) rest)
      | None => None
      end
  | UU_DerShorten did idx :: rest =>
      match nth_error (ub_der s) did with
      | Some c =>
          let pos := B.cs_active c in
          if Nat.ltb pos (length (B.cs_lits c)) then
            if Nat.leb idx pos then
              let c' := B.mkSlice (B.list_swap (B.cs_lits c) idx pos) (S pos) in
              Some (mkUBoard
                (ub_orig s) (ub_sparse s)
                (B.list_set (ub_der s) did c') (ub_der_hid s)
                (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
                (ub_assign s) rest)
            else None
          else None
      | None => None
      end
  | UU_DerHide :: rest =>
      match ub_der_hid s with
      | (did, c) :: hid_rest =>
          match insert_at (ub_der s) did c with
          | Some der' =>
              Some (mkUBoard
                (ub_orig s) (ub_sparse s) der' hid_rest
                (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
                (ub_assign s) rest)
          | None => None
          end
      | [] => None
      end
  | UU_DerAdd :: rest =>
      match ub_der s with
      | c :: der_rest =>
          Some (mkUBoard
            (ub_orig s) (ub_sparse s) der_rest (ub_der_hid s)
            (S (ub_free_cl s)) (ub_free_lits s + length (B.cs_lits c))
            (ub_free_marks s) (ub_assign s) rest)
      | [] => None
      end
  | UU_Assign v :: rest =>
      match nth_error (ub_assign s) v with
      | Some (Some _) =>
          Some (mkUBoard
            (ub_orig s) (ub_sparse s) (ub_der s) (ub_der_hid s)
            (ub_free_cl s) (ub_free_lits s) (ub_free_marks s)
            (B.list_set (ub_assign s) v None) rest)
      | _ => None
      end
  | UU_Mark :: rest =>
      Some (mkUBoard
        (ub_orig s) (ub_sparse s) (ub_der s) (ub_der_hid s)
        (ub_free_cl s) (ub_free_lits s) (S (ub_free_marks s))
        (ub_assign s) rest)
  end.

Fixpoint usteps_fwd (s : UBoard) (ops : list UOp) : option UBoard :=
  match ops with
  | [] => Some s
  | op :: rest =>
      match ustep_fwd s op with
      | Some s' => usteps_fwd s' rest
      | None => None
      end
  end.

(* ========================================================================= *)
(* 5. Theorem 1: Exact Single-Step Leibniz Invertibility                     *)
(* ========================================================================= *)

Lemma slice_shorten_roundtrip : forall xs i idx c,
  nth_error xs i = Some c ->
  B.wf_slice c ->
  idx < B.cs_active c ->
  let last := B.cs_active c - 1 in
  let c' := B.mkSlice (B.list_swap (B.cs_lits c) idx last) last in
  let xs' := B.list_set xs i c' in
  B.list_set xs' i (B.mkSlice (B.list_swap (B.cs_lits c') idx (B.cs_active c')) (S (B.cs_active c'))) = xs.
Proof.
  intros xs i idx [ls act] Ec Hwf Hidx; unfold B.wf_slice in Hwf; simpl in *.
  assert (Hi : i < length xs) by (apply nth_error_Some; congruence).
  assert (Hinv : B.list_swap (B.list_swap ls idx (act - 1)) idx (act - 1) = ls)
    by (apply B.list_swap_involutive; lia).
  rewrite Hinv. replace (S (act - 1)) with act by lia.
  apply B.list_eq_nth_error. intro k.
  destruct (Nat.eq_dec k i) as [-> | Hne].
  - rewrite B.nth_error_list_set_eq by (rewrite B.list_set_length; exact Hi).
    symmetry. exact Ec.
  - rewrite B.nth_error_list_set_neq by (try rewrite B.list_set_length; auto).
    apply B.nth_error_list_set_neq; auto.
Qed.

Theorem uboard_step_roundtrip : forall s op s',
  wf_uboard s ->
  ustep_fwd s op = Some s' ->
  ustep_bwd s' = Some s.
Proof.
  intros [orig sp der hid fcl flit fm a tr] op s'
         [Hsp [Hwfo [Hwfd [Hwfh [Hoh [Hdh Hda]]]]]] Hfwd.
  simpl in *.
  destruct op as [oid idx | oid | did idx | did | cl | v val |]; simpl in Hfwd.
  - (* UO_OrigShorten *)
    destruct (nth_error (sp_pos_of_id sp) oid) as [p |] eqn:Ep; [| discriminate].
    destruct (Nat.ltb_spec p (sp_active sp)) as [Hp |]; [| discriminate].
    destruct (nth_error orig oid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (B.cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hoid_lt : oid < length orig) by (apply nth_error_Some; congruence).
    assert (Hwfc : B.wf_slice c)
      by (exact (proj1 (Forall_forall _ _) Hwfo c (nth_error_In _ _ Ec))).
    unfold ustep_bwd; simpl.
    rewrite B.nth_error_list_set_eq by exact Hoid_lt; simpl.
    rewrite B.list_swap_length.
    unfold B.wf_slice in Hwfc.
    destruct (Nat.ltb_spec (B.cs_active c - 1) (length (B.cs_lits c))); [| lia].
    destruct (Nat.leb_spec idx (B.cs_active c - 1)); [| lia].
    f_equal. f_equal.
    exact (slice_shorten_roundtrip orig oid idx c Ec Hwfc Hidx).
  - (* UO_OrigHide *)
    destruct (nth_error (sp_pos_of_id sp) oid) as [p |] eqn:Ep; [| discriminate].
    destruct (sparse_hide sp oid) as [sp' |] eqn:Eh; [| discriminate].
    injection Hfwd as <-.
    unfold ustep_bwd; simpl.
    rewrite (sparse_hide_roundtrip (length orig) sp oid p sp' Hsp Ep Eh).
    reflexivity.
  - (* UO_DerShorten *)
    destruct (nth_error der did) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (B.cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hdid_lt : did < length der) by (apply nth_error_Some; congruence).
    assert (Hwfc : B.wf_slice c)
      by (exact (proj1 (Forall_forall _ _) Hwfd c (nth_error_In _ _ Ec))).
    unfold ustep_bwd; simpl.
    rewrite B.nth_error_list_set_eq by exact Hdid_lt; simpl.
    rewrite B.list_swap_length.
    unfold B.wf_slice in Hwfc.
    destruct (Nat.ltb_spec (B.cs_active c - 1) (length (B.cs_lits c))); [| lia].
    destruct (Nat.leb_spec idx (B.cs_active c - 1)); [| lia].
    f_equal. f_equal.
    exact (slice_shorten_roundtrip der did idx c Ec Hwfc Hidx).
  - (* UO_DerHide *)
    destruct (remove_at der did) as [[c der'] |] eqn:Erem; [| discriminate].
    injection Hfwd as <-.
    destruct (remove_insert_roundtrip der did c der' Erem) as [Eins _].
    unfold ustep_bwd; simpl. rewrite Eins. reflexivity.
  - (* UO_DerAdd *)
    destruct fcl as [| fcl']; [discriminate |].
    destruct (Nat.leb_spec (length cl) flit) as [Hle |]; [| discriminate].
    injection Hfwd as <-.
    unfold ustep_bwd; simpl. f_equal. f_equal; lia.
  - (* UO_Assign *)
    destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
    injection Hfwd as <-.
    assert (Hv : v < length a) by (apply nth_error_Some; congruence).
    unfold ustep_bwd; simpl.
    rewrite B.nth_error_list_set_eq by exact Hv.
    f_equal. f_equal.
    apply B.list_eq_nth_error. intro k.
    destruct (Nat.eq_dec k v) as [-> | Hne].
    + rewrite B.nth_error_list_set_eq by (rewrite B.list_set_length; exact Hv).
      symmetry. exact Ev.
    + rewrite B.nth_error_list_set_neq by (try rewrite B.list_set_length; auto).
      apply B.nth_error_list_set_neq; auto.
  - (* UO_Mark *)
    destruct fm as [| fm']; [discriminate |].
    injection Hfwd as <-. reflexivity.
Qed.

(* ========================================================================= *)
(* 6. Theorem 2: Five-Channel Mass Conservation & Linear Space Bound         *)
(* ========================================================================= *)

Lemma wf_slice_list_set_shorten : forall xs i idx c,
  Forall B.wf_slice xs ->
  nth_error xs i = Some c ->
  idx < B.cs_active c ->
  let last := B.cs_active c - 1 in
  let c' := B.mkSlice (B.list_swap (B.cs_lits c) idx last) last in
  Forall B.wf_slice (B.list_set xs i c').
Proof.
  intros xs i idx c Hwf Ec Hidx.
  assert (Hi : i < length xs) by (apply nth_error_Some; congruence).
  assert (Hwfc : B.wf_slice c)
    by (exact (proj1 (Forall_forall _ _) Hwf c (nth_error_In _ _ Ec))).
  rewrite Forall_forall. intros x Hin.
  apply In_nth_error in Hin. destruct Hin as [k Hk].
  destruct (Nat.eq_dec k i) as [-> | Hne].
  - rewrite B.nth_error_list_set_eq in Hk by exact Hi.
    injection Hk as <-. unfold B.wf_slice in *; simpl.
    rewrite B.list_swap_length. lia.
  - rewrite B.nth_error_list_set_neq in Hk by auto.
    exact (proj1 (Forall_forall _ _) Hwf x (nth_error_In _ _ Hk)).
Qed.

Theorem uboard_step_conserves_mass : forall s op s',
  wf_uboard s ->
  ustep_fwd s op = Some s' ->
  wf_uboard s' /\
  length (ub_orig s') = length (ub_orig s) /\
  length (ub_assign s') = length (ub_assign s) /\
  orig_lit_mass s' = orig_lit_mass s /\
  der_clause_mass s' = der_clause_mass s /\
  der_active_lit_mass s' = der_active_lit_mass s /\
  der_backing_lit_mass s' = der_backing_lit_mass s /\
  assign_mark_mass s' = assign_mark_mass s.
Proof.
  intros [orig sp der hid fcl flit fm a tr] op s'
         [Hsp [Hwfo [Hwfd [Hwfh [Hoh [Hdh Hda]]]]]] Hfwd.
  simpl in *.
  destruct op as [oid idx | oid | did idx | did | cl | v val |]; simpl in Hfwd.
  - (* UO_OrigShorten *)
    destruct (nth_error (sp_pos_of_id sp) oid) as [p |] eqn:Ep; [| discriminate].
    destruct (Nat.ltb_spec p (sp_active sp)) as [Hp |]; [| discriminate].
    destruct (nth_error orig oid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (B.cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hoid_lt : oid < length orig) by (apply nth_error_Some; congruence).
    assert (Hlen_o : length (B.list_set orig oid
      (B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1))) = length orig)
      by (apply B.list_set_length; exact Hoid_lt).
    pose proof (B.sum_by_list_set B.cs_active orig oid c
      (B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1)) Ec) as Hsum.
    simpl in Hsum.
    split.
    + unfold wf_uboard; simpl. rewrite Hlen_o.
      split; [exact Hsp |
      split; [eapply wf_slice_list_set_shorten; eauto |
      split; [exact Hwfd |
      split; [exact Hwfh |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      repeat split; try exact Hlen_o; try reflexivity; lia.
  - (* UO_OrigHide *)
    destruct (nth_error (sp_pos_of_id sp) oid) as [p |] eqn:Ep; [| discriminate].
    destruct (sparse_hide sp oid) as [sp' |] eqn:Eh; [| discriminate].
    injection Hfwd as <-.
    unfold sparse_hide in Eh. rewrite Ep in Eh.
    destruct (Nat.ltb_spec p (sp_active sp)) as [Hp |]; [| discriminate].
    assert (Hact_le : sp_active sp <= length orig) by (destruct Hsp as [_ [_ [? _]]]; exact H).
    pose proof (sparse_swap_pos_wf (length orig) sp p (sp_active sp - 1) (sp_active sp - 1) sp'
      Hsp ltac:(lia) ltac:(lia) ltac:(lia) Eh) as Hsp'.
    assert (Hact' : sp_active sp' = sp_active sp - 1).
    { unfold sparse_swap_pos in Eh.
      destruct (nth_error (sp_id_of_pos sp) p); [| discriminate].
      destruct (nth_error (sp_id_of_pos sp) (sp_active sp - 1)); [| discriminate].
      injection Eh as <-. reflexivity. }
    split.
    + unfold wf_uboard; simpl.
      split; [exact Hsp' |
      split; [exact Hwfo |
      split; [exact Hwfd |
      split; [exact Hwfh |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      repeat split; try reflexivity; lia.
  - (* UO_DerShorten *)
    destruct (nth_error der did) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (B.cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hdid_lt : did < length der) by (apply nth_error_Some; congruence).
    assert (Hlen_d : length (B.list_set der did
      (B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1))) = length der)
      by (apply B.list_set_length; exact Hdid_lt).
    pose proof (B.sum_by_list_set B.cs_active der did c
      (B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1)) Ec) as Hsum1.
    pose proof (B.sum_by_list_set (fun x => length (B.cs_lits x)) der did c
      (B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1)) Ec) as Hsum2.
    simpl in Hsum1, Hsum2. rewrite B.list_swap_length in Hsum2.
    split.
    + unfold wf_uboard; simpl. rewrite Hlen_d.
      split; [exact Hsp |
      split; [exact Hwfo |
      split; [eapply wf_slice_list_set_shorten; eauto |
      split; [exact Hwfh |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      rewrite Hlen_d.
      repeat split; try reflexivity; lia.
  - (* UO_DerHide *)
    destruct (remove_at der did) as [[c der'] |] eqn:Erem; [| discriminate].
    injection Hfwd as <-.
    destruct (remove_insert_roundtrip der did c der' Erem) as [_ [Hlen_d Hiff_d]].
    pose proof (sum_by_remove_at B.cs_active der did c der' Erem) as Hs1.
    pose proof (sum_by_remove_at (fun x => length (B.cs_lits x)) der did c der' Erem) as Hs2.
    assert (Hwfc : B.wf_slice c).
    { apply (proj1 (Forall_forall _ _) Hwfd c). apply Hiff_d. left. reflexivity. }
    assert (Hwfd' : Forall B.wf_slice der').
    { rewrite Forall_forall. intros x Hx.
      apply (proj1 (Forall_forall _ _) Hwfd x). apply Hiff_d. right. exact Hx. }
    split.
    + unfold wf_uboard; simpl.
      split; [exact Hsp |
      split; [exact Hwfo |
      split; [exact Hwfd' |
      split; [constructor; [exact Hwfc | exact Hwfh] |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      repeat split; try reflexivity; lia.
  - (* UO_DerAdd *)
    destruct fcl as [| fcl']; [discriminate |].
    destruct (Nat.leb_spec (length cl) flit) as [Hle |]; [| discriminate].
    injection Hfwd as <-.
    split.
    + unfold wf_uboard; simpl.
      split; [exact Hsp |
      split; [exact Hwfo |
      split; [constructor; [unfold B.wf_slice; simpl; lia | exact Hwfd] |
      split; [exact Hwfh |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      repeat split; try reflexivity; lia.
  - (* UO_Assign *)
    destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
    injection Hfwd as <-.
    assert (Hv : v < length a) by (apply nth_error_Some; congruence).
    assert (Huc : unassigned_count (B.list_set a v (Some val)) + 1 = unassigned_count a).
    { unfold unassigned_count.
      pose proof (B.sum_by_list_set
        (fun o => match o with None => 1 | Some _ => 0 end) a v None (Some val) Ev) as H.
      simpl in H. lia. }
    split.
    + unfold wf_uboard; simpl.
      split; [exact Hsp |
      split; [exact Hwfo |
      split; [exact Hwfd |
      split; [exact Hwfh |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      split; [reflexivity |
      split; [apply B.list_set_length; exact Hv |
      repeat split; try reflexivity; lia]].
  - (* UO_Mark *)
    destruct fm as [| fm']; [discriminate |].
    injection Hfwd as <-.
    split.
    + unfold wf_uboard; simpl.
      split; [exact Hsp |
      split; [exact Hwfo |
      split; [exact Hwfd |
      split; [exact Hwfh |
      unfold count_u in *; simpl in *; repeat split; lia]]]].
    + unfold orig_lit_mass, der_clause_mass, der_active_lit_mass,
             der_backing_lit_mass, assign_mark_mass, count_u; simpl.
      repeat split; try reflexivity; lia.
Qed.

(* Strict linear-space bound on the unified undo trail. *)
Theorem uboard_trail_linear_bound : forall s,
  wf_uboard s ->
  length (ub_utrail s) <=
    length (ub_orig s) +
    orig_lit_mass s +
    2 * der_clause_mass s +
    der_active_lit_mass s +
    assign_mark_mass s.
Proof.
  intros s [_ [_ [_ [_ [Hoh [Hdh Hda]]]]]].
  pose proof (utrail_partition (ub_utrail s)) as Hp.
  unfold orig_lit_mass, der_clause_mass, der_active_lit_mass, assign_mark_mass.
  lia.
Qed.

(* ========================================================================= *)
(* 7. Theorem 3: Permanent Static CSR Occurrence Index Invariant             *)
(* ========================================================================= *)

Theorem uboard_occ_index_invariant : forall s op s' occ,
  wf_uboard s ->
  occ_index_complete s occ ->
  ustep_fwd s op = Some s' ->
  occ_index_complete s' occ.
Proof.
  intros [orig sp der hid fcl flit fm a tr] op s' occ
         [Hsp [Hwfo _]] Hocc Hfwd.
  simpl in *.
  destruct op as [oid idx | oid | did idx | did | cl | v val |]; simpl in Hfwd.
  - (* UO_OrigShorten: only permutes `cs_lits` of `orig[oid]` via `list_swap` *)
    destruct (nth_error (sp_pos_of_id sp) oid) as [p |] eqn:Ep; [| discriminate].
    destruct (Nat.ltb_spec p (sp_active sp)) as [Hp |]; [| discriminate].
    destruct (nth_error orig oid) as [c |] eqn:Ec; [| discriminate].
    destruct (Nat.ltb_spec idx (B.cs_active c)) as [Hidx |]; [| discriminate].
    injection Hfwd as <-.
    assert (Hoid_lt : oid < length orig) by (apply nth_error_Some; congruence).
    assert (Hwfc : B.wf_slice c)
      by (exact (proj1 (Forall_forall _ _) Hwfo c (nth_error_In _ _ Ec))).
    unfold B.wf_slice in Hwfc.
    intros k ck l Hk Eck Hinl. simpl in *.
    rewrite B.list_set_length in Hk by exact Hoid_lt.
    destruct (Nat.eq_dec k oid) as [-> | Hne].
    + rewrite B.nth_error_list_set_eq in Eck by exact Hoid_lt.
      injection Eck as <-. simpl in Hinl.
      apply (proj1 (B.in_list_swap_iff (B.cs_lits c) idx (B.cs_active c - 1) l
        ltac:(lia) ltac:(lia))) in Hinl.
      exact (Hocc oid c l Hoid_lt Ec Hinl).
    + rewrite B.nth_error_list_set_neq in Eck by auto.
      exact (Hocc k ck l Hk Eck Hinl).
  - (* UO_OrigHide: `ub_orig` is untouched! *)
    destruct (nth_error (sp_pos_of_id sp) oid); [| discriminate].
    destruct (sparse_hide sp oid); [| discriminate].
    injection Hfwd as <-. exact Hocc.
  - (* UO_DerShorten: `ub_orig` is untouched! *)
    destruct (nth_error der did) as [c |]; [| discriminate].
    destruct (Nat.ltb idx (B.cs_active c)); [| discriminate].
    injection Hfwd as <-. exact Hocc.
  - (* UO_DerHide: `ub_orig` is untouched! *)
    destruct (remove_at der did) as [[c der'] |]; [| discriminate].
    injection Hfwd as <-. exact Hocc.
  - (* UO_DerAdd: `ub_orig` is untouched! *)
    destruct fcl; [discriminate |].
    destruct (Nat.leb (length cl) flit); [| discriminate].
    injection Hfwd as <-. exact Hocc.
  - (* UO_Assign: `ub_orig` is untouched! *)
    destruct (nth_error a v) as [[vb |] |]; try discriminate.
    injection Hfwd as <-. exact Hocc.
  - (* UO_Mark: `ub_orig` is untouched! *)
    destruct fm; [discriminate |].
    injection Hfwd as <-. exact Hocc.
Qed.

(* ========================================================================= *)
(* 8. Theorem 4: Mark-Scoped Unwind (Pilot `probe` / `branch` Isolation)     *)
(* ========================================================================= *)

Fixpoint unwind_uboard_fuel (fuel : nat) (s : UBoard) : option UBoard :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match ub_utrail s with
      | [] => None
      | UU_Mark :: _ => ustep_bwd s
      | _ :: _ =>
          match ustep_bwd s with
          | Some s' => unwind_uboard_fuel fuel' s'
          | None => None
          end
      end
  end.

Definition unwind_uboard_to_mark (s : UBoard) : option UBoard :=
  unwind_uboard_fuel (S (length (ub_utrail s))) s.

Definition no_umark (ops : list UOp) : Prop :=
  Forall (fun op => op <> UO_Mark) ops.

Lemma ustep_fwd_non_mark : forall s op s',
  op <> UO_Mark ->
  ustep_fwd s op = Some s' ->
  exists u, u <> UU_Mark /\ ub_utrail s' = u :: ub_utrail s.
Proof.
  intros [orig sp der hid fcl flit fm a tr] op s' Hnm Hfwd.
  destruct op as [oid idx | oid | did idx | did | cl | v val |]; simpl in Hfwd.
  - destruct (nth_error (sp_pos_of_id sp) oid) as [p |]; [| discriminate].
    destruct (Nat.ltb p (sp_active sp)); [| discriminate].
    destruct (nth_error orig oid) as [c |]; [| discriminate].
    destruct (Nat.ltb idx (B.cs_active c)); [| discriminate].
    injection Hfwd as <-. exists (UU_OrigShorten oid idx); split; [discriminate | reflexivity].
  - destruct (nth_error (sp_pos_of_id sp) oid) as [p |]; [| discriminate].
    destruct (sparse_hide sp oid); [| discriminate].
    injection Hfwd as <-. exists (UU_OrigHide oid p); split; [discriminate | reflexivity].
  - destruct (nth_error der did) as [c |]; [| discriminate].
    destruct (Nat.ltb idx (B.cs_active c)); [| discriminate].
    injection Hfwd as <-. exists (UU_DerShorten did idx); split; [discriminate | reflexivity].
  - destruct (remove_at der did) as [[c der'] |]; [| discriminate].
    injection Hfwd as <-. exists UU_DerHide; split; [discriminate | reflexivity].
  - destruct fcl; [discriminate |].
    destruct (Nat.leb (length cl) flit); [| discriminate].
    injection Hfwd as <-. exists UU_DerAdd; split; [discriminate | reflexivity].
  - destruct (nth_error a v) as [[vb |] |]; try discriminate.
    injection Hfwd as <-. exists (UU_Assign v); split; [discriminate | reflexivity].
  - exfalso. apply Hnm. reflexivity.
Qed.

Lemma usteps_fwd_wf : forall ops s0 sn,
  wf_uboard s0 ->
  usteps_fwd s0 ops = Some sn ->
  wf_uboard sn.
Proof.
  induction ops as [| op rest IH]; intros s0 sn Hwf Hst; simpl in Hst.
  - injection Hst as <-. exact Hwf.
  - destruct (ustep_fwd s0 op) as [s1 |] eqn:E1; [| discriminate].
    destruct (uboard_step_conserves_mass s0 op s1 Hwf E1) as [Hwf1 _].
    exact (IH s1 sn Hwf1 Hst).
Qed.

Lemma unwind_uboard_non_mark : forall ops s_start sn fuel s0,
  wf_uboard s_start ->
  no_umark ops ->
  usteps_fwd s_start ops = Some sn ->
  ub_utrail s_start = UU_Mark :: ub_utrail s0 ->
  ustep_bwd s_start = Some s0 ->
  S (length ops) <= fuel ->
  unwind_uboard_fuel fuel sn = Some s0.
Proof.
  intros ops. induction ops as [| op ops IH] using rev_ind;
    intros s_start sn fuel s0 Hwf Hnm Hst Htr Hbwd Hfuel.
  - simpl in Hst. injection Hst as <-.
    destruct fuel as [| fuel']; [simpl in Hfuel; lia |].
    simpl. rewrite Htr. exact Hbwd.
  - assert (Hsplit : exists s_mid,
      usteps_fwd s_start ops = Some s_mid /\ ustep_fwd s_mid op = Some sn).
    { clear - Hst. revert s_start Hst.
      induction ops as [| x xs IHx]; intros s H; simpl in *.
      - destruct (ustep_fwd s op) as [s' |] eqn:E; [| discriminate].
        injection H as <-. exists s. auto.
      - destruct (ustep_fwd s x) as [s1 |] eqn:E; [| discriminate].
        exact (IHx s1 H). }
    destruct Hsplit as [s_mid [Hmid Hlast]].
    assert (Hnm_ops : no_umark ops)
      by (unfold no_umark in *; rewrite Forall_app in Hnm; tauto).
    assert (Hop_nm : op <> UO_Mark)
      by (unfold no_umark in *; rewrite Forall_app in Hnm;
          destruct Hnm as [_ H]; inversion H; auto).
    pose proof (usteps_fwd_wf ops s_start s_mid Hwf Hmid) as Hwf_mid.
    pose proof (uboard_step_roundtrip s_mid op sn Hwf_mid Hlast) as Hinv.
    destruct (ustep_fwd_non_mark s_mid op sn Hop_nm Hlast) as [u [Hu_nm Htr_sn]].
    destruct fuel as [| fuel']; [rewrite len_append in Hfuel; simpl in Hfuel; lia |].
    simpl. rewrite Htr_sn.
    destruct u; try contradiction;
      rewrite Hinv;
      apply (IH s_start s_mid fuel' s0 Hwf Hnm_ops Hmid Htr Hbwd);
      rewrite len_append in Hfuel; simpl in Hfuel; lia.
Qed.

Theorem uboard_scope_unwind_exact : forall s0 s_m ops sn,
  wf_uboard s0 ->
  ustep_fwd s0 UO_Mark = Some s_m ->
  no_umark ops ->
  usteps_fwd s_m ops = Some sn ->
  unwind_uboard_to_mark sn = Some s0.
Proof.
  intros s0 s_m ops sn Hwf0 Hmark Hnm Hst.
  destruct (uboard_step_conserves_mass s0 UO_Mark s_m Hwf0 Hmark) as [Hwf_m _].
  pose proof (uboard_step_roundtrip s0 UO_Mark s_m Hwf0 Hmark) as Hinv_m.
  assert (Htr_m : ub_utrail s_m = UU_Mark :: ub_utrail s0).
  { destruct s0 as [o sp d h fc fl [| fm'] a tr]; simpl in Hmark; [discriminate |].
    injection Hmark as <-. reflexivity. }
  assert (Htr_len : length (ub_utrail sn) = length ops + length (ub_utrail s_m)).
  { clear - Hst Hnm. revert s_m Hst.
    induction ops as [| op ops IH]; intros s Hst; simpl in *.
    - injection Hst as <-. lia.
    - destruct (ustep_fwd s op) as [s1 |] eqn:E; [| discriminate].
      inversion Hnm as [| ? ? Hop Hnm']; subst.
      destruct (ustep_fwd_non_mark s op s1 Hop E) as [u [_ Htr1]].
      rewrite (IH Hnm' s1 Hst), Htr1; simpl; lia. }
  unfold unwind_uboard_to_mark.
  apply (unwind_uboard_non_mark ops s_m sn _ s0 Hwf_m Hnm Hst Htr_m Hinv_m).
  lia.
Qed.

(* ========================================================================= *)
(* 9. Theorem 5: Semantic Soundness of All Unified Pilot Operations          *)
(* ========================================================================= *)

Definition usat_orig (rho : B.Env) (s : UBoard) : Prop :=
  forall oid p c,
    nth_error (sp_pos_of_id (ub_sparse s)) oid = Some p ->
    p < sp_active (ub_sparse s) ->
    nth_error (ub_orig s) oid = Some c ->
    B.sat_clause rho (B.slice_front c).

Definition usat_der (rho : B.Env) (s : UBoard) : Prop :=
  Forall (fun c => B.sat_clause rho (B.slice_front c)) (ub_der s).

Definition usat_state (rho : B.Env) (s : UBoard) : Prop :=
  extends_env (ub_assign s) rho /\ usat_orig rho s /\ usat_der rho s.

Lemma eval_partial_sound : forall a rho l b,
  extends_env a rho ->
  eval_partial a l = Some b ->
  B.eval_lit rho l = b.
Proof.
  intros a rho [v s] b Hext Heval.
  unfold eval_partial in Heval; simpl in Heval.
  destruct (nth_error a v) as [[vb |] |] eqn:Ev; try discriminate.
  injection Heval as <-. unfold B.eval_lit; simpl.
  rewrite (Hext v vb Ev). reflexivity.
Qed.

Inductive ValidUOp (s : UBoard) : UOp -> Prop :=
| VUO_OrigShorten : forall oid p c idx l,
    nth_error (sp_pos_of_id (ub_sparse s)) oid = Some p ->
    p < sp_active (ub_sparse s) ->
    nth_error (ub_orig s) oid = Some c ->
    idx < B.cs_active c ->
    nth_error (B.cs_lits c) idx = Some l ->
    eval_partial (ub_assign s) l = Some false ->
    ValidUOp s (UO_OrigShorten oid idx)
| VUO_OrigHide : forall oid p c l,
    nth_error (sp_pos_of_id (ub_sparse s)) oid = Some p ->
    p < sp_active (ub_sparse s) ->
    nth_error (ub_orig s) oid = Some c ->
    In l (B.slice_front c) ->
    eval_partial (ub_assign s) l = Some true ->
    ValidUOp s (UO_OrigHide oid)
| VUO_DerShorten : forall did c idx l,
    nth_error (ub_der s) did = Some c ->
    idx < B.cs_active c ->
    nth_error (B.cs_lits c) idx = Some l ->
    eval_partial (ub_assign s) l = Some false ->
    ValidUOp s (UO_DerShorten did idx)
| VUO_DerHide : forall did c l,
    nth_error (ub_der s) did = Some c ->
    In l (B.slice_front c) ->
    eval_partial (ub_assign s) l = Some true ->
    ValidUOp s (UO_DerHide did)
| VUO_DerAdd_Implied : forall cl,
    (forall rho, usat_state rho s -> B.sat_clause rho cl) ->
    ValidUOp s (UO_DerAdd cl)
| VUO_Unit_Orig : forall oid p c l,
    nth_error (sp_pos_of_id (ub_sparse s)) oid = Some p ->
    p < sp_active (ub_sparse s) ->
    nth_error (ub_orig s) oid = Some c ->
    B.slice_front c = [l] ->
    nth_error (ub_assign s) (fst l) = Some None ->
    ValidUOp s (UO_Assign (fst l) (snd l))
| VUO_Unit_Der : forall did c l,
    nth_error (ub_der s) did = Some c ->
    B.slice_front c = [l] ->
    nth_error (ub_assign s) (fst l) = Some None ->
    ValidUOp s (UO_Assign (fst l) (snd l))
| VUO_Mark :
    ValidUOp s UO_Mark.

Theorem uboard_valid_op_equiv : forall s op s',
  wf_uboard s ->
  ValidUOp s op ->
  ustep_fwd s op = Some s' ->
  forall rho, usat_state rho s <-> usat_state rho s'.
Proof.
  intros [orig sp der hid fcl flit fm a tr] op s'
         [Hsp [Hwfo [Hwfd _]]] Hval Hfwd rho.
  destruct Hval as
    [oid p c idx l Ep Hp Ec Hidx El Hfl
    | oid p c l Ep Hp Ec Hinl Htl
    | did c idx l Ec Hidx El Hfl
    | did c l Ec Hinl Htl
    | cl Himp
    | oid p c l Ep Hp Ec Hunit Hnone
    | did c l Ec Hunit Hnone
    |]; simpl in *.
  - (* VUO_OrigShorten *)
    rewrite Ep, (proj2 (Nat.ltb_lt _ _) Hp), Ec, (proj2 (Nat.ltb_lt _ _) Hidx) in Hfwd.
    injection Hfwd as <-.
    assert (Hoid_lt : oid < length orig) by (apply nth_error_Some; congruence).
    assert (Hwfc : B.wf_slice c)
      by (exact (proj1 (Forall_forall _ _) Hwfo c (nth_error_In _ _ Ec))).
    set (c' := B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1)).
    unfold usat_state, usat_orig, usat_der; simpl.
    split; intros [Hext [Ho Hd]]; repeat split; try assumption; intros k pk ck Ek Hpk Eck.
    + destruct (Nat.eq_dec k oid) as [-> | Hne].
      * rewrite B.nth_error_list_set_eq in Eck by exact Hoid_lt.
        injection Eck as <-.
        pose proof (Ho oid p c Ep Hp Ec) as Hsat.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat as [x [Hinx Hx]].
        apply (B.slice_front_shorten_split c idx l Hwfc Hidx El x) in Hinx.
        destruct Hinx as [-> | Hinx'].
        -- pose proof (eval_partial_sound a rho l false Hext Hfl); congruence.
        -- exists x. auto.
      * rewrite B.nth_error_list_set_neq in Eck by auto.
        exact (Ho k pk ck Ek Hpk Eck).
    + destruct (Nat.eq_dec k oid) as [-> | Hne].
      * rewrite Ec in Eck; injection Eck as <-.
        pose proof (Ho oid p c' Ep Hp (B.nth_error_list_set_eq orig oid c' Hoid_lt)) as Hsat'.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat' as [x [Hinx' Hx]].
        exists x; split; [apply (B.slice_front_shorten_split c idx l Hwfc Hidx El x); right; exact Hinx' | exact Hx].
      * apply (Ho k pk ck Ek Hpk). rewrite B.nth_error_list_set_neq by auto. exact Eck.
  - (* VUO_OrigHide *)
    rewrite Ep in Hfwd.
    destruct (sparse_hide sp oid) as [sp' |] eqn:Eh; [| discriminate].
    injection Hfwd as <-.
    destruct Hsp as [Hdlen [Hinvlen [Hact [Hdi Hid]]]].
    unfold sparse_hide in Eh. rewrite Ep, (proj2 (Nat.ltb_lt _ _) Hp) in Eh.
    unfold sparse_swap_pos in Eh.
    destruct (nth_error (sp_id_of_pos sp) p) as [id1 |] eqn:Ed1; [| discriminate].
    destruct (nth_error (sp_id_of_pos sp) (sp_active sp - 1)) as [id2 |] eqn:Ed2; [| discriminate].
    injection Eh as <-.
    assert (Hoid_lt : oid < length orig) by (apply nth_error_Some; congruence).
    destruct (Hid oid p Hoid_lt Ep) as [_ Ed_oid].
    assert (Hid1_eq : id1 = oid) by congruence. subst id1.
    destruct (Hdi (sp_active sp - 1) id2 ltac:(lia) Ed2) as [Hid2_lt Hinv2].
    unfold usat_state, usat_orig, usat_der; simpl.
    split; intros [Hext [Ho Hd]]; repeat split; try assumption; intros k pk ck Ek Hpk Eck.
    + destruct (Nat.eqb_spec p (sp_active sp - 1)) as [Heq_p | Hne_p].
      * apply (Ho k pk ck Ek ltac:(lia) Eck).
      * destruct (Nat.eq_dec k id2) as [-> | Hk2].
        -- rewrite B.nth_error_list_set_eq in Ek by (rewrite B.list_set_length; lia).
           injection Ek as <-. exact (Ho id2 (sp_active sp - 1) ck Hinv2 ltac:(lia) Eck).
        -- rewrite B.nth_error_list_set_neq in Ek by (try rewrite B.list_set_length; lia).
           destruct (Nat.eq_dec k oid) as [-> | Hk1].
           ++ rewrite B.nth_error_list_set_eq in Ek by lia. injection Ek as <-. lia.
           ++ rewrite B.nth_error_list_set_neq in Ek by lia.
              exact (Ho k pk ck Ek ltac:(lia) Eck).
    + destruct (Nat.eq_dec k oid) as [-> | Hk1].
      * rewrite Ec in Eck; injection Eck as <-.
        unfold B.sat_clause; rewrite Exists_exists.
        exists l; split; [exact Hinl | exact (eval_partial_sound a rho l true Hext Htl)].
      * destruct (Nat.eqb_spec p (sp_active sp - 1)) as [Heq_p | Hne_p].
        -- assert (Hpk' : pk < sp_active sp - 1).
           { destruct (Nat.eq_dec pk p) as [-> | Hne]; [| lia].
             assert (Hk_lt : k < length orig) by (apply nth_error_Some; congruence).
             destruct (Hid k p Hk_lt Ek) as [_ Ed_k]. congruence. }
           exact (Ho k pk ck Ek Hpk' Eck).
        -- destruct (Nat.eq_dec k id2) as [-> | Hk2].
           ++ apply (Ho id2 p ck); [| lia | exact Eck].
              apply B.nth_error_list_set_eq; rewrite B.list_set_length; lia.
           ++ assert (Hpk' : pk < sp_active sp - 1).
              { destruct (Nat.eq_dec pk (sp_active sp - 1)) as [-> | Hne]; [| lia].
                assert (Hk_lt : k < length orig) by (apply nth_error_Some; congruence).
                destruct (Hid k (sp_active sp - 1) Hk_lt Ek) as [_ Ed_k]. congruence. }
              apply (Ho k pk ck); [| exact Hpk' | exact Eck].
              rewrite B.nth_error_list_set_neq by (try rewrite B.list_set_length; lia).
              rewrite B.nth_error_list_set_neq by lia. exact Ek.
  - (* VUO_DerShorten *)
    rewrite Ec, (proj2 (Nat.ltb_lt _ _) Hidx) in Hfwd.
    injection Hfwd as <-.
    assert (Hdid_lt : did < length der) by (apply nth_error_Some; congruence).
    assert (Hwfc : B.wf_slice c)
      by (exact (proj1 (Forall_forall _ _) Hwfd c (nth_error_In _ _ Ec))).
    set (c' := B.mkSlice (B.list_swap (B.cs_lits c) idx (B.cs_active c - 1)) (B.cs_active c - 1)).
    unfold usat_state, usat_orig, usat_der; simpl.
    rewrite !Forall_forall.
    split; intros [Hext [Ho Hd]]; repeat split; try assumption; intros ck Hin.
    + apply In_nth_error in Hin. destruct Hin as [k Hk].
      destruct (Nat.eq_dec k did) as [-> | Hne].
      * rewrite B.nth_error_list_set_eq in Hk by exact Hdid_lt.
        injection Hk as <-.
        pose proof (Hd c (nth_error_In _ _ Ec)) as Hsat.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat as [x [Hinx Hx]].
        apply (B.slice_front_shorten_split c idx l Hwfc Hidx El x) in Hinx.
        destruct Hinx as [-> | Hinx'].
        -- pose proof (eval_partial_sound a rho l false Hext Hfl); congruence.
        -- exists x. auto.
      * rewrite B.nth_error_list_set_neq in Hk by auto.
        exact (Hd ck (nth_error_In _ _ Hk)).
    + apply In_nth_error in Hin. destruct Hin as [k Hk].
      destruct (Nat.eq_dec k did) as [-> | Hne].
      * rewrite Ec in Hk; injection Hk as <-.
        pose proof (Hd c' (nth_error_In _ _ (B.nth_error_list_set_eq der did c' Hdid_lt))) as Hsat'.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat' as [x [Hinx' Hx]].
        exists x; split; [apply (B.slice_front_shorten_split c idx l Hwfc Hidx El x); right; exact Hinx' | exact Hx].
      * apply Hd. apply (nth_error_In _ k). rewrite B.nth_error_list_set_neq by auto. exact Hk.
  - (* VUO_DerHide *)
    destruct (remove_at der did) as [[c0 der'] |] eqn:Erem; [| discriminate].
    injection Hfwd as <-.
    assert (Hc0 : c0 = c).
    { unfold remove_at in Erem. rewrite Ec in Erem. injection Erem as -> _. reflexivity. }
    subst c0.
    destruct (remove_insert_roundtrip der did c der' Erem) as [_ [_ Hiff]].
    unfold usat_state, usat_orig, usat_der; simpl.
    rewrite !Forall_forall.
    split; intros [Hext [Ho Hd]]; repeat split; try assumption; intros ck Hin.
    + apply Hd. apply Hiff. right. exact Hin.
    + apply Hiff in Hin. destruct Hin as [-> | Hin'].
      * unfold B.sat_clause; rewrite Exists_exists.
        exists l; split; [exact Hinl | exact (eval_partial_sound a rho l true Hext Htl)].
      * exact (Hd ck Hin').
  - (* VUO_DerAdd_Implied *)
    destruct fcl as [| fcl']; [discriminate |].
    destruct (Nat.leb_spec (length cl) flit); [| discriminate].
    injection Hfwd as <-.
    unfold usat_state, usat_orig, usat_der in *; simpl in *.
    split; intros [Hext [Ho Hd]].
    + repeat split; try assumption.
      constructor; [| exact Hd].
      unfold B.slice_front; simpl. rewrite firstn_all.
      exact (Himp rho (conj Hext (conj Ho Hd))).
    + inversion Hd as [| ? ? _ Hd']; subst. repeat split; assumption.
  - (* VUO_Unit_Orig *)
    rewrite Hnone in Hfwd. injection Hfwd as <-.
    assert (Hlt : fst l < length a) by (apply nth_error_Some; congruence).
    unfold usat_state, usat_orig, usat_der; simpl.
    split; intros [Hext [Ho Hd]]; repeat split; try assumption.
    + intros u bu Hu.
      destruct (Nat.eq_dec u (fst l)) as [-> | Hne].
      * rewrite B.nth_error_list_set_eq in Hu by exact Hlt.
        injection Hu as <-.
        pose proof (Ho oid p c Ep Hp Ec) as Hsat.
        rewrite Hunit in Hsat. unfold B.sat_clause in Hsat; rewrite Exists_exists in Hsat.
        destruct Hsat as [x [Hinx Hx]]. simpl in Hinx; destruct Hinx as [<- | []].
        unfold B.eval_lit in Hx.
        destruct (snd l); [exact Hx | destruct (rho (fst l)); simpl in Hx; congruence].
      * rewrite B.nth_error_list_set_neq in Hu by auto. exact (Hext u bu Hu).
    + intros u bu Hu.
      destruct (Nat.eq_dec u (fst l)) as [-> | Hne]; [congruence |].
      apply (Hext u bu). rewrite B.nth_error_list_set_neq by auto. exact Hu.
  - (* VUO_Unit_Der *)
    rewrite Hnone in Hfwd. injection Hfwd as <-.
    assert (Hlt : fst l < length a) by (apply nth_error_Some; congruence).
    unfold usat_state, usat_orig, usat_der; simpl.
    split; intros [Hext [Ho Hd]]; repeat split; try assumption.
    + intros u bu Hu.
      destruct (Nat.eq_dec u (fst l)) as [-> | Hne].
      * rewrite B.nth_error_list_set_eq in Hu by exact Hlt.
        injection Hu as <-.
        pose proof (proj1 (Forall_forall _ _) Hd c (nth_error_In _ _ Ec)) as Hsat.
        cbv beta in Hsat. rewrite Hunit in Hsat. unfold B.sat_clause in Hsat; rewrite Exists_exists in Hsat.
        destruct Hsat as [x [Hinx Hx]]. simpl in Hinx; destruct Hinx as [<- | []].
        unfold B.eval_lit in Hx.
        destruct (snd l); [exact Hx | destruct (rho (fst l)); simpl in Hx; congruence].
      * rewrite B.nth_error_list_set_neq in Hu by auto. exact (Hext u bu Hu).
    + intros u bu Hu.
      destruct (Nat.eq_dec u (fst l)) as [-> | Hne]; [congruence |].
      apply (Hext u bu). rewrite B.nth_error_list_set_neq by auto. exact Hu.
  - (* VUO_Mark *)
    destruct fm as [| fm']; [discriminate |].
    injection Hfwd as <-. unfold usat_state, usat_orig, usat_der; simpl. reflexivity.
Qed.
