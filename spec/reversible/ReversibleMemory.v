(* ========================================================================= *)
(* ReversibleMemory.v — Generation-Stamped First-Touch Undo Memory           *)
(*                                                                           *)
(* Companion to `TwoSidedBlackboard.v` (Phase 3.2):                          *)
(*   Models fixed-slot Pilot memory (`path.*`, `search.*`, `scratch`,        *)
(*   `table`) with O(1) transaction entry (`begin_tx`), generation-stamped   *)
(*   first-touch logging (`write_slot`), exact nested rollback               *)
(*   (`rollback_tx`), and atomic top-level commit (`commit_top_tx` for       *)
(*   Pilot return hooks).                                                    *)
(*                                                                           *)
(* Core Theorems (0 Axioms, 0 Admitted):                                     *)
(*   1. First-Touch Bound:    Inside any transaction, `length entries <= N`  *)
(*      (at most one undo entry per distinct slot), regardless of how many   *)
(*      times a loop overwrites the same slots.                              *)
(*   2. Exact Rollback:       `rollback_tx` restores the exact pre-tx state  *)
(*      (values, generation stamps, stack, free tokens) with Leibniz `=`,    *)
(*      supporting arbitrary transaction nesting (`probe` inside `branch`).  *)
(*   3. Token Conservation:   `mem_mass m := total_undo_entries + frames +   *)
(*      free_tokens` is conserved across `begin_tx`, `write_slot`,           *)
(*      `rollback_tx`, and `commit_top_tx`, and slot array length is fixed.  *)
(*   4. Hook Atomic Commit:   `commit_top_tx` preserves all written values,  *)
(*      reclaims 100% of transaction tokens, and leaves `wf_mem` intact for  *)
(*      subsequent transactions without clearing the stamp array.            *)
(* ========================================================================= *)

Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.micromega.Lia.

Import ListNotations.
Require Import ListLengths.

(* ========================================================================= *)
(* 1. Fixed-Buffer Helpers (`list_set` + extensionality, Coq 8.16/8.20 safe) *)
(* ========================================================================= *)

Definition list_set {A : Type} (xs : list A) (i : nat) (v : A) : list A :=
  firstn i xs ++ [v] ++ skipn (S i) xs.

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

(* ========================================================================= *)
(* 2. Generation-Stamped Memory State & Operations                           *)
(* ========================================================================= *)

Section GenMemory.
Variable V : Type.

Record Slot := mkSlot {
  sl_val   : V;
  sl_stamp : nat;
}.

Record UndoEntry := mkUndo {
  ue_slot       : nat;
  ue_old_val    : V;
  ue_prev_stamp : nat;
}.

Record Frame := mkFrame {
  fr_gen     : nat;             (* active generation id of this tx *)
  fr_prev    : nat;             (* ms_gen before begin_tx (for exact rollback) *)
  fr_entries : list UndoEntry;  (* LIFO first-touch undo log *)
}.

Record MemState := mkMem {
  ms_slots : list Slot;         (* fixed-size slot array of length N *)
  ms_gen   : nat;               (* current highest generation id *)
  ms_stack : list Frame;        (* active nested transactions, innermost first *)
  ms_free  : nat;               (* explicit token pool *)
}.

Definition init_mem (vals : list V) (free_tokens : nat) : MemState :=
  mkMem (map (fun v => mkSlot v 0) vals) 0 [] free_tokens.

Definition read_slot (m : MemState) (i : nat) : option V :=
  option_map sl_val (nth_error (ms_slots m) i).

(* Total tokens currently held in undo entries + frame headers + free pool. *)
Fixpoint stack_tokens (st : list Frame) : nat :=
  match st with
  | [] => 0
  | fr :: rest => 1 + length (fr_entries fr) + stack_tokens rest
  end.

Definition mem_mass (m : MemState) : nat :=
  stack_tokens (ms_stack m) + ms_free m.

(* Well-formedness: every slot's stamp is <= ms_gen. *)
Definition wf_mem (m : MemState) : Prop :=
  Forall (fun sl => sl_stamp sl <= ms_gen m) (ms_slots m).

(* Begin a nested transaction in O(1) without clearing the stamp array. *)
Definition begin_tx (m : MemState) : option MemState :=
  match ms_free m with
  | 0 => None
  | S free' =>
      let g' := S (ms_gen m) in
      Some (mkMem
        (ms_slots m)
        g'
        (mkFrame g' (ms_gen m) [] :: ms_stack m)
        free')
  end.

(* Write `v` to slot `i`.                                                    *)
(* - Outside any transaction (`ms_stack = []`): direct in-place write.       *)
(* - Inside a transaction `(g, entries)`:                                    *)
(*     * If `sl_stamp = g`: already logged in this tx -> 0 tokens, no log!   *)
(*     * If `sl_stamp < g`: first touch -> debit 1 token, log old value &    *)
(*       old stamp, update slot stamp to `g`.                                *)
Definition write_slot (m : MemState) (i : nat) (v : V) : option MemState :=
  match nth_error (ms_slots m) i with
  | None => None
  | Some sl =>
      match ms_stack m with
      | [] =>
          Some (mkMem
            (list_set (ms_slots m) i (mkSlot v (sl_stamp sl)))
            (ms_gen m)
            []
            (ms_free m))
      | fr :: rest =>
          let g := fr_gen fr in
          if Nat.eqb (sl_stamp sl) g then
            (* Repeat write in same transaction: zero undo log growth! *)
            Some (mkMem
              (list_set (ms_slots m) i (mkSlot v g))
              (ms_gen m)
              (fr :: rest)
              (ms_free m))
          else
            (* First touch in this transaction: debit 1 token & log. *)
            match ms_free m with
            | 0 => None
            | S free' =>
                let entry := mkUndo i (sl_val sl) (sl_stamp sl) in
                let fr' := mkFrame g (fr_prev fr) (entry :: fr_entries fr) in
                Some (mkMem
                  (list_set (ms_slots m) i (mkSlot v g))
                  (ms_gen m)
                  (fr' :: rest)
                  free')
            end
      end
  end.

Fixpoint apply_undo (slots : list Slot) (es : list UndoEntry) : list Slot :=
  match es with
  | [] => slots
  | e :: rest =>
      let slots' := list_set slots (ue_slot e) (mkSlot (ue_old_val e) (ue_prev_stamp e)) in
      apply_undo slots' rest
  end.

(* Roll back the innermost transaction, restoring values, stamps, gen, and tokens. *)
Definition rollback_tx (m : MemState) : option MemState :=
  match ms_stack m with
  | [] => None
  | fr :: rest =>
      Some (mkMem
        (apply_undo (ms_slots m) (fr_entries fr))
        (fr_prev fr)
        rest
        (ms_free m + 1 + length (fr_entries fr)))
  end.

(* Commit a top-level atomic transaction (e.g., a Pilot return hook):        *)
(* keeps all written values and current `ms_gen` (so future txs use a fresh  *)
(* generation without clearing stamps), and returns 100% of tx tokens.       *)
Definition commit_top_tx (m : MemState) : option MemState :=
  match ms_stack m with
  | [fr] =>
      Some (mkMem
        (ms_slots m)
        (ms_gen m)
        []
        (ms_free m + 1 + length (fr_entries fr)))
  | _ => None
  end.

Fixpoint exec_writes (m : MemState) (ws : list (nat * V)) : option MemState :=
  match ws with
  | [] => Some m
  | (i, v) :: rest =>
      match write_slot m i v with
      | Some m' => exec_writes m' rest
      | None => None
      end
  end.

(* ========================================================================= *)
(* 3. Core Invariant: Transaction Snapshot Relation (`tx_rel m0 m es`)       *)
(* ========================================================================= *)

(* `tx_rel m0 m es` states that `m` is a valid mid-transaction state inside  *)
(* a transaction started from `m0` (which may itself have outer transactions *)
(* already on `ms_stack m0`), with current LIFO undo log `es`.               *)
Record tx_rel (m0 m : MemState) (es : list UndoEntry) : Prop := mkTxRel {
  tr_len     : length (ms_slots m) = length (ms_slots m0);
  tr_gen     : ms_gen m = S (ms_gen m0);
  tr_stack   : ms_stack m = mkFrame (S (ms_gen m0)) (ms_gen m0) es :: ms_stack m0;
  tr_free    : ms_free m + 1 + length es = ms_free m0;
  tr_nodup   : NoDup (map ue_slot es);
  tr_bounds  : Forall (fun e => ue_slot e < length (ms_slots m0)) es;
  tr_stamps  : forall i sl,
                 nth_error (ms_slots m) i = Some sl ->
                 sl_stamp sl <= S (ms_gen m0) /\
                 (sl_stamp sl = S (ms_gen m0) <-> In i (map ue_slot es));
  tr_logged  : Forall (fun e =>
                 nth_error (ms_slots m0) (ue_slot e) =
                   Some (mkSlot (ue_old_val e) (ue_prev_stamp e))) es;
  tr_untouched : forall i,
                 ~ In i (map ue_slot es) ->
                 nth_error (ms_slots m) i = nth_error (ms_slots m0) i;
}.

Lemma init_mem_wf : forall vals free_tokens,
  wf_mem (init_mem vals free_tokens).
Proof.
  intros vals free_tokens. unfold wf_mem, init_mem; simpl.
  rewrite Forall_forall. intros sl Hin.
  apply in_map_iff in Hin. destruct Hin as [v [<- _]]. simpl. lia.
Qed.

Lemma begin_tx_rel : forall m0 m1,
  wf_mem m0 ->
  begin_tx m0 = Some m1 ->
  tx_rel m0 m1 [] /\ wf_mem m1 /\ mem_mass m1 = mem_mass m0.
Proof.
  intros [slots g st fr] m1 Hwf Hbeg.
  unfold wf_mem in Hwf; simpl in Hwf.
  unfold begin_tx in Hbeg; simpl in Hbeg.
  destruct fr as [| fr']; [discriminate |].
  injection Hbeg as <-.
  assert (Hrel : tx_rel (mkMem slots g st (S fr'))
                        (mkMem slots (S g) (mkFrame (S g) g [] :: st) fr') []).
  { apply mkTxRel; simpl; try reflexivity.
    - lia.
    - constructor.
    - constructor.
    - intros i sl Hsl.
      pose proof (proj1 (Forall_forall _ _) Hwf sl (nth_error_In _ _ Hsl)) as Hle; simpl in Hle.
      simpl. split; [lia | split; [intro; lia | contradiction]].
    - constructor. }
  split; [exact Hrel | split].
  - unfold wf_mem; simpl. rewrite Forall_forall. intros sl Hin.
    pose proof (proj1 (Forall_forall _ _) Hwf sl Hin) as Hle; simpl in Hle.
    lia.
  - unfold mem_mass; simpl. lia.
Qed.

(* ========================================================================= *)
(* 4. Preservation Under Writes (First-Touch & Repeat-Write Cases)           *)
(* ========================================================================= *)

Lemma write_slot_preserves_tx_rel : forall m0 m es i v m',
  tx_rel m0 m es ->
  write_slot m i v = Some m' ->
  (exists es', tx_rel m0 m' es') /\ wf_mem m' /\ mem_mass m' = mem_mass m.
Proof.
  intros m0 m es i v m' Hrel Hw.
  destruct Hrel as [Hlen Hgen Hstack Hfree Hnodup Hbounds Hstamps Hlogged Huntouched].
  unfold write_slot in Hw.
  destruct (nth_error (ms_slots m) i) as [sl |] eqn:Esl; [| discriminate].
  assert (Hi_m : i < length (ms_slots m)) by (apply nth_error_Some; congruence).
  assert (Hi_0 : i < length (ms_slots m0)) by lia.
  rewrite Hstack in Hw. simpl in Hw.
  pose proof (Hstamps i sl Esl) as [Hsl_le Hsl_in].
  destruct (Nat.eqb_spec (sl_stamp sl) (S (ms_gen m0))) as [Hrepeat | Hfirst].
  - (* Case 1: Repeat write in the same transaction — zero undo growth! *)
    injection Hw as <-.
    assert (Hin_i : In i (map ue_slot es)) by (apply Hsl_in; exact Hrepeat).
    assert (Hrel' : tx_rel m0 (mkMem (list_set (ms_slots m) i (mkSlot v (S (ms_gen m0))))
                                     (ms_gen m)
                                     (mkFrame (S (ms_gen m0)) (ms_gen m0) es :: ms_stack m0)
                                     (ms_free m)) es).
    { apply mkTxRel; try assumption; try reflexivity.
      - simpl. rewrite list_set_length by exact Hi_m. exact Hlen.
      - simpl. intros k slk Hk.
        destruct (Nat.eq_dec k i) as [-> | Hkne].
        + rewrite nth_error_list_set_eq in Hk by exact Hi_m.
          injection Hk as <-. simpl. split; [lia | split; auto].
        + rewrite nth_error_list_set_neq in Hk by assumption.
          exact (Hstamps k slk Hk).
      - simpl. intros k Hnotin.
        assert (Hkne : k <> i) by (intro Heq; subst; contradiction).
        rewrite nth_error_list_set_neq by assumption.
        apply Huntouched; exact Hnotin. }
    split; [exists es; exact Hrel' | split].
    + unfold wf_mem; simpl. rewrite Forall_forall. intros slx Hinx.
      apply In_nth_error in Hinx. destruct Hinx as [k Hk].
      pose proof (tr_stamps _ _ _ Hrel' k slx Hk) as [Hle _]. lia.
    + unfold mem_mass; simpl. rewrite Hstack; simpl. reflexivity.
  - (* Case 2: First touch in this transaction — debit 1 token & log once. *)
    destruct (ms_free m) as [| fr'] eqn:Efr; [discriminate |].
    injection Hw as <-.
    assert (Hnotin_i : ~ In i (map ue_slot es))
      by (intro Hin; apply Hfirst; apply Hsl_in; exact Hin).
    set (e := mkUndo i (sl_val sl) (sl_stamp sl)).
    assert (Hrel' : tx_rel m0 (mkMem (list_set (ms_slots m) i (mkSlot v (S (ms_gen m0))))
                                     (ms_gen m)
                                     (mkFrame (S (ms_gen m0)) (ms_gen m0) (e :: es) :: ms_stack m0)
                                     fr') (e :: es)).
    { apply mkTxRel; try assumption; try reflexivity.
      - simpl. rewrite list_set_length by exact Hi_m. exact Hlen.
      - simpl. lia.
      - simpl. constructor; [exact Hnotin_i | exact Hnodup].
      - constructor; [simpl; exact Hi_0 | exact Hbounds].
      - simpl. intros k slk Hk.
        destruct (Nat.eq_dec k i) as [-> | Hkne].
        + rewrite nth_error_list_set_eq in Hk by exact Hi_m.
          injection Hk as <-. simpl. split; [lia | split; auto].
        + rewrite nth_error_list_set_neq in Hk by assumption.
          destruct (Hstamps k slk Hk) as [Hle Hiff].
          split; [exact Hle |].
          rewrite Hiff. split; [right; assumption | intros [Heq | Hin]; [congruence | exact Hin]].
      - constructor; [| exact Hlogged].
        simpl. rewrite <- (Huntouched i Hnotin_i), Esl.
        destruct sl; reflexivity.
      - simpl. intros k Hnk.
        assert (Hkne : k <> i) by (intro Heq; apply Hnk; left; congruence).
        assert (Hnk' : ~ In k (map ue_slot es)) by (intro Hin; apply Hnk; right; exact Hin).
        rewrite nth_error_list_set_neq by assumption.
        apply Huntouched; exact Hnk'. }
    split; [exists (e :: es); exact Hrel' | split].
    + unfold wf_mem; simpl. rewrite Forall_forall. intros slx Hinx.
      apply In_nth_error in Hinx. destruct Hinx as [k Hk].
      pose proof (tr_stamps _ _ _ Hrel' k slx Hk) as [Hle _]. lia.
    + unfold mem_mass; simpl. rewrite Hstack, Efr; simpl. lia.
Qed.

Lemma exec_writes_preserves_tx_rel : forall ws m0 m es m',
  tx_rel m0 m es ->
  exec_writes m ws = Some m' ->
  (exists es', tx_rel m0 m' es') /\ wf_mem m' /\ mem_mass m' = mem_mass m.
Proof.
  induction ws as [| [i v] rest IH]; intros m0 m es m' Hrel Hexec; simpl in Hexec.
  - injection Hexec as <-.
    split; [exists es; exact Hrel | split; [| reflexivity]].
    + unfold wf_mem. rewrite Forall_forall. intros sl Hin.
      apply In_nth_error in Hin. destruct Hin as [k Hk].
      pose proof (tr_stamps _ _ _ Hrel k sl Hk) as [Hle _].
      rewrite (tr_gen _ _ _ Hrel). exact Hle.
  - destruct (write_slot m i v) as [m1 |] eqn:Ew; [| discriminate].
    destruct (write_slot_preserves_tx_rel m0 m es i v m1 Hrel Ew) as [[es1 Hrel1] [_ Hmass1]].
    destruct (IH m0 m1 es1 m' Hrel1 Hexec) as [[es' Hrel'] [Hwf' Hmass']].
    split; [exists es'; exact Hrel' | split; [exact Hwf' | lia]].
Qed.

(* ========================================================================= *)
(* 5. Theorem 1: Strict First-Touch Space Bound (`length entries <= N`)      *)
(* ========================================================================= *)

Theorem tx_first_touch_bound : forall m0 m es,
  tx_rel m0 m es ->
  length es <= length (ms_slots m0).
Proof.
  intros m0 m es Hrel.
  rewrite <- (len_map ue_slot).
  rewrite <- (len_seq (length (ms_slots m0)) 0).
  apply NoDup_incl_length.
  - exact (tr_nodup _ _ _ Hrel).
  - intros k Hin.
    apply in_seq.
    apply in_map_iff in Hin. destruct Hin as [e [<- Hine]].
    pose proof (Forall_forall (fun e => ue_slot e < length (ms_slots m0)) es) as [Hf _].
    specialize (Hf (tr_bounds _ _ _ Hrel) e Hine). lia.
Qed.

Corollary active_tx_undo_bounded_by_slots : forall m0 m es fr rest,
  tx_rel m0 m es ->
  ms_stack m = fr :: rest ->
  length (fr_entries fr) <= length (ms_slots m0).
Proof.
  intros m0 m es fr rest Hrel Hst.
  pose proof (tx_first_touch_bound m0 m es Hrel) as Hbd.
  rewrite (tr_stack _ _ _ Hrel) in Hst.
  injection Hst as <- _. simpl. exact Hbd.
Qed.

(* ========================================================================= *)
(* 6. Theorem 2: Exact Bit-for-Bit Rollback (Supports Arbitrary Nesting)     *)
(* ========================================================================= *)

Lemma apply_undo_length : forall es slots,
  Forall (fun e => ue_slot e < length slots) es ->
  length (apply_undo slots es) = length slots.
Proof.
  induction es as [| e rest IH]; intros slots Hbd; simpl; [reflexivity |].
  inversion Hbd as [| ? ? He Hrest]; subst.
  rewrite IH.
  - apply list_set_length; exact He.
  - rewrite Forall_forall in *. intros x Hx.
    rewrite list_set_length by exact He. exact (Hrest x Hx).
Qed.

Lemma apply_undo_nth_error_notin : forall es slots k,
  Forall (fun e => ue_slot e < length slots) es ->
  ~ In k (map ue_slot es) ->
  nth_error (apply_undo slots es) k = nth_error slots k.
Proof.
  induction es as [| e rest IH]; intros slots k Hbd Hnotin; simpl in *; [reflexivity |].
  inversion Hbd as [| ? ? He Hrest]; subst.
  assert (Hkne : k <> ue_slot e) by (intro; apply Hnotin; left; congruence).
  assert (Hnr : ~ In k (map ue_slot rest)) by (intro; apply Hnotin; right; exact H).
  rewrite IH.
  - apply nth_error_list_set_neq; assumption.
  - rewrite Forall_forall in *. intros x Hx.
    rewrite list_set_length by exact He. exact (Hrest x Hx).
  - exact Hnr.
Qed.

Lemma apply_undo_nth_error_in : forall es slots e,
  NoDup (map ue_slot es) ->
  Forall (fun x => ue_slot x < length slots) es ->
  In e es ->
  nth_error (apply_undo slots es) (ue_slot e) =
    Some (mkSlot (ue_old_val e) (ue_prev_stamp e)).
Proof.
  induction es as [| e0 rest IH]; intros slots e Hnd Hbd Hin; simpl in *; [contradiction |].
  inversion Hnd as [| ? ? Hnot0 Hnd_r]; subst.
  inversion Hbd as [| ? ? He0 Hbd_r]; subst.
  destruct Hin as [-> | Hin_r].
  - rewrite apply_undo_nth_error_notin.
    + apply nth_error_list_set_eq; exact He0.
    + rewrite Forall_forall in *. intros x Hx.
      rewrite list_set_length by exact He0. exact (Hbd_r x Hx).
    + exact Hnot0.
  - apply IH; auto.
    rewrite Forall_forall in *. intros x Hx.
    rewrite list_set_length by exact He0. exact (Hbd_r x Hx).
Qed.

Theorem rollback_tx_exact : forall m0 m es,
  tx_rel m0 m es ->
  rollback_tx m = Some m0 /\ mem_mass m = mem_mass m0.
Proof.
  intros m0 m es Hrel.
  destruct Hrel as [Hlen Hgen Hstack Hfree Hnodup Hbounds Hstamps Hlogged Huntouched].
  split.
  - unfold rollback_tx. rewrite Hstack. simpl.
    destruct m0 as [slots0 g0 st0 fr0]; simpl in *.
    f_equal. f_equal.
    + apply list_eq_nth_error. intro k.
      assert (Hbd_m : Forall (fun e => ue_slot e < length (ms_slots m)) es)
        by (rewrite Hlen; exact Hbounds).
      destruct (in_dec Nat.eq_dec k (map ue_slot es)) as [Hin | Hnotin].
      * apply in_map_iff in Hin. destruct Hin as [e [<- Hine]].
        rewrite apply_undo_nth_error_in by assumption.
        symmetry. exact (proj1 (Forall_forall _ _) Hlogged e Hine).
      * rewrite apply_undo_nth_error_notin by assumption.
        apply Huntouched; exact Hnotin.
    + exact Hfree.
  - unfold mem_mass. rewrite Hstack. simpl. lia.
Qed.

(* End-to-end transaction theorem: begin + arbitrary writes + rollback = exact `m0`, *)
(* with undo log length <= N and zero net token loss!                                *)
Theorem tx_writes_rollback_exact : forall m0 m_tx ws m_end,
  wf_mem m0 ->
  begin_tx m0 = Some m_tx ->
  exec_writes m_tx ws = Some m_end ->
  rollback_tx m_end = Some m0 /\
  mem_mass m_end = mem_mass m0 /\
  length (ms_slots m_end) = length (ms_slots m0) /\
  (forall fr rest, ms_stack m_end = fr :: rest ->
     length (fr_entries fr) <= length (ms_slots m0)).
Proof.
  intros m0 m_tx ws m_end Hwf0 Hbeg Hexec.
  destruct (begin_tx_rel m0 m_tx Hwf0 Hbeg) as [Hrel_tx [_ Hmass_tx]].
  destruct (exec_writes_preserves_tx_rel ws m0 m_tx [] m_end Hrel_tx Hexec)
    as [[es_end Hrel_end] [_ Hmass_end]].
  destruct (rollback_tx_exact m0 m_end es_end Hrel_end) as [Hrb _].
  repeat split.
  - exact Hrb.
  - lia.
  - exact (tr_len _ _ _ Hrel_end).
  - intros fr rest Hst. eapply active_tx_undo_bounded_by_slots; eassumption.
Qed.

(* ========================================================================= *)
(* 7. Theorem 3: Atomic Top-Level Commit (Pilot Return Hooks)                *)
(* ========================================================================= *)

Theorem commit_top_tx_sound : forall m0 m_tx ws m_end m_comm,
  wf_mem m0 ->
  ms_stack m0 = [] ->
  begin_tx m0 = Some m_tx ->
  exec_writes m_tx ws = Some m_end ->
  commit_top_tx m_end = Some m_comm ->
  wf_mem m_comm /\
  ms_stack m_comm = [] /\
  ms_free m_comm = ms_free m0 /\
  mem_mass m_comm = mem_mass m0 /\
  length (ms_slots m_comm) = length (ms_slots m0) /\
  (forall i, read_slot m_comm i = read_slot m_end i).
Proof.
  intros m0 m_tx ws m_end m_comm Hwf0 Hst0 Hbeg Hexec Hcomm.
  destruct (begin_tx_rel m0 m_tx Hwf0 Hbeg) as [Hrel_tx [_ Hmass_tx]].
  destruct (exec_writes_preserves_tx_rel ws m0 m_tx [] m_end Hrel_tx Hexec)
    as [[es_end Hrel_end] [Hwf_end Hmass_end]].
  unfold commit_top_tx in Hcomm.
  rewrite (tr_stack _ _ _ Hrel_end), Hst0 in Hcomm.
  injection Hcomm as <-.
  repeat split; simpl; try reflexivity.
  - exact Hwf_end.
  - rewrite (tr_free _ _ _ Hrel_end). reflexivity.
  - unfold mem_mass; simpl. rewrite Hst0; simpl.
    rewrite (tr_free _ _ _ Hrel_end). reflexivity.
  - exact (tr_len _ _ _ Hrel_end).
Qed.

End GenMemory.
