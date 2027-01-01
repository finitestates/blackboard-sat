(******************************************************************************)
(* ReversiblePilot.v                                                          *)
(*                                                                            *)
(* Formal verification for exp/v51 "Reversible Pilot" (Core Subset):          *)
(*   1. Indexed Derived-Clause Arena (DerArena):                              *)
(*        - Permanent derived clause IDs + fixed-capacity SparseSet           *)
(*          (O(1) hide/unhide without Vec::remove / Vec::insert(0) shifting). *)
(*        - Append-only LIFO reversible occurrence log (models intrusive      *)
(*          per-literal linked buckets with O(1) push on DerAdd and O(1)      *)
(*          pop on DerAdd undo, invariant under DerHide and DerShorten).      *)
(*        - Exact forward/backward roundtrip, occurrence completeness, and    *)
(*          derived clause/literal/occurrence mass conservation.              *)
(*   2. Coupled Reversible Pilot State (RPilotWorld):                         *)
(*        - Unifies UBoard (UnifiedReversibleBoard.v) + generation-stamped    *)
(*          MemState (ReversibleMemory.v) under a single transaction          *)
(*          boundary for Node, Probe, and Hook modes.                         *)
(*        - Proves exact probe isolation (board + memory bit-for-bit          *)
(*          restored), hook commit board-invariance + abort rollback, and     *)
(*          OR-branch sibling isolation (board restored, hook memory kept).   *)
(*   3. Soundness of Reversible Pilot Core Reducers & Partitions on UBoard:   *)
(*        - Zero-copy failed-literal probing (fl-local cands): probe          *)
(*          contradiction under l => unwind + assume(~l) is pointwise         *)
(*          semantically equivalent.                                          *)
(*        - RUP clause addition & deletion, zero-helper-var symmetry          *)
(*          breaking (sym-break mode=compact, equisatisfiability), and        *)
(*          exhaustive OR-partitions (split, choicesplit, cubesplit,          *)
(*          clausesplit).                                                     *)
(*                                                                            *)
(* Zero Axioms. Zero Admitted. Coq 8.16.1 and 8.20+ compatible.               *)
(******************************************************************************)

Require Import List Arith Bool Lia.
Require Import ListLengths.
Import ListNotations.

Require TwoSidedBlackboard.
Require ReversibleMemory.
Require UnifiedReversibleBoard.

Module B := TwoSidedBlackboard.
Module M := ReversibleMemory.
Module U := UnifiedReversibleBoard.

(* ========================================================================== *)
(* 1. INDEXED DERIVED-CLAUSE ARENA (DerArena)                                 *)
(* ========================================================================== *)

Definition sp_grow_active (sp : U.SparseSet) : option U.SparseSet :=
  let did := length (U.sp_id_of_pos sp) in
  let act := U.sp_active sp in
  let ids1 := U.sp_id_of_pos sp ++ [did] in
  let pos1 := U.sp_pos_of_id sp ++ [did] in
  let sp1 := U.mkSparse ids1 pos1 act in
  U.sparse_swap_pos sp1 act did (S act).

Definition sp_shrink_active (sp : U.SparseSet) : option U.SparseSet :=
  match U.sp_active sp, length (U.sp_id_of_pos sp) with
  | S act', S did =>
      match U.sparse_swap_pos sp act' did act' with
      | Some sp1 =>
          Some (U.mkSparse (firstn did (U.sp_id_of_pos sp1))
                           (firstn did (U.sp_pos_of_id sp1))
                           act')
      | None => None
      end
  | _, _ => None
  end.

Lemma nth_error_app_last : forall {A : Type} (xs : list A) (x : A),
  nth_error (xs ++ [x]) (length xs) = Some x.
Proof.
  intros A xs x.
  rewrite nth_error_app2; [| lia].
  replace (length xs - length xs) with 0 by lia.
  reflexivity.
Qed.

Lemma firstn_app_exact : forall {A : Type} (xs ys : list A),
  firstn (length xs) (xs ++ ys) = xs.
Proof.
  intros A xs ys.
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
  rewrite app_nil_r. reflexivity.
Qed.

Lemma list_eq_by_nth : forall {A : Type} (xs ys : list A),
  (forall k, nth_error xs k = nth_error ys k) -> xs = ys.
Proof.
  intros A xs. induction xs as [| a tl IH]; intros [| b tl2] H.
  - reflexivity.
  - specialize (H 0). discriminate.
  - specialize (H 0). discriminate.
  - f_equal.
    + specialize (H 0). simpl in H. congruence.
    + apply IH. intro k. apply (H (S k)).
Qed.

Lemma list_set_same_local : forall {A : Type} (xs : list A) (i : nat) (v : A),
  nth_error xs i = Some v -> B.list_set xs i v = xs.
Proof.
  intros A xs i v H. apply B.list_set_id. exact H.
Qed.

Lemma list_set_comm : forall {A : Type} (xs : list A) (i j : nat) (u v : A),
  i < length xs -> j < length xs -> i <> j ->
  B.list_set (B.list_set xs i u) j v = B.list_set (B.list_set xs j v) i u.
Proof.
  intros A xs i j u v Hi Hj Hneq.
  apply list_eq_by_nth. intro k.
  assert (Hli : length (B.list_set xs i u) = length xs) by (apply B.list_set_length; lia).
  assert (Hlj : length (B.list_set xs j v) = length xs) by (apply B.list_set_length; lia).
  destruct (Nat.eq_dec k j) as [-> | Hkj].
  - rewrite B.nth_error_list_set_eq by lia.
    rewrite B.nth_error_list_set_neq by lia.
    rewrite B.nth_error_list_set_eq by lia. reflexivity.
  - destruct (Nat.eq_dec k i) as [-> | Hki].
    + rewrite B.nth_error_list_set_neq by lia.
      rewrite B.nth_error_list_set_eq by lia.
      rewrite B.nth_error_list_set_eq by lia. reflexivity.
    + repeat rewrite B.nth_error_list_set_neq by lia. reflexivity.
Qed.

Lemma list_set_overwrite : forall {A : Type} (xs : list A) (i : nat) (u v : A),
  i < length xs ->
  B.list_set (B.list_set xs i u) i v = B.list_set xs i v.
Proof.
  intros A xs i u v Hi.
  apply list_eq_by_nth. intro k.
  assert (Hli : length (B.list_set xs i u) = length xs) by (apply B.list_set_length; lia).
  destruct (Nat.eq_dec k i) as [-> | Hki].
  - rewrite B.nth_error_list_set_eq by lia.
    rewrite B.nth_error_list_set_eq by lia. reflexivity.
  - repeat rewrite B.nth_error_list_set_neq by lia. reflexivity.
Qed.

Lemma sp_append_wf : forall M sp,
  U.wf_sparse M sp ->
  U.wf_sparse (S M) (U.mkSparse (U.sp_id_of_pos sp ++ [M])
                                (U.sp_pos_of_id sp ++ [M])
                                (U.sp_active sp)).
Proof.
  intros M [d inv act] [Hd [Hinv [Hact [Hdi Hid]]]].
  unfold U.wf_sparse; simpl in *.
  split; [rewrite len_append; simpl; lia |].
  split; [rewrite len_append; simpl; lia |].
  split; [lia |].
  split.
  - intros p id Hp Ed.
    destruct (Nat.eq_dec p M) as [-> | Hneq].
    + rewrite nth_error_app2 in Ed by lia. rewrite Hd, Nat.sub_diag in Ed.
      simpl in Ed. injection Ed as <-.
      split; [lia |]. rewrite nth_error_app2 by lia. rewrite Hinv, Nat.sub_diag. reflexivity.
    + assert (Hp_lt : p < M) by lia.
      rewrite nth_error_app1 in Ed by (rewrite Hd; exact Hp_lt).
      destruct (Hdi p id Hp_lt Ed) as [Hid_lt Hinv_p].
      split; [lia |].
      rewrite nth_error_app1 by (rewrite Hinv; exact Hid_lt). exact Hinv_p.
  - intros id p Hid_lt Ei.
    destruct (Nat.eq_dec id M) as [-> | Hneq].
    + rewrite nth_error_app2 in Ei by lia. rewrite Hinv, Nat.sub_diag in Ei.
      simpl in Ei. injection Ei as <-.
      split; [lia |]. rewrite nth_error_app2 by lia. rewrite Hd, Nat.sub_diag. reflexivity.
    + assert (Hi_lt : id < M) by lia.
      rewrite nth_error_app1 in Ei by (rewrite Hinv; exact Hi_lt).
      destruct (Hid id p Hi_lt Ei) as [Hp_lt Hd_id].
      split; [lia |].
      rewrite nth_error_app1 by (rewrite Hd; exact Hp_lt). exact Hd_id.
Qed.

Lemma sp_grow_wf : forall M sp sp',
  U.wf_sparse M sp ->
  sp_grow_active sp = Some sp' ->
  U.wf_sparse (S M) sp'.
Proof.
  intros M sp sp' Hwf Hgrow.
  pose proof Hwf as [Hd [Hinv [Hact _]]].
  unfold sp_grow_active in Hgrow. rewrite Hd in Hgrow.
  eapply U.sparse_swap_pos_wf with (M := S M); try eassumption; try lia.
  apply sp_append_wf. exact Hwf.
Qed.

Lemma sparse_swap_pos_involutive : forall M sp p1 p2 act1 act2 sp',
  U.wf_sparse M sp ->
  p1 < M -> p2 < M -> act1 <= M -> act2 <= M ->
  U.sp_active sp = act1 ->
  U.sparse_swap_pos sp p1 p2 act2 = Some sp' ->
  U.sparse_swap_pos sp' p1 p2 act1 = Some sp.
Proof.
  intros M [d inv a] p1 p2 act1 act2 sp' Hwf Hp1 Hp2 Ha1 Ha2 Hact Hsw.
  simpl in Hact; subst a.
  pose proof Hwf as [Hd [Hinv [Hact_le [Hdi Hid]]]]. simpl in *.
  unfold U.sparse_swap_pos in Hsw; simpl in Hsw.
  destruct (nth_error d p1) as [id1 |] eqn:Ed1; [| apply nth_error_None in Ed1; lia].
  destruct (nth_error d p2) as [id2 |] eqn:Ed2; [| apply nth_error_None in Ed2; lia].
  injection Hsw as <-.
  destruct (Hdi p1 id1 Hp1 Ed1) as [Hid1 Hinv1].
  destruct (Hdi p2 id2 Hp2 Ed2) as [Hid2 Hinv2].
  unfold U.sparse_swap_pos; simpl.
  destruct (Nat.eqb_spec p1 p2) as [-> | Hne].
  - assert (Eids : id1 = id2) by congruence. subst id2.
    assert (Hsw_id : B.list_swap d p2 p2 = d).
    { unfold B.list_swap. rewrite Ed1, Nat.eqb_refl. reflexivity. }
    rewrite Hsw_id, Ed1, Hsw_id. destruct (Nat.eqb_spec p2 p2); [reflexivity | contradiction].
  - assert (Hid_ne : id1 <> id2) by (intro Heq; subst; congruence).
    rewrite B.nth_error_list_swap_i by lia.
    rewrite B.nth_error_list_swap_j by lia.
    rewrite Ed1, Ed2.
    destruct (Nat.eqb_spec p1 p2); [contradiction |].
    rewrite B.list_swap_involutive by lia.
    f_equal. f_equal.
    rewrite list_set_overwrite by (rewrite B.list_set_length; lia).
    rewrite (list_set_comm _ id1 id2 p2 p2) by (try rewrite B.list_set_length; lia).
    rewrite list_set_overwrite by (rewrite B.list_set_length; lia).
    rewrite (list_set_comm _ id2 id1 p2 p1) by (try rewrite B.list_set_length; lia).
    rewrite list_set_same_local with (i := id2) (v := p2).
    + apply list_set_same_local. exact Hinv1.
    + rewrite B.nth_error_list_set_neq by lia. exact Hinv2.
Qed.

Lemma sp_grow_shrink_roundtrip : forall M sp sp',
  U.wf_sparse M sp ->
  sp_grow_active sp = Some sp' ->
  sp_shrink_active sp' = Some sp.
Proof.
  intros M sp sp' Hwf Hgrow.
  pose proof Hwf as [Hd [Hinv [Hact _]]].
  pose proof (sp_grow_wf M sp sp' Hwf Hgrow) as Hwf'.
  unfold sp_grow_active in Hgrow. rewrite Hd in Hgrow.
  set (sp1 := U.mkSparse (U.sp_id_of_pos sp ++ [M]) (U.sp_pos_of_id sp ++ [M]) (U.sp_active sp)) in *.
  assert (Hwf1 : U.wf_sparse (S M) sp1) by (apply sp_append_wf; exact Hwf).
  assert (Hact' : U.sp_active sp' = S (U.sp_active sp)).
  { unfold U.sparse_swap_pos in Hgrow.
    destruct (nth_error (U.sp_id_of_pos sp1) (U.sp_active sp)); [| discriminate].
    destruct (nth_error (U.sp_id_of_pos sp1) M); [| discriminate].
    injection Hgrow as <-. reflexivity. }
  destruct Hwf' as [Hd' _].
  unfold sp_shrink_active.
  rewrite Hact', Hd'.
  pose proof (sparse_swap_pos_involutive (S M) sp1 (U.sp_active sp) M (U.sp_active sp) (S (U.sp_active sp)) sp'
                Hwf1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl Hgrow) as Hinv_sw.
  rewrite Hinv_sw.
  destruct sp as [d inv a]; simpl in *.
  unfold sp1; simpl.
  rewrite <- Hd, firstn_app_exact.
  rewrite Hd, <- Hinv, firstn_app_exact.
  reflexivity.
Qed.

(* Indexed Derived-Clause Arena record *)
Record DerArena := mkDerArena {
  da_clauses   : list B.ClauseSlice;
  da_sparse    : U.SparseSet;
  da_occ       : list (B.Lit * nat);
  da_free_cl   : nat;
  da_free_lits : nat;
  da_shortens  : nat
}.

Definition init_der_arena (C_cap L_cap : nat) : DerArena :=
  mkDerArena [] (U.init_sparse 0) [] C_cap L_cap 0.

Definition da_used (d : DerArena) : nat := length (da_clauses d).

Definition da_active_id (d : DerArena) (did : nat) : Prop :=
  exists p, p < U.sp_active (da_sparse d) /\
            nth_error (U.sp_id_of_pos (da_sparse d)) p = Some did.

Definition da_occ_complete (d : DerArena) : Prop :=
  forall did sl l,
    da_active_id d did ->
    nth_error (da_clauses d) did = Some sl ->
    In l (B.slice_front sl) ->
    In (l, did) (da_occ d).

Definition wf_der_arena (d : DerArena) : Prop :=
  U.wf_sparse (da_used d) (da_sparse d) /\
  Forall B.wf_slice (da_clauses d) /\
  da_occ_complete d.

(* Mass invariants for DerArena *)
Definition da_clause_mass (d : DerArena) : nat :=
  da_used d + da_free_cl d.

Definition da_active_lit_mass (d : DerArena) : nat :=
  B.sum_by B.cs_active (da_clauses d) + da_shortens d + da_free_lits d.

Definition da_occ_mass (d : DerArena) : nat :=
  length (da_occ d) + da_free_lits d.

(* Operations on DerArena *)
Definition da_add (d : DerArena) (C : list B.Lit) : option DerArena :=
  match da_free_cl d with
  | 0 => None
  | S fc' =>
      if length C <=? da_free_lits d then
        match sp_grow_active (da_sparse d) with
        | Some sp' =>
            let did := da_used d in
            let sl := B.mkSlice C (length C) in
            let occ_new := map (fun l => (l, did)) C ++ da_occ d in
            Some (mkDerArena (da_clauses d ++ [sl])
                             sp'
                             occ_new
                             fc'
                             (da_free_lits d - length C)
                             (da_shortens d))
        | None => None
        end
      else None
  end.

Definition da_undo_add (d : DerArena) : option DerArena :=
  match da_used d with
  | 0 => None
  | S did =>
      match nth_error (da_clauses d) did, sp_shrink_active (da_sparse d) with
      | Some sl, Some sp' =>
          Some (mkDerArena (firstn did (da_clauses d))
                           sp'
                           (skipn (length (B.cs_lits sl)) (da_occ d))
                           (S (da_free_cl d))
                           (da_free_lits d + length (B.cs_lits sl))
                           (da_shortens d))
      | _, _ => None
      end
  end.

Definition da_hide (d : DerArena) (did : nat) : option (nat * DerArena) :=
  match nth_error (U.sp_pos_of_id (da_sparse d)) did, U.sparse_hide (da_sparse d) did with
  | Some p, Some sp' =>
      Some (p, mkDerArena (da_clauses d) sp' (da_occ d)
                          (da_free_cl d) (da_free_lits d) (da_shortens d))
  | _, _ => None
  end.

Definition da_undo_hide (d : DerArena) (orig_p : nat) : option DerArena :=
  match U.sparse_unhide_at (da_sparse d) orig_p with
  | Some sp' =>
      Some (mkDerArena (da_clauses d) sp' (da_occ d)
                       (da_free_cl d) (da_free_lits d) (da_shortens d))
  | None => None
  end.

Definition da_shorten (d : DerArena) (did idx : nat) : option DerArena :=
  match nth_error (da_clauses d) did with
  | Some sl =>
      match B.cs_active sl with
      | S a' =>
          if idx <? S a' then
            let sl' := B.mkSlice (B.list_swap (B.cs_lits sl) idx a') a' in
            Some (mkDerArena (B.list_set (da_clauses d) did sl')
                             (da_sparse d) (da_occ d)
                             (da_free_cl d) (da_free_lits d) (S (da_shortens d)))
          else None
      | 0 => None
      end
  | None => None
  end.

Definition da_undo_shorten (d : DerArena) (did idx : nat) : option DerArena :=
  match nth_error (da_clauses d) did with
  | Some sl =>
      match da_shortens d with
      | S sh' =>
          let a := B.cs_active sl in
          if (idx <=? a) && (a <? length (B.cs_lits sl)) then
            let sl' := B.mkSlice (B.list_swap (B.cs_lits sl) idx a) (S a) in
            Some (mkDerArena (B.list_set (da_clauses d) did sl')
                             (da_sparse d) (da_occ d)
                             (da_free_cl d) (da_free_lits d) sh')
          else None
      | 0 => None
      end
  | None => None
  end.

(* Theorem 1a: DerAdd exact roundtrip *)
Theorem der_arena_add_roundtrip : forall d C d',
  wf_der_arena d ->
  da_add d C = Some d' ->
  da_undo_add d' = Some d.
Proof.
  intros d C d' [Hsp _] Hadd.
  unfold da_add in Hadd.
  destruct (da_free_cl d) as [| fc'] eqn:Hfc; [discriminate |].
  destruct (length C <=? da_free_lits d) eqn:Hfl; [| discriminate].
  apply Nat.leb_le in Hfl.
  destruct (sp_grow_active (da_sparse d)) as [sp' |] eqn:Hgrow; [| discriminate].
  inversion Hadd; subst d'; clear Hadd.
  unfold da_undo_add, da_used; simpl.
  rewrite len_append; simpl.
  replace (length (da_clauses d) + 1) with (S (length (da_clauses d))) by lia.
  rewrite nth_error_app_last.
  rewrite (sp_grow_shrink_roundtrip (length (da_clauses d)) (da_sparse d) sp' Hsp Hgrow).
  f_equal. destruct d as [cls sp occ fc fl sh]; simpl in *.
  rewrite firstn_app_exact.
  replace (fl - length C + length C) with fl by lia.
  rewrite skipn_app, len_map, Nat.sub_diag; simpl.
  replace (length C) with (length (map (fun l : B.Lit => (l, length cls)) C)) by (apply len_map).
  rewrite skipn_all; simpl.
  rewrite Hfc. reflexivity.
Qed.

(* Theorem 1b: DerHide exact roundtrip (O(1) sparse swap, zero shifting) *)
Theorem der_arena_hide_roundtrip : forall d did p d',
  wf_der_arena d ->
  da_hide d did = Some (p, d') ->
  da_undo_hide d' p = Some d.
Proof.
  intros d did p d' [Hsp _] Hhide.
  unfold da_hide in Hhide.
  destruct (nth_error (U.sp_pos_of_id (da_sparse d)) did) as [p0 |] eqn:Hp; [| discriminate].
  destruct (U.sparse_hide (da_sparse d) did) as [sp' |] eqn:Hsh; [| discriminate].
  inversion Hhide; subst p0 d'; clear Hhide.
  unfold da_undo_hide; simpl.
  rewrite (U.sparse_hide_roundtrip (da_used d) (da_sparse d) did p sp' Hsp Hp Hsh).
  destruct d; reflexivity.
Qed.

(* Theorem 1c: DerShorten exact roundtrip *)
Theorem der_arena_shorten_roundtrip : forall d did idx d',
  wf_der_arena d ->
  da_shorten d did idx = Some d' ->
  da_undo_shorten d' did idx = Some d.
Proof.
  intros d did idx d' [_ [Hsl _]] Hsh.
  unfold da_shorten in Hsh.
  destruct (nth_error (da_clauses d) did) as [sl |] eqn:Hnth; [| discriminate].
  destruct (B.cs_active sl) as [| a'] eqn:Ha; [discriminate |].
  destruct (idx <? S a') eqn:Hidx; [| discriminate].
  apply Nat.ltb_lt in Hidx.
  inversion Hsh; subst d'; clear Hsh.
  assert (Hdid_lt : did < length (da_clauses d)) by (apply nth_error_Some; rewrite Hnth; discriminate).
  assert (Hwf_sl : B.wf_slice sl).
  { rewrite Forall_forall in Hsl. apply Hsl. eapply nth_error_In; eauto. }
  unfold B.wf_slice in Hwf_sl. rewrite Ha in Hwf_sl.
  unfold da_undo_shorten; simpl.
  rewrite B.nth_error_list_set_eq by exact Hdid_lt; simpl.
  rewrite B.list_swap_length.
  assert (Hcond : ((idx <=? a') && (a' <? length (B.cs_lits sl)))%bool = true).
  { apply andb_true_iff; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia. }
  rewrite Hcond. f_equal.
  destruct d as [cls sp occ fc fl sh]; simpl in *.
  f_equal.
  rewrite list_set_overwrite by (try rewrite B.list_set_length; lia).
  rewrite B.list_swap_involutive by lia.
  destruct sl as [lits act]; simpl in *. subst act.
  apply list_set_same_local. exact Hnth.
Qed.

(* Helper: sum_by over append *)
Lemma sum_by_app : forall {A : Type} (f : A -> nat) (xs ys : list A),
  B.sum_by f (xs ++ ys) = B.sum_by f xs + B.sum_by f ys.
Proof.
  intros A f xs ys. induction xs as [| a tl IH]; simpl; lia.
Qed.

(* Theorem 1d: DerArena occurrence completeness preserved across Add, Hide, Shorten *)
Theorem der_occ_complete_add : forall d C d',
  wf_der_arena d ->
  da_add d C = Some d' ->
  da_occ_complete d'.
Proof.
  intros d C d' [Hsp [_ Hocc]] Hadd.
  unfold da_add in Hadd.
  destruct (da_free_cl d) as [| fc']; [discriminate |].
  destruct (length C <=? da_free_lits d); [| discriminate].
  destruct (sp_grow_active (da_sparse d)) as [sp' |] eqn:Hgrow; [| discriminate].
  inversion Hadd; subst d'; clear Hadd.
  unfold da_occ_complete; simpl.
  intros did sl l Hact Hnth Hin.
  apply in_or_app.
  destruct (Nat.eq_dec did (da_used d)) as [-> | Hneq].
  - left. unfold da_used in Hnth. rewrite nth_error_app_last in Hnth.
    inversion Hnth; subst sl; clear Hnth.
    unfold B.slice_front in Hin; simpl in Hin.
    rewrite firstn_all in Hin.
    exact (in_map (fun x : B.Lit => (x, da_used d)) C l Hin).
  - right.
    assert (Hdid_lt : did < da_used d).
    { pose proof (nth_error_Some (da_clauses d ++ [B.mkSlice C (length C)]) did) as [H _].
      assert (Hlt : did < length (da_clauses d ++ [B.mkSlice C (length C)])).
      { apply H. rewrite Hnth. discriminate. }
      rewrite len_append in Hlt. unfold da_used in *. simpl in Hlt. lia. }
    rewrite nth_error_app1 in Hnth by exact Hdid_lt.
    destruct Hact as [p [Hp Hpid]].
    destruct Hsp as [Hlen1 [Hlen2 [Hact_le [Hinv1 Hinv2]]]].
    unfold sp_grow_active, U.sparse_swap_pos in Hgrow; simpl in Hgrow.
    rewrite Hlen1 in Hgrow.
    set (ids1 := U.sp_id_of_pos (da_sparse d) ++ [da_used d]) in *.
    destruct (nth_error ids1 (U.sp_active (da_sparse d))) as [id1 |] eqn:Hid1; [| discriminate].
    destruct (nth_error ids1 (da_used d)) as [id2 |] eqn:Hid2; [| discriminate].
    injection Hgrow as <-. simpl in Hp, Hpid.
    assert (Hid2_eq : id2 = da_used d).
    { unfold ids1 in Hid2. rewrite nth_error_app2 in Hid2 by lia.
      rewrite Hlen1, Nat.sub_diag in Hid2. simpl in Hid2. congruence. }
    subst id2.
    assert (Hlen_ids1 : length ids1 = S (da_used d)) by (unfold ids1; rewrite len_append, Hlen1; simpl; lia).
    assert (Hp_lt : p < U.sp_active (da_sparse d)).
    { destruct (Nat.eq_dec p (U.sp_active (da_sparse d))) as [-> | Hneqp]; [| lia].
      rewrite B.nth_error_list_swap_i in Hpid by lia.
      rewrite Hid2 in Hpid. inversion Hpid. exfalso. apply Hneq. symmetry. assumption. }
    rewrite B.nth_error_list_swap_other in Hpid by lia.
    unfold ids1 in Hpid.
    rewrite nth_error_app1 in Hpid by (rewrite Hlen1; lia).
    eapply Hocc; [exists p; split; eassumption | exact Hnth | exact Hin].
Qed.

Theorem der_occ_complete_hide : forall d did p d',
  wf_der_arena d ->
  da_hide d did = Some (p, d') ->
  da_occ_complete d'.
Proof.
  intros d did p d' [Hsp [_ Hocc]] Hhide.
  unfold da_hide in Hhide.
  destruct (nth_error (U.sp_pos_of_id (da_sparse d)) did) as [p0 |]; [| discriminate].
  destruct (U.sparse_hide (da_sparse d) did) as [sp' |] eqn:Hsh; [| discriminate].
  inversion Hhide; subst p0 d'; clear Hhide.
  unfold da_occ_complete; simpl.
  intros did' sl l [q [Hq Hqid]] Hnth Hin.
  unfold U.sparse_hide in Hsh.
  destruct (nth_error (U.sp_pos_of_id (da_sparse d)) did) as [pd |] eqn:Hpd; [| discriminate].
  destruct (Nat.ltb_spec pd (U.sp_active (da_sparse d))) as [Hpd_lt |]; [| discriminate].
  unfold U.sparse_swap_pos in Hsh.
  destruct (nth_error (U.sp_id_of_pos (da_sparse d)) pd) as [x |] eqn:Hx; [| discriminate].
  destruct (nth_error (U.sp_id_of_pos (da_sparse d)) (U.sp_active (da_sparse d) - 1)) as [y |] eqn:Hy; [| discriminate].
  injection Hsh as <-. simpl in Hq, Hqid.
  destruct Hsp as [Hlen1 [_ [Hact_le _]]].
  destruct (Nat.eq_dec q pd) as [-> | Hneq1].
  - rewrite B.nth_error_list_swap_i in Hqid by lia.
    rewrite Hy in Hqid. inversion Hqid; subst y.
    eapply Hocc; [exists (U.sp_active (da_sparse d) - 1); split; [lia | exact Hy] | exact Hnth | exact Hin].
  - rewrite B.nth_error_list_swap_other in Hqid by lia.
    eapply Hocc; [exists q; split; [lia | exact Hqid] | exact Hnth | exact Hin].
Qed.

Lemma nth_error_firstn_lt : forall {A : Type} (xs : list A) (n k : nat),
  k < n -> nth_error (firstn n xs) k = nth_error xs k.
Proof.
  intros A xs. induction xs as [| a tl IH]; intros [| n] [| k] H; simpl in *; try lia; try reflexivity.
  apply IH. lia.
Qed.

Theorem der_occ_complete_shorten : forall d did idx d',
  wf_der_arena d ->
  da_shorten d did idx = Some d' ->
  da_occ_complete d'.
Proof.
  intros d did idx d' [_ [Hsl Hocc]] Hsh.
  unfold da_shorten in Hsh.
  destruct (nth_error (da_clauses d) did) as [sl0 |] eqn:Hnth0; [| discriminate].
  destruct (B.cs_active sl0) as [| a'] eqn:Ha; [discriminate |].
  destruct (idx <? S a') eqn:Hidx; [| discriminate].
  apply Nat.ltb_lt in Hidx.
  inversion Hsh; subst d'; clear Hsh.
  unfold da_occ_complete; simpl.
  intros did' sl l Hact Hnth Hin.
  destruct (Nat.eq_dec did' did) as [-> | Hneq].
  - assert (Hlt : did < length (da_clauses d)) by (apply nth_error_Some; rewrite Hnth0; discriminate).
    rewrite B.nth_error_list_set_eq in Hnth by exact Hlt.
    inversion Hnth; subst sl; clear Hnth.
    eapply Hocc; [exact Hact | exact Hnth0 |].
    unfold B.slice_front in *; simpl in *.
    rewrite Ha.
    assert (Hwf0 : B.wf_slice sl0).
    { rewrite Forall_forall in Hsl. apply Hsl. eapply nth_error_In; eauto. }
    unfold B.wf_slice in Hwf0. rewrite Ha in Hwf0.
    apply In_nth_error in Hin. destruct Hin as [k Hk].
    assert (Hk_lt : k < a').
    { assert (Htmp : k < length (firstn a' (B.list_swap (B.cs_lits sl0) idx a'))).
      { apply nth_error_Some. rewrite Hk. discriminate. }
      rewrite firstn_length_le in Htmp by (rewrite B.list_swap_length; lia). exact Htmp. }
    rewrite nth_error_firstn_lt in Hk by exact Hk_lt.
    destruct (Nat.eq_dec k idx) as [-> | Hneqk].
    + rewrite B.nth_error_list_swap_i in Hk by lia.
      apply nth_error_In with (n := a'). rewrite nth_error_firstn_lt by lia. exact Hk.
    + rewrite B.nth_error_list_swap_other in Hk by lia.
      apply nth_error_In with (n := k). rewrite nth_error_firstn_lt by lia. exact Hk.
  - assert (Hlt : did < length (da_clauses d)) by (apply nth_error_Some; rewrite Hnth0; discriminate).
    rewrite B.nth_error_list_set_neq in Hnth by lia.
    eapply Hocc; [exact Hact | exact Hnth | exact Hin].
Qed.

(* Theorem 1e: DerArena mass conservation (clauses, active lits, and occ entries) *)
Theorem der_arena_add_conserves_mass : forall d C d',
  da_add d C = Some d' ->
  da_clause_mass d' = da_clause_mass d /\
  da_active_lit_mass d' = da_active_lit_mass d /\
  da_occ_mass d' = da_occ_mass d.
Proof.
  intros d C d' Hadd.
  unfold da_add in Hadd.
  destruct (da_free_cl d) as [| fc'] eqn:Hfc; [discriminate |].
  destruct (length C <=? da_free_lits d) eqn:Hfl; [| discriminate].
  apply Nat.leb_le in Hfl.
  destruct (sp_grow_active (da_sparse d)); [| discriminate].
  inversion Hadd; subst d'; clear Hadd.
  unfold da_clause_mass, da_active_lit_mass, da_occ_mass, da_used; simpl.
  rewrite len_append, sum_by_app, len_append, len_map; simpl.
  repeat split; lia.
Qed.

Theorem der_arena_hide_conserves_mass : forall d did p d',
  da_hide d did = Some (p, d') ->
  da_clause_mass d' = da_clause_mass d /\
  da_active_lit_mass d' = da_active_lit_mass d /\
  da_occ_mass d' = da_occ_mass d.
Proof.
  intros d did p d' Hhide.
  unfold da_hide in Hhide.
  destruct (nth_error (U.sp_pos_of_id (da_sparse d)) did); [| discriminate].
  destruct (U.sparse_hide (da_sparse d) did); [| discriminate].
  inversion Hhide; subst; clear Hhide.
  unfold da_clause_mass, da_active_lit_mass, da_occ_mass, da_used; simpl.
  repeat split; reflexivity.
Qed.

Theorem der_arena_shorten_conserves_mass : forall d did idx d',
  da_shorten d did idx = Some d' ->
  da_clause_mass d' = da_clause_mass d /\
  da_active_lit_mass d' = da_active_lit_mass d /\
  da_occ_mass d' = da_occ_mass d.
Proof.
  intros d did idx d' Hsh.
  unfold da_shorten in Hsh.
  destruct (nth_error (da_clauses d) did) as [sl |] eqn:Hnth; [| discriminate].
  destruct (B.cs_active sl) as [| a'] eqn:Ha; [discriminate |].
  destruct (idx <? S a'); [| discriminate].
  inversion Hsh; subst d'; clear Hsh.
  assert (Hdid_lt : did < length (da_clauses d)) by (apply nth_error_Some; rewrite Hnth; discriminate).
  unfold da_clause_mass, da_active_lit_mass, da_occ_mass, da_used; simpl.
  rewrite B.list_set_length by exact Hdid_lt.
  pose proof (B.sum_by_list_set B.cs_active (da_clauses d) did sl
                (B.mkSlice (B.list_swap (B.cs_lits sl) idx a') a') Hnth) as Hsum.
  simpl in Hsum. rewrite Ha in Hsum.
  repeat split; lia.
Qed.

(* ========================================================================== *)
(* 2. COUPLED REVERSIBLE PILOT STATE (UBoard + ReversibleMemory)              *)
(* ========================================================================== *)

Section CoupledRPilot.
Variable V : Type.

Inductive RPMode : Type :=
  | RPNode  : RPMode
  | RPProbe : RPMode
  | RPHook  : RPMode.

Record RPilotWorld : Type := mkRPWorld {
  rp_mode  : RPMode;
  rp_board : U.UBoard;
  rp_mem   : M.MemState V
}.

Definition wf_rpworld (w : RPilotWorld) : Prop :=
  U.wf_uboard (rp_board w) /\ M.wf_mem V (rp_mem w).

Inductive RPAction : Type :=
  | RPA_Board : U.UOp -> RPAction
  | RPA_Write : nat -> V -> RPAction.

Definition rp_step (w : RPilotWorld) (a : RPAction) : option RPilotWorld :=
  match a with
  | RPA_Board op =>
      match rp_mode w with
      | RPHook => None (* Return hooks cannot mutate the formula board *)
      | RPNode | RPProbe =>
          match U.ustep_fwd (rp_board w) op with
          | Some b' => Some (mkRPWorld (rp_mode w) b' (rp_mem w))
          | None => None
          end
      end
  | RPA_Write i v =>
      match M.write_slot V (rp_mem w) i v with
      | Some m' => Some (mkRPWorld (rp_mode w) (rp_board w) m')
      | None => None
      end
  end.

Fixpoint rp_exec (w : RPilotWorld) (acts : list RPAction) : option RPilotWorld :=
  match acts with
  | [] => Some w
  | a :: rest =>
      match rp_step w a with
      | Some w1 => rp_exec w1 rest
      | None => None
      end
  end.

Definition rp_enter_probe (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPNode =>
      match U.ustep_fwd (rp_board w) U.UO_Mark, M.begin_tx V (rp_mem w) with
      | Some b', Some m' => Some (mkRPWorld RPProbe b' m')
      | _, _ => None
      end
  | _ => None
  end.

Definition rp_exit_probe (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPProbe =>
      match U.unwind_uboard_to_mark (rp_board w), M.rollback_tx V (rp_mem w) with
      | Some b', Some m' => Some (mkRPWorld RPNode b' m')
      | _, _ => None
      end
  | _ => None
  end.

Definition rp_enter_hook (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPNode =>
      match M.begin_tx V (rp_mem w) with
      | Some m' => Some (mkRPWorld RPHook (rp_board w) m')
      | None => None
      end
  | _ => None
  end.

Definition rp_abort_hook (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPHook =>
      match M.rollback_tx V (rp_mem w) with
      | Some m' => Some (mkRPWorld RPNode (rp_board w) m')
      | None => None
      end
  | _ => None
  end.

Definition rp_commit_hook (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPHook =>
      match M.commit_top_tx V (rp_mem w) with
      | Some m' => Some (mkRPWorld RPNode (rp_board w) m')
      | None => None
      end
  | _ => None
  end.

Definition rp_enter_branch (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPNode =>
      match U.ustep_fwd (rp_board w) U.UO_Mark with
      | Some b' => Some (mkRPWorld RPNode b' (rp_mem w))
      | None => None
      end
  | _ => None
  end.

Definition rp_exit_branch (w : RPilotWorld) : option RPilotWorld :=
  match rp_mode w with
  | RPNode =>
      match U.unwind_uboard_to_mark (rp_board w) with
      | Some b' => Some (mkRPWorld RPNode b' (rp_mem w))
      | None => None
      end
  | _ => None
  end.

Fixpoint rp_board_ops (acts : list RPAction) : list U.UOp :=
  match acts with
  | [] => []
  | RPA_Board op :: rest => op :: rp_board_ops rest
  | RPA_Write _ _ :: rest => rp_board_ops rest
  end.

Fixpoint rp_mem_writes (acts : list RPAction) : list (nat * V) :=
  match acts with
  | [] => []
  | RPA_Board _ :: rest => rp_mem_writes rest
  | RPA_Write i v :: rest => (i, v) :: rp_mem_writes rest
  end.

Lemma rp_exec_decompose : forall acts w w',
  rp_mode w <> RPHook ->
  rp_exec w acts = Some w' ->
  rp_mode w' = rp_mode w /\
  U.usteps_fwd (rp_board w) (rp_board_ops acts) = Some (rp_board w') /\
  M.exec_writes V (rp_mem w) (rp_mem_writes acts) = Some (rp_mem w').
Proof.
  induction acts as [| a rest IH]; intros w w' Hmode Hexec; simpl in *.
  - inversion Hexec; subst w'. repeat split; reflexivity.
  - destruct (rp_step w a) as [w1 |] eqn:Hstep; [| discriminate].
    destruct a as [op | i v]; simpl in *.
    + destruct (rp_mode w) eqn:Hm.
      * destruct (U.ustep_fwd (rp_board w) op) as [b1 |] eqn:Hb1; [| discriminate].
        inversion Hstep; subst w1; clear Hstep.
        destruct (IH (mkRPWorld RPNode b1 (rp_mem w)) w' ltac:(discriminate) Hexec)
          as [Hm' [Hb' Hmem']].
        simpl in *. repeat split; assumption.
      * destruct (U.ustep_fwd (rp_board w) op) as [b1 |] eqn:Hb1; [| discriminate].
        inversion Hstep; subst w1; clear Hstep.
        destruct (IH (mkRPWorld RPProbe b1 (rp_mem w)) w' ltac:(discriminate) Hexec)
          as [Hm' [Hb' Hmem']].
        simpl in *. repeat split; assumption.
      * exfalso. apply Hmode. reflexivity.
    + destruct (M.write_slot V (rp_mem w) i v) as [m1 |] eqn:Hm1; [| discriminate].
      inversion Hstep; subst w1; clear Hstep.
      destruct (IH (mkRPWorld (rp_mode w) (rp_board w) m1) w' Hmode Hexec)
        as [Hm' [Hb' Hmem']].
      simpl in *. repeat split; assumption.
Qed.

Lemma rp_exec_hook_decompose : forall acts w w',
  rp_mode w = RPHook ->
  rp_exec w acts = Some w' ->
  rp_mode w' = RPHook /\
  rp_board w' = rp_board w /\
  M.exec_writes V (rp_mem w) (rp_mem_writes acts) = Some (rp_mem w').
Proof.
  induction acts as [| a rest IH]; intros w w' Hmode Hexec; simpl in *.
  - inversion Hexec; subst w'. repeat split; try assumption; reflexivity.
  - destruct (rp_step w a) as [w1 |] eqn:Hstep; [| discriminate].
    destruct a as [op | i v]; simpl in *.
    + rewrite Hmode in Hstep. discriminate.
    + destruct (M.write_slot V (rp_mem w) i v) as [m1 |] eqn:Hm1; [| discriminate].
      inversion Hstep; subst w1; clear Hstep.
      destruct (IH (mkRPWorld (rp_mode w) (rp_board w) m1) w' Hmode Hexec)
        as [Hm' [Hb' Hmem']].
      simpl in *. repeat split; assumption.
Qed.

(* Theorem 2a: Exact Coupled Probe Isolation (UBoard + MemState bit-for-bit) *)
Theorem rpilot_probe_isolation_exact : forall w0 w_in acts w_end,
  wf_rpworld w0 ->
  rp_mode w0 = RPNode ->
  rp_enter_probe w0 = Some w_in ->
  U.no_umark (rp_board_ops acts) ->
  rp_exec w_in acts = Some w_end ->
  rp_exit_probe w_end = Some w0.
Proof.
  intros w0 w_in acts w_end [Hwf_b Hwf_m] Hmode0 Henter Hnomark Hexec.
  unfold rp_enter_probe in Henter. rewrite Hmode0 in Henter.
  destruct (U.ustep_fwd (rp_board w0) U.UO_Mark) as [bm |] eqn:Hbm; [| discriminate].
  destruct (M.begin_tx V (rp_mem w0)) as [mm |] eqn:Hmm; [| discriminate].
  inversion Henter; subst w_in; clear Henter.
  destruct (rp_exec_decompose acts (mkRPWorld RPProbe bm mm) w_end ltac:(discriminate) Hexec)
    as [Hm_end [Hb_end Hmem_end]].
  simpl in Hm_end, Hb_end, Hmem_end.
  unfold rp_exit_probe. rewrite Hm_end.
  pose proof (U.uboard_scope_unwind_exact (rp_board w0) bm (rp_board_ops acts) (rp_board w_end)
                Hwf_b Hbm Hnomark Hb_end) as Hunw.
  destruct (M.tx_writes_rollback_exact V (rp_mem w0) mm (rp_mem_writes acts) (rp_mem w_end)
              Hwf_m Hmm Hmem_end) as [Hrb _].
  rewrite Hunw, Hrb.
  destruct w0; simpl in *; subst rp_mode0. reflexivity.
Qed.

(* Theorem 2b: Return Hook Abort Restores Both Board and Memory Bit-for-Bit *)
Theorem rpilot_hook_abort_exact : forall w0 w_in acts w_end,
  wf_rpworld w0 ->
  rp_mode w0 = RPNode ->
  rp_enter_hook w0 = Some w_in ->
  rp_exec w_in acts = Some w_end ->
  rp_abort_hook w_end = Some w0.
Proof.
  intros w0 w_in acts w_end [_ Hwf_m] Hmode0 Henter Hexec.
  unfold rp_enter_hook in Henter. rewrite Hmode0 in Henter.
  destruct (M.begin_tx V (rp_mem w0)) as [mm |] eqn:Hmm; [| discriminate].
  inversion Henter; subst w_in; clear Henter.
  destruct (rp_exec_hook_decompose acts (mkRPWorld RPHook (rp_board w0) mm) w_end
              eq_refl Hexec) as [Hm_end [Hb_end Hmem_end]].
  simpl in Hm_end, Hb_end, Hmem_end.
  unfold rp_abort_hook. rewrite Hm_end, Hb_end.
  destruct (M.tx_writes_rollback_exact V (rp_mem w0) mm (rp_mem_writes acts) (rp_mem w_end)
              Hwf_m Hmm Hmem_end) as [Hrb _].
  rewrite Hrb.
  destruct w0; simpl in *; subst rp_mode0. reflexivity.
Qed.

(* Theorem 2c: Return Hook Commit Preserves UBoard Identically & Commits Memory *)
Theorem rpilot_hook_commit_preserves_board : forall w0 w_in acts w_end w_comm,
  wf_rpworld w0 ->
  rp_mode w0 = RPNode ->
  M.ms_stack V (rp_mem w0) = [] ->
  rp_enter_hook w0 = Some w_in ->
  rp_exec w_in acts = Some w_end ->
  rp_commit_hook w_end = Some w_comm ->
  rp_mode w_comm = RPNode /\
  rp_board w_comm = rp_board w0 /\
  M.wf_mem V (rp_mem w_comm) /\
  M.mem_mass V (rp_mem w_comm) = M.mem_mass V (rp_mem w0).
Proof.
  intros w0 w_in acts w_end w_comm [_ Hwf_m] Hmode0 Hstack0 Henter Hexec Hcomm.
  unfold rp_enter_hook in Henter. rewrite Hmode0 in Henter.
  destruct (M.begin_tx V (rp_mem w0)) as [mm |] eqn:Hmm; [| discriminate].
  inversion Henter; subst w_in; clear Henter.
  destruct (rp_exec_hook_decompose acts (mkRPWorld RPHook (rp_board w0) mm) w_end
              eq_refl Hexec) as [Hm_end [Hb_end Hmem_end]].
  simpl in Hm_end, Hb_end, Hmem_end.
  unfold rp_commit_hook in Hcomm. rewrite Hm_end in Hcomm.
  destruct (M.commit_top_tx V (rp_mem w_end)) as [mc |] eqn:Hmc; [| discriminate].
  inversion Hcomm; subst w_comm; clear Hcomm. simpl.
  destruct (M.commit_top_tx_sound V (rp_mem w0) mm (rp_mem_writes acts) (rp_mem w_end) mc
              Hwf_m Hstack0 Hmm Hmem_end Hmc) as [Hwf_mc [_ [_ [Hmass _]]]].
  repeat split; try assumption; reflexivity.
Qed.

(* Theorem 2d: OR-Branch Sibling Isolation (UBoard exact restore, memory kept) *)
Theorem rpilot_branch_sibling_isolation : forall w0 w_in acts w_end w_out,
  wf_rpworld w0 ->
  rp_mode w0 = RPNode ->
  rp_enter_branch w0 = Some w_in ->
  U.no_umark (rp_board_ops acts) ->
  rp_exec w_in acts = Some w_end ->
  rp_exit_branch w_end = Some w_out ->
  rp_mode w_out = RPNode /\
  rp_board w_out = rp_board w0 /\
  rp_mem w_out = rp_mem w_end.
Proof.
  intros w0 w_in acts w_end w_out [Hwf_b _] Hmode0 Henter Hnomark Hexec Hexit.
  unfold rp_enter_branch in Henter. rewrite Hmode0 in Henter.
  destruct (U.ustep_fwd (rp_board w0) U.UO_Mark) as [bm |] eqn:Hbm; [| discriminate].
  inversion Henter; subst w_in; clear Henter.
  destruct (rp_exec_decompose acts (mkRPWorld RPNode bm (rp_mem w0)) w_end
              ltac:(discriminate) Hexec) as [Hm_end [Hb_end _]].
  simpl in Hm_end, Hb_end.
  unfold rp_exit_branch in Hexit. rewrite Hm_end in Hexit.
  pose proof (U.uboard_scope_unwind_exact (rp_board w0) bm (rp_board_ops acts) (rp_board w_end)
                Hwf_b Hbm Hnomark Hb_end) as Hunw.
  rewrite Hunw in Hexit.
  inversion Hexit; subst w_out; clear Hexit.
  simpl. repeat split; reflexivity.
Qed.

End CoupledRPilot.

(* ========================================================================== *)
(* 3. SOUNDNESS OF REVERSIBLE PILOT CORE REDUCERS & PARTITIONS ON UBOARD      *)
(* ========================================================================== *)

Lemma uboard_step_wf : forall s op s',
  U.wf_uboard s -> U.ustep_fwd s op = Some s' -> U.wf_uboard s'.
Proof.
  intros s op s' Hwf Hstep.
  eapply U.usteps_fwd_wf with (ops := [op]); [exact Hwf | simpl; rewrite Hstep; reflexivity].
Qed.

Inductive ValidUTrace : U.UBoard -> list U.UOp -> U.UBoard -> Prop :=
  | VUT_Nil : forall s, ValidUTrace s [] s
  | VUT_Cons : forall s op s1 ops s2,
      U.ValidUOp s op ->
      U.ustep_fwd s op = Some s1 ->
      ValidUTrace s1 ops s2 ->
      ValidUTrace s (op :: ops) s2.

Lemma valid_utrace_equiv : forall s ops s',
  U.wf_uboard s ->
  ValidUTrace s ops s' ->
  forall rho, U.usat_state rho s <-> U.usat_state rho s'.
Proof.
  intros s ops s' Hwf Htr.
  induction Htr as [s | s op s1 ops s2 Hval Hstep Htr IH]; intros rho.
  - reflexivity.
  - assert (Hwf1 : U.wf_uboard s1).
    { eapply uboard_step_wf; eassumption. }
    pose proof (U.uboard_valid_op_equiv s op s1 Hwf Hval Hstep rho) as Heq1.
    pose proof (IH Hwf1 rho) as Heq2.
    tauto.
Qed.

Lemma uboard_assume_sem : forall s l s' rho,
  U.wf_uboard s ->
  U.ustep_fwd s (U.UO_Assign (fst l) (snd l)) = Some s' ->
  (U.usat_state rho s' <-> U.usat_state rho s /\ B.eval_lit rho l = true).
Proof.
  intros s l s' rho Hwf Hstep.
  unfold U.ustep_fwd in Hstep.
  destruct l as [v b]; simpl in Hstep.
  destruct (nth_error (U.ub_assign s) v) as [o |] eqn:Hnth; [| discriminate].
  destruct o; [discriminate |].
  inversion Hstep; subst s'; clear Hstep.
  assert (Hv_lt : v < length (U.ub_assign s)) by (apply nth_error_Some; rewrite Hnth; discriminate).
  unfold U.usat_state, U.usat_orig, U.usat_der, U.extends_env; simpl.
  split.
  - intros [Hext [Horig Hder]]. repeat split; try assumption.
    + intros v0 b0 H0.
      destruct (Nat.eq_dec v0 v) as [-> | Hneq].
      * rewrite Hnth in H0. discriminate.
      * apply Hext. rewrite B.nth_error_list_set_neq by lia. exact H0.
    + unfold B.eval_lit; simpl.
      assert (Hrho : rho v = b).
      { apply Hext. rewrite B.nth_error_list_set_eq by exact Hv_lt. reflexivity. }
      rewrite Hrho. destruct b; reflexivity.
  - intros [[Hext [Horig Hder]] Heval].
    repeat split; try assumption.
    intros v0 b0 H0.
    destruct (Nat.eq_dec v0 v) as [-> | Hneq].
    + rewrite B.nth_error_list_set_eq in H0 by exact Hv_lt.
      inversion H0; subst b0; clear H0.
      unfold B.eval_lit in Heval; simpl in Heval.
      destruct (rho v), b; simpl in *; try discriminate; reflexivity.
    + rewrite B.nth_error_list_set_neq in H0 by lia.
      apply Hext. exact H0.
Qed.

(* Theorem 3a: Zero-Copy Failed-Literal Probing Soundness (fl-local cands) *)
Theorem rpilot_fl_probe_sound : forall s0 s_m s_ass ops sn s_neg l,
  U.wf_uboard s0 ->
  U.ustep_fwd s0 U.UO_Mark = Some s_m ->
  U.ustep_fwd s_m (U.UO_Assign (fst l) (snd l)) = Some s_ass ->
  U.no_umark ops ->
  ValidUTrace s_ass ops sn ->
  (forall rho, ~ U.usat_state rho sn) ->
  U.ustep_fwd s0 (U.UO_Assign (fst (B.neg_lit l)) (snd (B.neg_lit l))) = Some s_neg ->
  U.unwind_uboard_to_mark sn = Some s0 /\
  (forall rho, U.usat_state rho s0 <-> U.usat_state rho s_neg).
Proof.
  intros s0 s_m s_ass ops sn s_neg l Hwf0 Hmark Hass Hnomark Htr Hunsat Hneg.
  assert (Hsteps : U.usteps_fwd s_ass ops = Some sn).
  { clear - Htr. induction Htr; simpl; [reflexivity |]. rewrite H0. exact IHHtr. }
  assert (Hsteps_m : U.usteps_fwd s_m (U.UO_Assign (fst l) (snd l) :: ops) = Some sn).
  { change (U.usteps_fwd s_m (U.UO_Assign (fst l) (snd l) :: ops)) with (match U.ustep_fwd s_m (U.UO_Assign (fst l) (snd l)) with Some s1 => U.usteps_fwd s1 ops | None => None end). rewrite Hass. exact Hsteps. }
  assert (Hnomark' : U.no_umark (U.UO_Assign (fst l) (snd l) :: ops)).
  { constructor; [discriminate | exact Hnomark]. }
  split.
  - eapply U.uboard_scope_unwind_exact; eassumption.
  - intro rho.
    rewrite (uboard_assume_sem s0 (B.neg_lit l) s_neg rho Hwf0 Hneg).
    split; [| intros [Hsat _]; exact Hsat].
    intro Hsat0. split; [exact Hsat0 |].
    destruct (B.eval_lit rho l) eqn:Hl.
    + exfalso.
      assert (Hwf_m : U.wf_uboard s_m) by (eapply uboard_step_wf; eassumption).
      assert (Hwf_ass : U.wf_uboard s_ass) by (eapply uboard_step_wf; eassumption).
      assert (Hsat_m : U.usat_state rho s_m).
      { apply (U.uboard_valid_op_equiv s0 U.UO_Mark s_m Hwf0 (U.VUO_Mark s0) Hmark rho). exact Hsat0. }
      assert (Hsat_ass : U.usat_state rho s_ass).
      { apply (uboard_assume_sem s_m l s_ass rho Hwf_m Hass). split; [exact Hsat_m | exact Hl]. }
      apply (Hunsat rho).
      apply (valid_utrace_equiv s_ass ops sn Hwf_ass Htr rho). exact Hsat_ass.
    + unfold B.eval_lit, B.neg_lit in *; simpl in *.
      destruct (rho (fst l)), (snd l); simpl in *; try discriminate; reflexivity.
Qed.

(* Theorem 3b: RUP Clause Addition Soundness (add-clause --rup / res-pair / hbr) *)
Theorem rpilot_rup_add_sound : forall s C s',
  U.wf_uboard s ->
  (forall rho, U.usat_state rho s -> B.sat_clause rho C) ->
  U.ustep_fwd s (U.UO_DerAdd C) = Some s' ->
  U.ustep_bwd s' = Some s /\
  (forall rho, U.usat_state rho s <-> U.usat_state rho s').
Proof.
  intros s C s' Hwf Hent Hadd.
  split.
  - eapply U.uboard_step_roundtrip; eassumption.
  - intro rho.
    eapply U.uboard_valid_op_equiv; [exact Hwf | apply U.VUO_DerAdd_Implied; exact Hent | exact Hadd].
Qed.

(* Theorem 3c: Zero-Helper-Variable Symmetry Breaking Soundness (sym-break mode=compact) *)
Theorem rpilot_sym_break_equisat : forall s C s',
  U.wf_uboard s ->
  ((exists rho, U.usat_state rho s) -> (exists rho, U.usat_state rho s /\ B.sat_clause rho C)) ->
  U.ustep_fwd s (U.UO_DerAdd C) = Some s' ->
  U.ustep_bwd s' = Some s /\
  ((exists rho, U.usat_state rho s) <-> (exists rho, U.usat_state rho s')).
Proof.
  intros s C s' Hwf Hsym Hadd.
  split.
  - eapply U.uboard_step_roundtrip; eassumption.
  - unfold U.ustep_fwd in Hadd.
    destruct (U.ub_free_cl s); [discriminate |].
    destruct (length C <=? U.ub_free_lits s); [| discriminate].
    inversion Hadd; subst s'; clear Hadd.
    split.
    + intros Hsat. destruct (Hsym Hsat) as [rho [Hs Hc]].
      exists rho. destruct Hs as [H1 [H2 H3]].
      repeat split; try assumption.
      unfold U.usat_der in *; simpl in *.
      constructor; [unfold B.slice_front; simpl; rewrite firstn_all; exact Hc | exact H3].
    + intros [rho [H1 [H2 H3]]].
      exists rho. repeat split; try assumption.
      unfold U.usat_der in *; simpl in *.
      inversion H3; assumption.
Qed.

(* Theorem 3d: Exhaustive OR-Partition Soundness (split / choicesplit / cubesplit / clausesplit) *)
Fixpoint uboard_assume_cube (s : U.UBoard) (K : list B.Lit) : option U.UBoard :=
  match K with
  | [] => Some s
  | l :: rest =>
      match U.ustep_fwd s (U.UO_Assign (fst l) (snd l)) with
      | Some s1 => uboard_assume_cube s1 rest
      | None => None
      end
  end.

Lemma uboard_assume_cube_sem : forall K s s' rho,
  U.wf_uboard s ->
  uboard_assume_cube s K = Some s' ->
  (U.usat_state rho s' <->
   U.usat_state rho s /\ (forall l, In l K -> B.eval_lit rho l = true)).
Proof.
  induction K as [| l rest IH]; intros s s' rho Hwf Hcube.
  - simpl in Hcube. inversion Hcube; subst s'.
    split; [intro H; split; [exact H | intros ? []] | intros [H _]; exact H].
  - cbn [uboard_assume_cube] in Hcube.
    destruct (U.ustep_fwd s (U.UO_Assign (fst l) (snd l))) as [s1 |] eqn:Hs1; [| discriminate].
    assert (Hwf1 : U.wf_uboard s1) by (eapply uboard_step_wf; eassumption).
    rewrite (IH s1 s' rho Hwf1 Hcube).
    rewrite (uboard_assume_sem s l s1 rho Hwf Hs1).
    split.
    + intros [[Hs Hl] Hrest]. split; [exact Hs |].
      intros x [-> | Hin]; [exact Hl | apply Hrest; exact Hin].
    + intros [Hs Hall]. split; [split; [exact Hs | apply Hall; left; reflexivity] |].
      intros x Hin. apply Hall. right. exact Hin.
Qed.

Theorem rpilot_or_partition_sound : forall s Ks,
  U.wf_uboard s ->
  (forall rho, U.usat_state rho s ->
     exists K, In K Ks /\ (forall l, In l K -> B.eval_lit rho l = true)) ->
  (forall K, In K Ks -> exists sK, uboard_assume_cube s K = Some sK) ->
  ((exists rho, U.usat_state rho s) <->
   (exists K sK, In K Ks /\ uboard_assume_cube s K = Some sK /\
                 exists rho, U.usat_state rho sK)).
Proof.
  intros s Ks Hwf Hexh Hdef.
  split.
  - intros [rho Hsat].
    destruct (Hexh rho Hsat) as [K [Hin Hall]].
    destruct (Hdef K Hin) as [sK HsK].
    exists K, sK. repeat split; try assumption.
    exists rho. apply (uboard_assume_cube_sem K s sK rho Hwf HsK).
    split; assumption.
  - intros [K [sK [_ [HsK [rho HsatK]]]]].
    exists rho.
    apply (uboard_assume_cube_sem K s sK rho Hwf HsK). exact HsatK.
Qed.
