(* ========================================================================= *)
(* ReversibleBVE.v — Phase 2: Dual-Trail Reversible Bounded Variable         *)
(*                   Elimination (BVE) on TwoSidedBlackboard                 *)
(*                                                                           *)
(* Architecture:                                                             *)
(*   Couples `TwoSidedBlackboard.Board` (original clauses, hidden in-place   *)
(*   via `R_HideClause`) with a fixed-budget derived-clause arena            *)
(*   (`bb_derived`, `bb_der_hidden`, `bb_free_cl`, `bb_free_lits`) and a     *)
(*   second ("dual") BVE undo trail (`bb_trail`, `bb_free_frames`).          *)
(*                                                                           *)
(* Core Theorems (0 Axioms, 0 Admitted):                                     *)
(*   1. Exact Invertibility:  `bve_step_roundtrip` proves exact Leibniz      *)
(*      round-trip (`bve_step_fwd s x = Some s' -> bve_step_bwd s' = Some s`) *)
(*      across both original-board hides and derived-clause hides/additions. *)
(*   2. Four-Channel Mass Conservation & Non-Growing Clause Bound:           *)
(*      `bve_step_conserves_mass` conserves `B.chalk_mass`, derived clause   *)
(*      slots, derived literal slots, and dual-trail frames individually,    *)
(*      while `bve_active_clauses s' <= bve_active_clauses s` enforces       *)
(*      strictly bounded BVE (`|R| <= |P| + |N|`).                           *)
(*   3. SoundRewrite Bridge (`BlackboardSpec.v` contract):                   *)
(*      `bve_step_sound_rewrite` proves `B.SoundRewrite` with an explicit    *)
(*      executable model-reconstruction witness `lift_bve`.                  *)
(*   4. Multi-Step Composition:                                              *)
(*      `bve_multi_step_all` composes exact round-trip, linear-space mass    *)
(*      conservation, non-increasing active clause count, and `SoundRewrite` *)
(*      for arbitrary multi-variable elimination sequences.                  *)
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
(* 1. Clause-Level Primitives: Literal Membership, Removal, Tautology, Res   *)
(* ========================================================================= *)

Definition contains_lit (l : B.Lit) (cl : list B.Lit) : bool :=
  existsb (B.lit_eqb l) cl.

Definition remove_lit (l : B.Lit) (cl : list B.Lit) : list B.Lit :=
  filter (fun y => negb (B.lit_eqb l y)) cl.

Definition is_tautology (cl : list B.Lit) : bool :=
  existsb (fun l => contains_lit (B.neg_lit l) cl) cl.

Definition mentions_var (x : B.Var) (cl : list B.Lit) : bool :=
  contains_lit (x, true) cl || contains_lit (x, false) cl.

Definition resolve_pair (x : B.Var) (cp cn : list B.Lit) : list B.Lit :=
  remove_lit (x, true) cp ++ remove_lit (x, false) cn.

Definition resolvents_for (x : B.Var) (cp : list B.Lit) (neg_cls : list (list B.Lit))
  : list (list B.Lit) :=
  filter (fun r => negb (is_tautology r)) (map (resolve_pair x cp) neg_cls).

Definition resolvents (x : B.Var) (pos_cls neg_cls : list (list B.Lit))
  : list (list B.Lit) :=
  flat_map (fun cp => resolvents_for x cp neg_cls) pos_cls.

Definition total_lits (cls : list (list B.Lit)) : nat :=
  B.sum_by (@length B.Lit) cls.

Lemma total_lits_app : forall xs ys,
  total_lits (xs ++ ys) = total_lits xs + total_lits ys.
Proof.
  intros xs ys. apply B.sum_by_app.
Qed.

Lemma contains_lit_true_iff : forall l cl,
  contains_lit l cl = true <-> In l cl.
Proof.
  intros l cl. unfold contains_lit. rewrite existsb_exists.
  split.
  - intros [y [Hin Heq]]. apply B.lit_eqb_eq in Heq. subst. exact Hin.
  - intro Hin. exists l. split; [exact Hin | apply B.lit_eqb_eq; reflexivity].
Qed.

Lemma in_remove_lit_iff : forall l y cl,
  In y (remove_lit l cl) <-> In y cl /\ y <> l.
Proof.
  intros l y cl. unfold remove_lit. rewrite filter_In, negb_true_iff.
  split.
  - intros [Hin Hneq]. split; [exact Hin |].
    intro Heq; subst.
    pose proof (proj2 (B.lit_eqb_eq l l) eq_refl) as Ht. congruence.
  - intros [Hin Hneq]. split; [exact Hin |].
    destruct (B.lit_eqb l y) eqn:E; [| reflexivity].
    apply B.lit_eqb_eq in E. congruence.
Qed.

Lemma is_tautology_sat : forall cl rho,
  is_tautology cl = true ->
  B.sat_clause rho cl.
Proof.
  intros cl rho Ht. unfold is_tautology in Ht.
  rewrite existsb_exists in Ht. destruct Ht as [l [Hinl Hneg]].
  apply contains_lit_true_iff in Hneg.
  unfold B.sat_clause. rewrite Exists_exists.
  destruct (B.eval_lit rho l) eqn:El.
  - exists l. auto.
  - exists (B.neg_lit l). split; [exact Hneg |].
    rewrite B.eval_neg_lit, El. reflexivity.
Qed.

Lemma in_resolvents_iff : forall x pos_cls neg_cls r,
  In r (resolvents x pos_cls neg_cls) <->
  exists cp cn, In cp pos_cls /\ In cn neg_cls /\
    r = resolve_pair x cp cn /\ is_tautology r = false.
Proof.
  intros x pos_cls neg_cls r. unfold resolvents, resolvents_for.
  rewrite in_flat_map. split.
  - intros [cp [Hcp Hr]]. rewrite filter_In, in_map_iff, negb_true_iff in Hr.
    destruct Hr as [[cn [Heq Hcn]] Hnt].
    exists cp, cn. repeat split; auto.
  - intros [cp [cn [Hcp [Hcn [-> Hnt]]]]].
    exists cp. split; [exact Hcp |].
    rewrite filter_In, in_map_iff, negb_true_iff.
    split; [exists cn; auto | exact Hnt].
Qed.

(* ========================================================================= *)
(* 2. Semantic BVE Soundness & Executable Model Reconstruction (`lift_bve`)  *)
(* ========================================================================= *)

Definition lift_bve (x : B.Var) (pos_cls : list (list B.Lit)) (rho : B.Env) : B.Env :=
  let pos_ok :=
    forallb (fun cp => existsb (B.eval_lit rho) (remove_lit (x, true) cp)) pos_cls in
  fun v => if Nat.eqb v x then negb pos_ok else rho v.

Lemma eval_lit_update_neq : forall rho x b l,
  fst l <> x ->
  B.eval_lit (fun v => if Nat.eqb v x then b else rho v) l = B.eval_lit rho l.
Proof.
  intros rho x b [v s] Hne. unfold B.eval_lit; simpl in *.
  rewrite (proj2 (Nat.eqb_neq v x) Hne). reflexivity.
Qed.

Theorem bve_sound_rewrite_core : forall x F Rest Pos Neg,
  (forall cl, In cl F ->
    (In cl Rest /\ mentions_var x cl = false) \/
    (In cl Pos /\ In (x, true) cl) \/
    (In cl Neg /\ In (x, false) cl)) ->
  (forall cl, In cl Rest -> In cl F /\ mentions_var x cl = false) ->
  (forall cl, In cl Pos -> In cl F /\ In (x, true) cl) ->
  (forall cl, In cl Neg -> In cl F /\ In (x, false) cl) ->
  B.SoundRewrite F (resolvents x Pos Neg ++ Rest) (lift_bve x Pos).
Proof.
  intros x F Rest Pos Neg Hcov Hrest Hpos Hneg.
  split.
  - (* Backward direction: model of `resolvents ++ Rest` lifts to model of `F` *)
    intros rho Hsat'.
    unfold B.sat_cnf in *. rewrite Forall_forall in *.
    unfold lift_bve.
    set (pos_ok := forallb (fun cp => existsb (B.eval_lit rho) (remove_lit (x, true) cp)) Pos).
    set (rho' := fun v => if Nat.eqb v x then negb pos_ok else rho v).
    assert (Hsat_rest : forall cl, In cl Rest -> B.sat_clause rho' cl).
    { intros cl Hcl.
      destruct (Hrest cl Hcl) as [_ Hnm].
      assert (Hsat_cl : B.sat_clause rho cl)
        by (apply Hsat'; apply in_or_app; right; exact Hcl).
      unfold B.sat_clause in *; rewrite Exists_exists in *.
      destruct Hsat_cl as [l [Hinl Hl]].
      exists l. split; [exact Hinl |].
      assert (Hne : fst l <> x).
      { intro Heq. destruct l as [v [|]]; simpl in Heq; subst;
          unfold mentions_var in Hnm; rewrite orb_false_iff in Hnm;
          destruct Hnm as [Hnt Hnf].
        - pose proof (proj2 (contains_lit_true_iff (x, true) cl) Hinl) as Ht. congruence.
        - pose proof (proj2 (contains_lit_true_iff (x, false) cl) Hinl) as Hf. congruence. }
      unfold rho'. rewrite eval_lit_update_neq by exact Hne. exact Hl. }
    destruct pos_ok eqn:Eok.
    + (* pos_ok = true -> rho' x = false *)
      intros cl Hcl. destruct (Hcov cl Hcl) as [[Hr _] | [[Hp Hxt] | [Hn Hxf]]].
      * exact (Hsat_rest cl Hr).
      * (* cl in Pos: satisfied via some l in remove_lit (x, true) cl *)
        unfold pos_ok in Eok. rewrite forallb_forall in Eok.
        specialize (Eok cl Hp). rewrite existsb_exists in Eok.
        destruct Eok as [l [Hinl Hl]].
        apply in_remove_lit_iff in Hinl. destruct Hinl as [Hincl Hne_lit].
        unfold B.sat_clause; rewrite Exists_exists.
        exists l. split; [exact Hincl |].
        destruct (Nat.eq_dec (fst l) x) as [Hx | Hne].
        -- destruct l as [v [|]]; simpl in Hx; subst; [contradiction |].
           unfold B.eval_lit, rho'; simpl. rewrite Nat.eqb_refl. reflexivity.
        -- unfold rho'. rewrite eval_lit_update_neq by exact Hne. exact Hl.
      * (* cl in Neg: satisfied directly by (x, false) since rho' x = false *)
        unfold B.sat_clause; rewrite Exists_exists.
        exists (x, false). split; [exact Hxf |].
        unfold B.eval_lit, rho'; simpl. rewrite Nat.eqb_refl. reflexivity.
    + (* pos_ok = false -> rho' x = true *)
      (* Extract witness `cp0 in Pos` whose `remove_lit (x, true) cp0` is all false under `rho` *)
      assert (Hwit : exists cp0, In cp0 Pos /\
        forall l, In l (remove_lit (x, true) cp0) -> B.eval_lit rho l = false).
      { unfold pos_ok in Eok.
        clear - Eok. induction Pos as [| cp rest IH]; simpl in Eok; [discriminate |].
        apply andb_false_iff in Eok. destruct Eok as [Hf | Hr].
        - exists cp. split; [left; reflexivity |].
          intros l Hinl. destruct (B.eval_lit rho l) eqn:El; [| reflexivity].
          assert (Ht : existsb (B.eval_lit rho) (remove_lit (x, true) cp) = true)
            by (rewrite existsb_exists; exists l; auto).
          congruence.
        - destruct (IH Hr) as [cp0 [Hinc Hfl]].
          exists cp0. split; [right; exact Hinc | exact Hfl]. }
      destruct Hwit as [cp0 [Hcp0 Hcp0_false]].
      intros cl Hcl. destruct (Hcov cl Hcl) as [[Hr _] | [[Hp Hxt] | [Hn Hxf]]].
      * exact (Hsat_rest cl Hr).
      * (* cl in Pos: satisfied directly by (x, true) since rho' x = true *)
        unfold B.sat_clause; rewrite Exists_exists.
        exists (x, true). split; [exact Hxt |].
        unfold B.eval_lit, rho'; simpl. rewrite Nat.eqb_refl. reflexivity.
      * (* cl in Neg: resolve with cp0 to find a true literal in remove_lit (x, false) cl *)
        set (r := resolve_pair x cp0 cl).
        assert (Hsat_r : B.sat_clause rho r).
        { destruct (is_tautology r) eqn:Etaut.
          - apply is_tautology_sat. exact Etaut.
          - apply Hsat'. apply in_or_app. left.
            apply in_resolvents_iff. exists cp0, cl. auto. }
        unfold B.sat_clause in Hsat_r; rewrite Exists_exists in Hsat_r.
        destruct Hsat_r as [l [Hinr Hl]].
        unfold r, resolve_pair in Hinr. apply in_app_or in Hinr.
        destruct Hinr as [Hinp | Hinn].
        -- pose proof (Hcp0_false l Hinp) as Hf. congruence.
        -- apply in_remove_lit_iff in Hinn. destruct Hinn as [Hincl Hne_lit].
           unfold B.sat_clause; rewrite Exists_exists.
           exists l. split; [exact Hincl |].
           destruct (Nat.eq_dec (fst l) x) as [Hx | Hne].
           ++ destruct l as [v [|]]; simpl in Hx; subst; [| contradiction].
              unfold B.eval_lit, rho'; simpl. rewrite Nat.eqb_refl. reflexivity.
           ++ unfold rho'. rewrite eval_lit_update_neq by exact Hne. exact Hl.
  - (* Forward direction: any model `rho` of `F` already satisfies `resolvents ++ Rest` *)
    intros [rho Hsat]. exists rho.
    unfold B.sat_cnf in *; rewrite Forall_forall in *.
    intros cl Hcl. apply in_app_or in Hcl. destruct Hcl as [Hres | Hrst].
    + apply in_resolvents_iff in Hres. destruct Hres as [cp [cn [Hcp [Hcn [-> _]]]]].
      destruct (Hpos cp Hcp) as [HcpF _].
      destruct (Hneg cn Hcn) as [HcnF _].
      destruct (rho x) eqn:Erx.
      * (* rho x = true -> (x, false) is false, so cn has another true lit *)
        pose proof (Hsat cn HcnF) as Hsat_cn.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat_cn as [l [Hinl Hl]].
        exists l. split; [| exact Hl].
        unfold resolve_pair. apply in_or_app; right.
        apply in_remove_lit_iff. split; [exact Hinl |].
        intro Heq; subst. unfold B.eval_lit in Hl; simpl in Hl. rewrite Erx in Hl. discriminate.
      * (* rho x = false -> (x, true) is false, so cp has another true lit *)
        pose proof (Hsat cp HcpF) as Hsat_cp.
        unfold B.sat_clause in *; rewrite Exists_exists in *.
        destruct Hsat_cp as [l [Hinl Hl]].
        exists l. split; [| exact Hl].
        unfold resolve_pair. apply in_or_app; left.
        apply in_remove_lit_iff. split; [exact Hinl |].
        intro Heq; subst. unfold B.eval_lit in Hl; simpl in Hl. rewrite Erx in Hl. discriminate.
    + destruct (Hrest cl Hrst) as [HclF _]. exact (Hsat cl HclF).
Qed.

(* ========================================================================= *)
(* 3. Reversible Indexed List Removal/Insertion (`remove_at` / `insert_at`)  *)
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

Lemma total_lits_remove_at : forall cls i cl cls',
  remove_at cls i = Some (cl, cls') ->
  total_lits cls' + length cl = total_lits cls.
Proof.
  intros cls i cl cls' Hrem. unfold remove_at in Hrem.
  destruct (nth_error cls i) as [v |] eqn:Ev; [| discriminate].
  injection Hrem as Heqv Heqcls; subst.
  change (match cls with [] => [] | _ :: l => skipn i l end) with (skipn (S i) cls) in *.
  pose proof (B.list_split_nth_error cls i cl Ev) as Hsplit.
  rewrite Hsplit at 3. unfold total_lits.
  rewrite !B.sum_by_app. simpl. lia.
Qed.

(* ========================================================================= *)
(* 4. Dual-Trail BVE Board State & Four-Channel Mass Conservation            *)
(* ========================================================================= *)

Record BVEFrame := mkBVEFrame {
  bf_var        : B.Var;
  bf_orig_hid   : nat;
  bf_der_hid    : nat;
  bf_der_added  : nat;
}.

Record BVEBoard := mkBVEBoard {
  bb_orig        : B.Board;
  bb_derived     : list (list B.Lit);
  bb_der_hidden  : list (nat * list B.Lit);
  bb_free_cl     : nat;
  bb_free_lits   : nat;
  bb_trail       : list BVEFrame;
  bb_free_frames : nat;
}.

Definition wf_bve (s : BVEBoard) : Prop :=
  B.wf_board (bb_orig s).

Definition bve_active_cnf (s : BVEBoard) : list (list B.Lit) :=
  bb_derived s ++ B.front_cnf (bb_orig s).

Definition bve_active_clauses (s : BVEBoard) : nat :=
  length (bb_derived s) + B.b_active (bb_orig s).

(* Four individually conserved channels: *)
Definition bve_clause_mass (s : BVEBoard) : nat :=
  length (bb_derived s) + length (bb_der_hidden s) + bb_free_cl s.

Definition bve_lit_mass (s : BVEBoard) : nat :=
  total_lits (bb_derived s) + total_lits (map snd (bb_der_hidden s)) + bb_free_lits s.

Definition bve_frame_mass (s : BVEBoard) : nat :=
  length (bb_trail s) + bb_free_frames s.

Definition bve_mass (s : BVEBoard) : nat :=
  B.chalk_mass (bb_orig s) + bve_clause_mass s + bve_lit_mass s + bve_frame_mass s.

Definition init_bve (F : list (list B.Lit)) (S_marks C_cap L_cap F_cap : nat) : BVEBoard :=
  mkBVEBoard (B.init_board F S_marks) [] [] C_cap L_cap [] F_cap.

Lemma init_bve_wf : forall F S C L Fr, wf_bve (init_bve F S C L Fr).
Proof.
  intros. apply B.init_board_wf.
Qed.

Lemma init_bve_cnf : forall F S C L Fr,
  bve_active_cnf (init_bve F S C L Fr) = F.
Proof.
  intros. unfold bve_active_cnf, init_bve; simpl. apply B.init_board_front.
Qed.

(* ========================================================================= *)
(* 5. Scanning & Hiding Occurrences of `x` in `bb_orig` and `bb_derived`     *)
(* ========================================================================= *)

Fixpoint find_orig_mention (x : B.Var) (cs : list B.ClauseSlice) (cid : nat)
  : option (nat * list B.Lit) :=
  match cs with
  | [] => None
  | c :: rest =>
      let fl := B.slice_front c in
      if mentions_var x fl then Some (cid, fl)
      else find_orig_mention x rest (S cid)
  end.

Lemma find_orig_mention_some : forall x cs base cid fl,
  find_orig_mention x cs base = Some (cid, fl) ->
  base <= cid /\
  exists c, nth_error cs (cid - base) = Some c /\
            B.slice_front c = fl /\
            mentions_var x fl = true.
Proof.
  induction cs as [| c rest IH]; intros base cid fl H; simpl in H; [discriminate |].
  destruct (mentions_var x (B.slice_front c)) eqn:Em.
  - injection H as <- <-. split; [lia |].
    rewrite Nat.sub_diag. simpl. exists c. auto.
  - destruct (IH (S base) cid fl H) as [Hle [c' [Hc' [Hfl Hmc]]]].
    split; [lia |]. exists c'.
    replace (cid - base) with (S (cid - S base)) by lia. simpl. auto.
Qed.

Lemma find_orig_mention_none : forall x cs base,
  find_orig_mention x cs base = None ->
  forall c, In c cs -> mentions_var x (B.slice_front c) = false.
Proof.
  induction cs as [| c rest IH]; intros base H c0 Hin; simpl in *; [contradiction |].
  destruct (mentions_var x (B.slice_front c)) eqn:Em; [discriminate |].
  destruct Hin as [<- | Hinr]; [exact Em | exact (IH (S base) H c0 Hinr)].
Qed.

Fixpoint hide_orig_fuel (fuel : nat) (x : B.Var) (b : B.Board)
  : B.Board * list B.Rule * list (list B.Lit) :=
  match fuel with
  | 0 => (b, [], [])
  | S fuel' =>
      match find_orig_mention x (firstn (B.b_active b) (B.b_clauses b)) 0 with
      | None => (b, [], [])
      | Some (cid, fl) =>
          match B.step_fwd b (B.R_HideClause cid) with
          | None => (b, [], [])
          | Some b1 =>
              let '(b2, rs, cls) := hide_orig_fuel fuel' x b1 in
              (b2, B.R_HideClause cid :: rs, fl :: cls)
          end
      end
  end.

Definition hide_orig_mentions (x : B.Var) (b : B.Board)
  : B.Board * list B.Rule * list (list B.Lit) :=
  hide_orig_fuel (B.b_active b) x b.

(* Helper: front_cnf after `R_HideClause cid` drops `slice_front c` and keeps the rest *)
Lemma hide_clause_front_iff : forall b cid c b',
  B.wf_board b ->
  cid < B.b_active b ->
  nth_error (B.b_clauses b) cid = Some c ->
  B.step_fwd b (B.R_HideClause cid) = Some b' ->
  (forall cl, In cl (B.front_cnf b) <-> (cl = B.slice_front c \/ In cl (B.front_cnf b'))) /\
  B.b_active b' + 1 = B.b_active b.
Proof.
  intros [cs act tr fr] cid c b' [Hact _] Hcid Ec Hfwd.
  simpl in *. rewrite (proj2 (Nat.ltb_lt _ _) Hcid) in Hfwd.
  injection Hfwd as <-. simpl. split; [| lia].
  intro cl. unfold B.front_cnf; simpl.
  rewrite !in_map_iff. split.
  - intros [c0 [<- Hin0]].
    apply In_nth_error in Hin0. destruct Hin0 as [k Hk].
    assert (Hkl : k < act)
      by (rewrite <- (firstn_length_le cs Hact); apply nth_error_Some; congruence).
    rewrite B.nth_error_firstn_lt in Hk by exact Hkl.
    destruct (Nat.eq_dec k cid) as [-> | Hne].
    + left. rewrite Ec in Hk; injection Hk as ->. reflexivity.
    + right. exists c0. split; [reflexivity |].
      destruct (Nat.eq_dec k (act - 1)) as [-> | Hne2].
      * apply (nth_error_In _ cid).
        rewrite B.nth_error_firstn_lt by lia.
        rewrite B.nth_error_list_swap_i by lia. exact Hk.
      * apply (nth_error_In _ k).
        rewrite B.nth_error_firstn_lt by lia.
        rewrite B.nth_error_list_swap_other by lia. exact Hk.
  - intros [-> | [c0 [<- Hin0]]].
    + exists c. split; [reflexivity |].
      apply (nth_error_In _ cid).
      rewrite B.nth_error_firstn_lt by exact Hcid. exact Ec.
    + apply In_nth_error in Hin0. destruct Hin0 as [k Hk].
      assert (Hlen_sw : length (firstn (act - 1) (B.list_swap cs cid (act - 1))) = act - 1)
        by (apply firstn_length_le; rewrite B.list_swap_length; lia).
      assert (Hkl : k < act - 1) by (rewrite <- Hlen_sw; apply nth_error_Some; congruence).
      rewrite B.nth_error_firstn_lt in Hk by exact Hkl.
      exists c0. split; [reflexivity |].
      destruct (Nat.eq_dec k cid) as [-> | Hne].
      * rewrite B.nth_error_list_swap_i in Hk by lia.
        apply (nth_error_In _ (act - 1)).
        rewrite B.nth_error_firstn_lt by lia. exact Hk.
      * rewrite B.nth_error_list_swap_other in Hk by lia.
        apply (nth_error_In _ k).
        rewrite B.nth_error_firstn_lt by lia. exact Hk.
Qed.

Lemma hide_orig_fuel_spec : forall fuel x b b' rs cls,
  B.wf_board b ->
  B.b_active b <= fuel ->
  hide_orig_fuel fuel x b = (b', rs, cls) ->
  B.steps_fwd b rs = Some b' /\
  length rs = length cls /\
  B.b_active b' + length cls = B.b_active b /\
  Forall (fun cl => mentions_var x cl = true) cls /\
  Forall (fun cl => mentions_var x cl = false) (B.front_cnf b') /\
  (forall cl, In cl (B.front_cnf b) <-> (In cl cls \/ In cl (B.front_cnf b'))).
Proof.
  induction fuel as [| fuel' IH]; intros x b b' rs cls Hwf Hact Hhide; cbn [hide_orig_fuel] in Hhide.
  - injection Hhide as <- <- <-.
    assert (Hz : B.b_active b = 0) by lia.
    split; [reflexivity | split; [reflexivity | split; [simpl; lia |
    split; [constructor | split]]]].
    + unfold B.front_cnf. rewrite Hz. simpl. constructor.
    + intro cl. simpl. tauto.
  - destruct (find_orig_mention x (firstn (B.b_active b) (B.b_clauses b)) 0)
      as [[cid fl] |] eqn:Efind.
    + destruct (find_orig_mention_some _ _ _ _ _ Efind) as [_ [c [Hc [Hfl Hm]]]].
      rewrite Nat.sub_0_r in Hc.
      assert (Hcid : cid < B.b_active b)
        by (rewrite <- (firstn_length_le (B.b_clauses b) (proj1 Hwf));
            apply nth_error_Some; congruence).
      rewrite B.nth_error_firstn_lt in Hc by exact Hcid.
      assert (Hstep : exists b1, B.step_fwd b (B.R_HideClause cid) = Some b1).
      { unfold B.step_fwd. rewrite (proj2 (Nat.ltb_lt _ _) Hcid). eexists; reflexivity. }
      destruct Hstep as [b1 Eb1]. rewrite Eb1 in Hhide.
      destruct (hide_orig_fuel fuel' x b1) as [[b2 rs2] cls2] eqn:Erec.
      injection Hhide as <- <- <-.
      pose proof (B.step_fwd_wf _ _ _ Hwf Eb1) as Hwf1.
      destruct (hide_clause_front_iff b cid c b1 Hwf Hcid Hc Eb1) as [Hiff1 Hact1].
      destruct (IH x b1 b2 rs2 cls2 Hwf1 ltac:(lia) Erec)
        as [Hst2 [Hlen2 [Hact2 [Hmc2 [Hnm2 Hiff2]]]]].
      split; [cbn [B.steps_fwd]; rewrite Eb1; exact Hst2 |
      split; [simpl; lia |
      split; [simpl; lia |
      split; [constructor; assumption |
      split; [exact Hnm2 |]]]]].
      intro cl. rewrite Hiff1, Hiff2, Hfl. simpl. intuition; subst; auto.
    + injection Hhide as <- <- <-.
      split; [reflexivity | split; [reflexivity | split; [simpl; lia |
      split; [constructor | split]]]].
      * unfold B.front_cnf. rewrite Forall_forall. intros cl Hin.
        apply in_map_iff in Hin. destruct Hin as [c [<- Hinc]].
        exact (find_orig_mention_none x _ 0 Efind c Hinc).
      * intro cl. simpl. tauto.
Qed.

(* Scanning and hiding occurrences of `x` in `bb_derived` *)
Fixpoint find_der_mention (x : B.Var) (cls : list (list B.Lit)) (idx : nat)
  : option nat :=
  match cls with
  | [] => None
  | cl :: rest =>
      if mentions_var x cl then Some idx
      else find_der_mention x rest (S idx)
  end.

Lemma find_der_mention_some : forall x cls base idx,
  find_der_mention x cls base = Some idx ->
  base <= idx /\
  exists cl, nth_error cls (idx - base) = Some cl /\ mentions_var x cl = true.
Proof.
  induction cls as [| cl rest IH]; intros base idx H; simpl in H; [discriminate |].
  destruct (mentions_var x cl) eqn:Em.
  - injection H as <-. split; [lia |]. rewrite Nat.sub_diag. simpl. exists cl. auto.
  - destruct (IH (S base) idx H) as [Hle [cl' [Hcl' Hm]]].
    split; [lia |]. exists cl'.
    replace (idx - base) with (S (idx - S base)) by lia. simpl. auto.
Qed.

Lemma find_der_mention_none : forall x cls base,
  find_der_mention x cls base = None ->
  forall cl, In cl cls -> mentions_var x cl = false.
Proof.
  induction cls as [| cl rest IH]; intros base H cl0 Hin; simpl in *; [contradiction |].
  destruct (mentions_var x cl) eqn:Em; [discriminate |].
  destruct Hin as [<- | Hinr]; [exact Em | exact (IH (S base) H cl0 Hinr)].
Qed.

Fixpoint hide_der_fuel (fuel : nat) (x : B.Var)
    (der : list (list B.Lit)) (hid : list (nat * list B.Lit))
  : list (list B.Lit) * list (nat * list B.Lit) * nat * list (list B.Lit) :=
  match fuel with
  | 0 => (der, hid, 0, [])
  | S fuel' =>
      match find_der_mention x der 0 with
      | None => (der, hid, 0, [])
      | Some idx =>
          match remove_at der idx with
          | None => (der, hid, 0, [])
          | Some (cl, der1) =>
              let '(der2, hid2, cnt, cls) := hide_der_fuel fuel' x der1 ((idx, cl) :: hid) in
              (der2, hid2, S cnt, cl :: cls)
          end
      end
  end.

Definition hide_der_mentions (x : B.Var)
    (der : list (list B.Lit)) (hid : list (nat * list B.Lit)) :=
  hide_der_fuel (length der) x der hid.

Fixpoint unhide_der_n (n : nat)
    (der : list (list B.Lit)) (hid : list (nat * list B.Lit))
  : option (list (list B.Lit) * list (nat * list B.Lit)) :=
  match n with
  | 0 => Some (der, hid)
  | S n' =>
      match hid with
      | [] => None
      | (idx, cl) :: rest =>
          match insert_at der idx cl with
          | Some der' => unhide_der_n n' der' rest
          | None => None
          end
      end
  end.

Lemma unhide_der_n_app : forall n1 n2 der hid der1 hid1,
  unhide_der_n n1 der hid = Some (der1, hid1) ->
  unhide_der_n (n1 + n2) der hid = unhide_der_n n2 der1 hid1.
Proof.
  induction n1 as [| n1' IH]; intros n2 der hid der1 hid1 H; simpl in *.
  - injection H as <- <-. reflexivity.
  - destruct hid as [| [idx cl] rest]; [discriminate |].
    destruct (insert_at der idx cl) as [der' |] eqn:Eins; [| discriminate].
    exact (IH n2 der' rest der1 hid1 H).
Qed.

Lemma hide_der_fuel_spec : forall fuel x der hid der' hid' cnt cls,
  length der <= fuel ->
  hide_der_fuel fuel x der hid = (der', hid', cnt, cls) ->
  unhide_der_n cnt der' hid' = Some (der, hid) /\
  cnt = length cls /\
  length der' + cnt = length der /\
  length hid' = length hid + cnt /\
  total_lits der' + total_lits (map snd hid') =
    total_lits der + total_lits (map snd hid) /\
  Forall (fun cl => mentions_var x cl = true) cls /\
  Forall (fun cl => mentions_var x cl = false) der' /\
  (forall cl, In cl der <-> (In cl cls \/ In cl der')).
Proof.
  induction fuel as [| fuel' IH]; intros x der hid der' hid' cnt cls Hlen Hhide; cbn [hide_der_fuel] in Hhide.
  - injection Hhide as <- <- <- <-.
    destruct der as [| c cs]; [| simpl in Hlen; lia].
    split; [reflexivity | split; [reflexivity | split; [lia | split; [lia | split; [lia | split; [constructor | split; [constructor | intro cl; simpl; tauto]]]]]]].
  - destruct (find_der_mention x der 0) as [idx |] eqn:Efind.
    + destruct (find_der_mention_some _ _ _ _ Efind) as [_ [cl [Hcl Hm]]].
      rewrite Nat.sub_0_r in Hcl.
      assert (Erem : remove_at der idx = Some (cl, firstn idx der ++ skipn (S idx) der))
        by (unfold remove_at; rewrite Hcl; reflexivity).
      rewrite Erem in Hhide.
      set (der1 := firstn idx der ++ skipn (S idx) der) in *.
      destruct (remove_insert_roundtrip der idx cl der1 Erem) as [Eins [Hlen1 Hiff1]].
      pose proof (total_lits_remove_at der idx cl der1 Erem) as Htl1.
      destruct (hide_der_fuel fuel' x der1 ((idx, cl) :: hid))
        as [[[der2 hid2] cnt2] cls2] eqn:Erec.
      injection Hhide as <- <- <- <-.
      destruct (IH x der1 ((idx, cl) :: hid) der2 hid2 cnt2 cls2 ltac:(lia) Erec)
        as [Hunh2 [Hcnt2 [Hdl2 [Hhl2 [Htl2 [Hmc2 [Hnm2 Hiff2]]]]]]].
      simpl in Hhl2, Htl2.
      split.
      * replace (S cnt2) with (cnt2 + 1) by lia.
        rewrite (unhide_der_n_app cnt2 1 der2 hid2 der1 ((idx, cl) :: hid) Hunh2).
        simpl. rewrite Eins. reflexivity.
      * split; [simpl; lia |
        split; [lia |
        split; [lia |
        split; [unfold total_lits in *; simpl in *; lia |
        split; [constructor; assumption |
        split; [exact Hnm2 |]]]]]].
        intro y. rewrite Hiff1, Hiff2. simpl. intuition; subst; auto.
    + injection Hhide as <- <- <- <-.
      split; [reflexivity | split; [reflexivity | split; [simpl; lia |
      split; [lia | split; [lia | split; [constructor | split]]]]]].
      * rewrite Forall_forall. intros cl Hin.
        exact (find_der_mention_none x der 0 Efind cl Hin).
      * intro cl; simpl; tauto.
Qed.

(* ========================================================================= *)
(* 6. Forward and Backward BVE Transitions (`bve_step_fwd` / `bve_step_bwd`) *)
(* ========================================================================= *)

Definition bve_step_fwd (s : BVEBoard) (x : B.Var) : option BVEBoard :=
  match bb_free_frames s with
  | 0 => None
  | S fr' =>
      let '(orig1, orig_rs, orig_cls) := hide_orig_mentions x (bb_orig s) in
      let '(der1, hid1, der_cnt, der_cls) :=
        hide_der_mentions x (bb_derived s) (bb_der_hidden s) in
      let all_x := orig_cls ++ der_cls in
      let pos_cls := filter (contains_lit (x, true)) all_x in
      let neg_cls := filter (contains_lit (x, false)) all_x in
      let res := resolvents x pos_cls neg_cls in
      let k_add := length res in
      let l_add := total_lits res in
      let k_orig := length orig_rs in
      if Nat.leb k_add (k_orig + der_cnt) then
        if Nat.leb k_add (bb_free_cl s) then
          if Nat.leb l_add (bb_free_lits s) then
            Some (mkBVEBoard
              orig1
              (res ++ der1)
              hid1
              (bb_free_cl s - k_add)
              (bb_free_lits s - l_add)
              (mkBVEFrame x k_orig der_cnt k_add :: bb_trail s)
              fr')
          else None
        else None
      else None
  end.

Definition bve_step_bwd (s : BVEBoard) : option BVEBoard :=
  match bb_trail s with
  | [] => None
  | mkBVEFrame _ k_orig k_der k_add :: rest =>
      if Nat.leb k_add (length (bb_derived s)) then
        let added := firstn k_add (bb_derived s) in
        let der_rem := skipn k_add (bb_derived s) in
        match unhide_der_n k_der der_rem (bb_der_hidden s) with
        | None => None
        | Some (der0, hid0) =>
            match B.steps_bwd (bb_orig s) k_orig with
            | None => None
            | Some orig0 =>
                Some (mkBVEBoard
                  orig0
                  der0
                  hid0
                  (bb_free_cl s + k_add)
                  (bb_free_lits s + total_lits added)
                  rest
                  (S (bb_free_frames s)))
            end
        end
      else None
  end.

Fixpoint bve_steps_fwd (s : BVEBoard) (xs : list B.Var) : option BVEBoard :=
  match xs with
  | [] => Some s
  | x :: rest =>
      match bve_step_fwd s x with
      | Some s' => bve_steps_fwd s' rest
      | None => None
      end
  end.

Fixpoint bve_steps_bwd (s : BVEBoard) (k : nat) : option BVEBoard :=
  match k with
  | 0 => Some s
  | S k' =>
      match bve_step_bwd s with
      | Some s' => bve_steps_bwd s' k'
      | None => None
      end
  end.

(* ========================================================================= *)
(* 7. Theorem 1: Exact Single-Step Leibniz Invertibility                     *)
(* ========================================================================= *)

Theorem bve_step_roundtrip : forall s x s',
  wf_bve s ->
  bve_step_fwd s x = Some s' ->
  bve_step_bwd s' = Some s.
Proof.
  intros [orig der hid fcl flit tr ffr] x s' Hwf Hfwd.
  unfold wf_bve in Hwf; simpl in Hwf.
  unfold bve_step_fwd in Hfwd; simpl in Hfwd.
  destruct ffr as [| fr']; [discriminate |].
  destruct (hide_orig_mentions x orig) as [[orig1 orig_rs] orig_cls] eqn:Eho.
  destruct (hide_der_mentions x der hid) as [[[der1 hid1] der_cnt] der_cls] eqn:Ehd.
  set (all_x := orig_cls ++ der_cls) in *.
  set (pos_cls := filter (contains_lit (x, true)) all_x) in *.
  set (neg_cls := filter (contains_lit (x, false)) all_x) in *.
  set (res := resolvents x pos_cls neg_cls) in *.
  destruct (Nat.leb_spec (length res) (length orig_rs + der_cnt)) as [Hbnd |]; [| discriminate].
  destruct (Nat.leb_spec (length res) fcl) as [Hfcl |]; [| discriminate].
  destruct (Nat.leb_spec (total_lits res) flit) as [Hflit |]; [| discriminate].
  injection Hfwd as <-.
  destruct (hide_orig_fuel_spec (B.b_active orig) x orig orig1 orig_rs orig_cls
              Hwf ltac:(lia) Eho) as [Hst_o _].
  destruct (B.multi_step_roundtrip_and_space orig_rs orig orig1 Hwf Hst_o)
    as [_ [Hbwd_o _]].
  destruct (hide_der_fuel_spec (length der) x der hid der1 hid1 der_cnt der_cls
              ltac:(lia) Ehd) as [Hunh_d _].
  unfold bve_step_bwd; simpl.
  destruct (Nat.leb_spec (length res) (length (res ++ der1))); [| rewrite len_append in *; lia].
  rewrite firstn_app_exact, skipn_app_exact.
  rewrite Hunh_d, Hbwd_o.
  f_equal. f_equal; lia.
Qed.

(* ========================================================================= *)
(* 8. Theorem 2: Four-Channel Conservation & Non-Growing Active Clauses      *)
(* ========================================================================= *)

Theorem bve_step_conserves_mass : forall s x s',
  wf_bve s ->
  bve_step_fwd s x = Some s' ->
  wf_bve s' /\
  B.chalk_mass (bb_orig s') = B.chalk_mass (bb_orig s) /\
  bve_clause_mass s' = bve_clause_mass s /\
  bve_lit_mass s' = bve_lit_mass s /\
  bve_frame_mass s' = bve_frame_mass s /\
  bve_mass s' = bve_mass s /\
  bve_active_clauses s' <= bve_active_clauses s /\
  length (B.b_clauses (bb_orig s')) = length (B.b_clauses (bb_orig s)) /\
  B.total_backing_lits (bb_orig s') = B.total_backing_lits (bb_orig s).
Proof.
  intros [orig der hid fcl flit tr ffr] x s' Hwf Hfwd.
  unfold wf_bve in Hwf; simpl in Hwf.
  unfold bve_step_fwd in Hfwd; simpl in Hfwd.
  destruct ffr as [| fr']; [discriminate |].
  destruct (hide_orig_mentions x orig) as [[orig1 orig_rs] orig_cls] eqn:Eho.
  destruct (hide_der_mentions x der hid) as [[[der1 hid1] der_cnt] der_cls] eqn:Ehd.
  set (all_x := orig_cls ++ der_cls) in *.
  set (pos_cls := filter (contains_lit (x, true)) all_x) in *.
  set (neg_cls := filter (contains_lit (x, false)) all_x) in *.
  set (res := resolvents x pos_cls neg_cls) in *.
  destruct (Nat.leb_spec (length res) (length orig_rs + der_cnt)) as [Hbnd |]; [| discriminate].
  destruct (Nat.leb_spec (length res) fcl) as [Hfcl |]; [| discriminate].
  destruct (Nat.leb_spec (total_lits res) flit) as [Hflit |]; [| discriminate].
  injection Hfwd as <-.
  destruct (hide_orig_fuel_spec (B.b_active orig) x orig orig1 orig_rs orig_cls
              Hwf ltac:(lia) Eho) as [Hst_o [Hlen_o [Hact_o _]]].
  destruct (B.multi_step_roundtrip_and_space orig_rs orig orig1 Hwf Hst_o)
    as [Hwf1 [_ [Hcl_o [Hlit_o Hcm_o]]]].
  destruct (hide_der_fuel_spec (length der) x der hid der1 hid1 der_cnt der_cls
              ltac:(lia) Ehd) as [_ [Hcnt_d [Hdl_d [Hhl_d [Htl_d _]]]]].
  unfold wf_bve, bve_mass, bve_clause_mass, bve_lit_mass, bve_frame_mass,
         bve_active_clauses; simpl.
  rewrite len_append, total_lits_app.
  split; [exact Hwf1 |
  split; [exact Hcm_o |
  split; [lia |
  split; [lia |
  split; [lia |
  split; [lia |
  split; [lia |
  split; [exact Hcl_o | exact Hlit_o]]]]]]]].
Qed.

(* ========================================================================= *)
(* 9. Theorem 3: `SoundRewrite` Bridge to `BlackboardSpec.v`                 *)
(* ========================================================================= *)

Theorem bve_step_sound_rewrite : forall s x s',
  wf_bve s ->
  bve_step_fwd s x = Some s' ->
  exists lift, B.SoundRewrite (bve_active_cnf s) (bve_active_cnf s') lift.
Proof.
  intros [orig der hid fcl flit tr ffr] x s' Hwf Hfwd.
  unfold wf_bve in Hwf; simpl in Hwf.
  unfold bve_step_fwd in Hfwd; simpl in Hfwd.
  destruct ffr as [| fr']; [discriminate |].
  destruct (hide_orig_mentions x orig) as [[orig1 orig_rs] orig_cls] eqn:Eho.
  destruct (hide_der_mentions x der hid) as [[[der1 hid1] der_cnt] der_cls] eqn:Ehd.
  set (all_x := orig_cls ++ der_cls) in *.
  set (pos_cls := filter (contains_lit (x, true)) all_x) in *.
  set (neg_cls := filter (contains_lit (x, false)) all_x) in *.
  set (res := resolvents x pos_cls neg_cls) in *.
  destruct (Nat.leb_spec (length res) (length orig_rs + der_cnt)) as [Hbnd |]; [| discriminate].
  destruct (Nat.leb_spec (length res) fcl) as [Hfcl |]; [| discriminate].
  destruct (Nat.leb_spec (total_lits res) flit) as [Hflit |]; [| discriminate].
  injection Hfwd as <-.
  destruct (hide_orig_fuel_spec (B.b_active orig) x orig orig1 orig_rs orig_cls
              Hwf ltac:(lia) Eho) as [_ [_ [_ [Hmo [Hnmo Hiffo]]]]].
  destruct (hide_der_fuel_spec (length der) x der hid der1 hid1 der_cnt der_cls
              ltac:(lia) Ehd) as [_ [_ [_ [_ [_ [Hmd [Hnmd Hiffd]]]]]]].
  exists (lift_bve x pos_cls).
  unfold bve_active_cnf; simpl.
  rewrite <- app_assoc.
  apply bve_sound_rewrite_core.
  - (* Cover: every clause in `der ++ front_cnf orig` is in Rest, Pos, or Neg *)
    intros cl Hin. apply in_app_or in Hin.
    assert (Hall : In cl (der1 ++ B.front_cnf orig1) \/ In cl all_x).
    { unfold all_x. destruct Hin as [Hd | Ho].
      - apply Hiffd in Hd. destruct Hd as [Hc | Hr]; [right | left]; apply in_or_app; auto.
      - apply Hiffo in Ho. destruct Ho as [Hc | Hr]; [right | left]; apply in_or_app; auto. }
    destruct Hall as [Hrst | Hx].
    + left. split; [exact Hrst |].
      apply in_app_or in Hrst. destruct Hrst as [Hr1 | Hr2].
      * exact (proj1 (Forall_forall _ _) Hnmd cl Hr1).
      * exact (proj1 (Forall_forall _ _) Hnmo cl Hr2).
    + right.
      assert (Hm : mentions_var x cl = true).
      { unfold all_x in Hx. apply in_app_or in Hx. destruct Hx as [Ho | Hd].
        - exact (proj1 (Forall_forall _ _) Hmo cl Ho).
        - exact (proj1 (Forall_forall _ _) Hmd cl Hd). }
      unfold mentions_var in Hm. apply orb_true_iff in Hm. destruct Hm as [Ht | Hf].
      * left. split.
        -- unfold pos_cls. apply filter_In. auto.
        -- apply contains_lit_true_iff. exact Ht.
      * right. split.
        -- unfold neg_cls. apply filter_In. auto.
        -- apply contains_lit_true_iff. exact Hf.
  - (* Rest subset of F and mentions_var = false *)
    intros cl Hcl. apply in_app_or in Hcl. destruct Hcl as [Hr1 | Hr2].
    + split; [apply in_or_app; left; apply Hiffd; right; exact Hr1 |
              exact (proj1 (Forall_forall _ _) Hnmd cl Hr1)].
    + split; [apply in_or_app; right; apply Hiffo; right; exact Hr2 |
              exact (proj1 (Forall_forall _ _) Hnmo cl Hr2)].
  - (* Pos subset of F and contains (x, true) *)
    intros cl Hcl. unfold pos_cls in Hcl. apply filter_In in Hcl. destruct Hcl as [Hx Ht].
    split; [| apply contains_lit_true_iff; exact Ht].
    unfold all_x in Hx. apply in_app_or in Hx. destruct Hx as [Ho | Hd].
    + apply in_or_app; right; apply Hiffo; left; exact Ho.
    + apply in_or_app; left; apply Hiffd; left; exact Hd.
  - (* Neg subset of F and contains (x, false) *)
    intros cl Hcl. unfold neg_cls in Hcl. apply filter_In in Hcl. destruct Hcl as [Hx Hf].
    split; [| apply contains_lit_true_iff; exact Hf].
    unfold all_x in Hx. apply in_app_or in Hx. destruct Hx as [Ho | Hd].
    + apply in_or_app; right; apply Hiffo; left; exact Ho.
    + apply in_or_app; left; apply Hiffd; left; exact Hd.
Qed.

(* ========================================================================= *)
(* 10. Theorem 4: Multi-Step BVE Composition (Round-Trip + Space + Sound)    *)
(* ========================================================================= *)

Lemma bve_steps_bwd_app : forall k1 k2 s0 s1,
  bve_steps_bwd s0 k1 = Some s1 ->
  bve_steps_bwd s0 (k1 + k2) = bve_steps_bwd s1 k2.
Proof.
  induction k1 as [| k1' IH]; intros k2 s0 s1 H; simpl in *.
  - injection H as <-. reflexivity.
  - destruct (bve_step_bwd s0) as [s' |] eqn:E; [| discriminate].
    exact (IH k2 s' s1 H).
Qed.

Theorem bve_multi_step_all : forall xs s0 sn,
  wf_bve s0 ->
  bve_steps_fwd s0 xs = Some sn ->
  wf_bve sn /\
  bve_steps_bwd sn (length xs) = Some s0 /\
  bve_mass sn = bve_mass s0 /\
  bve_active_clauses sn <= bve_active_clauses s0 /\
  length (bb_derived sn) + length (bb_der_hidden sn) <= bve_clause_mass s0 /\
  total_lits (bb_derived sn) + total_lits (map snd (bb_der_hidden sn)) <= bve_lit_mass s0 /\
  length (bb_trail sn) <= bve_frame_mass s0 /\
  exists lift, B.SoundRewrite (bve_active_cnf s0) (bve_active_cnf sn) lift.
Proof.
  induction xs as [| x rest IH]; intros s0 sn Hwf0 Hsteps; simpl in Hsteps.
  - injection Hsteps as <-.
    split; [exact Hwf0 |
    split; [reflexivity |
    split; [reflexivity |
    split; [lia |
    split; [unfold bve_clause_mass; lia |
    split; [unfold bve_lit_mass; lia |
    split; [unfold bve_frame_mass; lia |
    exists (fun r => r); apply B.sound_rewrite_id]]]]]]].
  - destruct (bve_step_fwd s0 x) as [s1 |] eqn:E1; [| discriminate].
    destruct (bve_step_conserves_mass s0 x s1 Hwf0 E1)
      as [Hwf1 [_ [Hcm1 [Hlm1 [Hfm1 [Hm1 [Hac1 _]]]]]]].
    pose proof (bve_step_roundtrip s0 x s1 Hwf0 E1) as Hinv1.
    destruct (bve_step_sound_rewrite s0 x s1 Hwf0 E1) as [lift1 Hsr1].
    destruct (IH s1 sn Hwf1 Hsteps)
      as [Hwfn [Hbwdn [Hmn [Hacn [Hcln [Hlitn [Htrn [lift2 Hsr2]]]]]]]].
    split; [exact Hwfn |
    split; [simpl length; replace (S (length rest)) with (length rest + 1) by lia;
            rewrite (bve_steps_bwd_app (length rest) 1 sn s1 Hbwdn);
            simpl; rewrite Hinv1; reflexivity |
    split; [lia |
    split; [lia |
    split; [lia |
    split; [lia |
    split; [lia |
    exists (fun r => lift1 (lift2 r));
    eapply B.sound_rewrite_comp; [exact Hsr1 | exact Hsr2]]]]]]]].
Qed.
