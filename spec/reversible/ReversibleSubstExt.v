Require Import ListLengths.
(* ========================================================================= *)
(* ReversibleSubstExt.v                                                      *)
(*                                                                           *)
(* Theoretical foundation for Blackboard-SAT exp/v52:                        *)
(*   1. Hide-and-derive reversible substitution (subst), unified Bve|Subst   *)
(*      lifting soundness, and eqsplit OR-partition completeness.            *)
(*   2. Complementary-binary compact unit inference & SCC equivalence        *)
(*      collapsing soundness.                                                *)
(*   3. Pre-allocated extension-variable slab + var_top watermark for        *)
(*      reversible Extended Resolution (ext-def AND / ext-xor), proving      *)
(*      conservative extension, model projection, and bit-exact roundtrip.   *)
(*   4. Non-interference of fuel-bounded speculative probe telemetry.        *)
(*                                                                           *)
(* Target Coq versions: 8.16.1 and 8.20.1 (zero axioms, zero Admitted).      *)
(* ========================================================================= *)

Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.micromega.Lia.

Import ListNotations.

(* ------------------------------------------------------------------------- *)
(* Section 1: Core CNF Syntax and Semantics                                  *)
(* ------------------------------------------------------------------------- *)

Definition Var := nat.
Definition Lit := (Var * bool)%type.
Definition Clause := list Lit.
Definition Formula := list Clause.
Definition Val := Var -> bool.

Definition lit_var (l : Lit) : Var := fst l.
Definition lit_sign (l : Lit) : bool := snd l.
Definition neg_lit (l : Lit) : Lit := (fst l, negb (snd l)).

Definition eval_lit (rho : Val) (l : Lit) : bool :=
  Bool.eqb (rho (fst l)) (snd l).

Definition eval_clause (rho : Val) (c : Clause) : bool :=
  existsb (eval_lit rho) c.

Definition eval_formula (rho : Val) (F : Formula) : bool :=
  forallb (eval_clause rho) F.

Definition Sat (F : Formula) : Prop :=
  exists rho : Val, eval_formula rho F = true.

Definition set_val (rho : Val) (v : Var) (b : bool) : Val :=
  fun x => if x =? v then b else rho x.

Lemma eval_lit_neg : forall rho l,
  eval_lit rho (neg_lit l) = negb (eval_lit rho l).
Proof.
  intros rho [v s]. unfold eval_lit, neg_lit. simpl.
  destruct (rho v), s; reflexivity.
Qed.

Lemma eval_clause_app : forall rho c1 c2,
  eval_clause rho (c1 ++ c2) = orb (eval_clause rho c1) (eval_clause rho c2).
Proof.
  intros rho c1 c2. induction c1 as [| l c1 IH]; simpl; auto.
  rewrite IH. destruct (eval_lit rho l); reflexivity.
Qed.

Lemma eval_formula_app : forall rho F1 F2,
  eval_formula rho (F1 ++ F2) = andb (eval_formula rho F1) (eval_formula rho F2).
Proof.
  intros rho F1 F2. induction F1 as [| c F1 IH]; simpl; auto.
  rewrite IH. destruct (eval_clause rho c); reflexivity.
Qed.

Lemma eval_lit_set_val_self : forall rho v b,
  set_val rho v b v = b.
Proof.
  intros rho v b. unfold set_val. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma eval_lit_set_val_var : forall rho v b s,
  eval_lit (set_val rho v b) (v, s) = Bool.eqb b s.
Proof.
  intros rho v b s. unfold eval_lit. simpl.
  rewrite eval_lit_set_val_self. reflexivity.
Qed.

Lemma eval_lit_set_val_other : forall rho v b l,
  lit_var l <> v ->
  eval_lit (set_val rho v b) l = eval_lit rho l.
Proof.
  intros rho v b [w s] Hneq. unfold lit_var in Hneq. simpl in Hneq.
  unfold eval_lit, set_val. simpl.
  destruct (Nat.eqb_spec w v) as [Heq | _]; [contradiction | reflexivity].
Qed.

Lemma eval_clause_ext : forall rho1 rho2 c,
  (forall l, In l c -> rho1 (lit_var l) = rho2 (lit_var l)) ->
  eval_clause rho1 c = eval_clause rho2 c.
Proof.
  intros rho1 rho2 c H. induction c as [| l c IH]; simpl; auto.
  unfold eval_lit. unfold lit_var in H. rewrite (H l (or_introl eq_refl)).
  f_equal. apply IH. intros l' Hin. apply H. right. exact Hin.
Qed.

Lemma eval_formula_ext : forall rho1 rho2 F,
  (forall c l, In c F -> In l c -> rho1 (lit_var l) = rho2 (lit_var l)) ->
  eval_formula rho1 F = eval_formula rho2 F.
Proof.
  intros rho1 rho2 F H. induction F as [| c F IH]; simpl; auto.
  rewrite (eval_clause_ext rho1 rho2 c).
  - f_equal. apply IH. intros c' l HinC HinL.
    apply H with (c := c'); [right; exact HinC | exact HinL].
  - intros l HinL. apply H with (c := c); [left; reflexivity | exact HinL].
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 2: Reversible Hide-and-Derive Substitution & eqsplit              *)
(* ------------------------------------------------------------------------- *)

Definition subst_lit (v : Var) (rep : Lit) (l : Lit) : Lit :=
  if fst l =? v then
    if snd l then rep else neg_lit rep
  else l.

Definition subst_clause (v : Var) (rep : Lit) (c : Clause) : Clause :=
  map (subst_lit v rep) c.

Definition subst_formula (v : Var) (rep : Lit) (F : Formula) : Formula :=
  map (subst_clause v rep) F.

Definition lift_subst (v : Var) (rep : Lit) (rho : Val) : Val :=
  set_val rho v (eval_lit rho rep).

Lemma eval_lit_subst : forall rho v rep l,
  rho v = eval_lit rho rep ->
  eval_lit rho (subst_lit v rep l) = eval_lit rho l.
Proof.
  intros rho v rep [w s] Heq. unfold subst_lit. simpl.
  destruct (Nat.eqb_spec w v) as [-> | Hneq].
  - destruct s.
    + unfold eval_lit at 2. simpl. rewrite Heq.
      destruct (eval_lit rho rep); reflexivity.
    + rewrite eval_lit_neg. unfold eval_lit at 2. simpl. rewrite Heq.
      destruct (eval_lit rho rep); reflexivity.
  - reflexivity.
Qed.

Lemma eval_clause_subst : forall rho v rep c,
  rho v = eval_lit rho rep ->
  eval_clause rho (subst_clause v rep c) = eval_clause rho c.
Proof.
  intros rho v rep c Heq. induction c as [| l c IH]; simpl; auto.
  rewrite eval_lit_subst; [| exact Heq]. rewrite IH. reflexivity.
Qed.

Lemma eval_formula_subst : forall rho v rep F,
  rho v = eval_lit rho rep ->
  eval_formula rho (subst_formula v rep F) = eval_formula rho F.
Proof.
  intros rho v rep F Heq. induction F as [| c F IH]; simpl; auto.
  rewrite eval_clause_subst; [| exact Heq]. rewrite IH. reflexivity.
Qed.

Lemma subst_lit_eliminates_v : forall v rep l,
  lit_var rep <> v ->
  lit_var (subst_lit v rep l) <> v.
Proof.
  intros v [rv rs] [w s] Hneq. unfold lit_var in *. simpl in *.
  unfold subst_lit. simpl.
  destruct (Nat.eqb_spec w v) as [-> | Hwv].
  - destruct s; simpl; exact Hneq.
  - exact Hwv.
Qed.

Lemma eval_formula_subst_lift_invariant : forall rho v rep F,
  lit_var rep <> v ->
  eval_formula (lift_subst v rep rho) (subst_formula v rep F) =
  eval_formula rho (subst_formula v rep F).
Proof.
  intros rho v rep F Hneq.
  apply eval_formula_ext.
  intros c l HinC HinL.
  apply in_map_iff in HinC. destruct HinC as [c0 [Hc0 _]]. subst c.
  apply in_map_iff in HinL. destruct HinL as [l0 [Hl0 _]]. subst l.
  unfold lift_subst, set_val.
  destruct (Nat.eqb_spec (lit_var (subst_lit v rep l0)) v) as [Heq | _].
  - exfalso. apply (subst_lit_eliminates_v v rep l0 Hneq Heq).
  - reflexivity.
Qed.

(* Theorem 1: Model lifting for Subst frames is sound. *)
Theorem subst_lift_sound : forall rho v rep F,
  lit_var rep <> v ->
  eval_formula rho (subst_formula v rep F) = true ->
  eval_formula (lift_subst v rep rho) F = true.
Proof.
  intros rho v rep F Hneq Hsat.
  rewrite <- (eval_formula_subst (lift_subst v rep rho) v rep F).
  - rewrite eval_formula_subst_lift_invariant; assumption.
  - unfold lift_subst. rewrite eval_lit_set_val_self.
    rewrite eval_lit_set_val_other; [reflexivity | exact Hneq].
Qed.

(* Theorem 2: Exact OR-partition soundness & completeness of eqsplit v1 v2. *)
Theorem eqsplit_sound : forall v1 v2 F,
  v1 <> v2 ->
  Sat F <-> Sat (subst_formula v1 (v2, true) F) \/ Sat (subst_formula v1 (v2, false) F).
Proof.
  intros v1 v2 F Hneq. split.
  - intros [rho Hsat].
    destruct (Bool.bool_dec (rho v1) (rho v2)) as [Heq | Hne].
    + left. exists rho. rewrite eval_formula_subst.
      * exact Hsat.
      * unfold eval_lit. simpl. rewrite Heq. destruct (rho v2); reflexivity.
    + right. exists rho. rewrite eval_formula_subst.
      * exact Hsat.
      * unfold eval_lit. simpl. destruct (rho v1), (rho v2); try reflexivity; exfalso; apply Hne; reflexivity.
  - intros [[rho Hsat] | [rho Hsat]].
    + exists (lift_subst v1 (v2, true) rho).
      apply subst_lift_sound; [unfold lit_var; simpl; auto | exact Hsat].
    + exists (lift_subst v1 (v2, false) rho).
      apply subst_lift_sound; [unfold lit_var; simpl; auto | exact Hsat].
Qed.

(* Unified LiftFrame for coupled BVE + Subst model reconstruction *)
Inductive LiftFrame : Type :=
  | LF_Subst (v : Var) (rep : Lit)
  | LF_Bve (v : Var) (witness_clauses : Formula).

Definition apply_lift_frame (lf : LiftFrame) (rho : Val) : Val :=
  match lf with
  | LF_Subst v rep => lift_subst v rep rho
  | LF_Bve v cs =>
      if eval_formula (set_val rho v true) cs then set_val rho v true
      else set_val rho v false
  end.

Fixpoint lift_stack (frames : list LiftFrame) (rho : Val) : Val :=
  match frames with
  | [] => rho
  | lf :: rest => lift_stack rest (apply_lift_frame lf rho)
  end.

Lemma lift_stack_app : forall f1 f2 rho,
  lift_stack (f1 ++ f2) rho = lift_stack f2 (lift_stack f1 rho).
Proof.
  induction f1 as [| lf f1 IH]; intros f2 rho; simpl; auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 3: Complementary-Binary compact & SCC Equivalence Soundness       *)
(* ------------------------------------------------------------------------- *)

(* Theorem 3: Complementary-binary unit inference: (a \/ b) /\ (a \/ ~b) |= a *)
Theorem comp_binary_unit_sound : forall rho a b,
  eval_clause rho [a; b] = true ->
  eval_clause rho [a; neg_lit b] = true ->
  eval_lit rho a = true.
Proof.
  intros rho a b H1 H2. simpl in H1, H2.
  rewrite eval_lit_neg in H2.
  destruct (eval_lit rho a), (eval_lit rho b); simpl in *; auto; discriminate.
Qed.

(* Theorem 4: Binary implication cycle implies literal equivalence. *)
Theorem binary_equiv_sound : forall rho l1 l2,
  eval_clause rho [neg_lit l1; l2] = true ->
  eval_clause rho [neg_lit l2; l1] = true ->
  eval_lit rho l1 = eval_lit rho l2.
Proof.
  intros rho l1 l2 H1 H2. simpl in H1, H2.
  rewrite eval_lit_neg in H1, H2.
  destruct (eval_lit rho l1), (eval_lit rho l2); simpl in *; auto; discriminate.
Qed.

(* Theorem 5: If F entails (v <-> rep) and lit_var rep <> v, subst preserves Sat. *)
Theorem scc_subst_equisat : forall v rep F,
  lit_var rep <> v ->
  (forall rho, eval_formula rho F = true -> rho v = eval_lit rho rep) ->
  Sat F <-> Sat (subst_formula v rep F).
Proof.
  intros v rep F Hneq Hent. split.
  - intros [rho Hsat]. exists rho.
    rewrite eval_formula_subst; [exact Hsat | apply Hent; exact Hsat].
  - intros [rho Hsat]. exists (lift_subst v rep rho).
    apply subst_lift_sound; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 4: Extension-Variable Slab, ext-def / ext-xor & Watermark Undo    *)
(* ------------------------------------------------------------------------- *)

Definition var_lt_clause (bound : nat) (c : Clause) : Prop :=
  forall l, In l c -> lit_var l < bound.

Definition var_lt_formula (bound : nat) (F : Formula) : Prop :=
  forall c, In c F -> var_lt_clause bound c.

Lemma eval_formula_below_bound : forall bound rho1 rho2 F,
  var_lt_formula bound F ->
  (forall x, x < bound -> rho1 x = rho2 x) ->
  eval_formula rho1 F = eval_formula rho2 F.
Proof.
  intros bound rho1 rho2 F Hlt Heq.
  apply eval_formula_ext.
  intros c l HinC HinL.
  apply Heq. apply (Hlt c HinC l HinL).
Qed.

Definition and_def_clauses (x : Var) (l1 l2 : Lit) : Formula :=
  [ [(x, false); l1];
    [(x, false); l2];
    [(x, true); neg_lit l1; neg_lit l2] ].

Definition xor_def_clauses (x : Var) (l1 l2 : Lit) : Formula :=
  [ [(x, false); l1; l2];
    [(x, false); neg_lit l1; neg_lit l2];
    [(x, true); neg_lit l1; l2];
    [(x, true); l1; neg_lit l2] ].

(* Theorem 6: ext-def (AND gate) is a conservative extension (model-projectable). *)
Theorem ext_and_conservative : forall x l1 l2 F,
  var_lt_formula x F ->
  lit_var l1 < x ->
  lit_var l2 < x ->
  Sat (and_def_clauses x l1 l2 ++ F) <-> Sat F.
Proof.
  intros x l1 l2 F HltF Hlt1 Hlt2. split.
  - intros [rho Hsat]. rewrite eval_formula_app in Hsat.
    apply Bool.andb_true_iff in Hsat. destruct Hsat as [_ HF].
    exists rho. exact HF.
  - intros [rho HF].
    set (b := andb (eval_lit rho l1) (eval_lit rho l2)).
    exists (set_val rho x b).
    rewrite eval_formula_app. apply Bool.andb_true_iff. split.
    + unfold and_def_clauses, eval_formula, eval_clause. simpl.
      rewrite !eval_lit_neg.
      rewrite (eval_lit_set_val_other rho x b l1); [| lia].
      rewrite (eval_lit_set_val_other rho x b l2); [| lia].
      rewrite !eval_lit_set_val_var. unfold b.
      destruct (eval_lit rho l1), (eval_lit rho l2); reflexivity.
    + rewrite (eval_formula_below_bound x (set_val rho x b) rho F HltF).
      * exact HF.
      * intros y Hy. unfold set_val.
        destruct (Nat.eqb_spec y x); [lia | reflexivity].
Qed.

(* Theorem 7: ext-xor (XOR gate) is a conservative extension. *)
Theorem ext_xor_conservative : forall x l1 l2 F,
  var_lt_formula x F ->
  lit_var l1 < x ->
  lit_var l2 < x ->
  Sat (xor_def_clauses x l1 l2 ++ F) <-> Sat F.
Proof.
  intros x l1 l2 F HltF Hlt1 Hlt2. split.
  - intros [rho Hsat]. rewrite eval_formula_app in Hsat.
    apply Bool.andb_true_iff in Hsat. destruct Hsat as [_ HF].
    exists rho. exact HF.
  - intros [rho HF].
    set (b := xorb (eval_lit rho l1) (eval_lit rho l2)).
    exists (set_val rho x b).
    rewrite eval_formula_app. apply Bool.andb_true_iff. split.
    + unfold xor_def_clauses, eval_formula, eval_clause. simpl.
      rewrite !eval_lit_neg.
      rewrite (eval_lit_set_val_other rho x b l1); [| lia].
      rewrite (eval_lit_set_val_other rho x b l2); [| lia].
      rewrite !eval_lit_set_val_var. unfold b.
      destruct (eval_lit rho l1), (eval_lit rho l2); reflexivity.
    + rewrite (eval_formula_below_bound x (set_val rho x b) rho F HltF).
      * exact HF.
      * intros y Hy. unfold set_val.
        destruct (Nat.eqb_spec y x); [lia | reflexivity].
Qed.

(* Abstract Pre-Allocated Extension Slab + Watermark Reversible Board *)
Record ExtBoard : Type := mkExtBoard {
  eb_orig_vars : nat;
  eb_max_vars  : nat;
  eb_var_top   : nat;
  eb_der       : Formula
}.

Record ExtMark : Type := mkExtMark {
  em_var_top : nat;
  em_der_len : nat
}.

Definition mark_ext (b : ExtBoard) : ExtMark :=
  mkExtMark (eb_var_top b) (length (eb_der b)).

Definition unwind_ext (b : ExtBoard) (m : ExtMark) : ExtBoard :=
  mkExtBoard (eb_orig_vars b)
             (eb_max_vars b)
             (em_var_top m)
             (skipn (length (eb_der b) - em_der_len m) (eb_der b)).

Definition ext_alloc_and (b : ExtBoard) (l1 l2 : Lit) : option ExtBoard :=
  if (eb_var_top b <? eb_max_vars b) &&
     (lit_var l1 <? eb_var_top b) &&
     (lit_var l2 <? eb_var_top b) then
    Some (mkExtBoard (eb_orig_vars b)
                     (eb_max_vars b)
                     (S (eb_var_top b))
                     (and_def_clauses (eb_var_top b) l1 l2 ++ eb_der b))
  else None.

Definition ext_alloc_xor (b : ExtBoard) (l1 l2 : Lit) : option ExtBoard :=
  if (eb_var_top b <? eb_max_vars b) &&
     (lit_var l1 <? eb_var_top b) &&
     (lit_var l2 <? eb_var_top b) then
    Some (mkExtBoard (eb_orig_vars b)
                     (eb_max_vars b)
                     (S (eb_var_top b))
                     (xor_def_clauses (eb_var_top b) l1 l2 ++ eb_der b))
  else None.

Lemma skipn_app_exact : forall (A : Type) (l1 l2 : list A),
  skipn (length (l1 ++ l2) - length l2) (l1 ++ l2) = l2.
Proof.
  intros A l1 l2.
  rewrite len_append.
  replace (length l1 + length l2 - length l2) with (length l1) by lia.
  induction l1 as [| x xs IH]; simpl; auto.
Qed.

(* Theorem 8: Bit-exact watermark roundtrip for ext-def (AND). *)
Theorem ext_and_roundtrip : forall b l1 l2 b',
  ext_alloc_and b l1 l2 = Some b' ->
  unwind_ext b' (mark_ext b) = b.
Proof.
  intros [ov mv vt der] l1 l2 b' H.
  unfold ext_alloc_and in H. cbn [eb_orig_vars eb_max_vars eb_var_top eb_der] in H.
  destruct ((vt <? mv) && (lit_var l1 <? vt) && (lit_var l2 <? vt)); [| discriminate].
  inversion H; subst; clear H.
  unfold unwind_ext, mark_ext.
  cbn [eb_orig_vars eb_max_vars eb_var_top eb_der em_var_top em_der_len length].
  replace (S (S (S (length der))) - length der) with 3 by lia.
  reflexivity.
Qed.

(* Theorem 9: Bit-exact watermark roundtrip for ext-xor (XOR). *)
Theorem ext_xor_roundtrip : forall b l1 l2 b',
  ext_alloc_xor b l1 l2 = Some b' ->
  unwind_ext b' (mark_ext b) = b.
Proof.
  intros [ov mv vt der] l1 l2 b' H.
  unfold ext_alloc_xor in H. cbn [eb_orig_vars eb_max_vars eb_var_top eb_der] in H.
  destruct ((vt <? mv) && (lit_var l1 <? vt) && (lit_var l2 <? vt)); [| discriminate].
  inversion H; subst; clear H.
  unfold unwind_ext, mark_ext.
  cbn [eb_orig_vars eb_max_vars eb_var_top eb_der em_var_top em_der_len length].
  replace (S (S (S (S (length der)))) - length der) with 4 by lia.
  reflexivity.
Qed.

(* Theorem 10: Extension slab variable-bound invariant is preserved by ext_alloc_and. *)
Theorem ext_and_bound_preserved : forall b l1 l2 b',
  var_lt_formula (eb_var_top b) (eb_der b) ->
  ext_alloc_and b l1 l2 = Some b' ->
  var_lt_formula (eb_var_top b') (eb_der b') /\ eb_var_top b' <= eb_max_vars b'.
Proof.
  intros [ov mv vt der] l1 l2 b' Hlt H.
  unfold ext_alloc_and in H. cbn [eb_orig_vars eb_max_vars eb_var_top eb_der] in H.
  destruct (Nat.ltb_spec vt mv) as [Hmv | _]; [| discriminate].
  destruct (Nat.ltb_spec (lit_var l1) vt) as [Hl1 | _]; [| simpl in H; discriminate].
  destruct (Nat.ltb_spec (lit_var l2) vt) as [Hl2 | _]; [| simpl in H; discriminate].
  simpl in H. inversion H; subst; clear H.
  split; [| simpl; lia].
  intros c Hin l HinL. simpl in Hin, Hlt.
  destruct Hin as [<- | [<- | [<- | HinDer]]].
  - simpl in HinL. destruct HinL as [<- | [<- | []]]; unfold lit_var in *; simpl in *; lia.
  - simpl in HinL. destruct HinL as [<- | [<- | []]]; unfold lit_var in *; simpl in *; lia.
  - simpl in HinL. destruct HinL as [<- | [<- | [<- | []]]];
    unfold lit_var, neg_lit in *; simpl in *; lia.
  - specialize (Hlt c HinDer l HinL). simpl. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Section 5: Fuel-Bounded Speculative Probe Telemetry Non-Interference      *)
(* ------------------------------------------------------------------------- *)

Record BoardMetrics : Type := mkBoardMetrics {
  bm_active_vars    : nat;
  bm_active_clauses : nat;
  bm_active_lits    : nat
}.

Inductive ProbeOutcome : Type :=
  | PO_Ok
  | PO_Conflict
  | PO_FuelExhausted
  | PO_Rejected.

Record ProbeTelemetry : Type := mkProbeTelemetry {
  pt_outcome    : ProbeOutcome;
  pt_fuel_spent : nat;
  pt_before     : BoardMetrics;
  pt_after      : BoardMetrics
}.

Section ProbeNonInterference.
  Variable S : Type.
  Variable M : Type.
  Variable mark : S -> M.
  Variable unwind : S -> M -> S.
  Variable observe : S -> BoardMetrics.

  (* Any speculative probe body that respects rollback leaves the board
     bit-for-bit identical while returning pure read-only telemetry. *)
  Definition run_budgeted_probe
    (body : S -> nat -> S * ProbeOutcome * nat)
    (st : S) (budget : nat) : S * ProbeTelemetry :=
    let m := mark st in
    let before := observe st in
    let '(st', out, spent) := body st budget in
    let after := observe st' in
    let st_restored := unwind st' m in
    (st_restored, mkProbeTelemetry out spent before after).

  (* Theorem 11: Probe telemetry never mutates board state across rollback. *)
  Theorem probe_telemetry_non_interfering :
    forall (body : S -> nat -> S * ProbeOutcome * nat) (st : S) (budget : nat),
      (forall st' out spent,
         body st budget = (st', out, spent) ->
         unwind st' (mark st) = st) ->
      fst (run_budgeted_probe body st budget) = st.
  Proof.
    intros body st budget Hroll.
    unfold run_budgeted_probe.
    destruct (body st budget) as [[st' out] spent] eqn:Hbody.
    simpl. apply (Hroll st' out spent eq_refl).
  Qed.
End ProbeNonInterference.
