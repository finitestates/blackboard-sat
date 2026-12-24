(* ========================================================================= *)
(* BlackboardSpec.v — Rocq-First Executable Specification & Extracted Oracle *)
(* for Max-Linear-Forth Pure-Entailment GlobalBlackboard & CubeTree Rules    *)
(*                                                                           *)
(* Workflow:                                                                 *)
(*   1. Prototype & prove pure-entailment rules here (0 axioms, 0 Admitted). *)
(*   2. Extract executable Gallina kernel to native OCaml (`ocamlopt`).      *)
(*   3. Differentially fuzz the extracted oracle against `Max-Linear-Forth`. *)
(* ========================================================================= *)

Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.micromega.Lia.
Require Import ExtrOcamlBasic.
Require Import ExtrOcamlNatInt.

Import ListNotations.

(* --- Core Syntax & Semantics --------------------------------------------- *)

Definition Var := nat.
Definition Lit := (Var * bool)%type. (* (var, true = pos, false = neg) *)
Definition Env := Var -> bool.

Definition neg_lit (l : Lit) : Lit := (fst l, negb (snd l)).

Definition lit_eqb (a b : Lit) : bool :=
  Nat.eqb (fst a) (fst b) && Bool.eqb (snd a) (snd b).

Definition eval_lit (rho : Env) (l : Lit) : bool :=
  if snd l then rho (fst l) else negb (rho (fst l)).

Definition sat_bin (rho : Env) (a b : Lit) : Prop :=
  eval_lit rho a = true \/ eval_lit rho b = true.

Fixpoint eval_xor (rho : Env) (ls : list Lit) : bool :=
  match ls with
  | [] => false
  | l :: rest => xorb (eval_lit rho l) (eval_xor rho rest)
  end.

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

(* --- Executable Pure-Entailment Blackboard State ------------------------- *)

Record BBState := mkBB {
  bb_unsat  : bool;
  bb_units  : list Lit;
  bb_equivs : list (Lit * Lit);
  bb_bins   : list (Lit * Lit);
  bb_xors   : list (list Lit * bool);
}.

Definition bb_empty : BBState := mkBB false [] [] [] [].

Definition bb_set_unsat (st : BBState) : BBState :=
  mkBB true (bb_units st) (bb_equivs st) (bb_bins st) (bb_xors st).

(* Semantic invariant: `rho` satisfies all facts stored in `st`. *)
Definition bb_models (rho : Env) (st : BBState) : Prop :=
  bb_unsat st = false /\
  Forall (fun u => eval_lit rho u = true) (bb_units st) /\
  Forall (fun ab => eval_lit rho (fst ab) = eval_lit rho (snd ab)) (bb_equivs st) /\
  Forall (fun ab => sat_bin rho (fst ab) (snd ab)) (bb_bins st) /\
  Forall (fun xr => eval_xor rho (fst xr) = snd xr) (bb_xors st).

(* --- Helpers: Unit Lookup, Equiv Canonicalization, Bin Lookup ------------ *)

Fixpoint eval_units (units : list Lit) (l : Lit) : option bool :=
  match units with
  | [] => None
  | u :: rest =>
      if lit_eqb u l then Some true
      else if lit_eqb u (neg_lit l) then Some false
      else eval_units rest l
  end.

Lemma eval_units_sound : forall rho units l b,
  Forall (fun u => eval_lit rho u = true) units ->
  eval_units units l = Some b ->
  eval_lit rho l = b.
Proof.
  intros rho units l b Hunits.
  induction Hunits as [| u rest Hu Hrest IH]; simpl; intro Hev.
  - discriminate.
  - destruct (lit_eqb u l) eqn:E1.
    + apply lit_eqb_eq in E1. subst u. inversion Hev; subst. exact Hu.
    + destruct (lit_eqb u (neg_lit l)) eqn:E2.
      * apply lit_eqb_eq in E2. subst u. inversion Hev; subst.
        rewrite eval_neg_lit in Hu.
        destruct (eval_lit rho l); simpl in *; [discriminate | reflexivity].
      * exact (IH Hev).
Qed.

Fixpoint equiv_step (equivs : list (Lit * Lit)) (l : Lit) : Lit :=
  match equivs with
  | [] => l
  | (a, b) :: rest =>
      if lit_eqb a l then b
      else if lit_eqb a (neg_lit l) then neg_lit b
      else equiv_step rest l
  end.

Fixpoint canon_lit_fuel (fuel : nat) (equivs : list (Lit * Lit)) (l : Lit) : Lit :=
  match fuel with
  | 0 => l
  | S k => canon_lit_fuel k equivs (equiv_step equivs l)
  end.

Definition bb_canon_lit (st : BBState) (l : Lit) : Lit :=
  canon_lit_fuel 4 (bb_equivs st) l.

Lemma equiv_step_sound : forall rho equivs l,
  Forall (fun ab => eval_lit rho (fst ab) = eval_lit rho (snd ab)) equivs ->
  eval_lit rho (equiv_step equivs l) = eval_lit rho l.
Proof.
  intros rho equivs l Heqs.
  induction Heqs as [| [a b] rest Hab Hrest IH]; simpl; [reflexivity |].
  destruct (lit_eqb a l) eqn:E1.
  - apply lit_eqb_eq in E1. subst a. symmetry. exact Hab.
  - destruct (lit_eqb a (neg_lit l)) eqn:E2.
    + apply lit_eqb_eq in E2. subst a. simpl in Hab.
      rewrite !eval_neg_lit in *.
      destruct (eval_lit rho l), (eval_lit rho b); simpl in *; try reflexivity; discriminate.
    + exact IH.
Qed.

Lemma canon_lit_fuel_sound : forall rho fuel equivs l,
  Forall (fun ab => eval_lit rho (fst ab) = eval_lit rho (snd ab)) equivs ->
  eval_lit rho (canon_lit_fuel fuel equivs l) = eval_lit rho l.
Proof.
  intros rho fuel equivs l Heqs.
  revert l. induction fuel as [| k IH]; intro l; simpl; [reflexivity |].
  rewrite IH. exact (equiv_step_sound rho equivs l Heqs).
Qed.

Definition bin_eqb (p q : Lit * Lit) : bool :=
  (lit_eqb (fst p) (fst q) && lit_eqb (snd p) (snd q)) ||
  (lit_eqb (fst p) (snd q) && lit_eqb (snd p) (fst q)).

Fixpoint contains_bin (bins : list (Lit * Lit)) (a b : Lit) : bool :=
  match bins with
  | [] => false
  | p :: rest => if bin_eqb p (a, b) then true else contains_bin rest a b
  end.

Lemma contains_bin_sound : forall rho bins a b,
  Forall (fun ab => sat_bin rho (fst ab) (snd ab)) bins ->
  contains_bin bins a b = true ->
  sat_bin rho a b.
Proof.
  intros rho bins a b Hbins.
  induction Hbins as [| [x y] rest Hxy Hrest IH]; simpl; intro Hc.
  - discriminate.
  - destruct (bin_eqb (x, y) (a, b)) eqn:E.
    + unfold bin_eqb in E; simpl in E.
      apply orb_true_iff in E as [E | E]; apply andb_true_iff in E as [E1 E2];
        apply lit_eqb_eq in E1; apply lit_eqb_eq in E2; subst;
        unfold sat_bin in *; tauto.
    + exact (IH Hc).
Qed.

(* --- 1. Executable publish_unit ------------------------------------------ *)

Definition bb_publish_unit (st : BBState) (l : Lit) : BBState :=
  if bb_unsat st then st
  else
    match eval_units (bb_units st) l with
    | Some true => st
    | Some false => bb_set_unsat st
    | None => mkBB false (l :: bb_units st) (bb_equivs st) (bb_bins st) (bb_xors st)
    end.

Theorem bb_publish_unit_sound : forall rho st l,
  bb_models rho st ->
  eval_lit rho l = true ->
  bb_models rho (bb_publish_unit st l).
Proof.
  intros rho st l [Hnu [Hu [He [Hb Hx]]]] Hl.
  unfold bb_publish_unit. rewrite Hnu.
  destruct (eval_units (bb_units st) l) as [[|] |] eqn:Eev.
  - repeat split; assumption.
  - pose proof (eval_units_sound rho (bb_units st) l false Hu Eev) as Hfl.
    rewrite Hl in Hfl. discriminate.
  - repeat split; simpl; try assumption.
    constructor; assumption.
Qed.

(* --- 2. Executable publish_equiv ----------------------------------------- *)

Definition bb_publish_equiv (st : BBState) (a0 b0 : Lit) : BBState :=
  if bb_unsat st then st
  else
    let a := bb_canon_lit st a0 in
    let b := bb_canon_lit st b0 in
    if lit_eqb a b then st
    else if lit_eqb a (neg_lit b) then bb_set_unsat st
    else
      match eval_units (bb_units st) a, eval_units (bb_units st) b with
      | Some va, Some vb =>
          if Bool.eqb va vb then st else bb_set_unsat st
      | Some true, None => bb_publish_unit st b
      | Some false, None => bb_publish_unit st (neg_lit b)
      | None, Some true => bb_publish_unit st a
      | None, Some false => bb_publish_unit st (neg_lit a)
      | None, None =>
          let '(hi, lo) :=
            if Nat.ltb (fst b) (fst a) then (a, b) else (b, a) in
          let '(hi', lo') :=
            if snd hi then (hi, lo) else (neg_lit hi, neg_lit lo) in
          mkBB false (bb_units st) ((hi', lo') :: bb_equivs st) (bb_bins st) (bb_xors st)
      end.

Theorem bb_publish_equiv_sound : forall rho st a0 b0,
  bb_models rho st ->
  eval_lit rho a0 = eval_lit rho b0 ->
  bb_models rho (bb_publish_equiv st a0 b0).
Proof.
  intros rho st a0 b0 Hmod Hab0.
  destruct Hmod as [Hnu [Hu [He [Hb Hx]]]].
  assert (Hmod : bb_models rho st) by (repeat split; assumption).
  unfold bb_publish_equiv. rewrite Hnu.
  set (a := bb_canon_lit st a0).
  set (b := bb_canon_lit st b0).
  assert (Hab : eval_lit rho a = eval_lit rho b).
  { unfold a, b, bb_canon_lit.
    rewrite !canon_lit_fuel_sound by exact He. exact Hab0. }
  destruct (lit_eqb a b) eqn:Eeq; [exact Hmod |].
  destruct (lit_eqb a (neg_lit b)) eqn:Eneg.
  { apply lit_eqb_eq in Eneg. rewrite Eneg, eval_neg_lit in Hab.
    destruct (eval_lit rho b); discriminate. }
  destruct (eval_units (bb_units st) a) as [va |] eqn:Ea;
    destruct (eval_units (bb_units st) b) as [vb |] eqn:Eb.
  - pose proof (eval_units_sound rho _ _ _ Hu Ea) as Hva.
    pose proof (eval_units_sound rho _ _ _ Hu Eb) as Hvb.
    rewrite Hva, Hvb in Hab. subst vb. destruct va; exact Hmod.
  - pose proof (eval_units_sound rho _ _ _ Hu Ea) as Hva.
    destruct va; apply bb_publish_unit_sound; try exact Hmod.
    + rewrite <- Hab. exact Hva.
    + rewrite eval_neg_lit, <- Hab, Hva. reflexivity.
  - pose proof (eval_units_sound rho _ _ _ Hu Eb) as Hvb.
    destruct vb; apply bb_publish_unit_sound; try exact Hmod.
    + rewrite Hab. exact Hvb.
    + rewrite eval_neg_lit, Hab, Hvb. reflexivity.
  - destruct (Nat.ltb (fst b) (fst a));
      [destruct (snd a) | destruct (snd b)];
      repeat split; simpl; try assumption; constructor; try assumption;
      simpl; rewrite ?eval_neg_lit; rewrite Hab; reflexivity.
Qed.

(* --- 3. Executable publish_bin (Self-Canonicalizing + 1-Step Resolution) - *)

Fixpoint bb_publish_units (st : BBState) (us : list Lit) : BBState :=
  match us with
  | [] => st
  | u :: rest => bb_publish_units (bb_publish_unit st u) rest
  end.

Lemma bb_publish_units_sound : forall rho us st,
  bb_models rho st ->
  Forall (fun u => eval_lit rho u = true) us ->
  bb_models rho (bb_publish_units st us).
Proof.
  intros rho us.
  induction us as [| u rest IH]; intros st Hmod Hus; simpl; [exact Hmod |].
  inversion Hus; subst.
  apply IH; [apply bb_publish_unit_sound; assumption | assumption].
Qed.

Theorem bin_triangle_hbr_sound : forall rho a b c,
  sat_bin rho a b ->
  sat_bin rho a c ->
  sat_bin rho (neg_lit b) (neg_lit c) ->
  eval_lit rho a = true.
Proof.
  intros rho a b c Hab Hac Hnbc.
  unfold sat_bin in *. rewrite !eval_neg_lit in Hnbc.
  destruct (eval_lit rho a) eqn:Ea; [reflexivity |].
  destruct Hab as [H | Hb]; [discriminate |].
  destruct Hac as [H | Hc]; [discriminate |].
  rewrite Hb, Hc in Hnbc.
  destruct Hnbc as [H | H]; discriminate.
Qed.

Fixpoint triangle_hbr_scan (all_bins : list (Lit * Lit)) (cur : list (Lit * Lit)) (x y : Lit)
  : list Lit :=
  match cur with
  | [] => []
  | (u, v) :: rest =>
      let r1 :=
        if lit_eqb u x then
          if contains_bin all_bins (neg_lit y) (neg_lit v) then [x] else []
        else if lit_eqb v x then
          if contains_bin all_bins (neg_lit y) (neg_lit u) then [x] else []
        else [] in
      let r2 :=
        if lit_eqb u y then
          if contains_bin all_bins (neg_lit x) (neg_lit v) then [y] else []
        else if lit_eqb v y then
          if contains_bin all_bins (neg_lit x) (neg_lit u) then [y] else []
        else [] in
      let r3 :=
        if lit_eqb u (neg_lit x) then
          if contains_bin all_bins v (neg_lit y) then [v] else []
        else if lit_eqb v (neg_lit x) then
          if contains_bin all_bins u (neg_lit y) then [u] else []
        else [] in
      r1 ++ r2 ++ r3 ++ triangle_hbr_scan all_bins rest x y
  end.

Definition triangle_hbr_units (bins : list (Lit * Lit)) (x y : Lit) : list Lit :=
  triangle_hbr_scan bins bins x y.

Lemma forall_app_intro : forall (A : Type) (P : A -> Prop) l1 l2,
  Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof.
  intros A P l1 l2 H1 H2. induction H1; simpl; [exact H2 | constructor; assumption].
Qed.

Lemma triangle_hbr_scan_sound : forall rho all_bins cur x y,
  Forall (fun ab => sat_bin rho (fst ab) (snd ab)) all_bins ->
  Forall (fun ab => sat_bin rho (fst ab) (snd ab)) cur ->
  sat_bin rho x y ->
  Forall (fun u => eval_lit rho u = true) (triangle_hbr_scan all_bins cur x y).
Proof.
  intros rho all_bins cur x y Hall Hcur Hxy.
  induction Hcur as [| [u v] rest Huv Hrest IH]; simpl in *; [constructor |].
  apply forall_app_intro.
  - destruct (lit_eqb u x) eqn:Eux.
    + apply lit_eqb_eq in Eux. subst u.
      destruct (contains_bin all_bins (neg_lit y) (neg_lit v)) eqn:Hc; [| constructor].
      constructor; [| constructor].
      eapply bin_triangle_hbr_sound; [exact Hxy | exact Huv |].
      exact (contains_bin_sound rho _ _ _ Hall Hc).
    + destruct (lit_eqb v x) eqn:Evx; [| constructor].
      apply lit_eqb_eq in Evx. subst v.
      destruct (contains_bin all_bins (neg_lit y) (neg_lit u)) eqn:Hc; [| constructor].
      constructor; [| constructor].
      eapply bin_triangle_hbr_sound; [exact Hxy | | exact (contains_bin_sound rho _ _ _ Hall Hc)].
      unfold sat_bin in *. tauto.
  - apply forall_app_intro.
    + destruct (lit_eqb u y) eqn:Euy.
      * apply lit_eqb_eq in Euy. subst u.
        destruct (contains_bin all_bins (neg_lit x) (neg_lit v)) eqn:Hc; [| constructor].
        constructor; [| constructor].
        eapply bin_triangle_hbr_sound; [| exact Huv | exact (contains_bin_sound rho _ _ _ Hall Hc)].
        unfold sat_bin in *. tauto.
      * destruct (lit_eqb v y) eqn:Evy; [| constructor].
        apply lit_eqb_eq in Evy. subst v.
        destruct (contains_bin all_bins (neg_lit x) (neg_lit u)) eqn:Hc; [| constructor].
        constructor; [| constructor].
        eapply bin_triangle_hbr_sound; [| | exact (contains_bin_sound rho _ _ _ Hall Hc)];
          unfold sat_bin in *; tauto.
    + apply forall_app_intro; [| exact IH].
      destruct (lit_eqb u (neg_lit x)) eqn:Eunx.
      * apply lit_eqb_eq in Eunx. subst u.
        destruct (contains_bin all_bins v (neg_lit y)) eqn:Hc; [| constructor].
        constructor; [| constructor].
        eapply bin_triangle_hbr_sound with (b := neg_lit x) (c := neg_lit y).
        -- unfold sat_bin in *. tauto.
        -- exact (contains_bin_sound rho _ _ _ Hall Hc).
        -- unfold sat_bin in *. rewrite !eval_neg_lit, !Bool.negb_involutive. exact Hxy.
      * destruct (lit_eqb v (neg_lit x)) eqn:Evnx; [| constructor].
        apply lit_eqb_eq in Evnx. subst v.
        destruct (contains_bin all_bins u (neg_lit y)) eqn:Hc; [| constructor].
        constructor; [| constructor].
        eapply bin_triangle_hbr_sound with (b := neg_lit x) (c := neg_lit y).
        -- exact Huv.
        -- exact (contains_bin_sound rho _ _ _ Hall Hc).
        -- unfold sat_bin in *. rewrite !eval_neg_lit, !Bool.negb_involutive. exact Hxy.
Qed.

Definition bb_publish_bin (st : BBState) (a0 b0 : Lit) : BBState :=
  if bb_unsat st then st
  else
    let a := bb_canon_lit st a0 in
    let b := bb_canon_lit st b0 in
    if lit_eqb a b then bb_publish_unit st a
    else if lit_eqb a (neg_lit b) then st
    else
      match eval_units (bb_units st) a, eval_units (bb_units st) b with
      | Some true, _ => st
      | _, Some true => st
      | Some false, Some false => bb_set_unsat st
      | Some false, None => bb_publish_unit st b
      | None, Some false => bb_publish_unit st a
      | None, None =>
          if contains_bin (bb_bins st) a (neg_lit b) then bb_publish_unit st a
          else if contains_bin (bb_bins st) (neg_lit a) b then bb_publish_unit st b
          else if contains_bin (bb_bins st) (neg_lit a) (neg_lit b) then bb_publish_equiv st a (neg_lit b)
          else if contains_bin (bb_bins st) a b then st
          else
            let st1 := mkBB false (bb_units st) (bb_equivs st) ((a, b) :: bb_bins st) (bb_xors st) in
            bb_publish_units st1 (triangle_hbr_units (bb_bins st) a b)
      end.

Theorem bb_publish_bin_sound : forall rho st a0 b0,
  bb_models rho st ->
  sat_bin rho a0 b0 ->
  bb_models rho (bb_publish_bin st a0 b0).
Proof.
  intros rho st a0 b0 Hmod Hsat0.
  destruct Hmod as [Hnu [Hu [He [Hb Hx]]]].
  assert (Hmod : bb_models rho st) by (repeat split; assumption).
  unfold bb_publish_bin. rewrite Hnu.
  set (a := bb_canon_lit st a0).
  set (b := bb_canon_lit st b0).
  assert (Hsat : sat_bin rho a b).
  { unfold sat_bin, a, b, bb_canon_lit in *.
    rewrite !canon_lit_fuel_sound by exact He. exact Hsat0. }
  destruct (lit_eqb a b) eqn:Eeq.
  { apply lit_eqb_eq in Eeq. rewrite <- Eeq in Hsat.
    apply bb_publish_unit_sound; [exact Hmod | destruct Hsat; assumption]. }
  destruct (lit_eqb a (neg_lit b)) eqn:Eneg; [exact Hmod |].
  destruct (eval_units (bb_units st) a) as [[|] |] eqn:Ea;
    destruct (eval_units (bb_units st) b) as [[|] |] eqn:Eb;
    try exact Hmod.
  - pose proof (eval_units_sound rho _ _ _ Hu Ea) as Hfa.
    pose proof (eval_units_sound rho _ _ _ Hu Eb) as Hfb.
    destruct Hsat as [H | H]; [rewrite Hfa in H | rewrite Hfb in H]; discriminate.
  - pose proof (eval_units_sound rho _ _ _ Hu Ea) as Hfa.
    apply bb_publish_unit_sound; [exact Hmod |].
    destruct Hsat as [H | H]; [rewrite Hfa in H; discriminate | exact H].
  - pose proof (eval_units_sound rho _ _ _ Hu Eb) as Hfb.
    apply bb_publish_unit_sound; [exact Hmod |].
    destruct Hsat as [H | H]; [exact H | rewrite Hfb in H; discriminate].
  - destruct (contains_bin (bb_bins st) a (neg_lit b)) eqn:C1.
    + pose proof (contains_bin_sound rho _ _ _ Hb C1) as Hc1.
      apply bb_publish_unit_sound; [exact Hmod |].
      unfold sat_bin in Hsat, Hc1. rewrite eval_neg_lit in Hc1.
      destruct (eval_lit rho a), (eval_lit rho b); simpl in *;
        try reflexivity; destruct Hsat; destruct Hc1; discriminate.
    + destruct (contains_bin (bb_bins st) (neg_lit a) b) eqn:C2.
      * pose proof (contains_bin_sound rho _ _ _ Hb C2) as Hc2.
        apply bb_publish_unit_sound; [exact Hmod |].
        unfold sat_bin in Hsat, Hc2. rewrite eval_neg_lit in Hc2.
        destruct (eval_lit rho a), (eval_lit rho b); simpl in *;
          try reflexivity; destruct Hsat; destruct Hc2; discriminate.
      * destruct (contains_bin (bb_bins st) (neg_lit a) (neg_lit b)) eqn:C3.
        -- pose proof (contains_bin_sound rho _ _ _ Hb C3) as Hc3.
           apply bb_publish_equiv_sound; [exact Hmod |].
           unfold sat_bin in Hsat, Hc3. rewrite !eval_neg_lit in *.
           destruct (eval_lit rho a), (eval_lit rho b); simpl in *;
             try reflexivity; destruct Hsat; destruct Hc3; discriminate.
        -- destruct (contains_bin (bb_bins st) a b); [exact Hmod |].
           apply bb_publish_units_sound.
           ++ repeat split; simpl; try assumption.
              constructor; assumption.
           ++ apply triangle_hbr_scan_sound; assumption.
Qed.

Fixpoint bb_recanon_bins (st : BBState) (bs : list (Lit * Lit)) : BBState :=
  match bs with
  | [] => st
  | (a, b) :: rest => bb_recanon_bins (bb_publish_bin st a b) rest
  end.

Lemma bb_recanon_bins_sound : forall rho bs st,
  bb_models rho st ->
  Forall (fun ab => sat_bin rho (fst ab) (snd ab)) bs ->
  bb_models rho (bb_recanon_bins st bs).
Proof.
  intros rho bs.
  induction bs as [| [a b] rest IH]; intros st Hmod Hbs; simpl; [exact Hmod |].
  inversion Hbs; subst.
  apply IH; [apply bb_publish_bin_sound; assumption | assumption].
Qed.

Definition bb_publish_equiv_full (st : BBState) (a b : Lit) : BBState :=
  let st1 := bb_publish_equiv st a b in
  bb_recanon_bins st1 (bb_bins st1).

Theorem bb_publish_equiv_full_sound : forall rho st a b,
  bb_models rho st ->
  eval_lit rho a = eval_lit rho b ->
  bb_models rho (bb_publish_equiv_full st a b).
Proof.
  intros rho st a b Hmod Heq.
  unfold bb_publish_equiv_full.
  pose proof (bb_publish_equiv_sound rho st a b Hmod Heq) as H1.
  apply bb_recanon_bins_sound; [exact H1 |].
  destruct H1 as [_ [_ [_ [Hb1 _]]]]. exact Hb1.
Qed.

(* --- 4. Executable publish_xor (Self-Strengthening + Mod-2 Cancellation) - *)

Fixpoint xor_toggle_var (v : Var) (vs : list Var) : list Var :=
  match vs with
  | [] => [v]
  | w :: rest =>
      if Nat.eqb v w then rest
      else if Nat.ltb v w then v :: w :: rest
      else w :: xor_toggle_var v rest
  end.

Definition var_lits (vs : list Var) : list Lit :=
  map (fun v => (v, true)) vs.

Lemma eval_xor_toggle_var : forall rho v vs,
  eval_xor rho (var_lits (xor_toggle_var v vs)) =
  xorb (rho v) (eval_xor rho (var_lits vs)).
Proof.
  intros rho v vs.
  induction vs as [| w rest IH]; simpl.
  - unfold eval_lit; simpl. reflexivity.
  - destruct (Nat.eqb v w) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq. subst w.
      unfold eval_lit; simpl.
      destruct (rho v), (eval_xor rho (var_lits rest)); reflexivity.
    + destruct (Nat.ltb v w) eqn:Elt; simpl; unfold eval_lit in *; simpl.
      * reflexivity.
      * rewrite IH.
        destruct (rho v), (rho w), (eval_xor rho (var_lits rest)); reflexivity.
Qed.

Fixpoint reduce_xor_lits (st : BBState) (ls : list Lit) (acc : list Var) (rhs : bool)
  : list Var * bool :=
  match ls with
  | [] => (acc, rhs)
  | l0 :: rest =>
      let rep := bb_canon_lit st l0 in
      let rhs1 := if snd rep then rhs else negb rhs in
      let pos := (fst rep, true) in
      match eval_units (bb_units st) pos with
      | Some true => reduce_xor_lits st rest acc (negb rhs1)
      | Some false => reduce_xor_lits st rest acc rhs1
      | None => reduce_xor_lits st rest (xor_toggle_var (fst rep) acc) rhs1
      end
  end.

Lemma reduce_xor_lits_parity : forall rho st ls acc rhs vs' rhs',
  bb_models rho st ->
  reduce_xor_lits st ls acc rhs = (vs', rhs') ->
  xorb (eval_xor rho (var_lits vs')) rhs' =
  xorb (eval_xor rho (var_lits acc)) (xorb (eval_xor rho ls) rhs).
Proof.
  intros rho st ls.
  induction ls as [| l0 rest IH]; intros acc rhs vs' rhs' Hmod Hred; simpl in *.
  - inversion Hred; subst. destruct rhs'; reflexivity.
  - destruct Hmod as [Hnu [Hu [He [Hb Hx]]]].
    assert (Hmod' : bb_models rho st) by (repeat split; assumption).
    set (rep := bb_canon_lit st l0) in *.
    assert (Hrep : eval_lit rho rep = eval_lit rho l0).
    { unfold rep, bb_canon_lit. exact (canon_lit_fuel_sound rho 4 (bb_equivs st) l0 He). }
    rewrite <- Hrep.
    assert (Hsign : eval_lit rho rep = if snd rep then rho (fst rep) else negb (rho (fst rep)))
      by reflexivity.
    destruct (eval_units (bb_units st) (fst rep, true)) as [[|] |] eqn:Ev.
    + pose proof (eval_units_sound rho _ _ _ Hu Ev) as Hpos.
      unfold eval_lit in Hpos; simpl in Hpos.
      rewrite (IH _ _ _ _ Hmod' Hred).
      rewrite Hsign, Hpos.
      destruct (snd rep), (eval_xor rho (var_lits acc)), (eval_xor rho rest), rhs; reflexivity.
    + pose proof (eval_units_sound rho _ _ _ Hu Ev) as Hpos.
      unfold eval_lit in Hpos; simpl in Hpos.
      rewrite (IH _ _ _ _ Hmod' Hred).
      rewrite Hsign, Hpos.
      destruct (snd rep), (eval_xor rho (var_lits acc)), (eval_xor rho rest), rhs; reflexivity.
    + rewrite (IH _ _ _ _ Hmod' Hred).
      rewrite eval_xor_toggle_var, Hsign.
      destruct (snd rep), (rho (fst rep)), (eval_xor rho (var_lits acc)), (eval_xor rho rest), rhs;
        reflexivity.
Qed.

Fixpoint lit_list_eqb (a b : list Lit) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => lit_eqb x y && lit_list_eqb xs ys
  | _, _ => false
  end.

Lemma lit_list_eqb_eq : forall a b, lit_list_eqb a b = true <-> a = b.
Proof.
  induction a as [| x xs IH]; destruct b as [| y ys]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [H1 H2].
    apply lit_eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - inversion H; subst. apply andb_true_iff. split; [apply lit_eqb_eq | apply IH]; reflexivity.
Qed.

Fixpoint lookup_xor (xors : list (list Lit * bool)) (ls : list Lit) : option bool :=
  match xors with
  | [] => None
  | (xs, r) :: rest =>
      if lit_list_eqb xs ls then Some r else lookup_xor rest ls
  end.

Lemma lookup_xor_sound : forall rho xors ls r,
  Forall (fun xr => eval_xor rho (fst xr) = snd xr) xors ->
  lookup_xor xors ls = Some r ->
  eval_xor rho ls = r.
Proof.
  intros rho xors ls r Hx.
  induction Hx as [| [xs rx] rest Hcur Hrest IH]; simpl; intro Hlk.
  - discriminate.
  - destruct (lit_list_eqb xs ls) eqn:E.
    + apply lit_list_eqb_eq in E. subst xs. inversion Hlk; subst. exact Hcur.
    + exact (IH Hlk).
Qed.

Definition bb_publish_xor (st : BBState) (ls : list Lit) (rhs : bool) : BBState :=
  if bb_unsat st then st
  else
    let '(vs, r) := reduce_xor_lits st ls [] rhs in
    match vs with
    | [] => if r then bb_set_unsat st else st
    | [v] => bb_publish_unit st (v, r)
    | [v1; v2] => bb_publish_equiv st (v1, true) (v2, negb r)
    | _ =>
        let pls := var_lits vs in
        match lookup_xor (bb_xors st) pls with
        | Some r0 => if Bool.eqb r0 r then st else bb_set_unsat st
        | None => mkBB false (bb_units st) (bb_equivs st) (bb_bins st) ((pls, r) :: bb_xors st)
        end
    end.

Theorem bb_publish_xor_sound : forall rho st ls rhs,
  bb_models rho st ->
  eval_xor rho ls = rhs ->
  bb_models rho (bb_publish_xor st ls rhs).
Proof.
  intros rho st ls rhs Hmod Hxor.
  destruct Hmod as [Hnu [Hu [He [Hb Hx]]]].
  assert (Hmod : bb_models rho st) by (repeat split; assumption).
  unfold bb_publish_xor. rewrite Hnu.
  destruct (reduce_xor_lits st ls [] rhs) as [vs r] eqn:Ered.
  pose proof (reduce_xor_lits_parity rho st ls [] rhs vs r Hmod Ered) as Hpar.
  simpl in Hpar. rewrite Hxor, xorb_nilpotent in Hpar.
  assert (Heq : eval_xor rho (var_lits vs) = r).
  { destruct (eval_xor rho (var_lits vs)), r; simpl in *; try reflexivity; discriminate. }
  destruct vs as [| v1 [| v2 [| v3 vs']]]; simpl in Heq.
  - destruct r; [discriminate | exact Hmod].
  - apply bb_publish_unit_sound; [exact Hmod |].
    unfold eval_lit in *; simpl in *.
    rewrite xorb_false_r in Heq.
    destruct (rho v1), r; simpl in *; try reflexivity; discriminate.
  - apply bb_publish_equiv_sound; [exact Hmod |].
    unfold eval_lit in *; simpl in *.
    rewrite xorb_false_r in Heq.
    destruct (rho v1), (rho v2), r; simpl in *; try reflexivity; discriminate.
  - set (pls := var_lits (v1 :: v2 :: v3 :: vs')) in *.
    destruct (lookup_xor (bb_xors st) pls) as [r0 |] eqn:Elk.
    + pose proof (lookup_xor_sound rho _ _ _ Hx Elk) as Hr0.
      unfold pls in Hr0. simpl in Hr0. rewrite Heq in Hr0. subst r0.
      destruct r; exact Hmod.
    + repeat split; simpl; try assumption.
      constructor; [exact Heq | exact Hx].
Qed.

(* --- 6. Cross-Algebraic Pure-Entailment Rule: XOR3 + Bin => 2 Bins ------- *)
(* Given a 3-literal parity hyperplane (a ^ b ^ c = r) and a binary clause   *)
(* (a v b) on any two of its variables: whenever c = r, a and b must have    *)
(* equal polarity, and since (a v b) forbids (false, false), both a and b    *)
(* must be true. Hence BOTH (c* v a) and (c* v b) are 100% entailed, where   *)
(* c* = (if r then neg_lit c else c).                                        *)

Definition xor3_bin_guard (c : Lit) (r : bool) : Lit :=
  if r then neg_lit c else c.

Theorem xor3_bin_entails_left : forall rho a b c r,
  eval_xor rho [a; b; c] = r ->
  sat_bin rho a b ->
  sat_bin rho (xor3_bin_guard c r) a.
Proof.
  intros rho a b c r Hxor Hbin.
  unfold sat_bin, xor3_bin_guard in *.
  simpl in Hxor. rewrite xorb_false_r in Hxor.
  destruct (eval_lit rho a) eqn:Ea;
    destruct (eval_lit rho b) eqn:Eb;
    destruct (eval_lit rho c) eqn:Ec;
    destruct r; simpl in *;
    rewrite ?eval_neg_lit, ?Ec; simpl;
    try (left; reflexivity); try (right; reflexivity);
    try discriminate;
    destruct Hbin; discriminate.
Qed.

Theorem xor3_bin_entails_right : forall rho a b c r,
  eval_xor rho [a; b; c] = r ->
  sat_bin rho a b ->
  sat_bin rho (xor3_bin_guard c r) b.
Proof.
  intros rho a b c r Hxor Hbin.
  unfold sat_bin, xor3_bin_guard in *.
  simpl in Hxor. rewrite xorb_false_r in Hxor.
  destruct (eval_lit rho a) eqn:Ea;
    destruct (eval_lit rho b) eqn:Eb;
    destruct (eval_lit rho c) eqn:Ec;
    destruct r; simpl in *;
    rewrite ?eval_neg_lit, ?Ec; simpl;
    try (left; reflexivity); try (right; reflexivity);
    try discriminate;
    destruct Hbin; discriminate.
Qed.

(* Executable matcher: given a 3-variable positive XOR (v1, v2, v3, r) and   *)
(* a binary clause (la, lb), if {var(la), var(lb)} is a 2-element subset of  *)
(* {v1, v2, v3}, return Some (c*, la, lb) where both (c* v la) and (c* v lb) *)
(* are entailed.                                                             *)
Definition match_xor3_bin (v1 v2 v3 : Var) (r : bool) (la lb : Lit)
  : option (Lit * Lit * Lit) :=
  let va := fst la in
  let vb := fst lb in
  if Nat.eqb va vb then None
  else
    let r' := xorb r (xorb (negb (snd la)) (negb (snd lb))) in
    if (Nat.eqb va v1 && Nat.eqb vb v2) || (Nat.eqb va v2 && Nat.eqb vb v1) then
      Some (xor3_bin_guard (v3, true) r', la, lb)
    else if (Nat.eqb va v1 && Nat.eqb vb v3) || (Nat.eqb va v3 && Nat.eqb vb v1) then
      Some (xor3_bin_guard (v2, true) r', la, lb)
    else if (Nat.eqb va v2 && Nat.eqb vb v3) || (Nat.eqb va v3 && Nat.eqb vb v2) then
      Some (xor3_bin_guard (v1, true) r', la, lb)
    else None.

Theorem match_xor3_bin_sound : forall rho v1 v2 v3 r la lb cstar a b,
  eval_xor rho [(v1, true); (v2, true); (v3, true)] = r ->
  sat_bin rho la lb ->
  match_xor3_bin v1 v2 v3 r la lb = Some (cstar, a, b) ->
  sat_bin rho cstar a /\ sat_bin rho cstar b.
Proof.
  intros rho v1 v2 v3 r [va sa] [vb sb] cstar a b Hxor Hbin Hm.
  unfold match_xor3_bin in Hm; simpl in Hm.
  destruct (Nat.eqb va vb) eqn:Eab; [discriminate |].
  assert (Hflip : forall x y z,
    eval_xor rho [(x, true); (y, true); (z, true)] = r ->
    eval_xor rho [(x, sa); (y, sb); (z, true)] = xorb r (xorb (negb sa) (negb sb))).
  { intros x y z H. simpl in *. unfold eval_lit in *; simpl in *.
    rewrite xorb_false_r in *.
    destruct (rho x), (rho y), (rho z), sa, sb, r; simpl in *; try reflexivity; discriminate. }
  destruct ((va =? v1) && (vb =? v2) || (va =? v2) && (vb =? v1)) eqn:C1.
  - inversion Hm; subst cstar a b.
    apply orb_true_iff in C1 as [C1 | C1]; apply andb_true_iff in C1 as [E1 E2];
      apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; subst va vb.
    + pose proof (Hflip v1 v2 v3 Hxor) as Hx.
      split; [exact (xor3_bin_entails_left _ _ _ _ _ Hx Hbin) |
              exact (xor3_bin_entails_right _ _ _ _ _ Hx Hbin)].
    + assert (Hx0 : eval_xor rho [(v2, true); (v1, true); (v3, true)] = r).
      { simpl in *. rewrite xorb_false_r in *.
        destruct (eval_lit rho (v1, true)), (eval_lit rho (v2, true)),
                 (eval_lit rho (v3, true)), r; simpl in *; try reflexivity; discriminate. }
      pose proof (Hflip v2 v1 v3 Hx0) as Hx.
      split; [exact (xor3_bin_entails_left _ _ _ _ _ Hx Hbin) |
              exact (xor3_bin_entails_right _ _ _ _ _ Hx Hbin)].
  - destruct ((va =? v1) && (vb =? v3) || (va =? v3) && (vb =? v1)) eqn:C2.
    + inversion Hm; subst cstar a b.
      apply orb_true_iff in C2 as [C2 | C2]; apply andb_true_iff in C2 as [E1 E2];
        apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; subst va vb.
      * assert (Hx0 : eval_xor rho [(v1, true); (v3, true); (v2, true)] = r).
        { simpl in *. rewrite xorb_false_r in *.
          destruct (eval_lit rho (v1, true)), (eval_lit rho (v2, true)),
                   (eval_lit rho (v3, true)), r; simpl in *; try reflexivity; discriminate. }
        pose proof (Hflip v1 v3 v2 Hx0) as Hx.
        split; [exact (xor3_bin_entails_left _ _ _ _ _ Hx Hbin) |
                exact (xor3_bin_entails_right _ _ _ _ _ Hx Hbin)].
      * assert (Hx0 : eval_xor rho [(v3, true); (v1, true); (v2, true)] = r).
        { simpl in *. rewrite xorb_false_r in *.
          destruct (eval_lit rho (v1, true)), (eval_lit rho (v2, true)),
                   (eval_lit rho (v3, true)), r; simpl in *; try reflexivity; discriminate. }
        pose proof (Hflip v3 v1 v2 Hx0) as Hx.
        split; [exact (xor3_bin_entails_left _ _ _ _ _ Hx Hbin) |
                exact (xor3_bin_entails_right _ _ _ _ _ Hx Hbin)].
    + destruct ((va =? v2) && (vb =? v3) || (va =? v3) && (vb =? v2)) eqn:C3; [| discriminate].
      inversion Hm; subst cstar a b.
      apply orb_true_iff in C3 as [C3 | C3]; apply andb_true_iff in C3 as [E1 E2];
        apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; subst va vb.
      * assert (Hx0 : eval_xor rho [(v2, true); (v3, true); (v1, true)] = r).
        { simpl in *. rewrite xorb_false_r in *.
          destruct (eval_lit rho (v1, true)), (eval_lit rho (v2, true)),
                   (eval_lit rho (v3, true)), r; simpl in *; try reflexivity; discriminate. }
        pose proof (Hflip v2 v3 v1 Hx0) as Hx.
        split; [exact (xor3_bin_entails_left _ _ _ _ _ Hx Hbin) |
                exact (xor3_bin_entails_right _ _ _ _ _ Hx Hbin)].
      * assert (Hx0 : eval_xor rho [(v3, true); (v2, true); (v1, true)] = r).
        { simpl in *. rewrite xorb_false_r in *.
          destruct (eval_lit rho (v1, true)), (eval_lit rho (v2, true)),
                   (eval_lit rho (v3, true)), r; simpl in *; try reflexivity; discriminate. }
        pose proof (Hflip v3 v2 v1 Hx0) as Hx.
        split; [exact (xor3_bin_entails_left _ _ _ _ _ Hx Hbin) |
                exact (xor3_bin_entails_right _ _ _ _ _ Hx Hbin)].
Qed.

(* --- 7. Cross-Domain CardStab + Bin + XOR Pure-Entailment Algebra -------- *)
(* Weighted cardinality constraint: sum_i (w_i * eval_lit rho l_i) <= bound.  *)
(* Rules proven below (zero axioms, zero Admitted):                           *)
(*   7a. CardStab => Bin (Pairwise Overflow Binary: w1 + w2 > B => ~l1 v ~l2) *)
(*   7b. CardStab + Bin => At-Least-One Bound Peeling & Implication Unit      *)
(*   7c. CardStab + Odd-Parity XOR => Min-Weight Peeling                      *)
(*   7d. CardStab + XOR => Parity-Gap Bound Tightening (odd(B) <> r => B - 1) *)
(*   7e. CardStab GCD Chvatal-Gomory Rounding                                 *)
(*   7f. CardStab + Complement CardStab => GlobalUnsat / XOR Synthesis        *)

Fixpoint wcard_sum (rho : Env) (terms : list (Lit * nat)) : nat :=
  match terms with
  | [] => 0
  | (l, w) :: rest => (if eval_lit rho l then w else 0) + wcard_sum rho rest
  end.

Fixpoint wcard_max_weight (terms : list (Lit * nat)) : nat :=
  match terms with
  | [] => 0
  | (_, w) :: rest => w + wcard_max_weight rest
  end.

Definition unit_terms (ls : list Lit) : list (Lit * nat) :=
  map (fun l => (l, 1)) ls.

Definition wcard_comp (terms : list (Lit * nat)) : list (Lit * nat) :=
  map (fun lw => (neg_lit (fst lw), snd lw)) terms.

Lemma wcard_sum_app : forall rho xs ys,
  wcard_sum rho (xs ++ ys) = wcard_sum rho xs + wcard_sum rho ys.
Proof.
  intros rho xs ys.
  induction xs as [| [l w] rest IH]; simpl; [reflexivity | lia].
Qed.

Lemma wcard_sum_sub_le : forall rho xs c,
  wcard_sum rho (map (fun lw => (fst lw, snd lw - c)) xs) <= wcard_sum rho xs.
Proof.
  intros rho xs c.
  induction xs as [| [l w] rest IH]; simpl; [lia |].
  destruct (eval_lit rho l); lia.
Qed.

(* 7a. CardStab => Bin (Pairwise Overflow Binary) *)
Theorem wcard_pair_overflow_bin :
  forall rho l1 l2 w1 w2 bound rest,
    wcard_sum rho ((l1, w1) :: (l2, w2) :: rest) <= bound ->
    bound < w1 + w2 ->
    sat_bin rho (neg_lit l1) (neg_lit l2).
Proof.
  intros rho l1 l2 w1 w2 bound rest Hle Hgt.
  simpl in Hle. unfold sat_bin. rewrite !eval_neg_lit.
  destruct (eval_lit rho l1), (eval_lit rho l2); simpl in *;
    try (left; reflexivity); try (right; reflexivity); lia.
Qed.

(* 7b. CardStab + Bin => At-Least-One Bound Peeling & Implication Unit *)
Theorem wcard_bin_peel_sound :
  forall rho l1 l2 w1 w2 bound rest,
    wcard_sum rho ((l1, w1) :: (l2, w2) :: rest) <= bound ->
    sat_bin rho l1 l2 ->
    let c := Nat.min w1 w2 in
    c <= bound /\
    wcard_sum rho ((l1, w1 - c) :: (l2, w2 - c) :: rest) <= bound - c.
Proof.
  intros rho l1 l2 w1 w2 bound rest Hle Hbin c.
  simpl in Hle. simpl. unfold sat_bin in Hbin.
  destruct (eval_lit rho l1), (eval_lit rho l2); simpl in *;
    try (destruct Hbin; discriminate); lia.
Qed.

Theorem wcard_impl_bin_unit :
  forall rho l1 l2 w1 w2 bound rest,
    wcard_sum rho ((l1, w1) :: (l2, w2) :: rest) <= bound ->
    sat_bin rho (neg_lit l1) l2 ->
    bound < w1 + w2 ->
    eval_lit rho (neg_lit l1) = true.
Proof.
  intros rho l1 l2 w1 w2 bound rest Hle Hbin Hgt.
  simpl in Hle. unfold sat_bin in Hbin. rewrite eval_neg_lit in *.
  destruct (eval_lit rho l1), (eval_lit rho l2); simpl in *;
    try reflexivity; try lia; destruct Hbin; discriminate.
Qed.

(* 7c. CardStab + Odd-Parity XOR => Min-Weight Peeling *)
Lemma xor_true_peel_min :
  forall rho (xs : list (Lit * nat)) c,
    eval_xor rho (map fst xs) = true ->
    Forall (fun lw => c <= snd lw) xs ->
    c + wcard_sum rho (map (fun lw => (fst lw, snd lw - c)) xs) <= wcard_sum rho xs.
Proof.
  intros rho xs c Hxor Hmin.
  induction xs as [| [l w] rest IH]; simpl in *.
  - discriminate.
  - inversion Hmin as [| ? ? Hcw Hrest]; subst; simpl in Hcw.
    destruct (eval_lit rho l) eqn:El; simpl in *.
    + pose proof (wcard_sum_sub_le rho rest c) as Hsub. lia.
    + destruct (eval_xor rho (map fst rest)) eqn:Er; [| discriminate].
      pose proof (IH eq_refl Hrest) as Hih. lia.
Qed.

Theorem wcard_xor_odd_peel_sound :
  forall rho xs rest bound c,
    wcard_sum rho (xs ++ rest) <= bound ->
    eval_xor rho (map fst xs) = true ->
    Forall (fun lw => c <= snd lw) xs ->
    c <= bound /\
    wcard_sum rho (map (fun lw => (fst lw, snd lw - c)) xs ++ rest) <= bound - c.
Proof.
  intros rho xs rest bound c Hle Hxor Hmin.
  rewrite wcard_sum_app in *.
  pose proof (xor_true_peel_min rho xs c Hxor Hmin) as Hpeel.
  lia.
Qed.

(* 7d. CardStab + XOR => Parity-Gap Bound Tightening *)
Lemma wcard_unit_odd_eq_xor :
  forall rho ls,
    Nat.odd (wcard_sum rho (unit_terms ls)) = eval_xor rho ls.
Proof.
  intros rho ls.
  induction ls as [| l rest IH]; simpl; [reflexivity |].
  destruct (eval_lit rho l); simpl.
  - rewrite Nat.odd_succ, <- Nat.negb_odd, IH.
    destruct (eval_xor rho rest); reflexivity.
  - rewrite IH. destruct (eval_xor rho rest); reflexivity.
Qed.

Theorem wcard_xor_parity_gap_tighten :
  forall rho ls bound r,
    wcard_sum rho (unit_terms ls) <= bound ->
    eval_xor rho ls = r ->
    Nat.odd bound <> r ->
    1 <= bound /\ wcard_sum rho (unit_terms ls) <= bound - 1.
Proof.
  intros rho ls bound r Hle Hxor Hne.
  assert (Hlt : wcard_sum rho (unit_terms ls) < bound).
  { destruct (Nat.eq_dec (wcard_sum rho (unit_terms ls)) bound) as [Heq | Hneq].
    - exfalso. apply Hne. rewrite <- Heq, wcard_unit_odd_eq_xor. exact Hxor.
    - lia. }
  lia.
Qed.

(* 7e. CardStab GCD Chvatal-Gomory Rounding *)
Lemma wcard_sum_div_exact :
  forall rho terms g,
    g <> 0 ->
    Forall (fun lw => snd lw mod g = 0) terms ->
    g * wcard_sum rho (map (fun lw => (fst lw, snd lw / g)) terms) = wcard_sum rho terms.
Proof.
  intros rho terms g Hg Hdiv.
  induction Hdiv as [| [l w] rest Hw Hrest IH]; simpl in *; [lia |].
  rewrite Nat.mul_add_distr_l, IH.
  destruct (eval_lit rho l); [| lia].
  pose proof (Nat.div_exact w g Hg) as [_ Hex].
  rewrite <- (Hex Hw). reflexivity.
Qed.

Theorem wcard_gcd_round_sound :
  forall rho terms bound g,
    g <> 0 ->
    Forall (fun lw => snd lw mod g = 0) terms ->
    wcard_sum rho terms <= bound ->
    wcard_sum rho (map (fun lw => (fst lw, snd lw / g)) terms) <= bound / g.
Proof.
  intros rho terms bound g Hg Hdiv Hle.
  pose proof (wcard_sum_div_exact rho terms g Hg Hdiv) as Hex.
  rewrite <- Hex in Hle.
  pose proof (Nat.div_le_mono _ _ g Hg Hle) as Hd.
  rewrite Nat.mul_comm, Nat.div_mul in Hd by exact Hg.
  exact Hd.
Qed.

(* 7f. CardStab + Complement CardStab => GlobalUnsat / XOR Synthesis *)
Lemma wcard_sum_comp_exact :
  forall rho terms,
    wcard_sum rho terms + wcard_sum rho (wcard_comp terms) = wcard_max_weight terms.
Proof.
  intros rho terms.
  induction terms as [| [l w] rest IH]; simpl; [lia |].
  rewrite eval_neg_lit.
  destruct (eval_lit rho l); simpl; lia.
Qed.

Lemma wcard_max_weight_unit :
  forall ls,
    wcard_max_weight (unit_terms ls) = length ls.
Proof.
  induction ls as [| l rest IH]; simpl; [reflexivity | lia].
Qed.

Theorem wcard_comp_unsat :
  forall rho terms b1 b2,
    wcard_sum rho terms <= b1 ->
    wcard_sum rho (wcard_comp terms) <= b2 ->
    b1 + b2 < wcard_max_weight terms ->
    False.
Proof.
  intros rho terms b1 b2 H1 H2 Hlt.
  pose proof (wcard_sum_comp_exact rho terms) as Hex.
  lia.
Qed.

Theorem wcard_comp_synth_xor :
  forall rho ls b1 b2,
    wcard_sum rho (unit_terms ls) <= b1 ->
    wcard_sum rho (wcard_comp (unit_terms ls)) <= b2 ->
    b1 + b2 = length ls ->
    eval_xor rho ls = Nat.odd b1.
Proof.
  intros rho ls b1 b2 H1 H2 Heq.
  pose proof (wcard_sum_comp_exact rho (unit_terms ls)) as Hex.
  rewrite wcard_max_weight_unit in Hex.
  assert (Hsum : wcard_sum rho (unit_terms ls) = b1) by lia.
  rewrite <- Hsum. symmetry. exact (wcard_unit_odd_eq_xor rho ls).
Qed.

(* --- 8. Level-0 Reduction (HBR, SSR, ELS) & Cube-and-Conquer Soundness --- *)

Definition sat_clause (rho : Env) (cl : list Lit) : Prop :=
  Exists (fun l => eval_lit rho l = true) cl.

Definition sat_cnf (rho : Env) (F : list (list Lit)) : Prop :=
  Forall (sat_clause rho) F.

Theorem bin_hyper_subsumption_sound : forall rho a b R,
  sat_bin rho a b ->
  sat_clause rho (neg_lit a :: R) ->
  sat_clause rho (neg_lit b :: R) ->
  sat_clause rho R.
Proof.
  intros rho a b R Hbin Ha Hb.
  unfold sat_clause in *.
  inversion Ha as [? ? Hna | ? ? HR]; subst; [| exact HR].
  inversion Hb as [? ? Hnb | ? ? HR']; subst; [| exact HR'].
  rewrite eval_neg_lit in Hna, Hnb.
  destruct Hbin as [Hta | Htb];
    [rewrite Hta in Hna | rewrite Htb in Hnb]; discriminate.
Qed.

Theorem ssr_pair_sound : forall rho x R,
  sat_clause rho (x :: R) ->
  sat_clause rho (neg_lit x :: R) ->
  sat_clause rho R.
Proof.
  intros rho x R Hpos Hneg.
  apply (bin_hyper_subsumption_sound rho (neg_lit x) x R).
  - unfold sat_bin. rewrite eval_neg_lit.
    destruct (eval_lit rho x); [right | left]; reflexivity.
  - destruct x as [v s]; unfold neg_lit; simpl; destruct s; exact Hpos.
  - exact Hneg.
Qed.

(* Unit Reduction + Equality Reduction (ELS) over a clause under BBState.
   Returns None if the clause is already satisfied under st; Some cl' otherwise. *)
Fixpoint els_reduce_clause (st : BBState) (cl : list Lit) : option (list Lit) :=
  match cl with
  | [] => Some []
  | l :: rest =>
      let r := bb_canon_lit st l in
      match eval_units (bb_units st) r with
      | Some true => None
      | Some false => els_reduce_clause st rest
      | None =>
          match els_reduce_clause st rest with
          | None => None
          | Some rest' => Some (r :: rest')
          end
      end
  end.

Theorem els_clause_reduce_sound : forall rho st cl,
  bb_models rho st ->
  match els_reduce_clause st cl with
  | None => sat_clause rho cl
  | Some cl' => sat_clause rho cl <-> sat_clause rho cl'
  end.
Proof.
  intros rho st cl Hmod.
  induction cl as [| l rest IH]; simpl.
  - split; intro H; exact H.
  - destruct Hmod as [Hnu [Hu [He [Hb Hx]]]].
    assert (Hcanon : eval_lit rho (bb_canon_lit st l) = eval_lit rho l).
    { unfold bb_canon_lit. apply canon_lit_fuel_sound. exact He. }
    destruct (eval_units (bb_units st) (bb_canon_lit st l)) eqn:Eev.
    + destruct b.
      * pose proof (eval_units_sound rho (bb_units st) (bb_canon_lit st l) true Hu Eev) as Ht.
        rewrite Hcanon in Ht. left. exact Ht.
      * pose proof (eval_units_sound rho (bb_units st) (bb_canon_lit st l) false Hu Eev) as Hf.
        rewrite Hcanon in Hf.
        destruct (els_reduce_clause st rest) as [rest'|].
        -- split; intro H.
           ++ inversion H as [? ? Hl | ? ? Hr]; subst.
              ** rewrite Hf in Hl. discriminate.
              ** apply IH. exact Hr.
           ++ right. apply IH. exact H.
        -- right. exact IH.
    + destruct (els_reduce_clause st rest) as [rest'|].
      * split; intro H.
        -- inversion H as [? ? Hl | ? ? Hr]; subst.
           ++ left. rewrite Hcanon. exact Hl.
           ++ right. apply IH. exact Hr.
        -- inversion H as [? ? Hr0 | ? ? Hrr]; subst.
           ++ left. rewrite <- Hcanon. exact Hr0.
           ++ right. apply IH. exact Hrr.
      * right. exact IH.
Qed.

Theorem probe_hbr_unit_sound : forall (P : Env -> Prop) rho l,
  (forall r, P r -> eval_lit r l = true -> False) ->
  P rho ->
  eval_lit rho (neg_lit l) = true.
Proof.
  intros P rho l Hconf HP.
  rewrite eval_neg_lit.
  destruct (eval_lit rho l) eqn:El; [exfalso; exact (Hconf rho HP El) | reflexivity].
Qed.

Theorem probe_hbr_backbone_sound : forall (P : Env -> Prop) rho v u,
  (forall r, P r -> eval_lit r (v, true) = true -> eval_lit r u = true) ->
  (forall r, P r -> eval_lit r (v, false) = true -> eval_lit r u = true) ->
  P rho ->
  eval_lit rho u = true.
Proof.
  intros P rho v u Hpos Hneg HP.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HP). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HP). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

Theorem probe_hbr_equiv_sound : forall (P : Env -> Prop) rho v u,
  (forall r, P r -> eval_lit r (v, true) = true -> eval_lit r (neg_lit u) = true) ->
  (forall r, P r -> eval_lit r (v, false) = true -> eval_lit r u = true) ->
  P rho ->
  eval_lit rho (v, true) = eval_lit rho (neg_lit u).
Proof.
  intros P rho v u Hpos Hneg HP.
  destruct (rho v) eqn:Ev.
  - assert (H1 : eval_lit rho (neg_lit u) = true).
    { apply (Hpos rho HP). unfold eval_lit; simpl; rewrite Ev; reflexivity. }
    unfold eval_lit in *; simpl in *; rewrite Ev. symmetry. exact H1.
  - assert (H2 : eval_lit rho u = true).
    { apply (Hneg rho HP). unfold eval_lit; simpl; rewrite Ev; reflexivity. }
    rewrite eval_neg_lit, H2. unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

Theorem probe_hbr_bin_sound : forall (P : Env -> Prop) rho a b,
  (forall r, P r -> eval_lit r a = true -> eval_lit r b = true -> False) ->
  P rho ->
  sat_bin rho (neg_lit a) (neg_lit b).
Proof.
  intros P rho a b Hconf HP.
  unfold sat_bin. rewrite !eval_neg_lit.
  destruct (eval_lit rho a) eqn:Ea; [| left; reflexivity].
  destruct (eval_lit rho b) eqn:Eb; [exfalso; exact (Hconf rho HP Ea Eb) | right; reflexivity].
Qed.

Theorem cube_partition_sound : forall (P : Env -> Prop) l,
  (forall rho, P rho -> eval_lit rho l = true -> False) ->
  (forall rho, P rho -> eval_lit rho (neg_lit l) = true -> False) ->
  forall rho, P rho -> False.
Proof.
  intros P l Hleft Hright rho HP.
  destruct (eval_lit rho l) eqn:El.
  - exact (Hleft rho HP El).
  - apply (Hright rho HP). rewrite eval_neg_lit, El. reflexivity.
Qed.

(* --- 9. One-Way Binary Implication Graph (BIG) Soundness ----------------- *)

(* Directed implication edge in the Binary Implication Graph:
   each binary clause `(x \/ y)` induces `~x -> y` and `~y -> x`. *)
Inductive big_edge (bins : list (Lit * Lit)) : Lit -> Lit -> Prop :=
| big_edge_lr : forall x y,
    In (x, y) bins -> big_edge bins (neg_lit x) y
| big_edge_rl : forall x y,
    In (x, y) bins -> big_edge bins (neg_lit y) x.

(* Reflexive-transitive reachability `a ->* b` in the BIG. *)
Inductive big_reach (bins : list (Lit * Lit)) : Lit -> Lit -> Prop :=
| big_reach_refl : forall a, big_reach bins a a
| big_reach_step : forall a b c,
    big_edge bins a b -> big_reach bins b c -> big_reach bins a c.

Lemma big_edge_sound : forall rho bins a b,
  Forall (fun p => sat_bin rho (fst p) (snd p)) bins ->
  big_edge bins a b ->
  eval_lit rho a = true ->
  eval_lit rho b = true.
Proof.
  intros rho bins a b Hbins Hedge Ha.
  destruct Hedge as [x y Hin | x y Hin];
    rewrite Forall_forall in Hbins;
    pose proof (Hbins (x, y) Hin) as Hsat; simpl in Hsat;
    rewrite eval_neg_lit in Ha;
    destruct Hsat as [Hx | Hy].
  - rewrite Hx in Ha; discriminate.
  - exact Hy.
  - exact Hx.
  - rewrite Hy in Ha; discriminate.
Qed.

Theorem big_reach_sound : forall rho bins a b,
  Forall (fun p => sat_bin rho (fst p) (snd p)) bins ->
  big_reach bins a b ->
  eval_lit rho a = true ->
  eval_lit rho b = true.
Proof.
  intros rho bins a b Hbins Hreach.
  induction Hreach as [a | a b c Hedge Hrest IH].
  - intro Ha; exact Ha.
  - intro Ha. apply IH. exact (big_edge_sound rho bins a b Hbins Hedge Ha).
Qed.

(* 9a. One-Way Failed Literal: `s ->* ~s` entails unit `~s`. *)
Theorem oneway_failed_lit_sound : forall rho bins s,
  Forall (fun p => sat_bin rho (fst p) (snd p)) bins ->
  big_reach bins s (neg_lit s) ->
  eval_lit rho (neg_lit s) = true.
Proof.
  intros rho bins s Hbins Hreach.
  destruct (eval_lit rho s) eqn:Es.
  - exact (big_reach_sound rho bins s (neg_lit s) Hbins Hreach Es).
  - rewrite eval_neg_lit, Es. reflexivity.
Qed.

(* 9b. One-Way Binary Subsumption: `~u ->* v` with `u, v in cl` entails `sat_clause rho cl`. *)
Theorem oneway_bin_subsumption_sound : forall rho bins u v cl,
  Forall (fun p => sat_bin rho (fst p) (snd p)) bins ->
  big_reach bins (neg_lit u) v ->
  In u cl ->
  In v cl ->
  sat_clause rho cl.
Proof.
  intros rho bins u v cl Hbins Hreach Hinu Hinv.
  unfold sat_clause. rewrite Exists_exists.
  destruct (eval_lit rho u) eqn:Eu.
  - exists u. split; [exact Hinu | exact Eu].
  - exists v. split; [exact Hinv |].
    apply (big_reach_sound rho bins (neg_lit u) v Hbins Hreach).
    rewrite eval_neg_lit, Eu. reflexivity.
Qed.

(* 9c. One-Way Binary Strengthening (Asymmetric Literal Elimination):
   `u ->* v` with `v in cl` and `v <> u` preserves exact satisfaction when `u` is dropped. *)
Theorem oneway_bin_strengthening_sound : forall rho bins u v cl,
  Forall (fun p => sat_bin rho (fst p) (snd p)) bins ->
  big_reach bins u v ->
  In v cl ->
  v <> u ->
  sat_clause rho cl <-> sat_clause rho (filter (fun l => negb (lit_eqb l u)) cl).
Proof.
  intros rho bins u v cl Hbins Hreach Hinv Hneq.
  unfold sat_clause. rewrite !Exists_exists. split.
  - intros [l [Hinl Hl]].
    destruct (lit_eqb l u) eqn:Elu.
    + apply lit_eqb_eq in Elu. subst l.
      exists v. split.
      * rewrite filter_In. split; [exact Hinv |].
        destruct (lit_eqb v u) eqn:Evu; [| reflexivity].
        apply lit_eqb_eq in Evu. contradiction.
      * exact (big_reach_sound rho bins u v Hbins Hreach Hl).
    + exists l. split.
      * rewrite filter_In. split; [exact Hinl | rewrite Elu; reflexivity].
      * exact Hl.
  - intros [l [Hinl Hl]].
    rewrite filter_In in Hinl. destruct Hinl as [Hinl _].
    exists l. split; [exact Hinl | exact Hl].
Qed.

Lemma big_reach_trans : forall bins a b c,
  big_reach bins a b ->
  big_reach bins b c ->
  big_reach bins a c.
Proof.
  intros bins a b c Hab Hbc.
  induction Hab as [a | a x y Hedge Hrest IH].
  - exact Hbc.
  - exact (big_reach_step bins a x c Hedge (IH Hbc)).
Qed.

(* In a failed-literal-free BIG, a path from `~a` to `b` cannot traverse the
   contrapositive edge `~b -> a`, since `~a ->* ~b -> a` forces failed literal `~a ->* a`. *)
Lemma trd_contrapositive_implies_failed_lit : forall bins a b,
  big_reach bins (neg_lit a) (neg_lit b) ->
  big_edge bins (neg_lit b) a ->
  big_reach bins (neg_lit a) a.
Proof.
  intros bins a b Hreach Hedge.
  apply (big_reach_trans bins (neg_lit a) (neg_lit b) a Hreach).
  exact (big_reach_step bins (neg_lit b) a a Hedge (big_reach_refl bins a)).
Qed.

(* 9d. Transitive Reduction (TRD) of Redundant Binary Clauses:
   If `(a, b)` is transitively entailed by the remaining binary clauses `bins'` (`~a ->* b`),
   then deleting `(a, b)` preserves exact satisfaction. *)
Theorem oneway_bin_trd_sound : forall rho bins' a b,
  Forall (fun p => sat_bin rho (fst p) (snd p)) bins' ->
  big_reach bins' (neg_lit a) b ->
  sat_bin rho a b.
Proof.
  intros rho bins' a b Hbins Hreach.
  unfold sat_bin.
  destruct (eval_lit rho a) eqn:Ea.
  - left; reflexivity.
  - right. apply (big_reach_sound rho bins' (neg_lit a) b Hbins Hreach).
    rewrite eval_neg_lit, Ea. reflexivity.
Qed.

(* --- 10. Multi-Variable Autarky Elimination Soundness -------------------- *)

Definition clause_touched (dom : Var -> bool) (cl : list Lit) : bool :=
  existsb (fun l => dom (fst l)) cl.

Definition apply_autarky (dom : Var -> bool) (pol : Env) (rho : Env) : Env :=
  fun v => if dom v then pol v else rho v.

(* A partial assignment `(dom, pol)` is an autarky for `F` iff every clause touched
   by `dom` contains a literal in `dom` satisfied by `pol`. *)
Definition is_autarky (dom : Var -> bool) (pol : Env) (F : list (list Lit)) : Prop :=
  Forall (fun cl =>
    clause_touched dom cl = true ->
    Exists (fun l => dom (fst l) = true /\ eval_lit pol l = true) cl) F.

Lemma eval_lit_apply_autarky_in : forall dom pol rho l,
  dom (fst l) = true ->
  eval_lit (apply_autarky dom pol rho) l = eval_lit pol l.
Proof.
  intros dom pol rho [v s] Hdom.
  unfold eval_lit, apply_autarky; simpl in *.
  rewrite Hdom. reflexivity.
Qed.

Lemma eval_lit_apply_autarky_out : forall dom pol rho l,
  dom (fst l) = false ->
  eval_lit (apply_autarky dom pol rho) l = eval_lit rho l.
Proof.
  intros dom pol rho [v s] Hdom.
  unfold eval_lit, apply_autarky; simpl in *.
  rewrite Hdom. reflexivity.
Qed.

(* Exact witness lifting: any model `rho` of the untouched clauses lifts via
   `apply_autarky dom pol rho` to a verified model of the full CNF `F`. *)
Theorem autarky_lift_sound : forall dom pol F rho,
  is_autarky dom pol F ->
  sat_cnf rho (filter (fun cl => negb (clause_touched dom cl)) F) ->
  sat_cnf (apply_autarky dom pol rho) F.
Proof.
  intros dom pol F rho Haut Hrem.
  unfold is_autarky, sat_cnf in *.
  rewrite Forall_forall in *.
  intros cl Hin.
  destruct (clause_touched dom cl) eqn:Htouch.
  - pose proof (Haut cl Hin Htouch) as Hsat.
    unfold sat_clause in *.
    rewrite Exists_exists in *.
    destruct Hsat as [l [Hinl [Hdom Hpol]]].
    exists l. split; [exact Hinl |].
    rewrite (eval_lit_apply_autarky_in dom pol rho l Hdom).
    exact Hpol.
  - assert (Hin_filt : In cl (filter (fun c => negb (clause_touched dom c)) F)).
    { rewrite filter_In. split; [exact Hin | rewrite Htouch; reflexivity]. }
    pose proof (Hrem cl Hin_filt) as Hsat.
    unfold sat_clause in *.
    rewrite Exists_exists in *.
    destruct Hsat as [l [Hinl Hl]].
    exists l. split; [exact Hinl |].
    assert (Hdom_f : dom (fst l) = false).
    { destruct (dom (fst l)) eqn:Ed; [| reflexivity].
      unfold clause_touched in Htouch.
      assert (Hex : existsb (fun x => dom (fst x)) cl = true).
      { rewrite existsb_exists. exists l. split; [exact Hinl | exact Ed]. }
      rewrite Hex in Htouch. discriminate. }
    rewrite (eval_lit_apply_autarky_out dom pol rho l Hdom_f).
    exact Hl.
Qed.

Theorem autarky_elim_equisat : forall dom pol F,
  is_autarky dom pol F ->
  (exists rho, sat_cnf rho F) <->
  (exists rho, sat_cnf rho (filter (fun cl => negb (clause_touched dom cl)) F)).
Proof.
  intros dom pol F Haut. split.
  - intros [rho Hsat]. exists rho.
    unfold sat_cnf in *. rewrite Forall_forall in *.
    intros cl Hin. rewrite filter_In in Hin. destruct Hin as [Hin _].
    exact (Hsat cl Hin).
  - intros [rho Hrem].
    exists (apply_autarky dom pol rho).
    exact (autarky_lift_sound dom pol F rho Haut Hrem).
Qed.

(* --- 11. Forward Subsumption & Asymmetric Self-Subsuming Resolution (SSR) - *)

(* 11a. Forward Subsumption: if every literal of `c1` occurs in `c2`, then `c1` entails `c2`. *)
Theorem forward_subsumption_sound : forall rho c1 c2,
  (forall l, In l c1 -> In l c2) ->
  sat_clause rho c1 ->
  sat_clause rho c2.
Proof.
  intros rho c1 c2 Hsub Hsat.
  unfold sat_clause in *. rewrite Exists_exists in *.
  destruct Hsat as [l [Hin Hl]].
  exists l. split; [exact (Hsub l Hin) | exact Hl].
Qed.

(* 11b. Asymmetric Self-Subsuming Resolution (SSR):
   If `c1` agrees with `c2` on every literal except `x` (where `neg_lit x` is dropped from `c2`),
   then `c1 /\ c2` entails `c2 \ {neg_lit x}` (strictly shrinking `c2`). *)
Theorem asymmetric_ssr_sound : forall rho x c1 c2,
  (forall l, In l c1 -> l = x \/ (l <> neg_lit x /\ In l c2)) ->
  sat_clause rho c1 ->
  sat_clause rho c2 ->
  sat_clause rho (filter (fun l => negb (lit_eqb l (neg_lit x))) c2).
Proof.
  intros rho x c1 c2 Hmatch Hsat1 Hsat2.
  unfold sat_clause in *. rewrite !Exists_exists in *.
  destruct Hsat1 as [l1 [Hin1 Hl1]].
  destruct (Hmatch l1 Hin1) as [Heqx | [Hneq Hin2]].
  - subst l1.
    destruct Hsat2 as [l2 [Hin2 Hl2]].
    exists l2. split.
    + rewrite filter_In. split; [exact Hin2 |].
      destruct (lit_eqb l2 (neg_lit x)) eqn:Eeq; [| reflexivity].
      apply lit_eqb_eq in Eeq. subst l2.
      rewrite eval_neg_lit, Hl1 in Hl2. discriminate.
    + exact Hl2.
  - exists l1. split.
    + rewrite filter_In. split; [exact Hin2 |].
      destruct (lit_eqb l1 (neg_lit x)) eqn:Eeq; [| reflexivity].
      apply lit_eqb_eq in Eeq. contradiction.
    + exact Hl1.
Qed.

(* --- 12. Clause Vivification (RUP / Asymmetric Tautology & Minimization) - *)

(* 12a. Asymmetric Tautology (RUP) Deletion:
   If `F` entails that falsifying every literal of `C` is contradictory, then `F` entails `C`. *)
Theorem vivify_delete_at_sound : forall rho F C,
  (sat_cnf rho F -> Forall (fun l => eval_lit rho l = false) C -> False) ->
  sat_cnf rho F ->
  sat_clause rho C.
Proof.
  intros rho F C Hrup HF.
  induction C as [| l rest IH].
  - exfalso. apply (Hrup HF). constructor.
  - destruct (eval_lit rho l) eqn:El.
    + left. exact El.
    + right. apply IH. intros HF' Hrest.
      apply (Hrup HF'). constructor; [exact El | exact Hrest].
Qed.

(* 12b. Vivification Prefix Strengthening:
   If `C'` is a subset of `C` entailed by `F` (via RUP conflict on `~C'`), then under `F`,
   `C'` holds and entails `C`, so replacing `C` by `C'` preserves exact satisfaction. *)
Theorem vivify_strengthen_sound : forall rho F C C',
  (forall l, In l C' -> In l C) ->
  (sat_cnf rho F -> Forall (fun l => eval_lit rho l = false) C' -> False) ->
  sat_cnf rho F ->
  sat_clause rho C <-> sat_clause rho C'.
Proof.
  intros rho F C C' Hsub Hrup HF. split.
  - intros _. exact (vivify_delete_at_sound rho F C' Hrup HF).
  - intro HC'. exact (forward_subsumption_sound rho C' C Hsub HC').
Qed.

(* 12c. Vivification Falsified-Literal Drop:
   If under `F`, falsifying every literal in prefix `P` forces `x` to false, then `x` can be
   dropped from `P ++ x :: R` while preserving exact satisfaction. *)
Theorem vivify_drop_falsified_lit_sound : forall rho F P x R,
  (sat_cnf rho F -> Forall (fun l => eval_lit rho l = false) P -> eval_lit rho x = false) ->
  sat_cnf rho F ->
  sat_clause rho (P ++ x :: R) <-> sat_clause rho (P ++ R).
Proof.
  intros rho F P x R Himp HF.
  unfold sat_clause. rewrite !Exists_exists. split.
  - intros [l [Hin Hl]].
    apply in_app_or in Hin. destruct Hin as [HinP | HinXR].
    + exists l. split; [apply in_or_app; left; exact HinP | exact Hl].
    + simpl in HinXR. destruct HinXR as [Heq | HinR].
      * subst l.
        (* Either some literal in `P` is already true, or all of `P` are false, contradicting `Hl`. *)
        assert (Hdec : (exists p, In p P /\ eval_lit rho p = true) \/
                       Forall (fun p => eval_lit rho p = false) P).
        { clear Himp HF Hl. induction P as [| p ps IHp].
          - right. constructor.
          - destruct (eval_lit rho p) eqn:Ep.
            + left. exists p. split; [left; reflexivity | exact Ep].
            + destruct IHp as [[q [Hinq Hq]] | Hall].
              * left. exists q. split; [right; exact Hinq | exact Hq].
              * right. constructor; [exact Ep | exact Hall]. }
        destruct Hdec as [[p [Hinp Hp]] | HallP].
        -- exists p. split; [apply in_or_app; left; exact Hinp | exact Hp].
        -- pose proof (Himp HF HallP) as Hxf. rewrite Hxf in Hl. discriminate.
      * exists l. split; [apply in_or_app; right; exact HinR | exact Hl].
  - intros [l [Hin Hl]].
    apply in_app_or in Hin. destruct Hin as [HinP | HinR].
    + exists l. split; [apply in_or_app; left; exact HinP | exact Hl].
    + exists l. split; [apply in_or_app; right; right; exact HinR | exact Hl].
Qed.

(* --- 13. In-Tree Failed-Literal, Backbone & Equivalence Probing ---------- *)

(* 13a. Level-0 Retention Soundness:
   Once a failed literal or backbone unit `u` is derived under `sat_cnf rho F` (via
   `probe_hbr_unit_sound` or `probe_hbr_backbone_sound`), retaining `u` as a permanent
   level-0 assumption preserves all models of `F`, so any subsequent probe over
   `(F /\ u)` remains sound for `F`. *)
Theorem fl_probe_level0_retention_sound : forall F u (Q : Env -> Prop),
  (forall rho, sat_cnf rho F -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho u = true -> Q rho) ->
  forall rho, sat_cnf rho F -> Q rho.
Proof.
  intros F u Q Hu HQ rho HF.
  exact (HQ rho HF (Hu rho HF)).
Qed.

(* 13b. Double-Conflict Refutation:
   If probing `+v` conflicts and probing `-v` (or propagating `~v` at level 0) conflicts,
   then `F` is unsatisfiable. *)
Theorem fl_probe_double_conflict_unsat : forall F v,
  (forall rho, sat_cnf rho F -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (v, false) = true -> False) ->
  forall rho, sat_cnf rho F -> False.
Proof.
  intros F v Hpos Hneg rho HF.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HF). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

(* --- 14. 3-Clause Case-Split Deduction (Units, HBR & Equivalences) ------- *)

(* 14a. 3-Clause Common-Implication Unit:
   If `(a \/ b \/ c) \in F` and each of `a`, `b`, `c` entails `u` under `F`,
   then `u` is a globally entailed unit of `F`. *)
Theorem clause3_case_split_unit_sound : forall F a b c u,
  In [a; b; c] F ->
  (forall rho, sat_cnf rho F -> eval_lit rho a = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho b = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho c = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho u = true.
Proof.
  intros F a b c u Hin Ha Hb Hc rho HF.
  unfold sat_cnf in HF. rewrite Forall_forall in HF.
  pose proof (HF [a; b; c] Hin) as Hcl.
  unfold sat_clause in Hcl.
  inversion Hcl as [? ? Hta | ? ? Hbc]; subst.
  - exact (Ha rho (proj2 (Forall_forall _ _) HF) Hta).
  - inversion Hbc as [? ? Htb | ? ? Hcc]; subst.
    + exact (Hb rho (proj2 (Forall_forall _ _) HF) Htb).
    + inversion Hcc as [? ? Htc | ? ? Hnil]; subst.
      * exact (Hc rho (proj2 (Forall_forall _ _) HF) Htc).
      * inversion Hnil.
Qed.

(* 14b. 3-Clause Two-of-Three Binary Implication:
   If `(a \/ b \/ c) \in F` and both `a` and `b` entail `u` under `F`,
   then `(u \/ c)` is globally entailed by `F`. *)
Theorem clause3_two_of_three_bin_sound : forall F a b c u,
  In [a; b; c] F ->
  (forall rho, sat_cnf rho F -> eval_lit rho a = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho b = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> sat_bin rho u c.
Proof.
  intros F a b c u Hin Ha Hb rho HF.
  unfold sat_bin.
  destruct (eval_lit rho u) eqn:Eu; [left; reflexivity |].
  right.
  assert (HF' : sat_cnf rho F) by exact HF.
  unfold sat_cnf in HF. rewrite Forall_forall in HF.
  pose proof (HF [a; b; c] Hin) as Hcl.
  unfold sat_clause in Hcl.
  inversion Hcl as [? ? Hta | ? ? Hbc]; subst.
  - pose proof (Ha rho HF' Hta) as Hu. rewrite Hu in Eu. discriminate.
  - inversion Hbc as [? ? Htb | ? ? Hcc]; subst.
    + pose proof (Hb rho HF' Htb) as Hu. rewrite Hu in Eu. discriminate.
    + inversion Hcc as [? ? Htc | ? ? Hnil]; subst.
      * exact Htc.
      * inversion Hnil.
Qed.

(* 14c. 3-Clause Case-Split Equivalence:
   If `(a \/ b \/ c) \in F`, `a => ~u`, `b => ~u`, and `c => u`,
   then `c <-> u` is a globally entailed equivalence of `F`. *)
Theorem clause3_case_split_equiv_sound : forall F a b c u,
  In [a; b; c] F ->
  (forall rho, sat_cnf rho F -> eval_lit rho a = true -> eval_lit rho (neg_lit u) = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho b = true -> eval_lit rho (neg_lit u) = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho c = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho c = eval_lit rho u.
Proof.
  intros F a b c u Hin Ha Hb Hc rho HF.
  pose proof (clause3_two_of_three_bin_sound F a b c (neg_lit u) Hin Ha Hb rho HF) as Hbin.
  unfold sat_bin in Hbin. rewrite eval_neg_lit in Hbin.
  destruct (eval_lit rho c) eqn:Ec.
  - symmetry. exact (Hc rho HF Ec).
  - destruct Hbin as [Hnu | Hct].
    + destruct (eval_lit rho u); [discriminate | reflexivity].
    + discriminate.
Qed.

(* --- 15. BIG-Powered Conditional Pure Literal (1-Var PR) ----------------- *)

(* Flipping a single variable `v` in an environment `rho`. *)
Lemma lit_eq_dec : forall (a b : Lit), {a = b} + {a <> b}.
Proof. intros [v1 p1] [v2 p2]. destruct (Nat.eq_dec v1 v2); destruct (Bool.bool_dec p1 p2); subst; try (left; reflexivity); right; intro H; inversion H; contradiction. Defined.

Definition flip_var (rho : Env) (v : Var) : Env :=
  fun w => if Nat.eqb w v then negb (rho v) else rho w.

Lemma eval_lit_flip_var_other : forall rho v l,
  fst l <> v ->
  eval_lit (flip_var rho v) l = eval_lit rho l.
Proof.
  intros rho v [w p] Hne.
  unfold eval_lit, flip_var; simpl in *.
  destruct (Nat.eqb_spec w v) as [Heq | _]; [contradiction | reflexivity].
Qed.

Lemma eval_lit_flip_var_same : forall rho q,
  eval_lit (flip_var rho (fst q)) q = negb (eval_lit rho q).
Proof.
  intros rho [v p].
  unfold eval_lit, flip_var; simpl.
  rewrite Nat.eqb_refl.
  destruct p, (rho v); reflexivity.
Qed.

(* 15a. Conditional Pure Literal Flip Lemma:
   If `rho |= F`, `eval_lit rho x = true`, `eval_lit rho q = true`, and every clause
   `C \in F` containing `q` also contains some literal `l` with `fst l <> fst q` entailed
   by `x` under `F`, then flipping `fst q` in `rho` still satisfies `F`. *)
Lemma conditional_pure_lit_flip_preserves_sat : forall F x q rho,
  fst x <> fst q ->
  (forall C, In C F -> In q C ->
     exists l, In l C /\ fst l <> fst q /\ (forall r, sat_cnf r F -> eval_lit r x = true -> eval_lit r l = true)) ->
  sat_cnf rho F ->
  eval_lit rho x = true ->
  eval_lit rho q = true ->
  sat_cnf (flip_var rho (fst q)) F.
Proof.
  intros F x q rho Hne Hcov HF Hx Hq.
  unfold sat_cnf. rewrite Forall_forall.
  intros C HinC.
  destruct (in_dec lit_eq_dec q C) as [Hinq | Hninq].
  - destruct (Hcov C HinC Hinq) as [l [Hinl [Hnel Himp]]].
    unfold sat_clause. rewrite Exists_exists.
    exists l. split; [exact Hinl |].
    rewrite eval_lit_flip_var_other by exact Hnel.
    exact (Himp rho HF Hx).
  - unfold sat_cnf in HF. rewrite Forall_forall in HF.
    pose proof (HF C HinC) as HsatC.
    unfold sat_clause in HsatC. rewrite Exists_exists in HsatC.
    destruct HsatC as [l [Hinl Hl]].
    destruct (Nat.eq_dec (fst l) (fst q)) as [Heqv | Hnev].
    + destruct l as [vl pl], q as [vq pq]; simpl in Heqv; subst vl.
      destruct (Bool.bool_dec pl pq) as [Heqp | Hnep].
      * subst pl. exfalso. exact (Hninq Hinl).
      * (* `pl <> pq` means `(vq, pl) = neg_lit (vq, pq)`, which is false under `rho` since `Hq`. *)
        exfalso.
        unfold eval_lit in Hl, Hq; simpl in Hl, Hq.
        destruct pl, pq, (rho vq); simpl in *; try contradiction; discriminate.
    + unfold sat_clause. rewrite Exists_exists.
      exists l. split; [exact Hinl |].
      rewrite eval_lit_flip_var_other by exact Hnev.
      exact Hl.
Qed.

(* 15b. Logically Entailed Conditional Pure Unit:
   If `x` entails `q` under `F` AND `x` covers every clause containing `q` via literals
   on variables `<> fst q`, then `~x` is LOGICALLY ENTAILED by `F` (zero lifting, confluent). *)
Theorem conditional_pure_lit_unit_sound : forall F x q,
  fst x <> fst q ->
  (forall r, sat_cnf r F -> eval_lit r x = true -> eval_lit r q = true) ->
  (forall C, In C F -> In q C ->
     exists l, In l C /\ fst l <> fst q /\ (forall r, sat_cnf r F -> eval_lit r x = true -> eval_lit r l = true)) ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true.
Proof.
  intros F x q Hne Hxq Hcov rho HF.
  rewrite eval_neg_lit.
  destruct (eval_lit rho x) eqn:Ex; [| reflexivity].
  exfalso.
  pose proof (Hxq rho HF Ex) as Hq.
  pose proof (conditional_pure_lit_flip_preserves_sat F x q rho Hne Hcov HF Ex Hq) as HF'.
  assert (Hx' : eval_lit (flip_var rho (fst q)) x = true).
  { rewrite eval_lit_flip_var_other by exact Hne. exact Ex. }
  pose proof (Hxq _ HF' Hx') as Hq'.
  rewrite eval_lit_flip_var_same, Hq in Hq'. simpl in Hq'. discriminate.
Qed.

(* 15c. Equisatisfiable 1-Var PR Binary Addition:
   If `x` covers every clause containing `q` via literals on variables `<> fst q`,
   then adding `(~x \/ ~q)` preserves satisfiability (and needs zero model lifting). *)
Theorem conditional_pure_lit_pr_equisat : forall F x q,
  fst x <> fst q ->
  (forall C, In C F -> In q C ->
     exists l, In l C /\ fst l <> fst q /\ (forall r, sat_cnf r F -> eval_lit r x = true -> eval_lit r l = true)) ->
  (exists rho, sat_cnf rho F) <-> (exists rho, sat_cnf rho ([neg_lit x; neg_lit q] :: F)).
Proof.
  intros F x q Hne Hcov. split.
  - intros [rho HF].
    destruct (eval_lit rho x) eqn:Ex; [| exists rho; constructor; [left; rewrite eval_neg_lit, Ex; reflexivity | exact HF]].
    destruct (eval_lit rho q) eqn:Eq; [| exists rho; constructor; [right; left; rewrite eval_neg_lit, Eq; reflexivity | exact HF]].
    exists (flip_var rho (fst q)). constructor.
    + right. left. rewrite eval_neg_lit, eval_lit_flip_var_same, Eq. reflexivity.
    + exact (conditional_pure_lit_flip_preserves_sat F x q rho Hne Hcov HF Ex Eq).
  - intros [rho Hsat]. inversion Hsat; subst. exists rho. assumption.
Qed.

(* --- 16. Selective Double Lookahead (Depth-2 Failed-Literal Probing) ----- *)

(* 16a. Level-1 Retention Soundness:
   Under `(sat_cnf rho F /\ eval_lit rho x = true)`, if assuming `y` conflicts,
   then `neg_lit y` holds under every model of `F /\ x`, so retaining `neg_lit y`
   at level 1 preserves all models of `F /\ x`. *)
Theorem double_lookahead_level1_retention_sound : forall F x y (Q : Env -> Prop),
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (neg_lit y) = true -> Q rho) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = true -> Q rho.
Proof.
  intros F x y Q Hconf HQ rho HF Hx.
  apply (HQ rho HF Hx).
  rewrite eval_neg_lit.
  destruct (eval_lit rho y) eqn:Ey; [exfalso; exact (Hconf rho HF Hx Ey) | reflexivity].
Qed.

(* 16b. Depth-2 Failed-Literal Soundness:
   If both `(F /\ x /\ +v)` and `(F /\ x /\ -v)` are unsatisfiable, then
   `neg_lit x` is logically entailed by `F` (zero model lifting). *)
Theorem double_lookahead_failed_lit_sound : forall F x v,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, false) = true -> False) ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true.
Proof.
  intros F x v Hpos Hneg rho HF.
  rewrite eval_neg_lit.
  destruct (eval_lit rho x) eqn:Ex; [| reflexivity].
  exfalso.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF Ex). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HF Ex). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

(* 16c. Depth-2 Retained Binary Soundness:
   If `(F /\ x /\ y)` is unsatisfiable (whether directly or after sound level-1
   retention), then the binary clause `[neg_lit x; neg_lit y]` is logically
   entailed by `F` (zero model lifting). *)
Theorem double_lookahead_binary_sound : forall F x y,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> False) ->
  forall rho, sat_cnf rho F -> sat_clause rho [neg_lit x; neg_lit y].
Proof.
  intros F x y Hconf rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - right. left. rewrite eval_neg_lit.
    destruct (eval_lit rho y) eqn:Ey; [exfalso; exact (Hconf rho HF Ex Ey) | reflexivity].
  - left. rewrite eval_neg_lit, Ex. reflexivity.
Qed.

(* 16d. Depth-2 Cross-Polarity Backbone Unit Soundness:
   If `(F /\ x /\ y)` is unsatisfiable (so `x -> ~y` at depth 2) and
   `F /\ ~x` entails `~y` (from cached depth-1 `I_1(~x)`), then `~y` is
   globally entailed by `F`. *)
Theorem double_lookahead_backbone_unit_sound : forall F x y,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true -> eval_lit rho (neg_lit y) = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit y) = true.
Proof.
  intros F x y Hconf Hnegx rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - rewrite eval_neg_lit.
    destruct (eval_lit rho y) eqn:Ey; [exfalso; exact (Hconf rho HF Ex Ey) | reflexivity].
  - apply (Hnegx rho HF). rewrite eval_neg_lit, Ex. reflexivity.
Qed.

(* 16e. Depth-2 Cross-Polarity Equivalence Soundness:
   If `(F /\ x /\ y)` is unsatisfiable (so `x -> ~y` at depth 2) and
   `F /\ ~x` entails `y` (from cached depth-1 `I_1(~x)`), then `x <-> ~y`
   is globally entailed by `F`. *)
Theorem double_lookahead_equiv_sound : forall F x y,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true -> eval_lit rho y = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = eval_lit rho (neg_lit y).
Proof.
  intros F x y Hconf Hnegx rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - rewrite eval_neg_lit.
    destruct (eval_lit rho y) eqn:Ey; [exfalso; exact (Hconf rho HF Ex Ey) | reflexivity].
  - rewrite eval_neg_lit.
    assert (Hnx : eval_lit rho (neg_lit x) = true) by (rewrite eval_neg_lit, Ex; reflexivity).
    rewrite (Hnegx rho HF Hnx). reflexivity.
Qed.

(* 16f. Depth-2 Inner Backbone Retention Soundness (DL v2):
   Under `(F /\ x)`, if both `(F /\ x /\ +v)` and `(F /\ x /\ -v)` entail `u`
   (i.e. `u \in I(x, +v) \cap I(x, -v)`), then `u` holds under every model of
   `F /\ x`. Retaining `u` at level 1 preserves all models of `F /\ x` and
   justifies publishing the binary `[neg_lit x; u]` (zero model lifting). *)
Theorem double_lookahead_inner_backbone_sound : forall F x v u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, true) = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, false) = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho u = true.
Proof.
  intros F x v u Hpos Hneg rho HF Hx.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF Hx). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HF Hx). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

Theorem double_lookahead_inner_backbone_binary_sound : forall F x v u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, true) = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, false) = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> sat_clause rho [neg_lit x; u].
Proof.
  intros F x v u Hpos Hneg rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - right. left. exact (double_lookahead_inner_backbone_sound F x v u Hpos Hneg rho HF Ex).
  - left. rewrite eval_neg_lit, Ex. reflexivity.
Qed.

(* 16g. Upgraded Implied-Set Cross-Polarity Harvesting (`I_k(x)` vs `I_k(~x)`):
   Once `imp_slab` upgrades cached `I(x)` from depth-1 to depth-2/3 `I_k(x)`,
   any literal `u` entailed by both `F /\ x` and `F /\ ~x` is a global backbone
   unit (`F |= u`), and any `u` with `F /\ x |= u` and `F /\ ~x |= ~u` is a
   global equivalence (`F |= x <-> u`), symmetrically in either probe order. *)
Theorem double_lookahead_upgraded_backbone_sound : forall F x u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho u = true.
Proof.
  intros F x u Hx Hnx rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - exact (Hx rho HF Ex).
  - apply (Hnx rho HF). rewrite eval_neg_lit, Ex. reflexivity.
Qed.

Theorem double_lookahead_upgraded_equiv_sound : forall F x u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true -> eval_lit rho (neg_lit u) = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = eval_lit rho u.
Proof.
  intros F x u Hx Hnx rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - symmetry. exact (Hx rho HF Ex).
  - assert (Hnx_true : eval_lit rho (neg_lit x) = true) by (rewrite eval_neg_lit, Ex; reflexivity).
    pose proof (Hnx rho HF Hnx_true) as Hnu.
    rewrite eval_neg_lit in Hnu.
    destruct (eval_lit rho u); [discriminate | reflexivity].
Qed.

(* --- 17. Monien-Speckenmeyer Splitting & Asymmetric 2-Clause Perturbation - *)

(* A branch cube `K` is satisfied by `rho` iff every literal in `K` evaluates to true. *)
Definition sat_cube (rho : Env) (K : list Lit) : Prop :=
  Forall (fun l => eval_lit rho l = true) K.

(* Monien-Speckenmeyer disjoint cube decomposition of a clause `C`:
   `[l_0]`, `[~l_0; l_1]`, ..., `[~l_0; ...; ~l_{k-2}; l_{k-1}]`. *)
Fixpoint ms_cubes (C : list Lit) : list (list Lit) :=
  match C with
  | [] => []
  | l :: rest => [l] :: map (cons (neg_lit l)) (ms_cubes rest)
  end.

(* 17a. General k-Clause Monien-Speckenmeyer Exact Partition:
   `rho` satisfies clause `C` iff `rho` satisfies some cube `K` in `ms_cubes C`. *)
Theorem ms_kclause_partition_iff : forall rho C,
  sat_clause rho C <-> Exists (sat_cube rho) (ms_cubes C).
Proof.
  intros rho C. induction C as [| l rest IH]; simpl.
  - split; intro H; inversion H.
  - split.
    + intro Hsat. destruct (eval_lit rho l) eqn:El.
      * left. constructor; [exact El | constructor].
      * right. inversion Hsat as [? ? Hl | ? ? Hrest]; [congruence |].
        apply IH in Hrest. rewrite Exists_map.
        eapply Exists_impl; [| exact Hrest].
        intros K HK. constructor; [rewrite eval_neg_lit, El; reflexivity | exact HK].
    + intro Hex. inversion Hex as [? ? HK | ? ? Hrest].
      * inversion HK; subst. left; assumption.
      * right. apply IH. rewrite Exists_map in Hrest.
        eapply Exists_impl; [| exact Hrest].
        intros K' HK'. inversion HK'; subst; assumption.
Qed.

(* 17b. General k-Clause Monien-Speckenmeyer Pairwise Disjointness:
   No assignment `rho` satisfies two distinct cubes emitted by `ms_cubes C`. *)
Lemma ms_cubes_disjoint : forall rho C i j Ki Kj,
  nth_error (ms_cubes C) i = Some Ki ->
  nth_error (ms_cubes C) j = Some Kj ->
  sat_cube rho Ki ->
  sat_cube rho Kj ->
  i = j.
Proof.
  intros rho C. induction C as [| l rest IH]; intros [| i'] [| j'] Ki Kj Hi Hj HKi HKj; simpl in *.
  - discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
  - reflexivity.
  - inversion Hi; subst.
    rewrite nth_error_map in Hj.
    destruct (nth_error (ms_cubes rest) j') as [K'|] eqn:Heq; [| discriminate].
    inversion Hj; subst.
    inversion HKi as [| ? ? Hl _]. inversion HKj as [| ? ? Hnl _].
    rewrite eval_neg_lit, Hl in Hnl. discriminate.
  - inversion Hj; subst.
    rewrite nth_error_map in Hi.
    destruct (nth_error (ms_cubes rest) i') as [K'|] eqn:Heq; [| discriminate].
    inversion Hi; subst.
    inversion HKj as [| ? ? Hl _]. inversion HKi as [| ? ? Hnl _].
    rewrite eval_neg_lit, Hl in Hnl. discriminate.
  - rewrite nth_error_map in Hi, Hj.
    destruct (nth_error (ms_cubes rest) i') as [Ki'|] eqn:Heqi; [| discriminate].
    destruct (nth_error (ms_cubes rest) j') as [Kj'|] eqn:Heqj; [| discriminate].
    inversion Hi; subst. inversion Hj; subst.
    inversion HKi; subst. inversion HKj; subst.
    f_equal. eapply IH; eauto.
Qed.

(* 17c. Exact 2-Clause Monien-Speckenmeyer Order Invariance:
   For any binary clause `[a; b] \in F`, choosing ordering `(a, b)` vs `(b, a)`
   (as `asymm_ms_2cl` does to maximize `(d(~a)+1)*(d(a)+d(~b)+1)`) preserves
   exact satisfiability and partitions the exact same set of models of `F`. *)
Theorem ms_2clause_order_equiv : forall F a b,
  In [a; b] F ->
  forall rho,
    sat_cnf rho F <->
    ((sat_cnf rho F /\ sat_cube rho [a]) \/
     (sat_cnf rho F /\ sat_cube rho [neg_lit a; b])).
Proof.
  intros F a b Hin rho. split.
  - intro HF.
    assert (Hcl : sat_clause rho [a; b]) by (eapply Forall_forall; eauto).
    apply ms_kclause_partition_iff in Hcl. simpl in Hcl.
    inversion Hcl as [? ? Ha | ? ? Hrest]; [left; split; assumption |].
    inversion Hrest as [? ? Hab | ? ? Hnil]; [right; split; assumption | inversion Hnil].
  - intros [[HF _] | [HF _]]; exact HF.
Qed.

Theorem ms_2clause_swap_preserves_sat : forall F a b,
  In [a; b] F ->
  ((exists rho, sat_cnf rho F /\ sat_cube rho [a]) \/
   (exists rho, sat_cnf rho F /\ sat_cube rho [neg_lit a; b])) <->
  ((exists rho, sat_cnf rho F /\ sat_cube rho [b]) \/
   (exists rho, sat_cnf rho F /\ sat_cube rho [neg_lit b; a])).
Proof.
  intros F a b Hin.
  assert (Hswap : forall rho, sat_cnf rho F -> sat_clause rho [b; a]).
  { intros rho HF.
    assert (Hcl : sat_clause rho [a; b]) by (eapply Forall_forall; eauto).
    inversion Hcl as [? ? Ha | ? ? Hb]; [right; left; exact Ha |].
    inversion Hb as [? ? Hb' | ? ? Hnil]; [left; exact Hb' | inversion Hnil]. }
  split.
  - intros [[rho [HF _]] | [rho [HF _]]].
    + pose proof (Hswap rho HF) as Hba.
      apply ms_kclause_partition_iff in Hba; simpl in Hba.
      inversion Hba as [? ? Hb | ? ? Hrest];
        [left; exists rho; split; assumption |].
      inversion Hrest as [? ? Hba' | ? ? Hnil];
        [right; exists rho; split; assumption | inversion Hnil].
    + pose proof (Hswap rho HF) as Hba.
      apply ms_kclause_partition_iff in Hba; simpl in Hba.
      inversion Hba as [? ? Hb | ? ? Hrest];
        [left; exists rho; split; assumption |].
      inversion Hrest as [? ? Hba' | ? ? Hnil];
        [right; exists rho; split; assumption | inversion Hnil].
  - intros [[rho [HF _]] | [rho [HF _]]].
    + apply (ms_2clause_order_equiv F a b Hin rho) in HF.
      destruct HF as [[HF' Ha] | [HF' Hab]];
        [left; exists rho; split; assumption | right; exists rho; split; assumption].
    + apply (ms_2clause_order_equiv F a b Hin rho) in HF.
      destruct HF as [[HF' Ha] | [HF' Hab]];
        [left; exists rho; split; assumption | right; exists rho; split; assumption].
Qed.

(* 17d. Asymmetric 2-Clause Shrinkage Semantics (Why `S(a, b)` Models Both Branches):
   On Branch 1 (`sat_cube rho [a]`), every occurrence of `neg_lit a` in any clause `C`
   is falsified and can be dropped without changing `sat_clause rho C`.
   On Branch 2 (`sat_cube rho [neg_lit a; b]`), BOTH `a` AND `neg_lit b` are falsified
   and can be dropped simultaneously from every clause `C`. *)
Fixpoint drop_lit (x : Lit) (C : list Lit) : list Lit :=
  match C with
  | [] => []
  | l :: rest => if lit_eqb l x then drop_lit x rest else l :: drop_lit x rest
  end.

Lemma sat_clause_drop_false_lit : forall rho x C,
  eval_lit rho x = false ->
  sat_clause rho C <-> sat_clause rho (drop_lit x C).
Proof.
  intros rho x C Hx. induction C as [| l rest IH]; simpl.
  - tauto.
  - destruct (lit_eqb l x) eqn:Eeq.
    + apply lit_eqb_eq in Eeq; subst. split.
      * intro H. inversion H; [congruence | apply IH; assumption].
      * intro H. right. apply IH; assumption.
    + split; intro H; inversion H; [left; assumption | right; apply IH; assumption |
                                    left; assumption | right; apply IH; assumption].
Qed.

Theorem ms_2clause_asymmetric_shrink : forall rho a b C,
  (sat_cube rho [a] ->
     sat_clause rho C <-> sat_clause rho (drop_lit (neg_lit a) C)) /\
  (sat_cube rho [neg_lit a; b] ->
     sat_clause rho C <-> sat_clause rho (drop_lit (neg_lit b) (drop_lit a C))).
Proof.
  intros rho a b C. split.
  - intro Ha. inversion Ha as [| ? ? Hta _].
    apply sat_clause_drop_false_lit. rewrite eval_neg_lit, Hta. reflexivity.
  - intro Hab. inversion Hab as [| ? ? Hna Hb]. inversion Hb as [| ? ? Htb _].
    assert (Hfa : eval_lit rho a = false).
    { rewrite eval_neg_lit in Hna. destruct (eval_lit rho a); [discriminate | reflexivity]. }
    assert (Hfb : eval_lit rho (neg_lit b) = false).
    { rewrite eval_neg_lit, Htb. reflexivity. }
    etransitivity; [apply (sat_clause_drop_false_lit rho a C Hfa) |].
    apply (sat_clause_drop_false_lit rho (neg_lit b) _ Hfb).
Qed.

(* --- 18. Criticality-Gated Selective Triple Lookahead (Depth-3 Probing) -- *)

(* 18a. Level-2 Retention Soundness:
   Under `(F /\ x /\ y)`, if assuming `z` leads to conflict (`F /\ x /\ y /\ z -> False`),
   then `neg_lit z` holds in every model of `F /\ x /\ y`. Retaining `neg_lit z`
   at level 2 therefore preserves every model of `F /\ x /\ y` across subsequent
   level-3 probes inside the same `(x, y)` sub-universe. *)
Theorem triple_lookahead_level2_retention_sound : forall F x y z (Q : Env -> Prop),
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho z = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (neg_lit z) = true -> Q rho) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> Q rho.
Proof.
  intros F x y z Q Hconf HQ rho HF Hx Hy.
  apply (HQ rho HF Hx Hy).
  rewrite eval_neg_lit.
  destruct (eval_lit rho z) eqn:Ez; [exfalso; exact (Hconf rho HF Hx Hy Ez) | reflexivity].
Qed.

(* 18b. Level-2 Inner Backbone Retention Soundness:
   Under `(F /\ x /\ y)`, if both `(F /\ x /\ y /\ +v)` and `(F /\ x /\ y /\ -v)`
   entail `u`, then `F /\ x /\ y |= u`, so retaining `u` at level 2 preserves all
   models of `F /\ x /\ y`. *)
Theorem triple_lookahead_level2_inner_backbone_sound : forall F x y v u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, true) = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, false) = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho u = true.
Proof.
  intros F x y v u Hpos Hneg rho HF Hx Hy.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF Hx Hy). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HF Hx Hy). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

(* 18c. Depth-3 Level-2 Refutation -> Level-1 Retention Soundness:
   If both `(F /\ x /\ y /\ +v)` and `(F /\ x /\ y /\ -v)` are unsatisfiable
   (directly or after any finite sequence of sound level-2 retentions), then
   `(F /\ x /\ y)` is unsatisfiable, so `F /\ x |= neg_lit y`. Escalating
   `neg_lit y` back to level 1 preserves all models of `F /\ x`. *)
Theorem triple_lookahead_level2_refutation_sound : forall F x y v,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, false) = true -> False) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (neg_lit y) = true.
Proof.
  intros F x y v Hpos Hneg rho HF Hx.
  rewrite eval_neg_lit.
  destruct (eval_lit rho y) eqn:Ey; [| reflexivity].
  exfalso.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF Hx Ey). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HF Hx Ey). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

(* 18d. Depth-3 Retained Binary Soundness:
   A depth-3 refutation of `(F /\ x /\ y)` via variable `v` entails the level-0
   binary clause `[neg_lit x; neg_lit y]` with zero model lifting. *)
Theorem triple_lookahead_binary_sound : forall F x y v,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, false) = true -> False) ->
  forall rho, sat_cnf rho F -> sat_clause rho [neg_lit x; neg_lit y].
Proof.
  intros F x y v Hpos Hneg rho HF.
  destruct (eval_lit rho x) eqn:Ex.
  - right. left. exact (triple_lookahead_level2_refutation_sound F x y v Hpos Hneg rho HF Ex).
  - left. rewrite eval_neg_lit, Ex. reflexivity.
Qed.

(* 18e. Depth-3 Failed-Literal Soundness (Root-Return Firewall):
   If depth-3 refutes `(F /\ x /\ y)` (so `F /\ x |= neg_lit y`), and retaining
   `neg_lit y` at level 1 conflicts under `F /\ x`, then `F |= neg_lit x` holds
   at level 0 with zero model lifting and without invoking branching/splitting. *)
Theorem triple_lookahead_failed_lit_sound : forall F x y v,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, false) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (neg_lit y) = true -> False) ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true.
Proof.
  intros F x y v Hpos Hneg Hret rho HF.
  rewrite eval_neg_lit.
  destruct (eval_lit rho x) eqn:Ex; [| reflexivity].
  exfalso.
  apply (Hret rho HF Ex).
  exact (triple_lookahead_level2_refutation_sound F x y v Hpos Hneg rho HF Ex).
Qed.

(* 18f. Depth-3 Cross-Polarity Backbone & Equivalence Harvesting:
   Any literal `u` entailed at level 1 after sound depth-3 escalation under `x`
   (recorded in `I_3(x)`), matched against cached `I(~x)`, yields a globally
   entailed level-0 backbone unit or literal equivalence with zero model lifting. *)
Theorem triple_lookahead_backbone_unit_sound : forall F x y v u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, false) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (neg_lit y) = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho u = true.
Proof.
  intros F x y v u Hpos Hneg Hx_u Hnx_u rho HF.
  apply (double_lookahead_upgraded_backbone_sound F x u); [| exact Hnx_u | exact HF].
  intros rho' HF' Hx'.
  apply (Hx_u rho' HF' Hx').
  exact (triple_lookahead_level2_refutation_sound F x y v Hpos Hneg rho' HF' Hx').
Qed.

Theorem triple_lookahead_equiv_sound : forall F x y v u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, true) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho y = true -> eval_lit rho (v, false) = true -> False) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (neg_lit y) = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true -> eval_lit rho (neg_lit u) = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = eval_lit rho u.
Proof.
  intros F x y v u Hpos Hneg Hx_u Hnx_nu rho HF.
  apply (double_lookahead_upgraded_equiv_sound F x u); [| exact Hnx_nu | exact HF].
  intros rho' HF' Hx'.
  apply (Hx_u rho' HF' Hx').
  exact (triple_lookahead_level2_refutation_sound F x y v Hpos Hneg rho' HF' Hx').
Qed.

(* ========================================================================= *)
(* 19. Residual 2-SAT Percolation Refutation, Transient BIG SCC Harvesting,  *)
(*     TL Level-2 Cross-Polarity Escalation & Exact Binary Variable Split    *)
(* ========================================================================= *)

(* 19a. Residual 2-SAT Percolation Refutation (`run_residual_2sat_scc`):
   If `F /\ x` entails every clause in a residual binary projection `B`
   (original surviving binaries plus length >= 3 clauses reduced to 2 literals
   under the level-1 trail) and `B` is unsatisfiable (e.g. Tarjan SCC finds
   `comp[+v] = comp[-v]`), then `F |= neg_lit x` with zero model lifting. *)
Theorem residual_2sat_percolation_refutation_sound : forall F B x,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> sat_cnf rho B) ->
  (forall rho, ~ sat_cnf rho B) ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true.
Proof.
  intros F B x Hent Hunsat rho HF.
  rewrite eval_neg_lit.
  destruct (eval_lit rho x) eqn:Ex; [| reflexivity].
  exfalso. exact (Hunsat rho (Hent rho HF Ex)).
Qed.

(* 19b. Transient BIG SCC Equivalence & UNSAT Harvesting (`run_transient_bin_scc`):
   If `F` entails every edge of a binary implication set `B` (original binaries
   plus transient HBR and 3-clause two-of-three binaries), then any symmetric
   implication pair `a ->* b` and `b ->* a` entailed by `B` yields an exact
   level-0 equivalence `a <-> b` (and `v <-> ~v` yields global UNSAT). *)
Theorem transient_bin_scc_equiv_sound : forall F B a b,
  (forall rho, sat_cnf rho F -> sat_cnf rho B) ->
  (forall rho, sat_cnf rho B -> eval_lit rho a = true -> eval_lit rho b = true) ->
  (forall rho, sat_cnf rho B -> eval_lit rho b = true -> eval_lit rho a = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho a = eval_lit rho b.
Proof.
  intros F B a b Hent Hab Hba rho HF.
  pose proof (Hent rho HF) as HB.
  destruct (eval_lit rho a) eqn:Ea, (eval_lit rho b) eqn:Eb; try reflexivity.
  - pose proof (Hab rho HB Ea) as Hb. rewrite Eb in Hb. discriminate.
  - pose proof (Hba rho HB Eb) as Ha. rewrite Ea in Ha. discriminate.
Qed.

(* 19c. Depth-3 Level-2 Cross-Polarity Backbone Escalation (`I_2(x, +y) \cap I_2(x, -y)`):
   If both `(F /\ x /\ +y)` and `(F /\ x /\ -y)` entail `u` (after any sound
   level-2 retentions from inner `z` probes), then `F /\ x |= u`, justifying
   escalating `u` back to level 1 under `x`. *)
Theorem tl_cross_polarity_level1_escalation_sound : forall F x v u,
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, true) = true -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho (v, false) = true -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> eval_lit rho x = true -> eval_lit rho u = true.
Proof.
  intros F x v u Hpos Hneg rho HF Hx.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF Hx). unfold eval_lit; simpl; rewrite Ev; reflexivity.
  - apply (Hneg rho HF Hx). unfold eval_lit; simpl; rewrite Ev; reflexivity.
Qed.

(* 19d. Exact Variable Partition (`SplitRule::BigMs` when `min_len == 2`):
   Splitting `F` into the two disjoint unit cubes `[+v]` and `[-v]` is exact
   and preserves satisfiability bidirectionally. *)
Theorem binary_var_split_exact_partition : forall F (v : Var),
  (exists rho, sat_cnf rho F) <->
  ((exists rho, sat_cnf rho F /\ eval_lit rho (v, true) = true) \/
   (exists rho, sat_cnf rho F /\ eval_lit rho (v, false) = true)).
Proof.
  intros F v. split.
  - intros [rho HF]. destruct (rho v) eqn:Ev.
    + left. exists rho. split; [exact HF | unfold eval_lit; simpl; rewrite Ev; reflexivity].
    + right. exists rho. split; [exact HF | unfold eval_lit; simpl; rewrite Ev; reflexivity].
  - intros [[rho [HF _]] | [rho [HF _]]]; exists rho; exact HF.
Qed.

(* ========================================================================= *)
(* 20. Inductive Deep Wavefront Dilemma & Supercritical Percolation (d >= 4) *)
(*     ("The Supercriticality Conjecture": arbitrary-depth dilemma soundness *)
(*      under any supercritical wavefront gating schedule wf_bins / wf_vars) *)
(* ========================================================================= *)

(* Note on the empirical Supercriticality Conjecture:
   On critical random 3-SAT expanders (n = 150..240, alpha ~ 4.267),
   residual 2-SAT wavefront density `r = wf_bins / wf_vars` exhibits a sharp
   percolation sigmoid for deep dilemma refutation probability:
     r < 0.65: ~1.5%  |  r in [0.75, 0.85): ~44%  |  r in [0.85, 0.95): ~78%
     r in [0.95, 1.10): ~96%  |  r >= 1.10: 100%.
   The theorems below prove that arbitrary-depth Wavefront Dilemma refutations
   are unconditionally sound for ANY gating predicate (including the empirical
   supercritical staircase 0.75 / 0.85 / 0.95 at depths 4 / 5 / 6). *)

(* Uses `sat_cube` defined in Section 17 (`Forall (fun l => eval_lit rho l = true) A`). *)

(* 20a. Arbitrary-Depth Failed-Branch Retention:
   For any assumption cube `A`, if `F /\ A /\ l` is unsatisfiable, then
   every model of `F /\ A` satisfies `neg_lit l`. *)
Theorem deep_dilemma_failed_branch_sound : forall F A l,
  (forall rho, sat_cnf rho F -> sat_cube rho (l :: A) -> False) ->
  forall rho, sat_cnf rho F -> sat_cube rho A -> eval_lit rho (neg_lit l) = true.
Proof.
  intros F A l Hunsat rho HF HA.
  rewrite eval_neg_lit.
  destruct (eval_lit rho l) eqn:El; [| reflexivity].
  exfalso. apply (Hunsat rho HF).
  constructor; [exact El | exact HA].
Qed.

(* 20b. Arbitrary-Depth Cross-Polarity Dilemma Intersection:
   For any assumption cube `A` and variable `v`, if both `F /\ A /\ +v` and
   `F /\ A /\ -v` entail `u`, then `F /\ A` entails `u`. *)
Theorem deep_dilemma_intersection_sound : forall F A (v : Var) u,
  (forall rho, sat_cnf rho F -> sat_cube rho ((v, true) :: A) -> eval_lit rho u = true) ->
  (forall rho, sat_cnf rho F -> sat_cube rho ((v, false) :: A) -> eval_lit rho u = true) ->
  forall rho, sat_cnf rho F -> sat_cube rho A -> eval_lit rho u = true.
Proof.
  intros F A v u Hpos Hneg rho HF HA.
  destruct (rho v) eqn:Ev.
  - apply (Hpos rho HF). constructor; [unfold eval_lit; simpl; rewrite Ev; reflexivity | exact HA].
  - apply (Hneg rho HF). constructor; [unfold eval_lit; simpl; rewrite Ev; reflexivity | exact HA].
Qed.

(* 20c. Arbitrary-Depth Residual 2-SAT Percolation Refutation:
   If `F /\ A` entails every clause of a residual binary projection `B`
   (surviving binaries plus clauses shortened to 2 unassigned literals under `A`),
   and `B` is unsatisfiable (e.g. Tarjan SCC detects `v <-> ~v`), then `F /\ A` is UNSAT. *)
Theorem deep_dilemma_residual_2sat_refutation_sound : forall F A B,
  (forall rho, sat_cnf rho F -> sat_cube rho A -> sat_cnf rho B) ->
  (forall rho, ~ sat_cnf rho B) ->
  forall rho, sat_cnf rho F -> sat_cube rho A -> False.
Proof.
  intros F A B Hent Hunsat rho HF HA.
  exact (Hunsat rho (Hent rho HF HA)).
Qed.

(* 20d. Inductive Arbitrary-Depth Wavefront Dilemma Derivation Tree:
   Captures recursive `wavefront_dilemma_dive` across any depth `d >= 1`
   combining direct UP conflict, residual 2-SAT SCC percolation collapse,
   retained forced literals (from failed branches or cross-polarity intersections),
   and case-splitting both polarities of a wavefront variable `v`. *)
Inductive DilemmaRefutes (F : list (list Lit)) : list Lit -> Prop :=
  | DR_DirectUnsat : forall A,
      (forall rho, sat_cnf rho F -> sat_cube rho A -> False) ->
      DilemmaRefutes F A
  | DR_Residual2Sat : forall A B,
      (forall rho, sat_cnf rho F -> sat_cube rho A -> sat_cnf rho B) ->
      (forall rho, ~ sat_cnf rho B) ->
      DilemmaRefutes F A
  | DR_Retain : forall A u,
      (forall rho, sat_cnf rho F -> sat_cube rho A -> eval_lit rho u = true) ->
      DilemmaRefutes F (u :: A) ->
      DilemmaRefutes F A
  | DR_SplitRefute : forall A (v : Var),
      DilemmaRefutes F ((v, true) :: A) ->
      DilemmaRefutes F ((v, false) :: A) ->
      DilemmaRefutes F A.

Theorem deep_dilemma_refutation_tree_sound : forall F A,
  DilemmaRefutes F A ->
  forall rho, sat_cnf rho F -> sat_cube rho A -> False.
Proof.
  intros F A Hdr.
  induction Hdr; intros rho HF HA.
  - exact (H rho HF HA).
  - exact (deep_dilemma_residual_2sat_refutation_sound F A B H H0 rho HF HA).
  - apply (IHHdr rho HF). constructor; [exact (H rho HF HA) | exact HA].
  - destruct (rho v) eqn:Ev.
    + apply (IHHdr1 rho HF). constructor; [unfold eval_lit; simpl; rewrite Ev; reflexivity | exact HA].
    + apply (IHHdr2 rho HF). constructor; [unfold eval_lit; simpl; rewrite Ev; reflexivity | exact HA].
Qed.

(* 20e. Level-0 Failed-Literal Escalation Corollary ("Lightning Strike"):
   Any arbitrary-depth dilemma refutation of `F /\ [x]` entails `neg_lit x` at level 0
   with zero model lifting and without breaching the `reduce`/`split` firewall. *)
Theorem deep_dilemma_level0_failed_lit_sound : forall F x,
  DilemmaRefutes F [x] ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit x) = true.
Proof.
  intros F x Hdr rho HF.
  rewrite eval_neg_lit.
  destruct (eval_lit rho x) eqn:Ex; [| reflexivity].
  exfalso.
  apply (deep_dilemma_refutation_tree_sound F [x] Hdr rho HF).
  constructor; [exact Ex | constructor].
Qed.

(* ========================================================================= *)
(* 21. Surviving-Wave SAT Capture: Residual 2-SAT & Lewis/Aspvall            *)
(*     Renamable-Horn Inversion Theorem (`t3_fl_2sat_capture` &              *)
(*     `t3_fl_renhorn_capture` in `src/fl_probe.rs`)                         *)
(* ========================================================================= *)

(* Lewis/Aspvall pairwise 2-SAT renaming encoding for a clause:
   Every distinct literal pair (a, b) in clause C emits `(~a \/ ~b)`,
   enforcing that at most one literal of C evaluates to `true` under `rho`. *)
Fixpoint pair_with_neg (a : Lit) (rest : list Lit) : list (list Lit) :=
  match rest with
  | [] => []
  | b :: tl => [neg_lit a; neg_lit b] :: pair_with_neg a tl
  end.

Fixpoint ren_horn_clause_2sat (C : list Lit) : list (list Lit) :=
  match C with
  | [] => []
  | a :: tl => pair_with_neg a tl ++ ren_horn_clause_2sat tl
  end.

Fixpoint ren_horn_cnf_2sat (G : list (list Lit)) : list (list Lit) :=
  match G with
  | [] => []
  | C :: tl => ren_horn_clause_2sat C ++ ren_horn_cnf_2sat tl
  end.

(* 21a. Polarity-Inversion Evaluation Identity:
   Inverting an assignment `rho` to `fun v => negb (rho v)` negates every literal. *)
Lemma eval_lit_flip_env : forall (rho : Env) (l : Lit),
  eval_lit (fun v => negb (rho v)) l = negb (eval_lit rho l).
Proof.
  intros rho [v [|]]; unfold eval_lit; simpl; destruct (rho v); reflexivity.
Qed.

(* 21b. Clause-Level Lewis/Aspvall Renamable-Horn Inversion Theorem:
   For any clause `C` of length >= 2 (`a :: b :: rest`), if a 2-SAT assignment
   `rho` satisfies `ren_horn_clause_2sat C`, then `~rho` directly satisfies `C`
   (no Horn unit propagation pass is required when `C` has >= 2 literals). *)
Theorem ren_horn_clause_inversion_sound : forall (rho : Env) (a b : Lit) (rest : list Lit),
  sat_cnf rho (ren_horn_clause_2sat (a :: b :: rest)) ->
  sat_clause (fun v => negb (rho v)) (a :: b :: rest).
Proof.
  intros rho a b rest Hsat.
  unfold sat_cnf in Hsat. simpl in Hsat.
  inversion Hsat as [| ? ? Hab _]; subst.
  unfold sat_clause in Hab.
  inversion Hab as [? ? Ha | ? ? Hb]; subst.
  - apply Exists_cons_hd.
    rewrite eval_lit_flip_env.
    rewrite eval_neg_lit in Ha. exact Ha.
  - inversion Hb as [? ? Hb' | ? ? Hnil]; subst.
    + apply Exists_cons_tl, Exists_cons_hd.
      rewrite eval_lit_flip_env.
      rewrite eval_neg_lit in Hb'. exact Hb'.
    + inversion Hnil.
Qed.

(* 21c. CNF-Level Unit-Free Renamable-Horn Inversion Theorem:
   If every clause of a residual CNF `G` has length >= 2 (guaranteed at a UP
   fixpoint) and `rho` satisfies the Lewis/Aspvall 2-SAT renaming formula
   `ren_horn_cnf_2sat G`, then `fun v => negb (rho v)` is a model of `G`. *)
Theorem ren_horn_cnf_inversion_sound : forall (rho : Env) (G : list (list Lit)),
  Forall (fun C => 2 <= length C) G ->
  sat_cnf rho (ren_horn_cnf_2sat G) ->
  sat_cnf (fun v => negb (rho v)) G.
Proof.
  intros rho G Hlen Hsat.
  induction G as [| C tl IH].
  - constructor.
  - inversion Hlen as [| ? ? HC Htl]; subst.
    unfold sat_cnf in Hsat. simpl in Hsat.
    apply Forall_app in Hsat as [HsatC HsatTl].
    constructor.
    + destruct C as [| a [| b rest]]; simpl in HC; try lia.
      exact (ren_horn_clause_inversion_sound rho a b rest HsatC).
    + exact (IH Htl HsatTl).
Qed.

(* 21d. Surviving-Wave Residual 2-SAT Capture (`t3_fl_2sat_capture`):
   Under any consistent counterfactual wave (`assigned`, `rho_t`), if every
   clause `C` of `F` is either already satisfied by an assigned trail literal
   or has an unassigned residual subclause `R` satisfied by a Tarjan 2-SAT
   model `rho_2sat` on unassigned variables, then the merged assignment
   `rho_ext` is a global satisfying model of `F`. *)
Theorem wave_2sat_capture_sound :
  forall (F : list (list Lit)) (assigned : Var -> bool) (rho_t rho_2sat : Env),
    let rho_ext := fun v => if assigned v then rho_t v else rho_2sat v in
    Forall (fun C =>
      (exists l, In l C /\ assigned (fst l) = true /\ eval_lit rho_t l = true) \/
      (exists R, Forall (fun l => In l C /\ assigned (fst l) = false) R /\ sat_clause rho_2sat R)
    ) F ->
    sat_cnf rho_ext F.
Proof.
  intros F assigned rho_t rho_2sat rho_ext Hcov.
  unfold sat_cnf.
  rewrite Forall_forall in *.
  intros C HInC.
  destruct (Hcov C HInC) as [[l [HlC [Hass Hval]]] | [R [HR HsatR]]].
  - unfold sat_clause. apply Exists_exists.
    exists l. split; [exact HlC |].
    unfold rho_ext, eval_lit in *.
    rewrite Hass. exact Hval.
  - unfold sat_clause in *.
    apply Exists_exists in HsatR as [l [HlR Hval]].
    rewrite Forall_forall in HR.
    destruct (HR l HlR) as [HlC Hunass].
    apply Exists_exists.
    exists l. split; [exact HlC |].
    unfold rho_ext, eval_lit in *.
    rewrite Hunass. exact Hval.
Qed.

(* 21e. Surviving-Wave Renamable-Horn Capture (`t3_fl_renhorn_capture`):
   Under any consistent counterfactual wave (`assigned`, `rho_t`), if every
   clause `C` of `F` is either already satisfied by an assigned trail literal
   or has an unassigned residual subclause `R` of length >= 2 whose Lewis/Aspvall
   2-SAT renaming `ren_horn_clause_2sat R` is satisfied by `rho_rh`, then
   `rho_ext v := if assigned v then rho_t v else negb (rho_rh v)` is a global
   satisfying model of `F` (certifying `exists m, sat_cnf m F` in O(n + m)). *)
Theorem wave_renamable_horn_capture_sound :
  forall (F : list (list Lit)) (assigned : Var -> bool) (rho_t rho_rh : Env),
    let rho_ext := fun v => if assigned v then rho_t v else negb (rho_rh v) in
    Forall (fun C =>
      (exists l, In l C /\ assigned (fst l) = true /\ eval_lit rho_t l = true) \/
      (exists R,
         Forall (fun l => In l C /\ assigned (fst l) = false) R /\
         2 <= length R /\
         sat_cnf rho_rh (ren_horn_clause_2sat R))
    ) F ->
    sat_cnf rho_ext F.
Proof.
  intros F assigned rho_t rho_rh rho_ext Hcov.
  apply (wave_2sat_capture_sound F assigned rho_t (fun v => negb (rho_rh v))).
  rewrite Forall_forall in *.
  intros C HInC.
  destruct (Hcov C HInC) as [Hfixed | [R [HR [Hlen HsatRH]]]].
  - left. exact Hfixed.
  - right. exists R. split; [exact HR |].
    destruct R as [| a [| b rest]]; simpl in Hlen; try lia.
    exact (ren_horn_clause_inversion_sound rho_rh a b rest HsatRH).
Qed.

(* --- Native OCaml Extraction for Differential Fuzzing -------------------- *)

Extraction "spec/blackboard_oracle.ml"
  bb_empty
  bb_publish_unit
  bb_publish_equiv
  bb_publish_equiv_full
  bb_publish_bin
  triangle_hbr_units
  bb_publish_xor
  match_xor3_bin.
