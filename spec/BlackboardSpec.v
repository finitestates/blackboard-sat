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
  pose proof (Nat.div_mod w g Hg) as Hdm.
  rewrite Hw, Nat.add_0_r in Hdm. lia.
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
  pose proof (Nat.Div0.div_le_mono _ _ g Hle) as Hd.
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

(* Note on the empirical Supercriticality Conjecture (formalized in Sec. 22–24):
   In `src/fl_probe.rs` (`run_residual_2sat_scc_counted`), `wf_bins` counts newly
   shortened `3 -> 2` clauses under the probe trail and `wf_vars` counts distinct
   unassigned variables touched by them. For `c = wf_bins / rem_vars`, coupon-collector
   coverage yields `r = wf_bins / wf_vars ~= c / (1 - exp(-2*c))`, mapping the pure
   2-SAT percolation threshold `c = 1` to `r ~= 1.156` and producing the empirical
   refutation sigmoid on critical random 3-SAT (n = 150..240, alpha ~ 4.267):
     r < 0.65: ~1.5%  |  r in [0.75, 0.85): ~44%  |  r in [0.85, 0.95): ~78%
     r in [0.95, 1.10): ~96%  |  r >= 1.10: 100%.
   Section 20 proves unconditional soundness of arbitrary-depth Wavefront Dilemma
   refutations for ANY gating predicate. Sections 22–24 formally prove the concrete
   2-SAT BIG collapse bounds (bicycle UNSAT, pigeonhole SCC > n, closed active-core
   cycles, deterministic planted/monotone tightness), the directed percolation energy
   `Lambda_BIG = E_perc / m_2` branching-hub theorem, parameter-bounded recursion
   complexity (`max_dive_calls`), and the Supercritical Ratchet Collapse Theorem. *)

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

(* ========================================================================= *)
(* 22. Concrete 2-SAT BIG Collapse Bounds, Pigeonhole SCC > n, Closed Cores, *)
(*     Deterministic Planted/Monotone Tightness & Bitset Dilemma Soundness   *)
(* ========================================================================= *)

Lemma neg_lit_involutive : forall l, neg_lit (neg_lit l) = l.
Proof.
  intros [v [|]]; reflexivity.
Qed.

Lemma lit_eqb_refl : forall l, lit_eqb l l = true.
Proof.
  intros [v s]. unfold lit_eqb; simpl.
  rewrite Nat.eqb_refl, eqb_reflx. reflexivity.
Qed.

Lemma lit_eqb_false_iff : forall a b, lit_eqb a b = false <-> a <> b.
Proof.
  intros a b. split.
  - intros Hf Heq. subst. rewrite lit_eqb_refl in Hf. discriminate.
  - intro Hneq. destruct (lit_eqb a b) eqn:E; [| reflexivity].
    apply lit_eqb_eq in E. contradiction.
Qed.

(* Semantic satisfaction of a binary clause list `B`. *)
Definition sat_bins (rho : Env) (B : list (Lit * Lit)) : Prop :=
  Forall (fun p => sat_bin rho (fst p) (snd p)) B.

(* 22a. Contraposition Symmetry of `big_edge` and `big_reach`. *)
Lemma big_edge_contrapositive : forall B a b,
  big_edge B a b -> big_edge B (neg_lit b) (neg_lit a).
Proof.
  intros B a b Hedge.
  destruct Hedge as [x y Hin | x y Hin].
  - rewrite neg_lit_involutive. exact (big_edge_rl B x y Hin).
  - rewrite neg_lit_involutive. exact (big_edge_lr B x y Hin).
Qed.

Lemma big_reach_contrapositive : forall B a b,
  big_reach B a b -> big_reach B (neg_lit b) (neg_lit a).
Proof.
  intros B a b Hreach.
  induction Hreach as [a | a m c Hedge Hrest IH].
  - exact (big_reach_refl B (neg_lit a)).
  - apply (big_reach_trans B (neg_lit c) (neg_lit m) (neg_lit a) IH).
    exact (big_reach_step B (neg_lit m) (neg_lit a) (neg_lit a)
             (big_edge_contrapositive B a m Hedge)
             (big_reach_refl B (neg_lit a))).
Qed.

(* 22b. Contradictory Implication Paths (`x ->* y` and `x ->* ~y`) Force `~x`. *)
Theorem big_contradictory_paths_failed_lit : forall B x y,
  big_reach B x y ->
  big_reach B x (neg_lit y) ->
  big_reach B x (neg_lit x) /\
  (forall rho, sat_bins rho B -> eval_lit rho (neg_lit x) = true).
Proof.
  intros B x y Hxy Hxny.
  assert (Hxx : big_reach B x (neg_lit x)).
  { pose proof (big_reach_contrapositive B x (neg_lit y) Hxny) as Hynx.
    rewrite neg_lit_involutive in Hynx.
    exact (big_reach_trans B x y (neg_lit x) Hxy Hynx). }
  split; [exact Hxx |].
  intros rho HB.
  exact (oneway_failed_lit_sound rho B x HB Hxx).
Qed.

(* 22c. Concrete Aspvall-Plass-Tarjan Contradictory Bicycle UNSAT Theorem:
   Directly grounds `DR_Residual2Sat` in concrete `big_reach` paths:
   if `x ->* ~x` and `~x ->* x` in `G(B)`, then `B` is deterministically UNSAT. *)
Theorem big_bicycle_unsat : forall B x,
  big_reach B x (neg_lit x) ->
  big_reach B (neg_lit x) x ->
  forall rho, ~ sat_bins rho B.
Proof.
  intros B x H1 H2 rho HB.
  pose proof (oneway_failed_lit_sound rho B x HB H1) as Hnx.
  pose proof (big_reach_sound rho B (neg_lit x) x HB H2 Hnx) as Hx.
  rewrite eval_neg_lit, Hx in Hnx. discriminate.
Qed.

(* 22d. Deterministic Pigeonhole SCC-Size Bound:
   Any strongly connected literal set `C` on variables `< n` with `|C| > n`
   deterministically contains a complementary pair `(v, true), (v, false)`,
   and therefore forces UNSAT with zero probabilistic assumptions. *)
Definition strongly_connected (B : list (Lit * Lit)) (C : list Lit) : Prop :=
  forall a b, In a C -> In b C -> big_reach B a b.

Definition lits_vars_lt (n : nat) (C : list Lit) : Prop :=
  forall l, In l C -> fst l < n.

Lemma filter_len_partition : forall (A : Type) (p : A -> bool) (l : list A),
  length (filter p l) + length (filter (fun x => negb (p x)) l) = length l.
Proof.
  intros A p l. induction l as [| a tl IH]; simpl; [reflexivity |].
  destruct (p a); simpl; lia.
Qed.

Lemma lit_single_var_max2 : forall (v : Var) (C : list Lit),
  NoDup C ->
  (forall l, In l C -> fst l = v) ->
  (In (v, true) C /\ In (v, false) C) \/ length C <= 1.
Proof.
  intros v C Hnd Hvar.
  destruct C as [| [v1 s1] [| [v2 s2] tl]].
  - right; simpl; lia.
  - right; simpl; lia.
  - assert (Hv1 : v1 = v) by (exact (Hvar (v1, s1) (or_introl eq_refl))).
    assert (Hv2 : v2 = v) by (exact (Hvar (v2, s2) (or_intror (or_introl eq_refl)))).
    subst v1 v2.
    inversion Hnd as [| ? ? HnotIn _]; subst.
    destruct s1, s2.
    + exfalso; apply HnotIn; left; reflexivity.
    + left; split; [left; reflexivity | right; left; reflexivity].
    + left; split; [right; left; reflexivity | left; reflexivity].
    + exfalso; apply HnotIn; left; reflexivity.
Qed.

Lemma lit_pigeonhole_opposite : forall n C,
  NoDup C ->
  lits_vars_lt n C ->
  n < length C ->
  exists v, v < n /\ In (v, true) C /\ In (v, false) C.
Proof.
  induction n as [| n' IH]; intros C Hnd Hlt Hlen.
  - destruct C as [| l tl]; simpl in Hlen; [lia |].
    pose proof (Hlt l (or_introl eq_refl)). lia.
  - set (p := fun l : Lit => Nat.eqb (fst l) n').
    set (C_top := filter p C).
    set (C_lo := filter (fun l => negb (p l)) C).
    assert (Hnd_top : NoDup C_top) by (apply NoDup_filter; exact Hnd).
    assert (Hnd_lo : NoDup C_lo) by (apply NoDup_filter; exact Hnd).
    assert (Hvar_top : forall l, In l C_top -> fst l = n').
    { intros l Hin. apply filter_In in Hin as [_ Hp].
      unfold p in Hp. apply Nat.eqb_eq in Hp. exact Hp. }
    destruct (lit_single_var_max2 n' C_top Hnd_top Hvar_top) as [[Ht Hf] | Hle1].
    + apply filter_In in Ht as [Ht _].
      apply filter_In in Hf as [Hf _].
      exists n'. repeat split; [lia | exact Ht | exact Hf].
    + assert (Hpart : length C_top + length C_lo = length C)
        by (exact (filter_len_partition Lit p C)).
      assert (Hlen_lo : n' < length C_lo) by lia.
      assert (Hlt_lo : lits_vars_lt n' C_lo).
      { intros l Hin. apply filter_In in Hin as [HinC Hnp].
        pose proof (Hlt l HinC) as Hls.
        unfold p in Hnp.
        destruct (Nat.eqb (fst l) n') eqn:Eeq; [discriminate |].
        apply Nat.eqb_neq in Eeq. lia. }
      destruct (IH C_lo Hnd_lo Hlt_lo Hlen_lo) as [v [Hv [Ht Hf]]].
      apply filter_In in Ht as [Ht _].
      apply filter_In in Hf as [Hf _].
      exists v. repeat split; [lia | exact Ht | exact Hf].
Qed.

Theorem big_scc_pigeonhole_unsat : forall n B C,
  NoDup C ->
  lits_vars_lt n C ->
  strongly_connected B C ->
  n < length C ->
  forall rho, ~ sat_bins rho B.
Proof.
  intros n B C Hnd Hlt Hsc Hlen rho HB.
  destruct (lit_pigeonhole_opposite n C Hnd Hlt Hlen) as [v [_ [Ht Hf]]].
  assert (H1 : big_reach B (v, true) (neg_lit (v, true)))
    by (exact (Hsc (v, true) (v, false) Ht Hf)).
  assert (H2 : big_reach B (neg_lit (v, true)) (v, true))
    by (exact (Hsc (v, false) (v, true) Hf Ht)).
  exact (big_bicycle_unsat B (v, true) H1 H2 rho HB).
Qed.

(* 22e. Finite Closed Active BIG Core Cycle / Collapse Theorem:
   If every literal in a nonempty finite core `S` has at least one outgoing
   implication edge inside `S` (minimum internal out-degree >= 1), then `G(B)`
   deterministically contains a nontrivial directed cycle; if `B` is tautology-free,
   that cycle forces either a literal equivalence collapse (ELS) or UNSAT. *)
Inductive big_reach_plus (B : list (Lit * Lit)) : Lit -> Lit -> Prop :=
  | big_reach_plus_intro : forall a b c,
      big_edge B a b ->
      big_reach B b c ->
      big_reach_plus B a c.

Inductive IsBigWalk (B : list (Lit * Lit)) : list Lit -> Prop :=
  | BW_Nil : IsBigWalk B []
  | BW_Single : forall x, IsBigWalk B [x]
  | BW_Cons : forall x y tl,
      big_edge B x y ->
      IsBigWalk B (y :: tl) ->
      IsBigWalk B (x :: y :: tl).

Lemma dup_split_or_nodup : forall (w : list Lit),
  NoDup w \/ exists l1 x l2 l3, w = l1 ++ x :: l2 ++ x :: l3.
Proof.
  induction w as [| a tl IH].
  - left; constructor.
  - destruct IH as [Hnd | [l1 [x [l2 [l3 Heq]]]]].
    + destruct (in_dec lit_eq_dec a tl) as [Hin | Hnin].
      * apply in_split in Hin as [l2 [l3 Heq]].
        right; exists [], a, l2, l3; subst; reflexivity.
      * left; constructor; assumption.
    + right; exists (a :: l1), x, l2, l3; subst; reflexivity.
Qed.

Lemma big_walk_tail : forall B l1 l2,
  IsBigWalk B (l1 ++ l2) -> IsBigWalk B l2.
Proof.
  intros B l1. induction l1 as [| a tl IH]; intros l2 Hw; simpl in Hw.
  - exact Hw.
  - apply IH. inversion Hw; subst.
    + destruct tl; simpl in *; [constructor | discriminate].
    + exact H2.
Qed.

Lemma big_walk_reach_head_to_in : forall B x l2 y l3,
  IsBigWalk B (x :: l2 ++ y :: l3) ->
  big_reach_plus B x y.
Proof.
  intros B x l2. revert x.
  induction l2 as [| z tl IH]; intros x y l3 Hw; simpl in Hw.
  - inversion Hw as [| | ? ? ? Hedge _]; subst.
    exact (big_reach_plus_intro B x y y Hedge (big_reach_refl B y)).
  - inversion Hw as [| | ? ? ? Hedge Hrest]; subst.
    pose proof (IH z y l3 Hrest) as Hzy.
    inversion Hzy as [? b ? H1 H2]; subst.
    exact (big_reach_plus_intro B x z y Hedge (big_reach_step B z b y H1 H2)).
Qed.

Lemma build_big_walk_from : forall B S,
  (forall x, In x S -> exists y, In y S /\ big_edge B x y) ->
  forall k x0, In x0 S ->
    exists tl, length tl = k /\ incl (x0 :: tl) S /\ IsBigWalk B (x0 :: tl).
Proof.
  intros B S Hclosed k.
  induction k as [| k' IH]; intros x0 Hx0.
  - exists []. repeat split.
    + intros z Hz; simpl in Hz; destruct Hz as [-> | []]; exact Hx0.
    + constructor.
  - destruct (Hclosed x0 Hx0) as [y [Hy Hedge]].
    destruct (IH y Hy) as [tl [Hlen [Hincl Hwalk]]].
    exists (y :: tl). repeat split.
    + simpl; rewrite Hlen; reflexivity.
    + intros z Hz; simpl in Hz; destruct Hz as [-> | Hz'];
        [exact Hx0 | exact (Hincl z Hz')].
    + exact (BW_Cons B x0 y tl Hedge Hwalk).
Qed.

Theorem closed_big_core_forces_cycle : forall B S x0,
  In x0 S ->
  (forall x, In x S -> exists y, In y S /\ big_edge B x y) ->
  exists x y, In x S /\ In y S /\ big_edge B x y /\ big_reach B y x.
Proof.
  intros B S x0 Hx0 Hclosed.
  destruct (build_big_walk_from B S Hclosed (length S) x0 Hx0)
    as [tl [Hlen [Hincl Hwalk]]].
  set (w := x0 :: tl).
  assert (Hwlen : length S < length w) by (unfold w; simpl; lia).
  destruct (dup_split_or_nodup w) as [Hnd | [l1 [x [l2 [l3 Heq]]]]].
  - pose proof (NoDup_incl_length Hnd Hincl) as Hle. lia.
  - unfold w in Heq.
    assert (Hw' : IsBigWalk B (x :: l2 ++ x :: l3)).
    { apply (big_walk_tail B l1 (x :: l2 ++ x :: l3)).
      rewrite <- Heq. exact Hwalk. }
    assert (HxS : In x S).
    { apply Hincl. rewrite Heq. apply in_or_app; right; left; reflexivity. }
    destruct l2 as [| y l2']; simpl in Hw'.
    + inversion Hw' as [| | ? ? ? Hedge _]; subst.
      exists x, x. repeat split; [exact HxS | exact HxS | exact Hedge | exact (big_reach_refl B x)].
    + inversion Hw' as [| | ? ? ? Hedge Hrest]; subst.
      assert (HyS : In y S).
      { apply Hincl. rewrite Heq. apply in_or_app; right; right; left; reflexivity. }
      pose proof (big_walk_reach_head_to_in B y l2' x l3 Hrest) as Hyx.
      inversion Hyx as [? m ? Hm1 Hm2]; subst.
      exists x, y. repeat split;
        [exact HxS | exact HyS | exact Hedge | exact (big_reach_step B y m x Hm1 Hm2)].
Qed.

(* Semantic collapse corollary for tautology-free BIGs:
   every nonempty closed core forces either an ELS equivalence `x <-> y` (with `x <> y`)
   or UNSAT (when `y = neg_lit x`). *)
Theorem closed_big_core_forces_equiv_or_unsat : forall B S x0,
  (forall a b, In (a, b) B -> a <> neg_lit b) ->
  In x0 S ->
  (forall x, In x S -> exists y, In y S /\ big_edge B x y) ->
  exists x y, x <> y /\
    (forall rho, sat_bins rho B -> eval_lit rho x = eval_lit rho y).
Proof.
  intros B S x0 Htaut Hx0 Hclosed.
  destruct (closed_big_core_forces_cycle B S x0 Hx0 Hclosed)
    as [x [y [_ [_ [Hxy Hyx]]]]].
  assert (Hneq : x <> y).
  { intro Heq. subst y.
    inversion Hxy as [a b Hin Ha Hb | a b Hin Ha Hb]; subst.
    - apply (Htaut a (neg_lit a) Hin). rewrite neg_lit_involutive. reflexivity.
    - apply (Htaut (neg_lit b) b Hin). reflexivity. }
  exists x, y. split; [exact Hneq |].
  intros rho HB.
  pose proof (big_edge_sound rho B x y HB Hxy) as H1.
  pose proof (big_reach_sound rho B y x HB Hyx) as H2.
  destruct (eval_lit rho x) eqn:Ex, (eval_lit rho y) eqn:Ey; try reflexivity.
  - discriminate (H1 eq_refl).
  - discriminate (H2 eq_refl).
Qed.

(* 22f. Deterministic Tightness / Non-Collapse Counterexamples:
   Formalizes WHY constant edge-density thresholds (`m_2 / n > c`) are strictly
   probabilistic (w.h.p. on random 2-SAT/3-SAT) rather than worst-case deterministic:
   both arbitrary planted 2-CNFs (up to `3 * C(n, 2)` clauses) and arbitrary
   all-positive 2-CNFs (up to `C(n, 2)` clauses) remain satisfiable at any density. *)
Theorem planted_2cnf_always_sat : forall (rho : Env) (B : list (Lit * Lit)),
  (forall a b, In (a, b) B -> sat_bin rho a b) ->
  exists m, sat_bins m B.
Proof.
  intros rho B Hpl.
  exists rho. unfold sat_bins. rewrite Forall_forall.
  intros [a b] Hin. exact (Hpl a b Hin).
Qed.

Theorem monotone_2cnf_always_sat : forall (B : list (Lit * Lit)),
  (forall a b, In (a, b) B -> snd a = true /\ snd b = true) ->
  exists m, sat_bins m B.
Proof.
  intros B Hpos.
  apply (planted_2cnf_always_sat (fun _ => true) B).
  intros [va sa] [vb sb] Hin.
  destruct (Hpos (va, sa) (vb, sb) Hin) as [Hsa _].
  simpl in Hsa. subst sa. left. reflexivity.
Qed.

(* 22g. Bitset Transitive-Closure Dilemma & ELS Collapse Soundness:
   Directly formalizes the O(1) bitset lookahead identities (`reach[r0] & reach[r1]`):
   if a shortened binary `(r0 \/ r1)` lands on BIG literals sharing a reachable
   target `w`, then `w` is immediately entailed; if `r0 ->* ~r1`, then `r0 <-> ~r1`. *)
Theorem big_dilemma_unit_sound : forall rho B r0 r1 w,
  sat_bins rho B ->
  sat_bin rho r0 r1 ->
  big_reach B r0 w ->
  big_reach B r1 w ->
  eval_lit rho w = true.
Proof.
  intros rho B r0 r1 w HB Hbin Hr0 Hr1.
  destruct Hbin as [H0 | H1].
  - exact (big_reach_sound rho B r0 w HB Hr0 H0).
  - exact (big_reach_sound rho B r1 w HB Hr1 H1).
Qed.

Theorem big_equiv_collapse_sound : forall rho B r0 r1,
  sat_bins rho B ->
  sat_bin rho r0 r1 ->
  big_reach B r0 (neg_lit r1) ->
  eval_lit rho r0 = eval_lit rho (neg_lit r1).
Proof.
  intros rho B r0 r1 HB Hbin Hreach.
  destruct (eval_lit rho r0) eqn:E0.
  - symmetry. exact (big_reach_sound rho B r0 (neg_lit r1) HB Hreach E0).
  - destruct Hbin as [H0 | H1]; [rewrite E0 in H0; discriminate |].
    rewrite eval_neg_lit, H1. reflexivity.
Qed.

(* ========================================================================= *)
(* 23. Directed Percolation Energy (`E_perc`), Polarity-Balanced Branching   *)
(*     Factor (`Lambda_BIG = E_perc / m_2`), & Supercritical Amplifier Hub   *)
(* ========================================================================= *)

(* Literal occurrence degree `b(l)` in a binary clause list `B`.
   By contraposition in `G(B)`, `d_in(l) = b(l)` and `d_out(l) = b(~l)`. *)
Fixpoint lit_bin_deg (B : list (Lit * Lit)) (l : Lit) : nat :=
  match B with
  | [] => 0
  | (a, b) :: rest =>
      (if lit_eqb a l then 1 else 0) +
      (if lit_eqb b l then 1 else 0) +
      lit_bin_deg rest l
  end.

(* Percolation energy `E_perc(vars, B) = sum_{v in vars} b(+v) * b(-v)`:
   the exact numerator of the directed Newman-Strogatz-Watts / Cooper-Frieze
   branching factor `Lambda_BIG = E_perc / m_2`. *)
Fixpoint perc_energy (vars : list Var) (B : list (Lit * Lit)) : nat :=
  match vars with
  | [] => 0
  | v :: rest =>
      lit_bin_deg B (v, true) * lit_bin_deg B (v, false) + perc_energy rest B
  end.

Fixpoint sum_var_bin_deg (vars : list Var) (B : list (Lit * Lit)) : nat :=
  match vars with
  | [] => 0
  | v :: rest =>
      lit_bin_deg B (v, true) + lit_bin_deg B (v, false) + sum_var_bin_deg rest B
  end.

(* Integer-exact supercriticality predicate: `Lambda_BIG = E_perc / m_2 > 1`. *)
Definition is_supercritical_big (vars : list Var) (B : list (Lit * Lit)) : Prop :=
  length B < perc_energy vars B.

Definition bins_vars_in (vars : list Var) (B : list (Lit * Lit)) : Prop :=
  forall a b, In (a, b) B -> In (fst a) vars /\ In (fst b) vars.

Lemma lit_bin_deg_step_other : forall a b B l,
  fst a <> fst l ->
  fst b <> fst l ->
  lit_bin_deg ((a, b) :: B) l = lit_bin_deg B l.
Proof.
  intros [va sa] [vb sb] B [vl sl] Ha Hb; simpl in *.
  unfold lit_eqb; simpl.
  destruct (Nat.eqb va vl) eqn:Ea; [apply Nat.eqb_eq in Ea; contradiction |].
  destruct (Nat.eqb vb vl) eqn:Eb; [apply Nat.eqb_eq in Eb; contradiction |].
  simpl; reflexivity.
Qed.

Lemma perc_energy_add_bin_notin : forall vars a b B,
  ~ In (fst a) vars ->
  ~ In (fst b) vars ->
  perc_energy vars ((a, b) :: B) = perc_energy vars B.
Proof.
  induction vars as [| v rest IH]; intros a b B Hna Hnb; cbn [perc_energy]; [reflexivity |].
  assert (Hva : fst a <> v) by (intro H; apply Hna; left; symmetry; exact H).
  assert (Hvb : fst b <> v) by (intro H; apply Hnb; left; symmetry; exact H).
  rewrite (lit_bin_deg_step_other a b B (v, true) Hva Hvb).
  rewrite (lit_bin_deg_step_other a b B (v, false) Hva Hvb).
  rewrite (IH a b B); [reflexivity | intro H; apply Hna; right; exact H | intro H; apply Hnb; right; exact H].
Qed.

Lemma perc_energy_add_bin_one : forall vars a b B,
  NoDup vars ->
  fst a <> fst b ->
  In (fst a) vars ->
  ~ In (fst b) vars ->
  perc_energy vars ((a, b) :: B) = perc_energy vars B + lit_bin_deg B (neg_lit a).
Proof.
  induction vars as [| v rest IH]; intros [va sa] [vb sb] B Hnd Hneq Hina Hnb;
    cbn [perc_energy In fst] in *.
  - contradiction.
  - inversion Hnd as [| ? ? HnotIn Hnd_rest]; subst.
    assert (Hvb : vb <> v) by (intro H; apply Hnb; left; symmetry; exact H).
    assert (Hnb_rest : ~ In vb rest) by (intro H; apply Hnb; right; exact H).
    destruct Hina as [Hva | Hina_rest].
    + subst va.
      rewrite (perc_energy_add_bin_notin rest (v, sa) (vb, sb) B HnotIn Hnb_rest).
      cbn [lit_bin_deg]. unfold lit_eqb, neg_lit; simpl.
      rewrite Nat.eqb_refl.
      destruct (Nat.eqb vb v) eqn:Evb; [apply Nat.eqb_eq in Evb; contradiction |].
      destruct sa; simpl; lia.
    + assert (Hva : va <> v) by (intro H; subst va; contradiction).
      rewrite (lit_bin_deg_step_other (va, sa) (vb, sb) B (v, true) Hva Hvb).
      rewrite (lit_bin_deg_step_other (va, sa) (vb, sb) B (v, false) Hva Hvb).
      rewrite (IH (va, sa) (vb, sb) B Hnd_rest Hneq Hina_rest Hnb_rest).
      lia.
Qed.

(* 23a. Exact Nucleation Increment Law (`perc_energy_add_bin`):
   Adding a binary clause `(a, b)` on distinct variables in `vars` increases
   `E_perc` by EXACTLY `b(~a) + b(~b)` — proving why internal chords touching
   opposite-polarity binary hubs drive `Lambda_BIG` fastest while pure sinks add 0. *)
Theorem perc_energy_add_bin : forall vars a b B,
  NoDup vars ->
  fst a <> fst b ->
  In (fst a) vars ->
  In (fst b) vars ->
  perc_energy vars ((a, b) :: B) =
    perc_energy vars B + lit_bin_deg B (neg_lit a) + lit_bin_deg B (neg_lit b).
Proof.
  induction vars as [| v rest IH]; intros [va sa] [vb sb] B Hnd Hneq Hina Hinb;
    cbn [perc_energy In fst] in *.
  - contradiction.
  - inversion Hnd as [| ? ? HnotIn Hnd_rest]; subst.
    destruct Hina as [Hva | Hina_rest]; destruct Hinb as [Hvb | Hinb_rest].
    + subst; exfalso; exact (Hneq eq_refl).
    + subst va.
      assert (Hvb : vb <> v) by (intro H; subst vb; contradiction).
      assert (Hswap : perc_energy rest (((v, sa), (vb, sb)) :: B) =
                      perc_energy rest (((vb, sb), (v, sa)) :: B)).
      { clear. induction rest as [| u r IHr]; cbn [perc_energy]; [reflexivity |].
        rewrite IHr.
        assert (Heq : forall l, lit_bin_deg (((v, sa), (vb, sb)) :: B) l =
                                lit_bin_deg (((vb, sb), (v, sa)) :: B) l)
          by (intro l; simpl; lia).
        rewrite !Heq; reflexivity. }
      rewrite Hswap.
      rewrite (perc_energy_add_bin_one rest (vb, sb) (v, sa) B Hnd_rest (fun H => Hvb H) Hinb_rest HnotIn).
      cbn [lit_bin_deg]. unfold lit_eqb, neg_lit; simpl.
      rewrite Nat.eqb_refl.
      destruct (Nat.eqb vb v) eqn:Evb; [apply Nat.eqb_eq in Evb; contradiction |].
      destruct sa; simpl; lia.
    + subst vb.
      assert (Hva : va <> v) by (intro H; subst va; contradiction).
      rewrite (perc_energy_add_bin_one rest (va, sa) (v, sb) B Hnd_rest Hva Hina_rest HnotIn).
      cbn [lit_bin_deg]. unfold lit_eqb, neg_lit; simpl.
      rewrite Nat.eqb_refl.
      destruct (Nat.eqb va v) eqn:Eva; [apply Nat.eqb_eq in Eva; contradiction |].
      destruct sb; simpl; lia.
    + assert (Hva : va <> v) by (intro H; subst va; contradiction).
      assert (Hvb : vb <> v) by (intro H; subst vb; contradiction).
      rewrite (lit_bin_deg_step_other (va, sa) (vb, sb) B (v, true) Hva Hvb).
      rewrite (lit_bin_deg_step_other (va, sa) (vb, sb) B (v, false) Hva Hvb).
      rewrite (IH (va, sa) (vb, sb) B Hnd_rest Hneq Hina_rest Hinb_rest).
      lia.
Qed.

(* 23b. Monotone / Pure-Polarity 2-CNFs Have Zero Percolation Energy (Never Supercritical). *)
Lemma lit_bin_deg_neg_zero_of_all_pos : forall B v,
  (forall a b, In (a, b) B -> snd a = true /\ snd b = true) ->
  lit_bin_deg B (v, false) = 0.
Proof.
  induction B as [| [[va sa] [vb sb]] rest IH]; intros v Hpos; simpl; [reflexivity |].
  destruct (Hpos (va, sa) (vb, sb) (or_introl eq_refl)) as [Hsa Hsb]; simpl in *.
  subst sa sb.
  unfold lit_eqb; simpl. rewrite !andb_false_r.
  apply IH. intros a b Hin; exact (Hpos a b (or_intror Hin)).
Qed.

Theorem perc_energy_monotone_zero : forall vars B,
  (forall a b, In (a, b) B -> snd a = true /\ snd b = true) ->
  perc_energy vars B = 0 /\ ~ is_supercritical_big vars B.
Proof.
  intros vars B Hpos.
  assert (Hz : perc_energy vars B = 0).
  { induction vars as [| v rest IH]; simpl; [reflexivity |].
    rewrite (lit_bin_deg_neg_zero_of_all_pos B v Hpos), IH. lia. }
  split; [exact Hz | unfold is_supercritical_big; lia].
Qed.

(* 23c. Handshaking Lemma for Binary Clause Degrees: `sum_v (b(+v) + b(-v)) = 2 * m_2`. *)
Lemma sum_indicator_lit_eq_0 : forall vars l,
  ~ In (fst l) vars ->
  fold_right Nat.add 0
    (map (fun v => (if lit_eqb l (v, true) then 1 else 0) +
                   (if lit_eqb l (v, false) then 1 else 0)) vars) = 0.
Proof.
  induction vars as [| v rest IH]; intros [vl sl] Hnin; simpl in *; [reflexivity |].
  assert (Hneq : vl <> v) by (intro H; apply Hnin; left; symmetry; exact H).
  rewrite (IH (vl, sl)); [| intro H; apply Hnin; right; exact H].
  unfold lit_eqb; simpl.
  destruct (Nat.eqb vl v) eqn:E; [apply Nat.eqb_eq in E; contradiction |].
  simpl; reflexivity.
Qed.

Lemma sum_indicator_lit_eq_1 : forall vars l,
  NoDup vars ->
  In (fst l) vars ->
  fold_right Nat.add 0
    (map (fun v => (if lit_eqb l (v, true) then 1 else 0) +
                   (if lit_eqb l (v, false) then 1 else 0)) vars) = 1.
Proof.
  induction vars as [| v rest IH]; intros [vl sl] Hnd Hin; simpl in *; [contradiction |].
  inversion Hnd as [| ? ? HnotIn Hnd_rest]; subst.
  destruct Hin as [Heq | Hin_rest].
  - subst vl.
    rewrite (sum_indicator_lit_eq_0 rest (v, sl) HnotIn).
    unfold lit_eqb; simpl. rewrite Nat.eqb_refl.
    destruct sl; simpl; reflexivity.
  - assert (Hneq : vl <> v) by (intro H; subst; contradiction).
    rewrite (IH (vl, sl) Hnd_rest Hin_rest).
    unfold lit_eqb; simpl.
    destruct (Nat.eqb vl v) eqn:E; [apply Nat.eqb_eq in E; contradiction |].
    simpl; reflexivity.
Qed.

Lemma sum_var_bin_deg_cons : forall vars a b B,
  sum_var_bin_deg vars ((a, b) :: B) =
    fold_right Nat.add 0
      (map (fun v => (if lit_eqb a (v, true) then 1 else 0) +
                     (if lit_eqb a (v, false) then 1 else 0)) vars) +
    fold_right Nat.add 0
      (map (fun v => (if lit_eqb b (v, true) then 1 else 0) +
                     (if lit_eqb b (v, false) then 1 else 0)) vars) +
    sum_var_bin_deg vars B.
Proof.
  induction vars as [| v rest IH]; intros a b B; simpl; [reflexivity |].
  rewrite IH. lia.
Qed.

Lemma sum_var_bin_deg_nil : forall vars, sum_var_bin_deg vars [] = 0.
Proof.
  induction vars as [| v rest IH]; simpl; [reflexivity | exact IH].
Qed.

Theorem sum_lit_bin_deg_eq_two_m2 : forall vars B,
  NoDup vars ->
  bins_vars_in vars B ->
  sum_var_bin_deg vars B = 2 * length B.
Proof.
  intros vars B Hnd.
  induction B as [| [a b] rest IH]; intros Hin; simpl.
  - exact (sum_var_bin_deg_nil vars).
  - destruct (Hin a b (or_introl eq_refl)) as [Ha Hb].
    rewrite sum_var_bin_deg_cons.
    rewrite (sum_indicator_lit_eq_1 vars a Hnd Ha).
    rewrite (sum_indicator_lit_eq_1 vars b Hnd Hb).
    rewrite IH; [lia |].
    intros x y Hxy; exact (Hin x y (or_intror Hxy)).
Qed.

(* 23d. Positive Percolation Energy Deterministically Yields a 2-Hop BIG Chain. *)
Lemma lit_bin_deg_pos_exists_clause : forall B l,
  0 < lit_bin_deg B l ->
  exists other, In (l, other) B \/ In (other, l) B.
Proof.
  induction B as [| [a b] rest IH]; intros l Hpos; simpl in Hpos; [lia |].
  destruct (lit_eqb a l) eqn:Ea.
  - apply lit_eqb_eq in Ea; subst a.
    exists b; left; left; reflexivity.
  - destruct (lit_eqb b l) eqn:Eb.
    + apply lit_eqb_eq in Eb; subst b.
      exists a; right; left; reflexivity.
    + destruct (IH l ltac:(lia)) as [other [H1 | H2]];
        exists other; [left; right; exact H1 | right; right; exact H2].
Qed.

Theorem perc_energy_pos_implies_2hop : forall vars B,
  0 < perc_energy vars B ->
  exists u m w, big_edge B u m /\ big_edge B m w.
Proof.
  induction vars as [| v rest IH]; intros B Hpos; simpl in Hpos; [lia |].
  destruct (le_lt_dec 1 (lit_bin_deg B (v, true) * lit_bin_deg B (v, false))) as [Hv | H0].
  - assert (Ht : 0 < lit_bin_deg B (v, true)) by nia.
    assert (Hf : 0 < lit_bin_deg B (v, false)) by nia.
    destruct (lit_bin_deg_pos_exists_clause B (v, true) Ht) as [o1 [H1 | H1]];
    destruct (lit_bin_deg_pos_exists_clause B (v, false) Hf) as [o2 [H2 | H2]].
    + exists (neg_lit o1), (v, true), o2. split.
      * exact (big_edge_rl B (v, true) o1 H1).
      * exact (big_edge_lr B (v, false) o2 H2).
    + exists (neg_lit o1), (v, true), o2. split.
      * exact (big_edge_rl B (v, true) o1 H1).
      * exact (big_edge_rl B o2 (v, false) H2).
    + exists (neg_lit o1), (v, true), o2. split.
      * exact (big_edge_lr B o1 (v, true) H1).
      * exact (big_edge_lr B (v, false) o2 H2).
    + exists (neg_lit o1), (v, true), o2. split.
      * exact (big_edge_lr B o1 (v, true) H1).
      * exact (big_edge_rl B o2 (v, false) H2).
  - apply IH. lia.
Qed.

(* 23e. Deterministic Supercritical Amplifier Hub Theorem:
   Whenever `Lambda_BIG = E_perc / m_2 > 1` (`is_supercritical_big vars B`),
   there deterministically exists a variable `v` in `vars` with `b(+v) >= 1`,
   `b(-v) >= 1`, and `max(b(+v), b(-v)) >= 2` — i.e., a literal with incoming
   degree >= 1 and outgoing branching degree >= 2 in `G(B)`. *)
Lemma perc_energy_le_half_deg_if_no_hub : forall vars B,
  (forall v, In v vars -> lit_bin_deg B (v, true) * lit_bin_deg B (v, false) <= 1) ->
  2 * perc_energy vars B <= sum_var_bin_deg vars B.
Proof.
  induction vars as [| v rest IH]; intros B Hno; simpl; [lia |].
  pose proof (Hno v (or_introl eq_refl)) as Hv.
  assert (Hv_ineq : 2 * (lit_bin_deg B (v, true) * lit_bin_deg B (v, false)) <=
                    lit_bin_deg B (v, true) + lit_bin_deg B (v, false)).
  { destruct (lit_bin_deg B (v, true)) as [| [| t]];
    destruct (lit_bin_deg B (v, false)) as [| [| f]]; simpl in *; lia. }
  assert (Hrest : 2 * perc_energy rest B <= sum_var_bin_deg rest B)
    by (apply IH; intros u Hu; exact (Hno u (or_intror Hu))).
  lia.
Qed.

Lemma find_branching_hub_in_vars : forall vars B,
  sum_var_bin_deg vars B < 2 * perc_energy vars B ->
  exists v, In v vars /\
    1 <= lit_bin_deg B (v, true) /\
    1 <= lit_bin_deg B (v, false) /\
    (2 <= lit_bin_deg B (v, true) \/ 2 <= lit_bin_deg B (v, false)).
Proof.
  induction vars as [| v rest IH]; intros B Hgt; simpl in Hgt; [lia |].
  destruct (le_lt_dec 2 (lit_bin_deg B (v, true) * lit_bin_deg B (v, false))) as [Hhub | Hle1].
  - exists v. repeat split; [left; reflexivity | nia | nia |].
    destruct (lit_bin_deg B (v, true)) as [| [| t]];
    destruct (lit_bin_deg B (v, false)) as [| [| f]]; simpl in *; lia.
  - assert (Hv_ineq : 2 * (lit_bin_deg B (v, true) * lit_bin_deg B (v, false)) <=
                      lit_bin_deg B (v, true) + lit_bin_deg B (v, false)).
    { destruct (lit_bin_deg B (v, true)) as [| [| t]];
      destruct (lit_bin_deg B (v, false)) as [| [| f]]; simpl in *; lia. }
    destruct (IH B ltac:(lia)) as [u [Hu Hrest]].
    exists u. split; [right; exact Hu | exact Hrest].
Qed.

Theorem supercritical_big_has_branching_hub : forall vars B,
  NoDup vars ->
  bins_vars_in vars B ->
  is_supercritical_big vars B ->
  exists v, In v vars /\
    1 <= lit_bin_deg B (v, true) /\
    1 <= lit_bin_deg B (v, false) /\
    (2 <= lit_bin_deg B (v, true) \/ 2 <= lit_bin_deg B (v, false)).
Proof.
  intros vars B Hnd Hin Hsup.
  unfold is_supercritical_big in Hsup.
  pose proof (sum_lit_bin_deg_eq_two_m2 vars B Hnd Hin) as Hsum.
  apply find_branching_hub_in_vars. lia.
Qed.

(* 23f. Executable Boolean Supercriticality Gate (`is_supercritical_big_b`):
   Decidable integer reflection of `Lambda_BIG = E_perc / m_2 > 1`, ready to plug
   directly into `DiveParams.dp_gate`. *)
Definition is_supercritical_big_b (vars : list Var) (B : list (Lit * Lit)) : bool :=
  Nat.ltb (length B) (perc_energy vars B).

Lemma is_supercritical_big_b_iff : forall vars B,
  is_supercritical_big_b vars B = true <-> is_supercritical_big vars B.
Proof.
  intros vars B. unfold is_supercritical_big_b, is_supercritical_big.
  exact (Nat.ltb_lt (length B) (perc_energy vars B)).
Qed.

(* ========================================================================= *)
(* 24. Parameter-Bounded Wavefront Dilemma Recursion &                       *)
(*     The Failed-Literal Wave-Lightning Percolation Ratchet                 *)
(* ========================================================================= *)

(* 24a. Parameter-Bounded Recursion Envelope (`DiveParams`):
   Explicitly models the resource-bounded recursive dive in `wavefront_dilemma_dive`:
   - `dp_depth`  : maximum remaining recursion depth (`MAX_WAVEFRONT_DEPTH - cur_depth`)
   - `dp_budget` : maximum total probe/step cost (`props_cap`)
   - `dp_width`  : per-depth candidate width schedule (`B(d) = 6 / 3 / 2`)
   - `dp_gate`   : supercriticality predicate (e.g., wavefront `r` staircase or `Lambda_BIG`) *)
Record DiveParams := mkDiveParams {
  dp_depth  : nat;
  dp_budget : nat;
  dp_width  : nat -> nat;
  dp_gate   : list (list Lit) -> list Lit -> bool;
}.

(* Concrete parameter-bounded recursive refutation tree:
   `BoundedDilemmaRefutes F P d cost A` certifies that `F /\ A` is refuted within
   remaining recursion depth `d <= dp_depth P` and total step cost `cost <= dp_budget P`,
   grounding 2-SAT percolation collapses in concrete `big_reach` bicycles (Sec. 22c). *)
Inductive BoundedDilemmaRefutes
    (F : list (list Lit)) (P : DiveParams) : nat -> nat -> list Lit -> Prop :=
  | BDR_DirectUnsat : forall d A,
      d <= dp_depth P ->
      1 <= dp_budget P ->
      (forall rho, sat_cnf rho F -> sat_cube rho A -> False) ->
      BoundedDilemmaRefutes F P d 1 A
  | BDR_Bicycle2Sat : forall d A B x,
      d <= dp_depth P ->
      1 <= dp_budget P ->
      (forall rho, sat_cnf rho F -> sat_cube rho A -> sat_bins rho B) ->
      big_reach B x (neg_lit x) ->
      big_reach B (neg_lit x) x ->
      BoundedDilemmaRefutes F P d 1 A
  | BDR_RetainFailed : forall d c1 c2 A l,
      BoundedDilemmaRefutes F P d c1 (l :: A) ->
      BoundedDilemmaRefutes F P d c2 (neg_lit l :: A) ->
      S (c1 + c2) <= dp_budget P ->
      BoundedDilemmaRefutes F P d (S (c1 + c2)) A
  | BDR_RetainInter : forall d c A (v : Var) u,
      (forall rho, sat_cnf rho F -> sat_cube rho ((v, true) :: A) -> eval_lit rho u = true) ->
      (forall rho, sat_cnf rho F -> sat_cube rho ((v, false) :: A) -> eval_lit rho u = true) ->
      BoundedDilemmaRefutes F P d c (u :: A) ->
      S c <= dp_budget P ->
      BoundedDilemmaRefutes F P d (S c) A
  | BDR_DiveSplit : forall d c1 c2 A (v : Var),
      S d <= dp_depth P ->
      dp_gate P F A = true ->
      BoundedDilemmaRefutes F P d c1 ((v, true) :: A) ->
      BoundedDilemmaRefutes F P d c2 ((v, false) :: A) ->
      S (c1 + c2) <= dp_budget P ->
      BoundedDilemmaRefutes F P (S d) (S (c1 + c2)) A.

(* Resource bounds are enforced structurally on every derivation. *)
Theorem bounded_dilemma_resource_bounds : forall F P d cost A,
  BoundedDilemmaRefutes F P d cost A ->
  d <= dp_depth P /\ cost <= dp_budget P.
Proof.
  intros F P d cost A H.
  induction H; lia.
Qed.

(* Every bounded derivation embeds cleanly into Section 20's `DilemmaRefutes`. *)
Theorem bounded_dilemma_lifts_to_dilemma : forall F P d cost A,
  BoundedDilemmaRefutes F P d cost A ->
  DilemmaRefutes F A.
Proof.
  intros F P d cost A H.
  induction H.
  - exact (DR_DirectUnsat F A H1).
  - apply (DR_DirectUnsat F A).
    intros rho HF HA.
    exact (big_bicycle_unsat B x H2 H3 rho (H1 rho HF HA)).
  - apply (DR_Retain F A (neg_lit l)).
    + intros rho HF HA.
      apply (deep_dilemma_failed_branch_sound F A l); [| exact HF | exact HA].
      exact (deep_dilemma_refutation_tree_sound F (l :: A) IHBoundedDilemmaRefutes1).
    + exact IHBoundedDilemmaRefutes2.
  - apply (DR_Retain F A u).
    + exact (deep_dilemma_intersection_sound F A v u H H0).
    + exact IHBoundedDilemmaRefutes.
  - exact (DR_SplitRefute F A v IHBoundedDilemmaRefutes1 IHBoundedDilemmaRefutes2).
Qed.

(* Unconditional soundness for ANY depth bound, budget, width schedule, and gate. *)
Theorem bounded_dilemma_sound : forall F P d cost A,
  BoundedDilemmaRefutes F P d cost A ->
  forall rho, sat_cnf rho F -> sat_cube rho A -> False.
Proof.
  intros F P d cost A H.
  exact (deep_dilemma_refutation_tree_sound F A
           (bounded_dilemma_lifts_to_dilemma F P d cost A H)).
Qed.

(* Gate monotonicity: relaxing the supercriticality gate strictly expands coverage. *)
Theorem bounded_dilemma_gate_monotone : forall F P1 P2 d cost A,
  dp_depth P1 <= dp_depth P2 ->
  dp_budget P1 <= dp_budget P2 ->
  (forall A', dp_gate P1 F A' = true -> dp_gate P2 F A' = true) ->
  BoundedDilemmaRefutes F P1 d cost A ->
  BoundedDilemmaRefutes F P2 d cost A.
Proof.
  intros F P1 P2 d cost A Hdep Hbud Hgate H.
  induction H.
  - exact (BDR_DirectUnsat F P2 d A ltac:(lia) ltac:(lia) H1).
  - exact (BDR_Bicycle2Sat F P2 d A B x ltac:(lia) ltac:(lia) H1 H2 H3).
  - exact (BDR_RetainFailed F P2 d c1 c2 A l
             IHBoundedDilemmaRefutes1 IHBoundedDilemmaRefutes2 ltac:(lia)).
  - exact (BDR_RetainInter F P2 d c A v u H H0 IHBoundedDilemmaRefutes ltac:(lia)).
  - exact (BDR_DiveSplit F P2 d c1 c2 A v ltac:(lia) (Hgate A H0)
             IHBoundedDilemmaRefutes1 IHBoundedDilemmaRefutes2 ltac:(lia)).
Qed.

(* 24b. O(1) Parameter-Bounded Recursion Call Complexity (`max_dive_calls`):
   Computes the exact worst-case recursive call envelope for width schedule `W`
   and remaining dive depth `d`, independent of formula size `n`. *)
Fixpoint max_dive_calls (W : nat -> nat) (rem_depth : nat) : nat :=
  match rem_depth with
  | 0 => 1
  | S d' => 1 + 2 * W (S d') * max_dive_calls W d'
  end.

(* Exact staircase schedule of `wavefront_dilemma_dive` (depths 4 -> 5 -> 6):
   `rem_depth = 2` (depth 4, width 6), `rem_depth = 1` (depth 5, width 3),
   `rem_depth = 0` (depth 6, leaf with width 2 non-recursive probes). *)
Definition staircase_width (rem_depth : nat) : nat :=
  match rem_depth with
  | 2 => 6
  | 1 => 3
  | _ => 2
  end.

Lemma staircase_4_6_call_bound : max_dive_calls staircase_width 2 = 85.
Proof.
  reflexivity.
Qed.

(* 24c. Level-0 Failed-Literal Wave-Lightning Percolation Ratchet:
   Formalizes the monotone level-0 state `(U, B_ret)` driven by parameter-bounded
   lightning strikes, cross-polarity backbones, retained binaries, and UP. *)
Record RatchetState := mkRatchet {
  rs_units : list Lit;
  rs_bins  : list (Lit * Lit);
}.

Definition ratchet_empty : RatchetState := mkRatchet [] [].

Definition ratchet_models (rho : Env) (st : RatchetState) : Prop :=
  sat_cube rho (rs_units st) /\ sat_bins rho (rs_bins st).

Inductive RatchetStep (F : list (list Lit)) (P : DiveParams)
    : RatchetState -> RatchetState -> Prop :=
  | RS_LightningStrike : forall st d cost x,
      BoundedDilemmaRefutes F P d cost (x :: rs_units st) ->
      RatchetStep F P st (mkRatchet (neg_lit x :: rs_units st) (rs_bins st))
  | RS_BackboneUnit : forall st (v : Var) u,
      (forall rho, sat_cnf rho F -> sat_cube rho ((v, true) :: rs_units st) -> eval_lit rho u = true) ->
      (forall rho, sat_cnf rho F -> sat_cube rho ((v, false) :: rs_units st) -> eval_lit rho u = true) ->
      RatchetStep F P st (mkRatchet (u :: rs_units st) (rs_bins st))
  | RS_RetainBinary : forall st d cost x y,
      BoundedDilemmaRefutes F P d cost (x :: y :: rs_units st) ->
      RatchetStep F P st (mkRatchet (rs_units st) ((neg_lit x, neg_lit y) :: rs_bins st))
  | RS_UnitProp : forall st C u,
      In C F ->
      In u C ->
      (forall l, In l C -> l <> u -> In (neg_lit l) (rs_units st)) ->
      RatchetStep F P st (mkRatchet (u :: rs_units st) (rs_bins st)).

Inductive RatchetTrace (F : list (list Lit)) (P : DiveParams)
    : nat -> RatchetState -> RatchetState -> Prop :=
  | RT_Refl : forall st, RatchetTrace F P 0 st st
  | RT_Step : forall k st1 st2 st3,
      RatchetStep F P st1 st2 ->
      RatchetTrace F P k st2 st3 ->
      RatchetTrace F P (S k) st1 st3.

(* Terminal collapse verdicts (zero further splits required). *)
Inductive RatchetRefutes (F : list (list Lit)) (st : RatchetState) : Prop :=
  | RR_ContradictoryUnit : forall l,
      In l (rs_units st) ->
      In (neg_lit l) (rs_units st) ->
      RatchetRefutes F st
  | RR_FalsifiedClause : forall C,
      In C F ->
      (forall l, In l C -> In (neg_lit l) (rs_units st)) ->
      RatchetRefutes F st
  | RR_ResidualBicycle : forall B x,
      (forall rho, sat_cnf rho F -> sat_cube rho (rs_units st) -> sat_bins rho B) ->
      big_reach B x (neg_lit x) ->
      big_reach B (neg_lit x) x ->
      RatchetRefutes F st.

Inductive RatchetCapturesSat (F : list (list Lit)) (st : RatchetState) : Prop :=
  | RC_ModelWitness : forall rho,
      sat_cube rho (rs_units st) ->
      sat_cnf rho F ->
      RatchetCapturesSat F st.

(* 24d. Ratchet Model-Preservation & Terminal Verdict Soundness. *)
Theorem ratchet_step_sound : forall F P st1 st2 rho,
  sat_cnf rho F ->
  ratchet_models rho st1 ->
  RatchetStep F P st1 st2 ->
  ratchet_models rho st2.
Proof.
  intros F P st1 st2 rho HF [HU HB] Hstep.
  inversion Hstep; subst; unfold ratchet_models; simpl.
  - split; [| exact HB].
    constructor; [| exact HU].
    apply (deep_dilemma_failed_branch_sound F (rs_units st1) x); [| exact HF | exact HU].
    exact (bounded_dilemma_sound F P d cost (x :: rs_units st1) H).
  - split; [| exact HB].
    constructor; [| exact HU].
    exact (deep_dilemma_intersection_sound F (rs_units st1) v u H H0 rho HF HU).
  - split; [exact HU |].
    constructor; [| exact HB].
    simpl. unfold sat_bin.
    destruct (eval_lit rho x) eqn:Ex.
    + right. rewrite eval_neg_lit.
      destruct (eval_lit rho y) eqn:Ey; [| reflexivity].
      exfalso.
      apply (bounded_dilemma_sound F P d cost (x :: y :: rs_units st1) H rho HF).
      constructor; [exact Ex | constructor; [exact Ey | exact HU]].
    + left. rewrite eval_neg_lit, Ex. reflexivity.
  - split; [| exact HB].
    constructor; [| exact HU].
    unfold sat_cnf in HF. rewrite Forall_forall in HF.
    pose proof (HF C H) as HC.
    unfold sat_clause in HC. rewrite Exists_exists in HC.
    destruct HC as [l [HlC Hval]].
    destruct (lit_eq_dec l u) as [-> | Hneq]; [exact Hval |].
    pose proof (H1 l HlC Hneq) as Hnl.
    unfold sat_cube in HU. rewrite Forall_forall in HU.
    pose proof (HU (neg_lit l) Hnl) as Hnval.
    rewrite eval_neg_lit, Hval in Hnval. discriminate.
Qed.

Theorem ratchet_trace_sound : forall F P k st1 st2 rho,
  sat_cnf rho F ->
  ratchet_models rho st1 ->
  RatchetTrace F P k st1 st2 ->
  ratchet_models rho st2.
Proof.
  intros F P k st1 st2 rho HF Hm Htr.
  induction Htr; [exact Hm |].
  exact (IHHtr (ratchet_step_sound F P st1 st2 rho HF Hm H)).
Qed.

Theorem ratchet_refutes_sound : forall F P k st_end,
  RatchetTrace F P k ratchet_empty st_end ->
  RatchetRefutes F st_end ->
  forall rho, ~ sat_cnf rho F.
Proof.
  intros F P k st_end Htr Href rho HF.
  assert (Hempty : ratchet_models rho ratchet_empty) by (split; constructor).
  destruct (ratchet_trace_sound F P k ratchet_empty st_end rho HF Hempty Htr) as [HU _].
  inversion Href; subst.
  - unfold sat_cube in HU. rewrite Forall_forall in HU.
    pose proof (HU l H) as Hl.
    pose proof (HU (neg_lit l) H0) as Hnl.
    rewrite eval_neg_lit, Hl in Hnl. discriminate.
  - unfold sat_cnf in HF. rewrite Forall_forall in HF.
    pose proof (HF C H) as HC.
    unfold sat_clause in HC. rewrite Exists_exists in HC.
    destruct HC as [l [HlC Hval]].
    unfold sat_cube in HU. rewrite Forall_forall in HU.
    pose proof (HU (neg_lit l) (H0 l HlC)) as Hnval.
    rewrite eval_neg_lit, Hval in Hnval. discriminate.
  - exact (big_bicycle_unsat B x H0 H1 rho (H rho HF HU)).
Qed.

Theorem ratchet_captures_sat_sound : forall F st,
  RatchetCapturesSat F st ->
  exists rho, sat_cnf rho F.
Proof.
  intros F st [rho _ HF]. exists rho; exact HF.
Qed.

(* 24e. Percolation Ratchet Residual-Binary Monotonicity Law:
   A binary clause `(a, b)` is *awakened* by `(F, U)` if some clause `C in F`
   reduces to `(a \/ b)` after falsifying literals whose negations sit in `U`.
   Any ratchet step extending `U` to `U'` preserves every awakened binary's
   entailment (monotonically feeding the residual BIG wavefront). *)
Definition binary_awakened (F : list (list Lit)) (U : list Lit) (a b : Lit) : Prop :=
  exists C, In C F /\
    (forall l, In l C -> l = a \/ l = b \/ In (neg_lit l) U).

Theorem binary_awakened_entailed : forall F U a b rho,
  sat_cnf rho F ->
  sat_cube rho U ->
  binary_awakened F U a b ->
  sat_bin rho a b.
Proof.
  intros F U a b rho HF HU [C [HC Hred]].
  unfold sat_cnf in HF. rewrite Forall_forall in HF.
  pose proof (HF C HC) as HsatC.
  unfold sat_clause in HsatC. rewrite Exists_exists in HsatC.
  destruct HsatC as [l [HlC Hval]].
  destruct (Hred l HlC) as [-> | [-> | Hnl]].
  - left; exact Hval.
  - right; exact Hval.
  - unfold sat_cube in HU. rewrite Forall_forall in HU.
    pose proof (HU (neg_lit l) Hnl) as Hnval.
    rewrite eval_neg_lit, Hval in Hnval. discriminate.
Qed.

Theorem ratchet_residual_binary_monotone : forall F U U' a b,
  incl U U' ->
  binary_awakened F U a b ->
  binary_awakened F U' a b.
Proof.
  intros F U U' a b Hincl [C [HC Hred]].
  exists C. split; [exact HC |].
  intros l HlC.
  destruct (Hred l HlC) as [H1 | [H2 | H3]];
    [left; exact H1 | right; left; exact H2 | right; right; exact (Hincl _ H3)].
Qed.

Lemma ratchet_step_units_incl : forall F P st1 st2,
  RatchetStep F P st1 st2 ->
  incl (rs_units st1) (rs_units st2).
Proof.
  intros F P st1 st2 Hstep.
  inversion Hstep; subst; simpl;
    try (intros l Hl; right; exact Hl);
    try (intros l Hl; exact Hl).
Qed.

Theorem ratchet_trace_preserves_awakened_binaries : forall F P k st1 st2 a b,
  RatchetTrace F P k st1 st2 ->
  binary_awakened F (rs_units st1) a b ->
  binary_awakened F (rs_units st2) a b.
Proof.
  intros F P k st1 st2 a b Htr Haw.
  induction Htr; [exact Haw |].
  apply IHHtr.
  exact (ratchet_residual_binary_monotone F (rs_units st1) (rs_units st2) a b
           (ratchet_step_units_incl F P st1 st2 H) Haw).
Qed.

(* Bridges from Section 21 Surviving-Wave SAT Captures directly into `RatchetCapturesSat`:
   certifying that both `t3_fl_2sat_capture` and `t3_fl_renhorn_capture` are valid
   terminal collapse exits for `SupercriticalCollapseRegion`. *)
Theorem ratchet_capture_from_2sat :
  forall F st (assigned : Var -> bool) (rho_t rho_2sat : Env),
    Forall (fun l => assigned (fst l) = true /\ eval_lit rho_t l = true) (rs_units st) ->
    Forall (fun C =>
      (exists l, In l C /\ assigned (fst l) = true /\ eval_lit rho_t l = true) \/
      (exists R, Forall (fun l => In l C /\ assigned (fst l) = false) R /\ sat_clause rho_2sat R)
    ) F ->
    RatchetCapturesSat F st.
Proof.
  intros F st assigned rho_t rho_2sat Hunits Hcov.
  set (rho_ext := fun v => if assigned v then rho_t v else rho_2sat v).
  apply (RC_ModelWitness F st rho_ext).
  - unfold sat_cube. rewrite Forall_forall in *.
    intros [v s] Hin. destruct (Hunits (v, s) Hin) as [Hass Hval].
    unfold rho_ext, eval_lit in *; simpl in *.
    rewrite Hass. exact Hval.
  - exact (wave_2sat_capture_sound F assigned rho_t rho_2sat Hcov).
Qed.

Theorem ratchet_capture_from_renhorn :
  forall F st (assigned : Var -> bool) (rho_t rho_rh : Env),
    Forall (fun l => assigned (fst l) = true /\ eval_lit rho_t l = true) (rs_units st) ->
    Forall (fun C =>
      (exists l, In l C /\ assigned (fst l) = true /\ eval_lit rho_t l = true) \/
      (exists R,
         Forall (fun l => In l C /\ assigned (fst l) = false) R /\
         2 <= length R /\
         sat_cnf rho_rh (ren_horn_clause_2sat R))
    ) F ->
    RatchetCapturesSat F st.
Proof.
  intros F st assigned rho_t rho_rh Hunits Hcov.
  set (rho_ext := fun v => if assigned v then rho_t v else negb (rho_rh v)).
  apply (RC_ModelWitness F st rho_ext).
  - unfold sat_cube. rewrite Forall_forall in *.
    intros [v s] Hin. destruct (Hunits (v, s) Hin) as [Hass Hval].
    unfold rho_ext, eval_lit in *; simpl in *.
    rewrite Hass. exact Hval.
  - exact (wave_renamable_horn_capture_sound F assigned rho_t rho_rh Hcov).
Qed.

(* 24f. Strict Unassigned-Variable Measure & Guaranteed Ratchet Termination:
   Every fresh-variable lightning strike strictly decreases `unassigned_count n U`,
   so a wave-lightning ratchet terminates in at most `n` fresh strikes. *)
Fixpoint var_in_lits (v : Var) (U : list Lit) : bool :=
  match U with
  | [] => false
  | l :: rest => if Nat.eqb (fst l) v then true else var_in_lits v rest
  end.

Fixpoint unassigned_count (n : nat) (U : list Lit) : nat :=
  match n with
  | 0 => 0
  | S n' => (if var_in_lits n' U then 0 else 1) + unassigned_count n' U
  end.

Lemma unassigned_count_le : forall n U, unassigned_count n U <= n.
Proof.
  induction n as [| n' IH]; intro U; simpl; [lia |].
  destruct (var_in_lits n' U); pose proof (IH U); lia.
Qed.

Lemma unassigned_count_cons_le : forall n (l : Lit) U,
  unassigned_count n (l :: U) <= unassigned_count n U.
Proof.
  induction n as [| n' IH]; intros l U; simpl; [lia |].
  pose proof (IH l U).
  destruct (Nat.eqb (fst l) n'), (var_in_lits n' U); lia.
Qed.

Theorem ratchet_unassigned_measure_decreases : forall n (l : Lit) U,
  fst l < n ->
  var_in_lits (fst l) U = false ->
  unassigned_count n (l :: U) < unassigned_count n U.
Proof.
  induction n as [| n' IH]; intros l U Hlt Hfresh; simpl in *; [lia |].
  destruct (Nat.eqb (fst l) n') eqn:Eeq.
  - apply Nat.eqb_eq in Eeq. rewrite <- Eeq, Hfresh.
    pose proof (unassigned_count_cons_le (fst l) l U). simpl. lia.
  - apply Nat.eqb_neq in Eeq.
    assert (Hlt' : fst l < n') by lia.
    pose proof (IH l U Hlt' Hfresh).
    destruct (var_in_lits n' U); lia.
Qed.

(* 24g. The Supercritical Ratchet Collapse Theorem (Formalizing the Conjecture):
   Cleanly separates what is deterministically provable from the empirical/probabilistic
   hypothesis on random 3-SAT:

   A predicate `Phi : RatchetState -> Prop` is a *Supercritical Collapse Region* for
   `(F, P, n)` if:
     1. (Ratchet Closure) Every ratchet step from a `Phi`-state preserves `Phi`.
     2. (Strike Progress) Every non-terminal `Phi`-state admits a bounded-depth
        ratchet step strictly decreasing `unassigned_count n (rs_units st)`.

   Theorem (`supercritical_region_necessarily_collapses`):
     Once the solver reaches ANY state `st0` in `Phi`, the parameter-bounded
     percolation ratchet NECESSARILY collapses the entire remaining subproblem
     (to exact UNSAT or exact SAT capture) in at most `unassigned_count n (rs_units st0) <= n`
     strikes and ZERO search splits.

   The empirical Supercriticality Conjecture on random 3-SAT (`alpha ~ 4.267`) is then
   precisely the probabilistic statement that `Lambda_BIG(F[U]) >= Lambda_ignite(k, d)`
   (equivalently `p <= 0.806` globally, or a nucleated pocket `S` with `Lambda_BIG(S) > 1`)
   constitutes a `SupercriticalCollapseRegion` with probability `1 - o(1)`. *)
Record SupercriticalCollapseRegion
    (F : list (list Lit)) (P : DiveParams) (n : nat)
    (Phi : RatchetState -> Prop) : Prop := mkSupercriticalCollapseRegion {
  scr_closed : forall st st',
    Phi st -> RatchetStep F P st st' -> Phi st';
  scr_progress : forall st,
    Phi st ->
    RatchetRefutes F st \/
    RatchetCapturesSat F st \/
    (exists st',
       RatchetStep F P st st' /\
       unassigned_count n (rs_units st') < unassigned_count n (rs_units st));
}.

Lemma supercritical_collapse_by_fuel : forall F P n Phi,
  SupercriticalCollapseRegion F P n Phi ->
  forall fuel st,
    Phi st ->
    unassigned_count n (rs_units st) <= fuel ->
    exists k st_end,
      k <= unassigned_count n (rs_units st) /\
      RatchetTrace F P k st st_end /\
      (RatchetRefutes F st_end \/ RatchetCapturesSat F st_end).
Proof.
  intros F P n Phi Hreg fuel.
  induction fuel as [| fuel' IH]; intros st Hphi Hbound.
  - destruct (scr_progress F P n Phi Hreg st Hphi) as [Href | [Hsat | [st' [_ Hdec]]]].
    + exists 0, st; repeat split; [lia | constructor | left; exact Href].
    + exists 0, st; repeat split; [lia | constructor | right; exact Hsat].
    + lia.
  - destruct (scr_progress F P n Phi Hreg st Hphi) as [Href | [Hsat | [st' [Hstep Hdec]]]].
    + exists 0, st; repeat split; [lia | constructor | left; exact Href].
    + exists 0, st; repeat split; [lia | constructor | right; exact Hsat].
    + assert (Hphi' : Phi st') by (exact (scr_closed F P n Phi Hreg st st' Hphi Hstep)).
      assert (Hbound' : unassigned_count n (rs_units st') <= fuel') by lia.
      destruct (IH st' Hphi' Hbound') as [k [st_end [Hk [Htr Hterm]]]].
      exists (S k), st_end. repeat split; [lia | exact (RT_Step F P k st st' st_end Hstep Htr) | exact Hterm].
Qed.

Theorem supercritical_region_necessarily_collapses : forall F P n Phi st0,
  SupercriticalCollapseRegion F P n Phi ->
  Phi st0 ->
  exists k st_end,
    k <= unassigned_count n (rs_units st0) /\
    k <= n /\
    RatchetTrace F P k st0 st_end /\
    (RatchetRefutes F st_end \/ RatchetCapturesSat F st_end).
Proof.
  intros F P n Phi st0 Hreg Hphi0.
  pose proof (unassigned_count_le n (rs_units st0)) as Hle_n.
  destruct (supercritical_collapse_by_fuel F P n Phi Hreg
              (unassigned_count n (rs_units st0)) st0 Hphi0 (le_n _))
    as [k [st_end [Hk [Htr Hterm]]]].
  exists k, st_end. repeat split; [exact Hk | lia | exact Htr | exact Hterm].
Qed.

(* End-to-end Soundness + Zero-Split Collapse Corollary from Root:
   If an initial sequence of `k0` ratchet steps enters a `SupercriticalCollapseRegion`,
   then the formula `F` is decided (certified UNSAT or SAT) in `<= k0 + n` total
   parameter-bounded ratchet steps with ZERO search splits. *)
Lemma ratchet_trace_app : forall F P k1 k2 st1 st2 st3,
  RatchetTrace F P k1 st1 st2 ->
  RatchetTrace F P k2 st2 st3 ->
  RatchetTrace F P (k1 + k2) st1 st3.
Proof.
  intros F P k1 k2 st1 st2 st3 H1 H2.
  induction H1; simpl; [exact H2 | exact (RT_Step F P _ _ _ _ H (IHRatchetTrace H2))].
Qed.

Theorem ratchet_supercritical_decision_sound_and_complete :
  forall F P n Phi k0 st0,
    RatchetTrace F P k0 ratchet_empty st0 ->
    SupercriticalCollapseRegion F P n Phi ->
    Phi st0 ->
    exists k st_end,
      k <= k0 + n /\
      RatchetTrace F P k ratchet_empty st_end /\
      ((RatchetRefutes F st_end /\ forall rho, ~ sat_cnf rho F) \/
       (RatchetCapturesSat F st_end /\ exists rho, sat_cnf rho F)).
Proof.
  intros F P n Phi k0 st0 Htr0 Hreg Hphi0.
  destruct (supercritical_region_necessarily_collapses F P n Phi st0 Hreg Hphi0)
    as [k1 [st_end [_ [Hk1_n [Htr1 Hterm]]]]].
  pose proof (ratchet_trace_app F P k0 k1 ratchet_empty st0 st_end Htr0 Htr1) as Htr_all.
  exists (k0 + k1), st_end. repeat split; [lia | exact Htr_all |].
  destruct Hterm as [Href | Hsat].
  - left; split; [exact Href | exact (ratchet_refutes_sound F P (k0 + k1) st_end Htr_all Href)].
  - right; split; [exact Hsat | exact (ratchet_captures_sat_sound F st_end Hsat)].
Qed.

(* ========================================================================= *)
(* 25. 2-Ply Native Disjoint Cube-Jumping Partition Soundness                *)
(*     (`try_emit_cube4_or_asym` in `src/rfs.rs`: 4-way and asym-3 splits)   *)
(* ========================================================================= *)

Definition cube4_branches (x0 y0 y1 : Lit) : list (list Lit) :=
  [[x0; y0]; [x0; neg_lit y0]; [neg_lit x0; y1]; [neg_lit x0; neg_lit y1]].

Definition asym3_branches (x0 y1 : Lit) : list (list Lit) :=
  [[x0]; [neg_lit x0; y1]; [neg_lit x0; neg_lit y1]].

Theorem cube4_partition_iff : forall rho F x0 y0 y1,
  sat_cnf rho F <->
  Exists (fun K => sat_cnf rho F /\ sat_cube rho K) (cube4_branches x0 y0 y1).
Proof.
  intros rho F x0 y0 y1. unfold cube4_branches, sat_cube. split.
  - intro HF.
    destruct (eval_lit rho x0) eqn:Hx.
    + destruct (eval_lit rho y0) eqn:Hy0.
      * apply Exists_cons_hd. split; [exact HF | repeat constructor; assumption].
      * apply Exists_cons_tl, Exists_cons_hd. split; [exact HF | repeat constructor; [exact Hx | rewrite eval_neg_lit, Hy0; reflexivity]].
    + destruct (eval_lit rho y1) eqn:Hy1.
      * apply Exists_cons_tl, Exists_cons_tl, Exists_cons_hd. split; [exact HF | repeat constructor; [rewrite eval_neg_lit, Hx; reflexivity | exact Hy1]].
      * apply Exists_cons_tl, Exists_cons_tl, Exists_cons_tl, Exists_cons_hd. split; [exact HF | repeat constructor; [rewrite eval_neg_lit, Hx; reflexivity | rewrite eval_neg_lit, Hy1; reflexivity]].
  - intro H. apply Exists_exists in H as [K [_ [HF _]]]. exact HF.
Qed.

Theorem cube4_partition_disjoint : forall rho x0 y0 y1 i j Ki Kj,
  nth_error (cube4_branches x0 y0 y1) i = Some Ki ->
  nth_error (cube4_branches x0 y0 y1) j = Some Kj ->
  sat_cube rho Ki ->
  sat_cube rho Kj ->
  i = j.
Proof.
  intros rho x0 y0 y1 i j Ki Kj Hi Hj Hsi Hsj.
  unfold cube4_branches, sat_cube in *.
  destruct i as [|[|[|[|i']]]]; simpl in Hi; try (destruct i'; discriminate); inversion Hi; subst;
  destruct j as [|[|[|[|j']]]]; simpl in Hj; try (destruct j'; discriminate); inversion Hj; subst; try reflexivity;
  repeat match goal with
  | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
  end;
  cbv beta in *;
  repeat rewrite eval_neg_lit in *;
  destruct (eval_lit rho x0), (eval_lit rho y0), (eval_lit rho y1);
  simpl in *; congruence.
Qed.

Theorem asym3_partition_iff : forall rho F x0 y1,
  sat_cnf rho F <->
  Exists (fun K => sat_cnf rho F /\ sat_cube rho K) (asym3_branches x0 y1).
Proof.
  intros rho F x0 y1. unfold asym3_branches, sat_cube. split.
  - intro HF.
    destruct (eval_lit rho x0) eqn:Hx.
    + apply Exists_cons_hd. split; [exact HF | repeat constructor; exact Hx].
    + destruct (eval_lit rho y1) eqn:Hy1.
      * apply Exists_cons_tl, Exists_cons_hd. split; [exact HF | repeat constructor; [rewrite eval_neg_lit, Hx; reflexivity | exact Hy1]].
      * apply Exists_cons_tl, Exists_cons_tl, Exists_cons_hd. split; [exact HF | repeat constructor; [rewrite eval_neg_lit, Hx; reflexivity | rewrite eval_neg_lit, Hy1; reflexivity]].
  - intro H. apply Exists_exists in H as [K [_ [HF _]]]. exact HF.
Qed.

Theorem asym3_partition_disjoint : forall rho x0 y1 i j Ki Kj,
  nth_error (asym3_branches x0 y1) i = Some Ki ->
  nth_error (asym3_branches x0 y1) j = Some Kj ->
  sat_cube rho Ki ->
  sat_cube rho Kj ->
  i = j.
Proof.
  intros rho x0 y1 i j Ki Kj Hi Hj Hsi Hsj.
  unfold asym3_branches, sat_cube in *.
  destruct i as [|[|[|i']]]; simpl in Hi; try (destruct i'; discriminate); inversion Hi; subst;
  destruct j as [|[|[|j']]]; simpl in Hj; try (destruct j'; discriminate); inversion Hj; subst; try reflexivity;
  repeat match goal with
  | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
  end;
  cbv beta in *;
  repeat rewrite eval_neg_lit in *;
  destruct (eval_lit rho x0), (eval_lit rho y1);
  simpl in *; congruence.
Qed.

(* ========================================================================= *)
(* 26. SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`)      *)
(*     Gentle-Polarity Clause-Density Drop, Basin Capture & Parallel Race    *)
(*     (`sat_rod_sniper_stoppable` / `solve_rfs_parallel_obs_with_rod`)      *)
(* ========================================================================= *)

Definition clause_has_lit (l : Lit) (c : list Lit) : bool :=
  existsb (lit_eqb l) c.

Definition restrict_clause (l : Lit) (c : list Lit) : list Lit :=
  filter (fun x => negb (lit_eqb x (neg_lit l))) c.

Definition restrict_cnf (l : Lit) (F : list (list Lit)) : list (list Lit) :=
  map (restrict_clause l) (filter (fun c => negb (clause_has_lit l c)) F).

Definition count_occ_lit (l : Lit) (F : list (list Lit)) : nat :=
  length (filter (clause_has_lit l) F).

Lemma clause_has_lit_true_iff : forall l c,
  clause_has_lit l c = true <-> In l c.
Proof.
  intros l c. unfold clause_has_lit.
  rewrite existsb_exists. split.
  - intros [x [Hx Heq]]. apply lit_eqb_eq in Heq. subst. exact Hx.
  - intro Hin. exists l. split; [exact Hin | apply lit_eqb_eq; reflexivity].
Qed.

Lemma filter_partition_length : forall (A : Type) (f : A -> bool) (xs : list A),
  length (filter (fun x => negb (f x)) xs) + length (filter f xs) = length xs.
Proof.
  intros A f xs. induction xs as [|x xs IH]; simpl; [reflexivity |].
  destruct (f x); simpl; lia.
Qed.

(* Theorem 26a: Exact clause-count drop under literal restriction. *)
Theorem restrict_cnf_clause_drop : forall l F,
  length (restrict_cnf l F) + count_occ_lit l F = length F.
Proof.
  intros l F. unfold restrict_cnf, count_occ_lit.
  rewrite map_length.
  apply filter_partition_length.
Qed.

(* Theorem 26b: Gentle-polarity monotonicity — choosing the literal with the
   highest positive occurrence count strictly minimizes surviving clause count
   per decision, driving clause density downward toward SAT basins. *)
Theorem gentle_polarity_minimizes_clauses : forall l1 l2 F,
  count_occ_lit l1 F >= count_occ_lit l2 F ->
  length (restrict_cnf l1 F) <= length (restrict_cnf l2 F).
Proof.
  intros l1 l2 F Hge.
  pose proof (restrict_cnf_clause_drop l1 F) as H1.
  pose proof (restrict_cnf_clause_drop l2 F) as H2.
  lia.
Qed.

Lemma sat_clause_of_in : forall rho l c,
  eval_lit rho l = true ->
  In l c ->
  sat_clause rho c.
Proof.
  intros rho l c Hev Hin. unfold sat_clause.
  apply Exists_exists. exists l. split; assumption.
Qed.

Lemma sat_clause_of_restrict : forall rho l c,
  sat_clause rho (restrict_clause l c) ->
  sat_clause rho c.
Proof.
  intros rho l c H. unfold sat_clause, restrict_clause in *.
  apply Exists_exists in H as [x [Hin Hev]].
  apply filter_In in Hin as [Hin_c _].
  apply Exists_exists. exists x. split; assumption.
Qed.

Lemma sat_clause_to_restrict : forall rho l c,
  eval_lit rho l = true ->
  sat_clause rho c ->
  sat_clause rho (restrict_clause l c).
Proof.
  intros rho l c Hev H. unfold sat_clause, restrict_clause in *.
  apply Exists_exists in H as [x [Hin Hx]].
  apply Exists_exists. exists x. split; [| exact Hx].
  apply filter_In. split; [exact Hin |].
  destruct (lit_eqb x (neg_lit l)) eqn:E; [| reflexivity].
  apply lit_eqb_eq in E. subst x.
  rewrite eval_neg_lit, Hev in Hx. discriminate.
Qed.

(* Theorem 26c: Literal restriction is sound and complete under `l = true`. *)
Theorem restrict_cnf_sound_lift : forall rho l F,
  eval_lit rho l = true ->
  sat_cnf rho (restrict_cnf l F) ->
  sat_cnf rho F.
Proof.
  intros rho l F Hev Hsat.
  unfold sat_cnf, restrict_cnf in *.
  rewrite Forall_forall in *.
  intros c Hin.
  destruct (clause_has_lit l c) eqn:Hhas.
  - apply clause_has_lit_true_iff in Hhas.
    exact (sat_clause_of_in rho l c Hev Hhas).
  - apply sat_clause_of_restrict with (l := l).
    apply Hsat. apply in_map.
    apply filter_In. split; [exact Hin | rewrite Hhas; reflexivity].
Qed.

Theorem restrict_cnf_complete : forall rho l F,
  eval_lit rho l = true ->
  sat_cnf rho F ->
  sat_cnf rho (restrict_cnf l F).
Proof.
  intros rho l F Hev Hsat.
  unfold sat_cnf, restrict_cnf in *.
  rewrite Forall_forall in *.
  intros c' Hin'.
  apply in_map_iff in Hin' as [c [Heq Hin_f]].
  subst c'. apply filter_In in Hin_f as [Hin_c _].
  apply sat_clause_to_restrict; [exact Hev | apply Hsat; exact Hin_c].
Qed.

Definition cube_to_cnf (K : list Lit) : list (list Lit) :=
  map (fun l => [l]) K.

Lemma sat_cnf_app_cube_iff : forall rho F K,
  sat_cnf rho (F ++ cube_to_cnf K) <-> (sat_cnf rho F /\ sat_cube rho K).
Proof.
  intros rho F K. unfold sat_cnf, sat_cube, cube_to_cnf.
  rewrite Forall_app, Forall_map.
  split.
  - intros [HF HK]. split; [exact HF |].
    eapply Forall_impl; [| exact HK].
    intros l Hl. unfold sat_clause in Hl.
    inversion Hl as [? ? Hhd | ? ? Htl]; [exact Hhd | inversion Htl].
  - intros [HF HK]. split; [exact HF |].
    eapply Forall_impl; [| exact HK].
    intros l Hl. unfold sat_clause. constructor; exact Hl.
Qed.

(* Inductive semantics of a lightning-rod strike (`strike_dfs` in `src/rfs.rs`):
   - `Rod_Direct`: direct verified model witness (e.g., empty/T0 terminal SAT).
   - `Rod_WaveCapture`: surviving-wave 2-SAT / Renamable-Horn / trail SAT capture
     at the FSS percolation cliff (`RatchetCapturesSat`, Section 24).
   - `Rod_ReduceLift`: any sound equisatisfiable reduction step `(F -> F')`
     paired with its chronological `UndoStack` lifting function `lift`.
   - `Rod_Decide`: gentle-polarity (or backtrack-negated) literal restriction
     `F[l = true]`, recording `l` in the strike cube `K`. *)
Inductive RodStrike : list (list Lit) -> list Lit -> Env -> Prop :=
| Rod_Direct : forall F rho,
    sat_cnf rho F ->
    RodStrike F [] rho
| Rod_WaveCapture : forall F st rho,
    RatchetCapturesSat F st ->
    sat_cnf rho F ->
    RodStrike F [] rho
| Rod_ReduceLift : forall F F' K lift rho,
    (forall r, sat_cnf r F' -> sat_cnf (lift r) F) ->
    (forall r, sat_cube r K -> sat_cube (lift r) K) ->
    RodStrike F' K rho ->
    RodStrike F K (lift rho)
| Rod_Decide : forall F l K rho,
    eval_lit rho l = true ->
    RodStrike (restrict_cnf l F) K rho ->
    RodStrike F (l :: K) rho.

(* Theorem 26d: Every witness returned by any lightning-rod strike (regardless
   of restart schedule, heuristic literal choices, or ballistic depth) is a
   valid model of the original formula `F` and every decision literal in `K`. *)
Theorem rod_strike_sound : forall F K rho,
  RodStrike F K rho ->
  sat_cnf rho F /\ sat_cube rho K.
Proof.
  intros F K rho H. induction H as
    [ F rho Hsat
    | F st rho _ Hsat
    | F F' K lift rho HliftF HliftK Hsub IH
    | F l K rho Hev Hsub IH ].
  - split; [exact Hsat | constructor].
  - split; [exact Hsat | constructor].
  - destruct IH as [HF' HK].
    split; [apply HliftF; exact HF' | apply HliftK; exact HK].
  - destruct IH as [Hres HK].
    split.
    + exact (restrict_cnf_sound_lift rho l F Hev Hres).
    + unfold sat_cube. constructor; [exact Hev | exact HK].
Qed.

(* Theorem 26e: Basin-capture completeness under supercritical cliff entry.
   If a gentle-polarity strike cube `K` stays inside a SAT basin of `F` and
   pushes `F /\ K` into a `SupercriticalCollapseRegion` (Section 24), then the
   FSS-gated `FL` ratchet necessarily terminates within `<= k0 + n` steps with
   a surviving-wave SAT capture yielding a verified model of `F` (it can never
   falsely refute a consistent SAT basin). *)
Theorem rod_basin_capture_if_cliff_entered :
  forall F K P n Phi k0 st0,
    (exists rho0, sat_cnf rho0 F /\ sat_cube rho0 K) ->
    RatchetTrace (F ++ cube_to_cnf K) P k0 ratchet_empty st0 ->
    SupercriticalCollapseRegion (F ++ cube_to_cnf K) P n Phi ->
    Phi st0 ->
    exists k st_end rho,
      k <= k0 + n /\
      RatchetTrace (F ++ cube_to_cnf K) P k ratchet_empty st_end /\
      RatchetCapturesSat (F ++ cube_to_cnf K) st_end /\
      sat_cnf rho F /\ sat_cube rho K.
Proof.
  intros F K P n Phi k0 st0 [rho0 [HF0 HK0]] Htr0 Hreg Hphi0.
  destruct (ratchet_supercritical_decision_sound_and_complete
              (F ++ cube_to_cnf K) P n Phi k0 st0 Htr0 Hreg Hphi0)
    as [k [st_end [Hk [Htr [Href | [Hcap [rho Hsat]]]]]]].
  - destruct Href as [_ Hunsat].
    exfalso. apply (Hunsat rho0).
    apply sat_cnf_app_cube_iff. split; assumption.
  - apply sat_cnf_app_cube_iff in Hsat as [HF HK].
    exists k, st_end, rho.
    repeat split; assumption.
Qed.

(* Theorem 26f: Parallel portfolio & ballistic sidecar race soundness
   (`solve_rfs_parallel_obs_with_rod` with `--threads >= 2` and `--sat-rod N`
   or `--sat-rod ballistic`). *)
Theorem par_rod_race_sound : forall F,
  (forall K rho, RodStrike F K rho -> sat_cnf rho F) /\
  ((forall rho, ~ sat_cnf rho F) -> ~ exists K rho, RodStrike F K rho).
Proof.
  intro F. split.
  - intros K rho H. exact (proj1 (rod_strike_sound F K rho H)).
  - intros Hunsat [K [rho H]].
    exact (Hunsat rho (proj1 (rod_strike_sound F K rho H))).
Qed.

(* ========================================================================= *)
(* 27. Pilot Policy-Independent Soundness (pi(F, H, B) -> A) &               *)
(*     Extended Partition Operators (eqsplit, xorsplit, clausesplit,         *)
(*     choicesplit with ALO Precondition) (`src/pilot/program.rs`,           *)
(*     `src/pilot/search.rs`, `src/pilot/memory.rs`)                         *)
(* ========================================================================= *)

(* 27a. Extended Partition Soundness & Disjointness *)

Definition eqsplit_branch_sat (rho : Env) (v1 v2 : Var) (neg : bool) : Prop :=
  if neg then rho v1 = negb (rho v2) else rho v1 = rho v2.

Theorem eqsplit_partition_iff : forall rho F v1 v2,
  sat_cnf rho F <->
  ((sat_cnf rho F /\ eqsplit_branch_sat rho v1 v2 false) \/
   (sat_cnf rho F /\ eqsplit_branch_sat rho v1 v2 true)).
Proof.
  intros rho F v1 v2. unfold eqsplit_branch_sat. split.
  - intro HF. destruct (rho v1), (rho v2); simpl; auto.
  - intros [[HF _] | [HF _]]; exact HF.
Qed.

Theorem eqsplit_partition_disjoint : forall rho v1 v2,
  eqsplit_branch_sat rho v1 v2 false ->
  eqsplit_branch_sat rho v1 v2 true ->
  False.
Proof.
  intros rho v1 v2 H1 H2. unfold eqsplit_branch_sat in *.
  destruct (rho v1), (rho v2); simpl in *; discriminate.
Qed.

Theorem xorsplit_partition_iff : forall rho F ls,
  sat_cnf rho F <->
  ((sat_cnf rho F /\ eval_xor rho ls = false) \/
   (sat_cnf rho F /\ eval_xor rho ls = true)).
Proof.
  intros rho F ls. split.
  - intro HF. destruct (eval_xor rho ls); auto.
  - intros [[HF _] | [HF _]]; exact HF.
Qed.

Theorem xorsplit_partition_disjoint : forall rho ls,
  eval_xor rho ls = false ->
  eval_xor rho ls = true ->
  False.
Proof.
  intros rho ls H1 H2. congruence.
Qed.

Definition neg_cube (c : list Lit) : list Lit := map neg_lit c.

Lemma sat_clause_dec_env : forall rho c,
  sat_clause rho c \/ sat_cube rho (neg_cube c).
Proof.
  intros rho c. induction c as [| l rest IH].
  - right. constructor.
  - destruct (eval_lit rho l) eqn:Hl.
    + left. unfold sat_clause. apply Exists_cons_hd. exact Hl.
    + destruct IH as [Hsat | Hneg].
      * left. unfold sat_clause. apply Exists_cons_tl. exact Hsat.
      * right. unfold sat_cube, neg_cube in *. simpl. constructor.
        -- rewrite eval_neg_lit, Hl. reflexivity.
        -- exact Hneg.
Qed.

Theorem clausesplit_partition_iff : forall rho F c,
  sat_cnf rho F <->
  (sat_cnf rho (c :: F) \/ (sat_cnf rho F /\ sat_cube rho (neg_cube c))).
Proof.
  intros rho F c. split.
  - intro HF. destruct (sat_clause_dec_env rho c) as [Hc | Hneg].
    + left. unfold sat_cnf in *. constructor; assumption.
    + right. split; assumption.
  - intros [Hadd | [HF _]].
    + inversion Hadd; assumption.
    + exact HF.
Qed.

Theorem clausesplit_partition_disjoint : forall rho c,
  sat_clause rho c ->
  sat_cube rho (neg_cube c) ->
  False.
Proof.
  intros rho c Hsat Hneg.
  unfold sat_clause in Hsat. unfold sat_cube, neg_cube in Hneg.
  apply Exists_exists in Hsat as [l [Hin Hl]].
  rewrite Forall_map, Forall_forall in Hneg.
  pose proof (Hneg l Hin) as Hnl.
  rewrite eval_neg_lit, Hl in Hnl. discriminate.
Qed.

(* `choicesplit` soundness requires the At-Least-One (ALO) entailment `F |= \/ g`
   (enforced in v38 by `choicesplit:verify` whenever `F` mutated since `let`). *)
Theorem choicesplit_partition_iff : forall rho F g,
  (forall r, sat_cnf r F -> sat_clause r g) ->
  sat_cnf rho F <->
  Exists (fun l => eval_lit rho l = true /\ sat_cnf rho (restrict_cnf l F)) g.
Proof.
  intros rho F g Halo. split.
  - intro HF. pose proof (Halo rho HF) as Hg.
    unfold sat_clause in Hg.
    apply Exists_exists in Hg as [l [Hin Hl]].
    apply Exists_exists. exists l. split; [exact Hin |].
    split; [exact Hl | exact (restrict_cnf_complete rho l F Hl HF)].
  - intro H. apply Exists_exists in H as [l [_ [Hl Hres]]].
    exact (restrict_cnf_sound_lift rho l F Hl Hres).
Qed.

Definition pairwise_excluded (rho : Env) (g : list Lit) : Prop :=
  forall i j a b,
    nth_error g i = Some a ->
    nth_error g j = Some b ->
    i <> j ->
    sat_bin rho (neg_lit a) (neg_lit b).

Theorem choicesplit_partition_disjoint : forall rho g i j a b,
  pairwise_excluded rho g ->
  nth_error g i = Some a ->
  nth_error g j = Some b ->
  eval_lit rho a = true ->
  eval_lit rho b = true ->
  i = j.
Proof.
  intros rho g i j a b Hexc Hi Hj Ha Hb.
  destruct (Nat.eq_dec i j) as [Heq | Hneq]; [exact Heq |].
  exfalso.
  pose proof (Hexc i j a b Hi Hj Hneq) as [Hna | Hnb];
    rewrite eval_neg_lit in *; [rewrite Ha in Hna | rewrite Hb in Hnb];
    discriminate.
Qed.

(* 27b. Controller-Kernel Separation: Policy-Independent Pilot Soundness *)

Inductive PilotVerdict : Type :=
| PV_Sat (rho : Env)
| PV_Unsat
| PV_Open.

(* Soundness-preserving equisatisfiable kernel rewrite with chronological lift. *)
Definition SoundRewrite (F F' : list (list Lit)) (lift : Env -> Env) : Prop :=
  (forall r, sat_cnf r F' -> sat_cnf (lift r) F) /\
  ((exists r, sat_cnf r F) -> (exists r', sat_cnf r' F')).

(* Sound covering family of child subproblems `(F_i, lift_i)`. *)
Definition SoundPartition
    (F : list (list Lit)) (children : list (list (list Lit) * (Env -> Env))) : Prop :=
  Forall (fun cl => forall r, sat_cnf r (fst cl) -> sat_cnf ((snd cl) r) F) children /\
  (forall r, sat_cnf r F -> Exists (fun cl => exists r', sat_cnf r' (fst cl)) children).

(* Operational soundness semantics of any Pilot policy `pi(F, H, B) -> A`.
   `H : Type` is completely opaque: path/search register banks, child feedback,
   SCC/probe rolling windows, fallback counters, `try` recovery, and `after`
   hooks may transition `h -> h'` arbitrarily without affecting logical validity. *)
Inductive PilotEval (H : Type) : list (list Lit) -> H -> PilotVerdict -> Prop :=
| PE_StateStep : forall F h h' v,
    PilotEval H F h' v ->
    PilotEval H F h v
| PE_SatVerified : forall F h rho,
    sat_cnf rho F ->
    PilotEval H F h (PV_Sat rho)
| PE_UnsatEmpty : forall F h,
    In [] F ->
    PilotEval H F h PV_Unsat
| PE_BudgetOpen : forall F h,
    PilotEval H F h PV_Open
| PE_RewriteSat : forall F F' lift h h' rho,
    SoundRewrite F F' lift ->
    PilotEval H F' h' (PV_Sat rho) ->
    PilotEval H F h (PV_Sat (lift rho))
| PE_RewriteUnsat : forall F F' lift h h',
    SoundRewrite F F' lift ->
    PilotEval H F' h' PV_Unsat ->
    PilotEval H F h PV_Unsat
| PE_RewriteOpen : forall F F' lift h h',
    SoundRewrite F F' lift ->
    PilotEval H F' h' PV_Open ->
    PilotEval H F h PV_Open
| PE_PartitionSat : forall F children F' lift h h' rho,
    SoundPartition F children ->
    In (F', lift) children ->
    PilotEval H F' h' (PV_Sat rho) ->
    PilotEval H F h (PV_Sat (lift rho))
| PE_PartitionUnsat : forall F children h,
    SoundPartition F children ->
    Forall (fun cl => exists h', PilotEval H (fst cl) h' PV_Unsat) children ->
    PilotEval H F h PV_Unsat
| PE_PartitionOpen : forall F children h,
    SoundPartition F children ->
    PilotEval H F h PV_Open.

Theorem pilot_sat_sound : forall (H : Type) F h rho,
  PilotEval H F h (PV_Sat rho) ->
  sat_cnf rho F.
Proof.
  intros H F h rho Hev.
  remember (PV_Sat rho) as v eqn:Hv.
  revert rho Hv.
  induction Hev; intros rho0 Hv; try discriminate;
    try (injection Hv as ?; subst).
  - exact (IHHev rho0 Hv).
  - exact H0.
  - destruct H0 as [Hlift _].
    apply Hlift. exact (IHHev rho eq_refl).
  - destruct H0 as [Hlifts _].
    rewrite Forall_forall in Hlifts.
    apply (Hlifts (F', lift) H1).
    exact (IHHev rho eq_refl).
Qed.

(* Direct mutual/nested induction for `pilot_unsat_sound` (without relying on
   Forall induction principles over Prop). *)
Theorem pilot_unsat_sound : forall (H : Type) F h,
  PilotEval H F h PV_Unsat ->
  forall rho, ~ sat_cnf rho F.
Proof.
  intros H F h Hev.
  remember PV_Unsat as v eqn:Hv.
  revert Hv.
  refine (
    (fix F_ind F0 h0 v0 (d : PilotEval H F0 h0 v0) {struct d} :
        v0 = PV_Unsat -> forall rho, ~ sat_cnf rho F0 :=
      match d in PilotEval _ F1 h1 v1 return v1 = PV_Unsat -> forall rho, ~ sat_cnf rho F1 with
      | PE_StateStep _ F1 h1 h1' v1 d1 => fun Hv rho Hsat =>
          F_ind F1 h1' v1 d1 Hv rho Hsat
      | PE_SatVerified _ _ _ _ _ => fun Hv => ltac:(discriminate Hv)
      | PE_UnsatEmpty _ F1 _ Hin => fun _ rho Hsat =>
          match Forall_forall (sat_clause rho) F1 with
          | conj Hfwd _ =>
              match Hfwd Hsat [] Hin with
              end
          end
      | PE_BudgetOpen _ _ _ => fun Hv => ltac:(discriminate Hv)
      | PE_RewriteSat _ _ _ _ _ _ _ _ _ => fun Hv => ltac:(discriminate Hv)
      | PE_RewriteUnsat _ F1 F1' lift h1 h1' Hrw d1 => fun _ rho Hsat =>
          match Hrw with
          | conj _ Hcomp =>
              match Hcomp (ex_intro _ rho Hsat) with
              | ex_intro _ r' Hr' => F_ind F1' h1' PV_Unsat d1 eq_refl r' Hr'
              end
          end
      | PE_RewriteOpen _ _ _ _ _ _ _ _ => fun Hv => ltac:(discriminate Hv)
      | PE_PartitionSat _ _ _ _ _ _ _ _ _ _ _ => fun Hv => ltac:(discriminate Hv)
      | PE_PartitionUnsat _ F1 children h1 Hpart Hall => fun _ rho Hsat =>
          match Hpart with
          | conj _ Hcov =>
              (fix check_children cs (Hc : Forall (fun cl => exists h', PilotEval H (fst cl) h' PV_Unsat) cs)
                   (Hex : Exists (fun cl => exists r', sat_cnf r' (fst cl)) cs) {struct Hc} : False :=
                 match Hc in Forall _ l return Exists (fun cl => exists r', sat_cnf r' (fst cl)) l -> False with
                 | @Forall_nil _ _ => fun He => match He with end
                 | @Forall_cons _ _ x l Hx Hl => fun He =>
                     match He in Exists _ l0 return l0 = x :: l -> False with
                     | @Exists_cons_hd _ _ y ys Hy => fun Heq =>
                         ltac:(inversion Heq; subst;
                               destruct Hx as [hx dx], Hy as [rx Hrx];
                               exact (F_ind (fst x) hx PV_Unsat dx eq_refl rx Hrx))
                     | @Exists_cons_tl _ _ y ys Hys => fun Heq =>
                         ltac:(inversion Heq; subst; exact (check_children l Hl Hys))
                     end eq_refl
                 end Hex) children Hall (Hcov rho Hsat)
          end
      | PE_PartitionOpen _ _ _ _ _ => fun Hv => ltac:(discriminate Hv)
      end) F h v Hev
  ).
Qed.

Theorem pilot_policy_invariant_soundness : forall (H : Type) F h v,
  PilotEval H F h v ->
  match v with
  | PV_Sat rho => sat_cnf rho F
  | PV_Unsat   => forall rho, ~ sat_cnf rho F
  | PV_Open    => True
  end.
Proof.
  intros H F h [rho | | ] Hev.
  - exact (pilot_sat_sound H F h rho Hev).
  - exact (pilot_unsat_sound H F h Hev).
  - exact I.
Qed.

(* Exploratory assumption isolation (`assume l` sets `exploratory = true`):
   SAT lifts validly back to `F` (when `eval_lit rho l = true`), whereas UNSAT
   on `restrict_cnf l F` refutes only the restricted slice `F /\ l`, never `F`. *)
Theorem pilot_exploratory_isolation : forall (H : Type) F l h,
  (forall rho, eval_lit rho l = true ->
               PilotEval H (restrict_cnf l F) h (PV_Sat rho) ->
               sat_cnf rho F) /\
  (PilotEval H (restrict_cnf l F) h PV_Unsat ->
   forall rho, sat_cnf rho F -> eval_lit rho l = false).
Proof.
  intros H F l h. split.
  - intros rho Hl Hev.
    apply (restrict_cnf_sound_lift rho l F Hl).
    exact (pilot_sat_sound H (restrict_cnf l F) h rho Hev).
  - intros Hev rho HF.
    destruct (eval_lit rho l) eqn:Hl; [| reflexivity].
    exfalso.
    apply (pilot_unsat_sound H (restrict_cnf l F) h Hev rho).
    exact (restrict_cnf_complete rho l F Hl HF).
Qed.

(* ========================================================================= *)
(* 28. Programmable Tier-0 Normalization & `big_acyclic` No-Cycle Theorem    *)
(*     (`src/reduce/normal.rs`, `src/pilot/program/normal.rs`)               *)
(* ========================================================================= *)

(* 28a. `big_acyclic`: No variable with both signs in binary clauses implies
   no 2-hop BIG chain, no directed cycle, no nontrivial SCC, and pure-literal SAT. *)

Definition var_has_sign (B : list (Lit * Lit)) (v : Var) (s : bool) : Prop :=
  exists a b, In (a, b) B /\ (a = (v, s) \/ b = (v, s)).

Definition big_acyclic_spec (B : list (Lit * Lit)) : Prop :=
  forall v, ~ (var_has_sign B v true /\ var_has_sign B v false).

Lemma big_edge_out_neg_sign : forall B u v,
  big_edge B u v ->
  var_has_sign B (fst u) (negb (snd u)).
Proof.
  intros B u v Hedge. destruct Hedge as [x y Hin | x y Hin].
  - exists x, y. split; [exact Hin | left].
    destruct x as [vx sx]; unfold neg_lit; simpl; rewrite negb_involutive; reflexivity.
  - exists x, y. split; [exact Hin | right].
    destruct y as [vy sy]; unfold neg_lit; simpl; rewrite negb_involutive; reflexivity.
Qed.

Lemma big_edge_in_pos_sign : forall B u v,
  big_edge B u v ->
  var_has_sign B (fst v) (snd v).
Proof.
  intros B u [vv sv] Hedge. inversion Hedge as [x y Hin | x y Hin]; subst.
  - exists x, (vv, sv). split; [exact Hin | right; reflexivity].
  - exists (vv, sv), y. split; [exact Hin | left; reflexivity].
Qed.

Theorem big_acyclic_no_2hop_chain : forall B u v w,
  big_acyclic_spec B ->
  big_edge B u v ->
  big_edge B v w ->
  False.
Proof.
  intros B u [vv sv] w Hacyc H1 H2.
  pose proof (big_edge_in_pos_sign B u (vv, sv) H1) as Hin.
  pose proof (big_edge_out_neg_sign B (vv, sv) w H2) as Hout.
  simpl in Hin, Hout.
  destruct sv; simpl in Hout; apply (Hacyc vv); split; assumption.
Qed.

Theorem big_acyclic_no_self_loop : forall B u,
  big_acyclic_spec B ->
  big_edge B u u ->
  False.
Proof.
  intros B u Hacyc Hloop.
  exact (big_acyclic_no_2hop_chain B u u u Hacyc Hloop Hloop).
Qed.

(* No non-empty directed cycle exists in G(B) when `big_acyclic = 1`. *)
Theorem big_acyclic_no_cycle : forall B l,
  big_acyclic_spec B ->
  big_reach_plus B l l ->
  False.
Proof.
  intros B l Hacyc Hcyc.
  inversion Hcyc as [a b c Hab Hbc]; subst.
  inversion Hbc as [| b' d c' Hbd Hdc]; subst.
  - exact (big_acyclic_no_self_loop B l Hacyc Hab).
  - exact (big_acyclic_no_2hop_chain B l b d Hacyc Hab Hbd).
Qed.

(* Consequently, no two distinct literals can be mutually reachable (no nontrivial SCC). *)
Theorem big_acyclic_no_nontrivial_scc : forall B a b,
  big_acyclic_spec B ->
  a <> b ->
  big_reach B a b ->
  big_reach B b a ->
  False.
Proof.
  intros B a b Hacyc Hneq Hab Hba.
  inversion Hab as [| a' c b' Hac Hcb]; subst; [contradiction |].
  apply (big_acyclic_no_cycle B a Hacyc).
  apply big_reach_plus_intro with (b := c); [exact Hac |].
  exact (big_reach_trans B c b a Hcb Hba).
Qed.

(* Executable polarity-flag check matching `normal.rs::operand("big_acyclic")`. *)
Fixpoint var_has_sign_b (B : list (Lit * Lit)) (v : Var) (s : bool) : bool :=
  match B with
  | [] => false
  | (a, b) :: rest =>
      lit_eqb a (v, s) || lit_eqb b (v, s) || var_has_sign_b rest v s
  end.

Lemma var_has_sign_b_iff : forall B v s,
  var_has_sign_b B v s = true <-> var_has_sign B v s.
Proof.
  intros B v s. induction B as [| [a b] rest IH]; simpl.
  - split; [discriminate | intros [a [b [Hin _]]]; inversion Hin].
  - rewrite !orb_true_iff, !lit_eqb_eq, IH. split.
    + intros [[Ha | Hb] | [x [y [Hin Hxy]]]].
      * exists a, b; split; [left; reflexivity | left; exact Ha].
      * exists a, b; split; [left; reflexivity | right; exact Hb].
      * exists x, y; split; [right; exact Hin | exact Hxy].
    + intros [x [y [[Heq | Hin] Hxy]]].
      * inversion Heq; subst. destruct Hxy; auto.
      * right. exists x, y; split; assumption.
Qed.

(* Pure-literal satisfaction: any acyclic binary set is constructively SAT. *)
Theorem big_acyclic_bins_satisfiable : forall B,
  big_acyclic_spec B ->
  exists rho, Forall (fun p => sat_bin rho (fst p) (snd p)) B.
Proof.
  intros B Hacyc.
  exists (fun v => var_has_sign_b B v true).
  rewrite Forall_forall.
  intros [a b] Hin. simpl. unfold sat_bin. left.
  destruct a as [va [|]]; unfold eval_lit; simpl.
  - apply var_has_sign_b_iff. exists (va, true), b. split; [exact Hin | left; reflexivity].
  - destruct (var_has_sign_b B va true) eqn:E; [| reflexivity].
    exfalso. apply (Hacyc va). split.
    + apply var_has_sign_b_iff; exact E.
    + exists (va, false), b. split; [exact Hin | left; reflexivity].
Qed.

(* 28b. Programmable Tier-0 Recipe Soundness (`normal::Op` AST) *)

Inductive NormRecipe : Type :=
| NR_Compact (resolve : bool)
| NR_Scc (publish_equiv : bool) (solve_2sat : bool)
| NR_Seq (a b : NormRecipe)
| NR_Guard (cond : bool) (yes : NormRecipe) (no : option NormRecipe)
| NR_Fixpoint (fuel : nat) (body : NormRecipe).

(* Any recipe interpreter whose atomic `compact` and `scc` primitives implement
   sound equisatisfiable rewrites (or terminal SAT/UNSAT) preserves global soundness. *)
Inductive NormExec
    (compact_step : bool -> list (list Lit) -> list (list Lit) -> (Env -> Env) -> Prop)
    (scc_step : bool -> bool -> list (list Lit) -> list (list Lit) -> (Env -> Env) -> Prop)
  : NormRecipe -> list (list Lit) -> list (list Lit) -> (Env -> Env) -> Prop :=
| NE_Compact : forall res F F' lift,
    compact_step res F F' lift ->
    NormExec compact_step scc_step (NR_Compact res) F F' lift
| NE_Scc : forall pe sv F F' lift,
    scc_step pe sv F F' lift ->
    NormExec compact_step scc_step (NR_Scc pe sv) F F' lift
| NE_Seq : forall a b F F1 F2 l1 l2,
    NormExec compact_step scc_step a F F1 l1 ->
    NormExec compact_step scc_step b F1 F2 l2 ->
    NormExec compact_step scc_step (NR_Seq a b) F F2 (fun r => l1 (l2 r))
| NE_GuardTrue : forall yes no F F' lift,
    NormExec compact_step scc_step yes F F' lift ->
    NormExec compact_step scc_step (NR_Guard true yes no) F F' lift
| NE_GuardFalseSome : forall yes no F F' lift,
    NormExec compact_step scc_step no F F' lift ->
    NormExec compact_step scc_step (NR_Guard false yes (Some no)) F F' lift
| NE_GuardFalseNone : forall yes F,
    NormExec compact_step scc_step (NR_Guard false yes None) F F (fun r => r)
| NE_FixZero : forall body F,
    NormExec compact_step scc_step (NR_Fixpoint 0 body) F F (fun r => r)
| NE_FixStep : forall k body F F1 F2 l1 l2,
    NormExec compact_step scc_step body F F1 l1 ->
    NormExec compact_step scc_step (NR_Fixpoint k body) F1 F2 l2 ->
    NormExec compact_step scc_step (NR_Fixpoint (S k) body) F F2 (fun r => l1 (l2 r)).

Lemma sound_rewrite_id : forall F, SoundRewrite F F (fun r => r).
Proof.
  intro F. split; [intros r H; exact H | intro H; exact H].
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

Theorem norm_recipe_sound : forall compact_step scc_step prog F F' lift,
  (forall res A B l, compact_step res A B l -> SoundRewrite A B l) ->
  (forall pe sv A B l, scc_step pe sv A B l -> SoundRewrite A B l) ->
  NormExec compact_step scc_step prog F F' lift ->
  SoundRewrite F F' lift.
Proof.
  intros compact_step scc_step prog F F' lift Hc Hs Hexec.
  induction Hexec.
  - exact (Hc _ _ _ _ H).
  - exact (Hs _ _ _ _ _ H).
  - exact (sound_rewrite_comp _ _ _ _ _ IHHexec1 IHHexec2).
  - exact IHHexec.
  - exact IHHexec.
  - exact (sound_rewrite_id F).
  - exact (sound_rewrite_id F).
  - exact (sound_rewrite_comp _ _ _ _ _ IHHexec1 IHHexec2).
Qed.

(* ========================================================================= *)
(* 29. Verified Symmetry Breaking (`src/pilot/symmetry.rs`):                 *)
(*     Orbit Lex-Leader Prefix Equisatisfiability & `mode=compact`           *)
(* ========================================================================= *)

(* 29a. Lexicographic preorder on Boolean vectors (`true > false`). *)

Fixpoint lex_cmp_bools (xs ys : list bool) : comparison :=
  match xs, ys with
  | [], [] => Eq
  | x :: xs', y :: ys' =>
      match x, y with
      | true, false => Gt
      | false, true => Lt
      | _, _ => lex_cmp_bools xs' ys'
      end
  | _, _ => Eq
  end.

Definition lex_ge_bools (xs ys : list bool) : Prop :=
  lex_cmp_bools xs ys <> Lt.

Lemma lex_cmp_refl : forall xs, lex_cmp_bools xs xs = Eq.
Proof.
  induction xs as [| [|] xs IH]; simpl; auto.
Qed.

Lemma lex_ge_refl : forall xs, lex_ge_bools xs xs.
Proof.
  intro xs. unfold lex_ge_bools. rewrite lex_cmp_refl. discriminate.
Qed.

Lemma lex_cmp_antisym : forall xs ys,
  length xs = length ys ->
  lex_cmp_bools xs ys = Lt -> lex_cmp_bools ys xs = Gt.
Proof.
  induction xs as [| x xs IH]; intros [| y ys] Hlen Hlt; simpl in *; try discriminate.
  destruct x, y; simpl in *; try discriminate; try reflexivity; apply IH; auto.
Qed.

Lemma lex_ge_total : forall xs ys,
  length xs = length ys ->
  lex_ge_bools xs ys \/ lex_ge_bools ys xs.
Proof.
  intros xs ys Hlen. unfold lex_ge_bools.
  destruct (lex_cmp_bools xs ys) eqn:E.
  - left; discriminate.
  - right. rewrite (lex_cmp_antisym xs ys Hlen E). discriminate.
  - left; discriminate.
Qed.

Lemma lex_ge_trans : forall xs ys zs,
  length xs = length ys ->
  length ys = length zs ->
  lex_ge_bools xs ys ->
  lex_ge_bools ys zs ->
  lex_ge_bools xs zs.
Proof.
  induction xs as [| x xs IH];
    intros [| y ys] [| z zs] H1 H2 Hxy Hyz;
    unfold lex_ge_bools in *; simpl in *; try discriminate; try lia.
  destruct x, y, z; simpl in *;
    try discriminate; try contradiction;
    apply (IH ys zs); auto.
Qed.

(* Permutation action on formulas and environments. *)

Definition perm_lit (sigma : Var -> Var) (l : Lit) : Lit :=
  (sigma (fst l), snd l).

Definition perm_clause (sigma : Var -> Var) (c : list Lit) : list Lit :=
  map (perm_lit sigma) c.

Definition perm_cnf (sigma : Var -> Var) (F : list (list Lit)) : list (list Lit) :=
  map (perm_clause sigma) F.

Lemma eval_lit_perm : forall rho sigma l,
  eval_lit rho (perm_lit sigma l) = eval_lit (fun v => rho (sigma v)) l.
Proof.
  intros rho sigma [v [|]]; reflexivity.
Qed.

Lemma sat_clause_perm : forall rho sigma c,
  sat_clause rho (perm_clause sigma c) <-> sat_clause (fun v => rho (sigma v)) c.
Proof.
  intros rho sigma c. unfold sat_clause, perm_clause.
  rewrite !Exists_exists. split.
  - intros [l' [Hin Hev]].
    apply in_map_iff in Hin as [l [Heql Hinl]].
    subst l'. rewrite eval_lit_perm in Hev.
    exists l. split; assumption.
  - intros [l [Hinl Hev]].
    exists (perm_lit sigma l). split.
    + apply in_map. exact Hinl.
    + rewrite eval_lit_perm. exact Hev.
Qed.

Theorem sat_cnf_perm : forall rho sigma F,
  sat_cnf rho (perm_cnf sigma F) <-> sat_cnf (fun v => rho (sigma v)) F.
Proof.
  intros rho sigma F. unfold sat_cnf, perm_cnf.
  rewrite !Forall_forall. split.
  - intros H c Hin.
    apply sat_clause_perm. apply H. apply in_map. exact Hin.
  - intros H c' Hin'.
    apply in_map_iff in Hin' as [c [Heqc Hinc]].
    subst c'. apply sat_clause_perm. apply H. exact Hinc.
Qed.

(* Syntactic symmetry (clause-set preservation) implies semantic symmetry. *)
Definition is_symmetry (sigma : Var -> Var) (F : list (list Lit)) : Prop :=
  forall rho, sat_cnf rho F -> sat_cnf (fun v => rho (sigma v)) F.

Theorem syntactic_symmetry_implies_semantic : forall sigma F,
  (forall c, In c F -> exists c', In c' F /\
      forall rho, sat_clause rho c' <-> sat_clause rho (perm_clause sigma c)) ->
  is_symmetry sigma F.
Proof.
  intros sigma F Hsyn rho Hsat.
  apply sat_cnf_perm. unfold sat_cnf in *.
  rewrite Forall_forall in *.
  intros c' Hin'. apply in_map_iff in Hin' as [c [Heq Hinc]].
  subst c'.
  destruct (Hsyn c Hinc) as [c0 [Hinc0 Heqv]].
  apply Heqv. exact (Hsat c0 Hinc0).
Qed.

Fixpoint iter_perm (sigma : Var -> Var) (k : nat) (v : Var) : Var :=
  match k with
  | 0 => v
  | S k' => sigma (iter_perm sigma k' v)
  end.

Lemma iter_perm_step_inner : forall sigma k v,
  iter_perm sigma (S k) v = iter_perm sigma k (sigma v).
Proof.
  intros sigma k. induction k as [| k IH]; intro v; simpl.
  - reflexivity.
  - f_equal. exact (IH v).
Qed.

Definition orbit_env (rho : Env) (sigma : Var -> Var) (k : nat) : Env :=
  fun v => rho (iter_perm sigma k v).

Lemma orbit_env_sat : forall rho sigma F k,
  is_symmetry sigma F ->
  sat_cnf rho F ->
  sat_cnf (orbit_env rho sigma k) F.
Proof.
  intros rho sigma F k Hsym Hsat.
  induction k as [| k IH].
  - exact Hsat.
  - assert (Heq : forall v, orbit_env rho sigma (S k) v = orbit_env rho sigma k (sigma v)).
    { intro v. unfold orbit_env. f_equal. apply iter_perm_step_inner. }
    pose proof (Hsym (orbit_env rho sigma k) IH) as Hnext.
    unfold sat_cnf in *. rewrite Forall_forall in *.
    intros c Hinc.
    pose proof (Hnext c Hinc) as Hc.
    unfold sat_clause in *.
    apply Exists_exists in Hc as [l [Hinl Hevl]].
    apply Exists_exists. exists l. split; [exact Hinl |].
    destruct l as [vl [|]]; unfold eval_lit in *; simpl in *;
      rewrite Heq; exact Hevl.
Qed.

(* Constructive maximum over a finite orbit prefix `0..n`. *)
Lemma orbit_has_lex_max : forall rho sigma xs n,
  exists k, k <= n /\
    forall j, j <= n ->
      lex_ge_bools (map (orbit_env rho sigma k) xs) (map (orbit_env rho sigma j) xs).
Proof.
  intros rho sigma xs n. induction n as [| n IH].
  - exists 0. split; [lia | intros j Hj; assert (j = 0) by lia; subst; apply lex_ge_refl].
  - destruct IH as [k [Hk Hmax]].
    destruct (lex_ge_total (map (orbit_env rho sigma k) xs)
                           (map (orbit_env rho sigma (S n)) xs)) as [Hke | Hne].
    + rewrite !map_length. reflexivity.
    + exists k. split; [lia |].
      intros j Hj. destruct (Nat.eq_dec j (S n)) as [-> | Hneq]; [exact Hke |].
      apply Hmax. lia.
    + exists (S n). split; [lia |].
      intros j Hj. destruct (Nat.eq_dec j (S n)) as [-> | Hneq]; [apply lex_ge_refl |].
      apply lex_ge_trans with (ys := map (orbit_env rho sigma k) xs);
        try (rewrite !map_length; reflexivity).
      * exact Hne.
      * apply Hmax. lia.
Qed.

(* Theorem 29a: Orbit Lex-Leader Equisatisfiability for ANY variable list `xs`
   (including arbitrary prefix truncation `prefix=K`, `blocks=COUNTxSTRIDE`, `skip=K`). *)
Theorem sym_break_lex_prefix_equisat : forall sigma F m xs,
  m >= 1 ->
  (forall v, iter_perm sigma m v = v) ->
  is_symmetry sigma F ->
  (exists rho, sat_cnf rho F) <->
  (exists rho, sat_cnf rho F /\ lex_ge_bools (map rho xs) (map rho (map sigma xs))).
Proof.
  intros sigma F m xs Hm Hper Hsym. split.
  - intros [rho Hsat].
    destruct (orbit_has_lex_max rho sigma xs (m - 1)) as [k [Hk Hmax]].
    exists (orbit_env rho sigma k). split.
    + exact (orbit_env_sat rho sigma F k Hsym Hsat).
    + set (k_next := if Nat.eqb (S k) m then 0 else S k).
      assert (Hkn_le : k_next <= m - 1).
      { unfold k_next. destruct (Nat.eqb (S k) m) eqn:E.
        - lia.
        - apply Nat.eqb_neq in E. lia. }
      pose proof (Hmax k_next Hkn_le) as Hge.
      assert (Hmap_eq : map (orbit_env rho sigma k_next) xs =
                        map (orbit_env rho sigma k) (map sigma xs)).
      { rewrite map_map. apply map_ext. intro v.
        unfold orbit_env, k_next.
        destruct (Nat.eqb (S k) m) eqn:E.
        - apply Nat.eqb_eq in E.
          rewrite <- iter_perm_step_inner, E, Hper. reflexivity.
        - rewrite iter_perm_step_inner. reflexivity. }
      rewrite Hmap_eq in Hge. exact Hge.
  - intros [rho [Hsat _]]. exists rho. exact Hsat.
Qed.

(* 29b. `sym-break mode=compact`: helper-free quadratic encoding equivalence
   under explicit pairwise binary exclusions `(-x_i \/ -y_i)`. *)

Fixpoint compact_lex_clauses_aux (prefix_x : list Var) (pairs : list (Var * Var))
  : list (list Lit) :=
  match pairs with
  | [] => []
  | (x, y) :: rest =>
      (map (fun u => (u, true)) prefix_x ++ [(y, false)])
        :: compact_lex_clauses_aux (prefix_x ++ [x]) rest
  end.

Definition compact_lex_clauses (pairs : list (Var * Var)) : list (list Lit) :=
  compact_lex_clauses_aux [] pairs.

Lemma sat_clause_app_iff : forall rho c1 c2,
  sat_clause rho (c1 ++ c2) <-> sat_clause rho c1 \/ sat_clause rho c2.
Proof.
  intros rho c1 c2. unfold sat_clause. apply Exists_app.
Qed.

Lemma sat_prefix_of_exists_true : forall rho prefix_x,
  Exists (fun u => rho u = true) prefix_x ->
  sat_clause rho (map (fun u => (u, true)) prefix_x).
Proof.
  intros rho prefix_x Hex. unfold sat_clause.
  apply Exists_exists in Hex as [u [Hin Hu]].
  apply Exists_exists. exists (u, true). split; [apply (in_map (fun w => (w, true))); exact Hin | exact Hu].
Qed.

Lemma sat_prefix_false_of_forall_false : forall rho prefix_x,
  Forall (fun u => rho u = false) prefix_x ->
  ~ sat_clause rho (map (fun u => (u, true)) prefix_x).
Proof.
  intros rho prefix_x Hall Hsat.
  unfold sat_clause in Hsat. apply Exists_exists in Hsat as [l [Hin Hl]].
  apply in_map_iff in Hin as [u [Heq Hinu]]. subst l.
  rewrite Forall_forall in Hall. pose proof (Hall u Hinu) as Hu.
  unfold eval_lit in Hl. simpl in Hl. congruence.
Qed.

Lemma compact_lex_all_sat_when_prefix_true : forall rho pairs prefix_x,
  Exists (fun u => rho u = true) prefix_x ->
  sat_cnf rho (compact_lex_clauses_aux prefix_x pairs).
Proof.
  intros rho pairs. induction pairs as [| [x y] rest IH]; intros prefix_x Hpre; simpl.
  - constructor.
  - constructor.
    + apply sat_clause_app_iff. left.
      exact (sat_prefix_of_exists_true rho prefix_x Hpre).
    + apply IH. apply Exists_app. left. exact Hpre.
Qed.

Lemma compact_lex_aux_iff : forall rho pairs prefix_x,
  Forall (fun p => ~ (rho (fst p) = true /\ rho (snd p) = true)) pairs ->
  Forall (fun u => rho u = false) prefix_x ->
  sat_cnf rho (compact_lex_clauses_aux prefix_x pairs) <->
  lex_ge_bools (map (fun p => rho (fst p)) pairs) (map (fun p => rho (snd p)) pairs).
Proof.
  intros rho pairs. induction pairs as [| [x y] rest IH]; intros prefix_x Hexc Hpre; simpl.
  - split; intro H; [apply lex_ge_refl | constructor].
  - inversion Hexc as [| ? ? Hxy Hrest]; subst. simpl in Hxy.
    unfold lex_ge_bools. simpl.
    destruct (rho x) eqn:Hx; destruct (rho y) eqn:Hy.
    + exfalso. exact (Hxy (conj eq_refl eq_refl)).
    + split; intro H.
      * discriminate.
      * constructor.
        -- apply sat_clause_app_iff. right. unfold sat_clause.
           apply Exists_cons_hd. unfold eval_lit. simpl. rewrite Hy. reflexivity.
        -- apply compact_lex_all_sat_when_prefix_true.
           apply Exists_app. right. apply Exists_cons_hd. exact Hx.
    + split; intro H.
      * inversion H as [| ? ? Hhd _]; subst.
        apply sat_clause_app_iff in Hhd as [Hpre_sat | Hy_sat].
        -- exfalso. exact (sat_prefix_false_of_forall_false rho prefix_x Hpre Hpre_sat).
        -- unfold sat_clause in Hy_sat. inversion Hy_sat as [? ? Hlit | ? ? Hnil]; subst.
           ++ unfold eval_lit in Hlit. simpl in Hlit. rewrite Hy in Hlit. discriminate.
           ++ inversion Hnil.
      * exfalso. exact (H eq_refl).
    + assert (Hpre' : Forall (fun u => rho u = false) (prefix_x ++ [x])).
      { apply Forall_app. split; [exact Hpre | constructor; [exact Hx | constructor]]. }
      split; intro H.
      * inversion H as [| ? ? _ Htl]; subst.
        apply (proj1 (IH (prefix_x ++ [x]) Hrest Hpre')). exact Htl.
      * constructor.
        -- apply sat_clause_app_iff. right. unfold sat_clause.
           apply Exists_cons_hd. unfold eval_lit. simpl. rewrite Hy. reflexivity.
        -- apply (proj2 (IH (prefix_x ++ [x]) Hrest Hpre')). exact H.
Qed.

Theorem compact_lex_iff_lex_ge : forall rho pairs,
  Forall (fun p => sat_bin rho (fst p, false) (snd p, false)) pairs ->
  sat_cnf rho (compact_lex_clauses pairs) <->
  lex_ge_bools (map (fun p => rho (fst p)) pairs) (map (fun p => rho (snd p)) pairs).
Proof.
  intros rho pairs Hbins.
  apply compact_lex_aux_iff; [| constructor].
  eapply Forall_impl; [| exact Hbins].
  intros [x y] Hbin [Hx Hy]. simpl in *.
  destruct Hbin as [Hnx | Hny]; unfold eval_lit in *; simpl in *;
    [rewrite Hx in Hnx | rewrite Hy in Hny]; discriminate.
Qed.

(* ========================================================================= *)
(* 30. Machine-Independent Work Accounting (`work-v12`, `src/work.rs`,       *)
(*     `src/pilot/flight.rs::Profile::bill`): Streaming-Carry Conservation   *)
(* ========================================================================= *)

Record WorkVec := mkWork {
  w_lit_r   : nat;
  w_lit_w   : nat;
  w_bin_e   : nat;
  w_watch_v : nat;
  w_cl_s    : nat;
  w_cl_j    : nat;
  w_map_p   : nat;
  w_scc_v   : nat;
  w_scc_e   : nat;
  w_t_push  : nat;
  w_t_pop   : nat;
  w_wops    : nat;
  w_bytes   : nat;
}.

Definition work_zero : WorkVec := mkWork 0 0 0 0 0 0 0 0 0 0 0 0 0.

Definition work_add (a b : WorkVec) : WorkVec :=
  mkWork (w_lit_r a + w_lit_r b)
         (w_lit_w a + w_lit_w b)
         (w_bin_e a + w_bin_e b)
         (w_watch_v a + w_watch_v b)
         (w_cl_s a + w_cl_s b)
         (w_cl_j a + w_cl_j b)
         (w_map_p a + w_map_p b)
         (w_scc_v a + w_scc_v b)
         (w_scc_e a + w_scc_e b)
         (w_t_push a + w_t_push b)
         (w_t_pop a + w_t_pop b)
         (w_wops a + w_wops b)
         (w_bytes a + w_bytes b).

Definition non_byte_mem_cost (w : WorkVec) : nat :=
  2 * w_cl_s w + 8 * w_cl_j w + 4 * w_map_p w + 4 * w_watch_v w + w_lit_r w + 2 * w_lit_w w + w_bin_e w
  + 2 * w_scc_v w + 2 * w_scc_e w + w_t_push w + w_t_pop w + w_wops w.

Definition mem_cost (w : WorkVec) : nat :=
  non_byte_mem_cost w + w_bytes w / 64.

Definition bill_step (carry : nat) (w : WorkVec) : nat * nat :=
  let total_bytes := carry + w_bytes w in
  (non_byte_mem_cost w + total_bytes / 64, total_bytes mod 64).

Fixpoint bill_trace (carry : nat) (ws : list WorkVec) : nat * nat :=
  match ws with
  | [] => (0, carry)
  | w :: rest =>
      let '(c1, carry1) := bill_step carry w in
      let '(c2, carry2) := bill_trace carry1 rest in
      (c1 + c2, carry2)
  end.

Fixpoint work_sum (ws : list WorkVec) : WorkVec :=
  match ws with
  | [] => work_zero
  | w :: rest => work_add w (work_sum rest)
  end.

Lemma div_mod_64_chain : forall a b,
  a / 64 + (a mod 64 + b) / 64 = (a + b) / 64 /\
  (a mod 64 + b) mod 64 = (a + b) mod 64.
Proof.
  intros a b.
  pose proof (Nat.div_mod a 64 ltac:(lia)) as Hdm.
  assert (Hsum : a + b = (a mod 64 + b) + (a / 64) * 64) by lia.
  split.
  - rewrite Hsum, Nat.div_add; lia.
  - rewrite Hsum, Nat.Div0.mod_add; reflexivity.
Qed.

Lemma bill_trace_exact : forall ws carry,
  carry < 64 ->
  fst (bill_trace carry ws) =
    non_byte_mem_cost (work_sum ws) + (carry + w_bytes (work_sum ws)) / 64 /\
  snd (bill_trace carry ws) =
    (carry + w_bytes (work_sum ws)) mod 64.
Proof.
  induction ws as [| w rest IH]; intros carry Hc.
  - cbn [bill_trace work_sum fst snd].
    change (non_byte_mem_cost work_zero) with 0.
    change (w_bytes work_zero) with 0.
    rewrite Nat.add_0_r. split.
    + rewrite Nat.div_small by lia. lia.
    + rewrite Nat.mod_small by lia. reflexivity.
  - cbn [bill_trace work_sum]. unfold bill_step.
    assert (Hmod : (carry + w_bytes w) mod 64 < 64) by (apply Nat.mod_upper_bound; lia).
    destruct (bill_trace ((carry + w_bytes w) mod 64) rest) as [c2 carry2] eqn:Etr.
    destruct (IH ((carry + w_bytes w) mod 64) Hmod) as [IH1 IH2].
    rewrite Etr in IH1, IH2. cbn [fst snd] in *.
    destruct (div_mod_64_chain (carry + w_bytes w) (w_bytes (work_sum rest))) as [Hd Hm].
    unfold non_byte_mem_cost, work_add in *. cbn [w_lit_r w_lit_w w_bin_e w_watch_v w_cl_s w_cl_j w_map_p w_scc_v w_scc_e w_t_push w_t_pop w_wops w_bytes] in *.
    split.
    + rewrite IH1. rewrite <- Nat.add_assoc in Hd. lia.
    + rewrite IH2, Hm, Nat.add_assoc. reflexivity.
Qed.

(* Theorem 30a (`audit-work` `policy_delta == 0` conservation law):
   Streaming `bytes_copied % 64` across any sequence of operations produces the
   exact same `MemCost` total as aggregating the raw `Work` vector once. *)
Theorem streaming_carry_conservation : forall ws,
  fst (bill_trace 0 ws) = mem_cost (work_sum ws).
Proof.
  intro ws.
  destruct (bill_trace_exact ws 0 ltac:(lia)) as [H1 _].
  unfold mem_cost. simpl in H1. exact H1.
Qed.

(* Theorem 30b (Checkpoint/Resume billing invariance):
   Splitting a trace at any checkpoint boundary and resuming with the saved
   `carry` produces the exact same total ticks and final carry as an uninterrupted run. *)
Theorem streaming_carry_checkpoint_invariant : forall ws1 ws2 carry,
  let '(t1, c1) := bill_trace carry ws1 in
  let '(t2, c2) := bill_trace c1 ws2 in
  bill_trace carry (ws1 ++ ws2) = (t1 + t2, c2).
Proof.
  induction ws1 as [| w ws1 IH]; intros ws2 carry; cbn [app bill_trace].
  - destruct (bill_trace carry ws2) as [t2 c2]. reflexivity.
  - unfold bill_step.
    specialize (IH ws2 ((carry + w_bytes w) mod 64)).
    destruct (bill_trace ((carry + w_bytes w) mod 64) ws1) as [t1 c1].
    destruct (bill_trace c1 ws2) as [t2 c2].
    rewrite IH. f_equal. lia.
Qed.

(* 30c. work-v12. A logical transition emits one WorkVec. Attribution
   (solver, selector, hook) does not change the shared byte stream.
   These results concern the semantics. Rust event coverage is tested separately. *)
Definition commit_cost {A : Type} (budget : nat) (ws : list WorkVec)
  (outcome : A) : option A :=
  if Nat.leb (fst (bill_trace 0 ws)) budget then Some outcome else None.

Theorem committed_within_budget : forall (A : Type) b ws (a : A),
  commit_cost b ws a = Some a <-> mem_cost (work_sum ws) <= b.
Proof.
  intros A b ws a. unfold commit_cost. rewrite streaming_carry_conservation.
  destruct (Nat.leb_spec0 (mem_cost (work_sum ws)) b).
  - split; auto.
  - split; [discriminate | contradiction].
Qed.

Theorem resume_commit : forall (A : Type) b xs ys (a : A),
  let '(prefix, carry) := bill_trace 0 xs in
  let '(suffix, _) := bill_trace carry ys in
  commit_cost b (xs ++ ys) a =
    if Nat.leb (prefix + suffix) b then Some a else None.
Proof.
  intros A b xs ys a. unfold commit_cost.
  pose proof (streaming_carry_checkpoint_invariant xs ys 0) as H.
  destruct (bill_trace 0 xs) as [x c].
  destruct (bill_trace c ys) as [y d]. rewrite H. reflexivity.
Qed.

(* work-v11-a. A resumed command retains a prefix and discards the
   interrupted suffix. Only the retained carry enters the logical bill.
   Replay is the discarded incremental cost under its original carry. *)
Theorem replay_conservation : forall xs abandoned resumed prior,
  let '(prefix, carry) := bill_trace 0 xs in
  let '(lost, _) := bill_trace carry abandoned in
  let '(fresh, _) := bill_trace carry resumed in
  prior + mem_cost (work_sum (xs ++ abandoned)) + fresh =
  prior + lost + mem_cost (work_sum (xs ++ resumed)).
Proof.
  intros xs abandoned resumed prior.
  pose proof (streaming_carry_checkpoint_invariant xs abandoned 0) as H.
  pose proof (streaming_carry_checkpoint_invariant xs resumed 0) as G.
  rewrite <- (streaming_carry_conservation (xs ++ abandoned)).
  rewrite <- (streaming_carry_conservation (xs ++ resumed)).
  destruct (bill_trace 0 xs) as [p c].
  destruct (bill_trace c abandoned) as [a d].
  destruct (bill_trace c resumed) as [b e].
  rewrite H, G. simpl. lia.
Qed.

(* Cost-independent semantics only. Budget-sensitive policies can choose
   different actions under different models. *)
Section MeterTransparency.
  Context {S Op : Type} (step : S -> Op -> S) (charge : S -> Op -> WorkVec).
  Fixpoint metered_run (state : S) (ops : list Op) : S * list WorkVec :=
    match ops with
    | [] => (state, [])
    | op :: rest =>
      let '(last, trace) := metered_run (step state op) rest in
      (last, charge state op :: trace)
    end.
  Theorem erase_meter : forall ops state,
    fst (metered_run state ops) = fold_left step ops state.
  Proof.
    induction ops as [|op rest IH]; intro state; simpl.
    - reflexivity.
    - rewrite <- IH. destruct (metered_run (step state op) rest). reflexivity.
  Qed.
End MeterTransparency.


(* ========================================================================= *)
(* 31. Conflict-Driven Learning & Trail-Clause Soundness Over Stateless RFS  *)
(*     (`v39` Pilot `path_lit` / `last_child_lit` / `table.*` hooks)         *)
(* ========================================================================= *)

(* Decision trail `trail` satisfied by an assignment `rho`. *)
Definition sat_trail (rho : Env) (trail : list Lit) : Prop :=
  Forall (fun l => eval_lit rho l = true) trail.

Lemma sat_trail_iff_unit_clauses : forall rho trail,
  sat_trail rho trail <-> sat_cnf rho (map (fun l => [l]) trail).
Proof.
  intros rho trail.
  unfold sat_trail, sat_cnf.
  induction trail as [| l rest IH]; simpl; split; intro H.
  - constructor.
  - constructor.
  - inversion H as [| ? ? Hl Hrest]; subst.
    constructor.
    + unfold sat_clause. apply Exists_cons_hd. exact Hl.
    + apply (proj1 IH Hrest).
  - inversion H as [| ? ? Hcl Hrest]; subst.
    constructor.
    + unfold sat_clause in Hcl.
      inversion Hcl as [? ? Hl | ? ? Hnil]; subst; [exact Hl | inversion Hnil].
    + apply (proj2 IH Hrest).
Qed.

Lemma not_sat_trail_implies_sat_neg_clause : forall rho trail,
  ~ sat_trail rho trail ->
  sat_clause rho (map neg_lit trail).
Proof.
  intros rho trail.
  induction trail as [| l rest IH]; intro Hnot.
  - exfalso. apply Hnot. constructor.
  - simpl. destruct (eval_lit rho l) eqn:El.
    + unfold sat_clause. apply Exists_cons_tl.
      apply IH. intro Hrest. apply Hnot. constructor; [exact El | exact Hrest].
    + unfold sat_clause. apply Exists_cons_hd.
      rewrite eval_neg_lit, El. reflexivity.
Qed.

(* 31a. Trail-Conflict Clause Entailment Theorem:
   Whenever a decision trail `trail` (exposed in Pilot via `path_lit(0..d-1)` and
   `last_child_lit`) refutes `F`, every model of `F` satisfies the learned
   conflict clause `map neg_lit trail`. *)
Theorem trail_conflict_clause_entailed : forall F trail,
  (forall rho, ~ sat_cnf rho (map (fun l => [l]) trail ++ F)) ->
  forall rho, sat_cnf rho F -> sat_clause rho (map neg_lit trail).
Proof.
  intros F trail Hunsat rho HF.
  apply not_sat_trail_implies_sat_neg_clause.
  intro Htr.
  apply (Hunsat rho).
  unfold sat_cnf. apply Forall_app.
  split; [apply (proj1 (sat_trail_iff_unit_clauses rho trail) Htr) | exact HF].
Qed.

(* 31b. Learned Trail-Conflict Clause Equisatisfiability & Model Equivalence:
   Conjoining any trail-derived conflict clause `map neg_lit trail` to `F`
   preserves the exact set of satisfying assignments of `F`. *)
Theorem trail_learned_clause_equisat : forall F trail,
  (forall rho, ~ sat_cnf rho (map (fun l => [l]) trail ++ F)) ->
  (forall rho, sat_cnf rho (map neg_lit trail :: F) <-> sat_cnf rho F) /\
  ((exists rho, sat_cnf rho (map neg_lit trail :: F)) <-> (exists rho, sat_cnf rho F)).
Proof.
  intros F trail Hunsat.
  assert (Hiff : forall rho, sat_cnf rho (map neg_lit trail :: F) <-> sat_cnf rho F).
  { intro rho. split; intro H.
    - inversion H as [| ? ? _ HF]; subst. exact HF.
    - constructor; [exact (trail_conflict_clause_entailed F trail Hunsat rho H) | exact H]. }
  split; [exact Hiff |].
  split; intros [rho H]; exists rho; [apply (proj1 (Hiff rho)) | apply (proj2 (Hiff rho))]; exact H.
Qed.

(* 31c. Sibling-Unit Implication Corollary for `after` Hooks:
   When child branch `l_last` (`last_child_lit`) conflicts under parent path
   `prefix` (`path_lit(0..path_depth-1)`), any model of `F` extending `prefix`
   must satisfy `neg_lit l_last`. *)
Theorem trail_conflict_forces_sibling_unit : forall F prefix l_last,
  (forall rho, ~ sat_cnf rho (map (fun l => [l]) (prefix ++ [l_last]) ++ F)) ->
  forall rho, sat_cnf rho F -> sat_trail rho prefix ->
  eval_lit rho (neg_lit l_last) = true.
Proof.
  intros F prefix l_last Hunsat rho HF Hpre.
  rewrite eval_neg_lit.
  destruct (eval_lit rho l_last) eqn:El; [| reflexivity].
  exfalso. apply (Hunsat rho).
  unfold sat_cnf. apply Forall_app. split; [| exact HF].
  apply (proj1 (sat_trail_iff_unit_clauses rho (prefix ++ [l_last]))).
  unfold sat_trail. apply Forall_app. split; [exact Hpre | constructor; [exact El | constructor]].
Qed.

(* 31d. Conflict-Driven Refutation Tree Soundness Over Stateless Kernel:
   A stateful Pilot strategy (VSIDS, phase-saving, Belief Propagation, UCB1)
   may pick arbitrary branching literals `l` and interleave kernel-certified
   learned conflict clauses `C` derived from trail refutations. Whenever the
   resulting search tree closes every branch, the formula `F` under `trail`
   is deterministically UNSAT. *)
Inductive CDRefutes : list (list Lit) -> list Lit -> Prop :=
| CD_Leaf : forall F trail,
    (forall rho, ~ sat_cnf rho (map (fun l => [l]) trail ++ F)) ->
    CDRefutes F trail
| CD_Split : forall F trail l,
    CDRefutes F (l :: trail) ->
    CDRefutes F (neg_lit l :: trail) ->
    CDRefutes F trail
| CD_Learn : forall F trail conflict_trail,
    CDRefutes F conflict_trail ->
    CDRefutes (map neg_lit conflict_trail :: F) trail ->
    CDRefutes F trail.

Theorem conflict_driven_refutation_sound : forall F trail,
  CDRefutes F trail ->
  forall rho, sat_cnf rho F -> ~ sat_trail rho trail.
Proof.
  intros F trail Href.
  induction Href as [F trail Hunsat | F trail l H1 IH1 H2 IH2 | F trail ctrail Hc IHc Hnext IHnext];
    intros rho HF Htr.
  - apply (Hunsat rho).
    unfold sat_cnf. apply Forall_app.
    split; [apply (proj1 (sat_trail_iff_unit_clauses rho trail) Htr) | exact HF].
  - destruct (eval_lit rho l) eqn:El.
    + apply (IH1 rho HF). constructor; [exact El | exact Htr].
    + apply (IH2 rho HF). constructor; [rewrite eval_neg_lit, El; reflexivity | exact Htr].
  - assert (Hcl : sat_clause rho (map neg_lit ctrail)).
    { apply not_sat_trail_implies_sat_neg_clause. exact (IHc rho HF). }
    apply (IHnext rho); [constructor; [exact Hcl | exact HF] | exact Htr].
Qed.

Theorem conflict_driven_root_unsat_sound : forall F,
  CDRefutes F [] ->
  forall rho, ~ sat_cnf rho F.
Proof.
  intros F Href rho HF.
  apply (conflict_driven_refutation_sound F [] Href rho HF).
  constructor.
Qed.

(* ========================================================================= *)
(* 32. `v40` Pilot Expressiveness Primitives (`factor`, `cubesplit`,         *)
(*     read-only `probe { ... }`, `try-model`, and `restart`)                *)
(* ========================================================================= *)

(* Variable-support predicate for connected-component factoring (`factor`). *)
Definition cnf_vars_in (P : Var -> bool) (F : list (list Lit)) : Prop :=
  Forall (fun C => Forall (fun l => P (fst l) = true) C) F.

Lemma eval_lit_agree : forall rho1 rho2 (l : Lit),
  rho1 (fst l) = rho2 (fst l) ->
  eval_lit rho1 l = eval_lit rho2 l.
Proof.
  intros rho1 rho2 [v s] Heq.
  unfold eval_lit. simpl in *. rewrite Heq. reflexivity.
Qed.

Lemma sat_clause_agree_on : forall C rho1 rho2 P,
  Forall (fun l => P (fst l) = true) C ->
  (forall v, P v = true -> rho1 v = rho2 v) ->
  sat_clause rho1 C <-> sat_clause rho2 C.
Proof.
  intros C rho1 rho2 P Hsupp Hagree.
  unfold sat_clause. rewrite Forall_forall in Hsupp.
  split; intro H; apply Exists_exists in H as [l [Hin Hl]];
    apply Exists_exists; exists l; split; try exact Hin.
  - rewrite <- (eval_lit_agree rho1 rho2 l (Hagree (fst l) (Hsupp l Hin))). exact Hl.
  - rewrite (eval_lit_agree rho1 rho2 l (Hagree (fst l) (Hsupp l Hin))). exact Hl.
Qed.

Lemma sat_cnf_agree_on : forall F rho1 rho2 P,
  cnf_vars_in P F ->
  (forall v, P v = true -> rho1 v = rho2 v) ->
  sat_cnf rho1 F <-> sat_cnf rho2 F.
Proof.
  intros F rho1 rho2 P Hsupp Hagree.
  unfold sat_cnf, cnf_vars_in in *.
  rewrite !Forall_forall in *.
  split; intros H C Hin;
    [apply (proj1 (sat_clause_agree_on C rho1 rho2 P (Hsupp C Hin) Hagree))
    | apply (proj2 (sat_clause_agree_on C rho1 rho2 P (Hsupp C Hin) Hagree))];
    exact (H C Hin).
Qed.

(* 32a. Disjoint AND-Component Factoring (`factor recurse NAME`):
   If `F1` and `F2` have disjoint variable supports (`P1`, `P2`), then `F1 ++ F2`
   is satisfiable iff both `F1` and `F2` are independently satisfiable, and the
   disjoint witness merge `fun v => if P1 v then rho1 v else rho2 v` satisfies
   `F1 ++ F2` directly in original variable coordinates. *)
Theorem factor_components_sat_iff : forall F1 F2 P1 P2,
  cnf_vars_in P1 F1 ->
  cnf_vars_in P2 F2 ->
  (forall v, ~ (P1 v = true /\ P2 v = true)) ->
  (exists rho, sat_cnf rho (F1 ++ F2)) <->
  ((exists rho1, sat_cnf rho1 F1) /\ (exists rho2, sat_cnf rho2 F2)).
Proof.
  intros F1 F2 P1 P2 Hs1 Hs2 Hdisj. split.
  - intros [rho Hall].
    unfold sat_cnf in Hall. apply Forall_app in Hall as [H1 H2].
    split; [exists rho; exact H1 | exists rho; exact H2].
  - intros [[rho1 H1] [rho2 H2]].
    set (rho := fun v => if P1 v then rho1 v else rho2 v).
    exists rho.
    unfold sat_cnf. apply Forall_app. split.
    + assert (Ha1 : forall v, P1 v = true -> rho1 v = rho v).
      { intros v Hv. unfold rho. rewrite Hv. reflexivity. }
      exact (proj1 (sat_cnf_agree_on F1 rho1 rho P1 Hs1 Ha1) H1).
    + assert (Ha2 : forall v, P2 v = true -> rho2 v = rho v).
      { intros v Hv. unfold rho.
        destruct (P1 v) eqn:Ep1; [exfalso; exact (Hdisj v (conj Ep1 Hv)) | reflexivity]. }
      exact (proj1 (sat_cnf_agree_on F2 rho2 rho P2 Hs2 Ha2) H2).
Qed.

(* 32b. General n-Component UNSAT Short-Circuit Soundness (`factor`):
   If any component `Fi` in a factored decomposition `comps` is UNSAT, then
   `concat comps` is immediately UNSAT without exploring remaining components. *)
Lemma sat_cnf_concat_in : forall rho comps Fi,
  sat_cnf rho (concat comps) ->
  In Fi comps ->
  sat_cnf rho Fi.
Proof.
  intros rho comps Fi.
  induction comps as [| G rest IH]; simpl; intros Hall Hin.
  - contradiction.
  - unfold sat_cnf in Hall. apply Forall_app in Hall as [HG Hrest].
    destruct Hin as [Heq | Hin].
    + subst G. exact HG.
    + exact (IH Hrest Hin).
Qed.

Theorem factor_components_unsat_shortcircuit : forall comps Fi,
  In Fi comps ->
  (forall rho, ~ sat_cnf rho Fi) ->
  forall rho, ~ sat_cnf rho (concat comps).
Proof.
  intros comps Fi Hin Hunsat rho Hall.
  exact (Hunsat rho (sat_cnf_concat_in rho comps Fi Hall Hin)).
Qed.

(* 32c. Multi-Literal Cube Partition Soundness (`cubesplit`):
   Whenever `F |= K_1 \/ ... \/ K_d`, partitioning search into the `d` restricted
   subproblems `F /\ K_i` preserves satisfiability bidirectionally. *)
Theorem cubesplit_cover_sound : forall F (cubes : list (list Lit)),
  (forall rho, sat_cnf rho F -> Exists (sat_cube rho) cubes) ->
  (exists rho, sat_cnf rho F) <->
  Exists (fun K => exists rho, sat_cnf rho F /\ sat_cube rho K) cubes.
Proof.
  intros F cubes Hcov. split.
  - intros [rho HF].
    pose proof (Hcov rho HF) as Hex.
    eapply Exists_impl; [| exact Hex].
    intros K HK. exists rho. split; [exact HF | exact HK].
  - intro Hex.
    apply Exists_exists in Hex as [K [_ [rho [HF _]]]].
    exists rho. exact HF.
Qed.

(* 32d. Kernel Cover Verifier Soundness (`poly::verify_cube_cover`):
   If every assignment `rho` either satisfies some cube `K` in `cubes` or
   falsifies a blocking clause `B` entailed by `F` (RUP-verified against `F`),
   then `cubes` is a sound exhaustive cover of `F`. *)
Theorem cubesplit_rup_cover_verifier_sound : forall F (cubes : list (list Lit)),
  (forall rho,
     Exists (sat_cube rho) cubes \/
     exists B, (forall rho', sat_cnf rho' F -> sat_clause rho' B) /\ ~ sat_clause rho B) ->
  forall rho, sat_cnf rho F -> Exists (sat_cube rho) cubes.
Proof.
  intros F cubes Hcheck rho HF.
  destruct (Hcheck rho) as [Hsat | [B [Hent Hfalse]]].
  - exact Hsat.
  - exfalso. exact (Hfalse (Hent rho HF)).
Qed.

(* 32e. Composable Read-Only `probe { ... }` Soundness:
   (1) Verified-model SAT shortcut: if a probe returns a witness `rho` passing
       `sat_cnf rho F` (`parent_formula.verify_model`), then `F` is SAT
       regardless of any exploratory steps inside the isolated probe copy.
   (2) Failed-literal detection: if `probe { assume {l} ; ... }` soundly refutes
       `F /\ l`, then `F |= neg_lit l`. *)
Theorem probe_sat_witness_sound : forall F (rho : Env),
  sat_cnf rho F ->
  exists m, sat_cnf m F.
Proof.
  intros F rho Hsat. exists rho. exact Hsat.
Qed.

Theorem probe_unsat_failed_lit_sound : forall F (l : Lit),
  (forall rho, sat_cnf rho F -> eval_lit rho l = true -> False) ->
  forall rho, sat_cnf rho F -> eval_lit rho (neg_lit l) = true.
Proof.
  intros F l Href rho HF.
  rewrite eval_neg_lit.
  destruct (eval_lit rho l) eqn:El; [| reflexivity].
  exfalso. exact (Href rho HF El).
Qed.

(* 32f. Candidate-Model Verification Exit (`try-model`):
   (1) Passing `check_candidate_model` certifies `F` is SAT.
   (2) Failing `check_candidate_model` guarantees a falsified clause witness in `F`
       (grounding `model_unsat > 0` and `model_first_unsat` for WalkSAT/ProbSAT). *)
Theorem try_model_sound : forall F (rho_cand : Env),
  sat_cnf rho_cand F ->
  exists rho, sat_cnf rho F.
Proof.
  intros F rho_cand Hsat. exists rho_cand. exact Hsat.
Qed.

Lemma exists_unsat_clause_of_not_sat_cnf : forall F (rho : Env),
  ~ sat_cnf rho F ->
  exists C, In C F /\ ~ sat_clause rho C.
Proof.
  induction F as [| C rest IH]; intros rho Hnot.
  - exfalso. apply Hnot. constructor.
  - destruct (Exists_dec (fun l => eval_lit rho l = true) C
                (fun l => bool_dec (eval_lit rho l) true)) as [HsatC | HunsatC].
    + destruct (IH rho) as [C' [Hin Hns]].
      * intro Hrest. apply Hnot. constructor; [exact HsatC | exact Hrest].
      * exists C'. split; [right; exact Hin | exact Hns].
    + exists C. split; [left; reflexivity | exact HunsatC].
Qed.

(* 32g. An attempt may abort at any decision trail. A fresh root always
   starts from F, discarding that trail and its reconstruction stack.
   Heuristic state can change arbitrarily because the same obligations
   apply to every transformation it selects. *)
Inductive RestartReach (F : list (list Lit)) :
    nat -> list (list Lit) -> (Env -> Env) -> list Lit -> Prop :=
| restart_initial : RestartReach F 0 F (fun rho => rho) []
| restart_decide : forall n G lift trail l,
    RestartReach F n G lift trail ->
    RestartReach F n G lift (l :: trail)
| restart_reset : forall n G lift (abandoned : list Lit),
    RestartReach F n G lift abandoned ->
    RestartReach F (S n) F (fun rho => rho) []
| restart_transform : forall n G lift H undo,
    RestartReach F n G lift [] ->
    (forall rho, sat_cnf rho G -> exists sigma, sat_cnf sigma H) ->
    (forall sigma, sat_cnf sigma H -> sat_cnf (undo sigma) G) ->
    RestartReach F n H (fun sigma => lift (undo sigma)) [].

(* A decision restriction alone cannot discharge the forward obligation.
   Every reachable root both preserves satisfiability and lifts witnesses. *)
Lemma restart_root_invariant : forall F n G lift trail,
  RestartReach F n G lift trail ->
  (forall rho, sat_cnf rho F -> exists sigma, sat_cnf sigma G) /\
  (forall sigma, sat_cnf sigma G -> sat_cnf (lift sigma) F).
Proof.
  intros F n G lift trail run.
  induction run as [|n G lift trail l run IH|n G lift abandoned run IH|n G lift H undo run IH forward backward].
  - split; intros rho Hr; [exists rho | ]; assumption.
  - exact IH.
  - split; intros rho Hr; [exists rho | ]; assumption.
  - destruct IH as [preserve reconstruct]. split.
    + intros rho Hr. destruct (preserve rho Hr) as [sigma Hs].
      exact (forward sigma Hs).
    + intros sigma Hs. exact (reconstruct _ (backward sigma Hs)).
Qed.

Theorem restart_refutation_sound : forall F n G lift,
  RestartReach F n G lift [] ->
  (CDRefutes G [] -> forall rho, ~ sat_cnf rho F) /\
  (forall sigma, sat_cnf sigma G -> sat_cnf (lift sigma) F).
Proof.
  intros F n G lift run.
  destruct (restart_root_invariant F n G lift [] run) as [preserve reconstruct].
  split.
  - intros refute rho Hr. destruct (preserve rho Hr) as [sigma Hs].
    exact (conflict_driven_root_unsat_sound G refute sigma Hs).
  - exact reconstruct.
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
