(* ========================================================================= *)
(* UnifiedPilotState.v — Coupled Two-Sided Board + Reversible Memory         *)
(*                       Across Node, Probe, and Hook Modes                  *)
(*                                                                           *)
(* Places all three Pilot execution modes (`M_Node`, `M_Probe`, `M_Hook`)    *)
(* on the exact same formal footing over a single coupled state:             *)
(*   `World V := (Board, MemState V, Mode)`                                  *)
(* with a single conserved resource mass:                                    *)
(*   `world_mass w := chalk_mass (w_board w) + mem_mass (w_mem w)`           *)
(*                                                                           *)
(* Core Theorems (0 Axioms, 0 Admitted):                                     *)
(*   1. Mode-Gated Conservation:  Every `world_step` preserves `wf_world`,   *)
(*      `world_mass`, and fixed backing buffer sizes across all three modes. *)
(*   2. Probe Exact Isolation:    `enter_probe` + arbitrary mixed board &    *)
(*      memory ops + `exit_probe` recovers the exact pre-probe `World` (`=`),*)
(*      with zero net chalk/token loss and memory undo bounded by `<= N`.    *)
(*   3. Hook Atomic Rollback:     `enter_hook` + arbitrary memory writes +   *)
(*      `abort_hook` recovers the exact pre-hook `World` (`=`) with zero     *)
(*      leaked tokens and an untouched `Board`.                              *)
(*   4. Hook Atomic Commit:       `enter_hook` + arbitrary memory writes +   *)
(*      `commit_hook` commits all written values, reclaims 100% of tokens,   *)
(*      preserves `wf_world` and `world_mass`, and keeps `w_board` exact     *)
(*      (`SoundRewrite` with identity lift — matching `PE_StateStep`).       *)
(*   5. Node Soundness:           Valid `M_Node` transitions compose into    *)
(*      `SoundRewrite` on `front_cnf` with conserved `world_mass`.           *)
(* ========================================================================= *)

Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.

Require TwoSidedBlackboard.
Require ReversibleMemory.

Import ListNotations.

Module B := TwoSidedBlackboard.
Module M := ReversibleMemory.

Section UnifiedPilot.
Variable V : Type.

(* ========================================================================= *)
(* 1. Unified Execution Mode & Coupled World State                           *)
(* ========================================================================= *)

Inductive ExecMode : Type :=
| M_Node
| M_Probe
| M_Hook.

Record World : Type := mkWorld {
  w_board : B.Board;
  w_mem   : M.MemState V;
  w_mode  : ExecMode;
}.

Definition wf_world (w : World) : Prop :=
  B.wf_board (w_board w) /\ M.wf_mem V (w_mem w).

(* Single conserved resource potential across formula chalk + memory tokens. *)
Definition world_mass (w : World) : nat :=
  B.chalk_mass (w_board w) + M.mem_mass V (w_mem w).

Definition init_world (F : list (list B.Lit)) (board_free : nat)
                      (mem_vals : list V) (mem_free : nat) : World :=
  mkWorld (B.init_board F board_free) (M.init_mem V mem_vals mem_free) M_Node.

Lemma init_world_wf : forall F bf vals mf,
  wf_world (init_world F bf vals mf).
Proof.
  intros F bf vals mf. split.
  - apply B.init_board_wf.
  - apply M.init_mem_wf.
Qed.

(* ========================================================================= *)
(* 2. Mode-Gated Atomic Operations                                           *)
(* ========================================================================= *)

Inductive Action : Type :=
| A_Board (r : B.Rule)
| A_Write (slot : nat) (val : V).

(* Single primitive step inside the current mode:                            *)
(* - `M_Hook` strictly forbids `A_Board` (read-only formula).                *)
(* - `M_Node` and `M_Probe` permit both `A_Board` and `A_Write`.             *)
Definition step_action (w : World) (a : Action) : option World :=
  match a with
  | A_Board r =>
      match w_mode w with
      | M_Hook => None
      | _ =>
          match B.step_fwd (w_board w) r with
          | Some b' => Some (mkWorld b' (w_mem w) (w_mode w))
          | None => None
          end
      end
  | A_Write slot val =>
      match M.write_slot V (w_mem w) slot val with
      | Some m' => Some (mkWorld (w_board w) m' (w_mode w))
      | None => None
      end
  end.

Fixpoint exec_actions (w : World) (acts : list Action) : option World :=
  match acts with
  | [] => Some w
  | a :: rest =>
      match step_action w a with
      | Some w' => exec_actions w' rest
      | None => None
      end
  end.

(* ------------------------------------------------------------------------- *)
(* Probe Lifecycle: coupled Mark on Board + begin_tx on Memory               *)
(* ------------------------------------------------------------------------- *)

Definition enter_probe (w : World) : option World :=
  match w_mode w with
  | M_Node =>
      match B.step_fwd (w_board w) B.R_Mark, M.begin_tx V (w_mem w) with
      | Some b', Some m' => Some (mkWorld b' m' M_Probe)
      | _, _ => None
      end
  | _ => None
  end.

Definition exit_probe (w : World) : option World :=
  match w_mode w with
  | M_Probe =>
      match B.unwind_to_mark (w_board w), M.rollback_tx V (w_mem w) with
      | Some b', Some m' => Some (mkWorld b' m' M_Node)
      | _, _ => None
      end
  | _ => None
  end.

(* ------------------------------------------------------------------------- *)
(* Hook Lifecycle: read-only Board + top-level atomic Memory transaction     *)
(* ------------------------------------------------------------------------- *)

Definition enter_hook (w : World) : option World :=
  match w_mode w, M.ms_stack V (w_mem w) with
  | M_Node, [] =>
      match M.begin_tx V (w_mem w) with
      | Some m' => Some (mkWorld (w_board w) m' M_Hook)
      | None => None
      end
  | _, _ => None
  end.

Definition abort_hook (w : World) : option World :=
  match w_mode w with
  | M_Hook =>
      match M.rollback_tx V (w_mem w) with
      | Some m' => Some (mkWorld (w_board w) m' M_Node)
      | None => None
      end
  | _ => None
  end.

Definition commit_hook (w : World) : option World :=
  match w_mode w with
  | M_Hook =>
      match M.commit_top_tx V (w_mem w) with
      | Some m' => Some (mkWorld (w_board w) m' M_Node)
      | None => None
      end
  | _ => None
  end.

(* ========================================================================= *)
(* 3. Probe Exact Isolation & Unified Conservation                           *)
(* ========================================================================= *)

(* Probe-safe actions: any non-mark board step or any memory write. *)
Definition probe_safe (acts : list Action) : Prop :=
  Forall (fun a => match a with
                   | A_Board B.R_Mark => False
                   | _ => True
                   end) acts.

(* Extract the board rules from an action list. *)
Fixpoint board_rules (acts : list Action) : list B.Rule :=
  match acts with
  | [] => []
  | A_Board r :: rest => r :: board_rules rest
  | A_Write _ _ :: rest => board_rules rest
  end.

Lemma probe_safe_no_mark : forall acts,
  probe_safe acts -> B.no_mark (board_rules acts).
Proof.
  induction acts as [| a rest IH]; intro Hsafe; simpl.
  - constructor.
  - inversion Hsafe as [| ? ? Ha Hrest]; subst.
    destruct a as [r | slot val].
    + constructor; [destruct r; try discriminate; contradiction | apply IH; exact Hrest].
    + apply IH; exact Hrest.
Qed.

Lemma exec_actions_probe_split : forall acts m0 b_cur m_cur es w_end,
  B.wf_board b_cur ->
  M.tx_rel V m0 m_cur es ->
  exec_actions (mkWorld b_cur m_cur M_Probe) acts = Some w_end ->
  w_mode w_end = M_Probe /\
  B.steps_fwd b_cur (board_rules acts) = Some (w_board w_end) /\
  (exists es', M.tx_rel V m0 (w_mem w_end) es') /\
  wf_world w_end /\
  world_mass w_end = world_mass (mkWorld b_cur m_cur M_Probe).
Proof.
  induction acts as [| a rest IH];
    intros m0 b_cur m_cur es w_end Hwfb Hrel Hexec; simpl in Hexec.
  - injection Hexec as <-.
    assert (Hwfm : M.wf_mem V m_cur).
    { unfold M.wf_mem. rewrite Forall_forall. intros sl Hin.
      apply In_nth_error in Hin. destruct Hin as [k Hk].
      pose proof (M.tr_stamps V m0 m_cur es Hrel k sl Hk) as [Hle _].
      rewrite (M.tr_gen V m0 m_cur es Hrel). exact Hle. }
    split; [reflexivity | split; [reflexivity | split; [exists es; exact Hrel | split; [split; assumption | reflexivity]]]] .
  - destruct a as [r | slot val]; simpl in Hexec.
    + destruct (B.step_fwd b_cur r) as [b1 |] eqn:Eb; [| discriminate].
      pose proof (B.step_fwd_wf b_cur r b1 Hwfb Eb) as Hwfb1.
      pose proof (B.chalk_mass_conserved b_cur r b1 Hwfb Eb) as Hmassb.
      destruct (IH m0 b1 m_cur es w_end Hwfb1 Hrel Hexec)
        as [Hmode [Hsteps [[es' Hrel'] [Hwf' Hmass']]]].
      split; [exact Hmode | split; [simpl; rewrite Eb; exact Hsteps |
        split; [exists es'; exact Hrel' | split; [exact Hwf' |]]]].
      unfold world_mass in *; simpl in *. lia.
    + destruct (M.write_slot V m_cur slot val) as [m1 |] eqn:Em; [| discriminate].
      destruct (M.write_slot_preserves_tx_rel V m0 m_cur es slot val m1 Hrel Em)
        as [[es1 Hrel1] [_ Hmassm]].
      destruct (IH m0 b_cur m1 es1 w_end Hwfb Hrel1 Hexec)
        as [Hmode [Hsteps [[es' Hrel'] [Hwf' Hmass']]]].
      split; [exact Hmode | split; [exact Hsteps |
        split; [exists es'; exact Hrel' | split; [exact Hwf' |]]]].
      unfold world_mass in *; simpl in *. lia.
Qed.

Theorem probe_exact_isolation : forall w0 w_in acts w_end,
  wf_world w0 ->
  enter_probe w0 = Some w_in ->
  probe_safe acts ->
  exec_actions w_in acts = Some w_end ->
  exit_probe w_end = Some w0 /\
  world_mass w_end = world_mass w0 /\
  length (B.b_clauses (w_board w_end)) = length (B.b_clauses (w_board w0)) /\
  B.total_backing_lits (w_board w_end) = B.total_backing_lits (w_board w0) /\
  length (M.ms_slots V (w_mem w_end)) = length (M.ms_slots V (w_mem w0)) /\
  (forall fr rest, M.ms_stack V (w_mem w_end) = fr :: rest ->
     length (M.fr_entries V fr) <= length (M.ms_slots V (w_mem w0))).
Proof.
  intros [b0 m0 mode0] w_in acts w_end [Hwfb0 Hwfm0] Hent Hsafe Hexec.
  simpl in Hwfb0, Hwfm0.
  unfold enter_probe in Hent; cbn [w_mode w_board w_mem] in Hent.
  destruct mode0; [| discriminate | discriminate].
  destruct (B.step_fwd b0 B.R_Mark) as [b_m |] eqn:Ebm;
    destruct (M.begin_tx V m0) as [m_tx |] eqn:Etx; try discriminate.
  injection Hent as <-.
  pose proof (B.step_fwd_wf b0 B.R_Mark b_m Hwfb0 Ebm) as Hwfbm.
  pose proof (B.chalk_mass_conserved b0 B.R_Mark b_m Hwfb0 Ebm) as Hcm.
  destruct (M.begin_tx_rel V m0 m_tx Hwfm0 Etx) as [Hrel_tx [_ Hmm]].
  destruct (exec_actions_probe_split acts m0 b_m m_tx [] w_end Hwfbm Hrel_tx Hexec)
    as [Hmode_end [Hsteps [[es_end Hrel_end] [_ Hmass_end]]]].
  pose proof (probe_safe_no_mark acts Hsafe) as Hnm.
  destruct (B.probe_scope_zero_net_chalk b0 b_m (board_rules acts) (w_board w_end)
              Hwfb0 Ebm Hnm Hsteps) as [Hunw _].
  destruct (B.multi_step_roundtrip_and_space (board_rules acts) b_m (w_board w_end)
              Hwfbm Hsteps) as [_ [_ [Hblen [Hblits _]]]].
  destruct (B.step_fwd_fixed_buffers b0 B.R_Mark b_m Hwfb0 Ebm) as [Hblen0 Hblits0].
  destruct (M.rollback_tx_exact V m0 (w_mem w_end) es_end Hrel_end) as [Hrb _].
  split; [| split; [| split; [| split; [| split]]]].
  - unfold exit_probe. rewrite Hmode_end, Hunw, Hrb. reflexivity.
  - unfold world_mass in *; simpl in *. lia.
  - simpl. lia.
  - simpl. lia.
  - simpl. exact (M.tr_len V m0 (w_mem w_end) es_end Hrel_end).
  - simpl. intros fr rest Hst.
    eapply M.active_tx_undo_bounded_by_slots; eassumption.
Qed.

(* ========================================================================= *)
(* 4. Hook Atomic Rollback & Atomic Commit (Board Strictly Read-Only)        *)
(* ========================================================================= *)

Lemma exec_actions_hook_split : forall acts b0 m0 m_cur es w_end,
  B.wf_board b0 ->
  M.tx_rel V m0 m_cur es ->
  exec_actions (mkWorld b0 m_cur M_Hook) acts = Some w_end ->
  w_mode w_end = M_Hook /\
  w_board w_end = b0 /\
  (exists es', M.tx_rel V m0 (w_mem w_end) es') /\
  wf_world w_end /\
  world_mass w_end = world_mass (mkWorld b0 m_cur M_Hook).
Proof.
  induction acts as [| a rest IH];
    intros b0 m0 m_cur es w_end Hwfb Hrel Hexec; simpl in Hexec.
  - injection Hexec as <-.
    assert (Hwfm : M.wf_mem V m_cur).
    { unfold M.wf_mem. rewrite Forall_forall. intros sl Hin.
      apply In_nth_error in Hin. destruct Hin as [k Hk].
      pose proof (M.tr_stamps V m0 m_cur es Hrel k sl Hk) as [Hle _].
      rewrite (M.tr_gen V m0 m_cur es Hrel). exact Hle. }
    split; [reflexivity | split; [reflexivity | split; [exists es; exact Hrel | split; [split; assumption | reflexivity]]]] .
  - destruct a as [r | slot val]; simpl in Hexec; [discriminate |].
    destruct (M.write_slot V m_cur slot val) as [m1 |] eqn:Em; [| discriminate].
    destruct (M.write_slot_preserves_tx_rel V m0 m_cur es slot val m1 Hrel Em)
      as [[es1 Hrel1] [_ Hmassm]].
    destruct (IH b0 m0 m1 es1 w_end Hwfb Hrel1 Hexec)
      as [Hmode [Hbrd [[es' Hrel'] [Hwf' Hmass']]]].
    split; [exact Hmode | split; [exact Hbrd |
      split; [exists es'; exact Hrel' | split; [exact Hwf' |]]]].
    unfold world_mass in *; simpl in *. lia.
Qed.

Theorem hook_abort_exact_rollback : forall w0 w_in acts w_end,
  wf_world w0 ->
  enter_hook w0 = Some w_in ->
  exec_actions w_in acts = Some w_end ->
  abort_hook w_end = Some w0 /\
  w_board w_end = w_board w0 /\
  world_mass w_end = world_mass w0 /\
  (forall fr rest, M.ms_stack V (w_mem w_end) = fr :: rest ->
     length (M.fr_entries V fr) <= length (M.ms_slots V (w_mem w0))).
Proof.
  intros [b0 m0 mode0] w_in acts w_end [Hwfb0 Hwfm0] Hent Hexec.
  simpl in Hwfb0, Hwfm0.
  unfold enter_hook in Hent; cbn [w_mode w_board w_mem] in Hent.
  destruct mode0; [| discriminate | discriminate].
  destruct (M.ms_stack V m0) eqn:Est0; [| discriminate].
  destruct (M.begin_tx V m0) as [m_tx |] eqn:Etx; [| discriminate].
  injection Hent as <-.
  destruct (M.begin_tx_rel V m0 m_tx Hwfm0 Etx) as [Hrel_tx [_ Hmm]].
  destruct (exec_actions_hook_split acts b0 m0 m_tx [] w_end Hwfb0 Hrel_tx Hexec)
    as [Hmode_end [Hbrd [[es_end Hrel_end] [_ Hmass_end]]]].
  destruct (M.rollback_tx_exact V m0 (w_mem w_end) es_end Hrel_end) as [Hrb _].
  split; [| split; [| split]].
  - unfold abort_hook. rewrite Hmode_end, Hrb, Hbrd. reflexivity.
  - exact Hbrd.
  - unfold world_mass in *; simpl in *. lia.
  - simpl. intros fr rest Hst.
    eapply M.active_tx_undo_bounded_by_slots; eassumption.
Qed.

Theorem hook_commit_atomic_and_board_invariant : forall w0 w_in acts w_end w_comm,
  wf_world w0 ->
  enter_hook w0 = Some w_in ->
  exec_actions w_in acts = Some w_end ->
  commit_hook w_end = Some w_comm ->
  wf_world w_comm /\
  w_mode w_comm = M_Node /\
  w_board w_comm = w_board w0 /\
  B.SoundRewrite (B.front_cnf (w_board w0)) (B.front_cnf (w_board w_comm)) (fun r => r) /\
  M.ms_free V (w_mem w_comm) = M.ms_free V (w_mem w0) /\
  world_mass w_comm = world_mass w0 /\
  (forall i, M.read_slot V (w_mem w_comm) i = M.read_slot V (w_mem w_end) i).
Proof.
  intros [b0 m0 mode0] w_in acts w_end w_comm [Hwfb0 Hwfm0] Hent Hexec Hcomm.
  simpl in Hwfb0, Hwfm0.
  unfold enter_hook in Hent; cbn [w_mode w_board w_mem] in Hent.
  destruct mode0; [| discriminate | discriminate].
  destruct (M.ms_stack V m0) eqn:Est0; [| discriminate].
  destruct (M.begin_tx V m0) as [m_tx |] eqn:Etx; [| discriminate].
  injection Hent as <-.
  destruct (M.begin_tx_rel V m0 m_tx Hwfm0 Etx) as [Hrel_tx [_ Hmm]].
  destruct (exec_actions_hook_split acts b0 m0 m_tx [] w_end Hwfb0 Hrel_tx Hexec)
    as [Hmode_end [Hbrd [[es_end Hrel_end] [[_ Hwfm_end] Hmass_end]]]].
  unfold commit_hook in Hcomm. rewrite Hmode_end in Hcomm.
  unfold M.commit_top_tx in Hcomm.
  rewrite (M.tr_stack V m0 (w_mem w_end) es_end Hrel_end), Est0 in Hcomm.
  injection Hcomm as <-.
  split; [split; [rewrite Hbrd; exact Hwfb0 | exact Hwfm_end] |].
  split; [reflexivity |].
  split; [exact Hbrd |].
  split; [rewrite Hbrd; apply B.sound_rewrite_id |].
  split; [simpl; exact (M.tr_free V m0 (w_mem w_end) es_end Hrel_end) |].
  split.
  - unfold world_mass, M.mem_mass; simpl.
    rewrite Hbrd, Est0; simpl.
    rewrite (M.tr_free V m0 (w_mem w_end) es_end Hrel_end). reflexivity.
  - intro i. reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Unified Node Trace: Interleaving Valid Rewrites, Writes, Probes, Hooks *)
(* ========================================================================= *)

(* A single macro-step at `M_Node` level:                                    *)
(*   - A valid reversible board rule (`B.ValidRule`)                         *)
(*   - A top-level memory write (`M.ms_stack = []`)                          *)
(*   - An entire `probe` (enter -> actions -> exit)                          *)
(*   - An entire `hook` (enter -> actions -> commit or abort)                *)
Inductive NodeMacroStep : World -> World -> Prop :=
| NMS_Board : forall w r w',
    w_mode w = M_Node ->
    B.ValidRule (w_board w) r ->
    step_action w (A_Board r) = Some w' ->
    NodeMacroStep w w'
| NMS_TopWrite : forall w slot val w',
    w_mode w = M_Node ->
    M.ms_stack V (w_mem w) = [] ->
    step_action w (A_Write slot val) = Some w' ->
    NodeMacroStep w w'
| NMS_Probe : forall w w_in acts w_end w',
    enter_probe w = Some w_in ->
    probe_safe acts ->
    exec_actions w_in acts = Some w_end ->
    exit_probe w_end = Some w' ->
    NodeMacroStep w w'
| NMS_HookAbort : forall w w_in acts w_end w',
    enter_hook w = Some w_in ->
    exec_actions w_in acts = Some w_end ->
    abort_hook w_end = Some w' ->
    NodeMacroStep w w'
| NMS_HookCommit : forall w w_in acts w_end w',
    enter_hook w = Some w_in ->
    exec_actions w_in acts = Some w_end ->
    commit_hook w_end = Some w' ->
    NodeMacroStep w w'.

Lemma top_write_preserves_wf_and_mass : forall m slot val m',
  M.wf_mem V m ->
  M.ms_stack V m = [] ->
  M.write_slot V m slot val = Some m' ->
  M.wf_mem V m' /\ M.mem_mass V m' = M.mem_mass V m /\
  length (M.ms_slots V m') = length (M.ms_slots V m).
Proof.
  intros m slot val m' Hwf Hst Hw.
  unfold M.write_slot in Hw.
  destruct (nth_error (M.ms_slots V m) slot) as [sl |] eqn:Esl; [| discriminate].
  rewrite Hst in Hw. injection Hw as <-.
  assert (Hlt : slot < length (M.ms_slots V m)) by (apply nth_error_Some; congruence).
  assert (Hsl_le : M.sl_stamp V sl <= M.ms_gen V m).
  { pose proof (proj1 (Forall_forall _ _) Hwf sl (nth_error_In _ _ Esl)) as Hle.
    exact Hle. }
  split; [| split].
  - unfold M.wf_mem; simpl. rewrite Forall_forall. intros slx Hinx.
    apply In_nth_error in Hinx. destruct Hinx as [k Hk].
    destruct (Nat.eq_dec k slot) as [-> | Hkne].
    + rewrite M.nth_error_list_set_eq in Hk by exact Hlt.
      injection Hk as <-. exact Hsl_le.
    + rewrite M.nth_error_list_set_neq in Hk by assumption.
      exact (proj1 (Forall_forall _ _) Hwf slx (nth_error_In _ _ Hk)).
  - unfold M.mem_mass; simpl. rewrite Hst; simpl. reflexivity.
  - simpl. apply M.list_set_length; exact Hlt.
Qed.

Theorem node_macro_step_unified : forall w w',
  wf_world w ->
  NodeMacroStep w w' ->
  wf_world w' /\
  w_mode w' = M_Node /\
  world_mass w' = world_mass w /\
  length (B.b_clauses (w_board w')) = length (B.b_clauses (w_board w)) /\
  B.total_backing_lits (w_board w') = B.total_backing_lits (w_board w) /\
  length (M.ms_slots V (w_mem w')) = length (M.ms_slots V (w_mem w)) /\
  B.SoundRewrite (B.front_cnf (w_board w)) (B.front_cnf (w_board w')) (fun r => r).
Proof.
  intros w w' Hwf Hstep.
  destruct Hstep.
  - (* NMS_Board *)
    destruct w as [b m mode]; simpl in *; subst mode.
    destruct (B.step_fwd b r) as [b' |] eqn:Eb; [| discriminate].
    injection H1 as <-.
    destruct Hwf as [Hwfb Hwfm].
    pose proof (B.step_fwd_wf b r b' Hwfb Eb) as Hwfb'.
    pose proof (B.chalk_mass_conserved b r b' Hwfb Eb) as Hcm.
    destruct (B.step_fwd_fixed_buffers b r b' Hwfb Eb) as [Hblen Hblits].
    pose proof (B.valid_step_sound_rewrite b r b' Hwfb H0 Eb) as Hsr.
    split; [split; assumption |].
    split; [reflexivity |].
    split; [unfold world_mass; simpl; lia |].
    split; [exact Hblen |].
    split; [exact Hblits |].
    split; [reflexivity | exact Hsr].
  - (* NMS_TopWrite *)
    destruct w as [b m mode]; simpl in *; subst mode.
    destruct (M.write_slot V m slot val) as [m' |] eqn:Em; [| discriminate].
    injection H1 as <-.
    destruct Hwf as [Hwfb Hwfm].
    destruct (top_write_preserves_wf_and_mass m slot val m' Hwfm H0 Em)
      as [Hwfm' [Hmm Hmlen]].
    split; [split; assumption |].
    split; [reflexivity |].
    split; [unfold world_mass; simpl; lia |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact Hmlen | apply B.sound_rewrite_id].
  - (* NMS_Probe *)
    destruct (probe_exact_isolation w w_in acts w_end Hwf H H0 H1) as [Hexit _].
    rewrite Hexit in H2; injection H2 as <-.
    split; [exact Hwf |].
    assert (Hm : w_mode w = M_Node)
      by (unfold enter_probe in H; destruct (w_mode w); auto; discriminate).
    split; [exact Hm |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity | apply B.sound_rewrite_id].
  - (* NMS_HookAbort *)
    destruct (hook_abort_exact_rollback w w_in acts w_end Hwf H H0) as [Hab _].
    rewrite Hab in H1; injection H1 as <-.
    split; [exact Hwf |].
    assert (Hm : w_mode w = M_Node)
      by (unfold enter_hook in H; destruct (w_mode w); auto; discriminate).
    split; [exact Hm |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity | apply B.sound_rewrite_id].
  - (* NMS_HookCommit *)
    destruct (hook_commit_atomic_and_board_invariant w w_in acts w_end w' Hwf H H0 H1)
      as [Hwf' [Hmode' [Hbrd' [Hsr' [_ [Hmass' _]]]]]].
    assert (Hmlen : length (M.ms_slots V (w_mem w')) = length (M.ms_slots V (w_mem w))).
    { unfold enter_hook in H. destruct (w_mode w); [| discriminate | discriminate].
      destruct (M.ms_stack V (w_mem w)) eqn:Est; [| discriminate].
      destruct (M.begin_tx V (w_mem w)) as [m_tx |] eqn:Etx; [| discriminate].
      injection H as <-.
      destruct Hwf as [Hwfb Hwfm].
      destruct (M.begin_tx_rel V (w_mem w) m_tx Hwfm Etx) as [Hrel_tx _].
      destruct (exec_actions_hook_split acts (w_board w) (w_mem w) m_tx [] w_end Hwfb Hrel_tx H0)
        as [Hme [_ [[es_end Hrel_end] _]]].
      unfold commit_hook in H1. rewrite Hme in H1.
      unfold M.commit_top_tx in H1.
      rewrite (M.tr_stack V (w_mem w) (w_mem w_end) es_end Hrel_end), Est in H1.
      injection H1 as <-. simpl.
      exact (M.tr_len V (w_mem w) (w_mem w_end) es_end Hrel_end). }
    split; [exact Hwf' |].
    split; [exact Hmode' |].
    split; [exact Hmass' |].
    split; [rewrite Hbrd'; reflexivity |].
    split; [rewrite Hbrd'; reflexivity |].
    split; [exact Hmlen | exact Hsr'].
Qed.

End UnifiedPilot.
