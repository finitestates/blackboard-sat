From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Require ReversiblePilot UnifiedReversibleBoard ReversibleSearch ReversibleBVE.

Set Extraction Output Directory ".".
Separate Extraction
  ReversibleSearch.init_search ReversibleSearch.search_step_fwd
  ReversibleSearch.search_step_bwd ReversibleSearch.dfs_solve
  ReversibleSearch.eval_cnf_bool
  ReversibleBVE.init_bve ReversibleBVE.bve_active_cnf
  ReversibleBVE.bve_step_fwd ReversibleBVE.bve_step_bwd
  ReversibleBVE.lift_bve
  UnifiedReversibleBoard.init_uboard UnifiedReversibleBoard.ustep_fwd
  UnifiedReversibleBoard.ustep_bwd UnifiedReversibleBoard.unwind_uboard_to_mark
  ReversiblePilot.init_der_arena ReversiblePilot.da_add ReversiblePilot.da_hide
  ReversiblePilot.da_shorten ReversiblePilot.da_undo_add ReversiblePilot.da_undo_hide
  ReversiblePilot.da_undo_shorten ReversiblePilot.da_clause_mass ReversiblePilot.da_occ_mass
  ReversiblePilot.da_active_lit_mass ReversiblePilot.rp_step ReversiblePilot.rp_enter_probe
  ReversiblePilot.rp_exit_probe ReversiblePilot.rp_enter_hook ReversiblePilot.rp_abort_hook
  ReversiblePilot.rp_commit_hook ReversibleMemory.init_mem.
