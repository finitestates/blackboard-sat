From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
Require ReversibleSearch ReversibleBVE.

Set Extraction Output Directory ".".
Separate Extraction
  ReversibleSearch.init_search ReversibleSearch.search_step_fwd
  ReversibleSearch.search_step_bwd ReversibleSearch.dfs_solve
  ReversibleSearch.eval_cnf_bool
  ReversibleBVE.init_bve ReversibleBVE.bve_active_cnf
  ReversibleBVE.bve_step_fwd ReversibleBVE.bve_step_bwd
  ReversibleBVE.lift_bve.
