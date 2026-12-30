use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

use crate::amk::extract_amk_counters;
use crate::autarky::{polarity_autarky_elim, AutarkyScratch};
use crate::blackboard::{GlobalBlackboard, PublishRes, BB_STAB_CAP};
use crate::gates::{detect_gate, gate_structural_hash};
use crate::lit::{
    lit_from_dimacs, lit_is_neg, lit_neg, lit_pos, lit_to_dimacs, lit_var, pack_bin,
    ArticulationScratch, Formula, Lit, XorCut,
};
use crate::oneway_bin::{oneway_big_failed_literals, oneway_binary_implication_reduce, OnewayBinScratch};
use crate::prop::amo::WatchedAmo;
use crate::prop::binary::BinaryGraph;
use crate::prop::horn::HornExit;
use crate::prop::xor::WatchedXor;
use crate::prop::PropResult;
use crate::scheduler::Solver;
use crate::subsumption::{forward_subsumption_and_ssr, SubsumptionScratch};
use crate::trail::Trail;
use crate::fl_probe::{
    cpr_emit_one_pr_binary, fl_probe_depth1, fl_probe_double_lookahead, fl_probe_in_tree,
    FlProbeScratch,
};
use crate::vivify::{vivify_clauses, VivifyScratch};
use crate::observatory::{FormulaSnap, ObsLevel, Observatory};
use crate::work::Work;

/// Exact equisatisfiable witness-lifting operations (chronological log, replayed in reverse).
/// Grounded in `SchaeferCalculus.v` (`equisat_lift_sound`) and Kullmann's BVE/BCE theorems.
#[derive(Clone, Debug)]
pub enum UndoOp {
    /// Forces `lit` true (level-0 unit or pure literal).
    SetLit(Lit),
    /// Copies `rep` (with polarity) into `var` (equivalence substitution `var <-> rep`).
    CopyEquiv { var: usize, rep: Lit },
    /// Mass-bounded variable elimination (BVE): `pos_clauses` stores `C \ {+var}` for `+var` clauses.
    ElimVar { var: usize, pos_clauses: Vec<Vec<Lit>> },
    /// Blocked clause elimination (BCE): `clause` was blocked on `pivot`.
    BlockedClause { pivot: Lit, clause: Vec<Lit> },
}

/// Strictly O(L) chronological reconstruction stack for lifting a reduced-formula model
/// back to a verified model of the original formula.
#[derive(Clone, Debug, Default)]
pub struct UndoStack {
    ops: Vec<UndoOp>,
}

impl UndoStack {
    pub(crate) fn append(&mut self, other: Self) { self.ops.extend(other.ops); }
    pub fn push(&mut self, op: UndoOp) {
        self.ops.push(op);
    }

    /// Reconstructs a full model for `1..=num_vars`:
    /// 1. Applies any post-reduction `GlobalBlackboard` units/equivs learned during search
    ///    (skipping variables already eliminated during reduction, tracked by `reduced_vars`).
    /// 2. Replays reduction `ops` in exact reverse chronological order.
    pub fn reconstruct(&self, bb: &GlobalBlackboard, num_vars: usize, model: &mut [u8]) {
        // Step 1: Apply blackboard facts (for surviving reduced-core variables, in ascending order).
        reconstruct_model(bb, num_vars, model);
        self.reconstruct_self(model);
    }

    /// Replays only the self-contained `UndoStack` in reverse chronological order
    /// (all reduction-time blackboard units/equivs are already recorded on `UndoStack`).
    pub fn reconstruct_self(&self, model: &mut [u8]) {
        // Replay reduction stack in exact reverse chronological order.
        for op in self.ops.iter().rev() {
            match op {
                UndoOp::SetLit(l) => {
                    let v = lit_var(*l);
                    if v < model.len() {
                        model[v] = if lit_is_neg(*l) { 0 } else { 1 };
                    }
                }
                UndoOp::CopyEquiv { var, rep } => {
                    let rv = lit_var(*rep);
                    if *var < model.len() && rv < model.len() {
                        let rval = model[rv];
                        model[*var] = if lit_is_neg(*rep) { 1 - rval } else { rval };
                    }
                }
                UndoOp::ElimVar { var, pos_clauses } => {
                    if *var < model.len() {
                        model[*var] = 0;
                        let all_pos_sat = pos_clauses.iter().all(|cl| {
                            cl.iter().any(|&l| {
                                let lv = lit_var(l);
                                lv < model.len() && ((model[lv] != 0) != lit_is_neg(l))
                            })
                        });
                        if !all_pos_sat {
                            model[*var] = 1;
                        }
                    }
                }
                UndoOp::BlockedClause { pivot, clause } => {
                    let sat = clause.iter().any(|&l| {
                        let lv = lit_var(l);
                        lv < model.len() && ((model[lv] != 0) != lit_is_neg(l))
                    });
                    if !sat {
                        let pv = lit_var(*pivot);
                        if pv < model.len() {
                            model[pv] = if lit_is_neg(*pivot) { 0 } else { 1 };
                        }
                    }
                }
            }
        }
    }
}

/// Self-contained witness bundle for standalone compiler / preprocessor mode
/// (`--reduce-only --out compiled.cnf --witness file.undo` + `--reconstruct`).
#[derive(Clone, Debug)]
pub struct WitnessFile {
    pub orig_vars: usize,
    pub reduced_vars: usize,
    /// `local_to_global[lv] = orig_var` for `lv in 1..=reduced_vars` (empty if identity).
    pub remap: Vec<usize>,
    pub undo: UndoStack,
}

impl WitnessFile {
    pub fn to_witness_string(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "bb-witness 1 {} {}\n",
            self.orig_vars, self.reduced_vars
        ));
        if self.remap.len() > 1 {
            out.push('R');
            for &gv in &self.remap[1..] {
                out.push_str(&format!(" {gv}"));
            }
            out.push('\n');
        }
        for op in &self.undo.ops {
            match op {
                UndoOp::SetLit(l) => {
                    out.push_str(&format!("U {}\n", lit_to_dimacs(*l)));
                }
                UndoOp::CopyEquiv { var, rep } => {
                    out.push_str(&format!("E {} {}\n", var, lit_to_dimacs(*rep)));
                }
                UndoOp::ElimVar { var, pos_clauses } => {
                    out.push_str(&format!("V {} {}\n", var, pos_clauses.len()));
                    for cl in pos_clauses {
                        out.push('C');
                        for &l in cl {
                            out.push_str(&format!(" {}", lit_to_dimacs(l)));
                        }
                        out.push_str(" 0\n");
                    }
                }
                UndoOp::BlockedClause { pivot, clause } => {
                    out.push_str(&format!("B {}", lit_to_dimacs(*pivot)));
                    for &l in clause {
                        out.push_str(&format!(" {}", lit_to_dimacs(l)));
                    }
                    out.push_str(" 0\n");
                }
            }
        }
        out
    }

    pub fn parse(text: &str) -> Result<Self, String> {
        let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
        let header = lines
            .next()
            .ok_or_else(|| "Empty witness file".to_string())?;
        let hp: Vec<&str> = header.split_whitespace().collect();
        if hp.len() != 4 || hp[0] != "bb-witness" || hp[1] != "1" {
            return Err(format!("Invalid witness header: '{header}'"));
        }
        let orig_vars: usize = hp[2]
            .parse()
            .map_err(|_| format!("Bad orig_vars in header: '{}'", hp[2]))?;
        let reduced_vars: usize = hp[3]
            .parse()
            .map_err(|_| format!("Bad reduced_vars in header: '{}'", hp[3]))?;

        let mut remap = Vec::new();
        let mut undo = UndoStack::default();

        while let Some(line) = lines.next() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.is_empty() {
                continue;
            }
            match parts[0] {
                "R" => {
                    remap.clear();
                    remap.push(0);
                    for tok in &parts[1..] {
                        let gv: usize = tok
                            .parse()
                            .map_err(|_| format!("Bad remap var '{tok}'"))?;
                        remap.push(gv);
                    }
                }
                "U" => {
                    if parts.len() != 2 {
                        return Err(format!("Bad U record: '{line}'"));
                    }
                    let d: i32 = parts[1]
                        .parse()
                        .map_err(|_| format!("Bad U lit '{}'", parts[1]))?;
                    if d == 0 {
                        return Err("Zero literal in U record".to_string());
                    }
                    undo.push(UndoOp::SetLit(lit_from_dimacs(d)));
                }
                "E" => {
                    if parts.len() != 3 {
                        return Err(format!("Bad E record: '{line}'"));
                    }
                    let var: usize = parts[1]
                        .parse()
                        .map_err(|_| format!("Bad E var '{}'", parts[1]))?;
                    let d: i32 = parts[2]
                        .parse()
                        .map_err(|_| format!("Bad E rep '{}'", parts[2]))?;
                    if d == 0 {
                        return Err("Zero literal in E record".to_string());
                    }
                    undo.push(UndoOp::CopyEquiv {
                        var,
                        rep: lit_from_dimacs(d),
                    });
                }
                "V" => {
                    if parts.len() != 3 {
                        return Err(format!("Bad V record: '{line}'"));
                    }
                    let var: usize = parts[1]
                        .parse()
                        .map_err(|_| format!("Bad V var '{}'", parts[1]))?;
                    let ncl: usize = parts[2]
                        .parse()
                        .map_err(|_| format!("Bad V clause count '{}'", parts[2]))?;
                    let mut pos_clauses = Vec::with_capacity(ncl);
                    for _ in 0..ncl {
                        let cline = lines
                            .next()
                            .ok_or_else(|| "Unexpected EOF inside V pos_clauses".to_string())?;
                        let cp: Vec<&str> = cline.split_whitespace().collect();
                        if cp.is_empty() || cp[0] != "C" {
                            return Err(format!("Expected C record, got '{cline}'"));
                        }
                        let mut cl = Vec::new();
                        for tok in &cp[1..] {
                            let d: i32 = tok
                                .parse()
                                .map_err(|_| format!("Bad C lit '{tok}'"))?;
                            if d == 0 {
                                break;
                            }
                            cl.push(lit_from_dimacs(d));
                        }
                        pos_clauses.push(cl);
                    }
                    undo.push(UndoOp::ElimVar { var, pos_clauses });
                }
                "B" => {
                    if parts.len() < 3 {
                        return Err(format!("Bad B record: '{line}'"));
                    }
                    let piv: i32 = parts[1]
                        .parse()
                        .map_err(|_| format!("Bad B pivot '{}'", parts[1]))?;
                    if piv == 0 {
                        return Err("Zero pivot in B record".to_string());
                    }
                    let mut clause = Vec::new();
                    for tok in &parts[2..] {
                        let d: i32 = tok
                            .parse()
                            .map_err(|_| format!("Bad B lit '{tok}'"))?;
                        if d == 0 {
                            break;
                        }
                        clause.push(lit_from_dimacs(d));
                    }
                    undo.push(UndoOp::BlockedClause {
                        pivot: lit_from_dimacs(piv),
                        clause,
                    });
                }
                other => return Err(format!("Unknown witness record '{other}'")),
            }
        }

        Ok(Self {
            orig_vars,
            reduced_vars,
            remap,
            undo,
        })
    }

    /// Lifts a model of the compiled (compacted) formula back to `1..=orig_vars`.
    pub fn reconstruct_model(&self, reduced_model: &[u8]) -> Vec<u8> {
        let mut global = vec![0u8; self.orig_vars + 1];
        if self.remap.len() > 1 {
            for (lv, &gv) in self.remap.iter().enumerate().skip(1) {
                if lv < reduced_model.len() && gv < global.len() {
                    global[gv] = reduced_model[lv];
                }
            }
        } else {
            let lim = reduced_model.len().min(global.len());
            global[1..lim].copy_from_slice(&reduced_model[1..lim]);
        }
        self.undo.reconstruct_self(&mut global);
        global
    }
}

/// Parses a downstream SAT solver's model output into a 1-indexed `Vec<u8>` assignment.
/// Supports:
/// - Standard SAT Competition stdout (`v 1 -2 3 ... 0`, ignoring `c`/`s` lines)
/// - MiniSat model file format (`SAT\n1 -2 3 ... 0`)
/// - Raw whitespace-separated DIMACS signed integers (`1 -2 3 ... 0`)
pub fn parse_solver_model(text: &str, num_vars: usize) -> Result<Vec<u8>, String> {
    let mut model = vec![0u8; num_vars + 1];
    let mut seen_sign = vec![0i8; num_vars + 1];
    let mut saw_v_lines = false;
    let mut saw_any_lit = false;

    let mut record_lit = |d: i32| -> Result<(), String> {
        let v = d.unsigned_abs() as usize;
        if v == 0 || v > num_vars {
            return Err(format!(
                "Literal {d} out of range 1..={num_vars} in solver model"
            ));
        }
        let sign = if d > 0 { 1i8 } else { -1i8 };
        if seen_sign[v] != 0 && seen_sign[v] != sign {
            return Err(format!(
                "Contradictory assignment for variable {v} in solver model"
            ));
        }
        seen_sign[v] = sign;
        model[v] = if d > 0 { 1 } else { 0 };
        saw_any_lit = true;
        Ok(())
    };

    // First pass: validate all status lines and parse standard DIMACS `v ...` lines.
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if let Some(rest) = line.strip_prefix('s') {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                let status = rest.trim();
                if status == "SATISFIABLE" {
                    continue;
                }
                if status.is_empty() {
                    return Err("Malformed empty solver status line 's'".to_string());
                }
                return Err(format!("Solver output reports {status}"));
            }
        }
        if line == "UNSAT" || line == "UNKNOWN" || line == "INDETERMINATE" {
            return Err(format!("Solver output reports {line}"));
        }
        if line == "SAT" {
            continue;
        }
        if let Some(rest) = line.strip_prefix('v') {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                saw_v_lines = true;
                for tok in rest.split_whitespace() {
                    let d: i32 = tok
                        .parse()
                        .map_err(|_| format!("Invalid literal '{tok}' in v-line"))?;
                    if d == 0 {
                        break;
                    }
                    record_lit(d)?;
                }
            }
        }
    }

    if !saw_v_lines {
        for raw in text.lines() {
            let line = raw.trim();
            if line.is_empty()
                || line.starts_with('c')
                || line.starts_with('s')
                || line == "SAT"
            {
                continue;
            }
            for tok in line.split_whitespace() {
                let d: i32 = tok
                    .parse()
                    .map_err(|_| format!("Invalid literal '{tok}' in model output"))?;
                if d == 0 {
                    break;
                }
                record_lit(d)?;
            }
        }
    }

    if !saw_any_lit && num_vars > 0 {
        return Err("No model literals found in solver output".to_string());
    }
    Ok(model)
}

/// Formats a 1-indexed assignment `model[1..=num_vars]` as standard DIMACS `v ... 0` lines.
pub fn format_dimacs_model(model: &[u8]) -> String {
    let mut out = String::new();
    let n = model.len().saturating_sub(1);
    let mut col = 0usize;
    for v in 1..=n {
        if col == 0 {
            out.push('v');
        }
        let d = if model[v] != 0 { v as i32 } else { -(v as i32) };
        out.push_str(&format!(" {d}"));
        col += 1;
        if col == 16 {
            out.push('\n');
            col = 0;
        }
    }
    if col == 0 {
        out.push_str("v 0\n");
    } else {
        out.push_str(" 0\n");
    }
    out
}

pub enum ReduceOutcome {
    /// Reduced formula ready for factoring / search / hand-off, paired with exact `UndoStack`.
    Reduced(Formula, UndoStack),
    /// Solved completely during level-0 reduction!
    Sat(Vec<u8>),
    /// Refuted at level 0!
    Unsat,
}

/// Explicit reason why `reduce_with_config_scratch` stopped.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ReduceStopReason {
    #[default]
    Fixpoint,
    LeafBailout,
    RoundLimit,
    TerminalSat,
    TerminalUnsat,
}

impl ReduceStopReason {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Fixpoint => "fixpoint",
            Self::LeafBailout => "leaf_bailout",
            Self::RoundLimit => "round_limit",
            Self::TerminalSat => "terminal_sat",
            Self::TerminalUnsat => "terminal_unsat",
        }
    }
}

#[derive(Default, Debug, Clone)]
pub struct ReduceStats {
    pub init_vars: usize,
    pub init_clauses: usize,
    pub init_lits: usize,
    pub final_vars: usize,
    pub final_clauses: usize,
    pub final_lits: usize,
    pub final_bins: usize,
    pub rounds: usize,
    pub stop_reason: ReduceStopReason,
    pub solved_by: Option<&'static str>,

    // Tier 0: UP + 2-SAT SCC + Physical Compaction (ELS) + One-Way Binary Implication (BIG)
    pub t0_runs: usize,
    pub units_removed: usize,
    pub equivs_substituted: usize,
    pub t0_oneway_units: usize,
    pub t0_oneway_subsumed: usize,
    pub t0_oneway_strengthened: usize,
    pub t3_oneway_trd: usize,

    // Tier 1: Single-Domain Algebraic Closure (GF(2) XOR + AMO/EO Packing)
    pub t1_xor_runs: usize,
    pub t1_xor_fires: usize,
    pub t1_amo_runs: usize,
    pub t1_amo_fires: usize,
    pub t1_amk_stabs: usize,

    // Tier 2: Cross-Algebraic Pure-Entailment Closure (BlackboardSpec.v Sec 6-7)
    pub t2_runs: usize,
    pub t2_eo_xors: usize,
    pub t2_xor3_bins: usize,
    pub t2_amo_bin_units: usize,
    pub t2_amo_bin_equivs: usize,
    pub t2_amo_xor_units: usize,
    pub t2_stab_derived: usize,

    // Tier 3a: Strictly Mass-Non-Increasing Equisatisfiable Contractions (PLE, BVE, BCE)
    pub t3_ple_vars: usize,
    pub t3_autarky_vars: usize,
    pub t3_gate_equivs: usize,
    pub t3_bve_vars: usize,
    pub t3_gate_bve_vars: usize,
    pub t3_bce_clauses: usize,

    // Tier 3b: Local Resolution & Probing (SSR / Binary Hyper-Subsumption / Probe HBR)
    pub t3_fwd_subsumed: usize,
    pub t3_ssr_lits: usize,
    pub t3_vivify_at: usize,
    pub t3_vivify_lits: usize,
    pub t3_fl_units: usize,
    pub t3_fl_equivs: usize,
    pub t3_fl_bins: usize,
    pub t3_hbr_subsumed: usize,
    pub t3_probe_units: usize,
    pub t3_probe_equivs: usize,
    pub t3_probe_bins: usize,

    // Tier 4: Schaefer Exit Check
    pub t4_horn_runs: usize,
    pub final_has_xor: bool,
    pub final_has_amo: bool,
    /// Machine-independent computational work vector (`work-v12-a`).
    pub work: Work,
}

impl ReduceStats {
    /// Accumulates per-pass activity counters from another reduction (e.g., descendant RFS nodes).
    pub fn merge_counts(&mut self, other: &Self) {
        self.rounds += other.rounds;
        self.t0_runs += other.t0_runs;
        self.units_removed += other.units_removed;
        self.equivs_substituted += other.equivs_substituted;
        self.t0_oneway_units += other.t0_oneway_units;
        self.t0_oneway_subsumed += other.t0_oneway_subsumed;
        self.t0_oneway_strengthened += other.t0_oneway_strengthened;
        self.t3_oneway_trd += other.t3_oneway_trd;
        self.t1_xor_runs += other.t1_xor_runs;
        self.t1_xor_fires += other.t1_xor_fires;
        self.t1_amo_runs += other.t1_amo_runs;
        self.t1_amo_fires += other.t1_amo_fires;
        self.t1_amk_stabs += other.t1_amk_stabs;
        self.t2_runs += other.t2_runs;
        self.t2_eo_xors += other.t2_eo_xors;
        self.t2_xor3_bins += other.t2_xor3_bins;
        self.t2_amo_bin_units += other.t2_amo_bin_units;
        self.t2_amo_bin_equivs += other.t2_amo_bin_equivs;
        self.t2_amo_xor_units += other.t2_amo_xor_units;
        self.t2_stab_derived += other.t2_stab_derived;
        self.t3_ple_vars += other.t3_ple_vars;
        self.t3_autarky_vars += other.t3_autarky_vars;
        self.t3_gate_equivs += other.t3_gate_equivs;
        self.t3_bve_vars += other.t3_bve_vars;
        self.t3_gate_bve_vars += other.t3_gate_bve_vars;
        self.t3_bce_clauses += other.t3_bce_clauses;
        self.t3_fwd_subsumed += other.t3_fwd_subsumed;
        self.t3_ssr_lits += other.t3_ssr_lits;
        self.t3_vivify_at += other.t3_vivify_at;
        self.t3_vivify_lits += other.t3_vivify_lits;
        self.t3_fl_units += other.t3_fl_units;
        self.t3_fl_equivs += other.t3_fl_equivs;
        self.t3_fl_bins += other.t3_fl_bins;
        self.t3_hbr_subsumed += other.t3_hbr_subsumed;
        self.t3_probe_units += other.t3_probe_units;
        self.t3_probe_equivs += other.t3_probe_equivs;
        self.t3_probe_bins += other.t3_probe_bins;
        self.t4_horn_runs += other.t4_horn_runs;
        self.work += other.work;
    }

    pub fn format_summary(&self) -> String {
        format!(
            "rounds={} stop={} vars={}->{} cls={}->{} lits={}->{} solved_by={} t0=(runs:{},u_rem:{},eq_sub:{},ow_u:{},ow_sub:{},ow_str:{},trd:{}) t1=(xor:{}/{},amo:{}/{},amk:{}) t2=(runs:{},eo_xor:{},xor3_bin:{},amo_bin_u:{},amo_bin_eq:{},amo_xor_u:{},stab:{}) t3=(gate_eq:{},ple:{},aut:{},bve:{}(gate:{}),bce:{},sub:{},ssr:{},viv:({}/{}),fl:({}/{}/{}),hbr_sub:{},p_u:{},p_eq:{},p_bin:{}) t4=(horn:{}) cost={}",
            self.rounds,
            self.stop_reason.as_str(),
            self.init_vars,
            self.final_vars,
            self.init_clauses,
            self.final_clauses,
            self.init_lits,
            self.final_lits,
            self.solved_by.unwrap_or("none"),
            self.t0_runs,
            self.units_removed,
            self.equivs_substituted,
            self.t0_oneway_units,
            self.t0_oneway_subsumed,
            self.t0_oneway_strengthened,
            self.t3_oneway_trd,
            self.t1_xor_fires,
            self.t1_xor_runs,
            self.t1_amo_fires,
            self.t1_amo_runs,
            self.t1_amk_stabs,
            self.t2_runs,
            self.t2_eo_xors,
            self.t2_xor3_bins,
            self.t2_amo_bin_units,
            self.t2_amo_bin_equivs,
            self.t2_amo_xor_units,
            self.t2_stab_derived,
            self.t3_gate_equivs,
            self.t3_ple_vars,
            self.t3_autarky_vars,
            self.t3_bve_vars,
            self.t3_gate_bve_vars,
            self.t3_bce_clauses,
            self.t3_fwd_subsumed,
            self.t3_ssr_lits,
            self.t3_vivify_at,
            self.t3_vivify_lits,
            self.t3_fl_units,
            self.t3_fl_equivs,
            self.t3_fl_bins,
            self.t3_hbr_subsumed,
            self.t3_probe_units,
            self.t3_probe_equivs,
            self.t3_probe_bins,
            self.t4_horn_runs,
            self.work.mem_cost(),
        )
    }
}

pub(crate) enum Tier0Step {
    Continue,
    Sat(Vec<u8>),
    Unsat,
}

/// Level-0 Restart-to-Top Fixpoint Reduction Ladder:
///
/// Ordered from cheapest & most mass-destroying to heaviest; whenever any tier derives
/// a new unit, equivalence, binary, XOR cut, elimination, or subsumption, control jumps
/// straight back to Tier 0 so every heavier pass runs on the smallest possible compacted core.
///
///   - Tier 0:  UP + 2-SAT SCC + Physical Unit/ELS Compaction (`O(L)`)
///   - Tier 1:  Single-Domain Algebraic Closure (GF(2) XOR RREF + AMO/EO Packing)
///   - Tier 2:  Cross-Algebraic Pure-Entailment Closure (`BlackboardSpec.v` Sec 6-7)
///   - Tier 3a: Strictly Mass-Non-Increasing Equisatisfiable Contractions (PLE, BVE, BCE)
///   - Tier 3b: Local Resolution & Probing (SSR / Binary Hyper-Subsumption + Probe HBR)
///   - Tier 4:  Polynomial Schaefer Exit Check (Horn / Dual-Horn / Aspvall Renamable-Horn)
/// Reusable LIFO-safe scratch workspace for `reduce_with_config_scratch`.
/// Eliminates per-node `Vec<Vec<_>>` heap churn in PLE, BVE, and Tier 0.
pub struct ReduceScratch {
    recorded_bb: Vec<bool>,
    eliminated_var: Vec<bool>,
    seen_pos: Vec<bool>,
    seen_neg: Vec<bool>,
    is_pure: Vec<i8>,
    pub(crate) pos_occ: Vec<Vec<usize>>,
    pub(crate) neg_occ: Vec<Vec<usize>>,
    pos_live: Vec<usize>,
    neg_live: Vec<usize>,
    deleted: Vec<bool>,
    touched_var: Vec<bool>,
    res_buf: Vec<Lit>,
    seen_bins: HashSet<u64>,
    compact_buf: Vec<Lit>,
    bb_bins: Vec<(Lit, Lit)>,
    trail: Trail,
    horn: HornExit,
    oneway: OnewayBinScratch,
    autarky: AutarkyScratch,
    subsumption: SubsumptionScratch,
    vivify: VivifyScratch,
    fl_probe: FlProbeScratch,
    art: ArticulationScratch,
}

impl ReduceScratch {
    pub fn new(max_vars: usize) -> Self {
        Self {
            recorded_bb: vec![false; max_vars + 1],
            eliminated_var: vec![false; max_vars + 1],
            seen_pos: vec![false; max_vars + 1],
            seen_neg: vec![false; max_vars + 1],
            is_pure: vec![0i8; max_vars + 1],
            pos_occ: (0..=max_vars).map(|_| Vec::new()).collect(),
            neg_occ: (0..=max_vars).map(|_| Vec::new()).collect(),
            pos_live: Vec::with_capacity(8),
            neg_live: Vec::with_capacity(8),
            deleted: Vec::new(),
            touched_var: vec![false; max_vars + 1],
            res_buf: Vec::with_capacity(16),
            seen_bins: HashSet::with_capacity(64),
            compact_buf: Vec::with_capacity(16),
            bb_bins: Vec::with_capacity(64),
            trail: Trail::new(max_vars),
            horn: HornExit::new_scratch(max_vars),
            oneway: OnewayBinScratch::new(max_vars),
            autarky: AutarkyScratch::new(max_vars),
            subsumption: SubsumptionScratch::new(),
            vivify: VivifyScratch::new(max_vars),
            fl_probe: FlProbeScratch::new(max_vars),
            art: ArticulationScratch::new(max_vars),
        }
    }

    pub(crate) fn ensure_vars(&mut self, n: usize) {
        if self.recorded_bb.len() <= n {
            self.recorded_bb.resize(n + 1, false);
            self.eliminated_var.resize(n + 1, false);
            self.seen_pos.resize(n + 1, false);
            self.seen_neg.resize(n + 1, false);
            self.is_pure.resize(n + 1, 0);
            self.pos_occ.resize_with(n + 1, Vec::new);
            self.neg_occ.resize_with(n + 1, Vec::new);
            self.touched_var.resize(n + 1, false);
            self.trail = Trail::new(n);
            self.horn.prepare_for_vars(n);
            self.oneway.ensure_vars(n);
            self.autarky.ensure_vars(n);
            self.vivify.ensure_vars(n);
            self.fl_probe.ensure_vars(n);
        }
    }
}

pub const MAX_LADDER_LEN: usize = 24;

/// Named passes that can be arranged or ablated via `--ladder`.
/// `PassId::T0` (Tier 0 UP + 2-SAT SCC + physical compaction) is always pinned at index 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PassId {
    T0,
    OnewayFl,
    Xor,
    Amo,
    Amk,
    Tier2,
    OnewayBin,
    Ssr,
    GateHash,
    Fl,
    Fl1,
    Dl,
    Vivify,
    HbrSub,
    ProbeHbr,
    Ple,
    Autarky,
    Bve,
    Bce,
    Cpr,
    Horn,
}

impl PassId {
    pub const VALID_NAMES: &'static str =
        "t0, oneway_fl, xor, amo, amk, t2, oneway_bin, ssr, gate, fl, fl1, dl, vivify, hbr_sub, probe_hbr, ple, autarky, bve, bce, cpr, horn";

    pub fn from_name(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "t0" | "tier0" | "up_scc" => Some(Self::T0),
            "oneway_fl" | "ow_fl" => Some(Self::OnewayFl),
            "xor" => Some(Self::Xor),
            "amo" => Some(Self::Amo),
            "amk" => Some(Self::Amk),
            "t2" | "tier2" | "cross" => Some(Self::Tier2),
            "oneway_bin" | "ow_bin" => Some(Self::OnewayBin),
            "ssr" | "sub" | "subsumption" => Some(Self::Ssr),
            "gate" | "gate_hash" => Some(Self::GateHash),
            "fl" | "fl_probe" => Some(Self::Fl),
            "fl1" | "fl_depth1" => Some(Self::Fl1),
            "dl" | "double_lookahead" => Some(Self::Dl),
            "vivify" | "viv" => Some(Self::Vivify),
            "hbr_sub" => Some(Self::HbrSub),
            "probe_hbr" => Some(Self::ProbeHbr),
            "ple" => Some(Self::Ple),
            "autarky" | "aut" => Some(Self::Autarky),
            "bve" => Some(Self::Bve),
            "bce" => Some(Self::Bce),
            "cpr" => Some(Self::Cpr),
            "horn" => Some(Self::Horn),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::T0 => "t0",
            Self::OnewayFl => "oneway_fl",
            Self::Xor => "xor",
            Self::Amo => "amo",
            Self::Amk => "amk",
            Self::Tier2 => "t2",
            Self::OnewayBin => "oneway_bin",
            Self::Ssr => "ssr",
            Self::GateHash => "gate",
            Self::Fl => "fl",
            Self::Fl1 => "fl1",
            Self::Dl => "dl",
            Self::Vivify => "vivify",
            Self::HbrSub => "hbr_sub",
            Self::ProbeHbr => "probe_hbr",
            Self::Ple => "ple",
            Self::Autarky => "autarky",
            Self::Bve => "bve",
            Self::Bce => "bce",
            Self::Cpr => "cpr",
            Self::Horn => "horn",
        }
    }

    #[inline]
    fn entry(self) -> LadderEntry {
        match self {
            Self::T0 => LadderEntry { run: pass_tier0_up_scc, triggers: DELTA_UNITS_EQUIVS | DELTA_NEW_BINS },
            Self::OnewayFl => LadderEntry { run: pass_tier0_oneway_fl, triggers: DELTA_UNITS_EQUIVS | DELTA_NEW_BINS },
            Self::Xor => LadderEntry { run: pass_tier1_xor, triggers: DELTA_MONOTONE },
            Self::Amo => LadderEntry { run: pass_tier1_amo, triggers: DELTA_MONOTONE },
            Self::Amk => LadderEntry { run: pass_tier1_amk, triggers: DELTA_MONOTONE },
            Self::Tier2 => LadderEntry { run: pass_tier2_cross_algebra, triggers: DELTA_MONOTONE },
            Self::OnewayBin => LadderEntry { run: pass_tier3_oneway_bin, triggers: DELTA_MONOTONE },
            Self::Ssr => LadderEntry { run: pass_tier3_subsumption_ssr, triggers: DELTA_MONOTONE },
            Self::GateHash => LadderEntry { run: pass_tier3_gate_hash, triggers: DELTA_ALL },
            Self::Fl => LadderEntry { run: pass_tier3_fl_probe, triggers: DELTA_MONOTONE },
            Self::Fl1 => LadderEntry { run: pass_tier3_fl_depth1, triggers: DELTA_MONOTONE },
            Self::Dl => LadderEntry { run: pass_tier3_fl_double_lookahead, triggers: DELTA_MONOTONE },
            Self::Vivify => LadderEntry { run: pass_tier3_vivify, triggers: DELTA_MONOTONE },
            Self::HbrSub => LadderEntry { run: pass_tier3_hbr_subsumption, triggers: DELTA_MONOTONE },
            Self::ProbeHbr => LadderEntry { run: pass_tier3_probe_hbr, triggers: DELTA_MONOTONE },
            Self::Ple => LadderEntry { run: pass_tier3_ple, triggers: DELTA_ALL },
            Self::Autarky => LadderEntry { run: pass_tier3_autarky, triggers: DELTA_ALL },
            Self::Bve => LadderEntry { run: pass_tier3_bve, triggers: DELTA_ALL },
            Self::Bce => LadderEntry { run: pass_tier3_bce, triggers: DELTA_ALL },
            Self::Cpr => LadderEntry { run: pass_tier3_cpr, triggers: DELTA_ALL },
            Self::Horn => LadderEntry { run: pass_tier4_schaefer_horn, triggers: DELTA_ALL },
        }
    }
}

/// Fixed-size, `Copy`, zero-allocation execution order for `REDUCE_LADDER`.
/// Invariant: `len >= 1` and `passes[0] == PassId::T0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LadderSpec {
    passes: [PassId; MAX_LADDER_LEN],
    len: usize,
}

impl Default for LadderSpec {
    fn default() -> Self {
        Self::default_ladder()
    }
}

impl LadderSpec {
    pub const fn default_ladder() -> Self {
        let mut passes = [PassId::T0; MAX_LADDER_LEN];
        let default_seq: [PassId; 19] = [
            PassId::T0,
            PassId::OnewayFl,
            PassId::Xor,
            PassId::Amo,
            PassId::Amk,
            PassId::Tier2,
            PassId::OnewayBin,
            PassId::Ssr,
            PassId::GateHash,
            PassId::Fl,
            PassId::Vivify,
            PassId::HbrSub,
            PassId::ProbeHbr,
            PassId::Ple,
            PassId::Autarky,
            PassId::Bve,
            PassId::Bce,
            PassId::Cpr,
            PassId::Horn,
        ];
        let mut i = 0;
        while i < default_seq.len() {
            passes[i] = default_seq[i];
            i += 1;
        }
        Self {
            passes,
            len: default_seq.len(),
        }
    }

    /// Parses a comma-separated ladder spec (`"default"`, `"none"`, or pass names).
    /// Always pins `PassId::T0` at index 0.
    pub fn parse(spec: &str) -> Result<Self, String> {
        let trimmed = spec.trim();
        if trimmed.eq_ignore_ascii_case("default") {
            return Ok(Self::default_ladder());
        }
        let mut passes = [PassId::T0; MAX_LADDER_LEN];
        let mut len = 1usize; // Index 0 is always PassId::T0
        if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("none") {
            return Ok(Self { passes, len });
        }
        for tok in trimmed.split(',') {
            let t = tok.trim();
            if t.is_empty() {
                continue;
            }
            let pid = PassId::from_name(t).ok_or_else(|| {
                format!(
                    "Unknown ladder pass '{t}'. Valid passes: {} (or 'default' / 'none')",
                    PassId::VALID_NAMES
                )
            })?;
            if pid == PassId::T0 {
                continue; // Always pinned at index 0
            }
            if passes[..len].contains(&pid) {
                return Err(format!("Duplicate ladder pass '{}'", pid.name()));
            }
            if len >= MAX_LADDER_LEN {
                return Err(format!("Ladder exceeds max length {MAX_LADDER_LEN}"));
            }
            passes[len] = pid;
            len += 1;
        }
        Ok(Self { passes, len })
    }

    #[inline]
    pub fn as_slice(&self) -> &[PassId] {
        &self.passes[..self.len]
    }

    pub fn to_spec_string(&self) -> String {
        if *self == Self::default_ladder() {
            return "default".to_string();
        }
        if self.len <= 1 {
            return "none".to_string();
        }
        self.passes[1..self.len]
            .iter()
            .map(|p| p.name())
            .collect::<Vec<_>>()
            .join(",")
    }
}

/// Critical depth-5 binary-clause density (`alpha_2 = m_2 / n_active`) for the bounded
/// depth 1..6 wavefront failed-literal staircase.
pub const FL_FSS_CRITICAL_ALPHA2: f64 = 0.85;

/// Default finite-size-scaling (FSS) reach `R` for gating `PassId::Fl` in subcritical flat water:
/// `fl` runs iff `FL_FSS_CRITICAL_ALPHA2 * n_active - m_2 <= R`
/// (equivalently `alpha_2 >= 0.85 - R / n_active`).
pub const DEFAULT_FL_FSS_REACH: f64 = 75.0;

/// Finite-size-scaling (FSS) constant-reach gate for bounded depth 1..6 wavefront `fl`.
///
/// Returns `true` iff `reach` is `None` (gate disabled) or the formula's binary-clause
/// deficit below the depth-5 staircase threshold (`0.85 * n_active - m_2`) is at most
/// `reach` (default `75.0`). For small formulas where `0.85 * n_active <= reach`
/// (`n_active <= 88` at `reach = 75.0`), the gate always passes because the entire
/// formula sits within the reach of depth 1..6 `fl`.
/// Metric used by the FSS constant-reach `fl` gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum FlFssMetric {
    /// Raw binary-clause count `m2` (`0.85 * n - m2 <= R`).
    #[default]
    Raw,
    /// Directed Molloy-Reed estimate excluding one-polarity OR/AND definition edges.
    Effective,
}

impl FlFssMetric {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "raw" | "m2" => Ok(Self::Raw),
            "effective" | "eff" | "m2_eff" | "m2-eff" => Ok(Self::Effective),
            other => Err(format!("Invalid fl-metric '{other}'. Expected raw|effective")),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Raw => "raw",
            Self::Effective => "effective",
        }
    }
}

/// Filter the two defining binaries of a one-polarity OR output. The signed
/// pattern also recognizes AND by De Morgan. Counting those edges at the
/// inputs can create artificial cross terms even when z has none itself.
/// Keep other edges (including rewritten clauses and bipolar bridges).
/// This changes the heuristic only, never the CNF or the propagation graph.
pub fn effective_binary_count(f: &Formula) -> f64 { metered_binary_count(f,&mut Work::default()) }
pub(crate) fn metered_binary_count(f:&Formula,w:&mut Work)->f64{
    if !(0..f.num_clauses()).any(|cid| {w.word_ops+=1;f.clause(cid).len()==2}) {
        return 0.0;
    }
    w.bytes_copied+=24*(f.num_vars+1) as u64;
    let mut degree = vec![0usize; 2 * (f.num_vars + 1)];
    let mut occurrences = vec![0usize; f.num_vars + 1];
    let mut binaries = HashSet::new();
    for &l in f.unit_lits.iter().chain(&f.lit_slab) {
        w.literal_reads+=1;w.word_ops+=1;w.bytes_copied+=8;occurrences[lit_var(l)] += 1;
    }
    for cid in 0..f.num_clauses() {w.word_ops+=1;
        if let &[a, b] = f.clause(cid) {w.clause_scans+=1;w.literal_reads+=2;w.word_ops+=3;
            if lit_var(a) != lit_var(b) {
                degree[a as usize] += 1;
                degree[b as usize] += 1;
                w.hash_probe(1);
                binaries.insert(pack_bin(a, b));
            }
        }
    }
    let mut excluded = HashSet::new();
    for cid in 0..f.num_clauses() {w.word_ops+=1;
        if let &[a, b, c] = f.clause(cid) {w.clause_scans+=1;w.literal_reads+=3;
            for (nz, x, y) in [(a, b, c), (b, c, a), (c, a, b)] {
                w.word_ops+=4;let z = lit_neg(nz);
                if degree[nz as usize] != 0 || degree[z as usize] < 2 || lit_var(x) == lit_var(y) {
                    continue;
                }
                // (~z OR x OR y), (z OR ~x), (z OR ~y)
                let left = pack_bin(z, lit_neg(x));
                let right = pack_bin(z, lit_neg(y));
                w.hash_probe(1);
                if binaries.contains(&left) && { w.hash_probe(1); binaries.contains(&right) } {
                    w.hash_probe(1);
                    w.hash_probe(1);
                    excluded.extend([left, right]);
                    // A fresh unused output occurs only in this definition.
                    if occurrences[lit_var(z)] == 3 {
                        occurrences[lit_var(z)] = 0;
                    }
                }
            }
        }
    }
    let mut m2 = 0usize;
    for cid in 0..f.num_clauses() {w.word_ops+=1;
        if let &[a, b] = f.clause(cid) {w.clause_scans+=1;w.literal_reads+=2;w.word_ops+=3;
            if lit_var(a) == lit_var(b) {
                continue;
            }
            w.hash_probe(1);
            if excluded.contains(&pack_bin(a, b)) {
                degree[a as usize] -= 1;
                degree[b as usize] -= 1;
            } else {
                m2 += 1;
            }
        }
    }
    if m2 == 0 {
        return 0.0;
    }
    w.word_ops+=3*occurrences.len() as u64;let n = occurrences.iter().filter(|&&d| d != 0).count();
    let cross: f64 = degree.chunks_exact(2).map(|d| d[0] as f64 * d[1] as f64).sum();
    n as f64 * cross / m2 as f64
}

pub(crate) fn fl_passes_fss_gate_metered(
    f: &Formula,
    reach: Option<f64>,
    metric: FlFssMetric,
    w: &mut Work,
) -> bool {
    let Some(r) = reach else {
        return true;
    };
    let n = f.active_vars_metered(w);
    if n == 0 {
        return false;
    }
    let min_bins = FL_FSS_CRITICAL_ALPHA2 * (n as f64) - r;
    if min_bins <= 0.0 {
        return true;
    }
    match metric {
        FlFssMetric::Raw => {
            let mut m2 = 0usize;
            for cid in 0..f.num_clauses() {
                w.word_ops += 1;
                if f.clause(cid).len() == 2 {
                    m2 += 1;
                }
            }
            (m2 as f64) >= min_bins
        }
        FlFssMetric::Effective => metered_binary_count(f, w) >= min_bins,
    }
}

pub fn fl_passes_fss_gate_with_metric(f: &Formula, reach: Option<f64>, metric: FlFssMetric) -> bool {
    fl_passes_fss_gate_metered(f, reach, metric, &mut Work::default())
}

#[allow(dead_code)]
#[inline]
pub fn fl_passes_fss_gate(f: &Formula, reach: Option<f64>) -> bool {
    fl_passes_fss_gate_with_metric(f, reach, FlFssMetric::Raw)
}

#[derive(Clone, Copy, Debug)]
pub struct ReduceConfig {
    pub enable_oneway_bin: bool,
    pub enable_xor: bool,
    pub enable_amo: bool,
    pub enable_amk: bool,
    pub enable_tier2: bool,
    pub enable_ssr: bool,
    pub enable_gate_hash: bool,
    pub enable_vivify: bool,
    pub enable_fl_probe: bool,
    pub enable_cpr: bool,
    pub enable_hbr_sub: bool,
    pub enable_probe_hbr: bool,
    pub enable_autarky: bool,
    pub enable_bve: bool,
    pub enable_bce: bool,
    pub enable_horn: bool,
    pub max_rounds: usize,
    /// Execution order (and subset) of reduction passes (`PassId::T0` always pinned at index 0).
    pub ladder: LadderSpec,
    /// Optional early-exit active-variable threshold checked right after Tier 0 settles
    /// (`0` disables; used by RFS to hand sub-leaf cores directly to `bit_leaf_solve`).
    pub leaf_bailout: usize,
    /// Optional finite-size-scaling (FSS) reach `R` gating `PassId::Fl` via
    /// `0.85 * n_active - m_2 <= R` (`None` disables the gate).
    pub fl_fss_reach: Option<f64>,
    pub fl_fss_metric: FlFssMetric,
    /// Optional structured pass/stop trace context `(node_depth, profile_name)`.
    pub trace_context: Option<(usize, &'static str)>,
}

impl ReduceConfig {
    pub fn full() -> Self {
        Self {
            enable_oneway_bin: true,
            enable_xor: true,
            enable_amo: true,
            enable_amk: true,
            enable_tier2: true,
            enable_ssr: true,
            enable_gate_hash: true,
            enable_vivify: true,
            enable_fl_probe: true,
            enable_cpr: true,
            enable_hbr_sub: true,
            enable_probe_hbr: true,
            enable_autarky: true,
            enable_bve: true,
            enable_bce: true,
            enable_horn: true,
            max_rounds: 128,
            ladder: LadderSpec::default_ladder(),
            leaf_bailout: 0,
            fl_fss_reach: Some(DEFAULT_FL_FSS_REACH),
            fl_fss_metric: FlFssMetric::Raw,
            trace_context: None,
        }
    }

    pub fn in_tree(
        has_xor: bool,
        has_amo: bool,
        enable_horn: bool,
        enable_bve: bool,
        low_structure: bool,
    ) -> Self {
        Self {
            enable_oneway_bin: !low_structure,
            enable_xor: has_xor,
            enable_amo: has_amo,
            enable_amk: false,
            enable_tier2: has_xor || has_amo,
            enable_ssr: !low_structure,
            enable_gate_hash: false,
            enable_vivify: !low_structure,
            enable_fl_probe: true,
            enable_cpr: false,
            enable_hbr_sub: false,
            enable_probe_hbr: false,
            enable_autarky: true,
            enable_bve: enable_bve && !low_structure,
            enable_bce: false,
            enable_horn,
            max_rounds: 16,
            ladder: LadderSpec::default_ladder(),
            leaf_bailout: 0,
            fl_fss_reach: Some(DEFAULT_FL_FSS_REACH),
            fl_fss_metric: FlFssMetric::Raw,
            trace_context: None,
        }
    }

    /// Fast algebraic compiler profile (`--compile-fast`) designed as a front-end for
    /// downstream CDCL solvers (CaDiCaL, MiniSat, CryptoMiniSat5, Kissat):
    /// keeps full Tier-0 (UP/SCC/ELS), Tier-1 (XOR Gauss, AMO Packing, AM-k), Tier-2
    /// (Cross-Theory Schaefer Exchange), Gate Structural Hashing, PLE/Autarky, BVE, and
    /// Horn exits, while skipping heavy deep FL/DL/TL, vivification, SSR, and OnewayBin.
    pub fn compiler_algebraic() -> Self {
        Self {
            enable_oneway_bin: false,
            enable_xor: true,
            enable_amo: true,
            enable_amk: true,
            enable_tier2: true,
            enable_ssr: false,
            enable_gate_hash: true,
            enable_vivify: false,
            enable_fl_probe: false,
            enable_cpr: false,
            enable_hbr_sub: false,
            enable_probe_hbr: false,
            enable_autarky: true,
            enable_bve: true,
            enable_bce: false,
            enable_horn: true,
            max_rounds: 32,
            ladder: LadderSpec::default_ladder(),
            leaf_bailout: 0,
            fl_fss_reach: Some(DEFAULT_FL_FSS_REACH),
            fl_fss_metric: FlFssMetric::Raw,
            trace_context: None,
        }
    }

    #[inline]
    pub fn with_ladder(mut self, ladder: LadderSpec) -> Self {
        self.ladder = ladder;
        self
    }

    #[inline]
    pub fn with_leaf_bailout(mut self, limit: usize) -> Self {
        self.leaf_bailout = limit;
        self
    }

    #[inline]
    pub fn with_fl_fss_reach(mut self, reach: Option<f64>) -> Self {
        self.fl_fss_reach = reach;
        self
    }

    #[inline]
    pub fn with_fl_fss_metric(mut self, metric: FlFssMetric) -> Self {
        self.fl_fss_metric = metric;
        self
    }

    #[inline]
    pub fn with_trace_context(mut self, depth: usize, profile: &'static str) -> Self {
        self.trace_context = Some((depth, profile));
        self
    }
}

pub fn reduce_root_to_fixpoint(
    original: &Formula,
    bb: &Arc<GlobalBlackboard>,
) -> (ReduceOutcome, ReduceStats) {
    reduce_with_config(original, bb, ReduceConfig::full())
}

pub fn reduce_with_config(
    original: &Formula,
    bb: &Arc<GlobalBlackboard>,
    cfg: ReduceConfig,
) -> (ReduceOutcome, ReduceStats) {
    let mut scratch = ReduceScratch::new(original.num_vars);
    reduce_with_config_scratch(original, bb, cfg, &mut scratch)
}

/// Bitmask classifying how a ladder pass mutated `(ctx.cur, ctx.bb)`, used to skip
/// monotone passes when only clause deletions occurred.
type DeltaMask = u8;

const DELTA_UNITS_EQUIVS: DeltaMask = 1 << 0;
const DELTA_NEW_BINS: DeltaMask = 1 << 1;
const DELTA_SHRUNK_OR_ADDED: DeltaMask = 1 << 2;
const DELTA_DELETED: DeltaMask = 1 << 3;
const DELTA_MONOTONE: DeltaMask = DELTA_UNITS_EQUIVS | DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
const DELTA_ALL: DeltaMask = DELTA_MONOTONE | DELTA_DELETED;

/// Uniform return type for every pass in the Restart-to-Top reduction ladder.
/// To add a new algebraic rule: write `fn pass_my_rule(ctx: &mut ReduceCtx<'_>) -> RuleStep`
/// and register a `PassId` variant + `PassId::entry` mapping.
enum RuleStep {
    NoChange,
    Progress(DeltaMask),
    Sat(Vec<u8>),
    Unsat,
}

pub(crate) struct ReduceCtx<'a> {
    cur: Formula,
    orig_vars: usize,
    bb: &'a Arc<GlobalBlackboard>,
    undo: UndoStack,
    cfg: ReduceConfig,
    scratch: &'a mut ReduceScratch,
    stats: ReduceStats,
    xor: Option<WatchedXor>,
    amo: Option<WatchedAmo>,
}

struct LadderEntry {
    run: fn(&mut ReduceCtx<'_>) -> RuleStep,
    triggers: DeltaMask,
}

fn pass_tier0_up_scc(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    let ep_before = ctx.bb.epoch();
    let lits_before = ctx.cur.lit_slab.len();
    let cls_before = ctx.cur.num_clauses();
    let had_units = !ctx.cur.unit_lits.is_empty();
    match ctx.run_tier0_to_fixpoint() {
        Tier0Step::Unsat => RuleStep::Unsat,
        Tier0Step::Sat(m) => RuleStep::Sat(m),
        Tier0Step::Continue => {
            if ctx.bb.epoch() != ep_before
                || ctx.cur.lit_slab.len() != lits_before
                || ctx.cur.num_clauses() != cls_before
                || had_units
            {
                ctx.scratch.fl_probe.clear_cache();
                RuleStep::Progress(DELTA_ALL)
            } else {
                RuleStep::NoChange
            }
        }
    }
}

fn pass_tier0_oneway_fl(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_oneway_bin && !ctx.cfg.enable_fl_probe {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    match oneway_big_failed_literals(&ctx.cur, ctx.bb, &mut ctx.scratch.oneway) {
        Ok(units) => {
            ctx.stats.t0_oneway_units += units;
            if units > 0 || ctx.bb.epoch() != ep_before {
                return RuleStep::Progress(DELTA_UNITS_EQUIVS | DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED);
            }
            RuleStep::NoChange
        }
        Err(()) => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t0_oneway_fl_unsat");
            RuleStep::Unsat
        }
    }
}

fn pass_tier3_oneway_bin(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_oneway_bin {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    match oneway_binary_implication_reduce(&ctx.cur, ctx.bb, &mut ctx.scratch.oneway) {
        Ok(res) => {
            ctx.stats.t0_oneway_units += res.units;
            ctx.stats.t0_oneway_subsumed += res.subsumed;
            ctx.stats.t0_oneway_strengthened += res.strengthened;
            ctx.stats.t3_oneway_trd += res.trd_deleted;
            let bb_changed = res.units > 0 || ctx.bb.epoch() != ep_before;
            let mut delta: DeltaMask = 0;
            if bb_changed {
                delta |= DELTA_UNITS_EQUIVS | DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
            }
            if res.strengthened > 0 {
                delta |= DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
            }
            if res.subsumed > 0 || res.trd_deleted > 0 {
                delta |= DELTA_DELETED;
            }
            if let Some(next_f) = res.next_formula {
                ctx.cur = next_f;
                ctx.scratch.fl_probe.clear_cache();
                return RuleStep::Progress(if delta != 0 { delta } else { DELTA_DELETED });
            }
            if delta != 0 {
                return RuleStep::Progress(delta);
            }
            RuleStep::NoChange
        }
        Err(()) => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t3_oneway_bin_unsat");
            RuleStep::Unsat
        }
    }
}

fn pass_tier3_subsumption_ssr(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_ssr {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    let res = forward_subsumption_and_ssr(
        &ctx.cur,
        ctx.bb,
        &mut ctx.scratch.pos_occ,
        &mut ctx.scratch.neg_occ,
        &mut ctx.scratch.subsumption,
    );
    ctx.stats.t3_fwd_subsumed += res.subsumed;
    ctx.stats.t3_ssr_lits += res.ssr_lits;
    if res.unsat {
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_ssr_unsat");
        return RuleStep::Unsat;
    }
    let bb_changed = res.units > 0 || ctx.bb.epoch() != ep_before;
    let mut delta: DeltaMask = 0;
    if bb_changed {
        delta |= DELTA_UNITS_EQUIVS | DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
    }
    if res.ssr_lits > 0 {
        delta |= DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
    }
    if res.subsumed > 0 {
        delta |= DELTA_DELETED;
    }
    if let Some(next_f) = res.next_formula {
        ctx.cur = next_f;
        ctx.scratch.fl_probe.clear_cache();
        return RuleStep::Progress(if delta != 0 { delta } else { DELTA_DELETED });
    }
    if delta != 0 {
        return RuleStep::Progress(delta);
    }
    RuleStep::NoChange
}

fn pass_tier3_vivify(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_vivify {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    let res = vivify_clauses(&ctx.cur, ctx.bb, &mut ctx.scratch.vivify);
    ctx.stats.t3_vivify_at += res.at_deleted;
    ctx.stats.t3_vivify_lits += res.lits_dropped;
    if res.unsat {
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_vivify_unsat");
        return RuleStep::Unsat;
    }
    let bb_changed = res.units > 0 || ctx.bb.epoch() != ep_before;
    let mut delta: DeltaMask = 0;
    if bb_changed {
        delta |= DELTA_UNITS_EQUIVS | DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
    }
    if res.lits_dropped > 0 {
        delta |= DELTA_NEW_BINS | DELTA_SHRUNK_OR_ADDED;
    }
    if res.at_deleted > 0 {
        delta |= DELTA_DELETED;
    }
    if let Some(next_f) = res.next_formula {
        ctx.cur = next_f;
        ctx.scratch.fl_probe.clear_cache();
        return RuleStep::Progress(if delta != 0 { delta } else { DELTA_DELETED });
    }
    if delta != 0 {
        return RuleStep::Progress(delta);
    }
    RuleStep::NoChange
}

fn pass_tier1_xor(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    ctx.xor = None;
    if !ctx.cfg.enable_xor {
        ctx.stats.final_has_xor = false;
        return RuleStep::NoChange;
    }
    let mut xor = WatchedXor::from_formula(&ctx.cur);
    let mut xcur = 0usize;
    let mut bb_xors = Vec::new();
    ctx.bb.read_xors_since(&mut xcur, &mut bb_xors);
    for xc in bb_xors {
        let live = (0..(xc.k as usize)).all(|i| !ctx.scratch.eliminated_var[xc.vars[i] as usize]);
        if live {
            xor.add_xor_cut(xc);
        }
    }
    ctx.stats.final_has_xor = !xor.is_empty();
    if xor.is_empty() {
        ctx.stats.work += xor.work;
        return RuleStep::NoChange;
    }

    ctx.stats.t1_xor_runs += 1;
    let ep_before = ctx.bb.epoch();
    let mut trail = Trail::new(ctx.cur.num_vars);
    match xor.propagate(&mut trail) {
        PropResult::Conflict => {
            ctx.stats.work += xor.work;
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t1_xor_prop");
            return RuleStep::Unsat;
        }
        PropResult::SatModel(mut m) => {
            ctx.stats.work += xor.work;
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t1_xor_sat");
            return RuleStep::Sat(m);
        }
        PropResult::NoChange | PropResult::Enqueued => {}
    }
    let result = xor.run_gauss_exit(&mut trail, &ctx.cur.lit_slab, &ctx.cur.clause_offs, ctx.bb);
    ctx.stats.work += xor.work;
    match result {
        PropResult::Conflict => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t1_xor_gauss");
            return RuleStep::Unsat;
        }
        PropResult::SatModel(mut m) => {
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t1_xor_sat");
            return RuleStep::Sat(m);
        }
        PropResult::NoChange | PropResult::Enqueued => {}
    }
    for &u in &trail.lits {
        if ctx.bb.publish_unit(u) == PublishRes::GlobalUnsat {
            ctx.stats.solved_by = Some("t1_xor_unit_unsat");
            return RuleStep::Unsat;
        }
    }
    ctx.xor = Some(xor);
    if ctx.bb.epoch() != ep_before {
        ctx.stats.t1_xor_fires += 1;
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier1_amo(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    ctx.amo = None;
    if !ctx.cfg.enable_amo {
        ctx.stats.final_has_amo = false;
        return RuleStep::NoChange;
    }
    let mut amo = WatchedAmo::from_formula(&ctx.cur);
    ctx.stats.final_has_amo = !amo.is_empty();
    if amo.is_empty() && !has_binary_clauses(&ctx.cur, &mut ctx.stats.work) {
        ctx.stats.work += amo.work;
        return RuleStep::NoChange;
    }

    ctx.stats.t1_amo_runs += 1;
    let ep_before = ctx.bb.epoch();
    let mut trail = Trail::new(ctx.cur.num_vars);
    let result = amo.run_packing_exit(&mut trail, &ctx.cur.lit_slab, &ctx.cur.clause_offs);
    ctx.stats.work += amo.work;
    match result {
        PropResult::Conflict => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t1_amo_packing");
            return RuleStep::Unsat;
        }
        PropResult::SatModel(mut m) => {
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t1_amo_sat");
            return RuleStep::Sat(m);
        }
        PropResult::NoChange | PropResult::Enqueued => {}
    }
    for &u in &trail.lits {
        if ctx.bb.publish_unit(u) == PublishRes::GlobalUnsat {
            ctx.stats.solved_by = Some("t1_amo_unit_unsat");
            return RuleStep::Unsat;
        }
    }
    ctx.amo = Some(amo);
    if ctx.bb.epoch() != ep_before {
        ctx.stats.t1_amo_fires += 1;
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier1_amk(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    // Only extract Sinz / Totalizer AM-k counters at root while the blackboard stab buffer has room.
    if !ctx.cfg.enable_amk || !ctx.cfg.enable_tier2 || ctx.bb.stats_summary().4 >= BB_STAB_CAP {
        return RuleStep::NoChange;
    }
    match extract_amk_counters(&ctx.cur, ctx.bb, &mut ctx.stats.work) {
        Ok(cnt) => {
            ctx.stats.t1_amk_stabs += cnt;
            // Fall straight through to Tier 2 so newly published CardStabs are consumed immediately.
            RuleStep::NoChange
        }
        Err(()) => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t1_amk_unsat");
            RuleStep::Unsat
        }
    }
}

fn pass_tier2_cross_algebra(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_tier2 {
        return RuleStep::NoChange;
    }
    if ctx.xor.is_none() && ctx.amo.is_none() && ctx.bb.stats_summary().4 == 0 {
        return RuleStep::NoChange;
    }
    let empty_f = Formula {
        num_vars: 0,
        lit_slab: Vec::new(),
        clause_offs: vec![0],
        unit_lits: Vec::new(),
        unsat_on_load: false,
    };
    let xor_fallback;
    let xor_ref = match &ctx.xor {
        Some(x) => x,
        None => {
            xor_fallback = WatchedXor::from_formula(&empty_f);
            &xor_fallback
        }
    };
    let amo_fallback;
    let amo_ref = match &ctx.amo {
        Some(a) => a,
        None => {
            amo_fallback = WatchedAmo::from_formula(&empty_f);
            &amo_fallback
        }
    };

    ctx.stats.t2_runs += 1;
    let ep_before = ctx.bb.epoch();
    if run_tier2_cross_algebra(
        &ctx.cur,
        xor_ref,
        amo_ref,
        ctx.bb,
        &ctx.scratch.eliminated_var,
        &mut ctx.stats,
    )
    .is_err()
    {
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t2_cross_algebra");
        return RuleStep::Unsat;
    }
    if ctx.bb.epoch() != ep_before {
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier3_fl_probe(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_fl_probe {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    let res = fl_probe_in_tree(&ctx.cur, ctx.bb, &mut ctx.scratch.fl_probe);
    ctx.stats.t3_fl_units += res.failed_lits + res.backbone_units + res.cpr_units + res.dl_units;
    ctx.stats.t3_fl_equivs += res.equivs;
    ctx.stats.t3_fl_bins += res.hbr_bins + res.cpr_bins + res.dl_bins + res.c3_bins;
    if res.unsat {
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_fl_probe_unsat");
        return RuleStep::Unsat;
    }
    if let Some(mut m) = res.sat_model {
        ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
        ctx.stats.solved_by = Some(res.sat_kind.unwrap_or("t3_fl_wave_sat"));
        return RuleStep::Sat(m);
    }
    if ctx.bb.epoch() != ep_before {
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier3_fl_depth1(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_fl_probe {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    let res = fl_probe_depth1(&ctx.cur, ctx.bb, &mut ctx.scratch.fl_probe);
    ctx.stats.t3_fl_units += res.failed_lits + res.backbone_units + res.cpr_units + res.dl_units;
    ctx.stats.t3_fl_equivs += res.equivs;
    ctx.stats.t3_fl_bins += res.hbr_bins + res.cpr_bins + res.dl_bins + res.c3_bins;
    if res.unsat {
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_fl_probe_unsat");
        return RuleStep::Unsat;
    }
    if let Some(mut m) = res.sat_model {
        ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
        ctx.stats.solved_by = Some(res.sat_kind.unwrap_or("t3_fl_wave_sat"));
        return RuleStep::Sat(m);
    }
    if ctx.bb.epoch() != ep_before {
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier3_fl_double_lookahead(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_fl_probe {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    let res = fl_probe_double_lookahead(&ctx.cur, ctx.bb, &mut ctx.scratch.fl_probe);
    ctx.stats.t3_fl_units += res.failed_lits + res.backbone_units + res.cpr_units + res.dl_units;
    ctx.stats.t3_fl_equivs += res.equivs;
    ctx.stats.t3_fl_bins += res.hbr_bins + res.cpr_bins + res.dl_bins + res.c3_bins;
    if res.unsat {
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_fl_probe_unsat");
        return RuleStep::Unsat;
    }
    if let Some(mut m) = res.sat_model {
        ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
        ctx.stats.solved_by = Some(res.sat_kind.unwrap_or("t3_fl_wave_sat"));
        return RuleStep::Sat(m);
    }
    if ctx.bb.epoch() != ep_before {
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier3_hbr_subsumption(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_hbr_sub {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    let (next_formula, subsumed_cnt) =
        match binary_hyper_subsumption(&ctx.cur, ctx.bb, &mut ctx.stats.work) {
            Ok(res) => res,
            Err(()) => {
                ctx.bb.mark_unsat();
                ctx.stats.solved_by = Some("t3_hbr_sub_unsat");
                return RuleStep::Unsat;
            }
        };
    ctx.stats.t3_hbr_subsumed += subsumed_cnt;
    if subsumed_cnt > 0 || ctx.bb.epoch() != ep_before {
        ctx.cur = next_formula;
        ctx.scratch.fl_probe.clear_cache();
        return RuleStep::Progress(DELTA_ALL);
    }
    RuleStep::NoChange
}

fn pass_tier3_probe_hbr(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_probe_hbr {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    ctx.stats.work.word_ops += 1;
    let mut solver = Solver::new(&ctx.cur, Arc::clone(ctx.bb));
    ctx.stats.work.bytes_copied += ctx.cur.payload_bytes();
    let fold_solver_work = |stats: &mut ReduceStats, s: &Solver| {
        stats.work += s.cnf.work;
        stats.work += s.xor.work;
        stats.work += s.amo.work;
        stats.work += s.horn.work;
    };
    if solver.sync_blackboard().is_err() {
        fold_solver_work(&mut ctx.stats, &solver);
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_probe_sync_unsat");
        return RuleStep::Unsat;
    }
    match solver.propagate_cheap() {
        PropResult::Conflict => {
            fold_solver_work(&mut ctx.stats, &solver);
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t3_probe_prop_unsat");
            return RuleStep::Unsat;
        }
        PropResult::SatModel(mut m) => {
            fold_solver_work(&mut ctx.stats, &solver);
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t3_probe_sat");
            return RuleStep::Sat(m);
        }
        PropResult::NoChange | PropResult::Enqueued => {}
    }
    if probe_hbr_level0(&mut solver, &ctx.cur, ctx.bb, &mut ctx.stats).is_err() {
        fold_solver_work(&mut ctx.stats, &solver);
        ctx.bb.mark_unsat();
        ctx.stats.solved_by = Some("t3_probe_unsat");
        return RuleStep::Unsat;
    }
    fold_solver_work(&mut ctx.stats, &solver);
    if ctx.bb.epoch() != ep_before {
        return RuleStep::Progress(DELTA_MONOTONE);
    }
    RuleStep::NoChange
}

fn pass_tier3_gate_hash(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_gate_hash {
        return RuleStep::NoChange;
    }
    match gate_structural_hash(&ctx.cur, ctx.bb, ctx.scratch, &mut ctx.stats.work) {
        Ok(0) => RuleStep::NoChange,
        Ok(merged) => {
            ctx.stats.t3_gate_equivs += merged;
            RuleStep::Progress(DELTA_MONOTONE)
        }
        Err(()) => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t3_gate_hash_unsat");
            RuleStep::Unsat
        }
    }
}

fn pass_tier3_ple(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if let Some((next_f, ple_cnt)) =
        pure_literal_elim(&ctx.cur, &mut ctx.undo, ctx.scratch, &mut ctx.stats.work)
    {
        ctx.stats.t3_ple_vars += ple_cnt;
        ctx.cur = next_f;
        ctx.scratch.fl_probe.clear_cache();
        if ctx.cur.num_clauses() == 0 && ctx.cur.unit_lits.is_empty() {
            let mut m = vec![0u8; ctx.orig_vars + 1];
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t3_ple_sat");
            return RuleStep::Sat(m);
        }
        return RuleStep::Progress(DELTA_DELETED);
    }
    RuleStep::NoChange
}

fn pass_tier3_autarky(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_autarky {
        return RuleStep::NoChange;
    }
    if let Some((next_f, aut_cnt)) = polarity_autarky_elim(
        &ctx.cur,
        &mut ctx.undo,
        &mut ctx.scratch.eliminated_var,
        &mut ctx.scratch.pos_occ,
        &mut ctx.scratch.neg_occ,
        &mut ctx.scratch.autarky,
        &mut ctx.stats.work,
    ) {
        ctx.stats.t3_autarky_vars += aut_cnt;
        ctx.cur = next_f;
        ctx.scratch.fl_probe.clear_cache();
        if ctx.cur.num_clauses() == 0 && ctx.cur.unit_lits.is_empty() {
            let mut m = vec![0u8; ctx.orig_vars + 1];
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t3_autarky_sat");
            return RuleStep::Sat(m);
        }
        return RuleStep::Progress(DELTA_DELETED);
    }
    RuleStep::NoChange
}

fn pass_tier3_bve(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_bve {
        return RuleStep::NoChange;
    }
    match mass_bounded_var_elim(
        &ctx.cur,
        ctx.bb,
        &mut ctx.undo,
        ctx.scratch,
        &mut ctx.stats.work,
    ) {
        Ok(Some((next_f, bve_cnt, gate_bve_cnt))) => {
            ctx.stats.t3_bve_vars += bve_cnt;
            ctx.stats.t3_gate_bve_vars += gate_bve_cnt;
            ctx.cur = next_f;
            ctx.scratch.fl_probe.clear_cache();
            if ctx.cur.num_clauses() == 0 && ctx.cur.unit_lits.is_empty() {
                let mut m = vec![0u8; ctx.orig_vars + 1];
                ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
                ctx.stats.solved_by = Some("t3_bve_sat");
                return RuleStep::Sat(m);
            }
            RuleStep::Progress(DELTA_ALL)
        }
        Ok(None) => RuleStep::NoChange,
        Err(()) => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t3_bve_unsat");
            RuleStep::Unsat
        }
    }
}

fn pass_tier3_bce(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_bce {
        return RuleStep::NoChange;
    }
    let (next_f, bce_cnt) = blocked_clause_elim(&ctx.cur, &mut ctx.undo, &mut ctx.stats.work);
    if bce_cnt > 0 {
        ctx.stats.t3_bce_clauses += bce_cnt;
        ctx.cur = next_f;
        ctx.scratch.fl_probe.clear_cache();
        if ctx.cur.num_clauses() == 0 && ctx.cur.unit_lits.is_empty() {
            let mut m = vec![0u8; ctx.orig_vars + 1];
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t3_bce_sat");
            return RuleStep::Sat(m);
        }
        return RuleStep::Progress(DELTA_DELETED);
    }
    RuleStep::NoChange
}

fn pass_tier3_cpr(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_cpr {
        return RuleStep::NoChange;
    }
    let ep_before = ctx.bb.epoch();
    match cpr_emit_one_pr_binary(&ctx.cur, ctx.bb, &mut ctx.scratch.fl_probe) {
        Ok(bins) => {
            ctx.stats.t3_fl_bins += bins;
            if bins > 0 || ctx.bb.epoch() != ep_before {
                return RuleStep::Progress(DELTA_MONOTONE);
            }
            RuleStep::NoChange
        }
        Err(()) => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t3_cpr_unsat");
            RuleStep::Unsat
        }
    }
}

fn pass_tier4_schaefer_horn(ctx: &mut ReduceCtx<'_>) -> RuleStep {
    if !ctx.cfg.enable_horn {
        return RuleStep::NoChange;
    }
    ctx.stats.t4_horn_runs += 1;
    let n = ctx.cur.num_vars;
    ctx.scratch.horn.prepare_for_vars(n);
    // Ensure reusable trail is clean at level 0 (all unassigned).
    if !ctx.scratch.trail.lits.is_empty() {
        for &l in &ctx.scratch.trail.lits {
            let v = lit_var(l);
            ctx.scratch.trail.vals[v] = 0;
            ctx.scratch.trail.levels[v] = u32::MAX;
            ctx.scratch.trail.deps[v] = 0;
        }
        ctx.scratch.trail.lits.clear();
    }
    match ctx
        .scratch
        .horn
        .run_exit(&ctx.scratch.trail, &ctx.cur.lit_slab, &ctx.cur.clause_offs)
    {
        PropResult::Conflict => {
            ctx.bb.mark_unsat();
            ctx.stats.solved_by = Some("t4_horn_unsat");
            RuleStep::Unsat
        }
        PropResult::SatModel(mut m) => {
            ctx.undo.reconstruct(ctx.bb, ctx.orig_vars, &mut m);
            ctx.stats.solved_by = Some("t4_horn_sat");
            RuleStep::Sat(m)
        }
        PropResult::NoChange | PropResult::Enqueued => RuleStep::NoChange,
    }
}

#[inline]
fn finalize_reduce_stats(
    stats: &mut ReduceStats,
    cur: &Formula,
    reason: ReduceStopReason,
    trace_context: Option<(usize, &'static str)>,
) {
    stats.stop_reason = reason;
    stats.final_bins = (0..cur.num_clauses()).filter(|&i| cur.clause(i).len() == 2).count();
    stats.final_vars = cur.active_vars();
    stats.final_clauses = cur.num_clauses() + cur.unit_lits.len();
    stats.final_lits = cur.input_lits();
    if let Some((depth, profile)) = trace_context {
        eprintln!(
            "[reduce d={depth} prof={profile} stop={} rounds={} vars={}->{} cls={}->{} solved_by={}]",
            stats.stop_reason.as_str(),
            stats.rounds,
            stats.init_vars,
            stats.final_vars,
            stats.init_clauses,
            stats.final_clauses,
            stats.solved_by.unwrap_or("none"),
        );
    }
}

/// Returns whether `pid` is active under the current `ReduceConfig` and dynamic state.
/// Disabled passes short-circuit in O(1) before `run_metered_pass` or `pass_end` emission.
#[inline]
fn is_pass_active(
    pid: PassId,
    ctx: &mut ReduceCtx<'_>,
    obs: Option<&Arc<Observatory>>,
    node_path: &str,
) -> bool {
    match pid {
        PassId::T0 | PassId::Ple => true,
        PassId::OnewayFl => ctx.cfg.enable_oneway_bin || ctx.cfg.enable_fl_probe,
        PassId::Xor => {
            if !ctx.cfg.enable_xor {
                ctx.xor = None;
                ctx.stats.final_has_xor = false;
                false
            } else {
                true
            }
        }
        PassId::Amo => {
            if !ctx.cfg.enable_amo {
                ctx.amo = None;
                ctx.stats.final_has_amo = false;
                false
            } else {
                true
            }
        }
        PassId::Amk => {
            ctx.cfg.enable_amk && ctx.cfg.enable_tier2 && ctx.bb.stats_summary().4 < BB_STAB_CAP
        }
        PassId::Tier2 => {
            ctx.cfg.enable_tier2
                && (ctx.xor.is_some() || ctx.amo.is_some() || ctx.bb.stats_summary().4 > 0)
        }
        PassId::OnewayBin => ctx.cfg.enable_oneway_bin,
        PassId::Ssr => ctx.cfg.enable_ssr,
        PassId::GateHash => ctx.cfg.enable_gate_hash,
        PassId::Fl => {
            if !ctx.cfg.enable_fl_probe {
                return false;
            }
            let mut gate_work = Work::default();
            let open = fl_passes_fss_gate_metered(
                &ctx.cur,
                ctx.cfg.fl_fss_reach,
                ctx.cfg.fl_fss_metric,
                &mut gate_work,
            );
            ctx.stats.work += gate_work;
            if let Some(o) = obs {
                if !gate_work.is_zero() {
                    o.emit_work(node_path, "fl_fss_gate", &gate_work);
                }
            }
            open
        }
        PassId::Fl1 | PassId::Dl => ctx.cfg.enable_fl_probe,
        PassId::Vivify => ctx.cfg.enable_vivify,
        PassId::HbrSub => ctx.cfg.enable_hbr_sub,
        PassId::ProbeHbr => ctx.cfg.enable_probe_hbr,
        PassId::Autarky => ctx.cfg.enable_autarky,
        PassId::Bve => ctx.cfg.enable_bve,
        PassId::Bce => ctx.cfg.enable_bce,
        PassId::Cpr => ctx.cfg.enable_cpr,
        PassId::Horn => ctx.cfg.enable_horn,
    }
}

// The last T0 flush and normal rounds must have identical accounting semantics.
fn run_metered_pass(
    ctx: &mut ReduceCtx<'_>,
    pid: PassId,
    obs: Option<&Arc<Observatory>>,
    node_path: &str,
    node_depth: usize,
    profile: &'static str,
    base_cum_work: Work,
) -> (RuleStep, Option<FormulaSnap>) {
    let emit_pass = obs.is_some_and(|o| o.level() == ObsLevel::Passes);
    let before_snap = if emit_pass || ctx.cfg.trace_context.is_some() {
        Some(FormulaSnap::of(&ctx.cur))
    } else {
        None
    };
    let fl_work_before = ctx.scratch.fl_probe.work;
    let oneway_work_before = ctx.scratch.oneway.work;
    let sub_work_before = ctx.scratch.subsumption.work;
    let viv_work_before = ctx.scratch.vivify.work;
    let horn_work_before = ctx.scratch.horn.work;
    let work_before = ctx.stats.work;
    let ded_before = (ctx.stats.units_removed
        + ctx.stats.equivs_substituted
        + ctx.stats.t0_oneway_units
        + ctx.stats.t3_fl_units
        + ctx.stats.t3_fl_equivs
        + ctx.stats.t3_probe_units
        + ctx.stats.t3_probe_equivs) as u64;

    let step_res = (pid.entry().run)(ctx);

    // Fold exact fine-grained work from scratch-backed engines (FL, oneway BIG,
    // subsumption/SSR, vivify, Horn) alongside direct pass writers. Every active
    // pass must meter its own real work; silent linear-scan fallbacks are forbidden.
    ctx.stats.work += ctx.scratch.fl_probe.work.delta(&fl_work_before);
    ctx.stats.work += ctx.scratch.oneway.work.delta(&oneway_work_before);
    ctx.stats.work += ctx.scratch.subsumption.work.delta(&sub_work_before);
    ctx.stats.work += ctx.scratch.vivify.work.delta(&viv_work_before);
    ctx.stats.work += ctx.scratch.horn.work.delta(&horn_work_before);
    let work_delta = ctx.stats.work.delta(&work_before);
    assert!(
        !work_delta.is_zero(),
        "reduce pass {} executed without metering any work",
        pid.name()
    );

    if emit_pass {
        let obs_ref = obs.unwrap();
        let mut cum_work = base_cum_work;
        cum_work += ctx.stats.work;
        let after_snap = FormulaSnap::of(&ctx.cur);
        let ded_after = (ctx.stats.units_removed
            + ctx.stats.equivs_substituted
            + ctx.stats.t0_oneway_units
            + ctx.stats.t3_fl_units
            + ctx.stats.t3_fl_equivs
            + ctx.stats.t3_probe_units
            + ctx.stats.t3_probe_equivs) as u64;
        let (out_str, dmask) = match &step_res {
            RuleStep::NoChange => ("no_change", 0u8),
            RuleStep::Progress(d) => ("progress", *d),
            RuleStep::Sat(_) => ("sat", 0u8),
            RuleStep::Unsat => ("unsat", 0u8),
        };
        obs_ref.emit_pass_end(
            node_path,
            node_depth,
            profile,
            ctx.stats.rounds,
            pid.name(),
            dmask,
            out_str,
            &work_delta,
            &cum_work,
            before_snap.unwrap(),
            after_snap,
            ded_after.saturating_sub(ded_before),
        );
    } else if let Some(o) = obs {
        o.emit_work(node_path, pid.name(), &work_delta);
    }
    (step_res, before_snap)
}

pub fn reduce_with_config_scratch(
    original: &Formula,
    bb: &Arc<GlobalBlackboard>,
    cfg: ReduceConfig,
    scratch: &mut ReduceScratch,
) -> (ReduceOutcome, ReduceStats) {
    reduce_with_config_scratch_obs(original, bb, cfg, scratch, None, "", 0, "full", Work::default())
}

#[allow(clippy::too_many_arguments)]
pub fn reduce_with_config_scratch_obs(
    original: &Formula,
    bb: &Arc<GlobalBlackboard>,
    cfg: ReduceConfig,
    scratch: &mut ReduceScratch,
    obs: Option<&Arc<Observatory>>,
    node_path: &str,
    node_depth: usize,
    profile: &'static str,
    base_cum_work: Work,
) -> (ReduceOutcome, ReduceStats) {
    let mut ctx = match prepare_reduction(original, bb, cfg, scratch) {
        Ok(ctx) => ctx,
        Err(stats) => {
            if let Some(o) = obs { o.emit_work(node_path, "init", &stats.work); }
            return (ReduceOutcome::Unsat, stats);
        }
    };
    if let Some(o) = obs {
        o.emit_work(node_path, "clone", &ctx.stats.work);
    }

    // Per-pass pending delta masks: every pass starts eligible on round 1, and on restarts
    // monotone passes are skipped in O(1) when only clause deletions occurred.
    let ladder = ctx.cfg.ladder;
    let passes = ladder.as_slice();
    let num_passes = passes.len();
    let mut pending = [DELTA_ALL; MAX_LADDER_LEN];
    let mut stop_reason = ReduceStopReason::RoundLimit;

    'fixpoint: for _ in 0..cfg.max_rounds {
        ctx.stats.rounds += 1;
        for (idx, &pid) in passes.iter().enumerate() {
            let entry = pid.entry();
            if (pending[idx] & entry.triggers) != 0 {
                pending[idx] = 0;
                if !is_pass_active(pid, &mut ctx, obs, node_path) {
                    continue;
                }
                let (step_res, before_snap) = run_metered_pass(
                    &mut ctx, pid, obs, node_path, node_depth, profile, base_cum_work,
                );

                match step_res {
                    RuleStep::NoChange => {}
                    RuleStep::Progress(delta) => {
                        if let (Some((depth, prof)), Some(bs)) = (cfg.trace_context, before_snap) {
                            let v1 = ctx.cur.active_vars();
                            let c1 = ctx.cur.num_clauses() + ctx.cur.unit_lits.len();
                            eprintln!(
                                "[reduce d={depth} prof={prof} r={} pass={} delta={} vars={}->{} cls={}->{}]",
                                ctx.stats.rounds,
                                pid.name(),
                                delta,
                                bs.vars,
                                v1,
                                bs.clauses,
                                c1
                            );
                        }
                        if idx == 0 {
                            // Tier 0 already iterated to its own fixpoint; notify downstream passes
                            // and continue down the ladder without re-entering Tier 0.
                            for p in &mut pending[1..num_passes] {
                                *p |= delta;
                            }
                        } else {
                            for p in &mut pending[..num_passes] {
                                *p |= delta;
                            }
                            continue 'fixpoint;
                        }
                    }
                    RuleStep::Sat(m) => {
                        finalize_reduce_stats(
                            &mut ctx.stats,
                            &ctx.cur,
                            ReduceStopReason::TerminalSat,
                            cfg.trace_context,
                        );
                        return (ReduceOutcome::Sat(m), ctx.stats);
                    }
                    RuleStep::Unsat => {
                        finalize_reduce_stats(
                            &mut ctx.stats,
                            &ctx.cur,
                            ReduceStopReason::TerminalUnsat,
                            cfg.trace_context,
                        );
                        return (ReduceOutcome::Unsat, ctx.stats);
                    }
                }
            }
            // Early handoff to SWAR bit-parallel leaf solver once Tier 0 is clean:
            // never spend heavy DL/TL/Vivify/BVE budgets on sub-leaf cores.
            if idx == 0 && cfg.leaf_bailout > 0 {
                let mut check_work = Work::default();
                let active = ctx.cur.active_vars_metered(&mut check_work);
                ctx.stats.work += check_work;
                if let Some(o) = obs {
                    if !check_work.is_zero() {
                        o.emit_work(node_path, "leaf_bailout_check", &check_work);
                    }
                }
                if active <= cfg.leaf_bailout {
                    stop_reason = ReduceStopReason::LeafBailout;
                    break 'fixpoint;
                }
            }
        }
        stop_reason = ReduceStopReason::Fixpoint;
        break;
    }

    // Flush any final-round blackboard publications onto `ctx.cur` and `ctx.undo`
    // only if `'fixpoint` exited via `max_rounds` with pending Tier 0 work.
    if (pending[0] & PassId::T0.entry().triggers) != 0 {
        let (step, _) = run_metered_pass(
            &mut ctx, PassId::T0, obs, node_path, node_depth, profile, base_cum_work,
        );
        match step {
            RuleStep::Unsat => {
                finalize_reduce_stats(
                    &mut ctx.stats,
                    &ctx.cur,
                    ReduceStopReason::TerminalUnsat,
                    cfg.trace_context,
                );
                return (ReduceOutcome::Unsat, ctx.stats);
            }
            RuleStep::Sat(m) => {
                finalize_reduce_stats(
                    &mut ctx.stats,
                    &ctx.cur,
                    ReduceStopReason::TerminalSat,
                    cfg.trace_context,
                );
                return (ReduceOutcome::Sat(m), ctx.stats);
            }
            RuleStep::NoChange | RuleStep::Progress(_) => {}
        }
    }

    finalize_reduce_stats(&mut ctx.stats, &ctx.cur, stop_reason, cfg.trace_context);
    (ReduceOutcome::Reduced(ctx.cur, ctx.undo), ctx.stats)
}

#[inline]
fn has_binary_clauses(f: &Formula, work: &mut Work) -> bool {
    for cid in 0..f.num_clauses() {
        work.word_ops += 1;
        if f.clause(cid).len() == 2 {
            return true;
        }
    }
    false
}

/// Records newly committed `GlobalBlackboard` units & equivalences onto `UndoStack` in
/// descending variable order so reverse replay applies them in ascending acyclic order.
fn record_new_bb_elims(
    bb: &GlobalBlackboard,
    num_vars: usize,
    recorded_bb: &mut [bool],
    undo: &mut UndoStack,
) {
    for v in (1..=num_vars).rev() {
        if recorded_bb[v] {
            continue;
        }
        let lp = lit_pos(v);
        let ev = bb.eval_lit(lp);
        if ev != 0 {
            recorded_bb[v] = true;
            undo.push(UndoOp::SetLit(if ev > 0 { lp } else { lit_neg(lp) }));
        } else {
            let rep = bb.find_equiv_rep(lp);
            if lit_var(rep) < v {
                recorded_bb[v] = true;
                undo.push(UndoOp::CopyEquiv { var: v, rep });
            }
        }
    }
}

/// Pure Literal Elimination (PLE): strictly shrinks formula by assigning any variable
/// that occurs in only one polarity across all active clauses.
fn pure_literal_elim(
    f: &Formula,
    undo: &mut UndoStack,
    scratch: &mut ReduceScratch,
    work: &mut Work,
) -> Option<(Formula, usize)> {
    let n = f.num_vars;
    work.word_ops += 1;
    scratch.ensure_vars(n);
    scratch.seen_pos[..=n].fill(false);
    scratch.seen_neg[..=n].fill(false);
    work.bytes_copied += (2 * (n + 1)) as u64;
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        work.clause_scans += 1;
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            let v = lit_var(l);
            if lit_is_neg(l) {
                scratch.seen_neg[v] = true;
            } else {
                scratch.seen_pos[v] = true;
            }
        }
    }

    scratch.is_pure[..=n].fill(0);
    work.word_ops += n as u64;
    let mut pure_cnt = 0usize;
    for v in 1..=n {
        if scratch.seen_pos[v] && !scratch.seen_neg[v] {
            scratch.is_pure[v] = 1;
            scratch.eliminated_var[v] = true;
            undo.push(UndoOp::SetLit(lit_pos(v)));
            pure_cnt += 1;
        } else if scratch.seen_neg[v] && !scratch.seen_pos[v] {
            scratch.is_pure[v] = -1;
            scratch.eliminated_var[v] = true;
            undo.push(UndoOp::SetLit(lit_neg(lit_pos(v))));
            pure_cnt += 1;
        }
    }
    if pure_cnt == 0 {
        return None;
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(f.num_clauses() + 1);
    clause_offs.push(0);
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        work.clause_scans += 1;
        let mut sat = false;
        for &l in cl {
            work.literal_reads += 1;
            if scratch.is_pure[lit_var(l)] != 0 {
                sat = true;
                break;
            }
        }
        if !sat {
            work.literal_writes += cl.len() as u64;
            work.bytes_copied += 4;
            lit_slab.extend_from_slice(cl);
            clause_offs.push(lit_slab.len() as u32);
        }
    }

    Some((
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        },
        pure_cnt,
    ))
}

/// Strictly Mass-Non-Increasing Bounded Variable Elimination (BVE / exact Davis-Putnam):
/// Strictly mass-non-increasing functional variable elimination (BVE):
/// Eliminates `v` ONLY when it has an exact functional/substitution witness:
/// 1. Binary-side substitution (`is_bin_sub`): one polarity occurs in a single binary clause
///    `(v \/ a)` or `(~v \/ a)` (zero clause-width widening, preserves 1-separators).
/// 2. Functional gate definition (`detect_gate`: `AND/OR/XOR2/ITE`) with restricted resolution
///    `(def_pos x ext_neg) U (ext_pos x def_neg)`, protected lazily against eliminating cut-vertices.
/// Always enforces strict `new_lits <= old_lits && new_clauses <= old_clauses` (zero blowup,
/// strictly O(L) memory, exact witness lifting on `UndoStack`).
fn mass_bounded_var_elim(
    f: &Formula,
    bb: &GlobalBlackboard,
    undo: &mut UndoStack,
    scratch: &mut ReduceScratch,
    work: &mut Work,
) -> Result<Option<(Formula, usize, usize)>, ()> {
    let n = f.num_vars;
    let m = f.num_clauses();
    work.word_ops += 1;
    if m == 0 || m > 32_768 {
        return Ok(None);
    }

    scratch.ensure_vars(n);
    for v in 1..=n {
        scratch.pos_occ[v].clear();
        scratch.neg_occ[v].clear();
    }
    for cid in 0..m {
        let cl = f.clause(cid);
        work.clause_scans += 1;
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            let v = lit_var(l);
            work.bytes_copied += 8;
            if lit_is_neg(l) {
                scratch.neg_occ[v].push(cid);
            } else {
                scratch.pos_occ[v].push(cid);
            }
        }
    }

    if scratch.deleted.len() < m {
        scratch.deleted.resize(m, false);
    }
    scratch.deleted[..m].fill(false);
    scratch.touched_var[..=n].fill(false);
    work.bytes_copied += (m + n + 1) as u64;
    let check_cuts = n >= 8;
    let mut cuts_computed = false;
    let mut new_clauses: Vec<Vec<Lit>> = Vec::new();
    let mut elim_cnt = 0usize;
    let mut gate_elim_cnt = 0usize;

    for v in 1..=n {
        work.word_ops += 1;
        if scratch.touched_var[v] {
            continue;
        }
        scratch.pos_live.clear();
        work.word_ops += scratch.pos_occ[v].len() as u64;
        for &c in &scratch.pos_occ[v] {
            if !scratch.deleted[c] {
                scratch.pos_live.push(c);
            }
        }
        scratch.neg_live.clear();
        work.word_ops += scratch.neg_occ[v].len() as u64;
        for &c in &scratch.neg_occ[v] {
            if !scratch.deleted[c] {
                scratch.neg_live.push(c);
            }
        }
        if scratch.pos_live.is_empty() || scratch.neg_live.is_empty() {
            continue;
        }
        // 1. Unbounded-degree binary-side substitution: when one polarity occurs in a single binary
        //    clause `(v \/ a)` or `(~v \/ a)`, eliminating `v` substitutes `a` into every opposite
        //    clause, strictly decreasing both clause count and literal count without widening!
        let is_bin_sub = (scratch.pos_live.len() == 1 && f.clause(scratch.pos_live[0]).len() == 2)
            || (scratch.neg_live.len() == 1 && f.clause(scratch.neg_live[0]).len() == 2);
        if !is_bin_sub && (scratch.pos_live.len() > 16 || scratch.neg_live.len() > 16) {
            continue;
        }

        // 2. Functional gate definition (`AND/OR/XOR2/ITE`). Blind non-gate cross-product BVE is
        //    intentionally excluded because 3+3 -> 4+ clause widening degrades UP/BIG percolation.
        let gate = if is_bin_sub {
            None
        } else {
            detect_gate(v, f, &scratch.pos_live, &scratch.neg_live, work)
        };
        if !is_bin_sub && gate.is_none() {
            continue;
        }
        // Lazily protect nontrivial articulation cut-vertices from gate elimination (binary
        // substitution already preserves 1-separators by contracting the bridge edge onto `a`).
        if check_cuts && !is_bin_sub {
            if !cuts_computed {
                scratch.art.compute_cut_balance(f, work);
                cuts_computed = true;
            }
            if scratch.art.min_side(v) >= 3 {
                continue;
            }
        }

        let old_clauses = scratch.pos_live.len() + scratch.neg_live.len();
        work.word_ops += old_clauses as u64;
        let old_lits: usize = scratch.pos_live.iter().map(|&c| f.clause(c).len()).sum::<usize>()
            + scratch.neg_live.iter().map(|&c| f.clause(c).len()).sum::<usize>();

        let mut resolvents: Vec<Vec<Lit>> = Vec::new();
        let mut new_lits = 0usize;
        let mut exceeded = false;

        let mut try_resolve_pair = |pc: usize, nc: usize, res_buf: &mut Vec<Lit>, work: &mut Work| -> Result<bool, ()> {
            let pcl = f.clause(pc);
            let ncl = f.clause(nc);
            work.clause_jumps += 2;
            work.literal_reads += (pcl.len() + ncl.len()) as u64;
            res_buf.clear();
            for &l in pcl {
                if lit_var(l) != v {
                    res_buf.push(l);
                }
            }
            for &l in ncl {
                if lit_var(l) != v {
                    res_buf.push(l);
                }
            }
            work.sort_work(res_buf.len(), 4);
            res_buf.sort_unstable();
            res_buf.dedup();
            work.word_ops += res_buf.len() as u64;
            let is_taut = res_buf
                .windows(2)
                .any(|w| lit_var(w[0]) == lit_var(w[1]) && w[0] != w[1]);
            if is_taut {
                return Ok(true);
            }
            if res_buf.is_empty() {
                return Err(()); // Exact UNSAT via resolution!
            }
            new_lits += res_buf.len();
            if new_lits > old_lits || resolvents.len() + 1 > old_clauses {
                return Ok(false);
            }
            work.bytes_copied += (res_buf.len() * 4) as u64;
            resolvents.push(res_buf.clone());
            Ok(true)
        };

        if let Some(ref g) = gate {
            // Gate-aware restricted resolution: ONLY (def_pos x ext_neg) U (ext_pos x def_neg).
            'g_outer1: for &pc in &g.def_pos {
                for &nc in &scratch.neg_live {
                    if g.def_neg.contains(&nc) {
                        continue;
                    }
                    if !try_resolve_pair(pc, nc, &mut scratch.res_buf, work)? {
                        exceeded = true;
                        break 'g_outer1;
                    }
                }
            }
            if !exceeded {
                'g_outer2: for &pc in &scratch.pos_live {
                    if g.def_pos.contains(&pc) {
                        continue;
                    }
                    for &nc in &g.def_neg {
                        if !try_resolve_pair(pc, nc, &mut scratch.res_buf, work)? {
                            exceeded = true;
                            break 'g_outer2;
                        }
                    }
                }
            }
        } else {
            // Binary-side substitution: pos_live x neg_live (one side is a single binary clause).
            'outer: for pi in 0..scratch.pos_live.len() {
                let pc = scratch.pos_live[pi];
                for ni in 0..scratch.neg_live.len() {
                    let nc = scratch.neg_live[ni];
                    if !try_resolve_pair(pc, nc, &mut scratch.res_buf, work)? {
                        exceeded = true;
                        break 'outer;
                    }
                }
            }
        }

        if exceeded {
            continue;
        }

        // Commit elimination of `v`: mark all neighboring vars touched so batch stays independent.
        scratch.eliminated_var[v] = true;
        let mut saved_pos: Vec<Vec<Lit>> = Vec::with_capacity(scratch.pos_live.len());
        for pi in 0..scratch.pos_live.len() {
            let pc = scratch.pos_live[pi];
            scratch.deleted[pc] = true;
            let save_for_undo = match &gate {
                Some(g) => g.def_pos.contains(&pc),
                None => true,
            };
            let mut without_v = if save_for_undo { Vec::new() } else { Vec::new() };
            let cl = f.clause(pc);
            work.clause_jumps += 1;
            work.literal_reads += cl.len() as u64;
            for &l in cl {
                let lv = lit_var(l);
                scratch.touched_var[lv] = true;
                if save_for_undo && lv != v {
                    without_v.push(l);
                }
            }
            if save_for_undo {
                work.bytes_copied += (without_v.len() * 4) as u64;
                saved_pos.push(without_v);
            }
        }
        if gate.is_some() {
            gate_elim_cnt += 1;
        }
        for ni in 0..scratch.neg_live.len() {
            let nc = scratch.neg_live[ni];
            scratch.deleted[nc] = true;
            let cl = f.clause(nc);
            work.clause_jumps += 1;
            work.literal_reads += cl.len() as u64;
            for &l in cl {
                scratch.touched_var[lit_var(l)] = true;
            }
        }
        undo.push(UndoOp::ElimVar {
            var: v,
            pos_clauses: saved_pos,
        });

        for rcl in resolvents {
            if rcl.len() == 1 {
                if bb.publish_unit(rcl[0]) == PublishRes::GlobalUnsat {
                    return Err(());
                }
            } else {
                new_clauses.push(rcl);
            }
        }
        elim_cnt += 1;
        // Cap per round so Tier 0 quickly compacts and exposes fresh simplifications.
        if elim_cnt >= 64 {
            break;
        }
    }

    if elim_cnt == 0 {
        return Ok(None);
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(m + new_clauses.len() + 1);
    clause_offs.push(0);
    for cid in 0..m {
        if !scratch.deleted[cid] {
            let cl = f.clause(cid);
            work.clause_scans += 1;
            work.literal_reads += cl.len() as u64;
            work.literal_writes += cl.len() as u64;
            work.bytes_copied += 4;
            lit_slab.extend_from_slice(cl);
            clause_offs.push(lit_slab.len() as u32);
        }
    }
    for cl in new_clauses {
        work.literal_writes += cl.len() as u64;
        work.bytes_copied += 4;
        lit_slab.extend_from_slice(&cl);
        clause_offs.push(lit_slab.len() as u32);
    }

    Ok(Some((
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        },
        elim_cnt,
        gate_elim_cnt,
    )))
}

/// Blocked Clause Elimination (BCE): strictly deletes any clause `C` containing a literal `l`
/// such that every clause `D` containing `~l` resolves tautologically with `C`.
fn blocked_clause_elim(f: &Formula, undo: &mut UndoStack, work: &mut Work) -> (Formula, usize) {
    let m = f.num_clauses();
    work.word_ops += 1;
    if m == 0 || m > 8192 {
        return (f.clone(), 0);
    }
    let num_lits = (f.num_vars + 1) * 2;
    let mut occ: Vec<Vec<usize>> = vec![Vec::new(); num_lits];
    for cid in 0..m {
        let cl = f.clause(cid);
        work.clause_scans += 1;
        work.literal_reads += cl.len() as u64;
        for &l in cl {
            work.bytes_copied += 8;
            occ[l as usize].push(cid);
        }
    }

    let mut deleted = vec![false; m];
    let mut mark = vec![0u32; num_lits];
    work.bytes_copied += (m + num_lits * 4) as u64;
    let mut ep = 0u32;
    let mut bce_cnt = 0usize;

    for cid in 0..m {
        if deleted[cid] {
            continue;
        }
        let cl = f.clause(cid);
        work.clause_scans += 1;
        work.literal_reads += cl.len() as u64;
        if cl.len() < 2 {
            continue;
        }
        ep += 1;
        for &l in cl {
            mark[l as usize] = ep;
        }

        let mut blocked_pivot = None;
        for &pivot in cl {
            let neg_p = lit_neg(pivot);
            // Skip high-degree literals to stay strictly near-linear time.
            if occ[neg_p as usize].len() > 16 {
                continue;
            }
            let mut all_taut = true;
            for &other_cid in &occ[neg_p as usize] {
                if deleted[other_cid] || other_cid == cid {
                    continue;
                }
                let ocl = f.clause(other_cid);
                work.clause_jumps += 1;
                let mut has_comp = false;
                for &ol in ocl {
                    work.literal_reads += 1;
                    if ol != neg_p && mark[lit_neg(ol) as usize] == ep {
                        has_comp = true;
                        break;
                    }
                }
                if !has_comp {
                    all_taut = false;
                    break;
                }
            }
            if all_taut {
                blocked_pivot = Some(pivot);
                break;
            }
        }

        if let Some(pivot) = blocked_pivot {
            deleted[cid] = true;
            work.bytes_copied += (cl.len() * 4) as u64;
            undo.push(UndoOp::BlockedClause {
                pivot,
                clause: cl.to_vec(),
            });
            bce_cnt += 1;
        }
    }

    if bce_cnt == 0 {
        return (f.clone(), 0);
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(m + 1);
    clause_offs.push(0);
    for cid in 0..m {
        if !deleted[cid] {
            let cl = f.clause(cid);
            work.clause_scans += 1;
            work.literal_reads += cl.len() as u64;
            work.literal_writes += cl.len() as u64;
            work.bytes_copied += 4;
            lit_slab.extend_from_slice(cl);
            clause_offs.push(lit_slab.len() as u32);
        }
    }

    (
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        },
        bce_cnt,
    )
}

mod normal;
use normal::prepare_reduction;
pub(crate) use normal::{normalize_with,ResidualCounts,SccMode};

/// Tier 2: Cross-Algebraic Pure-Entailment Closure (`BlackboardSpec.v` Sections 6 & 7).
fn run_tier2_cross_algebra(
    f: &Formula,
    xor: &WatchedXor,
    amo: &WatchedAmo,
    bb: &GlobalBlackboard,
    eliminated_var: &[bool],
    stats: &mut ReduceStats,
) -> Result<(), ()> {
    stats.work.word_ops += 1;
    let mut bin_set: HashSet<u64> = HashSet::new();
    let mut bins: Vec<(Lit, Lit)> = Vec::new();
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        stats.work.word_ops += 1;
        if cl.len() == 2 {
            stats.work.clause_scans += 1;
            stats.work.literal_reads += cl.len() as u64;
            let p = pack_bin(cl[0], cl[1]);
            stats.work.word_ops += 2;
            stats.work.hash_probe(1);
            if bin_set.insert(p) {
                stats.work.bytes_copied += 8;
                bins.push((cl[0], cl[1]));
            }
        }
    }

    // 2a. `wcard_comp_synth_xor`: Exact-One clauses (len 3..=8) => XorCut
    if !bins.is_empty() {
        for cid in 0..f.num_clauses() {
            let cl = f.clause(cid);
            stats.work.word_ops += 1;
            if cl.len() < 3 || cl.len() > 8 {
                continue;
            }
            stats.work.clause_scans += 1;
            stats.work.literal_reads += cl.len() as u64;
            let mut is_eo = true;
            'pairs: for i in 0..cl.len() {
                for j in (i + 1)..cl.len() {
                    stats.work.word_ops += 2;
                    stats.work.hash_probe(1);
                    if !amo.has_static_excl(cl[i], cl[j]) {
                        is_eo = false;
                        break 'pairs;
                    }
                }
            }
            if is_eo {
                let mut vars = [0u32; 8];
                let mut rhs = 1u8;
                for (i, &l) in cl.iter().enumerate() {
                    vars[i] = lit_var(l) as u32;
                    if lit_is_neg(l) {
                        rhs ^= 1;
                    }
                }
                let cut = XorCut::canonical(vars, cl.len(), rhs);
                match bb.publish_xor(cut) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => stats.t2_eo_xors += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }
    }

    let mut all_xors: Vec<(Vec<u32>, u8)> = Vec::new();
    for (vars, rhs) in xor.rows_iter() {
        stats.work.word_ops += vars.len() as u64;
        if vars.len() >= 2 && vars.iter().all(|&v| !eliminated_var[v as usize]) {
            stats.work.bytes_copied += (vars.len() * 4) as u64;
            all_xors.push((vars.to_vec(), rhs));
        }
    }
    {
        let mut xcur = 0usize;
        let mut bb_xors = Vec::new();
        bb.read_xors_since(&mut xcur, &mut bb_xors);
        for xc in bb_xors {
            stats.work.word_ops += xc.k as u64;
            if xc.k >= 2
                && (0..(xc.k as usize)).all(|i| !eliminated_var[xc.vars[i] as usize])
            {
                stats.work.bytes_copied += (xc.k as u64) * 4;
                all_xors.push((xc.vars[..(xc.k as usize)].to_vec(), xc.rhs & 1));
            }
        }
    }

    // 2b. `match_xor3_bin_sound`: XOR3 + Bin => 2 entailed Bins
    if !bin_set.is_empty() && !all_xors.is_empty() {
        for (vars, rhs) in &all_xors {
            if vars.len() != 3 {
                continue;
            }
            let r = *rhs & 1;
            let triples = [
                (vars[0] as usize, vars[1] as usize, vars[2] as usize),
                (vars[0] as usize, vars[2] as usize, vars[1] as usize),
                (vars[1] as usize, vars[2] as usize, vars[0] as usize),
            ];
            for (va, vb, vc) in triples {
                if va == vb || va == vc || vb == vc {
                    continue;
                }
                let la_opts = [lit_pos(va), lit_neg(lit_pos(va))];
                let lb_opts = [lit_pos(vb), lit_neg(lit_pos(vb))];
                for &la in &la_opts {
                    for &lb in &lb_opts {
                        stats.work.word_ops += 2;
                        stats.work.hash_probe(1);
                        if !bin_set.contains(&pack_bin(la, lb)) {
                            continue;
                        }
                        let r_prime = r ^ (lit_is_neg(la) as u8) ^ (lit_is_neg(lb) as u8);
                        let c_star = if r_prime != 0 {
                            lit_neg(lit_pos(vc))
                        } else {
                            lit_pos(vc)
                        };
                        for &(x, y) in &[(c_star, la), (c_star, lb)] {
                            stats.work.word_ops += 2;
                            let p = pack_bin(x, y);
                            stats.work.hash_probe(1);
                            if !bin_set.contains(&p) {
                                match bb.publish_bin(x, y) {
                                    PublishRes::GlobalUnsat => return Err(()),
                                    PublishRes::Published => stats.t2_xor3_bins += 1,
                                    PublishRes::AlreadyKnown => {}
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 2c & 2d. AMO Clique cross-domain rules
    let cliques = amo.cliques();
    if !cliques.is_empty() {
        let num_lits = (f.num_vars + 1) * 2;
        let mut lit_to_clq = vec![u32::MAX; num_lits];
        let mut var_to_clqs: Vec<Vec<(u32, Lit)>> = vec![Vec::new(); f.num_vars + 1];
        stats.work.bytes_copied += (num_lits * 4) as u64;
        for (qid, clq) in cliques.iter().enumerate() {
            stats.work.word_ops += clq.len() as u64;
            for &l in clq {
                lit_to_clq[l as usize] = qid as u32;
                var_to_clqs[lit_var(l)].push((qid as u32, l));
            }
        }

        for &(a, b) in &bins {
            stats.work.word_ops += 4;
            let qa = lit_to_clq[a as usize];
            let qb = lit_to_clq[b as usize];
            let qna = lit_to_clq[lit_neg(a) as usize];
            let qnb = lit_to_clq[lit_neg(b) as usize];

            if qa != u32::MAX && qa == qb && a != b {
                match bb.publish_equiv(a, lit_neg(b)) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => stats.t2_amo_bin_equivs += 1,
                    PublishRes::AlreadyKnown => {}
                }
                for &other in &cliques[qa as usize] {
                    stats.work.word_ops += 1;
                    if other != a && other != b {
                        match bb.publish_unit(lit_neg(other)) {
                            PublishRes::GlobalUnsat => return Err(()),
                            PublishRes::Published => stats.t2_amo_bin_units += 1,
                            PublishRes::AlreadyKnown => {}
                        }
                    }
                }
            }
            if qna != u32::MAX && qna == qb && lit_neg(a) != b {
                match bb.publish_unit(a) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => stats.t2_amo_bin_units += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
            if qa != u32::MAX && qa == qnb && a != lit_neg(b) {
                match bb.publish_unit(b) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => stats.t2_amo_bin_units += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }

        if !all_xors.is_empty() {
            let mut matched_lits: Vec<Lit> = Vec::new();
            for (vars, rhs) in &all_xors {
                if vars.len() < 2 {
                    continue;
                }
                let v0 = vars[0] as usize;
                if v0 >= var_to_clqs.len() {
                    continue;
                }
                for &(qid, _) in &var_to_clqs[v0] {
                    matched_lits.clear();
                    let mut lit_rhs = *rhs & 1;
                    let mut all_in_clq = true;
                    for &v_u32 in vars {
                        stats.work.word_ops += 2;
                        let v = v_u32 as usize;
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        if lit_to_clq[lp as usize] == qid {
                            matched_lits.push(lp);
                        } else if lit_to_clq[ln as usize] == qid {
                            matched_lits.push(ln);
                            lit_rhs ^= 1;
                        } else {
                            all_in_clq = false;
                            break;
                        }
                    }
                    if !all_in_clq {
                        continue;
                    }
                    if lit_rhs == 0 {
                        for &l in &matched_lits {
                            match bb.publish_unit(lit_neg(l)) {
                                PublishRes::GlobalUnsat => return Err(()),
                                PublishRes::Published => stats.t2_amo_xor_units += 1,
                                PublishRes::AlreadyKnown => {}
                            }
                        }
                    } else if matched_lits.len() < cliques[qid as usize].len() {
                        for &l in &cliques[qid as usize] {
                            stats.work.word_ops += matched_lits.len() as u64;
                            if !matched_lits.contains(&l) {
                                match bb.publish_unit(lit_neg(l)) {
                                    PublishRes::GlobalUnsat => return Err(()),
                                    PublishRes::Published => stats.t2_amo_xor_units += 1,
                                    PublishRes::AlreadyKnown => {}
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 2e. Full Weighted CardStab Algebra (BlackboardSpec.v Section 7a-7f):
    //   7a: Pairwise Overflow Binary (w1 + w2 > cap => ~l1 \/ ~l2)
    //   7b: CardStab + Bin => At-Least-One Bound Peeling & Implication Unit
    //   7c: CardStab + Odd-Parity XOR => Min-Weight Peeling
    //   7d: CardStab + XOR => Parity-Gap Bound Tightening
    //   7e: CardStab GCD Chvatal-Gomory Rounding
    //   7f: CardStab + Complement CardStab => GlobalUnsat / XOR Synthesis
    let mut scur = 0usize;
    let mut stabs = Vec::new();
    bb.read_stabs_since(&mut scur, &mut stabs);
    if !stabs.is_empty() {
        let mut normalized_stabs: Vec<(Vec<(Lit, u32)>, u32)> = Vec::with_capacity(stabs.len());

        for stab in &stabs {
            let mut active_terms: Vec<(Lit, u32)> = Vec::new();
            let mut cap = stab.cap;
            for &(raw_l, w) in &stab.terms {
                stats.work.word_ops += active_terms.len() as u64 + 2;
                if w == 0 {
                    continue;
                }
                let l = bb.find_equiv_rep(raw_l);
                let ev = bb.eval_lit(l);
                if ev > 0 {
                    if w > cap {
                        return Err(());
                    }
                    cap -= w;
                } else if ev == 0 {
                    // Merge duplicate literals (e.g. after ELS equivalence substitution)
                    if let Some((_, ew)) = active_terms.iter_mut().find(|(el, _)| *el == l) {
                        *ew = ew.saturating_add(w);
                    } else if let Some(pos) = active_terms.iter().position(|(el, _)| *el == lit_neg(l)) {
                        // Complementary pair `w1*l + w2*(~l)` spends `min(w1, w2)` unconditionally!
                        let (_, w2) = active_terms[pos];
                        let c = w.min(w2);
                        if c > cap {
                            return Err(());
                        }
                        cap -= c;
                        if w2 > c {
                            active_terms[pos].1 = w2 - c;
                        } else {
                            active_terms.swap_remove(pos);
                            if w > c {
                                active_terms.push((l, w - c));
                            }
                        }
                    } else {
                        active_terms.push((l, w));
                    }
                }
            }

            // 7b. CardStab + Bin: At-Least-One Bound Peeling & Implication Unit
            stats.work.word_ops += (bins.len() * (active_terms.len() + 1)) as u64;
            for &(a, b) in &bins {
                if let (Some(ia), Some(ib)) = (
                    active_terms.iter().position(|&(l, w)| l == a && w > 0),
                    active_terms.iter().position(|&(l, w)| l == b && w > 0),
                ) {
                    if ia != ib {
                        let c = active_terms[ia].1.min(active_terms[ib].1);
                        if c > cap {
                            return Err(()); // Exact UNSAT via wcard_bin_peel_sound!
                        }
                        cap -= c;
                        active_terms[ia].1 -= c;
                        active_terms[ib].1 -= c;
                    }
                }
                // `wcard_impl_bin_unit`: `(~l1 \/ l2)` with `l1, l2` in terms & `w1 + w2 > cap` => `~l1`
                if let (Some(i1), Some(i2)) = (
                    active_terms.iter().position(|&(l, w)| l == lit_neg(a) && w > 0),
                    active_terms.iter().position(|&(l, w)| l == b && w > 0),
                ) {
                    if i1 != i2 && active_terms[i1].1.saturating_add(active_terms[i2].1) > cap {
                        match bb.publish_unit(a) {
                            PublishRes::GlobalUnsat => return Err(()),
                            PublishRes::Published => stats.t2_stab_derived += 1,
                            PublishRes::AlreadyKnown => {}
                        }
                    }
                }
                if let (Some(i1), Some(i2)) = (
                    active_terms.iter().position(|&(l, w)| l == lit_neg(b) && w > 0),
                    active_terms.iter().position(|&(l, w)| l == a && w > 0),
                ) {
                    if i1 != i2 && active_terms[i1].1.saturating_add(active_terms[i2].1) > cap {
                        match bb.publish_unit(b) {
                            PublishRes::GlobalUnsat => return Err(()),
                            PublishRes::Published => stats.t2_stab_derived += 1,
                            PublishRes::AlreadyKnown => {}
                        }
                    }
                }
            }
            active_terms.retain(|&(_, w)| w > 0);

            // 7c & 7d. CardStab + XOR: Odd-Parity Min-Weight Peeling & Parity-Gap Tightening
            if !all_xors.is_empty() && !active_terms.is_empty() {
                let mut matched_idx: Vec<usize> = Vec::new();
                for (vars, rhs) in &all_xors {
                    if vars.len() < 2 {
                        continue;
                    }
                    matched_idx.clear();
                    let mut lit_rhs = *rhs & 1;
                    let mut all_in = true;
                    for &v_u32 in vars {
                        stats.work.word_ops += active_terms.len() as u64;
                        let v = v_u32 as usize;
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        if let Some(idx) = active_terms.iter().position(|&(l, w)| l == lp && w > 0) {
                            matched_idx.push(idx);
                        } else if let Some(idx) = active_terms.iter().position(|&(l, w)| l == ln && w > 0) {
                            matched_idx.push(idx);
                            lit_rhs ^= 1;
                        } else {
                            all_in = false;
                            break;
                        }
                    }
                    if !all_in {
                        continue;
                    }
                    // 7d. Parity-Gap Tightening (exact unit-weight cover):
                    if matched_idx.len() == active_terms.len()
                        && active_terms.iter().all(|&(_, w)| w == 1)
                        && ((cap & 1) as u8 != lit_rhs)
                    {
                        if cap == 0 {
                            return Err(()); // Exact UNSAT via wcard_xor_parity_gap_tighten!
                        }
                        cap -= 1;
                    }
                    // 7c. Odd-Parity Min-Weight Peeling:
                    if lit_rhs == 1 {
                        let min_w = matched_idx
                            .iter()
                            .map(|&idx| active_terms[idx].1)
                            .min()
                            .unwrap_or(0);
                        if min_w > 0 {
                            if min_w > cap {
                                return Err(()); // Exact UNSAT via wcard_xor_odd_peel_sound!
                            }
                            cap -= min_w;
                            for &idx in &matched_idx {
                                active_terms[idx].1 -= min_w;
                            }
                        }
                    }
                }
                active_terms.retain(|&(_, w)| w > 0);
            }

            // 7e. GCD Chvatal-Gomory Rounding
            let mut g = 0u32;
            stats.work.word_ops += active_terms.len() as u64;
            for &(_, w) in &active_terms {
                g = gcd_u32(g, w);
            }
            if g > 1 {
                cap /= g;
                for (_, w) in &mut active_terms {
                    *w /= g;
                }
            }

            // Unit overflow: `w > cap => ~l`
            for &(l, w) in &active_terms {
                if w > cap {
                    match bb.publish_unit(lit_neg(l)) {
                        PublishRes::GlobalUnsat => return Err(()),
                        PublishRes::Published => stats.t2_stab_derived += 1,
                        PublishRes::AlreadyKnown => {}
                    }
                }
            }

            // 7a. Pairwise Overflow Binary: `w1 + w2 > cap => (~l1 \/ ~l2)`
            if active_terms.len() <= 32 {
                for i in 0..active_terms.len() {
                    let (l1, w1) = active_terms[i];
                    for &(l2, w2) in &active_terms[(i + 1)..] {
                        stats.work.word_ops += 1;
                        if w1.saturating_add(w2) > cap {
                            let p = pack_bin(lit_neg(l1), lit_neg(l2));
                            stats.work.word_ops += 2;
                            stats.work.hash_probe(1);
                            if !bin_set.contains(&p) {
                                match bb.publish_bin(lit_neg(l1), lit_neg(l2)) {
                                    PublishRes::GlobalUnsat => return Err(()),
                                    PublishRes::Published => stats.t2_stab_derived += 1,
                                    PublishRes::AlreadyKnown => {}
                                }
                            }
                        }
                    }
                }
            }

            stats.work.sort_work(active_terms.len(), 8);
            active_terms.sort_unstable_by_key(|&(l, _)| lit_var(l));
            if !active_terms.is_empty() {
                normalized_stabs.push((active_terms, cap));
            }
        }

        // 7f. CardStab + Complement CardStab => GlobalUnsat / XOR Synthesis
        for i in 0..normalized_stabs.len() {
            let (ref t1, b1) = normalized_stabs[i];
            for j in (i + 1)..normalized_stabs.len() {
                let (ref t2, b2) = normalized_stabs[j];
                stats.work.word_ops += 1;
                if t1.len() != t2.len() {
                    continue;
                }
                let mut is_comp = true;
                let mut max_w = 0u32;
                let mut all_unit_w = true;
                for k in 0..t1.len() {
                    stats.work.word_ops += 1;
                    if t1[k].0 != lit_neg(t2[k].0) || t1[k].1 != t2[k].1 {
                        is_comp = false;
                        break;
                    }
                    max_w = max_w.saturating_add(t1[k].1);
                    if t1[k].1 != 1 {
                        all_unit_w = false;
                    }
                }
                if !is_comp {
                    continue;
                }
                if b1.saturating_add(b2) < max_w {
                    return Err(()); // Exact UNSAT via wcard_comp_unsat!
                }
                if all_unit_w && b1.saturating_add(b2) == max_w && t1.len() >= 2 && t1.len() <= 8 {
                    let mut vars = [0u32; 8];
                    let mut rhs = (b1 & 1) as u8;
                    for (idx, &(l, _)) in t1.iter().enumerate() {
                        vars[idx] = lit_var(l) as u32;
                        if lit_is_neg(l) {
                            rhs ^= 1;
                        }
                    }
                    let cut = XorCut::canonical(vars, t1.len(), rhs);
                    match bb.publish_xor(cut) {
                        PublishRes::GlobalUnsat => return Err(()),
                        PublishRes::Published => stats.t2_stab_derived += 1,
                        PublishRes::AlreadyKnown => {}
                    }
                }
            }
        }
    }

    Ok(())
}

#[inline]
fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Reconstructs a full model for the original variables from a reduced-formula model
/// by applying `GlobalBlackboard`'s units and acyclic `equiv_rep` table in ascending var order.
pub fn reconstruct_model(bb: &GlobalBlackboard, num_vars: usize, model: &mut [u8]) {
    for v in 1..=num_vars {
        let lp = lit_pos(v);
        let ev = bb.eval_lit(lp);
        if ev != 0 {
            model[v] = if ev > 0 { 1 } else { 0 };
        } else {
            let rep = bb.find_equiv_rep(lp);
            let rv = lit_var(rep);
            if rv < v {
                let rval = model[rv];
                model[v] = if lit_is_neg(rep) { 1 - rval } else { rval };
            }
        }
    }
}

/// Probe-based level-0 Hyper-Binary Resolution (HBR).
fn probe_hbr_level0(
    solver: &mut Solver,
    f: &Formula,
    bb: &Arc<GlobalBlackboard>,
    stats: &mut ReduceStats,
) -> Result<(), ()> {
    let n = solver.trail.num_vars;
    stats.work.word_ops += 1;
    if n > 2000 || solver.cnf.num_clauses() > 16_384 {
        return Ok(());
    }

    let mut existing_bins: HashSet<u64> = HashSet::new();
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        stats.work.word_ops += 1;
        if cl.len() == 2 {
            stats.work.clause_scans += 1;
            stats.work.literal_reads += cl.len() as u64;
            stats.work.word_ops += 2;
            stats.work.hash_probe(1);
            existing_bins.insert(pack_bin(cl[0], cl[1]));
        }
    }

    let mut cands: Vec<Lit> = Vec::with_capacity(64);
    stats.work.clause_scans += solver.cnf.num_clauses() as u64;
    stats.work.literal_reads += f.input_lits() as u64;
    stats.work.sort_work(n, 16);
    solver.brancher.top_k_candidates(
        &solver.trail,
        &solver.cnf.lit_slab,
        &solver.cnf.clause_offs,
        &solver.xor,
        solver.horn.best_flip(),
        64,
        &mut cands,
    );

    let num_lits = (n + 1) * 2;
    let mut pos_mark = vec![0u32; num_lits];
    stats.work.bytes_copied += (num_lits * 4) as u64;
    let mut ep = 0u32;
    let mut pos_lits: Vec<Lit> = Vec::new();
    let mut neg_lits: Vec<Lit> = Vec::new();

    for cand in cands {
        let v = lit_var(cand);
        if solver.trail.vals[v] != 0 {
            continue;
        }
        let lp = lit_pos(v);
        let ln = lit_neg(lp);
        let base_len = solver.trail.len();

        ep += 1;
        pos_lits.clear();
        let mut pos_conf = false;
        stats.work.trail_pushes += 1;
        if solver.trail.new_decision(lp).is_err() {
            pos_conf = true;
        } else {
            match solver.propagate_cheap() {
                PropResult::Conflict => pos_conf = true,
                PropResult::NoChange | PropResult::Enqueued | PropResult::SatModel(_) => {
                    for &l in &solver.trail.lits[(base_len + 1)..] {
                        pos_mark[l as usize] = ep;
                        pos_lits.push(l);
                    }
                    stats.work.word_ops += pos_lits.len() as u64;
                }
            }
        }
        stats.work.trail_pops += solver.trail.len().saturating_sub(base_len) as u64;
        solver.backtrack_to(0);

        if pos_conf {
            match bb.publish_unit(ln) {
                PublishRes::GlobalUnsat => return Err(()),
                PublishRes::Published => stats.t3_probe_units += 1,
                PublishRes::AlreadyKnown => {}
            }
            if solver.trail.enqueue(ln).is_err() {
                return Err(());
            }
            if matches!(solver.propagate_cheap(), PropResult::Conflict) {
                return Err(());
            }
            continue;
        }

        neg_lits.clear();
        let mut neg_conf = false;
        stats.work.trail_pushes += 1;
        if solver.trail.new_decision(ln).is_err() {
            neg_conf = true;
        } else {
            match solver.propagate_cheap() {
                PropResult::Conflict => neg_conf = true,
                PropResult::NoChange | PropResult::Enqueued | PropResult::SatModel(_) => {
                    for &l in &solver.trail.lits[(base_len + 1)..] {
                        neg_lits.push(l);
                    }
                    stats.work.word_ops += neg_lits.len() as u64;
                }
            }
        }
        stats.work.trail_pops += solver.trail.len().saturating_sub(base_len) as u64;
        solver.backtrack_to(0);

        if neg_conf {
            match bb.publish_unit(lp) {
                PublishRes::GlobalUnsat => return Err(()),
                PublishRes::Published => stats.t3_probe_units += 1,
                PublishRes::AlreadyKnown => {}
            }
            if solver.trail.enqueue(lp).is_err() {
                return Err(());
            }
            if matches!(solver.propagate_cheap(), PropResult::Conflict) {
                return Err(());
            }
            continue;
        }

        stats.work.word_ops += (neg_lits.len() * 2) as u64;
        for &u in &neg_lits {
            if pos_mark[u as usize] == ep {
                match bb.publish_unit(u) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => stats.t3_probe_units += 1,
                    PublishRes::AlreadyKnown => {}
                }
                if solver.trail.enqueue(u).is_err() {
                    return Err(());
                }
            } else if pos_mark[lit_neg(u) as usize] == ep {
                match bb.publish_equiv(lp, lit_neg(u)) {
                    PublishRes::GlobalUnsat => return Err(()),
                    PublishRes::Published => stats.t3_probe_equivs += 1,
                    PublishRes::AlreadyKnown => {}
                }
            }
        }

        let mut added = 0usize;
        for &u in &pos_lits {
            if added >= 4 {
                break;
            }
            stats.work.word_ops += 2;
            let p = pack_bin(ln, u);
            stats.work.hash_probe(1);
            if existing_bins.contains(&p) {
                continue;
            }
            match bb.publish_bin(ln, u) {
                PublishRes::GlobalUnsat => return Err(()),
                PublishRes::Published => {
                    stats.work.hash_probe(1);
                    existing_bins.insert(p);
                    stats.t3_probe_bins += 1;
                    added += 1;
                }
                PublishRes::AlreadyKnown => {}
            }
        }
        for &u in &neg_lits {
            if added >= 8 {
                break;
            }
            stats.work.word_ops += 2;
            let p = pack_bin(lp, u);
            stats.work.hash_probe(1);
            if existing_bins.contains(&p) {
                continue;
            }
            match bb.publish_bin(lp, u) {
                PublishRes::GlobalUnsat => return Err(()),
                PublishRes::Published => {
                    stats.work.hash_probe(1);
                    existing_bins.insert(p);
                    stats.t3_probe_bins += 1;
                    added += 1;
                }
                PublishRes::AlreadyKnown => {}
            }
        }
    }

    Ok(())
}

/// Mass-decreasing Binary Hyper-Resolution / Subsumption & Self-Subsuming Resolution (SSR).
fn binary_hyper_subsumption(
    f: &Formula,
    bb: &GlobalBlackboard,
    work: &mut Work,
) -> Result<(Formula, usize), ()> {
    let num_clauses = f.num_clauses();
    work.word_ops += 1;
    let mut bin_set: HashSet<u64> = HashSet::new();

    for cid in 0..num_clauses {
        let cl = f.clause(cid);
        work.word_ops += 1;
        if cl.len() == 2 {
            work.clause_scans += 1;
            work.literal_reads += cl.len() as u64;
            work.word_ops += 2;
            work.hash_probe(1);
            bin_set.insert(pack_bin(cl[0], cl[1]));
        }
    }

    let mut by_rest: BTreeMap<Vec<Lit>, Vec<(Lit, usize)>> = BTreeMap::new();
    for cid in 0..num_clauses {
        let cl = f.clause(cid);
        work.word_ops += 1;
        if cl.len() < 3 || cl.len() > 6 {
            continue;
        }
        work.clause_scans += 1;
        work.literal_reads += cl.len() as u64;
        for i in 0..cl.len() {
            let l = cl[i];
            let mut rest = Vec::with_capacity(cl.len() - 1);
            for (j, &x) in cl.iter().enumerate() {
                if j != i {
                    rest.push(x);
                }
            }
            work.tree_access_slice(by_rest.len(), rest.len() as u64);
            work.bytes_copied += ((cl.len() - 1) * 4 + 12) as u64;
            by_rest.entry(rest).or_default().push((l, cid));
        }
    }

    let mut deleted = vec![false; num_clauses];
    let mut new_clauses: Vec<Vec<Lit>> = Vec::new();
    let mut subsumed_cnt = 0usize;

    // Overlapping pairs compete for clauses. Visit remainders in canonical order.
    for (rest, entries) in by_rest {
        work.word_ops += 1;
        if entries.len() < 2 {
            continue;
        }
        let mut matched_pair = None;
        'outer: for i in 0..entries.len() {
            let (l1, cid1) = entries[i];
            if deleted[cid1] {
                continue;
            }
            for j in (i + 1)..entries.len() {
                let (l2, cid2) = entries[j];
                if deleted[cid2] || l1 == l2 {
                    continue;
                }
                work.word_ops += 2;
                let need_bin = pack_bin(lit_neg(l1), lit_neg(l2));
                if l1 == lit_neg(l2) || { work.hash_probe(1); bin_set.contains(&need_bin) } {
                    matched_pair = Some((cid1, cid2));
                    break 'outer;
                }
            }
        }
        if let Some((cid1, cid2)) = matched_pair {
            deleted[cid1] = true;
            deleted[cid2] = true;
            subsumed_cnt += 1;
            match rest.len() {
                0 => return Err(()),
                1 => {
                    if bb.publish_unit(rest[0]) == PublishRes::GlobalUnsat {
                        return Err(());
                    }
                }
                2 => {
                    let p = pack_bin(rest[0], rest[1]);
                    work.word_ops += 2;
                    work.hash_probe(1);
                    if !bin_set.contains(&p)
                        && bb.publish_bin(rest[0], rest[1]) == PublishRes::GlobalUnsat
                    {
                        return Err(());
                    }
                    new_clauses.push(rest);
                }
                _ => new_clauses.push(rest),
            }
        }
    }

    if subsumed_cnt == 0 {
        return Ok((f.clone(), 0));
    }

    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(num_clauses + 1);
    clause_offs.push(0);
    for cid in 0..num_clauses {
        if deleted[cid] {
            continue;
        }
        let cl = f.clause(cid);
        work.clause_scans += 1;
        work.literal_reads += cl.len() as u64;
        work.literal_writes += cl.len() as u64;
        work.bytes_copied += 4;
        lit_slab.extend_from_slice(cl);
        clause_offs.push(lit_slab.len() as u32);
    }
    for cl in new_clauses {
        work.literal_writes += cl.len() as u64;
        work.bytes_copied += 4;
        lit_slab.extend_from_slice(&cl);
        clause_offs.push(lit_slab.len() as u32);
    }

    Ok((
        Formula {
            num_vars: f.num_vars,
            lit_slab,
            clause_offs,
            unit_lits: Vec::new(),
            unsat_on_load: false,
        },
        subsumed_cnt,
    ))
}

/// Physical Unit Reduction + Equality Reduction (ELS) over `Formula` using `GlobalBlackboard`.
fn unit_and_equiv_reduce(
    f: &Formula,
    bb: &GlobalBlackboard,
    scratch: &mut ReduceScratch,
    stats: &mut ReduceStats,
    resolve: bool,
    mut counts:Option<&mut ResidualCounts>,
) -> Result<Formula, ()> {
    let mut lit_slab = Vec::with_capacity(f.lit_slab.len());
    let mut clause_offs = Vec::with_capacity(f.num_clauses() + 1);
    clause_offs.push(0);
    stats.work.bytes_copied += 4;

    scratch.seen_bins.clear();
    let seen_bins = &mut scratch.seen_bins;
    let buf = &mut scratch.compact_buf;
    let eliminated_var = &scratch.eliminated_var;

    for cid in 0..f.num_clauses() {
        stats.work.clause_scans += 1;
        let cl = f.clause(cid);

        buf.clear();
        let mut sat = false;
        for &raw_l in cl {
            stats.work.literal_reads += 1;
            stats.work.word_ops += 2; // representative lookup and assignment test
            let rep = bb.find_equiv_rep(raw_l);
            if rep != raw_l {
                stats.equivs_substituted += 1;
            }
            let ev = bb.eval_lit(rep);
            if ev > 0 {
                sat = true;
                stats.units_removed += 1;
                break;
            } else if ev < 0 {
                stats.units_removed += 1;
                continue;
            } else {
                stats.work.bytes_copied += 4;
                buf.push(rep);
            }
        }
        if sat {
            continue;
        }
        // Deterministic comparison estimate, independent of Rust sort internals.
        let n = buf.len() as u64;
        stats.work.word_ops += n * (2 + n.max(1).next_power_of_two().ilog2() as u64);
        buf.sort_unstable();
        buf.dedup();
        if buf
            .windows(2)
            .any(|w| lit_var(w[0]) == lit_var(w[1]) && w[0] != w[1])
        {
            continue;
        }
        match buf.len() {
            0 => return Err(()),
            1 => {
                if bb.publish_unit(buf[0]) == PublishRes::GlobalUnsat {
                    return Err(());
                }
            }
            2 => {
                let (a, b) = (buf[0], buf[1]);
                let p = pack_bin(a, b);
                stats.work.word_ops += 2;
                stats.work.hash_probe(1);
                if seen_bins.insert(p) {
                    stats.work.bytes_copied += 8;
                    if resolve {
                        stats.work.word_ops += 3;
                        stats.work.hash_probe(1);
                        if seen_bins.contains(&pack_bin(lit_neg(a), lit_neg(b)))
                            && bb.publish_equiv(a, lit_neg(b)) == PublishRes::GlobalUnsat
                        {
                            return Err(());
                        }
                        stats.work.hash_probe(1);
                        if seen_bins.contains(&pack_bin(a, lit_neg(b)))
                            && bb.publish_unit(a) == PublishRes::GlobalUnsat
                        {
                            return Err(());
                        }
                        stats.work.hash_probe(1);
                        if seen_bins.contains(&pack_bin(lit_neg(a), b))
                            && bb.publish_unit(b) == PublishRes::GlobalUnsat
                        {
                            return Err(());
                        }
                    }
                    stats.work.literal_writes += buf.len() as u64;
                    if let Some(c)=counts.as_deref_mut(){c.observe(buf,&mut stats.work);}
                    lit_slab.extend_from_slice(buf);
                    stats.work.bytes_copied += 4;
                    clause_offs.push(lit_slab.len() as u32);
                }
            }
            _ => {
                stats.work.literal_writes += buf.len() as u64;
                if let Some(c)=counts.as_deref_mut(){c.observe(buf,&mut stats.work);}
                    lit_slab.extend_from_slice(buf);
                stats.work.bytes_copied += 4;
                clause_offs.push(lit_slab.len() as u32);
            }
        }
    }

    scratch.bb_bins.clear();
    let mut cur = 0usize;
    bb.read_bins_since(&mut cur, &mut scratch.bb_bins);
    stats.work.bytes_copied += 8 * scratch.bb_bins.len() as u64;
    for i in 0..scratch.bb_bins.len() {
        stats.work.literal_reads += 2;
        stats.work.word_ops += 4;
        let (raw_a, raw_b) = scratch.bb_bins[i];
        let a = bb.find_equiv_rep(raw_a);
        let b = bb.find_equiv_rep(raw_b);
        if eliminated_var[lit_var(a)] || eliminated_var[lit_var(b)] {
            continue;
        }
        if a == lit_neg(b) {
            continue;
        }
        let ea = bb.eval_lit(a);
        let eb = bb.eval_lit(b);
        if ea > 0 || eb > 0 {
            continue;
        }
        if ea < 0 && eb < 0 {
            return Err(());
        }
        if ea < 0 {
            if bb.publish_unit(b) == PublishRes::GlobalUnsat {
                return Err(());
            }
            continue;
        }
        if eb < 0 {
            if bb.publish_unit(a) == PublishRes::GlobalUnsat {
                return Err(());
            }
            continue;
        }
        if a == b {
            if bb.publish_unit(a) == PublishRes::GlobalUnsat {
                return Err(());
            }
            continue;
        }
        let p = pack_bin(a, b);
        stats.work.word_ops += 2;
        stats.work.hash_probe(1);
        if seen_bins.insert(p) {
            stats.work.bytes_copied += 8;
            if resolve {
                stats.work.word_ops += 3;
                stats.work.hash_probe(1);
                if seen_bins.contains(&pack_bin(lit_neg(a), lit_neg(b)))
                    && bb.publish_equiv(a, lit_neg(b)) == PublishRes::GlobalUnsat
                {
                    return Err(());
                }
                stats.work.hash_probe(1);
                if seen_bins.contains(&pack_bin(a, lit_neg(b)))
                    && bb.publish_unit(a) == PublishRes::GlobalUnsat
                {
                    return Err(());
                }
                stats.work.hash_probe(1);
                if seen_bins.contains(&pack_bin(lit_neg(a), b))
                    && bb.publish_unit(b) == PublishRes::GlobalUnsat
                {
                    return Err(());
                }
            }
            stats.work.literal_writes += 2;
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            if let Some(c)=counts.as_deref_mut(){c.observe(&[lo,hi],&mut stats.work);}
            lit_slab.push(lo);
            lit_slab.push(hi);
            stats.work.bytes_copied += 4;
            clause_offs.push(lit_slab.len() as u32);
        }
    }

    Ok(Formula {
        num_vars: f.num_vars,
        lit_slab,
        clause_offs,
        unit_lits: Vec::new(),
        unsat_on_load: false,
    })
}
