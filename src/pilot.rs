use std::io::{self, BufRead, Write};
use std::sync::Arc;
use std::time::Instant;

use crate::blackboard::GlobalBlackboard;
use crate::lit::{lit_from_dimacs, lit_is_neg, lit_neg, lit_pos, lit_to_dimacs, lit_var, Formula, Lit};
use crate::observatory::{formula_fingerprint, json_escape, FormulaSnap};
use crate::reduce::{
    fl_passes_fss_gate, reduce_with_config, LadderSpec, ReduceConfig, ReduceOutcome,
    FL_FSS_CRITICAL_ALPHA2,
};
use crate::rfs::{
    add_clause_to_formula, add_xor3_parity, preview_split_cubes, restrict_formula_lits,
    solve_rfs_parallel_obs, substitute_equiv, RfsConfig, SplitRule,
};
use crate::scheduler::SolveOutcome;

pub struct PilotConfig {
    pub leaf_limit: usize,
    pub fl_fss_reach: Option<f64>,
    pub json_mode: bool,
    pub start_label: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CubeCover {
    Exact,
    Imperfect { missing: usize, overlap: usize, total: usize },
    TooWide { num_vars: usize },
}

/// Checks whether `cubes` forms a complete, pairwise-disjoint partition of all truth assignments
/// over the variables appearing in `cubes` (exact brute-force check up to 12 distinct variables).
pub fn check_cube_partition_cover(cubes: &[Vec<Lit>]) -> CubeCover {
    let mut vars: Vec<usize> = Vec::new();
    for c in cubes {
        for &l in c {
            let v = lit_var(l);
            if !vars.contains(&v) {
                vars.push(v);
            }
        }
    }
    let k = vars.len();
    if k == 0 {
        return CubeCover::Imperfect { missing: 1, overlap: 0, total: 1 };
    }
    if k > 12 {
        return CubeCover::TooWide { num_vars: k };
    }
    // Precompute (mask, val) for each cube (skipping internally contradictory cubes).
    let mut masks: Vec<(u16, u16)> = Vec::with_capacity(cubes.len());
    for c in cubes {
        let mut mask = 0u16;
        let mut val = 0u16;
        let mut contra = false;
        for &l in c {
            let bit = vars.iter().position(|&v| v == lit_var(l)).unwrap();
            let bmask = 1u16 << bit;
            let bval = if lit_is_neg(l) { 0u16 } else { bmask };
            if (mask & bmask) != 0 && (val & bmask) != bval {
                contra = true;
                break;
            }
            mask |= bmask;
            val |= bval;
        }
        if !contra {
            masks.push((mask, val));
        }
    }
    let total = 1usize << k;
    let mut missing = 0usize;
    let mut overlap = 0usize;
    for a in 0..total {
        let au = a as u16;
        let mut hits = 0usize;
        for &(m, v) in &masks {
            if (au & m) == v {
                hits += 1;
            }
        }
        if hits == 0 {
            missing += 1;
        } else if hits > 1 {
            overlap += 1;
        }
    }
    if missing == 0 && overlap == 0 {
        CubeCover::Exact
    } else {
        CubeCover::Imperfect { missing, overlap, total }
    }
}

struct PilotFrame {
    formula: Formula,
    label: String,
    cum_ticks: u64,
    siblings: Vec<(String, Formula)>,
}

fn formula_metrics(f: &Formula, reach: Option<f64>) -> (FormulaSnap, f64, f64, f64, bool) {
    let snap = FormulaSnap::of(f);
    let n = snap.vars.max(1) as f64;
    let a_tot = snap.clauses as f64 / n;
    let a2 = snap.bins as f64 / n;
    let deficit = FL_FSS_CRITICAL_ALPHA2 * (snap.vars as f64) - (snap.bins as f64);
    let fl_open = fl_passes_fss_gate(f, reach);
    (snap, a_tot, a2, deficit, fl_open)
}

fn format_cube(cube: &[Lit]) -> String {
    let parts: Vec<String> = cube.iter().map(|&l| lit_to_dimacs(l).to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn format_cubes(cubes: &[Vec<Lit>]) -> String {
    let parts: Vec<String> = cubes.iter().map(|c| format_cube(c)).collect();
    parts.join(" | ")
}

fn format_cover(cov: CubeCover) -> String {
    match cov {
        CubeCover::Exact => "EXACT".to_string(),
        CubeCover::Imperfect { missing, overlap, total } => {
            format!("WARNING(missing={missing}/{total}, overlap={overlap}/{total})")
        }
        CubeCover::TooWide { num_vars } => format!("UNCHECKED({num_vars} vars > 12)"),
    }
}

fn json_lits(lits: &[Lit]) -> String {
    let mut s = String::from("[");
    for (i, &l) in lits.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&lit_to_dimacs(l).to_string());
    }
    s.push(']');
    s
}

fn json_i32s(vals: &[i32]) -> String {
    let mut s = String::from("[");
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&v.to_string());
    }
    s.push(']');
    s
}

fn json_cubes(cubes: &[Vec<Lit>]) -> String {
    let mut s = String::from("[");
    for (i, c) in cubes.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&json_lits(c));
    }
    s.push(']');
    s
}

fn json_branches(per: &[(String, String, u64, u64, u64)]) -> String {
    let mut s = String::from("[");
    for (i, (lbl, v, n, sp, tk)) in per.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&format!(
            "{{\"label\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{}}}",
            json_escape(lbl),
            json_escape(v),
            n,
            sp,
            tk
        ));
    }
    s.push(']');
    s
}

fn emit_error<W: Write>(out: &mut W, json_mode: bool, cmd: &str, msg: &str) {
    if json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"error\",\"cmd\":\"{}\",\"message\":\"{}\"}}",
            json_escape(cmd),
            json_escape(msg)
        );
    } else {
        let _ = writeln!(out, "{msg}");
    }
}

fn emit_info<W: Write>(out: &mut W, json_mode: bool, event: &str, msg: &str) {
    if json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"{}\",\"message\":\"{}\"}}",
            json_escape(event),
            json_escape(msg)
        );
    } else {
        let _ = writeln!(out, "{msg}");
    }
}

fn top_degree_vars(f: &Formula, k: usize) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let mut deg = vec![0usize; f.num_vars + 1];
    let mut bdeg = vec![0usize; f.num_vars + 1];
    for &u in &f.unit_lits {
        let v = lit_var(u);
        if v <= f.num_vars {
            deg[v] += 1;
        }
    }
    for cid in 0..f.num_clauses() {
        let cl = f.clause(cid);
        let is_bin = cl.len() == 2;
        for &l in cl {
            let v = lit_var(l);
            deg[v] += 1;
            if is_bin {
                bdeg[v] += 1;
            }
        }
    }
    let mut vars: Vec<usize> = (1..=f.num_vars).filter(|&v| deg[v] > 0).collect();
    vars.sort_by(|&a, &b| (deg[b], bdeg[b]).cmp(&(deg[a], bdeg[a])));
    vars.truncate(k);
    (vars, deg, bdeg)
}

fn parse_lits_in_range(spec: &str, num_vars: usize) -> Result<Vec<Lit>, String> {
    let mut lits = Vec::new();
    for tok in spec.split_whitespace() {
        let d: i32 = tok
            .parse()
            .map_err(|_| format!("Invalid literal: {tok}"))?;
        if d == 0 {
            return Err("Literal cannot be 0".to_string());
        }
        let l = lit_from_dimacs(d);
        if lit_var(l) == 0 || lit_var(l) > num_vars {
            return Err(format!("Literal {d} out of range 1..={num_vars}"));
        }
        lits.push(l);
    }
    if lits.is_empty() {
        return Err("No literals provided".to_string());
    }
    Ok(lits)
}

fn run_t0_probe(f: &Formula, lits: &[Lit]) -> (String, Option<Formula>, u64) {
    let Some(restricted) = restrict_formula_lits(f, lits) else {
        return ("UNSAT(restrict)".to_string(), None, 0);
    };
    let bb = Arc::new(GlobalBlackboard::new(restricted.num_vars));
    let rcfg = ReduceConfig::full()
        .with_ladder(LadderSpec::parse("none").unwrap())
        .with_fl_fss_reach(None);
    let (outcome, rstats) = reduce_with_config(&restricted, &bb, rcfg);
    let ticks = rstats.work.cache_ticks();
    match outcome {
        ReduceOutcome::Unsat => ("UNSAT(t0)".to_string(), None, ticks),
        ReduceOutcome::Sat(_) => ("SAT(t0)".to_string(), None, ticks),
        ReduceOutcome::Reduced(rf, _) => ("OPEN".to_string(), Some(rf), ticks),
    }
}

fn eval_branches(
    branches: &[(String, Option<Formula>)],
    base_cfg: RfsConfig,
) -> (String, u64, u64, u64, f64, Vec<(String, String, u64, u64, u64)>) {
    let t0 = Instant::now();
    let mut tot_nodes = 0u64;
    let mut tot_splits = 0u64;
    let mut tot_ticks = 0u64;
    let mut any_sat = false;
    let mut per_branch = Vec::with_capacity(branches.len());

    for (label, maybe_f) in branches {
        match maybe_f {
            None => {
                per_branch.push((label.clone(), "UNSAT(imm)".to_string(), 0, 0, 0));
            }
            Some(bf) => {
                let (out, stats, _) = solve_rfs_parallel_obs(bf, base_cfg, 1, None);
                let tk = stats.work.cache_ticks();
                tot_nodes += stats.nodes;
                tot_splits += stats.splits;
                tot_ticks += tk;
                let vstr = match out {
                    SolveOutcome::Sat(_) => {
                        any_sat = true;
                        "SAT"
                    }
                    SolveOutcome::Unsat => "UNSAT",
                    SolveOutcome::Interrupted => "INT",
                };
                per_branch.push((label.clone(), vstr.to_string(), stats.nodes, stats.splits, tk));
                if any_sat {
                    break;
                }
            }
        }
    }
    let verdict = if any_sat { "SAT" } else { "UNSAT" }.to_string();
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    (verdict, tot_nodes, tot_splits, tot_ticks, wall_ms, per_branch)
}

fn write_status<W: Write>(out: &mut W, frame: &PilotFrame, depth: usize, cfg: &PilotConfig) {
    let f = &frame.formula;
    let (snap, a_tot, a2, deficit, fl_open) = formula_metrics(f, cfg.fl_fss_reach);
    let fh = formula_fingerprint(f);
    let m_long = f.num_clauses().saturating_sub(snap.bins);
    let p_ratio = if snap.clauses > 0 {
        m_long as f64 / snap.clauses as f64
    } else {
        0.0
    };
    if cfg.json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"status\",\"step\":{},\"label\":\"{}\",\"hash\":\"{}\",\"n\":{},\"m\":{},\"m2\":{},\"m3\":{},\"lits\":{},\"a_tot\":{:.4},\"a2\":{:.4},\"p\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"cum_ticks\":{},\"siblings\":{}}}",
            depth,
            json_escape(&frame.label),
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
            snap.lits,
            a_tot,
            a2,
            p_ratio,
            deficit,
            if fl_open { "OPEN" } else { "CLOSED" },
            frame.cum_ticks,
            frame.siblings.len()
        );
    } else {
        let _ = writeln!(
            out,
            "[step {} | {} | hash={}] n={} m={} (m2={}, m3={}) | a_tot={:.3} a2={:.3} p={:.3} | fss_deficit={:.1} (fl={}) | cum_ticks={} | siblings={}",
            depth,
            frame.label,
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
            a_tot,
            a2,
            p_ratio,
            deficit,
            if fl_open { "OPEN" } else { "CLOSED" },
            frame.cum_ticks,
            frame.siblings.len()
        );
    }
}

fn write_help<W: Write>(out: &mut W) {
    let _ = writeln!(
        out,
        "Pilot commands:\n  \
         status                       Show wavefront metrics (n, m, m2, a2, FSS deficit, fl gate)\n  \
         cands [K]                    Show built-in splitter choices + top-K vars with +/- T0 previews\n  \
         inspect <var>                Show all clauses and binary neighbors of <var>\n  \
         probe <lit1> [lit2 ...]      Dry-run restricting by literals + T0 (no state change)\n  \
         pass <name>                  Apply one pass (t0|oneway_fl|fl|fl1|dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full)\n  \
         split <rule> [idx]           Commit a built-in SplitRule (sp-cube4|sp-tau4|up-big|big-ms|...) and enter branch idx\n  \
         branch <c1> | <c2> ...       Commit manual cubes (e.g. 'branch 12 17 | 12 -17 | -12')\n  \
         eqsplit <v1> <v2>            Commit manual equivalence/parity cut (v2 := +v1 | v2 := -v1)\n  \
         xorsplit <v1> <v2> <v3>      Commit 3-var XOR parity partition (v1^v2^v3==0 | v1^v2^v3==1)\n  \
         clausesplit <l1> [l2 ...]    Commit semantic clause cut (F /\\ (l1 v ... v lk) | F[~l1 ... ~lk])\n  \
         next                         Switch to next saved sibling branch on current frame\n  \
         eval-split <rule>            Counterfactual: autopilot ALL branches of <rule> and report total CacheTicks\n  \
         eval-var <v>                 Counterfactual: autopilot 2-way split (+v | -v)\n  \
         eval-eq <v1> <v2>            Counterfactual: autopilot 2-var parity cut (v2 := +v1 | v2 := -v1)\n  \
         eval-xor3 <v1> <v2> <v3>     Counterfactual: autopilot 3-var XOR parity cut (even | odd)\n  \
         eval-clause <l1> [l2 ...]    Counterfactual: autopilot semantic clause cut (F /\\ C | F[~C])\n  \
         eval-branch <c1> | <c2>..    Counterfactual: autopilot manual disjoint cubes\n  \
         sweep [K]                    Batch counterfactual: rank autopilot, built-in splitters & top-K vars by CacheTicks\n  \
         autopilot                    Finish current formula with default v35 solver and report CacheTicks\n  \
         undo                         Pop back to previous state\n  \
         save <path.cnf>              Write current formula to DIMACS file\n  \
         help | quit"
    );
}

pub fn parse_cube_specs(spec: &str) -> Result<Vec<Vec<Lit>>, String> {
    let mut cubes = Vec::new();
    for part in spec.split('|') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut cube = Vec::new();
        for tok in trimmed.split_whitespace() {
            let d: i32 = tok
                .parse()
                .map_err(|_| format!("Invalid literal '{tok}' in cube"))?;
            if d == 0 {
                return Err("Literal cannot be 0".to_string());
            }
            cube.push(lit_from_dimacs(d));
        }
        if !cube.is_empty() {
            cubes.push(cube);
        }
    }
    if cubes.is_empty() {
        return Err("No cubes parsed".to_string());
    }
    Ok(cubes)
}

pub fn run_pilot(initial: Formula, cfg: PilotConfig) {
    let stdin = io::stdin();
    let stdout = io::stdout();
    run_pilot_io(initial, cfg, stdin.lock(), stdout.lock());
}

pub fn run_pilot_io<R: BufRead, W: Write>(
    initial: Formula,
    cfg: PilotConfig,
    reader: R,
    mut out: W,
) {
    let mut stack: Vec<PilotFrame> = vec![PilotFrame {
        formula: initial,
        label: cfg.start_label.clone(),
        cum_ticks: 0,
        siblings: Vec::new(),
    }];

    let base_rfs_cfg = RfsConfig {
        leaf_limit: cfg.leaf_limit,
        trace_depth: None,
        ladder: None,
        split_rule: SplitRule::SpCube4,
        fl_fss_reach: cfg.fl_fss_reach,
    };

    if !cfg.json_mode {
        let _ = writeln!(out, "Blackboard-SAT Interactive Pilot (type 'help' for commands)");
    }
    write_status(&mut out, stack.last().unwrap(), 0, &cfg);

    for line_res in reader.lines() {
        let _ = out.flush();
        let Ok(raw) = line_res else {
            break;
        };
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.splitn(2, char::is_whitespace);
        let cmd = parts.next().unwrap().to_ascii_lowercase();
        let rest = parts.next().unwrap_or("").trim();

        match cmd.as_str() {
            "quit" | "exit" | "q" => break,
            "help" | "?" => {
                if cfg.json_mode {
                    emit_info(
                        &mut out,
                        true,
                        "help",
                        "commands: status, cands, inspect, probe, pass, split, branch, eqsplit, xorsplit, clausesplit, next, eval-split, eval-var, eval-eq, eval-xor3, eval-clause, eval-branch, sweep, autopilot, undo, save, help, quit",
                    );
                } else {
                    write_help(&mut out);
                }
            }
            "status" | "s" => {
                write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
            }
            "undo" | "u" => {
                if stack.len() > 1 {
                    stack.pop();
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                } else {
                    emit_info(&mut out, cfg.json_mode, "undo", "Already at initial state.");
                }
            }
            "next" => {
                let top = stack.last_mut().unwrap();
                if let Some((sib_label, sib_f)) = top.siblings.pop() {
                    let cum = top.cum_ticks;
                    stack.push(PilotFrame {
                        formula: sib_f,
                        label: sib_label,
                        cum_ticks: cum,
                        siblings: Vec::new(),
                    });
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                } else {
                    emit_info(
                        &mut out,
                        cfg.json_mode,
                        "next",
                        "No saved siblings on current frame.",
                    );
                }
            }
            "save" => {
                if rest.is_empty() {
                    emit_error(&mut out, cfg.json_mode, "save", "Usage: save <path.cnf>");
                } else {
                    let f = &stack.last().unwrap().formula;
                    match std::fs::write(rest, f.to_dimacs()) {
                        Ok(_) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    "{{\"event\":\"save\",\"path\":\"{}\"}}",
                                    json_escape(rest)
                                );
                            } else {
                                let _ = writeln!(out, "Wrote current formula to {rest}");
                            }
                        }
                        Err(e) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "save",
                                &format!("Error writing {rest}: {e}"),
                            );
                        }
                    }
                }
            }
            "inspect" => {
                let Ok(v) = rest.parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "inspect", "Usage: inspect <var>");
                    continue;
                };
                let f = &stack.last().unwrap().formula;
                if v == 0 || v > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "inspect",
                        &format!("Variable {v} out of range 1..={}", f.num_vars),
                    );
                    continue;
                }
                let mut pos_bins = Vec::new();
                let mut neg_bins = Vec::new();
                let mut pos_long = 0usize;
                let mut neg_long = 0usize;
                for cid in 0..f.num_clauses() {
                    let cl = f.clause(cid);
                    for &l in cl {
                        if lit_var(l) == v {
                            if cl.len() == 2 {
                                let other = if cl[0] == l { cl[1] } else { cl[0] };
                                if lit_is_neg(l) {
                                    neg_bins.push(lit_to_dimacs(other));
                                } else {
                                    pos_bins.push(lit_to_dimacs(other));
                                }
                            } else if lit_is_neg(l) {
                                neg_long += 1;
                            } else {
                                pos_long += 1;
                            }
                            break;
                        }
                    }
                }
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"inspect\",\"var\":{},\"pos_bins\":{},\"pos_long\":{},\"neg_bins\":{},\"neg_long\":{}}}",
                        v,
                        json_i32s(&pos_bins),
                        pos_long,
                        json_i32s(&neg_bins),
                        neg_long
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "var {v}: +{v} has {} bins {:?} + {} long | -{v} has {} bins {:?} + {} long",
                        pos_bins.len(),
                        pos_bins,
                        pos_long,
                        neg_bins.len(),
                        neg_bins,
                        neg_long
                    );
                }
            }
            "cands" => {
                let k: usize = rest.parse().unwrap_or(8).clamp(1, 30);
                let f = &stack.last().unwrap().formula;
                let rules = [
                    SplitRule::SpCube4,
                    SplitRule::SpTau4,
                    SplitRule::UpBig,
                    SplitRule::BigMs,
                ];
                let (vars, deg, bdeg) = top_degree_vars(f, k);
                if cfg.json_mode {
                    let mut props_json = String::from("[");
                    for (i, rule) in rules.iter().enumerate() {
                        if i > 0 {
                            props_json.push(',');
                        }
                        let cubes = preview_split_cubes(f, *rule);
                        props_json.push_str(&format!(
                            "{{\"rule\":\"{}\",\"cubes\":{}}}",
                            json_escape(rule.name()),
                            json_cubes(&cubes)
                        ));
                    }
                    props_json.push(']');
                    let mut vars_json = String::from("[");
                    for (i, &v) in vars.iter().enumerate() {
                        if i > 0 {
                            vars_json.push(',');
                        }
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let (sp, fp, _) = run_t0_probe(f, &[lp]);
                        let (sn, fn_, _) = run_t0_probe(f, &[ln]);
                        let fmt_side = |status: &str, opt: Option<&Formula>| -> String {
                            match opt {
                                Some(rf) => {
                                    let (s, _, a2, def, fl_o) = formula_metrics(rf, cfg.fl_fss_reach);
                                    format!(
                                        "{{\"status\":\"OPEN\",\"n\":{},\"m2\":{},\"a2\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                                        s.vars,
                                        s.bins,
                                        a2,
                                        def,
                                        if fl_o { "OPEN" } else { "CLOSED" }
                                    )
                                }
                                None => format!("{{\"status\":\"{}\"}}", json_escape(status)),
                            }
                        };
                        vars_json.push_str(&format!(
                            "{{\"var\":{},\"deg\":{},\"bdeg\":{},\"pos\":{},\"neg\":{}}}",
                            v,
                            deg[v],
                            bdeg[v],
                            fmt_side(&sp, fp.as_ref()),
                            fmt_side(&sn, fn_.as_ref())
                        ));
                    }
                    vars_json.push(']');
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"cands\",\"proposals\":{},\"top_vars\":{}}}",
                        props_json, vars_json
                    );
                } else {
                    let _ = writeln!(out, "Built-in splitter proposals:");
                    for rule in rules {
                        let cubes = preview_split_cubes(f, rule);
                        let _ = writeln!(out, "  {:10} -> {}", rule.name(), format_cubes(&cubes));
                    }
                    let _ = writeln!(out, "Top-{k} degree vars (1-step T0 dry-run preview):");
                    for v in vars {
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let (sp, fp, _) = run_t0_probe(f, &[lp]);
                        let (sn, fn_, _) = run_t0_probe(f, &[ln]);
                        let p_desc = match fp {
                            Some(ref rf) => {
                                let (sn_p, _, a2_p, def_p, _) = formula_metrics(rf, cfg.fl_fss_reach);
                                format!("n={} m2={} a2={:.3} def={:.1}", sn_p.vars, sn_p.bins, a2_p, def_p)
                            }
                            None => sp,
                        };
                        let n_desc = match fn_ {
                            Some(ref rf) => {
                                let (sn_n, _, a2_n, def_n, _) = formula_metrics(rf, cfg.fl_fss_reach);
                                format!("n={} m2={} a2={:.3} def={:.1}", sn_n.vars, sn_n.bins, a2_n, def_n)
                            }
                            None => sn,
                        };
                        let _ = writeln!(
                            out,
                            "  v={:4} (deg={:2}, bdeg={:2}) | +v: {:32} | -v: {}",
                            v, deg[v], bdeg[v], p_desc, n_desc
                        );
                    }
                }
            }
            "probe" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "probe", &e);
                        continue;
                    }
                };
                let (sn0, _, a2_0, _, _) = formula_metrics(f, cfg.fl_fss_reach);
                let (status, maybe_rf, ticks) = run_t0_probe(f, &lits);
                match maybe_rf {
                    Some(rf) => {
                        let (sn1, _, a2_1, def1, fl_open) = formula_metrics(&rf, cfg.fl_fss_reach);
                        let dn = sn1.vars as isize - sn0.vars as isize;
                        let dm2 = sn1.bins as isize - sn0.bins as isize;
                        let da2 = a2_1 - a2_0;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"probe\",\"lits\":{},\"status\":\"OPEN\",\"n\":{},\"dn\":{},\"m2\":{},\"dm2\":{},\"a2\":{:.4},\"da2\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"ticks\":{}}}",
                                json_lits(&lits),
                                sn1.vars,
                                dn,
                                sn1.bins,
                                dm2,
                                a2_1,
                                da2,
                                def1,
                                if fl_open { "OPEN" } else { "CLOSED" },
                                ticks
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "probe {} -> OPEN: n={} ({:+}) m2={} ({:+}) a2={:.3} ({:+.3}) fss_def={:.1} (fl={}) ticks={}",
                                format_cube(&lits),
                                sn1.vars,
                                dn,
                                sn1.bins,
                                dm2,
                                a2_1,
                                da2,
                                def1,
                                if fl_open { "OPEN" } else { "CLOSED" },
                                ticks
                            );
                        }
                    }
                    None => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"probe\",\"lits\":{},\"status\":\"{}\",\"ticks\":{}}}",
                                json_lits(&lits),
                                json_escape(&status),
                                ticks
                            );
                        } else {
                            let _ = writeln!(out, "probe {} -> {} (ticks={})", format_cube(&lits), status, ticks);
                        }
                    }
                }
            }
            "pass" => {
                if rest.is_empty() {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "pass",
                        "Usage: pass <t0|oneway_fl|fl|fl1|dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full>",
                    );
                    continue;
                }
                let f = &stack.last().unwrap().formula;
                let (sn0, _, a2_0, _, _) = formula_metrics(f, cfg.fl_fss_reach);
                let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
                let rcfg = if rest == "full" {
                    ReduceConfig::full().with_fl_fss_reach(cfg.fl_fss_reach)
                } else {
                    let ladder_str = if rest == "t0" { "none" } else { rest };
                    match LadderSpec::parse(ladder_str) {
                        Ok(l) => ReduceConfig::full()
                            .with_ladder(l)
                            .with_fl_fss_reach(None),
                        Err(e) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "pass",
                                &format!("Invalid pass '{rest}': {e}"),
                            );
                            continue;
                        }
                    }
                };
                let (outcome, rstats) = reduce_with_config(f, &bb, rcfg);
                let ticks = rstats.work.cache_ticks();
                let cum = stack.last().unwrap().cum_ticks + ticks;
                match outcome {
                    ReduceOutcome::Unsat => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"UNSAT\",\"ticks\":{},\"cum_ticks\":{}}}",
                                json_escape(rest),
                                ticks,
                                cum
                            );
                        } else {
                            let _ = writeln!(out, "pass {rest} -> UNSAT! (ticks={ticks}, cum_ticks={cum})");
                        }
                    }
                    ReduceOutcome::Sat(_) => {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"SAT\",\"ticks\":{},\"cum_ticks\":{}}}",
                                json_escape(rest),
                                ticks,
                                cum
                            );
                        } else {
                            let _ = writeln!(out, "pass {rest} -> SAT! (ticks={ticks}, cum_ticks={cum})");
                        }
                    }
                    ReduceOutcome::Reduced(rf, _) => {
                        let (sn1, _, a2_1, _, _) = formula_metrics(&rf, cfg.fl_fss_reach);
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"REDUCED\",\"n_before\":{},\"n_after\":{},\"m2_before\":{},\"m2_after\":{},\"a2_before\":{:.4},\"a2_after\":{:.4},\"ticks\":{},\"cum_ticks\":{}}}",
                                json_escape(rest),
                                sn0.vars,
                                sn1.vars,
                                sn0.bins,
                                sn1.bins,
                                a2_0,
                                a2_1,
                                ticks,
                                cum
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "pass {rest} -> n: {}->{} ({:+}) m2: {}->{} ({:+}) a2: {:.3}->{:.3} | ticks={}",
                                sn0.vars,
                                sn1.vars,
                                sn1.vars as isize - sn0.vars as isize,
                                sn0.bins,
                                sn1.bins,
                                sn1.bins as isize - sn0.bins as isize,
                                a2_0,
                                a2_1,
                                ticks
                            );
                        }
                        stack.push(PilotFrame {
                            formula: rf,
                            label: format!("pass:{rest}"),
                            cum_ticks: cum,
                            siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "split" => {
                let mut toks = rest.split_whitespace();
                let Some(rule_str) = toks.next() else {
                    emit_error(&mut out, cfg.json_mode, "split", "Usage: split <rule> [branch_idx]");
                    continue;
                };
                let idx: usize = toks.next().and_then(|s| s.parse().ok()).unwrap_or(0);
                let rule = match SplitRule::parse(rule_str) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "split", &format!("Invalid split rule: {e}"));
                        continue;
                    }
                };
                let f = &stack.last().unwrap().formula;
                let cubes = preview_split_cubes(f, rule);
                if idx >= cubes.len() {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "split",
                        &format!("Branch index {idx} out of range (rule produced {} cubes)", cubes.len()),
                    );
                    continue;
                }
                if !cfg.json_mode {
                    let _ = writeln!(out, "split {} -> {}", rule.name(), format_cubes(&cubes));
                }
                let mut sibs = Vec::new();
                let mut chosen: Option<Formula> = None;
                for (bi, cube) in cubes.iter().enumerate() {
                    let restricted = restrict_formula_lits(f, cube);
                    if bi == idx {
                        chosen = restricted;
                    } else if let Some(sf) = restricted {
                        sibs.push((format!("{}:b{bi}{}", rule.name(), format_cube(cube)), sf));
                    }
                }
                sibs.reverse();
                match chosen {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "split",
                            &format!("Chosen branch {idx} immediately UNSAT!"),
                        );
                    }
                    Some(cf) => {
                        let cum = stack.last().unwrap().cum_ticks;
                        stack.push(PilotFrame {
                            formula: cf,
                            label: format!("{}:b{idx}{}", rule.name(), format_cube(&cubes[idx])),
                            cum_ticks: cum,
                            siblings: sibs,
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "branch" => {
                let cubes = match parse_cube_specs(rest) {
                    Ok(c) => c,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "branch", &e);
                        continue;
                    }
                };
                let f = &stack.last().unwrap().formula;
                if let Some(&bad) = cubes
                    .iter()
                    .flatten()
                    .find(|&&l| lit_var(l) == 0 || lit_var(l) > f.num_vars)
                {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "branch",
                        &format!("Literal {} out of range 1..={}", lit_to_dimacs(bad), f.num_vars),
                    );
                    continue;
                }
                let cov = check_cube_partition_cover(&cubes);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"branch\",\"cover\":\"{}\",\"cubes\":{}}}",
                        json_escape(&format_cover(cov)),
                        json_cubes(&cubes)
                    );
                } else {
                    let _ = writeln!(out, "branch cover={} | cubes={}", format_cover(cov), format_cubes(&cubes));
                }
                let mut sibs = Vec::new();
                let mut chosen: Option<Formula> = None;
                for (bi, cube) in cubes.iter().enumerate() {
                    let restricted = restrict_formula_lits(f, cube);
                    if bi == 0 {
                        chosen = restricted;
                    } else if let Some(sf) = restricted {
                        sibs.push((format!("manual:b{bi}{}", format_cube(cube)), sf));
                    }
                }
                sibs.reverse();
                match chosen {
                    None => {
                        emit_info(&mut out, cfg.json_mode, "branch", "Branch 0 immediately UNSAT!");
                    }
                    Some(cf) => {
                        let cum = stack.last().unwrap().cum_ticks;
                        stack.push(PilotFrame {
                            formula: cf,
                            label: format!("manual:b0{}", format_cube(&cubes[0])),
                            cum_ticks: cum,
                            siblings: sibs,
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eqsplit" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eqsplit", "Usage: eqsplit <v1> <v2>");
                    continue;
                }
                let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eqsplit", "Usage: eqsplit <v1> <v2>");
                    continue;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eqsplit",
                        &format!("Variables ({v1}, {v2}) out of range 1..={}", f.num_vars),
                    );
                    continue;
                }
                if v1 == v2 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eqsplit",
                        &format!("eqsplit requires two distinct variables (got {v1} and {v2})"),
                    );
                    continue;
                }
                let f_eq = substitute_equiv(f, v1, v2, false);
                let f_neq = substitute_equiv(f, v1, v2, true);
                let mut sibs = Vec::new();
                if let Some(sf) = f_neq {
                    sibs.push((format!("eq({v1}!={v2})"), sf));
                }
                match f_eq {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "eqsplit",
                            &format!("Branch eq({v1}=={v2}) immediately UNSAT!"),
                        );
                    }
                    Some(cf) => {
                        let cum = stack.last().unwrap().cum_ticks;
                        stack.push(PilotFrame {
                            formula: cf,
                            label: format!("eq({v1}=={v2})"),
                            cum_ticks: cum,
                            siblings: sibs,
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "xorsplit" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 3 {
                    emit_error(&mut out, cfg.json_mode, "xorsplit", "Usage: xorsplit <v1> <v2> <v3>");
                    continue;
                }
                let (Ok(v1), Ok(v2), Ok(v3)) = (
                    toks[0].parse::<usize>(),
                    toks[1].parse::<usize>(),
                    toks[2].parse::<usize>(),
                ) else {
                    emit_error(&mut out, cfg.json_mode, "xorsplit", "Usage: xorsplit <v1> <v2> <v3>");
                    continue;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v3 == 0 || v1 > f.num_vars || v2 > f.num_vars || v3 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "xorsplit",
                        &format!("Variables ({v1}, {v2}, {v3}) out of range 1..={}", f.num_vars),
                    );
                    continue;
                }
                if v1 == v2 || v1 == v3 || v2 == v3 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "xorsplit",
                        &format!("xorsplit requires three distinct variables (got {v1}, {v2}, {v3})"),
                    );
                    continue;
                }
                let f_even = add_xor3_parity(f, v1, v2, v3, false);
                let f_odd = add_xor3_parity(f, v1, v2, v3, true);
                let mut sibs = Vec::new();
                if let Some(sf) = f_odd {
                    sibs.push((format!("xor3({v1}^{v2}^{v3}==1)"), sf));
                }
                match f_even {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "xorsplit",
                            &format!("Branch xor3({v1}^{v2}^{v3}==0) immediately UNSAT!"),
                        );
                    }
                    Some(cf) => {
                        let cum = stack.last().unwrap().cum_ticks;
                        stack.push(PilotFrame {
                            formula: cf,
                            label: format!("xor3({v1}^{v2}^{v3}==0)"),
                            cum_ticks: cum,
                            siblings: sibs,
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "clausesplit" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "clausesplit", &e);
                        continue;
                    }
                };
                let neg_cube: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                let f_pos = add_clause_to_formula(f, &lits);
                let f_neg = restrict_formula_lits(f, &neg_cube);
                let mut sibs = Vec::new();
                if let Some(sf) = f_neg {
                    sibs.push((format!("clause_neg{}", format_cube(&neg_cube)), sf));
                }
                match f_pos {
                    None => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "clausesplit",
                            &format!("Branch +clause{} immediately UNSAT!", format_cube(&lits)),
                        );
                    }
                    Some(cf) => {
                        let cum = stack.last().unwrap().cum_ticks;
                        stack.push(PilotFrame {
                            formula: cf,
                            label: format!("clause{}", format_cube(&lits)),
                            cum_ticks: cum,
                            siblings: sibs,
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
            }
            "eval-split" => {
                let rule = match SplitRule::parse(rest) {
                    Ok(r) => r,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-split", &format!("Invalid split rule: {e}"));
                        continue;
                    }
                };
                let f = &stack.last().unwrap().formula;
                let cubes = preview_split_cubes(f, rule);
                let branches: Vec<(String, Option<Formula>)> = cubes
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (format!("b{i}{}", format_cube(c)), restrict_formula_lits(f, c)))
                    .collect();
                let (verdict, nodes, splits, ticks, wall, per) = eval_branches(&branches, base_rfs_cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_split\",\"rule\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3},\"cubes\":{},\"branches\":{}}}",
                        json_escape(rule.name()),
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_cubes(&cubes),
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-split {:10} -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms | cubes={}",
                        rule.name(), verdict, nodes, splits, ticks, wall, format_cubes(&cubes)
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-var" => {
                let Ok(v) = rest.parse::<usize>() else {
                    emit_error(&mut out, cfg.json_mode, "eval-var", "Usage: eval-var <v>");
                    continue;
                };
                let f = &stack.last().unwrap().formula;
                if v == 0 || v > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-var",
                        &format!("Variable {v} out of range 1..={}", f.num_vars),
                    );
                    continue;
                }
                let lp = lit_pos(v);
                let ln = lit_neg(lp);
                let branches = vec![
                    (format!("[+{v}]"), restrict_formula_lits(f, &[lp])),
                    (format!("[-{v}]"), restrict_formula_lits(f, &[ln])),
                ];
                let (verdict, nodes, splits, ticks, wall, per) = eval_branches(&branches, base_rfs_cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_var\",\"var\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v,
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-var   v={:<8} -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        v, verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-eq" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 2 {
                    emit_error(&mut out, cfg.json_mode, "eval-eq", "Usage: eval-eq <v1> <v2>");
                    continue;
                }
                let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>()) else {
                    emit_error(&mut out, cfg.json_mode, "eval-eq", "Usage: eval-eq <v1> <v2>");
                    continue;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-eq",
                        &format!("Variables ({v1}, {v2}) out of range 1..={}", f.num_vars),
                    );
                    continue;
                }
                if v1 == v2 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-eq",
                        &format!("eval-eq requires two distinct variables (got {v1} and {v2})"),
                    );
                    continue;
                }
                let branches = vec![
                    (format!("({v1}=={v2})"), substitute_equiv(f, v1, v2, false)),
                    (format!("({v1}!={v2})"), substitute_equiv(f, v1, v2, true)),
                ];
                let (verdict, nodes, splits, ticks, wall, per) = eval_branches(&branches, base_rfs_cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_eq\",\"v1\":{},\"v2\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v1,
                        v2,
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-eq    ({},{:<4}) -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        v1, v2, verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-xor3" => {
                let toks: Vec<&str> = rest.split_whitespace().collect();
                if toks.len() != 3 {
                    emit_error(&mut out, cfg.json_mode, "eval-xor3", "Usage: eval-xor3 <v1> <v2> <v3>");
                    continue;
                }
                let (Ok(v1), Ok(v2), Ok(v3)) = (
                    toks[0].parse::<usize>(),
                    toks[1].parse::<usize>(),
                    toks[2].parse::<usize>(),
                ) else {
                    emit_error(&mut out, cfg.json_mode, "eval-xor3", "Usage: eval-xor3 <v1> <v2> <v3>");
                    continue;
                };
                let f = &stack.last().unwrap().formula;
                if v1 == 0 || v2 == 0 || v3 == 0 || v1 > f.num_vars || v2 > f.num_vars || v3 > f.num_vars {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-xor3",
                        &format!("Variables ({v1}, {v2}, {v3}) out of range 1..={}", f.num_vars),
                    );
                    continue;
                }
                if v1 == v2 || v1 == v3 || v2 == v3 {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-xor3",
                        &format!("eval-xor3 requires three distinct variables (got {v1}, {v2}, {v3})"),
                    );
                    continue;
                }
                let branches = vec![
                    (format!("({v1}^{v2}^{v3}==0)"), add_xor3_parity(f, v1, v2, v3, false)),
                    (format!("({v1}^{v2}^{v3}==1)"), add_xor3_parity(f, v1, v2, v3, true)),
                ];
                let (verdict, nodes, splits, ticks, wall, per) = eval_branches(&branches, base_rfs_cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_xor3\",\"v1\":{},\"v2\":{},\"v3\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v1,
                        v2,
                        v3,
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-xor3  ({},{},{}) -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        v1, v2, v3, verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-clause" => {
                let f = &stack.last().unwrap().formula;
                let lits = match parse_lits_in_range(rest, f.num_vars) {
                    Ok(v) => v,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-clause", &e);
                        continue;
                    }
                };
                let neg_cube: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                let branches = vec![
                    (format!("+clause{}", format_cube(&lits)), add_clause_to_formula(f, &lits)),
                    (format!("~clause{}", format_cube(&neg_cube)), restrict_formula_lits(f, &neg_cube)),
                ];
                let (verdict, nodes, splits, ticks, wall, per) = eval_branches(&branches, base_rfs_cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_clause\",\"clause\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3},\"branches\":{}}}",
                        json_lits(&lits),
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-clause {} -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        format_cube(&lits), verdict, nodes, splits, ticks, wall
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "eval-branch" => {
                let cubes = match parse_cube_specs(rest) {
                    Ok(c) => c,
                    Err(e) => {
                        emit_error(&mut out, cfg.json_mode, "eval-branch", &e);
                        continue;
                    }
                };
                let f = &stack.last().unwrap().formula;
                if let Some(&bad) = cubes
                    .iter()
                    .flatten()
                    .find(|&&l| lit_var(l) == 0 || lit_var(l) > f.num_vars)
                {
                    emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-branch",
                        &format!("Literal {} out of range 1..={}", lit_to_dimacs(bad), f.num_vars),
                    );
                    continue;
                }
                let cov = check_cube_partition_cover(&cubes);
                let branches: Vec<(String, Option<Formula>)> = cubes
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (format!("b{i}{}", format_cube(c)), restrict_formula_lits(f, c)))
                    .collect();
                let (verdict, nodes, splits, ticks, wall, per) = eval_branches(&branches, base_rfs_cfg);
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_branch\",\"cover\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3},\"cubes\":{},\"branches\":{}}}",
                        json_escape(&format_cover(cov)),
                        verdict,
                        nodes,
                        splits,
                        ticks,
                        wall,
                        json_cubes(&cubes),
                        json_branches(&per)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "eval-branch [cover={}] -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms | cubes={}",
                        format_cover(cov), verdict, nodes, splits, ticks, wall, format_cubes(&cubes)
                    );
                    for (bl, bv, bn, bs, bt) in per {
                        let _ = writeln!(out, "    {:20} -> {:6} Nodes={:4} Splits={:4} CacheTicks={:11}", bl, bv, bn, bs, bt);
                    }
                }
            }
            "sweep" => {
                let k: usize = rest.parse().unwrap_or(6).clamp(1, 20);
                let f = &stack.last().unwrap().formula;
                let t0 = Instant::now();
                let (auto_out, auto_stats, _) = solve_rfs_parallel_obs(f, base_rfs_cfg, 1, None);
                let base_ticks = auto_stats.work.cache_ticks();
                let auto_v = match auto_out {
                    SolveOutcome::Sat(_) => "SAT",
                    SolveOutcome::Unsat => "UNSAT",
                    SolveOutcome::Interrupted => "INT",
                };
                let mut rows: Vec<(String, String, u64, u64, u64)> = vec![(
                    "autopilot(sp-cube4)".to_string(),
                    auto_v.to_string(),
                    auto_stats.nodes,
                    auto_stats.splits,
                    base_ticks,
                )];

                for rule in [SplitRule::SpTau4, SplitRule::UpBig, SplitRule::BigMs] {
                    let cubes = preview_split_cubes(f, rule);
                    if cubes.is_empty() {
                        continue;
                    }
                    let branches: Vec<(String, Option<Formula>)> = cubes
                        .iter()
                        .enumerate()
                        .map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, c)))
                        .collect();
                    let (v, n, sp, tk, _, _) = eval_branches(&branches, base_rfs_cfg);
                    rows.push((format!("split:{}", rule.name()), v, n, sp, tk));
                }

                let (vars, _, _) = top_degree_vars(f, k);
                for v in vars {
                    let lp = lit_pos(v);
                    let ln = lit_neg(lp);
                    let branches = vec![
                        (format!("+{v}"), restrict_formula_lits(f, &[lp])),
                        (format!("-{v}"), restrict_formula_lits(f, &[ln])),
                    ];
                    let (vd, n, sp, tk, _, _) = eval_branches(&branches, base_rfs_cfg);
                    rows.push((format!("var:{v}"), vd, n, sp, tk));
                }

                rows.sort_by_key(|r| r.4);
                let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
                if cfg.json_mode {
                    let mut ranked = String::from("[");
                    for (i, (mv, vd, n, sp, tk)) in rows.iter().enumerate() {
                        if i > 0 {
                            ranked.push(',');
                        }
                        let ratio = if base_ticks > 0 {
                            *tk as f64 / base_ticks as f64
                        } else {
                            1.0
                        };
                        ranked.push_str(&format!(
                            "{{\"move\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"ratio\":{:.4}}}",
                            json_escape(mv),
                            vd,
                            n,
                            sp,
                            tk,
                            ratio
                        ));
                    }
                    ranked.push(']');
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"sweep\",\"k\":{},\"baseline_ticks\":{},\"wall_ms\":{:.3},\"ranked\":{}}}",
                        k, base_ticks, wall_ms, ranked
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "sweep (top-{k} vars + splitters, baseline={base_ticks} ticks, wall={wall_ms:.1}ms):"
                    );
                    for (mv, vd, n, sp, tk) in rows {
                        let ratio = if base_ticks > 0 {
                            tk as f64 / base_ticks as f64
                        } else {
                            1.0
                        };
                        let _ = writeln!(
                            out,
                            "  {:22} -> {:5} | Nodes={:4} Splits={:4} CacheTicks={:11} ({:.3}x)",
                            mv, vd, n, sp, tk, ratio
                        );
                    }
                }
            }
            "autopilot" | "auto" => {
                let f = &stack.last().unwrap().formula;
                let t0 = Instant::now();
                let (out_res, stats, _) = solve_rfs_parallel_obs(f, base_rfs_cfg, 1, None);
                let wall = t0.elapsed().as_secs_f64() * 1000.0;
                let tk = stats.work.cache_ticks();
                let verdict = match out_res {
                    SolveOutcome::Sat(_) => "SAT",
                    SolveOutcome::Unsat => "UNSAT",
                    SolveOutcome::Interrupted => "INT",
                };
                if cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"autopilot\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"cache_ticks\":{},\"wall_ms\":{:.3}}}",
                        verdict, stats.nodes, stats.splits, tk, wall
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "autopilot  -> {} | Nodes={:4} Splits={:4} CacheTicks={:11} Wall={:.1}ms",
                        verdict, stats.nodes, stats.splits, tk, wall
                    );
                }
            }
            _ => {
                emit_error(
                    &mut out,
                    cfg.json_mode,
                    &cmd,
                    &format!("Unknown command '{cmd}'. Type 'help' for available commands."),
                );
            }
        }
    }
}
