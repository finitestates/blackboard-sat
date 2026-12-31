//! Explain-mode move profiling and batch sweep rendering for Interactive Pilot.
use super::*;

#[derive(Clone)]
pub(super) enum ExplainMove {
    Autopilot,
    Split(SplitRule),
    Var(usize),
    Eq(usize, usize),
    Xor3(usize, usize, usize),
    XorK(Vec<usize>),
    Card(Vec<Lit>, usize),
    Clause(Vec<Lit>),
    DefOr(Lit, Lit),
    DefOr1(Lit, Lit),
    DefAnd(Lit, Lit),
    DefXor(usize, usize),
    DefIte(Lit, Lit, Lit),
    Bva(Vec<Lit>),
    AddClause(Vec<Lit>, bool),
    ResPair(usize, usize),
    HbrPair(Lit, Lit),
    HbrAll(usize),
    Bridge(Lit, Lit),
    DelClause(usize, bool),
    Assume(Vec<Lit>),
    Subst(usize, Lit),
    Resolve(usize, usize),
}

pub(super) struct SharedBuf(Arc<Mutex<Vec<u8>>>);

impl Write for SharedBuf {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(super) fn extract_json_str<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{}\":\"", key);
    let start = line.find(&pat)? + pat.len();
    let rest = &line[start..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

pub(super) fn extract_json_u64(slice: &str, key: &str) -> Option<u64> {
    let pat = format!("\"{}\":", key);
    let start = slice.find(&pat)? + pat.len();
    let rest = &slice[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..end].parse::<u64>().ok()
}

pub(super) fn extract_work_delta_cost(line: &str) -> u64 {
    let Some(pos) = line.find("\"work_delta\":") else {
        return 0;
    };
    let rest = &line[pos..];
    let end = rest.find('}').unwrap_or(rest.len());
    extract_json_u64(&rest[..end], "ticks")
        .or_else(|| extract_json_u64(&rest[..end], "cost"))
        .unwrap_or(0)
}

#[derive(Default)]
pub(super) struct ExplainBranch {
    pub(super) label: String,
    pub(super) verdict: &'static str,
    pub(super) nodes: u64,
    pub(super) splits: u64,
    pub(super) cost: u64,
    pub(super) decisive: BTreeMap<String, u64>,
}

pub(super) struct ExplainSummary {
    pub(super) verdict: &'static str,
    pub(super) profile: &'static str,
    pub(super) nodes: u64,
    pub(super) splits: u64,
    pub(super) opening_cost: u64,
    pub(super) total_cost: u64,
    pub(super) pass_cost: BTreeMap<String, (u64, u64, u64)>,
    pub(super) decisive: BTreeMap<String, u64>,
    pub(super) branches: Vec<ExplainBranch>,
}

pub(super) fn parse_obs_lines(
    raw: &[u8],
    pass_cost: &mut BTreeMap<String, (u64, u64, u64)>,
    decisive: &mut BTreeMap<String, u64>,
    branch_decisive: Option<&mut BTreeMap<String, u64>>,
) {
    let mut b_dec = branch_decisive;
    let text = String::from_utf8_lossy(raw);
    for line in text.lines() {
        let Some(ev_type) = extract_json_str(line, "type") else {
            continue;
        };
        match ev_type {
            "pass_end" => {
                let name = extract_json_str(line, "pass").unwrap_or("pass");
                let tk = extract_work_delta_cost(line);
                let ded = extract_json_u64(line, "perm_deductions").unwrap_or(0);
                let e = pass_cost.entry(name.to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
                e.2 += ded;
                let out = extract_json_str(line, "outcome").unwrap_or("");
                if out == "unsat" || out == "sat" {
                    let key = format!("{name}:{out}");
                    *decisive.entry(key.clone()).or_default() += 1;
                    if let Some(bd) = b_dec.as_mut() {
                        *bd.entry(key).or_default() += 1;
                    }
                }
            }
            "work" => {
                let op = extract_json_str(line, "op").unwrap_or("work");
                let tk = extract_work_delta_cost(line);
                let e = pass_cost.entry(op.to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
            }
            "branch_split" => {
                let tk = extract_work_delta_cost(line);
                let e = pass_cost.entry("split".to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
            }
            "leaf_solve" => {
                let tk = extract_work_delta_cost(line);
                let e = pass_cost.entry("leaf".to_string()).or_default();
                e.0 += 1;
                e.1 += tk;
                let out = extract_json_str(line, "outcome").unwrap_or("");
                if out == "unsat" || out == "sat" {
                    let key = format!("leaf:{out}");
                    *decisive.entry(key.clone()).or_default() += 1;
                    if let Some(bd) = b_dec.as_mut() {
                        *bd.entry(key).or_default() += 1;
                    }
                }
            }
            "node_exit" => {
                let reason = extract_json_str(line, "stop_reason").unwrap_or("");
                let out = extract_json_str(line, "outcome").unwrap_or("");
                if reason == "no_plan" && out == "sat" {
                    let key = "no_plan:sat".to_string();
                    *decisive.entry(key.clone()).or_default() += 1;
                    if let Some(bd) = b_dec.as_mut() {
                        *bd.entry(key).or_default() += 1;
                    }
                }
            }
            _ => {}
        }
    }
}

pub(super) fn solve_with_explain_obs(
    f: &Formula,
    cfg: RfsConfig,
    pass_cost: &mut BTreeMap<String, (u64, u64, u64)>,
    decisive: &mut BTreeMap<String, u64>,
    branch_decisive: Option<&mut BTreeMap<String, u64>>,
) -> (SolveOutcome, crate::rfs::RfsStats) {
    let buf = Arc::new(Mutex::new(Vec::<u8>::new()));
    let obs = Arc::new(Observatory::from_writer(
        Box::new(SharedBuf(Arc::clone(&buf))),
        ObsLevel::Passes,
    ));
    let (out, stats, _) = solve_rfs_parallel_obs(f, cfg, 1, Some(&obs));
    obs.flush();
    let raw = buf.lock().unwrap();
    parse_obs_lines(&raw, pass_cost, decisive, branch_decisive);
    (out, stats)
}

pub(super) fn explain_move_run(
    f: &Formula,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    mv: &ExplainMove,
    lim: Option<u64>,
) -> Result<ExplainSummary, String> {
    // Some formula helpers also return None for malformed operands. Validate
    // those before treating a failed construction as a logical contradiction.
    use crate::pilot_ops::validate_distinct_lits;
    match mv {
        ExplainMove::DefOr(a, b) | ExplainMove::DefOr1(a, b) | ExplainMove::DefAnd(a, b) => {
            validate_distinct_lits(f, &[*a, *b], "definition")?
        }
        ExplainMove::DefIte(c, t, e) => validate_distinct_lits(f, &[*c, *t, *e], "def-ite")?,
        ExplainMove::Bva(lits) => validate_distinct_lits(f, lits, "bva")?,
        _ => {}
    }
    let is_branching = matches!(
        mv,
        ExplainMove::Split(_)
            | ExplainMove::Var(_)
            | ExplainMove::Eq(..)
            | ExplainMove::Xor3(..)
            | ExplainMove::XorK(_)
            | ExplainMove::Card(..)
            | ExplainMove::Clause(_)
    );
    let eff_prof = effective_profile_label(frame, cfg, is_branching);
    let rfs_cfg = make_rfs_cfg(frame, cfg, is_branching, lim);
    let mut pass_cost: BTreeMap<String, (u64, u64, u64)> = BTreeMap::new();
    let mut decisive: BTreeMap<String, u64> = BTreeMap::new();

    if !is_branching {
        let (target, opening, label_op) = match mv {
            ExplainMove::Autopilot => (Some(f.clone()), Work::default(), None),
            ExplainMove::DefOr(l1, l2) => {
                let res = define_or(f, *l1, *l2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_or"))
            }
            ExplainMove::DefOr1(l1, l2) => {
                let res = define_or_onesided(f, *l1, *l2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_or1"))
            }
            ExplainMove::DefAnd(l1, l2) => {
                let res = define_and(f, *l1, *l2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_and"))
            }
            ExplainMove::DefXor(v1, v2) => {
                let res = define_xor2(f, *v1, *v2).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_xor"))
            }
            ExplainMove::DefIte(c, t, e) => {
                let res = define_ite(f, *c, *t, *e).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:def_ite"))
            }
            ExplainMove::Bva(lits) => {
                let (nf, _, _, _) = define_bva(f, lits)
                    .ok_or_else(|| "No complete biclique matched for bva".to_string())?;
                let ow = transform_work(f, Some(&nf));
                (Some(nf), ow, Some("move:bva"))
            }
            ExplainMove::AddClause(lits, req_rup) => {
                let (res, rup) = add_lemma_clause(f, lits, *req_rup)?;
                let ow = rup.move_work(f, res.as_ref());
                (res, ow, Some("move:add_clause"))
            }
            ExplainMove::ResPair(c1, c2) => {
                let res = resolve_clause_pair(f, *c1, *c2)?.map(|(nf, _, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:res_pair"))
            }
            ExplainMove::HbrPair(l1, l2) => {
                let res = apply_hbr_pair(f, *l1, *l2)?.map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:hbr"))
            }
            ExplainMove::HbrAll(max_add) => {
                let res = apply_hbr_all(f, *max_add).map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:hbr"))
            }
            ExplainMove::Bridge(l1, l2) => {
                let res = apply_bridge(f, *l1, *l2)?.map(|br| match br {
                    BridgeResult::Hbr { formula, .. }
                    | BridgeResult::Factorized { formula, .. } => formula,
                });
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:bridge"))
            }
            ExplainMove::DelClause(cid, req_rup) => {
                let (nf, _, rup) = delete_clause(f, *cid, *req_rup)?;
                let ow = rup.move_work(f, Some(&nf));
                (Some(nf), ow, Some("move:del_clause"))
            }
            ExplainMove::Assume(lits) => {
                let res = restrict_formula_lits(f, lits);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:assume"))
            }
            ExplainMove::Subst(v, lit) => {
                let res = substitute_equiv(f, lit_var(*lit), *v, lit_is_neg(*lit));
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:subst"))
            }
            ExplainMove::Resolve(v, max_res) => {
                let res = resolve_var(f, *v, *max_res)?.map(|(nf, _, _)| nf);
                let ow = transform_work(f, res.as_ref());
                (res, ow, Some("move:resolve"))
            }
            _ => unreachable!(),
        };
        let opening_cost = opening.cost();
        if let Some(op_name) = label_op {
            if opening_cost > 0 {
                let e = pass_cost.entry(op_name.to_string()).or_default();
                e.0 += 1;
                e.1 += opening_cost;
            }
        }
        let Some(tf) = target else {
            *decisive.entry("imm:unsat".to_string()).or_default() += 1;
            return Ok(ExplainSummary {
                verdict: "UNSAT",
                profile: eff_prof,
                nodes: 0,
                splits: 0,
                opening_cost,
                total_cost: opening_cost,
                pass_cost,
                decisive,
                branches: Vec::new(),
            });
        };
        let mut scfg = rfs_cfg;
        if let Some(l) = scfg.max_solver_cost {
            scfg.max_solver_cost = Some(l.saturating_sub(opening_cost));
        }
        let (out, stats) = solve_with_explain_obs(&tf, scfg, &mut pass_cost, &mut decisive, None);
        let mut tot = opening;
        tot += stats.work;
        let verdict = match out {
            SolveOutcome::Sat(_) => "SAT",
            SolveOutcome::Unsat => "UNSAT",
            SolveOutcome::Interrupted => "CUTOFF",
        };
        return Ok(ExplainSummary {
            verdict,
            profile: eff_prof,
            nodes: stats.nodes,
            splits: stats.splits,
            opening_cost,
            total_cost: tot.cost(),
            pass_cost,
            decisive,
            branches: Vec::new(),
        });
    }

    let (opening_init, branch_items): (Work, Vec<(String, Option<Formula>)>) = match mv {
        ExplainMove::Split(rule) => {
            let mut split_bill = Work::default();
            let plan = metered_split(f, *rule, &mut split_bill);
            if plan.len() == 0 {
                return Err(format!("No split plan for rule '{}'", rule.name()));
            }
            let ow = split_bill;
            let items = plan
                .enumerate()
                .map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c)))
                .collect();
            (ow, items)
        }
        ExplainMove::Var(v) => {
            let lp = lit_pos(*v);
            let ln = lit_neg(lp);
            (
                Work::default(),
                vec![
                    (format!("[+{v}]"), restrict_formula_lits(f, &[lp])),
                    (format!("[-{v}]"), restrict_formula_lits(f, &[ln])),
                ],
            )
        }
        ExplainMove::Eq(v1, v2) => (
            Work::default(),
            vec![
                (
                    format!("({v1}=={v2})"),
                    substitute_equiv(f, *v1, *v2, false),
                ),
                (format!("({v1}!={v2})"), substitute_equiv(f, *v1, *v2, true)),
            ],
        ),
        ExplainMove::Xor3(v1, v2, v3) => (
            Work::default(),
            vec![
                (
                    format!("({v1}^{v2}^{v3}==0)"),
                    add_xor3_parity(f, *v1, *v2, *v3, false),
                ),
                (
                    format!("({v1}^{v2}^{v3}==1)"),
                    add_xor3_parity(f, *v1, *v2, *v3, true),
                ),
            ],
        ),
        ExplainMove::XorK(vars) => {
            let vstr = vars
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join("^");
            let even = add_xor_parity(f, vars, false)?.map(|(nf, _, _)| nf);
            let odd = add_xor_parity(f, vars, true)?.map(|(nf, _, _)| nf);
            (
                Work::default(),
                vec![
                    (format!("({vstr}==0)"), even),
                    (format!("({vstr}==1)"), odd),
                ],
            )
        }
        ExplainMove::Card(lits, bound) => {
            let le = add_at_most_k(f, lits, *bound)?.map(|(nf, _, _)| nf);
            let ge = add_at_least_k(f, lits, bound + 1)?.map(|(nf, _, _)| nf);
            (
                Work::default(),
                vec![
                    (format!("card<={bound}{}", format_cube(lits)), le),
                    (format!("card>={}{}", bound + 1, format_cube(lits)), ge),
                ],
            )
        }
        ExplainMove::Clause(lits) => {
            let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
            (
                Work::default(),
                vec![
                    (
                        format!("+clause{}", format_cube(lits)),
                        add_clause_to_formula(f, lits),
                    ),
                    (
                        format!("~clause{}", format_cube(&neg)),
                        restrict_formula_lits(f, &neg),
                    ),
                ],
            )
        }
        _ => unreachable!(),
    };

    let mut opening = opening_init;
    let mut downstream = Work::default();
    let mut nodes = 0u64;
    let mut splits = 0u64;
    let mut sat = false;
    let mut stopped = false;
    let mut branches = Vec::with_capacity(branch_items.len());

    let init_tk = opening.cost();
    if init_tk > 0 {
        let e = pass_cost.entry("move:split".to_string()).or_default();
        e.0 += 1;
        e.1 += init_tk;
    }

    for (blabel, child_opt) in branch_items {
        let mut cur_tot = opening;
        cur_tot += downstream;
        let before = cur_tot.cost();
        if lim.is_some_and(|l| before >= l) {
            stopped = true;
            break;
        }
        let rw = transform_work(f, child_opt.as_ref());
        let rw_tk = rw.cost();
        if rw_tk > 0 {
            let e = pass_cost.entry("move:restrict".to_string()).or_default();
            e.0 += 1;
            e.1 += rw_tk;
        }
        opening += rw;
        let mut b_dec: BTreeMap<String, u64> = BTreeMap::new();
        let (b_verdict, b_nodes, b_splits) = match child_opt {
            None => {
                *decisive.entry("imm:unsat".to_string()).or_default() += 1;
                *b_dec.entry("imm:unsat".to_string()).or_default() += 1;
                ("UNSAT(imm)", 0, 0)
            }
            Some(bf) => {
                let mut bcfg = rfs_cfg.clone();
                if let Some(l) = lim {
                    let mut now_tot = opening;
                    now_tot += downstream;
                    bcfg.max_solver_cost = Some(l.saturating_sub(now_tot.cost()));
                }
                let (out, stats) = solve_with_explain_obs(
                    &bf,
                    bcfg,
                    &mut pass_cost,
                    &mut decisive,
                    Some(&mut b_dec),
                );
                nodes += stats.nodes;
                splits += stats.splits;
                downstream += stats.work;
                let bv = match out {
                    SolveOutcome::Sat(_) => {
                        sat = true;
                        "SAT"
                    }
                    SolveOutcome::Unsat => "UNSAT",
                    SolveOutcome::Interrupted => {
                        stopped = true;
                        "CUTOFF"
                    }
                };
                (bv, stats.nodes, stats.splits)
            }
        };
        let mut after_tot = opening;
        after_tot += downstream;
        let b_cost = after_tot.cost().saturating_sub(before);
        branches.push(ExplainBranch {
            label: blabel,
            verdict: b_verdict,
            nodes: b_nodes,
            splits: b_splits,
            cost: b_cost,
            decisive: b_dec,
        });
        if stopped || (sat && !cfg.eval_all_branches) {
            break;
        }
    }

    let mut total = opening;
    total += downstream;
    let verdict = if stopped {
        "CUTOFF"
    } else if sat {
        "SAT"
    } else {
        "UNSAT"
    };
    Ok(ExplainSummary {
        verdict,
        profile: eff_prof,
        nodes,
        splits,
        opening_cost: opening.cost(),
        total_cost: total.cost(),
        pass_cost,
        decisive,
        branches,
    })
}

pub(super) fn format_decisive_text(dec: &BTreeMap<String, u64>) -> String {
    if dec.is_empty() {
        return "none".to_string();
    }
    dec.iter()
        .map(|(k, v)| format!("{k}({v})"))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn format_decisive_json(dec: &BTreeMap<String, u64>) -> String {
    let inner = dec
        .iter()
        .map(|(k, v)| format!("\"{}\":{v}", json_escape(k)))
        .collect::<Vec<_>>()
        .join(",");
    format!("{{{inner}}}")
}

pub(super) fn write_sweep<W: Write>(
    out: &mut W,
    event: &str,
    k: usize,
    json: bool,
    base_prof: &'static str,
    child_prof: &'static str,
    mut rows: Vec<(String, Score, ExplainMove)>,
    wall: f64,
) -> Vec<(String, ExplainMove)> {
    let base = &rows[0].1;
    let baseline = (!base.stopped && base.cost() > 0).then_some(base.cost());
    let mut ranked = Vec::new();
    let mut ranked_moves = Vec::new();
    let mut incomplete = Vec::new();
    let mut exhaustive = Vec::new();
    rows.sort_by_key(|(_, s, _)| s.cost());
    for (name, score, mv) in rows {
        let tk = score.cost();
        let separate = score.all_branches && score.sat;
        let ratio = baseline
            .filter(|_| !score.stopped && !separate)
            .map(|b| format!("{:.4}", tk as f64 / b as f64));
        let is_ranked = !score.stopped && !separate;
        if is_ranked {
            ranked_moves.push((name.clone(), mv));
        }
        let bucket = if score.stopped {
            &mut incomplete
        } else if separate {
            &mut exhaustive
        } else {
            &mut ranked
        };
        let (v, n, sp) = (score.verdict(), score.nodes, score.splits);
        let line = if json {
            format!("{{\"move\":\"{}\",\"verdict\":\"{v}\",\"nodes\":{n},\"splits\":{sp},\"solver_cost\":{tk},{},\"ratio\":{}}}",
                json_escape(&name), score.details(), ratio.as_deref().unwrap_or("null"))
        } else {
            let suffix = ratio.map(|r| format!(" ({r}x)")).unwrap_or_default();
            format!("  {name:26} -> {v:6} | Nodes={n:4} Splits={sp:4} SolverCost={tk:11}{suffix}")
        };
        bucket.push(line);
    }
    if json {
        let base = baseline
            .map(|b| b.to_string())
            .unwrap_or_else(|| "null".into());
        let _ = writeln!(out,
            "{{\"event\":\"{event}\",\"k\":{k},\"profile\":\"{base_prof}\",\"child_profile\":\"{child_prof}\",\"baseline_cost\":{base},\"wall_ms\":{wall:.3},\"ranked\":[{}],\"all_branch_scores\":[{}],\"incomplete\":[{}]}}",
            ranked.join(","), exhaustive.join(","), incomplete.join(","));
    } else {
        let _ = writeln!(
            out,
            "{event} (k={k}, prof={base_prof}, child_prof={child_prof}, wall={wall:.1}ms)"
        );
        for (label, lines) in [
            ("Ranked", ranked),
            ("All branches", exhaustive),
            ("Incomplete", incomplete),
        ] {
            if !lines.is_empty() {
                let _ = writeln!(out, "{label}\n{}", lines.join("\n"));
            }
        }
    }
    ranked_moves
}
