//! Interactive Pilot non-mutating move evaluation and sweep REPL commands.
use super::*;

impl ReplSession {
    #[allow(unused_variables, unused_mut)]
    pub(super) fn dispatch_eval<W: Write>(
        &mut self,
        mut out: &mut PilotOutput<W>,
        cmd: &str,
        rest: &str,
        cmd_start: Instant,
        hash: &str,
        state_key: &str,
        active_baseline_cost: Option<u64>,
    ) -> bool {
        let ReplSession {
            cfg,
            stack,
            cutoff,
            baselines,
            last_sweep,
            last_fallbacks,
            last_registers,
            last_tables,
            last_audit,
            pending,
            checkpoints,
            witness,
            macros,
            bookmarks,
        } = self;
        let state_key = state_key.to_owned();
        let hash = hash.to_owned();
        let cmd = cmd.to_owned();
        let mut handled = true;
        'cmd: {
            let frame = stack.last().unwrap();
            match cmd.as_str() {
                "eval-split" => {
                    let rule = match SplitRule::parse(rest) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "eval-split",
                                &format!("Invalid split rule: {e}"),
                            );
                            break 'cmd;
                        }
                    };
                    let f = &stack.last().unwrap().formula;
                    let mut split_bill = Work::default();
                    let plan = metered_split(f, rule, &mut split_bill);
                    let count = plan.len();
                    if count == 0 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-split",
                            "No split plan for this formula",
                        );
                        break 'cmd;
                    }
                    // Bound display only. Every planned branch remains executable.
                    let cubes: Vec<_> = plan.clone().take(64).collect();
                    let branches = plan
                        .enumerate()
                        .map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c)));
                    let score = eval_branches(
                        f,
                        branches,
                        split_bill,
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let details = score.details();
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_split\",\"rule\":\"{}\",\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3},\"num_branches\":{count},\"cubes\":{},\"branches\":{}}}",
                        json_escape(rule.name()),
                        verdict,
                        nodes,
                        splits,
                        cost,
                        wall,
                        json_cubes(&cubes),
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-split {:10} -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms | {count} branches, preview={}",
                        rule.name(), verdict, nodes, splits, cost, wall, format_cubes(&cubes)
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-var" => {
                    let mut selector_cost = 0;
                    let expanded = match resolve_seq_selectors(
                        &frame.formula,
                        &cfg,
                        "eval-var",
                        rest,
                        &mut selector_cost,
                    ) {
                        Ok(s) => s,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-var", &e);
                            break 'cmd;
                        }
                    };
                    let f = &frame.formula;
                    if let Ok(v) = expanded.parse::<usize>() {
                        if v == 0 || v > f.num_vars {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "eval-var",
                                &format!("Variable {v} out of range 1..={}", f.num_vars),
                            );
                            break 'cmd;
                        }
                    }
                    let first = match parse_assumptions(&expanded, f) {
                        Ok(lits) if lits.len() == 1 => lits[0],
                        Ok(_) => {
                            emit_error(&mut out, cfg.json_mode, "eval-var", "Expected one literal");
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-var", &e);
                            break 'cmd;
                        }
                    };
                    let v = lit_var(first);
                    let branches = [first, lit_neg(first)].into_iter().map(|lit| {
                        (
                            format!("[{:+}]", lit_to_dimacs(lit)),
                            restrict_formula_lits(f, &[lit]),
                        )
                    });
                    let score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let details = score.details();
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_var\",\"var\":{},\"selector_cost\":{selector_cost},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v,
                        verdict,
                        nodes,
                        splits,
                        cost,
                        wall,
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-var   v={:<8} -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                        v, verdict, nodes, splits, cost, wall
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-eq" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-eq",
                            "Usage: eval-eq <v1> <v2>",
                        );
                        break 'cmd;
                    }
                    let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-eq",
                            "Usage: eval-eq <v1> <v2>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-eq",
                            &format!("Variables ({v1}, {v2}) out of range 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    if v1 == v2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-eq",
                            &format!("eval-eq requires two distinct variables (got {v1} and {v2})"),
                        );
                        break 'cmd;
                    }
                    let branches = [true, false].into_iter().map(|first| {
                        if first {
                            (format!("({v1}=={v2})"), substitute_equiv(f, v1, v2, false))
                        } else {
                            (format!("({v1}!={v2})"), substitute_equiv(f, v1, v2, true))
                        }
                    });
                    let score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let details = score.details();
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_eq\",\"v1\":{},\"v2\":{},\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"wall_ms\":{:.3},\"branches\":{}}}",
                        v1,
                        v2,
                        verdict,
                        nodes,
                        splits,
                        cost,
                        wall,
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-eq    ({},{:<4}) -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                        v1, v2, verdict, nodes, splits, cost, wall
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-xor3" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 3 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-xor3",
                            "Usage: eval-xor3 <v1> <v2> <v3>",
                        );
                        break 'cmd;
                    }
                    let (Ok(v1), Ok(v2), Ok(v3)) = (
                        toks[0].parse::<usize>(),
                        toks[1].parse::<usize>(),
                        toks[2].parse::<usize>(),
                    ) else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-xor3",
                            "Usage: eval-xor3 <v1> <v2> <v3>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    if v1 == 0
                        || v2 == 0
                        || v3 == 0
                        || v1 > f.num_vars
                        || v2 > f.num_vars
                        || v3 > f.num_vars
                    {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-xor3",
                            &format!(
                                "Variables ({v1}, {v2}, {v3}) out of range 1..={}",
                                f.num_vars
                            ),
                        );
                        break 'cmd;
                    }
                    if v1 == v2 || v1 == v3 || v2 == v3 {
                        emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-xor3",
                        &format!("eval-xor3 requires three distinct variables (got {v1}, {v2}, {v3})"),
                    );
                        break 'cmd;
                    }
                    let branches = [true, false].into_iter().map(|first| {
                        if first {
                            (
                                format!("({v1}^{v2}^{v3}==0)"),
                                add_xor3_parity(f, v1, v2, v3, false),
                            )
                        } else {
                            (
                                format!("({v1}^{v2}^{v3}==1)"),
                                add_xor3_parity(f, v1, v2, v3, true),
                            )
                        }
                    });
                    let score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let details = score.details();
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_xor3\",\"v1\":{},\"v2\":{},\"v3\":{},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
                        v1,
                        v2,
                        v3,
                        verdict,
                        nodes,
                        splits,
                        cost,
                        wall,
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-xor3  ({},{},{}) -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                        v1, v2, v3, verdict, nodes, splits, cost, wall
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-clause" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-clause", &e);
                            break 'cmd;
                        }
                    };
                    let neg_cube: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                    let branches = [true, false].into_iter().map(|first| {
                        if first {
                            (
                                format!("+clause{}", format_cube(&lits)),
                                add_clause_to_formula(f, &lits),
                            )
                        } else {
                            (
                                format!("~clause{}", format_cube(&neg_cube)),
                                restrict_formula_lits(f, &neg_cube),
                            )
                        }
                    });
                    let score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let details = score.details();
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_clause\",\"clause\":{},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3},\"branches\":{}}}",
                        json_lits(&lits),
                        verdict,
                        nodes,
                        splits,
                        cost,
                        wall,
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-clause {} -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                        format_cube(&lits), verdict, nodes, splits, cost, wall
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-branch" => {
                    let cubes = match parse_cube_specs(rest) {
                        Ok(c) => c,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-branch", &e);
                            break 'cmd;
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
                            &format!(
                                "Literal {} out of range 1..={}",
                                lit_to_dimacs(bad),
                                f.num_vars
                            ),
                        );
                        break 'cmd;
                    }
                    let cov = check_cube_partition_cover(&cubes);
                    let branches = cubes.iter().enumerate().map(|(i, c)| {
                        (
                            format!("b{i}{}", format_cube(c)),
                            restrict_formula_lits(f, c),
                        )
                    });
                    let mut score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    score.partial_cover |= !matches!(
                        cov,
                        CubeCover::Exact | CubeCover::Imperfect { missing: 0, .. }
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let details = score.details();
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_branch\",\"cover\":\"{}\",\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3},\"cubes\":{},\"branches\":{}}}",
                        json_escape(&format_cover(cov)),
                        verdict,
                        nodes,
                        splits,
                        cost,
                        wall,
                        json_cubes(&cubes),
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-branch [cover={}] -> {} | prof={bprof} child={cprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms | cubes={}",
                        format_cover(cov), verdict, nodes, splits, cost, wall, format_cubes(&cubes)
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "sweep" => {
                    let k: usize = rest.parse().unwrap_or(6).clamp(1, 20);
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let lim = match *cutoff {
                        PilotCutoff::Cost(t) => Some(t),
                        _ => None,
                    };
                    let auto = eval_single_formula(
                        f,
                        make_rfs_cfg(cur_frame, &cfg, false, lim),
                        Work::default(),
                    );
                    let cur_base = if !auto.stopped {
                        let t = auto.cost();
                        baselines.insert(state_key.clone(), t);
                        Some(t)
                    } else {
                        active_baseline_cost
                    };
                    let child_cfg = make_rfs_cfg(cur_frame, &cfg, true, cutoff.resolve(cur_base));
                    let bprof = effective_profile_label(cur_frame, &cfg, false);
                    let cprof = effective_profile_label(cur_frame, &cfg, true);
                    let mut rows = vec![(
                        format!("autopilot({})", cfg.split_rule.name()),
                        auto,
                        ExplainMove::Autopilot,
                    )];
                    for rule in [
                        SplitRule::SpCube4,
                        SplitRule::SpTau4,
                        SplitRule::UpBig,
                        SplitRule::BigMs,
                    ] {
                        if rule == cfg.split_rule {
                            continue;
                        }
                        let mut split_bill = Work::default();
                        let plan = metered_split(f, rule, &mut split_bill);
                        if plan.len() == 0 {
                            continue;
                        }
                        let branches = plan
                            .enumerate()
                            .map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c)));
                        let score = eval_branches(
                            f,
                            branches,
                            split_bill,
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((
                            format!("split:{}", rule.name()),
                            score,
                            ExplainMove::Split(rule),
                        ));
                    }

                    let (vars, _, _) = top_degree_vars(f, k);
                    for v in vars {
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let branches = [true, false].into_iter().map(|first| {
                            if first {
                                (format!("+{v}"), restrict_formula_lits(f, &[lp]))
                            } else {
                                (format!("-{v}"), restrict_formula_lits(f, &[ln]))
                            }
                        });
                        let score = eval_branches(
                            f,
                            branches,
                            Work::default(),
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((format!("var:{v}"), score, ExplainMove::Var(v)));
                    }

                    let ranked_moves = write_sweep(
                        &mut out,
                        "sweep",
                        k,
                        cfg.json_mode,
                        bprof,
                        cprof,
                        rows,
                        cmd_start.elapsed().as_secs_f64() * 1000.0,
                    );
                    *last_sweep = Some((state_key.clone(), ranked_moves));
                }
                "eval-def-or1" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "eval-def-or1",
                                "Usage: eval-def-or1 <l1> <l2> (two distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-def-or1", &e);
                            break 'cmd;
                        }
                    };
                    match define_or_onesided(f, lits[0], lits[1]) {
                        None => emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-def-or1",
                            "Formula already UNSAT or invalid literals",
                        ),
                        Some((nf, z, rew)) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_or1\",\"lits\":{},\"new_var\":{},\"rewritten\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), z, rew
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-def-or1 ({},{}) z={z} (rew={rew}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1])
                            );
                            }
                        }
                    }
                }
                "eval-bva" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() >= 2 => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "eval-bva",
                                "Usage: eval-bva <l1> <l2> [l3 ...] (at least 2 distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-bva", &e);
                            break 'cmd;
                        }
                    };
                    match define_bva(f, &lits) {
                        None => emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-bva",
                            "No complete biclique matched (or duplicate variables / UNSAT)",
                        ),
                        Some((nf, z, matched, q)) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_bva\",\"lits\":{},\"new_var\":{},\"matched_clauses\":{},\"rem_count\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), z, matched, q
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-bva [{}] z={z} ({matched}->{}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                format_cube(&lits), lits.len() + q
                            );
                            }
                        }
                    }
                }
                "eval-def-ite" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v)
                            if v.len() == 3
                                && lit_var(v[0]) != lit_var(v[1])
                                && lit_var(v[0]) != lit_var(v[2])
                                && lit_var(v[1]) != lit_var(v[2]) =>
                        {
                            v
                        }
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "eval-def-ite",
                                "Usage: eval-def-ite <c> <t> <e> (three distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-def-ite", &e);
                            break 'cmd;
                        }
                    };
                    match define_ite(f, lits[0], lits[1], lits[2]) {
                        None => {
                            let ow = transform_work(f, None);
                            let tk = ow.cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_ite\",\"lits\":{},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                            } else {
                                let _ = writeln!(out, "eval-def-ite ({},{},{}) -> UNSAT (immediate) | SolverCost={tk:11} Wall={wall:.1}ms", lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), lit_to_dimacs(lits[2]));
                            }
                        }
                        Some((nf, z, pairs)) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_ite\",\"lits\":{},\"new_var\":{},\"compressed_pairs\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), z, pairs
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-def-ite ({},{},{}) z={z} (pairs={pairs}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), lit_to_dimacs(lits[2])
                            );
                            }
                        }
                    }
                }
                "eval-add-clause" => {
                    let f = &stack.last().unwrap().formula;
                    let (req_rup, lit_str) = parse_rup_flag(rest);
                    let lits = match parse_lits_in_range(lit_str, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-add-clause", &e);
                            break 'cmd;
                        }
                    };
                    match add_lemma_clause(f, &lits, req_rup) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "eval-add-clause", &e),
                        Ok((None, rup)) => {
                            let ow = rup.move_work(f, None);
                            let tk = ow.cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_cost\":{},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.cost
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "eval-add-clause {} [proof={}] -> UNSAT(imm) | SolverCost={tk}",
                                    format_cube(&lits),
                                    rup.status.as_str()
                                );
                            }
                        }
                        Ok((Some(nf), rup)) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                rup.move_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_cost\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.cost
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-add-clause {} [proof={}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                format_cube(&lits), rup.status.as_str()
                            );
                            }
                        }
                    }
                }
                "eval-res-pair" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-res-pair",
                            "Usage: eval-res-pair <cid1> <cid2>",
                        );
                        break 'cmd;
                    }
                    let (Ok(c1), Ok(c2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-res-pair",
                            "Usage: eval-res-pair <cid1> <cid2>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    match resolve_clause_pair(f, c1, c2) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "eval-res-pair", &e),
                        Ok(None) => {
                            let tk = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_res_pair\",\"cid1\":{c1},\"cid2\":{c2},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}"
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "eval-res-pair ({c1},{c2}) -> UNSAT(imm) | SolverCost={tk}"
                                );
                            }
                        }
                        Ok(Some((nf, pv, res_cl, already))) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_res_pair\",\"cid1\":{c1},\"cid2\":{c2},\"pivot_var\":{pv},\"resolvent\":{},\"already_present\":{already},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&res_cl)
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-res-pair ({c1},{c2}) pivot={pv} -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms"
                            );
                            }
                        }
                    }
                }
                "eval-hbr" => {
                    let f = &stack.last().unwrap().formula;
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    let res = if toks.is_empty() || toks[0].eq_ignore_ascii_case("all") {
                        let limit = toks
                            .get(1)
                            .and_then(|s| s.parse::<usize>().ok())
                            .unwrap_or(256);
                        Ok(apply_hbr_all(f, limit))
                    } else {
                        match parse_lits_in_range(rest, f.num_vars) {
                            Ok(v) if v.len() == 2 => apply_hbr_pair(f, v[0], v[1]),
                            Ok(_) => Err("Usage: eval-hbr [<l1> <l2> | all [limit]]".to_string()),
                            Err(e) => Err(e),
                        }
                    };
                    match res {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "eval-hbr", &e),
                        Ok(None) => {
                            let tk = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"eval_hbr\",\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}");
                            } else {
                                let _ = writeln!(out, "eval-hbr -> UNSAT(imm) | SolverCost={tk}");
                            }
                        }
                        Ok(Some((nf, ab, au))) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_hbr\",\"added_bins\":{ab},\"added_units\":{au},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}"
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-hbr (+{ab}b,+{au}u) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms"
                            );
                            }
                        }
                    }
                }
                "eval-bridge" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "eval-bridge",
                                "Usage: eval-bridge <l1> <l2> (two distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-bridge", &e);
                            break 'cmd;
                        }
                    };
                    match apply_bridge(f, lits[0], lits[1]) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "eval-bridge", &e),
                        Ok(None) => {
                            let tk = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"eval_bridge\",\"lits\":{},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}", json_lits(&lits));
                            } else {
                                let _ = writeln!(
                                    out,
                                    "eval-bridge {} -> UNSAT(imm) | SolverCost={tk}",
                                    format_cube(&lits)
                                );
                            }
                        }
                        Ok(Some(br)) => {
                            let (nf, extra_json, mode_lbl) = match br {
                            BridgeResult::Hbr { formula, added_bins, added_units, c_pos, c_neg } => (
                                formula,
                                format!("\"mode\":\"hbr\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"added_bins\":{added_bins},\"added_units\":{added_units}"),
                                "hbr",
                            ),
                            BridgeResult::Factorized { formula, z, rewritten, c_pos, c_neg } => (
                                formula,
                                format!("\"mode\":\"factorize\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"new_var\":{z},\"rewritten\":{rewritten}"),
                                "factorize",
                            ),
                        };
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_bridge\",\"lits\":{},{extra_json},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-bridge {} [{mode_lbl}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                format_cube(&lits)
                            );
                            }
                        }
                    }
                }
                "eval-del-clause" => {
                    let f = &stack.last().unwrap().formula;
                    let (req_rup, cid_str) = parse_rup_flag(rest);
                    let Ok(cid) = cid_str.parse::<usize>() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-del-clause",
                            "Usage: eval-del-clause [--rup] <cid>",
                        );
                        break 'cmd;
                    };
                    match delete_clause(f, cid, req_rup) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "eval-del-clause", &e),
                        Ok((nf, removed, rup)) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                rup.move_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_del_clause\",\"cid\":{cid},\"removed\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_cost\":{},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&removed), rup.status.as_str(), json_escape(&rup.probe_status), rup.cost
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-del-clause [{cid}] [proof={}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                rup.status.as_str()
                            );
                            }
                        }
                    }
                }
                "eval-assume" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_assumptions(rest, f) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-assume", &e);
                            break 'cmd;
                        }
                    };
                    let autarky = is_autarky(f, &lits);
                    match restrict_formula_lits(f, &lits) {
                        None => {
                            let tk = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_assume\",\"lits\":{},\"autarky\":{autarky},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "eval-assume {} -> UNSAT(imm) | SolverCost={tk}",
                                    format_cube(&lits)
                                );
                            }
                        }
                        Some(nf) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_assume\",\"lits\":{},\"autarky\":{autarky},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}",
                                json_lits(&lits)
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-assume {} (autarky={autarky}) -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                                format_cube(&lits)
                            );
                            }
                        }
                    }
                }
                "eval-subst" => {
                    let f = &stack.last().unwrap().formula;
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-subst",
                            "Usage: eval-subst <var> <lit>",
                        );
                        break 'cmd;
                    }
                    let (Ok(v), Ok(dlit)) = (toks[0].parse::<usize>(), toks[1].parse::<i32>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-subst",
                            "Usage: eval-subst <var> <lit>",
                        );
                        break 'cmd;
                    };
                    if dlit == 0 {
                        emit_error(&mut out, cfg.json_mode, "eval-subst", "Literal cannot be 0");
                        break 'cmd;
                    }
                    let lit = lit_from_dimacs(dlit);
                    if v == 0
                        || v > f.num_vars
                        || lit_var(lit) == 0
                        || lit_var(lit) > f.num_vars
                        || v == lit_var(lit)
                    {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-subst",
                            &format!("Requires distinct valid vars in 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    match substitute_equiv(f, lit_var(lit), v, lit_is_neg(lit)) {
                        None => {
                            let tk = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"eval_subst\",\"var\":{v},\"lit\":{dlit},\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{tk},\"move_cost\":{tk},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}");
                            } else {
                                let _ = writeln!(
                                    out,
                                    "eval-subst {v}:={dlit} -> UNSAT(imm) | SolverCost={tk}"
                                );
                            }
                        }
                        Some(nf) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_subst\",\"var\":{v},\"lit\":{dlit},\"profile\":\"{bprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3}}}"
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-subst x_{v}:={dlit} -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms"
                            );
                            }
                        }
                    }
                }
                "eval-xor" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() < 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-xor",
                            "Usage: eval-xor <v1> <v2> [v3 ...]",
                        );
                        break 'cmd;
                    }
                    let mut vars: Vec<usize> = Vec::with_capacity(toks.len());
                    for t in &toks {
                        match t.parse::<usize>() {
                            Ok(v) => vars.push(v),
                            Err(_) => {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "eval-xor",
                                    "Usage: eval-xor <v1> <v2> [v3 ...]",
                                );
                                break 'cmd;
                            }
                        }
                    }
                    let f = &stack.last().unwrap().formula;
                    let even_res = match add_xor_parity(f, &vars, false) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-xor", &e);
                            break 'cmd;
                        }
                    };
                    let odd_res = match add_xor_parity(f, &vars, true) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-xor", &e);
                            break 'cmd;
                        }
                    };
                    let aux_count = even_res.as_ref().map(|(_, av, _)| av.len()).unwrap_or(0);
                    let vstr = vars
                        .iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join("^");
                    let branches = [
                        (format!("({vstr}==0)"), even_res.map(|(nf, _, _)| nf)),
                        (format!("({vstr}==1)"), odd_res.map(|(nf, _, _)| nf)),
                    ];
                    let score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let details = score.details();
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_xor\",\"vars\":{},\"aux_vars\":{aux_count},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3},\"branches\":{}}}",
                        json_usize_slice(&vars),
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-xor ({vstr}) aux={aux_count} -> {verdict} | prof={bprof} child={cprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms"
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-card" => {
                    let f = &stack.last().unwrap().formula;
                    let (lits, bound) = match parse_card_spec(rest, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-card", &e);
                            break 'cmd;
                        }
                    };
                    let le_res = match add_at_most_k(f, &lits, bound) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-card", &e);
                            break 'cmd;
                        }
                    };
                    let ge_res = match add_at_least_k(f, &lits, bound + 1) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-card", &e);
                            break 'cmd;
                        }
                    };
                    let lbl_le = format!("card<={bound}");
                    let lbl_ge = format!("card>={}", bound + 1);
                    let branches = [
                        (lbl_le, le_res.map(|(nf, _, _)| nf)),
                        (lbl_ge, ge_res.map(|(nf, _, _)| nf)),
                    ];
                    let score = eval_branches(
                        f,
                        branches,
                        Work::default(),
                        make_rfs_cfg(
                            stack.last().unwrap(),
                            &cfg,
                            true,
                            cutoff.resolve(active_baseline_cost),
                        ),
                        cfg.eval_all_branches,
                    );
                    let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                    let cprof = effective_profile_label(stack.last().unwrap(), &cfg, true);
                    let (verdict, nodes, splits, cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let details = score.details();
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                    let per = score.branches;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_card\",\"lits\":{},\"bound\":{bound},\"profile\":\"{bprof}\",\"child_profile\":\"{cprof}\",\"verdict\":\"{verdict}\",\"nodes\":{nodes},\"splits\":{splits},\"solver_cost\":{cost},{details},\"wall_ms\":{wall:.3},\"branches\":{}}}",
                        json_lits(&lits),
                        json_branches(&per)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-card {} <= {bound} -> {verdict} | prof={bprof} child={cprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                        format_cube(&lits)
                    );
                        for (bl, bv, bn, bs, bt) in per {
                            let _ = writeln!(
                                out,
                                "    {:20} -> {:6} Nodes={:4} Splits={:4} SolverCost={:11}",
                                bl, bv, bn, bs, bt
                            );
                        }
                    }
                }
                "eval-pass" => {
                    if rest.is_empty() {
                        emit_error(
                        &mut out,
                        cfg.json_mode,
                        "eval-pass",
                        "Usage: eval-pass <t0|oneway_fl|fl|fl1|dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full>",
                    );
                        break 'cmd;
                    }
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let t0 = Instant::now();
                    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
                    let rcfg = match make_reduce_cfg(cur_frame, &cfg, rest) {
                        Ok(rc) => rc,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "eval-pass", &e);
                            break 'cmd;
                        }
                    };
                    let (outcome, rstats) = reduce_with_config(f, &bb, rcfg);
                    let pass_cost = rstats.work.cost();
                    let down_cfg =
                        make_rfs_cfg(cur_frame, &cfg, false, cutoff.resolve(active_baseline_cost));
                    let score = match outcome {
                        ReduceOutcome::Unsat => Score {
                            opening: rstats.work,
                            ..Score::default()
                        },
                        ReduceOutcome::Sat(_) => Score {
                            opening: rstats.work,
                            sat: true,
                            ..Score::default()
                        },
                        ReduceOutcome::Reduced(rf, _) => {
                            eval_single_formula(&rf, down_cfg, rstats.work)
                        }
                    };
                    let bprof = effective_profile_label(cur_frame, &cfg, false);
                    let (verdict, nodes, splits, tot_cost) =
                        (score.verdict(), score.nodes, score.splits, score.cost());
                    let down_cost = tot_cost.saturating_sub(pass_cost);
                    let details = score.details();
                    let wall = t0.elapsed().as_secs_f64() * 1000.0;
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"eval_pass\",\"pass\":\"{}\",\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"pass_cost\":{},{details},\"solver_cost\":{},\"wall_ms\":{:.3}}}",
                        json_escape(rest), verdict, nodes, splits, pass_cost, tot_cost, wall
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "eval-pass  {:10} -> {} | prof={bprof} | Nodes={:4} Splits={:4} SolverCost={:11} (pass={} + down={}) Wall={:.1}ms",
                        rest, verdict, nodes, splits, tot_cost, pass_cost, down_cost, wall
                    );
                    }
                }
                "eval-def-or" | "eval-def-and" => {
                    let is_and = cmd == "eval-def-and";
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                &cmd,
                                &format!("Usage: {cmd} <l1> <l2> (two distinct vars)"),
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, &cmd, &e);
                            break 'cmd;
                        }
                    };
                    let res = if is_and {
                        define_and(f, lits[0], lits[1])
                    } else {
                        define_or(f, lits[0], lits[1])
                    };
                    match res {
                        None => emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "Formula already UNSAT or invalid literals",
                        ),
                        Some((nf, z, rew)) => {
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"{}\",\"lits\":{},\"new_var\":{},\"rewritten\":{},\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3}}}",
                                if is_and { "eval_def_and" } else { "eval_def_or" },
                                json_lits(&lits), z, rew, verdict, nodes, splits, cost, wall
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "{cmd:12} ({},{}) z={z} (rew={rew}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1]), verdict, nodes, splits, cost, wall
                            );
                            }
                        }
                    }
                }
                "eval-def-xor" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-def-xor",
                            "Usage: eval-def-xor <v1> <v2>",
                        );
                        break 'cmd;
                    }
                    let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-def-xor",
                            "Usage: eval-def-xor <v1> <v2>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars || v1 == v2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-def-xor",
                            &format!("Requires two distinct vars in 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    match define_xor2(f, v1, v2) {
                        None => {
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let cost = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_xor\",\"v1\":{},\"v2\":{},\"profile\":\"{bprof}\",\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{cost},\"move_cost\":{cost},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                v1, v2
                            );
                            } else {
                                let _ = writeln!(out, "eval-def-xor ({v1},{v2}) -> UNSAT(imm) | prof={bprof} | SolverCost={cost}");
                            }
                        }
                        Some((nf, z, comp)) => {
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_def_xor\",\"v1\":{},\"v2\":{},\"new_var\":{},\"compressed_pairs\":{},\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3}}}",
                                v1, v2, z, comp, verdict, nodes, splits, cost, wall
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-def-xor ({v1},{v2}) z={z} (comp={comp}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                                verdict, nodes, splits, cost, wall
                            );
                            }
                        }
                    }
                }
                "eval-resolve" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    let Some(Ok(v)) = toks.first().map(|s| s.parse::<usize>()) else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-resolve",
                            "Usage: eval-resolve <var> [max_resolvents]",
                        );
                        break 'cmd;
                    };
                    let max_res: usize = toks.get(1).and_then(|s| s.parse().ok()).unwrap_or(2048);
                    let f = &stack.last().unwrap().formula;
                    match resolve_var(f, v, max_res) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "eval-resolve", &e),
                        Ok(None) => {
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let cost = transform_work(f, None).cost();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_resolve\",\"var\":{},\"profile\":\"{bprof}\",\"verdict\":\"UNSAT\",\"nodes\":0,\"splits\":0,\"solver_cost\":{cost},\"move_cost\":{cost},\"downstream_cost\":0,\"complete\":true,\"logical_verdict\":\"UNSAT\",\"wall_ms\":{wall:.3}}}",
                                v
                            );
                            } else {
                                let _ = writeln!(out, "eval-resolve v={v} -> UNSAT(imm) | prof={bprof} | SolverCost={cost}");
                            }
                        }
                        Ok(Some((nf, rem, add))) => {
                            let bprof = effective_profile_label(stack.last().unwrap(), &cfg, false);
                            let score = eval_single_formula(
                                &nf,
                                make_rfs_cfg(
                                    stack.last().unwrap(),
                                    &cfg,
                                    false,
                                    cutoff.resolve(active_baseline_cost),
                                ),
                                transform_work(f, Some(&nf)),
                            );
                            let (verdict, nodes, splits, cost) =
                                (score.verdict(), score.nodes, score.splits, score.cost());
                            let details = score.details();
                            let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"eval_resolve\",\"var\":{},\"removed\":{},\"added\":{},\"profile\":\"{bprof}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},{details},\"wall_ms\":{:.3}}}",
                                v, rem, add, verdict, nodes, splits, cost, wall
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "eval-resolve v={:<4} (-{rem}/+{add}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                                v, verdict, nodes, splits, cost, wall
                            );
                            }
                        }
                    }
                }
                "sweep-ops" => {
                    let k: usize = rest.parse().unwrap_or(4).clamp(1, 12);
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let lim = match *cutoff {
                        PilotCutoff::Cost(t) => Some(t),
                        _ => None,
                    };
                    let auto = eval_single_formula(
                        f,
                        make_rfs_cfg(cur_frame, &cfg, false, lim),
                        Work::default(),
                    );
                    let cur_base = if !auto.stopped {
                        let t = auto.cost();
                        baselines.insert(state_key.clone(), t);
                        Some(t)
                    } else {
                        active_baseline_cost
                    };
                    let child_cfg = make_rfs_cfg(cur_frame, &cfg, true, cutoff.resolve(cur_base));
                    let rewrite_cfg =
                        make_rfs_cfg(cur_frame, &cfg, false, cutoff.resolve(cur_base));
                    let bprof = effective_profile_label(cur_frame, &cfg, false);
                    let cprof = effective_profile_label(cur_frame, &cfg, true);
                    let mut rows = vec![(
                        format!("autopilot({})", cfg.split_rule.name()),
                        auto,
                        ExplainMove::Autopilot,
                    )];
                    for rule in [
                        SplitRule::SpCube4,
                        SplitRule::SpTau4,
                        SplitRule::UpBig,
                        SplitRule::BigMs,
                    ] {
                        if rule == cfg.split_rule {
                            continue;
                        }
                        let mut split_bill = Work::default();
                        let plan = metered_split(f, rule, &mut split_bill);
                        if plan.len() == 0 {
                            continue;
                        }
                        let branches = plan
                            .enumerate()
                            .map(|(i, c)| (format!("b{i}"), restrict_formula_lits(f, &c)));
                        let score = eval_branches(
                            f,
                            branches,
                            split_bill,
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((
                            format!("split:{}", rule.name()),
                            score,
                            ExplainMove::Split(rule),
                        ));
                    }

                    let (vars, _, _) = top_degree_vars(f, k);
                    for v in vars {
                        let lp = lit_pos(v);
                        let ln = lit_neg(lp);
                        let branches = [true, false].into_iter().map(|first| {
                            if first {
                                (format!("+{v}"), restrict_formula_lits(f, &[lp]))
                            } else {
                                (format!("-{v}"), restrict_formula_lits(f, &[ln]))
                            }
                        });
                        let score = eval_branches(
                            f,
                            branches,
                            Work::default(),
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((format!("var:{v}"), score, ExplainMove::Var(v)));
                    }

                    let (co_pairs, bridge_pairs) = discover_pairs(f, k);
                    let mut eq_seen: BTreeSet<(usize, usize)> = BTreeSet::new();
                    for p in co_pairs.iter().take(k.min(3)) {
                        if eq_seen.insert((p.v1, p.v2)) {
                            let branches = [true, false].into_iter().map(|first| {
                                if first {
                                    (
                                        format!("eq({},{})", p.v1, p.v2),
                                        substitute_equiv(f, p.v1, p.v2, false),
                                    )
                                } else {
                                    (
                                        format!("neq({},{})", p.v1, p.v2),
                                        substitute_equiv(f, p.v1, p.v2, true),
                                    )
                                }
                            });
                            let score = eval_branches(
                                f,
                                branches,
                                Work::default(),
                                child_cfg.clone(),
                                cfg.eval_all_branches,
                            );
                            rows.push((
                                format!("eq:({},{})", p.v1, p.v2),
                                score,
                                ExplainMove::Eq(p.v1, p.v2),
                            ));
                        }
                        let l1 = lit_from_dimacs(p.dom_l1);
                        let l2 = lit_from_dimacs(p.dom_l2);
                        let branches = [true, false].into_iter().map(|first| {
                            if first {
                                ("+cl".to_string(), add_clause_to_formula(f, &[l1, l2]))
                            } else {
                                (
                                    "~cl".to_string(),
                                    restrict_formula_lits(f, &[lit_neg(l1), lit_neg(l2)]),
                                )
                            }
                        });
                        let score = eval_branches(
                            f,
                            branches,
                            Work::default(),
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((
                            format!("clause:({},{})", p.dom_l1, p.dom_l2),
                            score,
                            ExplainMove::Clause(vec![l1, l2]),
                        ));
                    }
                    for p in bridge_pairs.iter().take(k.min(3)) {
                        if eq_seen.insert((p.v1, p.v2)) {
                            let branches = [true, false].into_iter().map(|first| {
                                if first {
                                    (
                                        format!("eq({},{})", p.v1, p.v2),
                                        substitute_equiv(f, p.v1, p.v2, false),
                                    )
                                } else {
                                    (
                                        format!("neq({},{})", p.v1, p.v2),
                                        substitute_equiv(f, p.v1, p.v2, true),
                                    )
                                }
                            });
                            let score = eval_branches(
                                f,
                                branches,
                                Work::default(),
                                child_cfg.clone(),
                                cfg.eval_all_branches,
                            );
                            rows.push((
                                format!("bridge-eq:({},{})", p.v1, p.v2),
                                score,
                                ExplainMove::Eq(p.v1, p.v2),
                            ));
                        }
                        let l1 = lit_neg(lit_pos(p.v1));
                        let l2 = lit_neg(lit_pos(p.v2));
                        let branches = [true, false].into_iter().map(|first| {
                            if first {
                                ("+cl".to_string(), add_clause_to_formula(f, &[l1, l2]))
                            } else {
                                (
                                    "~cl".to_string(),
                                    restrict_formula_lits(f, &[lit_pos(p.v1), lit_pos(p.v2)]),
                                )
                            }
                        });
                        let score = eval_branches(
                            f,
                            branches,
                            Work::default(),
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((
                            format!("bridge-cl:(-{},-{})", p.v1, p.v2),
                            score,
                            ExplainMove::Clause(vec![l1, l2]),
                        ));
                    }

                    // ER rewrites on top co-occurring pair
                    if let Some(p) = co_pairs.first() {
                        let l1 = lit_from_dimacs(p.dom_l1);
                        let l2 = lit_from_dimacs(p.dom_l2);
                        if let Some((nf, _, _)) = define_or(f, l1, l2) {
                            let score = eval_single_formula(
                                &nf,
                                rewrite_cfg.clone(),
                                transform_work(f, Some(&nf)),
                            );
                            rows.push((
                                format!("def-or:({},{})", p.dom_l1, p.dom_l2),
                                score,
                                ExplainMove::DefOr(l1, l2),
                            ));
                        }
                        if let Some((nf, _, _)) = define_xor2(f, p.v1, p.v2) {
                            let score = eval_single_formula(
                                &nf,
                                rewrite_cfg.clone(),
                                transform_work(f, Some(&nf)),
                            );
                            rows.push((
                                format!("def-xor:({},{})", p.v1, p.v2),
                                score,
                                ExplainMove::DefXor(p.v1, p.v2),
                            ));
                        }
                    }

                    // Partial XOR3 motifs
                    let (partials, _, _) = discover_motifs(f, k.min(2));
                    for px in &partials {
                        let branches = [true, false].into_iter().map(|first| {
                            if first {
                                (
                                    "even".to_string(),
                                    add_xor3_parity(f, px.v1, px.v2, px.v3, false),
                                )
                            } else {
                                (
                                    "odd".to_string(),
                                    add_xor3_parity(f, px.v1, px.v2, px.v3, true),
                                )
                            }
                        });
                        let score = eval_branches(
                            f,
                            branches,
                            Work::default(),
                            child_cfg.clone(),
                            cfg.eval_all_branches,
                        );
                        rows.push((
                            format!("xor3:({},{},{})", px.v1, px.v2, px.v3),
                            score,
                            ExplainMove::Xor3(px.v1, px.v2, px.v3),
                        ));
                        if let Some(mcl) = px.missing.first() {
                            let lits = [
                                lit_from_dimacs(mcl[0]),
                                lit_from_dimacs(mcl[1]),
                                lit_from_dimacs(mcl[2]),
                            ];
                            let neg = [lit_neg(lits[0]), lit_neg(lits[1]), lit_neg(lits[2])];
                            let branches = [true, false].into_iter().map(|first| {
                                if first {
                                    ("+cl".to_string(), add_clause_to_formula(f, &lits))
                                } else {
                                    ("~cl".to_string(), restrict_formula_lits(f, &neg))
                                }
                            });
                            let score = eval_branches(
                                f,
                                branches,
                                Work::default(),
                                child_cfg.clone(),
                                cfg.eval_all_branches,
                            );
                            rows.push((
                                format!("xor-cl:[{},{},{}]", mcl[0], mcl[1], mcl[2]),
                                score,
                                ExplainMove::Clause(lits.to_vec()),
                            ));
                        }
                    }

                    let ranked_moves = write_sweep(
                        &mut out,
                        "sweep_ops",
                        k,
                        cfg.json_mode,
                        bprof,
                        cprof,
                        rows,
                        cmd_start.elapsed().as_secs_f64() * 1000.0,
                    );
                    *last_sweep = Some((state_key.clone(), ranked_moves));
                }
                _ => {
                    handled = false;
                }
            }
        }
        handled
    }
}
