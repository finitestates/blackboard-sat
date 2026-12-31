//! Interactive Pilot state-mutating reduction, rewrite, and split REPL commands.
use super::*;

impl ReplSession {
    #[allow(unused_variables, unused_mut)]
    pub(super) fn dispatch_move<W: Write>(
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
                "apply" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.is_empty() || toks.len() > 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "apply",
                            "Usage: apply <rank> [branch_idx]",
                        );
                        break 'cmd;
                    }
                    let Ok(rank) = toks[0].parse::<usize>() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "apply",
                            "Usage: apply <rank> [branch_idx]",
                        );
                        break 'cmd;
                    };
                    if rank == 0 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "apply",
                            "Rank is 1-based (e.g. 'apply 1')",
                        );
                        break 'cmd;
                    }
                    let branch_idx: usize = if let Some(bi) = toks.get(1) {
                        match bi.parse::<usize>() {
                            Ok(v) => v,
                            Err(_) => {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("Invalid branch index '{bi}'"),
                                );
                                break 'cmd;
                            }
                        }
                    } else {
                        0
                    };
                    let Some((ref shash, ref entries)) = last_sweep else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "apply",
                            "No sweep results yet. Run 'sweep' or 'sweep-ops' first.",
                        );
                        break 'cmd;
                    };
                    if shash != &state_key {
                        emit_error(&mut out, cfg.json_mode, "apply", "Last sweep belongs to a different formula state. Re-run 'sweep' or 'sweep-ops' here.");
                        break 'cmd;
                    }
                    let Some((mname, mv)) = entries.get(rank - 1).cloned() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "apply",
                            &format!(
                                "Rank {rank} out of range (last sweep had {} ranked moves)",
                                entries.len()
                            ),
                        );
                        break 'cmd;
                    };
                    let prev = stack.last().unwrap().clone();
                    let f = &prev.formula;
                    match mv {
                        ExplainMove::Autopilot => {
                            emit_error(&mut out, cfg.json_mode, "apply", "Selected rank is autopilot (not a single commit move); use 'split' or 'pass'.");
                            break 'cmd;
                        }
                        ExplainMove::Split(rule) => {
                            let mut split_bill = Work::default();
                            let plan = metered_split(f, rule, &mut split_bill);
                            if plan.len() == 0 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("No split plan for '{}'", rule.name()),
                                );
                                break 'cmd;
                            }
                            if branch_idx >= plan.len() {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!(
                                        "Branch index {branch_idx} out of range 0..{}",
                                        plan.len()
                                    ),
                                );
                                break 'cmd;
                            }
                            let mut cubes = plan.enumerate();
                            let cube = cubes.clone().nth(branch_idx).map(|(_, c)| c).unwrap();
                            let mut work = prev.work;
                            work += split_bill;
                            let base = work;
                            let Some(cf) = restrict_formula_lits(f, &cube) else {
                                emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                                break 'cmd;
                            };
                            work += transform_work(f, Some(&cf));
                            let lbl =
                                format!("{}:b{branch_idx}{}", rule.name(), format_cube(&cube));
                            let siblings = Siblings::Planned {
                                parent: Arc::new(f.clone()),
                                rule,
                                cubes: {
                                    let _ = &mut cubes;
                                    cubes
                                },
                                skip: Some(branch_idx),
                                base,
                            };
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                            }
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: prev.depth + 1,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings,
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::Var(v) => {
                            if branch_idx >= 2 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("Branch index {branch_idx} out of range 0..2"),
                                );
                                break 'cmd;
                            }
                            let lp = lit_pos(v);
                            let ln = lit_neg(lp);
                            let branches = [
                                (format!("var:+{v}"), restrict_formula_lits(f, &[lp])),
                                (format!("var:-{v}"), restrict_formula_lits(f, &[ln])),
                            ];
                            let other_idx = 1 - branch_idx;
                            let Some(cf) = branches[branch_idx].1.clone() else {
                                emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                                break 'cmd;
                            };
                            let mut sibs = Vec::new();
                            if let Some(sf) = branches[other_idx].1.clone() {
                                let mut sw = prev.work;
                                sw += transform_work(f, Some(&sf));
                                sibs.push((branches[other_idx].0.clone(), sf, sw));
                            }
                            let mut work = prev.work;
                            work += transform_work(f, Some(&cf));
                            let lbl = branches[branch_idx].0.clone();
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                            }
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: prev.depth + 1,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::Eq(v1, v2) => {
                            if branch_idx >= 2 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("Branch index {branch_idx} out of range 0..2"),
                                );
                                break 'cmd;
                            }
                            let branches = [
                                (
                                    format!("eq({v1}=={v2})"),
                                    substitute_equiv(f, v1, v2, false),
                                ),
                                (format!("eq({v1}!={v2})"), substitute_equiv(f, v1, v2, true)),
                            ];
                            let other_idx = 1 - branch_idx;
                            let Some(cf) = branches[branch_idx].1.clone() else {
                                emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                                break 'cmd;
                            };
                            let mut sibs = Vec::new();
                            if let Some(sf) = branches[other_idx].1.clone() {
                                let mut sw = prev.work;
                                sw += transform_work(f, Some(&sf));
                                sibs.push((branches[other_idx].0.clone(), sf, sw));
                            }
                            let mut work = prev.work;
                            work += transform_work(f, Some(&cf));
                            let lbl = branches[branch_idx].0.clone();
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                            }
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: prev.depth + 1,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::Xor3(v1, v2, v3) => {
                            if branch_idx >= 2 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("Branch index {branch_idx} out of range 0..2"),
                                );
                                break 'cmd;
                            }
                            let branches = [
                                (
                                    format!("xor3({v1}^{v2}^{v3}==0)"),
                                    add_xor3_parity(f, v1, v2, v3, false),
                                ),
                                (
                                    format!("xor3({v1}^{v2}^{v3}==1)"),
                                    add_xor3_parity(f, v1, v2, v3, true),
                                ),
                            ];
                            let other_idx = 1 - branch_idx;
                            let Some(cf) = branches[branch_idx].1.clone() else {
                                emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                                break 'cmd;
                            };
                            let mut sibs = Vec::new();
                            if let Some(sf) = branches[other_idx].1.clone() {
                                let mut sw = prev.work;
                                sw += transform_work(f, Some(&sf));
                                sibs.push((branches[other_idx].0.clone(), sf, sw));
                            }
                            let mut work = prev.work;
                            work += transform_work(f, Some(&cf));
                            let lbl = branches[branch_idx].0.clone();
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                            }
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: prev.depth + 1,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::Clause(lits) => {
                            if branch_idx >= 2 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("Branch index {branch_idx} out of range 0..2"),
                                );
                                break 'cmd;
                            }
                            let neg: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                            let branches = [
                                (
                                    format!("clause{}", format_cube(&lits)),
                                    add_clause_to_formula(f, &lits),
                                ),
                                (
                                    format!("~clause{}", format_cube(&neg)),
                                    restrict_formula_lits(f, &neg),
                                ),
                            ];
                            let other_idx = 1 - branch_idx;
                            let Some(cf) = branches[branch_idx].1.clone() else {
                                emit_info(&mut out, cfg.json_mode, "apply", &format!("apply #{rank} ({mname}) branch {branch_idx} -> immediately UNSAT!"));
                                break 'cmd;
                            };
                            let mut sibs = Vec::new();
                            if let Some(sf) = branches[other_idx].1.clone() {
                                let mut sw = prev.work;
                                sw += transform_work(f, Some(&sf));
                                sibs.push((branches[other_idx].0.clone(), sf, sw));
                            }
                            let mut work = prev.work;
                            work += transform_work(f, Some(&cf));
                            let lbl = branches[branch_idx].0.clone();
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"branch\":{branch_idx},\"label\":\"{}\"}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(out, "apply #{rank} ({mname}) -> entered {lbl}");
                            }
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: prev.depth + 1,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::DefOr(l1, l2) | ExplainMove::DefAnd(l1, l2) => {
                            let is_and = matches!(mv, ExplainMove::DefAnd(..));
                            let res = if is_and {
                                define_and(f, l1, l2)
                            } else {
                                define_or(f, l1, l2)
                            };
                            let Some((nf, z, rew)) = res else {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    "Formula already UNSAT or invalid literals",
                                );
                                break 'cmd;
                            };
                            let op = if is_and { "def-and" } else { "def-or" };
                            let lbl = format!("{op}:z{z}");
                            let mut work = prev.work;
                            work += transform_work(f, Some(&nf));
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"label\":\"{}\",\"new_var\":{z},\"rewritten\":{rew}}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(
                                    out,
                                    "apply #{rank} ({mname}) -> {lbl} (rewrote {rew} clauses)"
                                );
                            }
                            stack.push(PilotFrame {
                                formula: nf,
                                label: lbl,
                                depth: prev.depth,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::DefXor(v1, v2) => {
                            let Some((nf, z, comp)) = define_xor2(f, v1, v2) else {
                                emit_info(
                                    &mut out,
                                    cfg.json_mode,
                                    "apply",
                                    &format!("apply #{rank} ({mname}) -> immediately UNSAT!"),
                                );
                                break 'cmd;
                            };
                            let lbl = format!("def-xor:z{z}");
                            let mut work = prev.work;
                            work += transform_work(f, Some(&nf));
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"label\":\"{}\",\"new_var\":{z},\"compressed_pairs\":{comp}}}", json_escape(&mname), json_escape(&lbl));
                            } else {
                                let _ = writeln!(
                                    out,
                                    "apply #{rank} ({mname}) -> {lbl} (compressed {comp} pairs)"
                                );
                            }
                            stack.push(PilotFrame {
                                formula: nf,
                                label: lbl,
                                depth: prev.depth,
                                subtree_flags: prev.subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        ExplainMove::Resolve(v, max_res) => match resolve_var(f, v, max_res) {
                            Err(e) => emit_error(&mut out, cfg.json_mode, "apply", &e),
                            Ok(None) => emit_info(
                                &mut out,
                                cfg.json_mode,
                                "apply",
                                &format!("apply #{rank} ({mname}) -> UNSAT!"),
                            ),
                            Ok(Some((nf, rem, add))) => {
                                let lbl = format!("resolve:{v}");
                                let mut work = prev.work;
                                work += transform_work(f, Some(&nf));
                                if cfg.json_mode {
                                    let _ = writeln!(out, "{{\"event\":\"apply\",\"rank\":{rank},\"move\":\"{}\",\"label\":\"{}\",\"removed\":{rem},\"added\":{add}}}", json_escape(&mname), json_escape(&lbl));
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "apply #{rank} ({mname}) -> {lbl} (-{rem}/+{add})"
                                    );
                                }
                                stack.push(PilotFrame {
                                    formula: nf,
                                    label: lbl,
                                    depth: prev.depth,
                                    subtree_flags: prev.subtree_flags,
                                    work,
                                    siblings: Siblings::Empty,
                                    explored_siblings: Vec::new(),
                                });
                                write_status(
                                    &mut out,
                                    stack.last().unwrap(),
                                    stack.len() - 1,
                                    &cfg,
                                );
                            }
                        },
                        ExplainMove::DefOr1(..)
                        | ExplainMove::DefIte(..)
                        | ExplainMove::Bva(..)
                        | ExplainMove::AddClause(..)
                        | ExplainMove::ResPair(..)
                        | ExplainMove::HbrPair(..)
                        | ExplainMove::HbrAll(..)
                        | ExplainMove::Bridge(..)
                        | ExplainMove::DelClause(..)
                        | ExplainMove::Assume(..)
                        | ExplainMove::Subst(..)
                        | ExplainMove::XorK(..)
                        | ExplainMove::Card(..) => {
                            emit_error(&mut out, cfg.json_mode, "apply", "Selected move variant is not produced by sweep; run its command directly.");
                        }
                    }
                }

                "fl-local" => {
                    if rest.is_empty() {
                        emit_error(
                        &mut out,
                        cfg.json_mode,
                        "fl-local",
                        "Usage: fl-local [cands|cone] [hops=0..4] [limit=1..64] <var|lit|@selector> [...]",
                    );
                        break 'cmd;
                    }
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let mut selector_cost = 0u64;
                    let expanded = match resolve_seq_selectors(
                        f,
                        &cfg,
                        "fl-local",
                        rest,
                        &mut selector_cost,
                    ) {
                        Ok(s) => s,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "fl-local", &e);
                            break 'cmd;
                        }
                    };
                    let spec = match parse_fl_local_spec(&expanded, f.num_vars) {
                        Ok(sp) => sp,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "fl-local", &e);
                            break 'cmd;
                        }
                    };
                    let mut undo = crate::reduce::UndoStack::default();
                    let mut model = None;
                    let (outcome, fls) = match run_fl_local(
                        f, cur_frame, &cfg, &spec, None, &mut undo, &mut model,
                    ) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "fl-local", &e);
                            break 'cmd;
                        }
                    };
                    let mut work = cur_frame.work;
                    let (step_work, label, terminal_status, next_formula) = match outcome {
                        SeqStepOutcome::Terminal(st, w, lbl) => (w, lbl, Some(st), None),
                        SeqStepOutcome::Next(nf, w, lbl) => (w, lbl, None, Some(nf)),
                    };
                    work += step_work;
                    let cost = step_work.cost();
                    let cum = work.cost();
                    if let Some(st) = terminal_status {
                        stack.push(PilotFrame {
                            formula: f.clone(),
                            label,
                            work,
                            depth: cur_frame.depth,
                            subtree_flags: cur_frame.subtree_flags,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        if cfg.json_mode {
                            let _ = writeln!(
                            out,
                            "{{\"event\":\"fl_local\",\"mode\":\"{}\",\"hops\":{},\"seeds\":{},\"cone_vars\":{},\"cone_clauses\":{},\"cands_selected\":{},\"cands_probed\":{},\"polarities_probed\":{},\"units\":{},\"equivs\":{},\"transient_bins\":{},\"published_bins\":{},\"materialized_bins\":{},\"bins\":{},\"outcome\":\"{}\",\"cost\":{},\"selector_cost\":{},\"cum_cost\":{}}}",
                            fls.mode, fls.hops, fls.seeds, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed, fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, fls.materialized_bins, st, cost, selector_cost, cum
                        );
                        } else {
                            let _ = writeln!(
                            out,
                            "fl-local {} (hops={}, cone={}v/{}c, selected={}, probed={}, polarities={}) -> {}! (u={}, eq={}, transient={}, published={}, retained={}, cost={}, sel_cost={}, cum_cost={})",
                            fls.mode, fls.hops, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed, st, fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, cost, selector_cost, cum
                        );
                        }
                    } else if let Some(nf) = next_formula {
                        let (sn0, _, _, _, _, _) =
                            formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                        let (sn1, _, _, _, _, _) =
                            formula_metrics(&nf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                        stack.push(PilotFrame {
                            formula: nf,
                            label,
                            work,
                            depth: cur_frame.depth,
                            subtree_flags: cur_frame.subtree_flags,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        if cfg.json_mode {
                            let _ = writeln!(
                            out,
                            "{{\"event\":\"fl_local\",\"mode\":\"{}\",\"hops\":{},\"seeds\":{},\"cone_vars\":{},\"cone_clauses\":{},\"cands_selected\":{},\"cands_probed\":{},\"polarities_probed\":{},\"units\":{},\"equivs\":{},\"transient_bins\":{},\"published_bins\":{},\"materialized_bins\":{},\"bins\":{},\"outcome\":\"REDUCED\",\"n\":{},\"dn\":{},\"m\":{},\"dm\":{},\"cost\":{},\"selector_cost\":{},\"cum_cost\":{}}}",
                            fls.mode, fls.hops, fls.seeds, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed, fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, fls.materialized_bins,
                            sn1.vars, sn1.vars as i64 - sn0.vars as i64, sn1.clauses, sn1.clauses as i64 - sn0.clauses as i64,
                            cost, selector_cost, cum
                        );
                        } else {
                            let _ = writeln!(
                            out,
                            "fl-local {} (hops={}, cone={}v/{}c, selected={}, probed={}, polarities={}) -> REDUCED: n={} ({:+}) m={} ({:+}) | u={} eq={} transient={} published={} retained={} | cost={} sel_cost={} cum_cost={}",
                            fls.mode, fls.hops, fls.cone_vars, fls.cone_clauses, fls.cands_selected, fls.cands_probed, fls.polarities_probed,
                            sn1.vars, sn1.vars as i64 - sn0.vars as i64, sn1.clauses, sn1.clauses as i64 - sn0.clauses as i64,
                            fls.units, fls.equivs, fls.transient_bins, fls.published_bins, fls.materialized_bins, cost, selector_cost, cum
                        );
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
                        break 'cmd;
                    }
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let (sn0, _, a2_0, _, _, _) =
                        formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                    let bb = Arc::new(GlobalBlackboard::new(f.num_vars));
                    let rcfg = match make_reduce_cfg(cur_frame, &cfg, rest) {
                        Ok(rc) => rc,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "pass", &e);
                            break 'cmd;
                        }
                    };
                    let (outcome, rstats) = reduce_with_config(f, &bb, rcfg);
                    let mut work = cur_frame.work;
                    work += rstats.work;
                    let cum = work.cost();
                    let cost = cum.saturating_sub(cur_frame.work.cost());
                    // Retain the input as an inspectable, undoable terminal checkpoint.
                    if !matches!(outcome, ReduceOutcome::Reduced(..)) {
                        let result = if matches!(outcome, ReduceOutcome::Unsat) {
                            "UNSAT"
                        } else {
                            "SAT"
                        };
                        stack.push(PilotFrame {
                            formula: f.clone(),
                            label: format!("pass:{rest}:{result}"),
                            work,
                            depth: cur_frame.depth,
                            subtree_flags: cur_frame.subtree_flags,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                    }
                    match outcome {
                        ReduceOutcome::Unsat => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"UNSAT\",\"cost\":{},\"cum_cost\":{}}}",
                                json_escape(rest),
                                cost,
                                cum
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "pass {rest} -> UNSAT! (cost={cost}, cum_cost={cum})"
                                );
                            }
                        }
                        ReduceOutcome::Sat(_) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"SAT\",\"cost\":{},\"cum_cost\":{}}}",
                                json_escape(rest),
                                cost,
                                cum
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "pass {rest} -> SAT! (cost={cost}, cum_cost={cum})"
                                );
                            }
                        }
                        ReduceOutcome::Reduced(rf, _) => {
                            let (sn1, _, a2_1, _, _, _) =
                                formula_metrics(&rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"pass\",\"pass\":\"{}\",\"outcome\":\"REDUCED\",\"n_before\":{},\"n_after\":{},\"m2_before\":{},\"m2_after\":{},\"a2_before\":{:.4},\"a2_after\":{:.4},\"cost\":{},\"cum_cost\":{}}}",
                                json_escape(rest),
                                sn0.vars,
                                sn1.vars,
                                sn0.bins,
                                sn1.bins,
                                a2_0,
                                a2_1,
                                cost,
                                cum
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "pass {rest} -> n: {}->{} ({:+}) m2: {}->{} ({:+}) a2: {:.3}->{:.3} | cost={}",
                                sn0.vars,
                                sn1.vars,
                                sn1.vars as isize - sn0.vars as isize,
                                sn0.bins,
                                sn1.bins,
                                sn1.bins as isize - sn0.bins as isize,
                                a2_0,
                                a2_1,
                                cost
                            );
                            }
                            let prev = stack.last().unwrap();
                            let next_flags = if rest == "full" && prev.depth == 0 {
                                let has_algebra = rstats.final_has_xor
                                    || rstats.final_has_amo
                                    || rstats.t1_amk_stabs > 0
                                    || rstats.t3_gate_equivs > 0
                                    || rstats.t3_gate_bve_vars > 0;
                                let t3_struct_hits = rstats.t0_oneway_subsumed
                                    + rstats.t0_oneway_strengthened
                                    + rstats.t3_oneway_trd
                                    + rstats.t3_fwd_subsumed
                                    + rstats.t3_ssr_lits
                                    + rstats.t3_vivify_at
                                    + rstats.t3_vivify_lits
                                    + rstats.t3_bve_vars;
                                let low_structure = !has_algebra
                                    && rf.num_clauses() >= 64
                                    && t3_struct_hits * 20 <= rf.num_clauses();
                                SubtreeFlags {
                                    has_xor: rstats.final_has_xor,
                                    has_amo: rstats.final_has_amo,
                                    low_structure,
                                }
                            } else {
                                prev.subtree_flags
                            };
                            let next_depth = prev.depth;
                            stack.push(PilotFrame {
                                formula: rf,
                                label: format!("pass:{rest}"),
                                work,
                                depth: next_depth,
                                subtree_flags: next_flags,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "split" => {
                    let mut toks = rest.split_whitespace();
                    let Some(rule_str) = toks.next() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "split",
                            "Usage: split <rule> [branch_idx]",
                        );
                        break 'cmd;
                    };
                    let idx: usize = match toks.next() {
                        None => 0,
                        Some(s) => match s.parse::<usize>() {
                            Ok(v) => v,
                            Err(_) => {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "split",
                                    &format!("Invalid branch index '{s}'"),
                                );
                                break 'cmd;
                            }
                        },
                    };
                    if let Some(extra) = toks.next() {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "split",
                            &format!("Unexpected argument '{extra}'"),
                        );
                        break 'cmd;
                    }
                    let rule = match SplitRule::parse(rule_str) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "split",
                                &format!("Invalid split rule: {e}"),
                            );
                            break 'cmd;
                        }
                    };
                    let f = &stack.last().unwrap().formula;
                    let mut split_bill = Work::default();
                    let cubes = metered_split(f, rule, &mut split_bill);
                    if idx >= cubes.len() {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "split",
                            &format!(
                                "Branch index {idx} out of range (rule produced {} cubes)",
                                cubes.len()
                            ),
                        );
                        break 'cmd;
                    }
                    let cube = cubes.clone().nth(idx).unwrap();
                    let Some(cf) = restrict_formula_lits(f, &cube) else {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "split",
                            &format!("Chosen branch {idx} immediately UNSAT!"),
                        );
                        break 'cmd;
                    };
                    let prev = stack.last().unwrap();
                    let mut base = prev.work;
                    base += split_bill;
                    let mut work = base;
                    work += transform_work(f, Some(&cf));
                    let siblings = Siblings::Planned {
                        parent: Arc::new(f.clone()),
                        rule,
                        cubes: cubes.enumerate(),
                        skip: Some(idx),
                        base,
                    };
                    let lbl = format!("{}:b{idx}{}", rule.name(), format_cube(&cube));
                    stack.push(PilotFrame {
                        formula: cf,
                        label: lbl.clone(),
                        depth: prev.depth + 1,
                        subtree_flags: prev.subtree_flags,
                        work,
                        siblings,
                        explored_siblings: vec![lbl],
                    });
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                }
                "branch" => {
                    let cubes = match parse_cube_specs(rest) {
                        Ok(c) => c,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "branch", &e);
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
                            "branch",
                            &format!(
                                "Literal {} out of range 1..={}",
                                lit_to_dimacs(bad),
                                f.num_vars
                            ),
                        );
                        break 'cmd;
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
                        let _ = writeln!(
                            out,
                            "branch cover={} | cubes={}",
                            format_cover(cov),
                            format_cubes(&cubes)
                        );
                    }
                    let mut sibs = Vec::new();
                    let mut chosen: Option<Formula> = None;
                    for (bi, cube) in cubes.iter().enumerate() {
                        let restricted = restrict_formula_lits(f, cube);
                        if bi == 0 {
                            chosen = restricted;
                        } else if let Some(sf) = restricted {
                            let mut sib_work = stack.last().unwrap().work;
                            sib_work += transform_work(f, Some(&sf));
                            sibs.push((format!("manual:b{bi}{}", format_cube(cube)), sf, sib_work));
                        }
                    }
                    sibs.reverse();
                    match chosen {
                        None => {
                            emit_info(
                                &mut out,
                                cfg.json_mode,
                                "branch",
                                "Branch 0 immediately UNSAT!",
                            );
                        }
                        Some(cf) => {
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&cf));
                            let lbl = format!("manual:b0{}", format_cube(&cubes[0]));
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: stack.last().unwrap().depth + 1,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "eqsplit" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eqsplit",
                            "Usage: eqsplit <v1> <v2>",
                        );
                        break 'cmd;
                    }
                    let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eqsplit",
                            "Usage: eqsplit <v1> <v2>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eqsplit",
                            &format!("Variables ({v1}, {v2}) out of range 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    if v1 == v2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eqsplit",
                            &format!("eqsplit requires two distinct variables (got {v1} and {v2})"),
                        );
                        break 'cmd;
                    }
                    let f_eq = substitute_equiv(f, v1, v2, false);
                    let f_neq = substitute_equiv(f, v1, v2, true);
                    let mut sibs = Vec::new();
                    if let Some(sf) = f_neq {
                        let mut sib_work = stack.last().unwrap().work;
                        sib_work += transform_work(f, Some(&sf));
                        sibs.push((format!("eq({v1}!={v2})"), sf, sib_work));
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
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&cf));
                            let lbl = format!("eq({v1}=={v2})");
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: stack.last().unwrap().depth + 1,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "xorsplit" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() < 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "xorsplit",
                            "Usage: xorsplit <v1> <v2> [v3 ...]",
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
                                    "xorsplit",
                                    "Usage: xorsplit <v1> <v2> [v3 ...]",
                                );
                                break 'cmd;
                            }
                        }
                    }
                    let f = &stack.last().unwrap().formula;
                    let mut seen: BTreeSet<usize> = BTreeSet::new();
                    for &v in &vars {
                        if v == 0 || v > f.num_vars {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "xorsplit",
                                &format!("Variable {v} out of range 1..={}", f.num_vars),
                            );
                            break 'cmd;
                        }
                        if !seen.insert(v) {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "xorsplit",
                                &format!("xorsplit requires distinct variables (duplicate {v})"),
                            );
                            break 'cmd;
                        }
                    }
                    let (lbl_even, lbl_odd, f_even, f_odd, aux_count) = if vars.len() == 3 {
                        let (v1, v2, v3) = (vars[0], vars[1], vars[2]);
                        (
                            format!("xor3({v1}^{v2}^{v3}==0)"),
                            format!("xor3({v1}^{v2}^{v3}==1)"),
                            add_xor3_parity(f, v1, v2, v3, false),
                            add_xor3_parity(f, v1, v2, v3, true),
                            0usize,
                        )
                    } else {
                        let vstr = vars
                            .iter()
                            .map(|v| v.to_string())
                            .collect::<Vec<_>>()
                            .join("^");
                        let e = match add_xor_parity(f, &vars, false) {
                            Ok(res) => res,
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "xorsplit", &e);
                                break 'cmd;
                            }
                        };
                        let o = match add_xor_parity(f, &vars, true) {
                            Ok(res) => res,
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "xorsplit", &e);
                                break 'cmd;
                            }
                        };
                        let ac = e.as_ref().map(|(_, av, _)| av.len()).unwrap_or(0);
                        (
                            format!("xor({vstr}==0)"),
                            format!("xor({vstr}==1)"),
                            e.map(|(nf, _, _)| nf),
                            o.map(|(nf, _, _)| nf),
                            ac,
                        )
                    };
                    if vars.len() != 3 {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"xorsplit\",\"vars\":{},\"aux_vars\":{aux_count}}}",
                                json_usize_slice(&vars)
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "xorsplit k={} ({lbl_even} | {lbl_odd}) aux_vars={aux_count}",
                                vars.len()
                            );
                        }
                    }
                    let mut sibs = Vec::new();
                    if let Some(sf) = f_odd {
                        let mut sib_work = stack.last().unwrap().work;
                        sib_work += transform_work(f, Some(&sf));
                        sibs.push((lbl_odd.clone(), sf, sib_work));
                    }
                    match f_even {
                        None => {
                            emit_info(
                                &mut out,
                                cfg.json_mode,
                                "xorsplit",
                                &format!("Branch {lbl_even} immediately UNSAT!"),
                            );
                        }
                        Some(cf) => {
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&cf));
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl_even.clone(),
                                depth: stack.last().unwrap().depth + 1,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl_even],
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
                            break 'cmd;
                        }
                    };
                    let neg_cube: Vec<Lit> = lits.iter().map(|&l| lit_neg(l)).collect();
                    let f_pos = add_clause_to_formula(f, &lits);
                    let f_neg = restrict_formula_lits(f, &neg_cube);
                    let mut sibs = Vec::new();
                    if let Some(sf) = f_neg {
                        let mut sib_work = stack.last().unwrap().work;
                        sib_work += transform_work(f, Some(&sf));
                        sibs.push((
                            format!("clause_neg{}", format_cube(&neg_cube)),
                            sf,
                            sib_work,
                        ));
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
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&cf));
                            let lbl = format!("clause{}", format_cube(&lits));
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl.clone(),
                                depth: stack.last().unwrap().depth + 1,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "def-or1" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "def-or1",
                                "Usage: def-or1 <l1> <l2> (two distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "def-or1", &e);
                            break 'cmd;
                        }
                    };
                    match define_or_onesided(f, lits[0], lits[1]) {
                        None => emit_error(
                            &mut out,
                            cfg.json_mode,
                            "def-or1",
                            "Formula already UNSAT or invalid literals",
                        ),
                        Some((nf, z, rew)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"def_or1\",\"lits\":{},\"new_var\":{},\"rewritten\":{}}}",
                                json_lits(&lits), z, rew
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "def-or1 z={z} => ({} \\/ {}) [one-sided] | rewrote {rew} clauses",
                                lit_to_dimacs(lits[0]), lit_to_dimacs(lits[1])
                            );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("def-or1:z{z}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "bva" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() >= 2 => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "bva",
                                "Usage: bva <l1> <l2> [l3 ...] (at least 2 distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "bva", &e);
                            break 'cmd;
                        }
                    };
                    match define_bva(f, &lits) {
                        None => emit_error(
                            &mut out,
                            cfg.json_mode,
                            "bva",
                            "No complete biclique matched (or duplicate variables / UNSAT)",
                        ),
                        Some((nf, z, matched, q)) => {
                            let added = lits.len() + q;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"bva\",\"lits\":{},\"new_var\":{},\"matched_clauses\":{},\"rem_count\":{},\"added_clauses\":{}}}",
                                json_lits(&lits), z, matched, q, added
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "bva z={z} on {} | replaced {matched} clauses with {added} (q={q} remainders)",
                                format_cube(&lits)
                            );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("bva:z{z}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "def-ite" => {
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
                                "def-ite",
                                "Usage: def-ite <c> <t> <e> (three distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "def-ite", &e);
                            break 'cmd;
                        }
                    };
                    match define_ite(f, lits[0], lits[1], lits[2]) {
                        None => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "def_ite",
                            "def-ite -> immediately UNSAT!",
                        ),
                        Some((nf, z, pairs)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"def_ite\",\"lits\":{},\"new_var\":{},\"compressed_pairs\":{}}}",
                                json_lits(&lits), z, pairs
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "def-ite z={z} <-> ITE({}, {}, {}) | compressed {pairs} pairs",
                                    lit_to_dimacs(lits[0]),
                                    lit_to_dimacs(lits[1]),
                                    lit_to_dimacs(lits[2])
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("def-ite:z{z}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "add-clause" => {
                    let f = &stack.last().unwrap().formula;
                    let (req_rup, lit_str) = parse_rup_flag(rest);
                    let lits = match parse_lits_in_range(lit_str, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "add-clause", &e);
                            break 'cmd;
                        }
                    };
                    match add_lemma_clause(f, &lits, req_rup) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "add-clause", &e),
                        Ok((None, rup)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_cost\":{},\"outcome\":\"UNSAT\"}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.cost
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "add-clause {} [proof={}] -> immediately UNSAT!",
                                    format_cube(&lits),
                                    rup.status.as_str()
                                );
                            }
                        }
                        Ok((Some(nf), rup)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"add_clause\",\"clause\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_cost\":{}}}",
                                json_lits(&lits), rup.status.as_str(), json_escape(&rup.probe_status), rup.cost
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "add-clause {} | proof={} ({}, rup_cost={})",
                                    format_cube(&lits),
                                    rup.status.as_str(),
                                    rup.probe_status,
                                    rup.cost
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += rup.move_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("add-clause:{}", rup.status.as_str()),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "res-pair" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "res-pair",
                            "Usage: res-pair <cid1> <cid2>",
                        );
                        break 'cmd;
                    }
                    let (Ok(c1), Ok(c2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "res-pair",
                            "Usage: res-pair <cid1> <cid2>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    match resolve_clause_pair(f, c1, c2) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "res-pair", &e),
                        Ok(None) => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "res_pair",
                            &format!("res-pair ({c1},{c2}) -> immediately UNSAT!"),
                        ),
                        Ok(Some((nf, pv, res_cl, already))) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"res_pair\",\"cid1\":{c1},\"cid2\":{c2},\"pivot_var\":{pv},\"resolvent\":{},\"already_present\":{already}}}",
                                json_lits(&res_cl)
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "res-pair ({c1},{c2}) pivot={pv} -> {} (already={already})",
                                    format_cube(&res_cl)
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("res-pair:{c1},{c2}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "hbr" => {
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
                            Ok(_) => Err("Usage: hbr [<l1> <l2> | all [limit]]".to_string()),
                            Err(e) => Err(e),
                        }
                    };
                    match res {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "hbr", &e),
                        Ok(None) => {
                            emit_info(&mut out, cfg.json_mode, "hbr", "hbr -> immediately UNSAT!")
                        }
                        Ok(Some((nf, ab, au))) => {
                            if cfg.json_mode {
                                let _ = writeln!(out, "{{\"event\":\"hbr\",\"added_bins\":{ab},\"added_units\":{au}}}");
                            } else {
                                let _ = writeln!(out, "hbr | added {ab} binaries, {au} units");
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("hbr:+{ab}b+{au}u"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "bridge" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_lits_in_range(rest, f.num_vars) {
                        Ok(v) if v.len() == 2 && lit_var(v[0]) != lit_var(v[1]) => v,
                        Ok(_) => {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "bridge",
                                "Usage: bridge <l1> <l2> (two distinct vars)",
                            );
                            break 'cmd;
                        }
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "bridge", &e);
                            break 'cmd;
                        }
                    };
                    match apply_bridge(f, lits[0], lits[1]) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "bridge", &e),
                        Ok(None) => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "bridge",
                            "bridge -> immediately UNSAT!",
                        ),
                        Ok(Some(BridgeResult::Hbr {
                            formula: nf,
                            added_bins,
                            added_units,
                            c_pos,
                            c_neg,
                        })) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"bridge\",\"lits\":{},\"mode\":\"hbr\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"added_bins\":{added_bins},\"added_units\":{added_units}}}",
                                json_lits(&lits)
                            );
                            } else {
                                let _ = writeln!(out, "bridge {} [hbr c+={c_pos} c-={c_neg}] | +{added_bins}b +{added_units}u", format_cube(&lits));
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: "bridge:hbr".to_string(),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                        Ok(Some(BridgeResult::Factorized {
                            formula: nf,
                            z,
                            rewritten,
                            c_pos,
                            c_neg,
                        })) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"bridge\",\"lits\":{},\"mode\":\"factorize\",\"c_pos\":{c_pos},\"c_neg\":{c_neg},\"new_var\":{z},\"rewritten\":{rewritten}}}",
                                json_lits(&lits)
                            );
                            } else {
                                let _ = writeln!(out, "bridge {} [factorize z={z} c+={c_pos} c-={c_neg}] | rewrote {rewritten} clauses", format_cube(&lits));
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("bridge:z{z}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "del-clause" => {
                    let f = &stack.last().unwrap().formula;
                    let (req_rup, cid_str) = parse_rup_flag(rest);
                    let Ok(cid) = cid_str.parse::<usize>() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "del-clause",
                            "Usage: del-clause [--rup] <cid>",
                        );
                        break 'cmd;
                    };
                    match delete_clause(f, cid, req_rup) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "del-clause", &e),
                        Ok((nf, removed, rup)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"del_clause\",\"cid\":{cid},\"removed\":{},\"proof\":\"{}\",\"probe_status\":\"{}\",\"rup_cost\":{}}}",
                                json_lits(&removed), rup.status.as_str(), json_escape(&rup.probe_status), rup.cost
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "del-clause [{cid}] {} | proof={} ({})",
                                    format_cube(&removed),
                                    rup.status.as_str(),
                                    rup.probe_status
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += rup.move_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("del-clause:{cid}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "assume" => {
                    let f = &stack.last().unwrap().formula;
                    let lits = match parse_assumptions(rest, f) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "assume", &e);
                            break 'cmd;
                        }
                    };
                    let autarky = is_autarky(f, &lits);
                    match restrict_formula_lits(f, &lits) {
                        None => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "assume",
                            &format!("assume {} -> immediately UNSAT!", format_cube(&lits)),
                        ),
                        Some(nf) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    "{{\"event\":\"assume\",\"lits\":{},\"autarky\":{autarky}}}",
                                    json_lits(&lits)
                                );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "assume {} | autarky={autarky}",
                                    format_cube(&lits)
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("assume{}", format_cube(&lits)),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "subst" => {
                    let f = &stack.last().unwrap().formula;
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(&mut out, cfg.json_mode, "subst", "Usage: subst <var> <lit>");
                        break 'cmd;
                    }
                    let (Ok(v), Ok(dlit)) = (toks[0].parse::<usize>(), toks[1].parse::<i32>())
                    else {
                        emit_error(&mut out, cfg.json_mode, "subst", "Usage: subst <var> <lit>");
                        break 'cmd;
                    };
                    if dlit == 0 {
                        emit_error(&mut out, cfg.json_mode, "subst", "Literal cannot be 0");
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
                            "subst",
                            &format!("Requires distinct valid vars in 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    match substitute_equiv(f, lit_var(lit), v, lit_is_neg(lit)) {
                        None => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "subst",
                            &format!("subst {v}:={dlit} -> immediately UNSAT!"),
                        ),
                        Some(nf) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    "{{\"event\":\"subst\",\"var\":{v},\"lit\":{dlit}}}"
                                );
                            } else {
                                let _ = writeln!(out, "subst x_{v} := {dlit}");
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("subst:{v}:={dlit}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "card-split" => {
                    let f = &stack.last().unwrap().formula;
                    let (lits, bound) = match parse_card_spec(rest, f.num_vars) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "card-split", &e);
                            break 'cmd;
                        }
                    };
                    let le_res = match add_at_most_k(f, &lits, bound) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "card-split", &e);
                            break 'cmd;
                        }
                    };
                    let ge_res = match add_at_least_k(f, &lits, bound + 1) {
                        Ok(r) => r,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "card-split", &e);
                            break 'cmd;
                        }
                    };
                    let lbl_le = format!("card<={bound}{}", format_cube(&lits));
                    let lbl_ge = format!("card>={}{}", bound + 1, format_cube(&lits));
                    let mut sibs = Vec::new();
                    if let Some((sf, _, _)) = ge_res {
                        let mut sib_work = stack.last().unwrap().work;
                        sib_work += transform_work(f, Some(&sf));
                        sibs.push((lbl_ge.clone(), sf, sib_work));
                    }
                    match le_res {
                        None => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "card_split",
                            &format!("Branch {lbl_le} immediately UNSAT!"),
                        ),
                        Some((cf, aux, _)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"card_split\",\"lits\":{},\"bound\":{bound},\"aux_vars\":{}}}",
                                json_lits(&lits), aux.len()
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "card-split ({lbl_le} | {lbl_ge}) aux_vars={}",
                                    aux.len()
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&cf));
                            stack.push(PilotFrame {
                                formula: cf,
                                label: lbl_le.clone(),
                                depth: stack.last().unwrap().depth + 1,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Ready(sibs),
                                explored_siblings: vec![lbl_le],
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "def-or" | "def-and" => {
                    let is_and = cmd == "def-and";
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
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"{}\",\"lits\":{},\"new_var\":{},\"rewritten\":{}}}",
                                if is_and { "def_and" } else { "def_or" },
                                json_lits(&lits),
                                z,
                                rew
                            );
                            } else {
                                let op = if is_and { "/\\" } else { "\\/" };
                                let _ = writeln!(
                                    out,
                                    "{cmd} z={z} <-> ({} {op} {}) | rewrote {rew} clauses",
                                    lit_to_dimacs(lits[0]),
                                    lit_to_dimacs(lits[1])
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("{cmd}:z{z}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "def-xor" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.len() != 2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "def-xor",
                            "Usage: def-xor <v1> <v2>",
                        );
                        break 'cmd;
                    }
                    let (Ok(v1), Ok(v2)) = (toks[0].parse::<usize>(), toks[1].parse::<usize>())
                    else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "def-xor",
                            "Usage: def-xor <v1> <v2>",
                        );
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    if v1 == 0 || v2 == 0 || v1 > f.num_vars || v2 > f.num_vars || v1 == v2 {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "def-xor",
                            &format!("Requires two distinct vars in 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    match define_xor2(f, v1, v2) {
                        None => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "def_xor",
                            &format!("def-xor ({v1}^{v2}) -> immediately UNSAT!"),
                        ),
                        Some((nf, z, comp)) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"def_xor\",\"v1\":{},\"v2\":{},\"new_var\":{},\"compressed_pairs\":{}}}",
                                v1, v2, z, comp
                            );
                            } else {
                                let _ = writeln!(out, "def-xor z={z} <-> ({v1} ^ {v2}) | compressed {comp} XOR-clause pairs");
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("def-xor:z{z}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                "resolve" => {
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    let Some(Ok(v)) = toks.first().map(|s| s.parse::<usize>()) else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "resolve",
                            "Usage: resolve <var> [max_resolvents]",
                        );
                        break 'cmd;
                    };
                    let max_res: usize = toks.get(1).and_then(|s| s.parse().ok()).unwrap_or(2048);
                    let f = &stack.last().unwrap().formula;
                    match resolve_var(f, v, max_res) {
                        Err(e) => emit_error(&mut out, cfg.json_mode, "resolve", &e),
                        Ok(None) => emit_info(
                            &mut out,
                            cfg.json_mode,
                            "resolve",
                            &format!("resolve {v} -> UNSAT!"),
                        ),
                        Ok(Some((nf, rem, add))) => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"resolve\",\"var\":{},\"removed\":{},\"added\":{}}}",
                                v, rem, add
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "resolve v={v} | removed {rem} clauses, added {add} resolvents"
                                );
                            }
                            let mut work = stack.last().unwrap().work;
                            work += transform_work(f, Some(&nf));
                            stack.push(PilotFrame {
                                formula: nf,
                                label: format!("resolve:{v}"),
                                depth: stack.last().unwrap().depth,
                                subtree_flags: stack.last().unwrap().subtree_flags,
                                work,
                                siblings: Siblings::Empty,
                                explored_siblings: Vec::new(),
                            });
                            write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                        }
                    }
                }
                _ => {
                    handled = false;
                }
            }
        }
        handled
    }
}
