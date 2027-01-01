//! Interactive Pilot REPL session state, dispatch loop, navigation, configuration,
//! checkpointing, and policy commands.
mod eval;
mod inspect;
mod moves;

use super::*;

pub(super) fn signed_model(m: &[u8]) -> Vec<i64> {
    (1..m.len())
        .map(|v| if m[v] == 0 { -(v as i64) } else { v as i64 })
        .collect()
}

pub(super) struct ReplSession {
    pub(super) cfg: PilotConfig,
    pub(super) stack: Vec<PilotFrame>,
    pub(super) cutoff: PilotCutoff,
    pub(super) baselines: BTreeMap<String, u64>,
    pub(super) last_sweep: Option<(String, Vec<(String, ExplainMove)>)>,
    pub(super) last_fallbacks: Option<String>,
    pub(super) last_registers: Option<String>,
    pub(super) last_tables: Option<memory::Tables>,
    pub(super) last_audit: Option<String>,
    pub(super) pending: Option<Arc<Checkpoint>>,
    pub(super) checkpoints: BTreeMap<String, Arc<Checkpoint>>,
    pub(super) witness: Option<(String, Vec<u8>)>,
    pub(super) macros: program::Macros,
    pub(super) bookmarks: BTreeMap<String, PilotFrame>,
}

impl ReplSession {
    fn new(initial: Formula, cfg: PilotConfig) -> Self {
        let cutoff = match cfg.cutoff_cost {
            Some(t) => PilotCutoff::Cost(t),
            None => PilotCutoff::Off,
        };
        let root = PilotFrame {
            formula: initial,
            label: cfg.start_label.clone(),
            work: Work::default(),
            depth: cfg.start_depth,
            subtree_flags: cfg.start_flags,
            siblings: Siblings::Empty,
            explored_siblings: Vec::new(),
        };
        Self {
            cfg,
            stack: vec![root],
            cutoff,
            baselines: BTreeMap::new(),
            last_sweep: None,
            last_fallbacks: None,
            last_registers: None,
            last_tables: None,
            last_audit: None,
            pending: None,
            checkpoints: BTreeMap::new(),
            witness: None,
            macros: program::Macros::new(),
            bookmarks: BTreeMap::new(),
        }
    }

    fn dispatch_core<W: Write>(
        &mut self,
        mut out: &mut PilotOutput<W>,
        cmd: &str,
        rest: &str,
        line: &str,
        solo_var: bool,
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
                "help" | "?" => {
                    if cfg.json_mode {
                        emit_info(
                        &mut out,
                        true,
                        "help",
                        "commands: set-hook-fuel [N|default], set-live-slots [N|default], set-fuel, inspect-learning, registers, tables, table, diff-policy, trace-policy, compare-policy, compare-normalize, sample-total, sym-break, sym-chain, normalize, int, for (in seq), fallbacks, audit-work, portfolio, sweep-param, set-max-depth, cutoff-cost, checkpoints, checkpoint-info, drop-checkpoint, save-checkpoint, load-checkpoint, resume-latest, checkpoint, resume, model, verify-model, save-model, solo, fn, fns, macro, macros, repeat N do STEP, while C do STEP, loop STEP, break, continue, return, expand-seq, solve-leaf and solve inside eval-seq, split LIT recurse NAME [after HOOK(EXPR,...)] inside eval-seq, status, cands, inspect, clauses, components, cut-check, pairs, motifs, wave, wave-vars, preview-er, preview-bva, preview-bridge, preview-hbr, probe, pass, fl-local, add-clause, del-clause, res-pair, hbr, bridge, assume, subst, def-or, def-or1, def-and, def-xor, def-ite, bva, resolve, split, branch, eqsplit, xorsplit, card-split, clausesplit, seq, next, ascend, path, siblings, diff, eval-pass, eval-add-clause, eval-del-clause, eval-res-pair, eval-hbr, eval-bridge, eval-assume, eval-subst, eval-def-or, eval-def-or1, eval-def-and, eval-def-xor, eval-def-ite, eval-bva, eval-seq, eval-resolve, eval-split, eval-var, eval-eq, eval-xor3, eval-xor, eval-card, eval-clause, eval-branch, eval-all, profile, set-split, set-fl-reach, set-fl-metric, set-ladder, set-root-leaf, set-leaf-limit, cutoff, sweep, sweep-ops, explain, apply, autopilot, undo, mark, goto, marks, save, help, quit",
                    );
                    } else {
                        write_help(&mut out);
                    }
                }
                "status" | "s" => {
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                }
                "undo" | "u" => {
                    if stack.len() <= 1 {
                        emit_info(&mut out, cfg.json_mode, "undo", "Already at initial state.");
                    } else {
                        let pops = if rest.is_empty() {
                            1usize
                        } else if rest.eq_ignore_ascii_case("all")
                            || rest.eq_ignore_ascii_case("root")
                        {
                            stack.len() - 1
                        } else {
                            match rest.parse::<usize>() {
                                Ok(n) if n > 0 => n.min(stack.len() - 1),
                                _ => {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "undo",
                                        "Usage: undo [N|all]",
                                    );
                                    break 'cmd;
                                }
                            }
                        };
                        for _ in 0..pops {
                            stack.pop();
                        }
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
                "mark" => {
                    if rest.is_empty() || rest.contains(char::is_whitespace) {
                        emit_error(&mut out, cfg.json_mode, "mark", "Usage: mark <name>");
                        break 'cmd;
                    }
                    let top = stack.last().unwrap();
                    bookmarks.insert(rest.to_string(), top.clone());
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"mark\",\"name\":\"{}\",\"step\":{},\"hash\":\"{}\"}}",
                            json_escape(rest),
                            stack.len() - 1,
                            &formula_fingerprint(&top.formula)[..12]
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "Saved bookmark '{rest}' at step {} (hash={})",
                            stack.len() - 1,
                            &formula_fingerprint(&top.formula)[..12]
                        );
                    }
                }
                "goto" => {
                    if rest.is_empty() {
                        emit_error(&mut out, cfg.json_mode, "goto", "Usage: goto <name>");
                        break 'cmd;
                    }
                    let Some(mut frame) = bookmarks.get(rest).cloned() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "goto",
                            &format!("Unknown bookmark '{rest}'"),
                        );
                        break 'cmd;
                    };
                    frame.label = format!("goto:{rest}({})", frame.label);
                    stack.push(frame);
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                }
                "marks" => {
                    let names: Vec<String> = bookmarks.keys().cloned().collect();
                    if cfg.json_mode {
                        let mut arr = String::from("[");
                        for (i, n) in names.iter().enumerate() {
                            if i > 0 {
                                arr.push(',');
                            }
                            arr.push_str(&format!("\"{}\"", json_escape(n)));
                        }
                        arr.push(']');
                        let _ = writeln!(out, "{{\"event\":\"marks\",\"names\":{}}}", arr);
                    } else if names.is_empty() {
                        let _ = writeln!(out, "No saved bookmarks.");
                    } else {
                        let _ = writeln!(out, "Bookmarks: {}", names.join(", "));
                    }
                }
                "next" => {
                    let top = stack.last().unwrap();
                    let mut next_siblings = top.siblings.clone();
                    if let Some((sib_label, sib_f, work)) = next_siblings.pop() {
                        let d = top.depth;
                        let fl = top.subtree_flags;
                        let mut explored = top.explored_siblings.clone();
                        explored.push(sib_label.clone());
                        stack.push(PilotFrame {
                            formula: sib_f,
                            label: sib_label,
                            work,
                            depth: d,
                            subtree_flags: fl,
                            siblings: next_siblings,
                            explored_siblings: explored,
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
                "ascend" => {
                    let from_step = stack.len() - 1;
                    let anc_idx = (0..from_step).rev().find(|&i| stack[i].siblings.len() > 0);
                    let Some(ai) = anc_idx else {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "ascend",
                            "No remaining siblings on any ancestor frame.",
                        );
                        break 'cmd;
                    };
                    let anc_label = stack[ai].label.clone();
                    let d = stack[ai].depth;
                    let fl = stack[ai].subtree_flags;
                    let mut next_siblings = stack[ai].siblings.clone();
                    let mut explored = stack[ai].explored_siblings.clone();
                    let Some((sib_label, sib_f, work)) = next_siblings.pop() else {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "ascend",
                            "No remaining non-UNSAT siblings on ancestor frame.",
                        );
                        break 'cmd;
                    };
                    explored.push(sib_label.clone());
                    stack.truncate(ai + 1);
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"ascend\",\"from_step\":{},\"ancestor_step\":{},\"ancestor_label\":\"{}\",\"entered\":\"{}\",\"remaining_siblings\":{}}}",
                        from_step,
                        ai,
                        json_escape(&anc_label),
                        json_escape(&sib_label),
                        next_siblings.len()
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "ascend step {from_step} -> ancestor step {ai} ({anc_label}) | entering {sib_label} (remaining={})",
                        next_siblings.len()
                    );
                    }
                    stack.push(PilotFrame {
                        formula: sib_f,
                        label: sib_label,
                        work,
                        depth: d,
                        subtree_flags: fl,
                        siblings: next_siblings,
                        explored_siblings: explored,
                    });
                    write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                }
                "path" => {
                    if cfg.json_mode {
                        let mut arr = String::from("[");
                        for (i, fr) in stack.iter().enumerate() {
                            if i > 0 {
                                arr.push(',');
                            }
                            let m = compute_diff_metrics(
                                &fr.formula,
                                cfg.fl_fss_reach,
                                cfg.fl_fss_metric,
                            );
                            let h = formula_fingerprint(&fr.formula);
                            let gate = if m.fl_open { "OPEN" } else { "CLOSED" };
                            arr.push_str(&format!(
                            "{{\"step\":{},\"depth\":{},\"label\":\"{}\",\"hash\":\"{}\",\"n\":{},\"m\":{},\"m2\":{},\"fl_gate\":\"{}\",\"cum_cost\":{},\"siblings\":{}}}",
                            i, fr.depth, json_escape(&fr.label), &h[..12],
                            m.n, m.m, m.m2, gate, fr.work.cost(), fr.siblings.len()
                        ));
                        }
                        arr.push(']');
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"path\",\"len\":{},\"frames\":{}}}",
                            stack.len(),
                            arr
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "Ancestry path ({} frame{}):",
                            stack.len(),
                            if stack.len() == 1 { "" } else { "s" }
                        );
                        for (i, fr) in stack.iter().enumerate() {
                            let m = compute_diff_metrics(
                                &fr.formula,
                                cfg.fl_fss_reach,
                                cfg.fl_fss_metric,
                            );
                            let h = formula_fingerprint(&fr.formula);
                            let gate = if m.fl_open { "OPEN" } else { "CLOSED" };
                            let marker = if i + 1 == stack.len() { "->" } else { "  " };
                            let _ = writeln!(
                            out,
                            "  {marker} step {:2} | d={:2} | {:24} | hash={} | n={:4} m={:5} m2={:4} fl={:<6} | cost={:9} | sib={}",
                            i, fr.depth, fr.label, &h[..12], m.n, m.m, m.m2, gate, fr.work.cost(), fr.siblings.len()
                        );
                        }
                    }
                }
                "siblings" => {
                    let top = stack.last().unwrap();
                    let rem = top.siblings.peek_labels();
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"siblings\",\"step\":{},\"current\":\"{}\",\"explored\":{},\"remaining\":{}}}",
                        stack.len() - 1,
                        json_escape(&top.label),
                        json_str_slice(&top.explored_siblings),
                        json_str_slice(&rem)
                    );
                    } else {
                        let _ = writeln!(
                            out,
                            "Siblings at step {} (current: {}):",
                            stack.len() - 1,
                            top.label
                        );
                        if top.explored_siblings.is_empty() {
                            let _ = writeln!(out, "  explored : (none)");
                        } else {
                            let _ =
                                writeln!(out, "  explored : {}", top.explored_siblings.join(" | "));
                        }
                        if rem.is_empty() {
                            let _ = writeln!(out, "  remaining: (none)");
                        } else {
                            let _ =
                                writeln!(out, "  remaining ({}): {}", rem.len(), rem.join(" | "));
                        }
                    }
                }
                "diff" => {
                    let (base_name, base_frame): (String, &PilotFrame) = if rest.is_empty() {
                        if stack.len() < 2 {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "diff",
                                "At initial state; specify a bookmark (Usage: diff [bookmark])",
                            );
                            break 'cmd;
                        }
                        let prev_idx = stack.len() - 2;
                        (
                            format!("step:{prev_idx}({})", stack[prev_idx].label),
                            &stack[prev_idx],
                        )
                    } else {
                        let Some(bm) = bookmarks.get(rest) else {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "diff",
                                &format!("Unknown bookmark '{rest}'"),
                            );
                            break 'cmd;
                        };
                        (rest.to_string(), bm)
                    };
                    let cur_frame = stack.last().unwrap();
                    let d = compute_formula_diff(
                        &base_frame.formula,
                        &cur_frame.formula,
                        cfg.fl_fss_reach,
                        cfg.fl_fss_metric,
                    );
                    let bh = formula_fingerprint(&base_frame.formula);
                    let ch = formula_fingerprint(&cur_frame.formula);
                    let g_base = if d.m_base.fl_open { "OPEN" } else { "CLOSED" };
                    let g_cur = if d.m_cur.fl_open { "OPEN" } else { "CLOSED" };
                    if cfg.json_mode {
                        let bins_add = d
                            .added_bins
                            .iter()
                            .map(|(a, b)| format!("[{a},{b}]"))
                            .collect::<Vec<_>>()
                            .join(",");
                        let bins_rem = d
                            .removed_bins
                            .iter()
                            .map(|(a, b)| format!("[{a},{b}]"))
                            .collect::<Vec<_>>()
                            .join(",");
                        let eqs = d
                            .new_equivs
                            .iter()
                            .map(|(u, v, same)| {
                                format!("{{\"u\":{u},\"v\":{v},\"same_sign\":{same}}}")
                            })
                            .collect::<Vec<_>>()
                            .join(",");
                        let sh = d
                            .shortened
                            .iter()
                            .map(|(o, n)| {
                                format!(
                                    "{{\"from\":{},\"to\":{}}}",
                                    json_int_slice(o),
                                    json_int_slice(n)
                                )
                            })
                            .collect::<Vec<_>>()
                            .join(",");
                        let xc = d
                            .new_xor3_complete
                            .iter()
                            .map(|(a, b, c, r)| format!("{{\"vars\":[{a},{b},{c}],\"rhs\":{r}}}"))
                            .collect::<Vec<_>>()
                            .join(",");
                        let xp = d
                            .new_xor3_partial
                            .iter()
                            .map(|(a, b, c, r)| format!("{{\"vars\":[{a},{b},{c}],\"rhs\":{r}}}"))
                            .collect::<Vec<_>>()
                            .join(",");
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"diff\",\"from\":\"{}\",\"from_hash\":\"{}\",\"to_hash\":\"{}\",\"dn\":{},\"dm\":{},\"dm2\":{},\"dm3\":{},\"d_fss_deficit\":{:.2},\"fl_gate_from\":\"{}\",\"fl_gate_to\":\"{}\",\"eliminated_vars\":{},\"new_vars\":{},\"added_bins\":[{}],\"removed_bins\":[{}],\"added_long_count\":{},\"removed_long_count\":{},\"shortened_clauses\":[{}],\"new_equivs\":[{}],\"triangles_from\":{},\"triangles_to\":{},\"diamonds_from\":{},\"diamonds_to\":{},\"new_xor3_complete\":[{}],\"new_xor3_partial\":[{}]}}",
                        json_escape(&base_name),
                        &bh[..12],
                        &ch[..12],
                        d.m_cur.n as isize - d.m_base.n as isize,
                        d.m_cur.m as isize - d.m_base.m as isize,
                        d.m_cur.m2 as isize - d.m_base.m2 as isize,
                        d.m_cur.m3 as isize - d.m_base.m3 as isize,
                        d.m_cur.fss_deficit - d.m_base.fss_deficit,
                        g_base,
                        g_cur,
                        json_usize_slice(&d.eliminated_vars),
                        json_usize_slice(&d.new_vars),
                        bins_add,
                        bins_rem,
                        d.added_long.len(),
                        d.removed_long.len(),
                        sh,
                        eqs,
                        d.tri_base,
                        d.tri_cur,
                        d.dia_base,
                        d.dia_cur,
                        xc,
                        xp
                    );
                    } else {
                        let _ = writeln!(
                            out,
                            "diff {} ({}) -> current ({}):",
                            base_name,
                            &bh[..12],
                            &ch[..12]
                        );
                        let _ = writeln!(
                        out,
                        "  metrics   : n {}->{} ({:+}) | m {}->{} ({:+}) | m2 {}->{} ({:+}) | m3 {}->{} ({:+}) | fss_def {:.1}->{:.1} ({:+.1}) | fl {}->{}",
                        d.m_base.n, d.m_cur.n, d.m_cur.n as isize - d.m_base.n as isize,
                        d.m_base.m, d.m_cur.m, d.m_cur.m as isize - d.m_base.m as isize,
                        d.m_base.m2, d.m_cur.m2, d.m_cur.m2 as isize - d.m_base.m2 as isize,
                        d.m_base.m3, d.m_cur.m3, d.m_cur.m3 as isize - d.m_base.m3 as isize,
                        d.m_base.fss_deficit, d.m_cur.fss_deficit, d.m_cur.fss_deficit - d.m_base.fss_deficit,
                        g_base, g_cur
                    );
                        if !d.eliminated_vars.is_empty() || !d.new_vars.is_empty() {
                            let _ = writeln!(
                                out,
                                "  vars      : eliminated={} {:?} | new={} {:?}",
                                d.eliminated_vars.len(),
                                &d.eliminated_vars[..d.eliminated_vars.len().min(12)],
                                d.new_vars.len(),
                                &d.new_vars[..d.new_vars.len().min(12)]
                            );
                        }
                        if !d.added_bins.is_empty() || !d.removed_bins.is_empty() {
                            let add_s: Vec<String> = d
                                .added_bins
                                .iter()
                                .take(12)
                                .map(|(a, b)| format!("[{a},{b}]"))
                                .collect();
                            let rem_s: Vec<String> = d
                                .removed_bins
                                .iter()
                                .take(12)
                                .map(|(a, b)| format!("[{a},{b}]"))
                                .collect();
                            let _ = writeln!(
                                out,
                                "  binaries  : +{} [{}]{} | -{} [{}]{}",
                                d.added_bins.len(),
                                add_s.join(" "),
                                if d.added_bins.len() > 12 { " ..." } else { "" },
                                d.removed_bins.len(),
                                rem_s.join(" "),
                                if d.removed_bins.len() > 12 {
                                    " ..."
                                } else {
                                    ""
                                }
                            );
                        }
                        if !d.new_equivs.is_empty() {
                            let eq_s: Vec<String> = d
                                .new_equivs
                                .iter()
                                .take(12)
                                .map(|(u, v, same)| {
                                    format!("{u}{}{v}", if *same { "==" } else { "!=" })
                                })
                                .collect();
                            let _ = writeln!(
                                out,
                                "  new equivs: {} ({})",
                                d.new_equivs.len(),
                                eq_s.join(", ")
                            );
                        }
                        let _ = writeln!(
                            out,
                            "  long cls  : +{} / -{} | shortened={}",
                            d.added_long.len(),
                            d.removed_long.len(),
                            d.shortened.len()
                        );
                        for (old_c, new_c) in d.shortened.iter().take(8) {
                            let _ = writeln!(out, "    {:?} -> {:?}", old_c, new_c);
                        }
                        let _ = writeln!(
                        out,
                        "  structures: BIG triangles {}->{} | diamonds {}->{} | new XOR3 complete={} partial(3/4)={}",
                        d.tri_base, d.tri_cur, d.dia_base, d.dia_cur,
                        d.new_xor3_complete.len(), d.new_xor3_partial.len()
                    );
                        for &(a, b, c, r) in d.new_xor3_complete.iter().take(6) {
                            let _ = writeln!(out, "    +XOR3(4/4): ({a}^{b}^{c}=={r})");
                        }
                        for &(a, b, c, r) in d.new_xor3_partial.iter().take(6) {
                            let _ = writeln!(out, "    +XOR3(3/4): ({a}^{b}^{c}=={r})");
                        }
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
                "eval-all" => match rest.to_ascii_lowercase().as_str() {
                    "" => {
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "eval_all",
                            &format!("eval_all_branches={}", cfg.eval_all_branches),
                        );
                    }
                    "on" | "true" | "1" => {
                        cfg.eval_all_branches = true;
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "eval_all",
                            "eval_all_branches=true",
                        );
                    }
                    "off" | "false" | "0" => {
                        cfg.eval_all_branches = false;
                        emit_info(
                            &mut out,
                            cfg.json_mode,
                            "eval_all",
                            "eval_all_branches=false",
                        );
                    }
                    _ => {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "eval-all",
                            "Usage: eval-all [on|off]",
                        );
                    }
                },
                "set-split" => {
                    if !rest.is_empty() {
                        match SplitRule::parse(rest) {
                            Ok(r) => {
                                if r != cfg.split_rule {
                                    cfg.split_rule = r;
                                    baselines.clear();
                                    *last_sweep = None;
                                }
                            }
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "set-split", &e);
                                break 'cmd;
                            }
                        }
                    }
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"set_split\",\"split\":\"{}\"}}",
                            json_escape(cfg.split_rule.name())
                        );
                    } else {
                        let _ = writeln!(out, "split_rule={}", cfg.split_rule.name());
                    }
                }
                "set-fl-reach" => {
                    if !rest.is_empty() {
                        let low = rest.to_ascii_lowercase();
                        let new_reach = if low == "off" || low == "none" {
                            None
                        } else if low == "default" {
                            Some(DEFAULT_FL_FSS_REACH)
                        } else {
                            match rest.parse::<f64>() {
                                Ok(v) if v.is_finite() && v >= 0.0 => Some(v),
                                _ => {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "set-fl-reach",
                                        "Usage: set-fl-reach [R>=0 | off | default]",
                                    );
                                    break 'cmd;
                                }
                            }
                        };
                        if new_reach != cfg.fl_fss_reach {
                            cfg.fl_fss_reach = new_reach;
                            baselines.clear();
                            *last_sweep = None;
                        }
                    }
                    let (_, _, _, cur_def, fl_open, _) = formula_metrics(
                        &stack.last().unwrap().formula,
                        cfg.fl_fss_reach,
                        cfg.fl_fss_metric,
                    );
                    if cfg.json_mode {
                        let r_json = match cfg.fl_fss_reach {
                            Some(v) => format!("{:.2}", v),
                            None => "null".to_string(),
                        };
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"set_fl_reach\",\"fl_reach\":{r_json},\"fl_metric\":\"{}\",\"fss_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                        cfg.fl_fss_metric.as_str(),
                        cur_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                    } else {
                        let r_str = match cfg.fl_fss_reach {
                            Some(v) => format!("{:.2}", v),
                            None => "off".to_string(),
                        };
                        let _ = writeln!(
                            out,
                            "fl_reach={r_str} metric={} (current fss_deficit={:.2}, fl={})",
                            cfg.fl_fss_metric.as_str(),
                            cur_def,
                            if fl_open { "OPEN" } else { "CLOSED" }
                        );
                    }
                }
                "set-fl-metric" => {
                    if !rest.is_empty() {
                        match FlFssMetric::parse(rest) {
                            Ok(fm) => {
                                if fm != cfg.fl_fss_metric {
                                    cfg.fl_fss_metric = fm;
                                    baselines.clear();
                                    *last_sweep = None;
                                }
                            }
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "set-fl-metric", &e);
                                break 'cmd;
                            }
                        }
                    }
                    let f = &stack.last().unwrap().formula;
                    let (snap, _, _, raw_def, _, m2_eff) =
                        formula_metrics(f, cfg.fl_fss_reach, FlFssMetric::Raw);
                    let eff_def = FL_FSS_CRITICAL_ALPHA2 * (snap.vars as f64) - m2_eff;
                    let fl_open =
                        fl_passes_fss_gate_with_metric(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"set_fl_metric\",\"fl_metric\":\"{}\",\"m2\":{},\"m2_eff\":{:.2},\"fss_deficit\":{:.2},\"eff_fss_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                        cfg.fl_fss_metric.as_str(),
                        snap.bins,
                        m2_eff,
                        raw_def,
                        eff_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "fl_metric={} | m2={} m2_eff={:.2} | raw_def={:.2} eff_def={:.2} | fl={}",
                        cfg.fl_fss_metric.as_str(),
                        snap.bins,
                        m2_eff,
                        raw_def,
                        eff_def,
                        if fl_open { "OPEN" } else { "CLOSED" }
                    );
                    }
                }
                "set-ladder" => {
                    if !rest.is_empty() {
                        match LadderSpec::parse(rest) {
                            Ok(spec) => {
                                let new_ladder = if spec == LadderSpec::default_ladder() {
                                    None
                                } else {
                                    Some(spec)
                                };
                                if new_ladder != cfg.ladder {
                                    cfg.ladder = new_ladder;
                                    baselines.clear();
                                    *last_sweep = None;
                                }
                            }
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "set-ladder", &e);
                                break 'cmd;
                            }
                        }
                    }
                    let spec_str = cfg
                        .ladder
                        .as_ref()
                        .map(|l| l.to_spec_string())
                        .unwrap_or_else(|| "default".to_string());
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"set_ladder\",\"ladder\":\"{}\"}}",
                            json_escape(&spec_str)
                        );
                    } else {
                        let _ = writeln!(out, "ladder={spec_str}");
                    }
                }
                "set-root-leaf" => {
                    match rest {
                        "on" | "off" => {
                            cfg.root_leaf = rest == "on";
                            baselines.clear();
                            *last_sweep = None;
                        }
                        "" => {}
                        _ => {
                            emit_error(&mut out, cfg.json_mode, &cmd, "Expected on or off");
                            break 'cmd;
                        }
                    }
                    emit_info(
                        &mut out,
                        cfg.json_mode,
                        "set_root_leaf",
                        &format!("root_leaf={}", cfg.root_leaf),
                    );
                }
                "set-leaf-limit" => {
                    if !rest.is_empty() {
                        match rest.parse::<usize>() {
                            Ok(n) if n <= MAX_LEAF_LIMIT => {
                                if n != cfg.leaf_limit {
                                    cfg.leaf_limit = n;
                                    baselines.clear();
                                    *last_sweep = None;
                                }
                            }
                            _ => {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    "set-leaf-limit",
                                    &format!("Usage: set-leaf-limit [0..={MAX_LEAF_LIMIT}]"),
                                );
                                break 'cmd;
                            }
                        }
                    }
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"set_leaf_limit\",\"leaf_limit\":{}}}",
                            cfg.leaf_limit
                        );
                    } else {
                        let _ = writeln!(out, "leaf_limit={}", cfg.leaf_limit);
                    }
                }
                "sample-total" => {
                    match rest {
                        "" => (),
                        "off" => cfg.flight.sample = None,
                        _ => match rest.parse::<u64>() {
                            Ok(n) if n > 0 => cfg.flight.sample = Some(n),
                            _ => {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "Expected sample-total POSITIVE_COST or off",
                                );
                                break 'cmd;
                            }
                        },
                    }
                    let msg = cfg
                        .flight
                        .sample
                        .map_or_else(|| "off".to_string(), |v| v.to_string());
                    emit_info(&mut out, cfg.json_mode, "sample_total", &msg);
                }
                "registers" => match &last_registers {
                    Some(row) => {
                        let _ = writeln!(out, "{row}");
                    }
                    None => emit_error(
                        &mut out,
                        cfg.json_mode,
                        &cmd,
                        "Run eval-seq or resume first",
                    ),
                },
                "tables" => {
                    if !rest.is_empty() {
                        emit_error(&mut out, cfg.json_mode, &cmd, "Usage: tables");
                        break 'cmd;
                    }
                    let Some(tables) = last_tables.as_ref() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "Run eval-seq or resume first",
                        );
                        break 'cmd;
                    };
                    if cfg.json_mode {
                        let items: Vec<String> = tables
                            .iter()
                            .map(|(name, vals)| {
                                let nz = vals.iter().filter(|&&v| v != 0).count();
                                format!(
                                    r#"{{"name":"{}","len":{},"nonzero":{}}}"#,
                                    json_escape(name),
                                    vals.len(),
                                    nz
                                )
                            })
                            .collect();
                        let _ = writeln!(
                            out,
                            r#"{{"event":"tables","tables":[{}]}}"#,
                            items.join(",")
                        );
                    } else if tables.is_empty() {
                        let _ = writeln!(out, "tables: (none)");
                    } else {
                        let items: Vec<String> = tables
                            .iter()
                            .map(|(name, vals)| {
                                let nz = vals.iter().filter(|&&v| v != 0).count();
                                format!("{name}(len={}, nonzero={nz})", vals.len())
                            })
                            .collect();
                        let _ = writeln!(out, "tables: {}", items.join(", "));
                    }
                }
                "table" => {
                    let Some(tables) = last_tables.as_ref() else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "Run eval-seq or resume first",
                        );
                        break 'cmd;
                    };
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    if toks.is_empty() {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "Usage: table NAME [LO..HI] [--nonzero] [--top N]",
                        );
                        break 'cmd;
                    }
                    let name = toks[0];
                    let Some(vals) = tables.get(name) else {
                        let avail = if tables.is_empty() {
                            "no tables populated".to_string()
                        } else {
                            let names: Vec<&str> = tables.keys().map(|s| s.as_str()).collect();
                            format!("available: {}", names.join(", "))
                        };
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            &format!("Unknown table '{name}' ({avail})"),
                        );
                        break 'cmd;
                    };
                    let mut range: Option<(usize, usize)> = None;
                    let mut nonzero_only = false;
                    let mut top_n: Option<usize> = None;
                    let mut i = 1;
                    while i < toks.len() {
                        let tok = toks[i];
                        if tok == "--nonzero" {
                            nonzero_only = true;
                            i += 1;
                        } else if tok == "--top" {
                            let Some(raw_n) = toks.get(i + 1) else {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "Expected integer after --top (1..=256)",
                                );
                                break 'cmd;
                            };
                            let Ok(n) = raw_n.parse::<usize>() else {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "Expected integer after --top (1..=256)",
                                );
                                break 'cmd;
                            };
                            if n == 0 || n > 256 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "--top N must be in 1..=256",
                                );
                                break 'cmd;
                            }
                            top_n = Some(n);
                            i += 2;
                        } else if let Some(raw_n) = tok.strip_prefix("--top=") {
                            let Ok(n) = raw_n.parse::<usize>() else {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "Expected integer in --top=N (1..=256)",
                                );
                                break 'cmd;
                            };
                            if n == 0 || n > 256 {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "--top N must be in 1..=256",
                                );
                                break 'cmd;
                            }
                            top_n = Some(n);
                            i += 1;
                        } else if let Some((lo_s, hi_s)) = tok.split_once("..") {
                            if range.is_some() {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "Duplicate LO..HI range in table command",
                                );
                                break 'cmd;
                            }
                            let (Ok(lo), Ok(hi)) = (lo_s.parse::<usize>(), hi_s.parse::<usize>())
                            else {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    "Expected non-negative LO..HI range",
                                );
                                break 'cmd;
                            };
                            if lo > hi || hi >= memory::MAX_ARRAY_LEN {
                                emit_error(
                                    &mut out,
                                    cfg.json_mode,
                                    &cmd,
                                    &format!(
                                        "Invalid range {lo}..{hi} (require 0 <= LO <= HI < {})",
                                        memory::MAX_ARRAY_LEN
                                    ),
                                );
                                break 'cmd;
                            }
                            range = Some((lo, hi));
                            i += 1;
                        } else {
                            emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            &format!("Unknown argument '{tok}'. Usage: table NAME [LO..HI] [--nonzero] [--top N]"),
                        );
                            break 'cmd;
                        }
                    }
                    let len = vals.len();
                    let total_nonzero = vals.iter().filter(|&&v| v != 0).count();
                    let (eff_lo, eff_hi_opt) = if len == 0 {
                        (0, None)
                    } else if let Some((lo, hi)) = range {
                        if lo >= len {
                            (lo, None)
                        } else {
                            (lo, Some(hi.min(len - 1)))
                        }
                    } else {
                        (0, Some(len - 1))
                    };
                    let mut entries: Vec<(usize, i64)> = match eff_hi_opt {
                        Some(eff_hi) => (eff_lo..=eff_hi)
                            .filter_map(|idx| {
                                let v = vals[idx];
                                if nonzero_only && v == 0 {
                                    None
                                } else {
                                    Some((idx, v))
                                }
                            })
                            .collect(),
                        None => Vec::new(),
                    };
                    let cap = if let Some(n) = top_n {
                        entries.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
                        n
                    } else if range.is_some() || nonzero_only {
                        1024
                    } else {
                        64
                    };
                    let truncated = entries.len() > cap;
                    if truncated {
                        entries.truncate(cap);
                    }
                    if cfg.json_mode {
                        let rows: Vec<String> = entries
                            .iter()
                            .map(|(idx, val)| format!(r#"{{"index":{idx},"value":{val}}}"#))
                            .collect();
                        let range_json = match eff_hi_opt {
                            Some(hi) => format!("[{eff_lo},{hi}]"),
                            None => "null".to_string(),
                        };
                        let _ = writeln!(
                            out,
                            r#"{{"event":"table","name":"{}","len":{len},"nonzero":{total_nonzero},"range":{range_json},"truncated":{truncated},"entries":[{}]}}"#,
                            json_escape(name),
                            rows.join(",")
                        );
                    } else if entries.is_empty() {
                        let _ = writeln!(
                            out,
                            "table {name} (len={len}, nonzero={total_nonzero}): (empty)"
                        );
                    } else {
                        let body: Vec<String> = entries
                            .iter()
                            .map(|(idx, val)| format!("[{idx}]={val}"))
                            .collect();
                        let suffix = if truncated { " ... (truncated)" } else { "" };
                        let _ = writeln!(
                            out,
                            "table {name} (len={len}, nonzero={total_nonzero}): {}{suffix}",
                            body.join(", ")
                        );
                    }
                }
                "diff-policy" => {
                    match trace::diff(
                        frame,
                        &cfg,
                        &macros,
                        rest,
                        cutoff.resolve(active_baseline_cost),
                    ) {
                        Ok(report) => {
                            let _ = writeln!(out, "{report}");
                        }
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                    }
                }
                "inspect-learning" => {
                    match trace::inspect(
                        frame,
                        &cfg,
                        &macros,
                        rest,
                        cutoff.resolve(active_baseline_cost),
                    ) {
                        Ok(report) => {
                            let _ = writeln!(out, "{report}");
                        }
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                    }
                }
                "trace-policy" => {
                    match trace::run(
                        frame,
                        &cfg,
                        &macros,
                        rest,
                        cutoff.resolve(active_baseline_cost),
                    ) {
                        Ok(report) => {
                            let _ = writeln!(out, "{report}");
                        }
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                    }
                }
                "compare-policy" => {
                    match flight::compare_policy(
                        frame,
                        &cfg,
                        &macros,
                        rest,
                        cutoff.resolve(active_baseline_cost),
                    ) {
                        Ok(report) => {
                            let _ = writeln!(out, "{report}");
                        }
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                    }
                }
                "compare-normalize" => match program::compare(frame, &cfg, rest) {
                    Ok(report) => {
                        let _ = writeln!(out, "{report}");
                    }
                    Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                },
                "fallbacks" => match &last_fallbacks {
                    Some(report) => {
                        let _ = writeln!(out, "{report}");
                    }
                    None => emit_error(
                        &mut out,
                        cfg.json_mode,
                        &cmd,
                        "Run eval-seq or resume first",
                    ),
                },
                "audit-work" => match &last_audit {
                    Some(report) => {
                        let _ = writeln!(out, "{report}");
                    }
                    None => emit_error(
                        &mut out,
                        cfg.json_mode,
                        &cmd,
                        "Run eval-seq or resume first",
                    ),
                },
                "portfolio" => {
                    *pending = None;
                    *witness = None;
                    match flight::portfolio(
                        &mut out,
                        frame,
                        &cfg,
                        &macros,
                        cutoff.resolve(active_baseline_cost),
                        rest,
                        checkpoints,
                    ) {
                        Ok((model, audit)) => {
                            *witness = model.map(|m| (hash.clone(), m));
                            *last_audit = Some(audit);
                        }
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                    }
                }
                "sweep-param" => {
                    if let Err(e) = params::sweep(
                        &mut out,
                        frame,
                        &cfg,
                        &macros,
                        cutoff.resolve(active_baseline_cost),
                        rest,
                    ) {
                        emit_error(&mut out, cfg.json_mode, &cmd, &e);
                    }
                }
                "set-hook-fuel" | "set-live-slots" => {
                    let (value, default, max, event) = if cmd == "set-hook-fuel" {
                        (&mut cfg.hook_fuel, 65_536, usize::MAX, "set_hook_fuel")
                    } else {
                        (&mut cfg.live_slots, 262_144, 262_144, "set_live_slots")
                    };
                    if rest == "default" {
                        *value = default;
                    } else if !rest.is_empty() {
                        let Some(n) = rest.parse::<usize>().ok().filter(|n| (1..=max).contains(n)) else {
                            emit_error(&mut out, cfg.json_mode, &cmd, &format!("Expected positive limit up to {max}"));
                            break 'cmd;
                        };
                        *value = n;
                    }
                    emit_info(&mut out, cfg.json_mode, event, &value.to_string());
                }
                "set-fuel" => {
                    if rest == "default" {
                        cfg.flight.control = FlightLimits::default().control;
                        cfg.flight.compute = FlightLimits::default().compute;
                    } else if !rest.is_empty() {
                        let ns: Vec<_> = rest
                            .split_whitespace()
                            .map(|s| s.parse::<usize>().unwrap_or(0))
                            .collect();
                        if ns.len() != 2 || ns.iter().any(|n| !(1..=100_000_000).contains(n)) {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                &cmd,
                                "Expected CONTROL COMPUTE limits in 1..100000000",
                            );
                            break 'cmd;
                        }
                        cfg.flight.control = ns[0];
                        cfg.flight.compute = ns[1];
                    }
                    emit_info(
                        &mut out,
                        cfg.json_mode,
                        "set_fuel",
                        &format!("{} {}", cfg.flight.control, cfg.flight.compute),
                    );
                }
                "set-max-depth" | "cutoff-cost" => {
                    let value = if cmd == "set-max-depth" {
                        if !rest.is_empty() {
                            let Some(n) = rest.parse::<usize>().ok().filter(|n| (1..=4096).contains(n)) else {
                                emit_error(&mut out, cfg.json_mode, &cmd, "Expected depth 1..4096");
                                break 'cmd;
                            };
                            cfg.flight.max_depth = n;
                        }
                        cfg.flight.max_depth.to_string()
                    } else {
                        if rest == "off" {
                            cfg.flight.total = None;
                            *cutoff = PilotCutoff::Off;
                        } else if !rest.is_empty() {
                            let Ok(n) = rest.parse::<u64>() else {
                                emit_error(&mut out, cfg.json_mode, &cmd, "Expected cost or off");
                                break 'cmd;
                            };
                            cfg.flight.total = Some(n);
                            *cutoff = PilotCutoff::Off;
                        }
                        cfg.flight.total.map_or("off".into(), |v| v.to_string())
                    };
                    emit_info(&mut out, cfg.json_mode, &cmd.replace('-', "_"), &value);
                }
                "fn" => match macros.define_fn(rest) {
                    Ok(msg) => emit_info(&mut out, cfg.json_mode, "fn", &msg),
                    Err(e) => emit_error(&mut out, cfg.json_mode, "fn", &e),
                },
                "fns" => {
                    let defs: Vec<_> = macros.fns.values().map(|f| f.source.clone()).collect();
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            r#"{{"event":"fns","definitions":{}}}"#,
                            json_str_slice(&defs)
                        );
                    } else {
                        let _ = writeln!(out, "{}", defs.join("\n"));
                    }
                }
                "macro" => match program::define(macros, rest) {
                    Ok(msg) => emit_info(&mut out, cfg.json_mode, "macro", &msg),
                    Err(e) => emit_error(&mut out, cfg.json_mode, "macro", &e),
                },
                "macros" => {
                    let defs: Vec<_> = macros.iter().map(|(n, b)| format!("{n} = {b}")).collect();
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            r#"{{"event":"macros","definitions":{}}}"#,
                            json_str_slice(&defs)
                        );
                    } else {
                        let _ = writeln!(out, "{}", defs.join("\n"));
                    }
                }
                "model" | "verify-model" | "save-model" => {
                    let Some((_, m)) = witness.as_ref().filter(|(key, _)| key == &hash) else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "No verified model for this formula",
                        );
                        break 'cmd;
                    };
                    if !frame.formula.verify_model(m) {
                        emit_error(&mut out, cfg.json_mode, &cmd, "Invalid model");
                        break 'cmd;
                    }
                    let lits = signed_model(m);
                    let line = format!(
                        "v {} 0",
                        lits.iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(" ")
                    );
                    match cmd.as_str() {
                        "save-model" => match std::fs::write(rest, format!("{line}\n")) {
                            Ok(()) => emit_info(&mut out, cfg.json_mode, "save_model", rest),
                            Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e.to_string()),
                        },
                        "verify-model" => {
                            emit_info(&mut out, cfg.json_mode, "verify_model", "verified")
                        }
                        _ if cfg.json_mode => {
                            let _ = writeln!(
                                out,
                                r#"{{"event":"model","model":{lits:?},"verified":true}}"#
                            );
                        }
                        _ => {
                            let _ = writeln!(out, "{line}");
                        }
                    }
                }
                "checkpoints" => {
                    let names: Vec<_> = checkpoints.keys().cloned().collect();
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            r#"{{"event":"checkpoints","names":{},"pending":{}}}"#,
                            json_str_slice(&names),
                            pending.is_some()
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "{} (*pending ={})",
                            names.join(", "),
                            pending.is_some()
                        );
                    }
                }
                "checkpoint-info" | "drop-checkpoint" | "save-checkpoint" | "load-checkpoint" => {
                    let (name, path) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
                    let action = match cmd.as_str() {
                        "load-checkpoint" => Checkpoint::load(path.trim(), frame, cfg.json_mode)
                            .map(|cp| {
                                checkpoints.insert(name.into(), Arc::new(cp));
                                name.to_owned()
                            }),
                        "save-checkpoint" => checkpoints
                            .get(name)
                            .ok_or("Unknown checkpoint".to_string())
                            .and_then(|cp| cp.save(path.trim()).map(|_| name.to_owned())),
                        "drop-checkpoint" if path.is_empty() => checkpoints
                            .remove(name)
                            .map(|_| name.to_owned())
                            .ok_or("Unknown checkpoint".into()),
                        "checkpoint-info" if path.is_empty() => checkpoints
                            .get(name)
                            .map(|cp| {
                                format!(
                                    "{name} depth={} solver_cost={} selector_cost={} policy={}",
                                    cp.depth, cp.cost, cp.selectors, cp.body
                                )
                            })
                            .ok_or("Unknown checkpoint".into()),
                        _ => Err("Expected checkpoint name".into()),
                    };
                    match action {
                        Ok(msg) if cmd == "checkpoint-info" => {
                            let summary = checkpoints[name].summary.json();
                            if cfg.json_mode {
                                let _ = writeln!(
                                    out,
                                    r#"{{"event":"checkpoint_info","message":"{}","frontier":{summary}}}"#,
                                    json_escape(&msg)
                                );
                            } else {
                                let _ = writeln!(out, "{msg} frontier={summary}");
                            }
                        }
                        Ok(msg) => emit_info(&mut out, cfg.json_mode, &cmd.replace('-', "_"), &msg),
                        Err(e) => emit_error(&mut out, cfg.json_mode, &cmd, &e),
                    }
                }
                "checkpoint" => {
                    if rest.split_whitespace().count() != 1 {
                        emit_error(&mut out, cfg.json_mode, &cmd, "Expected checkpoint NAME");
                    } else if let Some(cp) = pending
                        .as_ref()
                        .filter(|cp| cp.hash == hash && cp.depth == frame.depth)
                    {
                        checkpoints.insert(rest.into(), cp.clone());
                        emit_info(&mut out, cfg.json_mode, "checkpoint", rest);
                    } else {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "No Solo cutoff for this frame",
                        );
                    }
                }
                "seq" | "repeat" | "expand-seq" | "eval-seq" | "resume" | "resume-latest" => {
                    let cur_frame = stack.last().unwrap();
                    let mut lim = if cmd == "eval-seq" {
                        cutoff.resolve(active_baseline_cost)
                    } else {
                        None
                    };
                    let mut saved = None;
                    let mut resumed_cfg = cfg.clone();
                    if cmd == "resume" || cmd == "resume-latest" {
                        let mut args = rest.split_whitespace();
                        let entry = if cmd == "resume-latest" {
                            pending.as_ref()
                        } else {
                            args.next().and_then(|k| checkpoints.get(k))
                        };
                        let extra = args
                            .next()
                            .and_then(|v| v.parse::<u64>().ok())
                            .filter(|&n| n > 0);
                        let (Some(cp), Some(n), None) = (entry, extra, args.next()) else {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                &cmd,
                                "Expected resume KNOWN_NAME POSITIVE_COST",
                            );
                            break 'cmd;
                        };
                        if cp.hash != hash
                            || cp.depth != frame.depth
                            || cp.flags != frame.subtree_flags
                        {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                &cmd,
                                "Return to the checkpoint frame before resuming",
                            );
                            break 'cmd;
                        }
                        lim = cp.solver_budget.map(|v| {
                            v.max(cp.cost.saturating_add(cp.selectors))
                                .saturating_add(n)
                        });
                        resumed_cfg = cp.config.clone();
                        let limits = &mut resumed_cfg.flight;
                        // Only an interrupted node is re-executed with the enlarged limits.
                        limits.control = limits.control.max(cfg.flight.control);
                        limits.compute = limits.compute.max(cfg.flight.compute);
                        limits.total = limits.total.map(|v| {
                            v.max(cp.selectors.saturating_add(cp.cost))
                                .saturating_add(n)
                        });
                        saved = Some(cp.clone());
                    }
                    // Score limits must not truncate manual transformations or previews.
                    if saved.is_none() && cmd != "eval-seq" {
                        resumed_cfg.flight = FlightLimits::default();
                    }
                    let cfg = resumed_cfg;
                    let saved = saved.as_deref();
                    let macros = saved.map_or(&*macros, |cp| &cp.macros);
                    let eval = cmd == "eval-seq" || saved.is_some();
                    if eval {
                        *witness = None;
                        *pending = None;
                    }
                    let body = if cmd == "repeat" { line } else { rest };
                    let body = if cmd == "eval-seq" {
                        body.strip_prefix("--model ").unwrap_or(body).trim()
                    } else {
                        body
                    };
                    let body = saved.as_ref().map_or(body, |cp| cp.body.as_str());
                    let root = saved.and_then(|cp| cp.root.as_ref());
                    let result = match root.cloned().map_or_else(
                        || {
                            program::Program::run_with_prior(
                                cur_frame,
                                &cfg,
                                macros,
                                body,
                                lim,
                                History {
                                    memory: saved.map(|cp| cp.initial.clone()).unwrap_or_default(),
                                    ..Default::default()
                                },
                            )
                        },
                        Ok,
                    ) {
                        Ok(p) => p,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, &cmd, &e);
                            break 'cmd;
                        }
                    };
                    let recursive = result.recurse.is_some() || result.finish.is_some();
                    let branch = result.branch.clone();
                    let acc_work = result.work;
                    let step_labels = &result.steps;
                    let terminal = result.terminal;
                    let selector_ns = result.selectors.as_nanos();
                    let selector_cost = result.selector_cost;
                    let expanded = json_str_slice(&result.expanded);
                    let exploratory = result.exploratory;
                    if cmd == "expand-seq" {
                        let outcome = terminal.unwrap_or("OPEN");
                        let metrics = result
                            .metrics
                            .iter()
                            .map(|(k, v)| format!(r#""{k}":{v}"#))
                            .collect::<Vec<_>>()
                            .join(",");
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                r#"{{"event":"expand_seq","expanded":{expanded},"steps":{},"outcome":"{outcome}","selector_ns":{selector_ns},"selector_cost":{selector_cost},"exploratory":{exploratory},"move_cost":{},"metrics":{{{metrics}}},"policy_profile":{}}}"#,
                                json_str_slice(&step_labels),
                                acc_work.cost(),
                                result.selector_cache.profile.json()
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "expand-seq [{}] -> {outcome} {{{metrics}}}",
                                result.expanded.join(" ; ")
                            );
                        }
                        break 'cmd;
                    }
                    if eval {
                        let bprof = effective_profile_label(cur_frame, &cfg, false);
                        let frontier = saved.and_then(|cp| cp.frontier.as_deref().cloned());
                        let replay = saved.map_or(0, |cp| {
                            let retained = frontier
                                .as_ref()
                                .map_or(0, |s| s.score.cost().saturating_add(s.selector_cost));
                            cp.replay.saturating_add(
                                cp.cost
                                    .saturating_add(cp.selectors)
                                    .saturating_sub(retained),
                            )
                        });
                        let initial_selector_ns = frontier.as_ref().map_or(0, |s| s.selector_ns);
                        let run = match search::Search::evaluate(
                            &result, cur_frame, &cfg, macros, lim, frontier, false,
                        ) {
                            Ok(run) => run,
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, &cmd, &e);
                                break 'cmd;
                            }
                        };
                        if !cfg.json_mode {
                            let _ = writeln!(out,
                            "  policy nodes={} splits={} max_depth={} leaf_calls={} native_calls={}",
                            run.policy_nodes, run.policy_splits, run.max_depth, run.leaf_calls, run.native_calls);
                        }
                        let command_selector_ns =
                            run.selector_ns.saturating_sub(initial_selector_ns);
                        let selector_ns = saved
                            .map_or(0, |cp| cp.selector_ns)
                            .saturating_add(command_selector_ns);
                        let command_wall_ns = cmd_start.elapsed().as_nanos();
                        let wall_ns = saved
                            .map_or(0, |cp| cp.wall_ns)
                            .saturating_add(command_wall_ns);
                        let selector_cost = run.selector_cost;
                        let telemetry = run.telemetry();
                        let profile = run.profile_json(&cfg, lim);
                        let mut total_work = run.score.opening;
                        total_work += run.score.downstream;
                        total_work += run.combined_profile().metered;
                        let total_cost = run.score.cost().saturating_add(selector_cost);
                        *last_fallbacks = Some(run.fallback_report(cfg.json_mode));
                        *last_registers = Some(format!(
                            r#"{{"event":"registers","registers":{},"last_child":{}}}"#,
                            run.memory.json(),
                            run.memory.child.json()
                        ));
                        *last_tables = Some(run.memory.tables.clone());
                        *last_audit = Some(run.audit_json(total_cost));
                        let mut diagnostics = run.cutoff_json(&cfg, lim);
                        diagnostics.push_str(&run.samples_json(cfg.flight.sample));
                        if cfg.solo
                            && run
                                .score
                                .stop_reason
                                .is_some_and(|r| r.ends_with("cutoff") || r.ends_with("_fuel"))
                        {
                            let summary = run.frontier_summary(&cur_frame.formula);
                            diagnostics.push_str(&format!(r#","frontier":{}"#, summary.json()));
                            *pending = Some(Arc::new(Checkpoint {
                                replay,
                                initial: saved.map(|cp| cp.initial.clone()).unwrap_or_default(),
                                summary,
                                hash: hash.clone(),
                                depth: frame.depth,
                                flags: frame.subtree_flags,
                                config: cfg.clone(),
                                macros: macros.clone(),
                                body: body.into(),
                                root: run.paused.as_ref().map(|_| result.clone()),
                                frontier: run.paused,
                                cost: run.score.cost(),
                                selectors: selector_cost,
                                solver_budget: lim,
                                selector_ns,
                                wall_ns,
                            }));
                        }
                        *witness = run.witness.map(|m| (hash.clone(), m));
                        let mut stats = format!(
                            r#","policy_nodes":{},"policy_splits":{},"leaf_calls":{},"native_calls":{},"max_policy_depth":{}"#,
                            run.policy_nodes,
                            run.policy_splits,
                            run.leaf_calls,
                            run.native_calls,
                            run.max_depth
                        );
                        if !cfg.json_mode && !diagnostics.is_empty() {
                            let _ = writeln!(out, "  {}", diagnostics.trim_start_matches(','));
                        }
                        stats.push_str(&diagnostics);
                        let physical_total_cost = total_cost.saturating_add(replay);
                        stats.push_str(&format!(
                            r#","cost_model":"SolverCost","total_work":{}"#,
                            total_work.to_json_object()
                        ));
                        let score = run.score;
                        stats.push_str(&format!(r#","selector_cost":{selector_cost},"by_depth":{telemetry},"policy_profile":{profile},"model_available":{}"#,witness.is_some()));
                        if rest.starts_with("--model ") {
                            if let Some((_, m)) = &witness {
                                let lits = signed_model(m);
                                stats.push_str(&format!(r#","model":{lits:?}"#));
                                if !cfg.json_mode {
                                    let _ = writeln!(out, "model {lits:?}");
                                }
                            }
                        }
                        let event = if solo_var {
                            "eval_var"
                        } else if saved.is_some() {
                            "resume"
                        } else {
                            "eval_seq"
                        };
                        if solo_var {
                            if let Some(program::SplitKind::Lit(lit)) = &branch {
                                stats.push_str(&format!(r#","var":{}"#, lit_var(*lit)));
                            }
                        }
                        let extra = if branch.is_some() {
                            format!(
                                r#","child_profile":"{}","branches":{},"eval_all":{}"#,
                                effective_profile_label(cur_frame, &cfg, true),
                                json_branches(&score.branches),
                                cfg.eval_all_branches
                            )
                        } else {
                            String::new()
                        };
                        let (verdict, nodes, splits, cost) =
                            (score.verdict(), score.nodes, score.splits, score.cost());
                        if event == "eval_seq" {
                            out.last_eval = Some(verdict);
                        }
                        let details = score.details();
                        let wall = wall_ns as f64 / 1_000_000.;
                        let command_wall_ms = command_wall_ns as f64 / 1_000_000.;
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                r#"{{"event":"{event}","selector_ns":{selector_ns},"command_selector_ns":{command_selector_ns},"wall_ns":{wall_ns},"command_wall_ns":{command_wall_ns},"command_wall_ms":{command_wall_ms:.3},"total_cost":{total_cost},"logical_cost":{total_cost},"replay_cost":{replay},"physical_total_cost":{physical_total_cost},"expanded":{expanded},"exploratory":{exploratory},"steps":{},"profile":"{bprof}","verdict":"{verdict}","nodes":{nodes},"splits":{splits},"solver_cost":{cost},{details},"wall_ms":{wall:.3}{extra}{stats}}}"#,
                                json_str_slice(&step_labels)
                            );
                        } else {
                            let _ = writeln!(out, "eval-seq [{}] -> {verdict} | prof={bprof} | Nodes={nodes:4} Splits={splits:4} SolverCost={cost:11} Wall={wall:.1}ms",
                            step_labels.join(" ; "));
                            let _ = writeln!(out, "  SelectorCost={selector_cost} TotalCost={total_cost} ReplayCost={replay} PhysicalTotalCost={physical_total_cost} CommandWall={command_wall_ms:.3}ms SelectorNs={selector_ns} CommandSelectorNs={command_selector_ns} by_depth={telemetry} profile={profile}");
                            let _ = writeln!(out, "  {}", score.leaf.summary());
                            if let Some(ref res) = score.residual {
                                let reason = score.stop_reason.unwrap_or("incomplete");
                                let _ = writeln!(
                                    out,
                                    "  incomplete reason={reason} open_branches={} {}",
                                    score.open_branches,
                                    res.summary()
                                );
                            }
                            for (label, v, _, _, cost) in &score.branches {
                                let _ = writeln!(out, "  {label} -> {v} ({cost} cost)");
                            }
                        }
                        break 'cmd;
                    }
                    let cur_f = result.formula;
                    if branch.is_some() || recursive {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "Use eval-seq for terminal search instructions",
                        );
                        break 'cmd;
                    }
                    let cur_frame = cur_frame.clone();
                    let mut total_work = cur_frame.work;
                    total_work += acc_work;
                    if let Some(v) = terminal {
                        if cfg.json_mode {
                            let _ = writeln!(
                            out,
                            "{{\"event\":\"seq\",\"steps\":{},\"outcome\":\"{v}\",\"cost\":{},\"cum_cost\":{}}}",
                            json_str_slice(&step_labels),
                            acc_work.cost(),
                            total_work.cost()
                        );
                        } else {
                            let _ = writeln!(
                                out,
                                "seq [{}] -> {v}! (cost={})",
                                step_labels.join(" ; "),
                                acc_work.cost()
                            );
                        }
                        stack.push(PilotFrame {
                            formula: cur_f,
                            label: format!("seq:{v}"),
                            depth: cur_frame.depth,
                            subtree_flags: cur_frame.subtree_flags,
                            work: total_work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                    } else {
                        if cfg.json_mode {
                            let _ = writeln!(
                                out,
                                "{{\"event\":\"seq\",\"steps\":{},\"cost\":{},\"cum_cost\":{}}}",
                                json_str_slice(&step_labels),
                                acc_work.cost(),
                                total_work.cost()
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "seq [{}] | cost={}",
                                step_labels.join(" ; "),
                                acc_work.cost()
                            );
                        }
                        stack.push(PilotFrame {
                            formula: cur_f,
                            label: format!("seq:{}steps", step_labels.len()),
                            depth: cur_frame.depth,
                            subtree_flags: cur_frame.subtree_flags,
                            work: total_work,
                            siblings: Siblings::Empty,
                            explored_siblings: Vec::new(),
                        });
                        write_status(&mut out, stack.last().unwrap(), stack.len() - 1, &cfg);
                    }
                }
                "profile" => {
                    if !rest.is_empty() {
                        match PilotProfileMode::parse(rest) {
                            Ok(m) => {
                                if cfg.profile_mode != m {
                                    cfg.profile_mode = m;
                                    baselines.clear();
                                    *last_sweep = None;
                                }
                            }
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "profile", &e);
                                break 'cmd;
                            }
                        }
                    }
                    let cur_frame = stack.last().unwrap();
                    let eff = active_profile_label(cur_frame, &cfg);
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"profile\",\"mode\":\"{}\",\"effective\":\"{}\",\"depth\":{},\"low_structure\":{}}}",
                        cfg.profile_mode.as_str(), eff, cur_frame.depth, cur_frame.subtree_flags.low_structure
                    );
                    } else {
                        let _ = writeln!(
                            out,
                            "profile mode={} (effective={}, depth={}, low_structure={})",
                            cfg.profile_mode.as_str(),
                            eff,
                            cur_frame.depth,
                            cur_frame.subtree_flags.low_structure
                        );
                    }
                }
                "cutoff" => {
                    if !rest.is_empty() {
                        match PilotCutoff::parse(rest) {
                            Ok(c) => { *cutoff = c; cfg.flight.total = None; },
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "cutoff", &e);
                                break 'cmd;
                            }
                        }
                    }
                    let eff = cutoff.resolve(active_baseline_cost);
                    let base_hash = active_baseline_cost.map(|_| &hash[..12]);
                    if cfg.json_mode {
                        let eff_str = match eff {
                            Some(v) => v.to_string(),
                            None => "null".to_string(),
                        };
                        let base_str = match active_baseline_cost {
                            Some(v) => v.to_string(),
                            None => "null".to_string(),
                        };
                        let hash_str = match base_hash {
                            Some(h) => format!("\"{}\"", json_escape(h)),
                            None => "null".to_string(),
                        };
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"cutoff\",\"spec\":\"{}\",\"effective_cost\":{},\"baseline_cost\":{},\"baseline_hash\":{}}}",
                        json_escape(&cutoff.display()), eff_str, base_str, hash_str
                    );
                    } else {
                        match (active_baseline_cost, base_hash) {
                            (Some(b), Some(h)) => {
                                let _ = writeln!(
                                    out,
                                    "*cutoff ={} (effective_cost={:?}, baseline={} [hash={}])",
                                    cutoff.display(),
                                    eff,
                                    b,
                                    h
                                );
                            }
                            _ => {
                                let _ = writeln!(
                                    out,
                                    "*cutoff ={} (effective_cost={:?}, baseline=none)",
                                    cutoff.display(),
                                    eff
                                );
                            }
                        }
                    }
                }
                "solo" => {
                    match rest.to_ascii_lowercase().as_str() {
                        "" => {}
                        "on" | "1" | "true" => cfg.solo = true,
                        "off" | "0" | "false" => cfg.solo = false,
                        _ => {
                            emit_error(&mut out, cfg.json_mode, "solo", "Usage: solo [on|off]");
                            break 'cmd;
                        }
                    }
                    if cfg.json_mode {
                        let _ = writeln!(out, r#"{{"event":"solo","solo":{}}}"#, cfg.solo);
                    } else {
                        let _ = writeln!(out, "solo {}", if cfg.solo { "on" } else { "off" });
                    }
                }
                "autopilot" | "auto" => {
                    if cfg.solo {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            &cmd,
                            "autopilot/auto is disabled in solo mode",
                        );
                        break 'cmd;
                    }
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let t0 = Instant::now();
                    let lim = match *cutoff {
                        PilotCutoff::Cost(t) => Some(t),
                        _ => None,
                    };
                    let bprof = effective_profile_label(cur_frame, &cfg, false);
                    let acfg = make_rfs_cfg(cur_frame, &cfg, false, lim);
                    let (out_res, stats, _) = solve_rfs_parallel_obs(f, acfg, 1, None);
                    let wall = t0.elapsed().as_secs_f64() * 1000.0;
                    let tk = stats.work.cost();
                    let verdict = match out_res {
                        SolveOutcome::Sat(_) => "SAT",
                        SolveOutcome::Unsat => "UNSAT",
                        SolveOutcome::Interrupted => {
                            if lim.is_some() {
                                "CUTOFF"
                            } else {
                                "INT"
                            }
                        }
                    };
                    if verdict != "CUTOFF" {
                        baselines.insert(state_key.clone(), tk);
                    }
                    if cfg.json_mode {
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"autopilot\",\"verdict\":\"{}\",\"logical_verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},\"selector_cost\":0,\"total_cost\":{},\"split\":\"{}\",\"profile\":\"{bprof}\",\"wall_ms\":{:.3},\"root_leaf\":{},\"leaf\":{},\"accounting_version\":\"{}\"}}",
                        verdict, verdict, stats.nodes, stats.splits, tk, tk, json_escape(cfg.split_rule.name()), wall, cfg.root_leaf, stats.leaf_stats.json(), crate::work::ACCOUNTING_VERSION
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "autopilot({}) -> {} | prof={bprof} | Nodes={:4} Splits={:4} SolverCost={:11} Wall={:.1}ms",
                        cfg.split_rule.name(), verdict, stats.nodes, stats.splits, tk, wall
                    );
                        let _ = writeln!(out, "  {}", stats.leaf_stats.summary());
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

/// Read one logical Pilot command from `lines`, joining multi-line `{ ... }`
/// blocks and trailing-`\` line continuations with single spaces while skipping
/// blank lines and full-line `#` comments.
fn read_logical_command<R: BufRead>(
    lines: &mut R,
) -> Result<Option<String>, String> {
    let mut buf = String::new();
    let mut brace_depth = 0usize;
    let mut continued = false;
    let mut exceeded=false;
    loop {
        let mut raw=String::new();
        let len=std::io::Read::take(&mut *lines,1_048_578).read_line(&mut raw).map_err(|e|e.to_string())?;
        if len==0{break}
        if len>1_048_576 && !raw.ends_with('\n'){
            lines.skip_until(b'\n').map_err(|e|e.to_string())?;
            return Err(format!("Input requested at least {len} bytes, available 1048576"))
        }
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let (piece, has_backslash) = match trimmed.strip_suffix('\\') {
            Some(p) => (p.trim_end(), true),
            None => (trimmed, false),
        };
        for ch in piece.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => brace_depth = brace_depth.saturating_sub(1),
                _ => {}
            }
        }
        let added=piece.len()+usize::from(!buf.is_empty());
        exceeded|=buf.len()+added>1_048_576;
        if exceeded{
            if !has_backslash && brace_depth==0{return Err("Input requested over 1048576 bytes, available 1048576".into())}
            continue
        }
        buf.try_reserve(added).map_err(|_|"Command allocation failed")?;
        if !piece.is_empty() {
            if !buf.is_empty() {
                buf.push(' ');
            }
            buf.push_str(piece);
        }
        continued = has_backslash;
        if !continued && brace_depth == 0 && !buf.is_empty() {
            return Ok(Some(buf));
        }
    }
    if buf.is_empty() && !continued {
        Ok(None)
    } else if brace_depth > 0 {
        Err("Unclosed '{' at end of input".into())
    } else if continued {
        Err("Trailing '\\' continuation at end of input".into())
    } else {
        Ok(Some(buf))
    }
}

pub fn run_pilot_io<R: BufRead, W: Write>(
    initial: Formula,
    cfg: PilotConfig,
    reader: R,
    out: W,
) {
    run_pilot_io_with_status(initial, cfg, reader, out);
}

pub fn run_pilot_io_with_status<R: BufRead, W: Write>(
    initial: Formula,
    cfg: PilotConfig,
    reader: R,
    writer: W,
) -> i32 {
    let mut out = PilotOutput { writer, failed: false, last_eval: None };
    let mut session = ReplSession::new(initial, cfg);
    if !session.cfg.json_mode {
        let _ = writeln!(
            out,
            "Blackboard-SAT Interactive Pilot (type 'help' for commands)"
        );
    }
    write_status(&mut out, session.stack.last().unwrap(), 0, &session.cfg);
    if session.cfg.json_mode {
        let _ = writeln!(out, "{{\"event\":\"ready\",\"step\":0}}");
    }

    let mut lines = reader;
    loop {
        let _ = out.flush();
        let raw_cmd = match read_logical_command(&mut lines) {
            Ok(Some(cmd_line)) => cmd_line,
            Ok(None) => break,
            Err(e) => {
                emit_error(&mut out, session.cfg.json_mode, "input", &e);
                if e.starts_with("Input requested"){continue}
                if session.cfg.json_mode {
                    let _ = writeln!(
                        out,
                        "{{\"event\":\"ready\",\"step\":{}}}",
                        session.stack.len() - 1
                    );
                }
                break;
            }
        };
        let line = raw_cmd.trim();
        let mut parts = line.splitn(2, char::is_whitespace);
        let cmd = parts.next().unwrap().to_ascii_lowercase();
        let rest = parts.next().unwrap_or("").trim();

        // A standalone Solo decision uses exactly the same boundary as a macro.
        let solo_var = session.cfg.solo && cmd == "eval-var";
        let solo_body = solo_var.then(|| format!("eval-var {rest}"));
        let (cmd, rest) = if let Some(body) = &solo_body {
            (String::from("eval-seq"), body.as_str())
        } else {
            (cmd, rest)
        };

        if matches!(cmd.as_str(), "quit" | "exit" | "q") {
            break;
        }

        let cmd_start = Instant::now();
        let (hash, state_key, active_baseline_cost) = {
            let frame = session.stack.last().unwrap();
            let hash = formula_fingerprint(&frame.formula);
            let state_key = format!(
                "{}:{:?}:{:?}",
                hash,
                active_in_tree_flags(frame, &session.cfg, false),
                active_in_tree_flags(frame, &session.cfg, true)
            );
            let base = session.baselines.get(&state_key).copied();
            (hash, state_key, base)
        };

        if session.cfg.solo
            && ((cmd.starts_with("eval-") && !matches!(cmd.as_str(), "eval-seq" | "eval-all"))
                || matches!(cmd.as_str(), "sweep" | "sweep-ops" | "explain"))
        {
            emit_error(
                &mut out,
                session.cfg.json_mode,
                &cmd,
                "Native scoring is disabled in solo mode. Use eval-seq for partial evaluation.",
            );
        } else if matches!(
            cmd.as_str(),
            "eval-pass"
                | "eval-resolve"
                | "eval-def-xor"
                | "eval-def-and"
                | "eval-def-or"
                | "eval-def-or1"
                | "eval-def-ite"
                | "eval-bva"
                | "eval-add-clause"
                | "eval-del-clause"
                | "eval-res-pair"
                | "eval-hbr"
                | "eval-bridge"
                | "eval-assume"
                | "eval-subst"
                | "eval-xor"
                | "eval-card"
        ) && session.cutoff.resolve(active_baseline_cost) == Some(0)
        {
            if session.cfg.json_mode {
                let event = cmd.replace('-', "_");
                let _ = writeln!(
                    out,
                    r#"{{"event":"{event}","verdict":"CUTOFF","nodes":0,"splits":0,"solver_cost":0,"move_cost":0,"downstream_cost":0,"complete":false,"logical_verdict":"UNKNOWN","wall_ms":0}}"#
                );
            } else {
                let _ = writeln!(out, "{cmd} -> CUTOFF (0 cost)");
            }
        } else {
            let handled = session.dispatch_core(
                &mut out,
                &cmd,
                rest,
                line,
                solo_var,
                cmd_start,
                &hash,
                &state_key,
                active_baseline_cost,
            ) || session.dispatch_inspect(
                &mut out,
                &cmd,
                rest,
                cmd_start,
                &state_key,
            ) || session.dispatch_move(
                &mut out,
                &cmd,
                rest,
                &state_key,
            ) || session.dispatch_eval(
                &mut out,
                &cmd,
                rest,
                cmd_start,
                &state_key,
                active_baseline_cost,
            );
            if !handled {
                emit_error(
                    &mut out,
                    session.cfg.json_mode,
                    &cmd,
                    &format!("Unknown command '{cmd}'. Type 'help' for available commands."),
                );
            }
        }
        if session.cfg.json_mode {
            let _ = writeln!(
                out,
                "{{\"event\":\"ready\",\"step\":{}}}",
                session.stack.len() - 1
            );
        }
    }
    if out.failed || out.flush().is_err() {
        return 2;
    }
    match out.last_eval {
        Some("SAT") => 10,
        Some("UNSAT") => 20,
        _ => 0,
    }
}
