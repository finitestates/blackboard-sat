//! Interactive Pilot inspection, motif discovery, and explain-mode REPL commands.
use super::*;

impl ReplSession {
    #[allow(unused_variables, unused_mut)]
    pub(super) fn dispatch_inspect<W: Write>(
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
                "inspect" => {
                    let Ok(v) = rest.parse::<usize>() else {
                        emit_error(&mut out, cfg.json_mode, "inspect", "Usage: inspect <var>");
                        break 'cmd;
                    };
                    let f = &stack.last().unwrap().formula;
                    if v == 0 || v > f.num_vars {
                        emit_error(
                            &mut out,
                            cfg.json_mode,
                            "inspect",
                            &format!("Variable {v} out of range 1..={}", f.num_vars),
                        );
                        break 'cmd;
                    }
                    let mut pos_bins = Vec::new();
                    let mut neg_bins = Vec::new();
                    let mut pos_bin_cids = Vec::new();
                    let mut neg_bin_cids = Vec::new();
                    let mut pos_long_cls: Vec<Vec<i32>> = Vec::new();
                    let mut neg_long_cls: Vec<Vec<i32>> = Vec::new();
                    let mut pos_long_cids: Vec<usize> = Vec::new();
                    let mut neg_long_cids: Vec<usize> = Vec::new();
                    for cid in 0..f.num_clauses() {
                        let cl = f.clause(cid);
                        for &l in cl {
                            if lit_var(l) == v {
                                if cl.len() == 2 {
                                    let other = if cl[0] == l { cl[1] } else { cl[0] };
                                    if lit_is_neg(l) {
                                        neg_bins.push(lit_to_dimacs(other));
                                        neg_bin_cids.push(cid);
                                    } else {
                                        pos_bins.push(lit_to_dimacs(other));
                                        pos_bin_cids.push(cid);
                                    }
                                } else {
                                    let dcl: Vec<i32> =
                                        cl.iter().map(|&x| lit_to_dimacs(x)).collect();
                                    if lit_is_neg(l) {
                                        neg_long_cls.push(dcl);
                                        neg_long_cids.push(cid);
                                    } else {
                                        pos_long_cls.push(dcl);
                                        pos_long_cids.push(cid);
                                    }
                                }
                                break;
                            }
                        }
                    }
                    if cfg.json_mode {
                        let fmt_cls = |cls: &[Vec<i32>]| -> String {
                            let mut s = String::from("[");
                            for (i, c) in cls.iter().enumerate() {
                                if i > 0 {
                                    s.push(',');
                                }
                                s.push_str(&json_i32s(c));
                            }
                            s.push(']');
                            s
                        };
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"inspect\",\"var\":{},\"pos_bins\":{},\"pos_bin_cids\":{},\"pos_long\":{},\"pos_long_cids\":{},\"pos_clauses\":{},\"neg_bins\":{},\"neg_bin_cids\":{},\"neg_long\":{},\"neg_long_cids\":{},\"neg_clauses\":{}}}",
                        v,
                        json_i32s(&pos_bins),
                        json_usize_slice(&pos_bin_cids),
                        pos_long_cls.len(),
                        json_usize_slice(&pos_long_cids),
                        fmt_cls(&pos_long_cls),
                        json_i32s(&neg_bins),
                        json_usize_slice(&neg_bin_cids),
                        neg_long_cls.len(),
                        json_usize_slice(&neg_long_cids),
                        fmt_cls(&neg_long_cls)
                    );
                    } else {
                        let _ = writeln!(
                        out,
                        "var {v}: +{v} has {} bins {:?} + {} long | -{v} has {} bins {:?} + {} long",
                        pos_bins.len(),
                        pos_bins,
                        pos_long_cls.len(),
                        neg_bins.len(),
                        neg_bins,
                        neg_long_cls.len()
                    );
                        if !pos_long_cls.is_empty() {
                            let show = pos_long_cls.len().min(16);
                            let items: Vec<String> = (0..show)
                                .map(|i| format!("[{}]{:?}", pos_long_cids[i], pos_long_cls[i]))
                                .collect();
                            let _ = writeln!(
                                out,
                                "  +{v} long ({}/{}): {}",
                                show,
                                pos_long_cls.len(),
                                items.join(" ")
                            );
                        }
                        if !neg_long_cls.is_empty() {
                            let show = neg_long_cls.len().min(16);
                            let items: Vec<String> = (0..show)
                                .map(|i| format!("[{}]{:?}", neg_long_cids[i], neg_long_cls[i]))
                                .collect();
                            let _ = writeln!(
                                out,
                                "  -{v} long ({}/{}): {}",
                                show,
                                neg_long_cls.len(),
                                items.join(" ")
                            );
                        }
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
                            let plan = split_cubes(f, *rule);
                            let count = plan.len();
                            let cubes: Vec<_> = plan.take(64).collect();
                            props_json.push_str(&format!(
                                "{{\"rule\":\"{}\",\"num_branches\":{count},\"cubes\":{}}}",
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
                                        let (s, _, a2, def, fl_o, _) = formula_metrics(
                                            rf,
                                            cfg.fl_fss_reach,
                                            cfg.fl_fss_metric,
                                        );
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
                            let plan = split_cubes(f, rule);
                            let count = plan.len();
                            let cubes: Vec<_> = plan.take(64).collect();
                            let _ = writeln!(
                                out,
                                "  {:10} ({count} branches) -> {}",
                                rule.name(),
                                format_cubes(&cubes)
                            );
                        }
                        let _ = writeln!(out, "Top-{k} degree vars (1-step T0 dry-run preview):");
                        for v in vars {
                            let lp = lit_pos(v);
                            let ln = lit_neg(lp);
                            let (sp, fp, _) = run_t0_probe(f, &[lp]);
                            let (sn, fn_, _) = run_t0_probe(f, &[ln]);
                            let p_desc = match fp {
                                Some(ref rf) => {
                                    let (sn_p, _, a2_p, def_p, _, _) =
                                        formula_metrics(rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                                    format!(
                                        "n={} m2={} a2={:.3} def={:.1}",
                                        sn_p.vars, sn_p.bins, a2_p, def_p
                                    )
                                }
                                None => sp,
                            };
                            let n_desc = match fn_ {
                                Some(ref rf) => {
                                    let (sn_n, _, a2_n, def_n, _, _) =
                                        formula_metrics(rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                                    format!(
                                        "n={} m2={} a2={:.3} def={:.1}",
                                        sn_n.vars, sn_n.bins, a2_n, def_n
                                    )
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
                    let lits = match parse_assumptions(rest, f) {
                        Ok(v) => v,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "probe", &e);
                            break 'cmd;
                        }
                    };
                    let (sn0, _, a2_0, _, _, _) =
                        formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
                    let (status, maybe_rf, work) = run_t0_probe(f, &lits);
                    let cost = work.cost();
                    match maybe_rf {
                        Some(rf) => {
                            let (sn1, _, a2_1, def1, fl_open, _) =
                                formula_metrics(&rf, cfg.fl_fss_reach, cfg.fl_fss_metric);
                            let dn = sn1.vars as isize - sn0.vars as isize;
                            let dm2 = sn1.bins as isize - sn0.bins as isize;
                            let da2 = a2_1 - a2_0;
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"probe\",\"lits\":{},\"status\":\"UNDECIDED\",\"n\":{},\"dn\":{},\"m2\":{},\"dm2\":{},\"a2\":{:.4},\"da2\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"cost\":{}}}",
                                json_lits(&lits),
                                sn1.vars,
                                dn,
                                sn1.bins,
                                dm2,
                                a2_1,
                                da2,
                                def1,
                                if fl_open { "OPEN" } else { "CLOSED" },
                                cost
                            );
                            } else {
                                let _ = writeln!(
                                out,
                                "probe {} -> UNDECIDED: n={} ({:+}) m2={} ({:+}) a2={:.3} ({:+.3}) fss_def={:.1} (fl={}) cost={}",
                                format_cube(&lits),
                                sn1.vars,
                                dn,
                                sn1.bins,
                                dm2,
                                a2_1,
                                da2,
                                def1,
                                if fl_open { "OPEN" } else { "CLOSED" },
                                cost
                            );
                            }
                        }
                        None => {
                            if cfg.json_mode {
                                let _ = writeln!(
                                out,
                                "{{\"event\":\"probe\",\"lits\":{},\"status\":\"{}\",\"cost\":{}}}",
                                json_lits(&lits),
                                json_escape(&status),
                                cost
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "probe {} -> {} (cost={})",
                                    format_cube(&lits),
                                    status,
                                    cost
                                );
                            }
                        }
                    }
                }
                "pairs" => {
                    let k: usize = rest.parse().unwrap_or(8).clamp(1, 30);
                    let f = &stack.last().unwrap().formula;
                    let (co_pairs, bridge_pairs) = discover_pairs(f, k);
                    if cfg.json_mode {
                        let mut co_json = String::from("[");
                        for (i, p) in co_pairs.iter().enumerate() {
                            if i > 0 {
                                co_json.push(',');
                            }
                            co_json.push_str(&format!(
                            "{{\"v1\":{},\"v2\":{},\"co_clauses\":{},\"weight\":{},\"dom_lits\":[{},{}],\"dom_count\":{}}}",
                            p.v1, p.v2, p.count, p.weight, p.dom_l1, p.dom_l2, p.dom_count
                        ));
                        }
                        co_json.push(']');
                        let mut br_json = String::from("[");
                        for (i, p) in bridge_pairs.iter().enumerate() {
                            if i > 0 {
                                br_json.push(',');
                            }
                            br_json.push_str(&format!(
                                "{{\"v1\":{},\"v2\":{},\"shared_bins\":{}}}",
                                p.v1, p.v2, p.shared_bins
                            ));
                        }
                        br_json.push(']');
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"pairs\",\"k\":{},\"co_occurring\":{},\"binary_bridges\":{}}}",
                        k, co_json, br_json
                    );
                    } else {
                        let _ = writeln!(out, "Top-{k} co-occurring pairs in 3..6-clauses (eqsplit / def-or / def-xor targets):");
                        for p in &co_pairs {
                            let _ = writeln!(
                                out,
                                "  ({}, {:4}) co_3cls={:2} | dom_lits=({}, {}) x{}",
                                p.v1, p.v2, p.count, p.dom_l1, p.dom_l2, p.dom_count
                            );
                        }
                        let _ = writeln!(out, "Top-{k} non-adjacent binary-bridge pairs (Zykov eqsplit / clausesplit targets):");
                        if bridge_pairs.is_empty() {
                            let _ = writeln!(out, "  (none)");
                        } else {
                            for p in &bridge_pairs {
                                let _ = writeln!(
                                    out,
                                    "  ({}, {:4}) shared_bin_neighbors={}",
                                    p.v1, p.v2, p.shared_bins
                                );
                            }
                        }
                    }
                }
                "motifs" | "xors" => {
                    let k: usize = rest.parse().unwrap_or(8).clamp(1, 30);
                    let f = &stack.last().unwrap().formula;
                    let (partials, triangles, diamonds) = discover_motifs(f, k);
                    if cfg.json_mode {
                        let mut px_json = String::from("[");
                        for (i, p) in partials.iter().enumerate() {
                            if i > 0 {
                                px_json.push(',');
                            }
                            let mut m_json = String::from("[");
                            for (j, cl) in p.missing.iter().enumerate() {
                                if j > 0 {
                                    m_json.push(',');
                                }
                                m_json.push_str(&format!("[{},{},{}]", cl[0], cl[1], cl[2]));
                            }
                            m_json.push(']');
                            px_json.push_str(&format!(
                                "{{\"vars\":[{},{},{}],\"rhs\":{},\"present\":{},\"missing\":{}}}",
                                p.v1, p.v2, p.v3, p.rhs, p.present, m_json
                            ));
                        }
                        px_json.push(']');
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"motifs\",\"k\":{},\"big_triangles\":{},\"big_diamonds\":{},\"partial_xor3\":{}}}",
                        k, triangles, diamonds, px_json
                    );
                    } else {
                        let _ = writeln!(
                            out,
                            "BIG motifs: triangles={} diamonds={} | Top-{k} partial XOR3 blocks:",
                            triangles, diamonds
                        );
                        if partials.is_empty() {
                            let _ = writeln!(out, "  (no 2/4 or 3/4 partial XOR3 triples)");
                        } else {
                            for p in &partials {
                                let _ = writeln!(
                                    out,
                                    "  ({},{},{}) rhs={} [{}/4 present] missing={:?}",
                                    p.v1, p.v2, p.v3, p.rhs, p.present, p.missing
                                );
                            }
                        }
                    }
                }
                "wave" if rest.starts_with("--balanced") || rest.starts_with("-b") => {
                    let k: usize = rest
                        .split_whitespace()
                        .nth(1)
                        .and_then(|s| s.parse().ok())
                        .unwrap_or(10)
                        .clamp(1, 30);
                    let f = &stack.last().unwrap().formula;
                    let entries = discover_wave_vars(
                        f,
                        k,
                        cfg.fl_fss_reach,
                        cfg.fl_fss_metric,
                        DiscoveryLimit::default(),
                        &mut Work::default(),
                    );
                    if cfg.json_mode {
                        let mut arr = String::from("[");
                        for (i, e) in entries.iter().enumerate() {
                            if i > 0 {
                                arr.push(',');
                            }
                            arr.push_str(&format!(
                            "{{\"var\":{},\"pos_status\":\"{}\",\"neg_status\":\"{}\",\"pos_fl_gate\":\"{}\",\"neg_fl_gate\":\"{}\",\"pos_deficit\":{:.2},\"neg_deficit\":{:.2},\"worst_deficit\":{:.2},\"d_worst_deficit\":{:.2},\"both_open\":{},\"cost\":{}}}",
                            e.var, json_escape(&e.pos_status), json_escape(&e.neg_status),
                            if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.pos_def, e.neg_def, e.worst_def, e.d_worst_def, e.both_open, e.cost
                        ));
                        }
                        arr.push(']');
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"wave_vars\",\"k\":{},\"vars\":{}}}",
                            k, arr
                        );
                    } else {
                        let _ = writeln!(out, "Top-{k} balanced cliff-crossing variables (ranked by both_open, worst_deficit):");
                        for e in &entries {
                            let _ = writeln!(
                            out,
                            "  var={:4} -> +def={:6.1} ({}, fl={}) | -def={:6.1} ({}, fl={}) | worst={:6.1} ({:+6.1}) both_open={}",
                            e.var, e.pos_def, e.pos_status, if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            e.neg_def, e.neg_status, if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.worst_def, e.d_worst_def, e.both_open
                        );
                        }
                    }
                }
                "wave-vars" => {
                    let k: usize = rest.parse().unwrap_or(10).clamp(1, 30);
                    let f = &stack.last().unwrap().formula;
                    let entries = discover_wave_vars(
                        f,
                        k,
                        cfg.fl_fss_reach,
                        cfg.fl_fss_metric,
                        DiscoveryLimit::default(),
                        &mut Work::default(),
                    );
                    if cfg.json_mode {
                        let mut arr = String::from("[");
                        for (i, e) in entries.iter().enumerate() {
                            if i > 0 {
                                arr.push(',');
                            }
                            arr.push_str(&format!(
                            "{{\"var\":{},\"pos_status\":\"{}\",\"neg_status\":\"{}\",\"pos_fl_gate\":\"{}\",\"neg_fl_gate\":\"{}\",\"pos_deficit\":{:.2},\"neg_deficit\":{:.2},\"worst_deficit\":{:.2},\"d_worst_deficit\":{:.2},\"both_open\":{},\"cost\":{}}}",
                            e.var, json_escape(&e.pos_status), json_escape(&e.neg_status),
                            if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.pos_def, e.neg_def, e.worst_def, e.d_worst_def, e.both_open, e.cost
                        ));
                        }
                        arr.push(']');
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"wave_vars\",\"k\":{},\"vars\":{}}}",
                            k, arr
                        );
                    } else {
                        let _ = writeln!(out, "Top-{k} balanced cliff-crossing variables (ranked by both_open, worst_deficit):");
                        for e in &entries {
                            let _ = writeln!(
                            out,
                            "  var={:4} -> +def={:6.1} ({}, fl={}) | -def={:6.1} ({}, fl={}) | worst={:6.1} ({:+6.1}) both_open={}",
                            e.var, e.pos_def, e.pos_status, if e.pos_fl_open { "OPEN" } else { "CLOSED" },
                            e.neg_def, e.neg_status, if e.neg_fl_open { "OPEN" } else { "CLOSED" },
                            e.worst_def, e.d_worst_def, e.both_open
                        );
                        }
                    }
                }
                "preview-er" => {
                    let k: usize = rest.parse().unwrap_or(6).clamp(1, 20);
                    let f = &stack.last().unwrap().formula;
                    let entries = discover_er_previews(f, k, cfg.fl_fss_reach, cfg.fl_fss_metric);
                    if cfg.json_mode {
                        let mut arr = String::from("[");
                        for (i, e) in entries.iter().enumerate() {
                            if i > 0 {
                                arr.push(',');
                            }
                            arr.push_str(&format!(
                            "{{\"op\":\"{}\",\"args\":\"{}\",\"rewritten_clauses\":{},\"dn\":{},\"dm2\":{},\"fss_deficit\":{:.2},\"d_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                            json_escape(&e.op), json_escape(&e.args), e.rewritten, e.dn, e.dm2, e.new_deficit, e.d_deficit, if e.fl_open { "OPEN" } else { "CLOSED" }
                        ));
                        }
                        arr.push(']');
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"preview_er\",\"k\":{},\"candidates\":{}}}",
                            k, arr
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "Dry-run ER preview (top-{k} pairs, ranked by fss_deficit drop):"
                        );
                        for e in &entries {
                            let _ = writeln!(
                            out,
                            "  {:7} {:10} -> rewritten={:3} dn={:+2} dm2={:+3} def={:6.1} ({:+6.1}) fl={}",
                            e.op, e.args, e.rewritten, e.dn, e.dm2, e.new_deficit, e.d_deficit, if e.fl_open { "OPEN" } else { "CLOSED" }
                        );
                        }
                    }
                }
                "preview-bva" => {
                    let k = rest.parse::<usize>().unwrap_or(6).clamp(1, 32);
                    let f = &stack.last().unwrap().formula;
                    let entries = discover_bva_previews(
                        f,
                        k,
                        cfg.fl_fss_reach,
                        cfg.fl_fss_metric,
                        DiscoveryLimit::default(),
                        &mut Work::default(),
                    );
                    if cfg.json_mode {
                        let items: Vec<String> = entries
                        .iter()
                        .map(|e| {
                            format!(
                                "{{\"lits\":{},\"matched_clauses\":{},\"rem_count\":{},\"net_clause_delta\":{},\"dn\":{},\"dm2\":{},\"fss_deficit\":{:.2},\"d_deficit\":{:.2},\"fl_gate\":\"{}\"}}",
                                json_lits(&e.lits),
                                e.matched_clauses,
                                e.rem_count,
                                e.net_clause_delta,
                                e.dn,
                                e.dm2,
                                e.new_deficit,
                                e.d_deficit,
                                if e.fl_open { "OPEN" } else { "CLOSED" }
                            )
                        })
                        .collect();
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"preview_bva\",\"k\":{k},\"candidates\":[{}]}}",
                            items.join(",")
                        );
                    } else if entries.is_empty() {
                        let _ = writeln!(
                            out,
                            "preview-bva: no complete bicliques (q >= 2) found in 2..6-clauses."
                        );
                    } else {
                        let _ = writeln!(out, "Top-{} one-sided BVA bicliques:", entries.len());
                        for e in &entries {
                            let lstr: Vec<String> = e
                                .lits
                                .iter()
                                .map(|&l| lit_to_dimacs(l).to_string())
                                .collect();
                            let _ = writeln!(
                            out,
                            "  bva {:14} -> matched={:3} (q={:2}) d_cl={:+3} dn={:+2} dm2={:+3} def={:6.1} ({:+6.1}) fl={}",
                            lstr.join(" "),
                            e.matched_clauses,
                            e.rem_count,
                            e.net_clause_delta,
                            e.dn,
                            e.dm2,
                            e.new_deficit,
                            e.d_deficit,
                            if e.fl_open { "OPEN" } else { "CLOSED" }
                        );
                        }
                    }
                }
                "preview-bridge" | "preview-hbr" => {
                    let k = rest.parse::<usize>().unwrap_or(6).clamp(1, 32);
                    let f = &stack.last().unwrap().formula;
                    let entries = discover_bridges(f, k);
                    let event = if cmd == "preview-hbr" {
                        "preview_hbr"
                    } else {
                        "preview_bridge"
                    };
                    if cfg.json_mode {
                        let items: Vec<String> = entries
                        .iter()
                        .map(|e| {
                            format!(
                                "{{\"lits\":[{},{}],\"c_pos\":{},\"c_neg\":{},\"mode\":\"{}\",\"hbr_pairs\":{},\"factor_bins\":{},\"d_m2_eff\":{:.3}}}",
                                lit_to_dimacs(e.l1),
                                lit_to_dimacs(e.l2),
                                e.c_pos,
                                e.c_neg,
                                if e.use_factorize { "factorize" } else { "hbr" },
                                e.hbr_pairs,
                                e.factor_bins,
                                e.d_m2_eff
                            )
                        })
                        .collect();
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"{event}\",\"k\":{k},\"candidates\":[{}]}}",
                            items.join(",")
                        );
                    } else if entries.is_empty() {
                        let _ = writeln!(
                            out,
                            "{cmd}: no bipolar bridges (c_+ >= 1 && c_- >= 1) found."
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "Top-{} bipolar bridges (ranked by Delta m2_eff):",
                            entries.len()
                        );
                        for e in &entries {
                            let mode = if e.use_factorize { "factorize" } else { "hbr" };
                            let _ = writeln!(
                            out,
                            "  ({:4},{:4}) c+={:2} c-={:2} mode={:9} hbr={:3} fac={:2} d_m2_eff={:+.3}",
                            lit_to_dimacs(e.l1),
                            lit_to_dimacs(e.l2),
                            e.c_pos,
                            e.c_neg,
                            mode,
                            e.hbr_pairs,
                            e.factor_bins,
                            e.d_m2_eff
                        );
                        }
                    }
                }
                "clauses" => {
                    let f = &stack.last().unwrap().formula;
                    let mut filter_lit: Option<Lit> = None;
                    let mut filter_var: Option<usize> = None;
                    let mut filter_len: Option<usize> = None;
                    let mut limit: usize = 32;
                    let toks: Vec<&str> = rest.split_whitespace().collect();
                    let mut idx = 0usize;
                    while idx < toks.len() {
                        match toks[idx] {
                            "--len" => {
                                idx += 1;
                                if let Some(Ok(l)) = toks.get(idx).map(|s| s.parse::<usize>()) {
                                    filter_len = Some(l);
                                } else {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "clauses",
                                        "Usage: clauses [var|lit|--len L|--limit K]",
                                    );
                                    break 'cmd;
                                }
                            }
                            "--limit" => {
                                idx += 1;
                                if let Some(Ok(l)) = toks.get(idx).map(|s| s.parse::<usize>()) {
                                    limit = l.clamp(1, 2000);
                                } else {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "clauses",
                                        "Usage: clauses [var|lit|--len L|--limit K]",
                                    );
                                    break 'cmd;
                                }
                            }
                            tok => {
                                if let Ok(d) = tok.parse::<i32>() {
                                    if d == 0 {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "clauses",
                                            "Variable/literal filter cannot be 0",
                                        );
                                        break 'cmd;
                                    }
                                    if tok.starts_with('-') || tok.starts_with('+') {
                                        filter_lit = Some(lit_from_dimacs(d));
                                    } else {
                                        filter_var = Some(d.unsigned_abs() as usize);
                                    }
                                } else {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "clauses",
                                        "Usage: clauses [var|lit|--len L|--limit K]",
                                    );
                                    break 'cmd;
                                }
                            }
                        }
                        idx += 1;
                    }
                    let mut rows: Vec<(usize, Vec<i32>)> = Vec::new();
                    let mut total_matched = 0usize;
                    for cid in 0..f.num_clauses() {
                        let cl = f.clause(cid);
                        if let Some(fl) = filter_len {
                            if cl.len() != fl {
                                continue;
                            }
                        }
                        if let Some(lit) = filter_lit {
                            if !cl.contains(&lit) {
                                continue;
                            }
                        }
                        if let Some(v) = filter_var {
                            if !cl.iter().any(|&l| lit_var(l) == v) {
                                continue;
                            }
                        }
                        total_matched += 1;
                        if rows.len() < limit {
                            rows.push((cid, cl.iter().map(|&l| lit_to_dimacs(l)).collect()));
                        }
                    }
                    if cfg.json_mode {
                        let items: Vec<String> = rows
                            .iter()
                            .map(|(cid, lits)| {
                                format!("{{\"cid\":{cid},\"lits\":{}}}", json_i32s(lits))
                            })
                            .collect();
                        let _ = writeln!(
                        out,
                        "{{\"event\":\"clauses\",\"total\":{total_matched},\"shown\":{},\"clauses\":[{}]}}",
                        rows.len(),
                        items.join(",")
                    );
                    } else {
                        let _ = writeln!(out, "clauses (showing {}/{total_matched}):", rows.len());
                        for (cid, lits) in &rows {
                            let _ = writeln!(out, "  [{cid:4}] {:?}", lits);
                        }
                    }
                }
                "components" => {
                    let f = &stack.last().unwrap().formula;
                    let rep = analyze_components(f);
                    if cfg.json_mode {
                        let _ = writeln!(
                            out,
                            "{{\"event\":\"components\",\"graph\":{}}}",
                            format_components_json(&rep)
                        );
                    } else {
                        let _ = writeln!(out, "{}", format_components_text(&rep));
                    }
                }
                "cut-check" => {
                    let f = &stack.last().unwrap().formula;
                    let trimmed = rest.trim();
                    let (use_t0, arg_str) = if let Some(after) = trimmed.strip_prefix("--t0") {
                        if after.is_empty() || after.starts_with(char::is_whitespace) {
                            (true, after.trim())
                        } else {
                            (false, trimmed)
                        }
                    } else {
                        (false, trimmed)
                    };
                    if use_t0 {
                        let lits = match parse_lits_in_range(arg_str, f.num_vars) {
                            Ok(v) => v,
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "cut-check", &e);
                                break 'cmd;
                            }
                        };
                        let before = analyze_components(f);
                        let (status, maybe_rf, work) = run_t0_probe(f, &lits);
                        let cost = work.cost();
                        match maybe_rf {
                            None => {
                                if cfg.json_mode {
                                    let _ = writeln!(
                                    out,
                                    "{{\"event\":\"cut_check\",\"mode\":\"t0\",\"lits\":{},\"status\":\"{}\",\"before_components\":{},\"after_components\":0,\"splits_graph\":true,\"cost\":{cost}}}",
                                    json_lits(&lits), json_escape(&status), before.num_components
                                );
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "cut-check --t0 {} -> {status} (cost={cost})",
                                        format_cube(&lits)
                                    );
                                }
                            }
                            Some(rf) => {
                                let after = analyze_components(&rf);
                                let splits = after.num_components > before.num_components;
                                let sizes: Vec<usize> =
                                    after.components.iter().map(|c| c.vars).collect();
                                if cfg.json_mode {
                                    let _ = writeln!(
                                    out,
                                    "{{\"event\":\"cut_check\",\"mode\":\"t0\",\"lits\":{},\"status\":\"UNDECIDED\",\"before_components\":{},\"after_components\":{},\"splits_graph\":{splits},\"largest_var_frac_before\":{:.4},\"largest_var_frac_after\":{:.4},\"component_sizes\":{},\"cost\":{cost}}}",
                                    json_lits(&lits), before.num_components, after.num_components,
                                    before.largest_var_frac, after.largest_var_frac, json_usize_slice(&sizes)
                                );
                                } else {
                                    let _ = writeln!(
                                    out,
                                    "cut-check --t0 {} -> components {}->{} (splits={splits}) | largest_frac {:.3}->{:.3} | sizes={:?} | cost={cost}",
                                    format_cube(&lits), before.num_components, after.num_components,
                                    before.largest_var_frac, after.largest_var_frac, sizes
                                );
                                }
                            }
                        }
                    } else {
                        let lits = match parse_lits_in_range(arg_str, f.num_vars) {
                            Ok(v) => v,
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "cut-check", &e);
                                break 'cmd;
                            }
                        };
                        let cut_vars: Vec<usize> = lits.iter().map(|&l| lit_var(l)).collect();
                        let (before, after) = analyze_structural_cut(f, &cut_vars);
                        let splits = after.num_components > before.num_components;
                        let sizes: Vec<usize> = after.components.iter().map(|c| c.vars).collect();
                        if cfg.json_mode {
                            let _ = writeln!(
                            out,
                            "{{\"event\":\"cut_check\",\"mode\":\"structural\",\"cut_vars\":{},\"before_components\":{},\"after_components\":{},\"splits_graph\":{splits},\"largest_var_frac_before\":{:.4},\"largest_var_frac_after\":{:.4},\"component_sizes\":{}}}",
                            json_usize_slice(&cut_vars), before.num_components, after.num_components,
                            before.largest_var_frac, after.largest_var_frac, json_usize_slice(&sizes)
                        );
                        } else {
                            let _ = writeln!(
                            out,
                            "cut-check {:?} -> components {}->{} (splits={splits}) | largest_frac {:.3}->{:.3} | sizes={:?}",
                            cut_vars, before.num_components, after.num_components,
                            before.largest_var_frac, after.largest_var_frac, sizes
                        );
                        }
                    }
                }
                "wave" => {
                    let k: usize = rest.parse().unwrap_or(10).clamp(1, 30);
                    let f = &stack.last().unwrap().formula;
                    let entries = discover_wave(
                        f,
                        k,
                        cfg.fl_fss_reach,
                        cfg.fl_fss_metric,
                        DiscoveryLimit::default(),
                        &mut Work::default(),
                    );
                    if cfg.json_mode {
                        let mut arr = String::from("[");
                        for (i, e) in entries.iter().enumerate() {
                            if i > 0 {
                                arr.push(',');
                            }
                            arr.push_str(&format!(
                            "{{\"lit\":{},\"status\":\"{}\",\"n\":{},\"dn\":{},\"m2\":{},\"dm2\":{},\"fss_deficit\":{:.2},\"d_deficit\":{:.2},\"fl_gate\":\"{}\",\"cost\":{}}}",
                            e.lit,
                            json_escape(&e.status),
                            e.n,
                            e.dn,
                            e.m2,
                            e.dm2,
                            e.fss_deficit,
                            e.d_deficit,
                            if e.fl_open { "OPEN" } else { "CLOSED" },
                            e.cost
                        ));
                        }
                        arr.push(']');
                        let _ =
                            writeln!(out, "{{\"event\":\"wave\",\"k\":{},\"lits\":{}}}", k, arr);
                    } else {
                        let _ = writeln!(
                            out,
                            "Top-{k} wavefront literals (ranked by T0 fss_deficit drop):"
                        );
                        for e in &entries {
                            if e.status == "UNDECIDED" {
                                let _ = writeln!(
                                out,
                                "  lit={:5} -> n={:3} ({:+3}) m2={:3} ({:+3}) def={:6.1} ({:+6.1}) fl={}",
                                e.lit,
                                e.n,
                                e.dn,
                                e.m2,
                                e.dm2,
                                e.fss_deficit,
                                e.d_deficit,
                                if e.fl_open { "OPEN" } else { "CLOSED" }
                            );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "  lit={:5} -> {} (cost={})",
                                    e.lit, e.status, e.cost
                                );
                            }
                        }
                    }
                }
                "explain" => {
                    let cur_frame = stack.last().unwrap();
                    let f = &cur_frame.formula;
                    let (move_label, target_move): (String, ExplainMove) = if rest.is_empty()
                        || rest.eq_ignore_ascii_case("auto")
                        || rest.eq_ignore_ascii_case("autopilot")
                    {
                        (
                            format!("autopilot({})", cfg.split_rule.name()),
                            ExplainMove::Autopilot,
                        )
                    } else if let Ok(rank) = rest.parse::<usize>() {
                        if rank == 0 {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "explain",
                                "Rank is 1-based (e.g. 'explain 1')",
                            );
                            break 'cmd;
                        }
                        let Some((ref shash, ref entries)) = last_sweep else {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "explain",
                                "No sweep results yet. Run 'sweep' or 'sweep-ops' first.",
                            );
                            break 'cmd;
                        };
                        if shash != &state_key {
                            emit_error(&mut out, cfg.json_mode, "explain", "Last sweep belongs to a different formula state. Re-run 'sweep' or 'sweep-ops' here.");
                            break 'cmd;
                        }
                        let Some((mname, mv)) = entries.get(rank - 1) else {
                            emit_error(
                                &mut out,
                                cfg.json_mode,
                                "explain",
                                &format!(
                                    "Rank {rank} out of range (last sweep had {} ranked moves)",
                                    entries.len()
                                ),
                            );
                            break 'cmd;
                        };
                        (mname.clone(), mv.clone())
                    } else {
                        let mut toks = rest.split_whitespace();
                        let op = toks.next().unwrap().to_ascii_lowercase();
                        let op_rest = rest[op.len()..].trim();
                        match op.as_str() {
                            "clause" => match parse_lits_in_range(op_rest, f.num_vars) {
                                Ok(lits) => (
                                    format!("clause{}", format_cube(&lits)),
                                    ExplainMove::Clause(lits),
                                ),
                                Err(e) => {
                                    emit_error(&mut out, cfg.json_mode, "explain", &e);
                                    break 'cmd;
                                }
                            },
                            "var" => match op_rest.parse::<usize>() {
                                Ok(v) if v >= 1 && v <= f.num_vars => {
                                    (format!("var:{v}"), ExplainMove::Var(v))
                                }
                                _ => {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "explain",
                                        "Usage: explain var <v>",
                                    );
                                    break 'cmd;
                                }
                            },
                            "split" => match SplitRule::parse(op_rest) {
                                Ok(r) => (format!("split:{}", r.name()), ExplainMove::Split(r)),
                                Err(e) => {
                                    emit_error(&mut out, cfg.json_mode, "explain", &e);
                                    break 'cmd;
                                }
                            },
                            "eq" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                match (
                                    ts.len(),
                                    ts.first().and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(1).and_then(|s| s.parse::<usize>().ok()),
                                ) {
                                    (2, Some(v1), Some(v2))
                                        if v1 >= 1
                                            && v2 >= 1
                                            && v1 <= f.num_vars
                                            && v2 <= f.num_vars
                                            && v1 != v2 =>
                                    {
                                        (format!("eq:({v1},{v2})"), ExplainMove::Eq(v1, v2))
                                    }
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain eq <v1> <v2>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "xor3" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                match (
                                    ts.len(),
                                    ts.first().and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(1).and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(2).and_then(|s| s.parse::<usize>().ok()),
                                ) {
                                    (3, Some(v1), Some(v2), Some(v3))
                                        if v1 >= 1
                                            && v2 >= 1
                                            && v3 >= 1
                                            && v1 <= f.num_vars
                                            && v2 <= f.num_vars
                                            && v3 <= f.num_vars
                                            && v1 != v2
                                            && v1 != v3
                                            && v2 != v3 =>
                                    {
                                        (
                                            format!("xor3:({v1},{v2},{v3})"),
                                            ExplainMove::Xor3(v1, v2, v3),
                                        )
                                    }
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain xor3 <v1> <v2> <v3>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "def-or" | "def-or1" | "def-and" => {
                                match parse_lits_in_range(op_rest, f.num_vars) {
                                    Ok(lits) if lits.len() == 2 => {
                                        let mv = match op.as_str() {
                                            "def-and" => ExplainMove::DefAnd(lits[0], lits[1]),
                                            "def-or1" => ExplainMove::DefOr1(lits[0], lits[1]),
                                            _ => ExplainMove::DefOr(lits[0], lits[1]),
                                        };
                                        (format!("{op}{}", format_cube(&lits)), mv)
                                    }
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain def-or|def-or1|def-and <l1> <l2>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "def-ite" => match parse_lits_in_range(op_rest, f.num_vars) {
                                Ok(lits) if lits.len() == 3 => (
                                    format!("def-ite{}", format_cube(&lits)),
                                    ExplainMove::DefIte(lits[0], lits[1], lits[2]),
                                ),
                                _ => {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "explain",
                                        "Usage: explain def-ite <c> <t> <e>",
                                    );
                                    break 'cmd;
                                }
                            },
                            "bva" => match parse_lits_in_range(op_rest, f.num_vars) {
                                Ok(lits) if lits.len() >= 2 => {
                                    (format!("bva{}", format_cube(&lits)), ExplainMove::Bva(lits))
                                }
                                _ => {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "explain",
                                        "Usage: explain bva <l1> <l2> [l3 ...]",
                                    );
                                    break 'cmd;
                                }
                            },
                            "add-clause" => {
                                let (req_rup, ls) = parse_rup_flag(op_rest);
                                match parse_lits_in_range(ls, f.num_vars) {
                                    Ok(lits) => (
                                        format!("add-clause{}", format_cube(&lits)),
                                        ExplainMove::AddClause(lits, req_rup),
                                    ),
                                    Err(e) => {
                                        emit_error(&mut out, cfg.json_mode, "explain", &e);
                                        break 'cmd;
                                    }
                                }
                            }
                            "del-clause" => {
                                let (req_rup, cs) = parse_rup_flag(op_rest);
                                match cs.parse::<usize>() {
                                    Ok(cid) => (
                                        format!("del-clause:{cid}"),
                                        ExplainMove::DelClause(cid, req_rup),
                                    ),
                                    Err(_) => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain del-clause [--rup] <cid>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "res-pair" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                match (
                                    ts.len(),
                                    ts.first().and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(1).and_then(|s| s.parse::<usize>().ok()),
                                ) {
                                    (2, Some(c1), Some(c2)) => (
                                        format!("res-pair:({c1},{c2})"),
                                        ExplainMove::ResPair(c1, c2),
                                    ),
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain res-pair <cid1> <cid2>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "hbr" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                if ts.is_empty() || ts[0].eq_ignore_ascii_case("all") {
                                    let lim_n = ts
                                        .get(1)
                                        .and_then(|s| s.parse::<usize>().ok())
                                        .unwrap_or(256);
                                    (format!("hbr:all({lim_n})"), ExplainMove::HbrAll(lim_n))
                                } else {
                                    match parse_lits_in_range(op_rest, f.num_vars) {
                                        Ok(lits) if lits.len() == 2 => (
                                            format!("hbr{}", format_cube(&lits)),
                                            ExplainMove::HbrPair(lits[0], lits[1]),
                                        ),
                                        _ => {
                                            emit_error(
                                                &mut out,
                                                cfg.json_mode,
                                                "explain",
                                                "Usage: explain hbr [<l1> <l2>|all [N]]",
                                            );
                                            break 'cmd;
                                        }
                                    }
                                }
                            }
                            "bridge" => match parse_lits_in_range(op_rest, f.num_vars) {
                                Ok(lits) if lits.len() == 2 => (
                                    format!("bridge{}", format_cube(&lits)),
                                    ExplainMove::Bridge(lits[0], lits[1]),
                                ),
                                _ => {
                                    emit_error(
                                        &mut out,
                                        cfg.json_mode,
                                        "explain",
                                        "Usage: explain bridge <l1> <l2>",
                                    );
                                    break 'cmd;
                                }
                            },
                            "assume" => match parse_assumptions(op_rest, f) {
                                Ok(lits) => (
                                    format!("assume{}", format_cube(&lits)),
                                    ExplainMove::Assume(lits),
                                ),
                                Err(e) => {
                                    emit_error(&mut out, cfg.json_mode, "explain", &e);
                                    break 'cmd;
                                }
                            },
                            "subst" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                match (
                                    ts.len(),
                                    ts.first().and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(1).and_then(|s| s.parse::<i32>().ok()),
                                ) {
                                    (2, Some(v), Some(dl))
                                        if dl != 0
                                            && v >= 1
                                            && v <= f.num_vars
                                            && lit_var(lit_from_dimacs(dl)) <= f.num_vars
                                            && v != lit_var(lit_from_dimacs(dl)) =>
                                    {
                                        (
                                            format!("subst:({v}:={dl})"),
                                            ExplainMove::Subst(v, lit_from_dimacs(dl)),
                                        )
                                    }
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain subst <var> <lit>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "xor" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                let vs: Result<Vec<usize>, _> =
                                    ts.iter().map(|s| s.parse::<usize>()).collect();
                                match vs {
                                    Ok(v) if v.len() >= 2 => (
                                        format!(
                                            "xor:{}",
                                            v.iter()
                                                .map(|x| x.to_string())
                                                .collect::<Vec<_>>()
                                                .join("^")
                                        ),
                                        ExplainMove::XorK(v),
                                    ),
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain xor <v1> <v2> [v3 ...]",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "card" => match parse_card_spec(op_rest, f.num_vars) {
                                Ok((lits, b)) => (
                                    format!("card{}<={b}", format_cube(&lits)),
                                    ExplainMove::Card(lits, b),
                                ),
                                Err(e) => {
                                    emit_error(&mut out, cfg.json_mode, "explain", &e);
                                    break 'cmd;
                                }
                            },
                            "def-xor" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                match (
                                    ts.len(),
                                    ts.first().and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(1).and_then(|s| s.parse::<usize>().ok()),
                                ) {
                                    (2, Some(v1), Some(v2))
                                        if v1 >= 1
                                            && v2 >= 1
                                            && v1 <= f.num_vars
                                            && v2 <= f.num_vars
                                            && v1 != v2 =>
                                    {
                                        (
                                            format!("def-xor:({v1},{v2})"),
                                            ExplainMove::DefXor(v1, v2),
                                        )
                                    }
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain def-xor <v1> <v2>",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            "resolve" => {
                                let ts: Vec<&str> = op_rest.split_whitespace().collect();
                                match (
                                    ts.first().and_then(|s| s.parse::<usize>().ok()),
                                    ts.get(1)
                                        .and_then(|s| s.parse::<usize>().ok())
                                        .unwrap_or(64),
                                ) {
                                    (Some(v), mr) if v >= 1 && v <= f.num_vars => {
                                        (format!("resolve:{v}"), ExplainMove::Resolve(v, mr))
                                    }
                                    _ => {
                                        emit_error(
                                            &mut out,
                                            cfg.json_mode,
                                            "explain",
                                            "Usage: explain resolve <v> [max_res]",
                                        );
                                        break 'cmd;
                                    }
                                }
                            }
                            _ => {
                                emit_error(&mut out, cfg.json_mode, "explain", "Usage: explain [auto|<rank>|clause|var|split|eq|xor3|xor|card|add-clause|del-clause|res-pair|hbr|bridge|assume|subst|def-or|def-or1|def-and|def-xor|def-ite|bva|resolve ...]");
                                break 'cmd;
                            }
                        }
                    };

                    let base_lim = match *cutoff {
                        PilotCutoff::Cost(t) => Some(t),
                        _ => None,
                    };
                    let base_sum = match explain_move_run(
                        f,
                        cur_frame,
                        &cfg,
                        &ExplainMove::Autopilot,
                        base_lim,
                    ) {
                        Ok(s) => s,
                        Err(e) => {
                            emit_error(&mut out, cfg.json_mode, "explain", &e);
                            break 'cmd;
                        }
                    };
                    let is_auto_only = matches!(target_move, ExplainMove::Autopilot);
                    let move_sum = if is_auto_only {
                        None
                    } else {
                        let mlim = cutoff.resolve(Some(base_sum.total_cost));
                        match explain_move_run(f, cur_frame, &cfg, &target_move, mlim) {
                            Ok(s) => Some(s),
                            Err(e) => {
                                emit_error(&mut out, cfg.json_mode, "explain", &e);
                                break 'cmd;
                            }
                        }
                    };
                    let wall = cmd_start.elapsed().as_secs_f64() * 1000.0;

                    if let Some(ms) = move_sum {
                        let mut all_passes: BTreeSet<String> =
                            base_sum.pass_cost.keys().cloned().collect();
                        all_passes.extend(ms.pass_cost.keys().cloned());
                        let mut diffs: Vec<(String, u64, u64, i128)> = all_passes
                            .into_iter()
                            .map(|p| {
                                let bt = base_sum.pass_cost.get(&p).map_or(0, |x| x.1);
                                let mt = ms.pass_cost.get(&p).map_or(0, |x| x.1);
                                (p, bt, mt, mt as i128 - bt as i128)
                            })
                            .collect();
                        diffs.sort_by(|a, b| b.3.abs().cmp(&a.3.abs()).then_with(|| a.0.cmp(&b.0)));
                        // Partial work is a lower bound. Exhaustive SAT and
                        // single-slice runs are different experiments from autopilot.
                        let comparable = matches!(base_sum.verdict, "SAT" | "UNSAT")
                            && base_sum.verdict == ms.verdict
                            && base_sum.total_cost > 0
                            && !(cfg.eval_all_branches
                                && ms.verdict == "SAT"
                                && !ms.branches.is_empty())
                            && !matches!(
                                target_move,
                                ExplainMove::Assume(_)
                                    | ExplainMove::Subst(..)
                                    | ExplainMove::AddClause(_, false)
                                    | ExplainMove::DelClause(_, false)
                            );
                        let (delta, percent, comparison) = if comparable {
                            let d = ms.total_cost as i128 - base_sum.total_cost as i128;
                            let pct = -100.0 * d as f64 / base_sum.total_cost as f64;
                            (
                                d.to_string(),
                                format!("{pct:.2}"),
                                format!("delta={d:+} ({pct:+.2}% saved)"),
                            )
                        } else {
                            (
                                "null".into(),
                                "null".into(),
                                "comparison unavailable".to_owned(),
                            )
                        };
                        if cfg.json_mode {
                            let branches_json = ms.branches.iter().map(|b| {
                            format!(
                                "{{\"branch\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},\"decisive\":{}}}",
                                json_escape(&b.label), b.verdict, b.nodes, b.splits, b.cost, format_decisive_json(&b.decisive)
                            )
                        }).collect::<Vec<_>>().join(",");
                            let diffs_json = diffs.iter().map(|(p, bt, mt, dt)| {
                            format!("{{\"pass\":\"{}\",\"baseline_cost\":{bt},\"move_cost\":{mt},\"delta_cost\":{dt}}}", json_escape(p))
                        }).collect::<Vec<_>>().join(",");
                            let _ = writeln!(
                            out,
                            "{{\"event\":\"explain\",\"move\":\"{}\",\"baseline_profile\":\"{}\",\"move_profile\":\"{}\",\"baseline_verdict\":\"{}\",\"move_verdict\":\"{}\",\"baseline_cost\":{},\"move_cost\":{},\"opening_cost\":{},\"comparable\":{comparable},\"delta_cost\":{delta},\"saved_percent\":{percent},\"baseline_decisive\":{},\"move_decisive\":{},\"branches\":[{branches_json}],\"pass_diffs\":[{diffs_json}],\"wall_ms\":{wall:.3}}}",
                            json_escape(&move_label), base_sum.profile, ms.profile, base_sum.verdict, ms.verdict,
                            base_sum.total_cost, ms.total_cost, ms.opening_cost,
                            format_decisive_json(&base_sum.decisive), format_decisive_json(&ms.decisive)
                        );
                        } else {
                            let _ = writeln!(
                            out,
                            "explain {} vs autopilot({}) | base={} ({}, prof={}) -> move={} ({}, prof={}) | {comparison} | wall={:.1}ms",
                            move_label, cfg.split_rule.name(), base_sum.total_cost, base_sum.verdict, base_sum.profile,
                            ms.total_cost, ms.verdict, ms.profile, wall
                        );
                            let _ = writeln!(
                                out,
                                "  Baseline decisive: {}",
                                format_decisive_text(&base_sum.decisive)
                            );
                            let _ = writeln!(
                                out,
                                "  Move     decisive: {}",
                                format_decisive_text(&ms.decisive)
                            );
                            if !ms.branches.is_empty() {
                                let _ = writeln!(out, "  Branches:");
                                for b in &ms.branches {
                                    let _ = writeln!(
                                    out,
                                    "    {:22} -> {:6} | Nodes={:4} Splits={:4} SolverCost={:11} | decisive: {}",
                                    b.label, b.verdict, b.nodes, b.splits, b.cost, format_decisive_text(&b.decisive)
                                );
                                }
                            }
                            let _ = writeln!(out, "  Pass cost diff (SolverCost):");
                            for (p, bt, mt, dt) in diffs {
                                let _ = writeln!(
                                    out,
                                    "    {:16} base={:11} move={:11} delta={:+11}",
                                    p, bt, mt, dt
                                );
                            }
                        }
                    } else {
                        let mut rows: Vec<(String, u64, u64, u64)> = base_sum
                            .pass_cost
                            .iter()
                            .map(|(p, &(c, t, d))| (p.clone(), c, t, d))
                            .collect();
                        rows.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
                        if cfg.json_mode {
                            let passes_json = rows.iter().map(|(p, c, t, d)| {
                            format!("{{\"pass\":\"{}\",\"calls\":{c},\"cost\":{t},\"perm_deductions\":{d}}}", json_escape(p))
                        }).collect::<Vec<_>>().join(",");
                            let _ = writeln!(
                            out,
                            "{{\"event\":\"explain\",\"move\":\"{}\",\"profile\":\"{}\",\"verdict\":\"{}\",\"nodes\":{},\"splits\":{},\"solver_cost\":{},\"decisive\":{},\"passes\":[{passes_json}],\"wall_ms\":{wall:.3}}}",
                            json_escape(&move_label), base_sum.profile, base_sum.verdict, base_sum.nodes, base_sum.splits, base_sum.total_cost,
                            format_decisive_json(&base_sum.decisive)
                        );
                        } else {
                            let _ = writeln!(
                            out,
                            "explain {} -> {} | prof={} | Nodes={:4} Splits={:4} SolverCost={:11} | wall={:.1}ms",
                            move_label, base_sum.verdict, base_sum.profile, base_sum.nodes, base_sum.splits, base_sum.total_cost, wall
                        );
                            let _ = writeln!(
                                out,
                                "  Decisive: {}",
                                format_decisive_text(&base_sum.decisive)
                            );
                            for (p, c, t, d) in rows {
                                let share = if base_sum.total_cost > 0 {
                                    100.0 * t as f64 / base_sum.total_cost as f64
                                } else {
                                    0.0
                                };
                                let _ = writeln!(
                                    out,
                                    "    {:16} calls={:4} cost={:11} ({:5.1}%) perm_ded={}",
                                    p, c, t, share, d
                                );
                            }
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
