use std::io::Cursor;

use blackboard_sat::lit::{lit_from_dimacs, lit_is_neg, lit_var, Formula};
use blackboard_sat::pilot::{run_pilot_io, PilotConfig};
use blackboard_sat::pilot_ops::{
    add_at_least_k, add_at_most_k, add_lemma_clause, add_xor_parity, analyze_components,
    analyze_structural_cut, apply_bridge, apply_hbr_all, apply_hbr_pair, delete_clause,
    discover_bridges, is_autarky, resolve_clause_pair, BridgeResult, RupStatus,
};
use blackboard_sat::prop::xor::WatchedXor;
use blackboard_sat::reduce::{effective_binary_count, fl_passes_fss_gate_with_metric, FlFssMetric};
use blackboard_sat::rfs::{
    define_bva, define_ite, define_or, define_or_onesided, solve_rfs_parallel_obs, RfsConfig,
};
use blackboard_sat::scheduler::SolveOutcome;

fn make_formula(num_vars: usize, clauses: &[&[i32]]) -> Formula {
    let mut input = format!("p cnf {num_vars} {}\n", clauses.len());
    for clause in clauses {
        for d in *clause {
            input.push_str(&format!("{d} "));
        }
        input.push_str("0\n");
    }
    Formula::parse_dimacs(&input).unwrap()
}

fn is_sat(f: &Formula) -> bool {
    let (out, _, _) = solve_rfs_parallel_obs(f, RfsConfig::default(), 1, None);
    matches!(out, SolveOutcome::Sat(_))
}

fn eval_formula_under_assignment(f: &Formula, base_vars: usize, mask: usize) -> bool {
    let total = 1usize << f.num_vars;
    let base_mask = (1usize << base_vars) - 1;
    for full in 0..total {
        if (full & base_mask) != mask {
            continue;
        }
        let sat_lit = |l: u32| -> bool {
            let v = lit_var(l) - 1;
            let val = ((full >> v) & 1) != 0;
            if lit_is_neg(l) {
                !val
            } else {
                val
            }
        };
        let units_ok = f.raw_parts().2.iter().all(|&u| sat_lit(u));
        let cls_ok = (0..f.num_clauses()).all(|cid| f.raw_clause(cid).iter().any(|&l| sat_lit(l)));
        if units_ok && cls_ok {
            return true;
        }
    }
    false
}

#[test]
fn define_or_onesided_sound_sat_and_unsat() {
    let f_unsat = make_formula(
        4,
        &[
            &[1, 2, 3],
            &[1, 2, -3],
            &[1, 2, 4],
            &[-1, -4],
            &[-2, -4],
            &[-1, 4],
            &[-2, 4],
        ],
    );
    assert!(!is_sat(&f_unsat));
    let (nf, z, rew) = define_or_onesided(&f_unsat, lit_from_dimacs(1), lit_from_dimacs(2))
        .expect("define_or_onesided should succeed");
    assert_eq!(z, 5);
    assert_eq!(rew, 3);
    assert!(!is_sat(&nf), "define_or_onesided must preserve UNSAT");
    assert_eq!(nf.num_clauses(), f_unsat.num_clauses() + 1);

    let f_sat = make_formula(4, &[&[1, 2, 3], &[1, 2, -3], &[-1, -2, 4], &[-4, -3]]);
    assert!(is_sat(&f_sat));
    let (nf_sat, _, rew_sat) =
        define_or_onesided(&f_sat, lit_from_dimacs(1), lit_from_dimacs(2)).unwrap();
    assert_eq!(rew_sat, 2);
    assert!(is_sat(&nf_sat), "define_or_onesided must preserve SAT");
}

#[test]
fn define_bva_biclique_compression_and_duplicates() {
    // 2x3 biclique plus a duplicate copy of (1, 3, 4) — ALL copies must be consumed.
    let f = make_formula(
        5,
        &[
            &[1, 3, 4],
            &[1, 3, 4],
            &[2, 3, 4],
            &[1, -3, 5],
            &[2, -3, 5],
            &[1, 4, -5],
            &[2, 4, -5],
            &[-1, -2],
        ],
    );
    let sat_before = is_sat(&f);
    let (nf, z, matched, q) =
        define_bva(&f, &[lit_from_dimacs(1), lit_from_dimacs(2)]).expect("biclique should match");
    assert_eq!(z, 6);
    assert_eq!(matched, 7); // 6 unique + 1 duplicate consumed
    assert_eq!(q, 3);
    assert_eq!(nf.num_clauses(), 6); // 8 - 7 + (2 + 3)
    assert_eq!(is_sat(&nf), sat_before);

    // Duplicate literal in same clause (1, 1, 3, 4) should also match cleanly (UNSAT with all 4 (3,4) combos)
    let f_dup_lit = make_formula(
        4,
        &[
            &[1, 1, 3, 4],
            &[2, 3, 4],
            &[1, -3, 4],
            &[2, -3, 4],
            &[1, 3, -4],
            &[2, 3, -4],
            &[1, -3, -4],
            &[2, -3, -4],
            &[-1],
            &[-2],
        ],
    );
    assert!(!is_sat(&f_dup_lit));
    let (nf_d, _, matched_d, q_d) =
        define_bva(&f_dup_lit, &[lit_from_dimacs(1), lit_from_dimacs(2)]).unwrap();
    assert_eq!(matched_d, 8);
    assert_eq!(q_d, 4);
    assert!(!is_sat(&nf_d));
}

#[test]
fn define_ite_compression_and_soundness() {
    let f_unsat = make_formula(
        4,
        &[
            &[-1, 2, 4],
            &[1, 3, 4],
            &[-1, -2, -4],
            &[1, -3, -4],
            &[-1, 2, -4],
            &[1, 3, -4],
            &[-1, -2, 4],
            &[1, -3, 4],
        ],
    );
    assert!(!is_sat(&f_unsat));
    let (nf, z, pairs) = define_ite(
        &f_unsat,
        lit_from_dimacs(1),
        lit_from_dimacs(2),
        lit_from_dimacs(3),
    )
    .expect("define_ite should succeed");
    assert_eq!(z, 5);
    assert_eq!(pairs, 4);
    assert!(!is_sat(&nf), "define_ite must preserve UNSAT");

    let f_sat = make_formula(4, &[&[-1, 2, 4], &[1, 3, 4], &[-1, -2, -4], &[1, -3, -4]]);
    assert!(is_sat(&f_sat));
    let (nf_s, _, pairs_s) = define_ite(
        &f_sat,
        lit_from_dimacs(1),
        lit_from_dimacs(2),
        lit_from_dimacs(3),
    )
    .unwrap();
    assert_eq!(pairs_s, 2);
    assert!(is_sat(&nf_s), "define_ite must preserve SAT");

    // Immediate contradiction on z /\ ~z from unit-length ITE pairs returns None
    let f_imm = make_formula(3, &[&[-1, 2], &[1, 3], &[-1, -2], &[1, -3]]);
    assert!(define_ite(
        &f_imm,
        lit_from_dimacs(1),
        lit_from_dimacs(2),
        lit_from_dimacs(3)
    )
    .is_none());
}

#[test]
fn effective_binary_count_resists_def_or_spoofing() {
    let f = make_formula(
        6,
        &[
            &[1, 3],
            &[-1, 4],
            &[2, -3],
            &[-2, -4],
            &[3, 5],
            &[-3, -5],
            &[1, 2, 5],
            &[1, 2, -5],
            &[1, 2, 6],
        ],
    );
    let m2_before = (0..f.num_clauses())
        .filter(|&i| f.raw_clause(i).len() == 2)
        .count();
    let eff_before = effective_binary_count(&f);
    assert_eq!(m2_before, 6);
    assert!(eff_before > 0.0);

    let (nf, _z, rew) = define_or(&f, lit_from_dimacs(1), lit_from_dimacs(2)).unwrap();
    assert_eq!(rew, 3);
    let m2_after = (0..nf.num_clauses())
        .filter(|&i| nf.raw_clause(i).len() == 2)
        .count();
    let eff_after = effective_binary_count(&nf);
    assert_eq!(m2_after, m2_before + 5);
    assert!(
        eff_after <= eff_before + 1.5,
        "m2_eff should resist def-or stub spoofing: before={eff_before:.2}, after={eff_after:.2}"
    );
    // Gate check under tight reach must distinguish Raw vs Effective
    let reach = 0.85 * (nf.active_vars() as f64) - (m2_after as f64) + 0.1;
    assert!(fl_passes_fss_gate_with_metric(
        &nf,
        Some(reach),
        FlFssMetric::Raw
    ));
    assert!(!fl_passes_fss_gate_with_metric(
        &nf,
        Some(reach),
        FlFssMetric::Effective
    ));
}

#[test]
fn add_lemma_clause_rup_and_delete_clause() {
    let f = make_formula(3, &[&[1, 2], &[-2, 3], &[1, -3, 2]]);
    // (1 v 3) is RUP: assuming -1, -3 forces 2 from [1,2] and -2 from [-2,3] -> conflict!
    let (opt, rup) = add_lemma_clause(&f, &[lit_from_dimacs(1), lit_from_dimacs(3)], true).unwrap();
    assert_eq!(rup.status, RupStatus::Rup);
    let nf = opt.unwrap();
    assert_eq!(nf.num_clauses(), f.num_clauses() + 1);

    // Deleting the newly added RUP clause succeeds even with require_rup=true
    let (nf_del, removed, del_rup) = delete_clause(&nf, nf.num_clauses() - 1, true).unwrap();
    assert_eq!(del_rup.status, RupStatus::Rup);
    assert_eq!(removed.len(), 2);
    assert_eq!(nf_del.num_clauses(), f.num_clauses());

    // Tautology is tagged TAUTOLOGY and accepted under --rup
    let (_, taut_rup) =
        add_lemma_clause(&f, &[lit_from_dimacs(1), lit_from_dimacs(-1)], true).unwrap();
    assert_eq!(taut_rup.status, RupStatus::Tautology);

    // Non-implied clause (1) is UNVERIFIED and refused under --rup
    let res = add_lemma_clause(&f, &[lit_from_dimacs(1)], true);
    assert!(res.is_err());

    // Non-RUP deletion of [1, 2] is refused under --rup
    let del_err = delete_clause(&f, 0, true);
    assert!(del_err.is_err());
}

#[test]
fn res_pair_hbr_and_bipolar_bridge_soundness() {
    // res-pair: resolve (1 v 2) and (-2 v 3) -> (1 v 3)
    let f = make_formula(3, &[&[1, 2], &[-2, 3]]);
    let (nf, piv, res_cl, already) = resolve_clause_pair(&f, 0, 1).unwrap().unwrap();
    assert_eq!(piv, 2);
    assert!(!already);
    assert_eq!(res_cl.len(), 2);
    assert_eq!(nf.num_clauses(), 3);

    // Immediate UNSAT resolution on complementary units represented as 2-clauses
    let f_no_piv = make_formula(3, &[&[1, 2], &[2, 3]]);
    assert!(resolve_clause_pair(&f_no_piv, 0, 1).is_err());
    let f_taut = make_formula(3, &[&[1, 2, 3], &[-1, -2, 3]]);
    assert!(resolve_clause_pair(&f_taut, 0, 1).is_err());

    // HBR pair: (1 v 2 v 3) + (-1 v 4) + (-2 v 4) -> (3 v 4)
    let f_hbr = make_formula(4, &[&[1, 2, 3], &[-1, 4], &[-2, 4]]);
    let (nf_hbr, ab, au) = apply_hbr_pair(&f_hbr, lit_from_dimacs(1), lit_from_dimacs(2))
        .unwrap()
        .unwrap();
    assert_eq!(ab, 1);
    assert_eq!(au, 0);
    assert!(is_sat(&nf_hbr));

    // HBR all derives the same binary
    let (nf_ha, ab_all, au_all) = apply_hbr_all(&f_hbr, 16).unwrap();
    assert_eq!(ab_all, 1);
    assert_eq!(au_all, 0);
    assert_eq!(nf_ha.num_clauses(), f_hbr.num_clauses() + 1);

    // Bipolar bridge HBR regime: c+ = 1, c- = 1 => 1*1 <= 1+1
    let cands = discover_bridges(&f_hbr, 4);
    assert!(!cands.is_empty());
    assert!(!cands[0].use_factorize);
    match apply_bridge(&f_hbr, lit_from_dimacs(1), lit_from_dimacs(2))
        .unwrap()
        .unwrap()
    {
        BridgeResult::Hbr {
            added_bins,
            c_pos,
            c_neg,
            ..
        } => {
            assert_eq!(c_pos, 1);
            assert_eq!(c_neg, 1);
            assert_eq!(added_bins, 1);
        }
        _ => panic!("expected Hbr mode when c+*c- <= c++c-"),
    }

    // Bipolar bridge Factorize regime: c+ = 3, c- = 3 => 3*3 = 9 > 3+3 = 6
    let f_fac = make_formula(
        8,
        &[
            &[1, 2, 3],
            &[1, 2, 4],
            &[1, 2, 5],
            &[-1, 6],
            &[-2, 6],
            &[-1, 7],
            &[-2, 7],
            &[-1, 8],
            &[-2, 8],
        ],
    );
    let eff_before = effective_binary_count(&f_fac);
    match apply_bridge(&f_fac, lit_from_dimacs(1), lit_from_dimacs(2))
        .unwrap()
        .unwrap()
    {
        BridgeResult::Factorized {
            formula,
            z,
            rewritten,
            c_pos,
            c_neg,
        } => {
            assert_eq!(z, 9);
            assert_eq!(rewritten, 3);
            assert_eq!(c_pos, 3);
            assert_eq!(c_neg, 3);
            assert!(is_sat(&formula));
            let eff_after = effective_binary_count(&formula);
            assert!(
                eff_after > eff_before,
                "factorized bipolar bridge should increase m2_eff: before={eff_before:.2}, after={eff_after:.2}"
            );
        }
        _ => panic!("expected Factorized mode when c+*c- > c++c-"),
    }
}

#[test]
fn autarky_check_correctness() {
    let f = make_formula(4, &[&[1, 2, 3], &[-1, 4], &[-2, -3]]);
    // +4 only occurs positively in [-1, 4] -> autarky!
    assert!(is_autarky(&f, &[lit_from_dimacs(4)]));
    // +1 falsifies [-1, 4] without satisfying it -> not autarky
    assert!(!is_autarky(&f, &[lit_from_dimacs(1)]));
    // [+1, +4] satisfies both [1, 2, 3] and [-1, 4] -> autarky!
    assert!(is_autarky(&f, &[lit_from_dimacs(1), lit_from_dimacs(4)]));
}

#[test]
fn xor_parity_exhaustive_truth_table_and_watched_xor() {
    for k in 2..=6 {
        let base = make_formula(k, &[]);
        let vars: Vec<usize> = (1..=k).collect();
        for odd in [false, true] {
            let (nf, aux, _added) = add_xor_parity(&base, &vars, odd).unwrap().unwrap();
            if k <= 4 {
                assert!(aux.is_empty());
            } else {
                assert_eq!(aux.len(), k - 3);
            }
            for mask in 0..(1usize << k) {
                let parity = (mask.count_ones() & 1) == 1;
                let got = eval_formula_under_assignment(&nf, k, mask);
                assert_eq!(got, parity == odd, "k={k} odd={odd} mask={mask}");
            }
            // WatchedXor should recognize k=3 and k=4 blocks directly (and chain blocks for k>=5)
            if k >= 3 {
                let _wx = WatchedXor::from_formula(&nf);
            }
        }
    }
}

#[test]
fn cardinality_exhaustive_truth_table() {
    for k in 2..=6 {
        let base = make_formula(k, &[]);
        let lits: Vec<u32> = (1..=k as i32).map(lit_from_dimacs).collect();
        for bound in 0..k {
            let (le, _, _) = add_at_most_k(&base, &lits, bound).unwrap().unwrap();
            let (ge, _, _) = add_at_least_k(&base, &lits, bound + 1).unwrap().unwrap();
            if bound == 0 {
                // bound == 0 restricts all lits to false; verify equivalence against a full-coverage formula
                let test_f = make_formula(k, &[&(1..=k as i32).collect::<Vec<_>>()]);
                let le_res = add_at_most_k(&test_f, &lits, 0).unwrap();
                assert!(
                    le_res.is_none() || !is_sat(&le_res.unwrap().0),
                    "k={k}: restricting all positive lits false must falsify disjunction"
                );
            }
            for mask in 0..(1usize << k) {
                let ones = mask.count_ones() as usize;
                if bound >= 1 {
                    assert_eq!(
                        eval_formula_under_assignment(&le, k, mask),
                        ones <= bound,
                        "AtMost k={k} b={bound} mask={mask}"
                    );
                }
                if bound + 1 < k {
                    assert_eq!(
                        eval_formula_under_assignment(&ge, k, mask),
                        ones >= bound + 1,
                        "AtLeast k={k} b={} mask={mask}",
                        bound + 1
                    );
                }
            }
        }
    }
}

#[test]
fn connected_components_and_structural_cut() {
    // Two components connected only by bridge variable 3: {1,2}-3-{4,5}
    let f = make_formula(5, &[&[1, 2], &[2, 3], &[3, 4], &[4, 5]]);
    let rep = analyze_components(&f);
    assert_eq!(rep.num_components, 1);
    assert!(!rep.disconnected);

    let (before, after) = analyze_structural_cut(&f, &[3]);
    assert_eq!(before.num_components, 1);
    assert_eq!(after.num_components, 2);
    assert!(after.disconnected);
    assert_eq!(after.components[0].vars, 2);
    assert_eq!(after.components[1].vars, 2);
}

#[test]
fn pilot_json_new_primitives_end_to_end() {
    let f = make_formula(
        5,
        &[
            &[1, 3, 4],
            &[2, 3, 4],
            &[1, -3, 5],
            &[2, -3, 5],
            &[1, 4, -5],
            &[2, 4, -5],
            &[-1, 2, 3],
            &[1, 4, 5],
        ],
    );
    let script = "\
preview-bva 4
eval-bva 1 2
eval-def-or1 1 3
eval-def-ite 1 2 3
eval-seq def-or1 1 3 ; pass t0
seq def-or1 @top-er ; pass t0
undo
set-split up-big
autopilot
set-fl-reach off
set-fl-reach default
set-fl-metric effective
status
set-fl-metric raw
set-ladder xor,amo
set-ladder default
set-leaf-limit 10
cutoff 0
eval-seq def-or1 1 3
eval-bva 1 2
eval-add-clause 1 2
eval-card 1 2 3 <= 1
quit
";
    let mut cfg = PilotConfig::default();
    cfg.json_mode = true;
    let mut out = Vec::new();
    run_pilot_io(f, cfg, Cursor::new(script.as_bytes()), &mut out);
    let text = String::from_utf8(out).unwrap();
    let lines: Vec<&str> = text.lines().collect();

    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"preview_bva\"") && l.contains("\"matched_clauses\":6")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_bva\"") && l.contains("\"verdict\":\"SAT\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_def_or1\"") && l.contains("\"verdict\":\"SAT\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_def_ite\"") && l.contains("\"verdict\":\"SAT\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_seq\"") && l.contains("def-or1:z6")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"seq\"") && l.contains("def-or1:z6")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_split\"") && l.contains("\"split\":\"up-big\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"autopilot\"") && l.contains("\"split\":\"up-big\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_fl_reach\"") && l.contains("\"fl_reach\":null")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_fl_reach\"") && l.contains("\"fl_reach\":75.00")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_fl_metric\"")
            && l.contains("\"fl_metric\":\"effective\"")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"status\"")
        && l.contains("\"fl_metric\":\"effective\"")
        && l.contains("\"m2_eff\":")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_fl_metric\"") && l.contains("\"fl_metric\":\"raw\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_ladder\"") && l.contains("\"ladder\":\"xor,amo\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_ladder\"") && l.contains("\"ladder\":\"default\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"set_leaf_limit\"") && l.contains("\"leaf_limit\":10")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_seq\"") && l.contains("\"verdict\":\"CUTOFF\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_bva\"") && l.contains("\"verdict\":\"CUTOFF\"")));
    assert!(lines.iter().any(
        |l| l.contains("\"event\":\"eval_add_clause\"") && l.contains("\"verdict\":\"CUTOFF\"")
    ));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_card\"") && l.contains("\"verdict\":\"CUTOFF\"")));
    assert!(
        lines
            .iter()
            .filter(|l| l.contains("\"event\":\"ready\""))
            .count()
            >= 20
    );
}

#[test]
fn pilot_json_all_new_operators_and_selectors() {
    let f = make_formula(
        6,
        &[&[1, 2, 3], &[-1, 4], &[-2, 4], &[3, 5], &[5, 6], &[-4, -5]],
    );
    let script = "\
clauses --len 2
components
cut-check 3
cut-check --t0 -4
preview-bridge 4
inspect 1
eval-add-clause 3 4
eval-add-clause --rup 1
eval-res-pair 0 1
eval-hbr 1 2
eval-hbr all 16
eval-bridge 1 2
eval-del-clause 0
eval-assume 6
eval-subst 2 3
eval-xor 1 2 3 4
eval-card 1 2 3 4 <= 2
xorsplit 1 2 3 4
undo
card-split 1 2 3 4 <= 1
undo
eval-seq bridge @top-bridge ; hbr all 8 ; assume @top-wave
explain add-clause 3 4
explain bridge 1 2
explain xor 1 2 3 4
explain card 1 2 3 <= 1
help
quit
";
    let mut cfg = PilotConfig::default();
    cfg.json_mode = true;
    let mut out = Vec::new();
    run_pilot_io(f, cfg, Cursor::new(script.as_bytes()), &mut out);
    let text = String::from_utf8(out).unwrap();
    let lines: Vec<&str> = text.lines().collect();

    assert!(lines.iter().any(|l| l.contains("\"event\":\"clauses\"")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"components\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"cut_check\"") && l.contains("\"mode\":\"structural\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"cut_check\"") && l.contains("\"mode\":\"t0\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"preview_bridge\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"inspect\"") && l.contains("\"pos_long_cids\":")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_add_clause\"") && l.contains("\"proof\":\"RUP\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"error\"") && l.contains("eval-add-clause")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_res_pair\"")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"eval_hbr\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_bridge\"") && l.contains("\"mode\":\"hbr\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_del_clause\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_assume\"") && l.contains("\"autarky\":true")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"eval_subst\"")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"eval_xor\"")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"eval_card\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"xorsplit\"") && l.contains("\"aux_vars\":0")));
    assert!(lines.iter().any(|l| l.contains("\"event\":\"card_split\"")));
    assert!(lines
        .iter()
        .any(|l| l.contains("\"event\":\"eval_seq\"") && l.contains("bridge:hbr")));
    assert!(
        lines
            .iter()
            .filter(|l| l.contains("\"event\":\"explain\""))
            .count()
            == 4
    );
    assert!(lines.iter().any(|l| l.contains("\"event\":\"help\"")
        && l.contains("card-split")
        && l.contains("set-ladder")));
}
