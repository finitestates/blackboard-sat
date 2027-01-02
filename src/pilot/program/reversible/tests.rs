use super::*;
const CNF: &str = "p cnf 4 4\n1 2 0\n-1 3 0\n-2 4 0\n-3 -4 0";
fn run(cnf: &str, source: &str) -> bool {
    let f = Formula::parse_dimacs(cnf).unwrap();
    let p = ReversiblePilot::compile(source).unwrap();
    let mut s = Session::new(&p, &f).unwrap();
    let initial = s.board.clone();
    let result = s.solve(&f);
    assert_eq!(s.board, initial, "{source}");
    let answer = result.unwrap_or_else(|e| panic!("{source}: {e:?}"));
    if let Some(m) = &answer {
        assert!(f.verify_model(m));
    }
    answer.is_some()
}

#[test]
fn unsupported_even_in_dead_arms() {
    for op in [
        "bva",
        "def-or 1 2",
        "bridge",
        "factor compact",
        "xorsplit 1 2 3 4 5",
        "card-split",
        "sym-break auto",
        "fl-local cone 1",
        "split @top-bva",
        "split @top-sim-eq",
        "split @top-er",
        "split @top-bridge",
    ] {
        assert!(
            matches!(
                ReversiblePilot::compile(&format!("if n < 0 then {op}")),
                Err(PolicyError::Unsupported(_))
            ),
            "{op}"
        );
    }
}

#[test]
fn control_and_reductions() {
    let p = ReversiblePilot::compile(
        "
        int a = 0 ;
        for v = active do set a = a + 1 ;
        while a < 6 do set a = a + 1 ;
        loop { break } ;
        repeat 2 do { set a = a + 1 ;
        continue } ;
        set search.mass = a + +/[clauses](#/[clause(_)](1)) ;
        set table.t[1] = 10 ;
        decay table.t 1/2 ;
        probe { resolve 1 ;
        set scratch[0] = clause_count ;
        set a = 11 } ;
        set search.test = a + scratch[0] ;
        solve-leaf
    ",
    )
    .unwrap();
    let f = Formula::parse_dimacs(CNF).unwrap();
    let mut s = Session::new(&p, &f).unwrap();
    assert!(s.solve(&f).unwrap().is_some());
    assert_eq!(s.memory.search["mass"], 16);
    assert_eq!(s.memory.search["test"], 14);
    assert_eq!(s.memory.tables["t"][1], 5);
}

#[test]
fn hooks_commit_or_abort_and_child_paths_are_local() {
    let p = ReversiblePilot::compile(
        "
        macro child = set path.x = 9 ; solve-leaf
        macro done(v) = set search.x = v + get(path.x) ; set table.t[2] = last_child_var
        macro bad = set search.x = 99 ; assume 2
        set path.x = 3 ; split 1 recurse child after done(4)
    ",
    )
    .unwrap();
    let f = Formula::parse_dimacs(CNF).unwrap();
    let mut s = Session::new(&p, &f).unwrap();
    let before = s.board.clone();
    assert!(s.solve(&f).unwrap().is_some());
    assert_eq!(s.memory.search["x"], 7);
    assert_eq!(s.memory.tables["t"][2], 1);
    let saved = s.memory.clone();
    assert!(s.hook("bad", &[]).is_err());
    assert_eq!(s.memory, saved);
    assert_eq!(s.board, before);
}

#[test]
fn operators_and_exit_paths() {
    for policy in [
        "try add-clause --rup 1 else noop ; res-pair 0 1 ; solve-leaf",
        "add-clause --rup 2 3 ; del-clause --rup 4 ; solve-2sat",
        "resolve 1 ; try solve-horn else solve-leaf",
        "try try-model scratch 0..3 else split @top-jw",
        "macro leaf = solve-leaf\ncubesplit 1 2 | 1 -2 | -1 recurse leaf",
        "macro leaf = solve-leaf\nclausesplit 1 3 recurse leaf",
        "let v = @top-bal-var ; split v",
        "fl-local cands hops=1 limit=4 @top-var ; solve-leaf",
        "probe { assume 1 } ; solve-leaf",
    ] {
        assert!(run(CNF, policy));
    }
    let failed = "p cnf 3 3\n-1 2 0\n-1 -2 0\n1 3 0";
    assert!(run(failed, "fl-local cands hops=0 1 ; solve-leaf"));
    assert!(run(failed, "assume 1 ; solve-leaf"));
    let eo = "p cnf 3 4\n1 2 3 0\n-1 -2 0\n-1 -3 0\n-2 -3 0";
    assert!(run(eo, "sym-break mode=compact 1:2 ; solve-leaf"));
    for order in ["natural", "reverse", "degree", "least-constraining"] {
        assert!(run(eo, &format!("choicesplit @tightest-eo order={order}")));
    }
}

#[test]
fn functional_php7_choicesplit() {
    // The benchmark PHP uses only at-least-one rows. Here each pigeon
    // additionally has explicit pairwise exclusions, as required for EO.
    use std::fmt::Write as _;
    let mut text = String::from("p cnf 56 372\n");
    for i in 0..8 {
        for j in 1..=7 {
            write!(text, "{} ", 7 * i + j).unwrap();
        }
        text.push_str("0\n");
        for j in 1..=7 {
            for k in 1..j {
                writeln!(text, "-{} -{} 0", 7 * i + j, 7 * i + k).unwrap();
            }
            for k in 0..i {
                writeln!(text, "-{} -{} 0", 7 * i + j, 7 * k + j).unwrap();
            }
        }
    }
    assert!(!run(
        &text,
        "try sym-break mode=compact auto else noop ; try choicesplit @tightest-eo else solve-leaf"
    ));
}

#[test]
fn cursor_values_and_fuel_match_on_the_same_rows() {
    fn read(view: &dyn BoardView, expr: &control::ExprAst) -> (i64, Work) {
        let mut extra = extra::Extra::default();
        let mut occ = None;
        let mut bulk = control::Bulk {
            slots: 262_144,
            held: 0,
            fuel: 10000,
            remaining: None,
            interrupted: false,
        };
        let mut env = control::EvalEnv {
            formula: Some(view),
            extra: Some(&mut extra),
            occ: Some(&mut occ),
            bulk: Some(&mut bulk),
            ..Default::default()
        };
        let mut work = Work::ZERO;
        let value = control::eval_expr(
            expr,
            &BTreeMap::new(),
            &memory::Memory::default(),
            &mut env,
            &mut work,
            &mut control::unknown,
        )
        .unwrap();
        (value, work)
    }
    let f = Formula::parse_dimacs(CNF).unwrap();
    let b = UBoard::new(&f).unwrap();
    for text in [
        "+/(pos(_))",
        "+/[clauses](#/[clause(_)](1))",
        "+/[occ(1)](clause_len(_))",
    ] {
        let expr = control::parse_expr(text).unwrap();
        assert_eq!(read(&f, &expr), read(&b, &expr));
    }
}

#[test]
fn restart_and_sibling_isolation() {
    let f = Formula::parse_dimacs("p cnf 5 5\n-1 2 0\n-1 -2 0\n1 3 0\n3 4 0\n-4 5 0").unwrap();
    let p=ReversiblePilot::compile("
        macro done = set search.calls = get(search.calls) + 1 ; set search.sum = get(search.sum) + get(path.value)
        macro child = set path.value = 77 ; resolve 4 ; solve-leaf
        if get(search.ready) == 0 then { set search.ready = 1 ; restart } ;
        set path.value = 3 ; split 1 recurse child after done
    ").unwrap();
    let mut s = Session::new(&p, &f).unwrap();
    let before = s.board.clone();
    assert!(f.verify_model(&s.solve(&f).unwrap().unwrap()));
    assert_eq!(s.memory.search["calls"], 2);
    assert_eq!(s.memory.search["sum"], 6);
    assert_eq!(s.board, before);
}

#[test]
fn bva_macro_commits_and_probe_restores_the_complete_board() {
    let f = Formula::parse_dimacs("p cnf 3 2\n1 3 0\n2 3 0").unwrap();
    let policy=ReversiblePilot::compile("
 macro factor_pair = ext-def 1 2 ; add-clause --rup last_ext 3 ; del-clause --rup 0 ; del-clause --rup 0
 macro trial = probe budget=200 { factor_pair }
 trial ;
 set search.status = probe.outcome ;
 set search.dv = last_probe_dvars ;
 set search.dc = probe.dclauses ;
 set search.dl = last_probe_dlits ;
 if probe.outcome == 0 then factor_pair
 ").unwrap();
    let mut s = Session::new(&policy, &f).unwrap();
    let before = s.board.clone();
    let code = &policy.routines["rec"].code;
    let mut locals = Locals::default();
    assert!(matches!(
        s.block(&policy.routines["trial"].code, 0, &mut locals, 1),
        Ok(Flow::Next)
    ));
    assert_eq!(s.board, before);
    assert_eq!(s.registers[0], 0);
    assert!(
        s.registers[1] > 5,
        "expected RUP and gate work to be billed"
    );
    assert_eq!(s.registers[2..6], [-1, -2, -5, 0]);
    let root = s.enter(ExecMode::Node).unwrap();
    assert!(matches!(s.block(code, 0, &mut locals, 0), Ok(Flow::Next)));
    assert_eq!(s.memory.search["status"], 0);
    assert_eq!(
        (
            s.memory.search["dv"],
            s.memory.search["dc"],
            s.memory.search["dl"]
        ),
        (-1, -2, -5)
    );
    assert_eq!(s.board.num_vars(), 4);
    assert_eq!(s.board.active_clause_count(), 4);
    assert_eq!(s.registers[5], 4);
    let Flow::Answer(Some(m)) = s.dfs().unwrap() else {
        panic!("expected model")
    };
    assert_eq!(m.len(), 4);
    assert!(f.verify_model(&m));
    s.leave(root, false).unwrap();
    assert_eq!(s.board, before);
}

#[test]
fn probe_exits_and_caps() {
    let f = Formula::parse_dimacs(CNF).unwrap();
    for (body, status, expected_spent) in [
        ("noop", 0, 1),
        ("assume 1 -1", 1, 4),
        ("loop { noop }", 2, 7),
        ("subst 1 1", 3, 1),
    ] {
        let p=ReversiblePilot::compile(&format!("probe budget=7 {{ {body} }} ; set search.result = last_probe_outcome ; set search.spent = probe.fuel")).unwrap();
        let mut s = Session::new(&p, &f).unwrap();
        let snapshot = s.board.clone();
        assert!(s.solve(&f).unwrap().is_some());
        assert_eq!(s.memory.search["result"], status);
        assert_eq!(s.memory.search["spent"], expected_spent, "{body}");
        assert_eq!(s.board, snapshot);
    }
    for (src, cap, ext, status) in [
        ("solve-leaf", 1, 0, "TIMEOUT"),
        ("ext-def 1 2", 200, 0, "REJECTED"),
        ("try ext-xor @top-pair else noop", 200, 0, "SAT"),
        ("ext-xor @top-pair", 200, 1, "SAT"),
    ] {
        let result = ReversiblePilot::compile(src)
            .unwrap()
            .evaluate(&f, cap, Some(ext))
            .unwrap();
        assert_eq!(result.status, status);
        assert!(result.fuel <= cap);
        assert_eq!(result.ext_vars_used, ext);
    }
}

#[test]
fn proportional_fuel_billing_covers_selectors_and_primitives() {
    let f = Formula::parse_dimacs(
        "p cnf 6 8\n1 2 0\n-1 3 0\n-2 4 0\n-3 5 0\n-4 6 0\n-5 -6 0\n1 4 5 0\n2 3 6 0",
    )
    .unwrap();
    let probe_fuel = |body: &str| {
        let p = ReversiblePilot::compile(&format!(
            "probe budget=10000 {{ {body} }} ; set search.spent = probe.fuel ; solve-leaf"
        ))
        .unwrap();
        let mut s = Session::new(&p, &f).unwrap();
        s.solve(&f).unwrap();
        s.memory.search["spent"]
    };
    for body in [
        "try fl-local cands hops=1 limit=4 @top-var else noop",
        "try sym-break mode=compact auto else noop",
        "try resolve @top-bve-shrink else noop",
        "let v = @top-jw",
        "let v = @top-bal-var",
    ] {
        assert!(
            probe_fuel(body) > 5,
            "expected proportional fuel for `{body}`, got {}",
            probe_fuel(body)
        );
    }
    let two_sat = ReversiblePilot::compile("try solve-2sat else noop ; solve-leaf")
        .unwrap()
        .evaluate(&f, 10_000, None)
        .unwrap();
    let plain = ReversiblePilot::compile("solve-leaf")
        .unwrap()
        .evaluate(&f, 10_000, None)
        .unwrap();
    assert!(two_sat.fuel > plain.fuel + 5);
    assert!(matches!(
        ReversiblePilot::compile("split -@top-bva"),
        Err(PolicyError::Unsupported(_))
    ));
}

#[test]
fn signed_equivalence_and_binary_contradiction() {
    for policy in [
        "scc",
        "scc solve",
        "normalize scc equiv",
        "pass t0",
        "compact plain ; scc solve",
        "subst 1 2",
        "macro leaf = solve-leaf\neqsplit 1 2 recurse leaf",
    ] {
        assert!(run("p cnf 2 2\n1 2 0\n-1 -2 0", policy));
        assert!(!run("p cnf 2 4\n1 2 0\n-1 -2 0\n-1 2 0\n1 -2 0", policy));
    }
}

#[test]
fn timeout_preserves_work_and_restores_dfs_suffix() {
    let f = Formula::parse_dimacs(CNF).unwrap();
    let p = ReversiblePilot::compile("solve-leaf").unwrap();
    let mut s = Session::configured(&p, &f, 0, 2).unwrap();
    let root = s.board.clone();
    assert!(matches!(s.solve(&f), Err(StepError::Fatal(e)) if e == TIMEOUT));
    assert_eq!(s.stats.decisions, 1);
    assert_eq!(s.board, root);
}

#[test]
fn compact_hides_cross_arena_duplicates_and_forces_units() {
    let f = Formula::parse_dimacs("p cnf 4 3\n1 2 0\n1 -2 0\n3 4 0").unwrap();
    let p = ReversiblePilot::compile("add-clause --rup 3 4 ; compact").unwrap();
    let mut s = Session::new(&p, &f).unwrap();
    let root = s.board.clone();
    let mark = s.enter(ExecMode::Node).unwrap();
    s.block(&p.routines["rec"].code, 0, &mut Locals::default(), 0)
        .unwrap();
    assert_eq!(s.board.assigned(lit_pos(1)), Some(true));
    assert_eq!(s.board.active_clause_count(), 1);
    s.leave(mark, false).unwrap();
    assert_eq!(s.board, root);
}

#[test]
fn space_observers_survive_probe_rollback() {
    let f = Formula::parse_dimacs(CNF).unwrap();
    let p = ReversiblePilot::compile(
        "set search.cap = used_live_slots + remaining_live_slots ;
 set search.used = used_live_slots ; set search.free = free_der_slots ;
 set search.lits = free_der_lits ; probe { ext-def 1 2 ; int left = remaining_live_slots } ;
 set search.peak = probe.peak_slots ; set search.delta = probe.dslots ;
 set search.post = used_der_slots ; set search.ext = free_ext ; solve-leaf",
    )
    .unwrap();
    let mut s = Session::limited(&p, &f, 1, 500, Some(3)).unwrap();
    s.bulk.slots = 128;
    let before = s.board.clone();
    s.solve(&f).unwrap();
    assert_eq!(s.board, before);
    let b = &s.memory.search;
    assert_eq!(b["cap"], 128);
    assert_eq!(b["used"], 1);
    assert_eq!(b["free"], 3);
    assert_eq!(b["lits"], before.free_der_lits() as i64);
    assert_eq!((b["peak"], b["delta"], b["post"], b["ext"]), (3, -3, 0, 1));
    let limited = p
        .evaluate_with_limits(&f, 500, Some(1), Some(2), 128)
        .unwrap();
    assert_eq!(limited.peak_slots, 0);
    for reg in REGISTERS
        .into_iter()
        .chain(["probe.peak_slots", "probe.dslots"])
    {
        for op in ["int", "let", "set"] {
            assert!(
                ReversiblePilot::compile(&format!("{op} {reg} = 1")).is_err(),
                "{op} {reg}"
            );
        }
    }
}
