//! Run with make -C spec/reversible correspondence. The extracted OCaml
//! process is stateless between cases and never linked into the solver.
use super::{board::UndoOp, Board, BoardView, UBoard};
use crate::lit::{lit_from_dimacs, lit_is_neg, lit_to_dimacs, lit_var, Formula};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::process::{ChildStdin, ChildStdout, Command, Stdio};

struct Oracle {
    input: BufWriter<ChildStdin>,
    output: BufReader<ChildStdout>,
}

impl Oracle {
    fn reply(&mut self) -> String {
        self.input.flush().unwrap();
        let mut line = String::new();
        assert_ne!(
            self.output.read_line(&mut line).unwrap(),
            0,
            "Coq oracle exited"
        );
        line.trim_end().to_owned()
    }

    fn check_pilot(&mut self, f: &Formula, case: usize) -> usize {
        if f.num_vars == 0 {
            return 0;
        }
        let mut failures = 0;
        let x = (case % f.num_vars + 1) as i32;
        let x = if case % 2 == 0 { x } else { -x };
        let expected = crate::pilot::transaction_trace(f, x);
        writeln!(
            self.input,
            "probe\nwrite 1\nwrite 3\ntrial {x}\nworld\nexit\nworld"
        )
        .unwrap();
        writeln!(self.input, "hook\nwrite 1\nwrite 5\nworld\nabort\nworld").unwrap();
        writeln!(self.input, "hook\nwrite 1\nwrite 7\nworld\ncommit\nworld").unwrap();
        for line in expected {
            assert_eq!(self.reply(), line, "world case {case}");
        }
        let mut b = Board::new(f).unwrap();
        let mut stats = super::SearchStats::default();
        if b.propagate(None, &mut stats) {
            for candidate in [x, -x] {
                let before = b.clone();
                if b.probe_conflict(&[lit_from_dimacs(candidate)], &mut stats)
                    .unwrap()
                {
                    failures += 1;
                    writeln!(self.input, "failed {candidate}").unwrap();
                    assert_eq!(
                        self.reply(),
                        "UNSAT",
                        "failed literal {candidate}, case {case}"
                    );
                }
                assert_eq!(before, b);
            }
        }
        failures
    }

    fn check_search(&mut self, b: &Board, case: usize) {
        use UndoOp::*;
        writeln!(self.input, "show").unwrap();
        let mut out = format!(
            "{} {} {} {} ",
            b.sparse.active, b.free_marks, b.free_cl, b.free_lits
        );
        for v in &b.assign {
            out.push(match v {
                None => '-',
                Some(true) => '1',
                Some(false) => '0',
            });
        }
        for ids in [&b.sparse.ids, &b.sparse.positions] {
            out.push('|');
            for i in ids {
                write!(out, ",{i}").unwrap();
            }
        }
        let clause = |s: &mut String, c: &super::board::ClauseSlice| {
            write!(s, "/{}", c.active).unwrap();
            for &l in &b.lits[c.start..c.start + c.len as usize] {
                write!(s, ",{}", lit_to_dimacs(l)).unwrap();
            }
        };
        for c in &b.clauses {
            clause(&mut out, c);
        }
        for ids in [&b.der_sparse.ids, &b.der_sparse.positions] {
            out.push('|');
            for i in ids {
                write!(out, ",{i}").unwrap();
            }
        }
        write!(out, "|{}", b.der_sparse.active).unwrap();
        for c in &b.der {
            clause(&mut out, c);
        }
        out.push('|');
        let mut occ = Vec::new();
        for v in 1..=b.assign.len() as i32 {
            for l in [v, -v] {
                occ.extend(b.derived_occ(lit_from_dimacs(l)).map(|id| (l, id)));
            }
        }
        occ.sort_unstable();
        for (l, id) in occ {
            write!(out, "{l}:{id},").unwrap();
        }
        out.push('|');
        for op in b.trail.iter().rev() {
            match op {
                OrigShorten(i, j) => write!(out, "s{i},{j}"),
                OrigHide(i, j) => write!(out, "h{i},{j}"),
                DerShorten(i, j) => write!(out, "d{i},{j}"),
                DerHide(i, p) => write!(out, "H{i},{p}"),
                DerAdd => write!(out, "+"),
                Assign(v) => write!(out, "a{v}"),
                Mark(..) => write!(out, "m"),
            }
            .unwrap();
        }
        assert_eq!(self.reply(), out, "case {case}, depth {}", b.trail.len());
    }

    fn replay(&mut self, b: &mut Board, case: usize) -> usize {
        use UndoOp::*;
        let storage = (b.trail.as_ptr(), b.trail.capacity());
        self.check_search(b, case);
        b.mark(None);
        writeln!(self.input, "mark").unwrap();
        self.check_search(b, case);
        let n = b.assign.len();
        if n != 0 {
            for x in [1, -1] {
                if x < 0 && case % 3 == 0 {
                    // Growing across a hidden boundary moves an existing ID.
                    b.hide_der(0);
                    writeln!(self.input, "dh 0").unwrap();
                    self.check_search(b, case);
                }
                let y = n as i32;
                let start = b.lits.len() - b.free_lits;
                b.lits[start..start + 2].copy_from_slice(&[lit_from_dimacs(x), lit_from_dimacs(y)]);
                b.add_der(2);
                writeln!(self.input, "add {x} {y}").unwrap();
                self.check_search(b, case);
            }
        }
        // Let indexed propagation choose the operations, then replay them
        // individually on a second Rust board to check every intermediate state.
        let mut shadow = b.clone();
        for v in 1..=n {
            let start = b.trail.len();
            let signed = if (case >> (v - 1)) & 1 == 0 {
                v as i32
            } else {
                -(v as i32)
            };
            b.mark(None);
            b.assume(lit_from_dimacs(signed), &mut super::SearchStats::default());
            for &op in &b.trail[start..] {
                match op {
                    Mark(..) => {
                        shadow.mark(None);
                        writeln!(self.input, "mark")
                    }
                    Assign(i) => {
                        shadow.assign[i as usize] = b.assign[i as usize];
                        shadow.record(op);
                        writeln!(self.input, "assign {signed}")
                    }
                    OrigShorten(i, j) => {
                        shadow.shorten_orig(i as usize, j as usize);
                        writeln!(self.input, "shorten {i} {j}")
                    }
                    OrigHide(i, _) => {
                        shadow.hide_orig(i as usize);
                        writeln!(self.input, "hide {i}")
                    }
                    DerShorten(i, j) => {
                        shadow.shorten_der(i as usize, j as usize);
                        writeln!(self.input, "ds {i} {j}")
                    }
                    DerHide(i, _) => {
                        shadow.hide_der(i as usize);
                        writeln!(self.input, "dh {i}")
                    }
                    DerAdd => unreachable!(),
                }
                .unwrap();
                self.check_search(&shadow, case);
            }
            self.check_search(b, case);
        }
        let steps = b.trail.len();
        b.pending.clear();
        while !b.trail.is_empty() {
            if case % 2 == 0 && b.trail.len() > 3 {
                b.unwind_to_mark();
                writeln!(self.input, "unwind").unwrap();
            } else {
                b.step_bwd();
                writeln!(self.input, "back").unwrap();
            }
            self.check_search(b, case);
        }
        assert_eq!(storage, (b.trail.as_ptr(), b.trail.capacity()));
        steps * 2
    }

    fn check_dfs(
        &mut self,
        f: &Formula,
        case: usize,
        (c, l, k): (usize, usize, usize),
    ) -> (bool, usize) {
        let n = f.num_vars;
        let mut b = Board::with_limits(f, 2, 4, 0, n + 1, 0).unwrap();
        let original = b.clone();
        write!(self.input, "{n} {c} {l} {k}").unwrap();
        for clause in b.active_cnf() {
            for &lit in clause {
                write!(self.input, " {}", lit_to_dimacs(lit)).unwrap();
            }
            write!(self.input, " 0").unwrap();
        }
        writeln!(self.input).unwrap();
        let result = self.reply();
        let mut answer = vec![0; n + 1];
        let rust = b.solve_into(&mut answer).unwrap();
        assert_eq!(b, original, "DFS restoration case {case}");
        let brute = (0..1 << n).any(|bits| f.verify_model(&model(n, bits)));
        assert_eq!(rust, brute, "Rust DFS case {case}");
        assert_eq!(result != "UNSAT", brute, "Coq DFS case {case}");
        if rust {
            assert!(f.verify_model(&answer));
            assert!(f.verify_model(&model(n, result.parse().unwrap())));
        }
        let steps = self.replay(&mut b, case);
        assert_eq!(b, original, "trace restoration case {case}");
        (rust, steps)
    }

    fn check_bve(&mut self, f: &Formula, case: usize, (c, l, k): (usize, usize, usize)) -> usize {
        let n = f.num_vars;
        let mut bve = UBoard::with_capacity(f, c, l, k).unwrap();
        let initial = bve.clone();
        let mut depth = 0;
        for i in 0..n {
            let x = 1 + (case + i) % n;
            writeln!(self.input, "elim {x}").unwrap();
            let expected = if bve.bve_step_fwd(x).is_ok() {
                depth += 1;
                bve_state(&bve, f)
            } else {
                "rejected".to_owned()
            };
            assert_eq!(self.reply(), expected, "eliminate {x} in case {case}");
        }
        for _ in 0..depth {
            assert!(bve.bve_step_bwd());
            writeln!(self.input, "undo").unwrap();
            assert_eq!(self.reply(), bve_state(&bve, f), "BVE rollback case {case}");
        }
        assert_eq!(bve, initial, "BVE restoration case {case}");
        depth
    }
}

fn model(n: usize, bits: usize) -> Vec<u8> {
    let mut values = vec![0; n + 1];
    for (v, x) in values[1..].iter_mut().enumerate() {
        *x = ((bits >> v) & 1) as u8;
    }
    values
}

// Compare clause multisets (including duplicates) and the complete graph
// of the lifting function on satisfying assignments of the residual.
fn bve_state(b: &UBoard, f: &Formula) -> String {
    let (c, l, k) = b.remaining();
    let mut out = format!("{c} {l} {k}");
    let mut clauses: Vec<_> = b
        .active_cnf()
        .map(|cl| {
            let mut lits: Vec<_> = cl.iter().copied().map(lit_to_dimacs).collect();
            lits.sort_unstable();
            lits
        })
        .collect();
    clauses.sort_unstable();
    for cl in clauses {
        out.push('/');
        for lit in cl {
            write!(out, ",{lit}").unwrap();
        }
    }
    out.push('|');
    for bits in 0..1 << f.num_vars {
        let mut a = model(f.num_vars, bits);
        if b.active_cnf()
            .all(|cl| cl.iter().any(|&l| (a[lit_var(l)] != 0) != lit_is_neg(l)))
        {
            b.lift_model(&mut a).unwrap();
            assert!(f.verify_model(&a));
            let lifted = a[1..]
                .iter()
                .rev()
                .fold(0usize, |m, &v| 2 * m + usize::from(v));
            write!(out, "{bits}:{lifted},").unwrap();
        }
    }
    out
}

fn subsets<'a>(n: usize, clauses: &'a [&str]) -> impl Iterator<Item = Formula> + 'a {
    (0..1usize << clauses.len()).map(move |mask| {
        let mut text = format!("p cnf {n} {}\n", mask.count_ones());
        for (i, cl) in clauses.iter().enumerate() {
            if mask & (1 << i) != 0 {
                writeln!(text, "{cl} 0").unwrap();
            }
        }
        Formula::parse_dimacs(&text).unwrap()
    })
}

fn generated(case: usize) -> Formula {
    let mut seed = case as u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let n = 3 + case % 5;
    let m = 1 + next() as usize % (4 * n);
    let mut text = format!("p cnf {n} {m}\n");
    for _ in 0..m {
        for _ in 0..1 + next() % 4 {
            let v = 1 + next() as usize % n;
            let sign = if next() & 1 == 0 { "" } else { "-" };
            write!(text, "{sign}{v} ").unwrap();
        }
        text.push_str("0\n");
    }
    Formula::parse_dimacs(&text).unwrap()
}

#[test]
#[ignore = "requires the extracted oracle: make -C spec/reversible correspondence"]
fn extracted_search_and_elimination() {
    let mut child = Command::new("target/reversible-oracle/oracle")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut oracle = Oracle {
        input: BufWriter::new(child.stdin.take().unwrap()),
        output: BufReader::new(child.stdout.take().unwrap()),
    };
    let mut failed_literals = 0;
    let mut transitions = 0;
    let mut commits = 0;
    let mut rejects = 0;
    let mut sat = 0;
    // All canonical clauses on zero to two variables; all proper
    // three-literal clauses on three variables; then seeded mixed widths.
    let inputs = subsets(0, &[""])
        .chain(subsets(1, &["1", "-1", ""]))
        .chain(subsets(
            2,
            &["1", "-1", "2", "-2", "1 2", "1 -2", "-1 2", "-1 -2", ""],
        ))
        .chain(subsets(
            3,
            &[
                "1 2 3", "1 2 -3", "1 -2 3", "1 -2 -3", "-1 2 3", "-1 2 -3", "-1 -2 3", "-1 -2 -3",
            ],
        ))
        .chain((1..=8192).map(generated));
    let mut cases = 0;
    for (case, f) in inputs.enumerate() {
        cases += 1;
        let n = f.num_vars;
        let limits = match case % 7 {
            0 => (0, 0, n),
            1 => (n, 1, n),
            2 => (1, 16, 1),
            _ => (4 * n, 16 * n, n),
        };
        let (verdict, steps) = oracle.check_dfs(&f, case, limits);
        failed_literals += oracle.check_pilot(&f, case);
        sat += usize::from(verdict);
        transitions += steps;
        let depth = oracle.check_bve(&f, case, limits);
        commits += depth;
        rejects += n - depth;
        writeln!(oracle.input, "end").unwrap();
        assert_eq!(oracle.reply(), "restored");
    }
    drop(oracle);
    assert!(child.wait().unwrap().success());
    assert!(failed_literals > 0);
    println!("{failed_literals} failed literals checked");
    println!("{cases} formulas, {sat} SAT, {transitions} search transitions, {commits} eliminations and inverses, {rejects} rejections");
}

#[test]
fn mixed_policies_match_truth_tables() {
    use crate::pilot::ReversiblePilot;
    let policies=[
        "try resolve @top-bve-shrink else noop ; try fl-local cands hops=1 limit=4 @top-var else noop ; solve-leaf",
        "probe { try resolve @top-var else noop } ; try sym-break mode=compact auto else noop ; try split @top-jw else solve-leaf",
        "try choicesplit @smallest-eo else { try solve-2sat else { try solve-horn else split @top-var } }"
    ].map(|s|ReversiblePilot::compile(s).unwrap());
    for case in 1..=1024 {
        let f = generated(case);
        let expected = (0..1 << f.num_vars).any(|bits| f.verify_model(&model(f.num_vars, bits)));
        for (index, p) in policies.iter().enumerate() {
            let mut witness = vec![9; f.num_vars + 1];
            let result = p.solve_into(&f, &mut witness, &mut Default::default());
            assert_eq!(result, Ok(expected), "case {case}, policy {index}");
            if expected {
                assert!(f.verify_model(&witness));
            } else {
                assert!(witness.iter().all(|&v| v == 9));
            }
        }
    }
}

// Coq substitutes syntactically. Rust also removes tautologies, merges
// duplicates and propagates units. Compare their complete model graphs.
fn rewrite_models(b: &UBoard) -> String {
    let n = b.num_vars();
    let mut out = String::new();
    for bits in 0..1 << n {
        let mut m = model(n, bits);
        let value = |l| (m[lit_var(l)] != 0) != lit_is_neg(l);
        if b.assign[..n]
            .iter()
            .enumerate()
            .any(|(i, x)| x.is_some_and(|t| t != (m[i + 1] != 0)))
            || !b.active_cnf().all(|row| row.iter().copied().any(value))
        {
            continue;
        }
        b.lift_model(&mut m).unwrap();
        let lifted = m[1..].iter().rev().fold(0, |x, &v| 2 * x + v as usize);
        write!(out, "{bits}:{lifted},").unwrap();
    }
    out
}

#[test]
#[ignore = "requires extracted Coq oracle"]
fn extracted_rewrites() {
    use crate::pilot::ReversiblePilot;
    let mut child = Command::new("target/reversible-oracle/oracle")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut oracle = Oracle {
        input: BufWriter::new(child.stdin.take().unwrap()),
        output: BufReader::new(child.stdout.take().unwrap()),
    };
    let policies = [
        "macro leaf = solve-leaf\neqsplit 1 2 recurse leaf",
        "compact",
        "scc equiv",
        "scc solve",
        "pass t0",
        "probe budget=3 { ext-def 1 -2 ; subst 1 2 ; loop { noop } } ; solve-leaf",
    ]
    .map(|s| ReversiblePilot::compile(s).unwrap());
    let mut seed = 0xb72321u64;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut steps = 0;
    for case in 0..2048 {
        let n = 3 + case % 4;
        let count = 2 + draw() as usize % (4 * n);
        let mut text = format!("p cnf {n} {count}\n1 2 0\n");
        for _ in 1..count {
            let width = if case % 2 == 0 {
                2
            } else {
                2 + draw() as usize % 2
            };
            let mut used = 0u32;
            while used.count_ones() < width as u32 {
                let v = 1 + draw() as usize % n;
                if used & (1 << v) != 0 {
                    continue;
                }
                used |= 1 << v;
                let sign = if draw() & 1 == 0 { "" } else { "-" };
                write!(text, "{sign}{v} ").unwrap();
            }
            text.push_str("0\n");
        }
        let f = Formula::parse_dimacs(&text).unwrap();
        let mut b = UBoard::with_capacity(&f, count + 8, 4 * count + 32, n).unwrap();
        let original = b.clone();
        write!(oracle.input, "{n} 0 0 0").unwrap();
        for c in b.active_cnf() {
            for &l in c {
                write!(oracle.input, " {}", lit_to_dimacs(l)).unwrap();
            }
            write!(oracle.input, " 0").unwrap();
        }
        writeln!(oracle.input).unwrap();
        let sat = oracle.reply() != "UNSAT";
        for op in ["subst", "and", "xor"] {
            let rep = if draw() & 1 == 0 { 2 } else { -2 };
            writeln!(oracle.input, "rewrite {op} 1 {rep}").unwrap();
            let expected = oracle.reply();
            let depth = b.enter_scope().unwrap();
            match op {
                "subst" => {
                    let r = b.subst_step_fwd(1, rep).unwrap();
                    assert!(!r.conflict || expected.is_empty());
                }
                "and" => assert_eq!(b.ext_def_and(1, rep).unwrap() as usize, n + 1),
                _ => assert_eq!(b.ext_def_xor(1, rep).unwrap() as usize, n + 1),
            }
            assert_eq!(rewrite_models(&b), expected, "{case} {op}");
            if op == "subst" {
                assert!(b.subst_step_bwd());
            }
            b.leave_scope(depth);
            assert_eq!(b, original);
            steps += 2;
        }
        for p in &policies {
            let mut m = vec![0; n + 1];
            assert_eq!(
                p.solve_into(&f, &mut m, &mut Default::default()),
                Ok(sat),
                "case {case}"
            );
            if sat {
                assert!(f.verify_model(&m));
            }
        }
        writeln!(oracle.input, "end").unwrap();
        assert_eq!(oracle.reply(), "restored");
    }
    drop(oracle);
    assert!(child.wait().unwrap().success());
    println!(
        "{steps} rewrite and rollback transitions, {} policy comparisons",
        2048 * policies.len()
    );
}
