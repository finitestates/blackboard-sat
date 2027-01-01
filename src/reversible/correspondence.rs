//! Run with make -C spec/reversible correspondence. The extracted OCaml
//! process is stateless between cases and never linked into the solver.
use super::{board::UndoOp, Board, BveBoard};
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

    fn check_search(&mut self, b: &Board, case: usize) {
        writeln!(self.input, "show").unwrap();
        let mut expected = format!("{} {} {} ", b.active_clauses, b.free_marks, b.top);
        for assignment in &b.assign {
            expected.push(match assignment {
                None => '-',
                Some(true) => '1',
                Some(false) => '0',
            });
        }
        for c in &b.clauses {
            write!(expected, "/{}", c.active).unwrap();
            for &l in &c.lits {
                write!(expected, ",{}", lit_to_dimacs(l)).unwrap();
            }
        }
        assert_eq!(
            self.reply(),
            expected.trim_end(),
            "search case {case}, depth {}",
            b.top
        );
    }

    // Replay a fixed assignment order through Rust’s real swap operations.
    // Every inverse transition exposes one more intermediate forward state.
    fn replay(&mut self, b: &mut Board, case: usize) -> usize {
        self.check_search(b, case);
        for v in 1..=b.assign.len() {
            let start = b.top;
            b.mark(None);
            let signed = if (case >> (v - 1)) & 1 == 0 {
                v as i32
            } else {
                -(v as i32)
            };
            b.assume(lit_from_dimacs(signed));
            for op in &b.trail[start..b.top] {
                match op {
                    UndoOp::Mark(_) => writeln!(self.input, "mark"),
                    UndoOp::Assign(_) => writeln!(self.input, "assign {signed}"),
                    UndoOp::Shorten(i, j) => writeln!(self.input, "shorten {i} {j}"),
                    UndoOp::Hide(i) => writeln!(self.input, "hide {i}"),
                    UndoOp::Vacant(..) => unreachable!(),
                }
                .unwrap();
            }
            self.check_search(b, case);
        }
        let steps = b.top;
        while b.top != 0 {
            b.step_bwd();
            writeln!(self.input, "back").unwrap();
            self.check_search(b, case);
        }
        2 * steps
    }

    fn check_dfs(
        &mut self,
        f: &Formula,
        case: usize,
        (c, l, k): (usize, usize, usize),
    ) -> (bool, usize) {
        let n = f.num_vars;
        let mut b = Board::new(f).unwrap();
        let original = b.clone();
        write!(self.input, "{n} {c} {l} {k}").unwrap();
        for clause in &b.clauses {
            for &lit in &clause.lits {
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
        let mut bve = BveBoard::new(f, c, l, k).unwrap();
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
fn bve_state(b: &BveBoard, f: &Formula) -> String {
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
    println!("{cases} formulas, {sat} SAT, {transitions} search transitions, {commits} eliminations and inverses, {rejects} rejections");
}
