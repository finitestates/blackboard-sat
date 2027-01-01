//! Small, reproducible CNFs. Keep generation out of the measured region.
use blackboard_sat::lit::Formula;
use std::fmt::Write;

pub fn random_three(n: usize, m: usize, seed: u64, planted: bool) -> String {
    let mut state = seed;
    let mut draw = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut text = format!("p cnf {n} {m}\n");
    for _ in 0..m {
        let mut clause = [0i32; 3];
        for i in 0..3 {
            loop {
                let v = (1 + draw() % n as u64) as i32;
                if !clause[..i].iter().any(|x| x.abs() == v) {
                    clause[i] = if draw() & 1 == 0 { v } else { -v };
                    break;
                }
            }
        }
        if planted && clause.iter().all(|&v| v < 0) {
            clause[0] = -clause[0];
        }
        let [a, b, c] = clause;
        writeln!(text, "{a} {b} {c} 0").unwrap();
    }
    text
}

fn chain(n: usize, contradiction: bool) -> String {
    let m = n + usize::from(contradiction);
    let mut text = format!("p cnf {n} {m}\n1 0\n");
    for i in 1..n {
        writeln!(text, "-{i} {} 0", i + 1).unwrap();
    }
    if contradiction {
        writeln!(text, "-{n} 0").unwrap();
    }
    text
}

fn pigeonhole(holes: usize) -> String {
    let pigeons = holes + 1;
    let n = pigeons * holes;
    let m = pigeons + holes * pigeons * (pigeons - 1) / 2;
    let mut text = format!("p cnf {n} {m}\n");
    for p in 0..pigeons {
        for h in 1..=holes {
            let v = p * holes + h;
            write!(text, "{v} ").unwrap();
        }
        text.push_str("0\n");
        for q in 0..p {
            for h in 1..=holes {
                writeln!(text, "-{} -{} 0", p * holes + h, q * holes + h).unwrap();
            }
        }
    }
    text
}

pub fn suite(mut run: impl FnMut(&str, usize, Formula)) {
    for n in [16, 32, 48, 64] {
        for seed in 1..=12 {
            let cnf = random_three(n, 17 * n / 4, seed, false);
            run(
                "random3",
                seed as usize,
                Formula::parse_dimacs(&cnf).unwrap(),
            );
        }
    }
    for n in [32, 64, 96] {
        for seed in 1..=6 {
            let cnf = random_three(n, 5 * n, seed, true);
            run(
                "planted3",
                seed as usize,
                Formula::parse_dimacs(&cnf).unwrap(),
            );
        }
    }
    for n in [32, 128, 512, 1024] {
        for unsat in [false, true] {
            run(
                if unsat { "chain_unsat" } else { "chain_sat" },
                0,
                Formula::parse_dimacs(&chain(n, unsat)).unwrap(),
            );
        }
    }
    for h in 3..=7 {
        run(
            "pigeonhole",
            h,
            Formula::parse_dimacs(&pigeonhole(h)).unwrap(),
        );
    }
}
