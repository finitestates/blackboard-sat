//! Compare actual Pilot execution with independently metered, direct Rust loops.
//! Run with cargo test --test native_equivalence -- --nocapture.
use blackboard_sat::{
    lit::{lit_to_dimacs, Formula, MeteredFormula},
    pilot::{run_pilot_io, PilotConfig},
    work::Work,
};
use std::io::Cursor;

fn run(f: &Formula, commands: &str) -> String {
    let mut out = vec![];
    run_pilot_io(
        f.clone(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(format!(
            "set-fuel 1000000 10000000\n{commands}\naudit-work\nquit\n"
        )),
        &mut out,
    );
    let log = String::from_utf8(out).unwrap();
    assert!(
        !log.contains(r#""event":"error""#) && log.contains(r#""consistent":true"#),
        "{log}"
    );
    log.lines()
        .find(|l| l.contains(r#""event":"eval_seq""#))
        .unwrap()
        .to_owned()
}

fn number(row: &str, key: &str) -> i64 {
    row.split_once(&format!(r#""{key}":"#))
        .unwrap_or_else(|| panic!("missing {key} in {row}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn fixture(n: usize, m: usize) -> Formula {
    // Distinct variables within a clause. Keep variable n positive to exercise pure detection.
    let mut s = format!("p cnf {n} {m}\n");
    let mut seed = 41u64;
    for i in 0..m {
        for j in 0..2 + i % 4 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let v = 1 + (i * 7 + j) % n;
            if seed >> 63 != 0 && v != n {
                s.push('-');
            }
            s.push_str(&format!("{v} "));
        }
        s.push_str("0\n");
    }
    Formula::parse_dimacs(&s).unwrap()
}

// Dense i64 vectors with implicit zero extension. Count logical cells, never capacity.
fn put(buf: &mut Vec<i64>, i: usize, x: i64, w: &mut Work) {
    let grow = (i + 1).saturating_sub(buf.len());
    w.word_ops += 1 + grow as u64;
    w.bytes_copied += 8 * (grow as u64 + 1);
    if grow != 0 {
        buf.resize(i + 1, 0);
    }
    buf[i] = x;
}

fn get(buf: &[i64], i: usize, w: &mut Work) -> i64 {
    w.word_ops += 1;
    buf.get(i).copied().unwrap_or(0)
}

#[derive(Clone, Copy, Debug)]
enum Task {
    Histogram,
    Degree,
    Pure,
    Model,
    Jw,
    Binary,
    Rank,
}
use Task::*;

const DEGREE: &str = "for i = 0..clause_count - 1 do { for j = 0..clause_len(i) - 1 do { int idx = lit_var(clause_lit(i,j)) ; set scratch[idx] = scratch[idx] + 1 } }";
const DIGEST: &str = "int digest = 0 ; for v = 0..scratch_len - 1 do { int digest = digest + (v + 1) * scratch[v] } ; set search.answer = digest";

fn policy(task: Task) -> String {
    match task {
        Histogram => format!("for i = 0..clause_count - 1 do {{ int k = clause_len(i) ; set scratch[k] = scratch[k] + 1 }} ; {DIGEST}"),
        Degree => format!("{DEGREE} ; {DIGEST}"),
        Rank => format!("{DEGREE} ; int best = 1 ; for v = 2..num_vars do {{ if scratch[v] > scratch[best] then int best = v }} ; set search.answer = best"),
        Pure => "for i = 0..clause_count - 1 do { for j = 0..clause_len(i) - 1 do { int x = clause_lit(i,j) ; int idx = lit_var(x) ; if x > 0 then set scratch[idx] = scratch[idx] | 1 else set scratch[idx] = scratch[idx] | 2 } } ; int total = 0 ; for v = 1..num_vars do { if scratch[v] == 1 or scratch[v] == 2 then int total = total + v } ; set search.answer = total".into(),
        Model => "int bad = 0 ; for i = 0..clause_count - 1 do { int sat = 0 ; for j = 0..clause_len(i) - 1 do { if clause_lit(i,j) < 0 then int sat = 1 } ; int bad = bad + 1 - sat } ; set search.answer = bad".into(),
        Jw => format!("int off = num_vars ; for i = 0..clause_count - 1 do {{ int k = clause_len(i) ; int weight = 1 << (8 - k) ; for j = 0..k - 1 do {{ int slot = off + clause_lit(i,j) ; set scratch[slot] = scratch[slot] + weight }} }} ; {DIGEST}"),
        Binary => "int off = num_vars ; int edges = 0 ; for i = 0..clause_count - 1 do { if clause_len(i) == 2 then { int x = clause_lit(i,0) ; int y = clause_lit(i,1) ; int edges = edges + 1 ; set table.next[edges] = scratch[off - x] ; set table.dst[edges] = y ; set scratch[off - x] = edges ; int edges = edges + 1 ; set table.next[edges] = scratch[off - y] ; set table.dst[edges] = x ; set scratch[off - y] = edges } } ; int digest = 0 ; for v = 0..scratch_len - 1 do { int digest = digest + (v + 1) * scratch[v] } ; for e = 1..edges do { int digest = digest + e * table.dst[e] + table.next[e] } ; set search.answer = digest".into(),
    }
}

// Native kernels count their own loops, arithmetic, loads and stores.
// No Pilot expression evaluation, profile rows, or target ratios feed these counts.
fn reference(task: Task, f: &Formula) -> (i64, Work) {
    let mut w = Work::default();
    let (mut a, mut next, mut dst) = (vec![], vec![], vec![]);
    let mut answer = 0;
    let mut edges = 0;
    for i in 0..f.num_clauses() {
        w.word_ops += 1; // clause loop
        let k = MeteredFormula::new(f, &mut w).clause_len(i);
        match task {
            Histogram => {
                let count = get(&a, k, &mut w);
                w.word_ops += 1;
                put(&mut a, k, count + 1, &mut w);
            }
            Binary => {
                w.word_ops += 1;
                if k != 2 {
                    continue;
                }
                let mut view = MeteredFormula::new(f, &mut w);
                let mut row = view.scan_clause(i);
                let x = lit_to_dimacs(row.read(0)) as i64;
                let y = lit_to_dimacs(row.read(1)) as i64;
                for (src, target) in [(x, y), (y, x)] {
                    let head = (f.num_vars as i64 - src) as usize;
                    edges += 1;
                    w.word_ops += 2; // offset and increment
                    let prior = get(&a, head, &mut w);
                    put(&mut next, edges, prior, &mut w);
                    put(&mut dst, edges, target, &mut w);
                    put(&mut a, head, edges as i64, &mut w);
                }
            }
            _ => {
                let mut sat = false;
                let weight = if matches!(task, Jw) {
                    w.word_ops += 2;
                    1i64 << (8 - k)
                } else {
                    1
                };
                w.clause_scans += 1;
                for &l in f.raw_clause(i) {
                    w.literal_reads += 1;
                    w.word_ops += 1; // literal loop
                    let x = lit_to_dimacs(l) as i64;
                    match task {
                        Model => {
                            w.word_ops += 1;
                            sat |= x < 0;
                        }
                        Pure => {
                            let v = x.unsigned_abs() as usize;
                            w.word_ops += 3; // abs, sign test, OR
                            let mask = get(&a, v, &mut w) | if x > 0 { 1 } else { 2 };
                            put(&mut a, v, mask, &mut w);
                        }
                        Degree | Rank | Jw => {
                            let slot = if matches!(task, Jw) {
                                (f.num_vars as i64 + x) as usize
                            } else {
                                x.unsigned_abs() as usize
                            };
                            w.word_ops += 2; // index and increment
                            let score = get(&a, slot, &mut w) + weight;
                            put(&mut a, slot, score, &mut w);
                        }
                        _ => unreachable!(),
                    }
                }
                if matches!(task, Model) {
                    w.word_ops += 1;
                    answer += i64::from(!sat);
                }
            }
        }
    }
    match task {
        Rank => {
            answer = 1;
            for v in 2..=f.num_vars {
                w.word_ops += 2;
                if get(&a, v, &mut w) > get(&a, answer as usize, &mut w) {
                    answer = v as i64;
                }
            }
        }
        Pure => {
            for v in 1..=f.num_vars {
                w.word_ops += 2;
                let mask = get(&a, v, &mut w);
                if mask != 1 {
                    w.word_ops += 1;
                }
                if mask == 1 || mask == 2 {
                    w.word_ops += 1;
                    answer += v as i64;
                }
            }
        }
        Model => {}
        _ => {
            for (v, x) in a.iter().enumerate() {
                w.word_ops += 5;
                answer += (v as i64 + 1) * x;
            }
            for e in 1..=edges {
                w.word_ops += 6;
                answer += e as i64 * dst[e] + next[e];
            }
        }
    }
    (answer, w)
}

#[test]
fn native_equivalence() {
    for (n, m) in [(17, 64), (97, 512), (467, 2000)] {
        let f = fixture(n, m);
        for task in [Histogram, Degree, Pure, Model, Jw, Binary, Rank] {
            let (expected, w) = reference(task, &f);
            let row = run(
                &f,
                &format!("macro routine = {}\neval-seq routine", policy(task)),
            );
            assert_eq!(number(&row, "answer"), expected, "{task:?}");
            let pilot = number(&row, "total_cost") as u64;
            let raw = row.split_once(r#""total_work":{"#).unwrap().1;
            assert_eq!(number(raw, "cl_s") as u64, w.clause_scans, "{task:?}");
            assert_eq!(number(raw, "cl_j"), 0, "{task:?}");
            assert_eq!(number(raw, "lit_r") as u64, w.literal_reads, "{task:?}");
            assert_eq!(number(raw, "lit_w"), 0);
            let ratio = pilot as f64 / w.mem_cost() as f64;
            assert!((0.8..=1.25).contains(&ratio), "{task:?} {m} ratio {ratio}");
            println!(
                "{m} {task:?} Rust={} Pilot={pilot} ratio={:.3}",
                w.mem_cost(),
                pilot as f64 / w.mem_cost() as f64
            );
        }
    }
}

#[test]
fn fixpoint_equivalence() {
    for input in [
        "p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n",
        "p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n",
        "p cnf 4 3\n1 0\n-1 2 0\n-2 3 0\n",
    ] {
        let f = Formula::parse_dimacs(input).unwrap();
        let native = run(&f, "eval-seq pass t0");
        let pilot = run(
            &f,
            "macro round = fixpoint compact ; scc\neval-seq normalize fixpoint round",
        );
        for key in ["verdict", "total_work"] {
            let value = |s: &String| {
                s.split_once(&format!("\"{key}\":"))
                    .unwrap()
                    .1
                    .split(if key == "verdict" { ',' } else { '}' })
                    .next()
                    .unwrap()
                    .to_owned()
            };
            assert_eq!(value(&native), value(&pilot));
        }
        assert_eq!(number(&native, "total_cost"), number(&pilot, "total_cost"));
        println!(
            "Fixpoint Rust={} Pilot={} ratio=1.000",
            number(&native, "total_cost"),
            number(&pilot, "total_cost")
        );
    }
}

#[test]
fn scalar_moves_and_locality() {
    let f = fixture(17, 64);
    let short = run(&f, "eval-seq int x = 2 + 3 ; set search.answer = x");
    let long=run(&f,"macro calculate = int temporary = (2 + 3) ; int renamed = temporary ; set search.answer = renamed\neval-seq calculate");
    assert_eq!(number(&short, "total_cost"), number(&long, "total_cost"));
    assert!(number(&long, "compute_fuel_used") > number(&short, "compute_fuel_used"));
    for (body, scans, jumps, reads) in [
        ("clause_len(i)", 0, 0, 0),
        ("clause_lit(i,0) + clause_lit(i,1)", 64, 0, 128),
        ("clause_lit(i,1)", 0, 64, 64),
        ("clause_lit(63 - i,0)", 0, 64, 64),
    ] {
        let row = run(
            &f,
            &format!("eval-seq for i = 0..63 do {{ int x = {body} }}"),
        );
        let raw = row.split_once(r#""total_work":{"#).unwrap().1;
        assert_eq!(
            (
                number(raw, "cl_s"),
                number(raw, "cl_j"),
                number(raw, "lit_r")
            ),
            (scans, jumps, reads)
        );
    }
}
