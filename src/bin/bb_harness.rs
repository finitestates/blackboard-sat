use std::io::{self, BufRead, Write};

use blackboard_sat::blackboard::GlobalBlackboard;
use blackboard_sat::lit::{lit_from_dimacs, lit_is_neg, lit_pos, lit_var, Lit, XorCut};

fn eval_lit_mask(mask: u64, lit: Lit) -> bool {
    let v = lit_var(lit) - 1;
    let b = ((mask >> v) & 1) != 0;
    if lit_is_neg(lit) {
        !b
    } else {
        b
    }
}

fn eval_xor_mask(mask: u64, xc: &XorCut) -> bool {
    let mut acc = false;
    for i in 0..(xc.k as usize) {
        let v = (xc.vars[i] as usize) - 1;
        acc ^= ((mask >> v) & 1) != 0;
    }
    acc == (xc.rhs != 0)
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    let mut nvars: usize = 6;
    let mut bb = GlobalBlackboard::new(nvars);

    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => break,
        };
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.is_empty() {
            continue;
        }
        match toks[0] {
            "RESET" => {
                nvars = toks[1].parse::<usize>().unwrap();
                bb = GlobalBlackboard::new(nvars);
            }
            "UNIT" => {
                let a = lit_from_dimacs(toks[1].parse::<i32>().unwrap());
                let _ = bb.publish_unit(a);
            }
            "EQUIV" => {
                let a = lit_from_dimacs(toks[1].parse::<i32>().unwrap());
                let b = lit_from_dimacs(toks[2].parse::<i32>().unwrap());
                let _ = bb.publish_equiv(a, b);
            }
            "BIN" => {
                let a = lit_from_dimacs(toks[1].parse::<i32>().unwrap());
                let b = lit_from_dimacs(toks[2].parse::<i32>().unwrap());
                let _ = bb.publish_bin(a, b);
            }
            "XOR" => {
                let mut rhs = (toks[1].parse::<i32>().unwrap() != 0) as u8;
                let mut vars = [0u32; 8];
                let mut k = 0usize;
                for &tok in &toks[2..] {
                    let s = tok.parse::<i32>().unwrap();
                    if s < 0 {
                        rhs ^= 1;
                    }
                    if k < 8 {
                        vars[k] = s.unsigned_abs();
                        k += 1;
                    }
                }
                let cut = XorCut::canonical(vars, k, rhs);
                let _ = bb.publish_xor(cut);
            }
            "DUMP" => {
                let unsat = bb.is_unsat();
                let mut units = Vec::new();
                let mut bins = Vec::new();
                let mut equivs = Vec::new();
                let mut xors = Vec::new();
                let (mut cu, mut cb, mut ce, mut cx) = (0, 0, 0, 0);
                bb.read_units_since(&mut cu, &mut units);
                bb.read_bins_since(&mut cb, &mut bins);
                bb.read_equivs_since(&mut ce, &mut equivs);
                bb.read_xors_since(&mut cx, &mut xors);

                let total: u64 = 1u64 << nvars;
                let mut mask_out: u64 = 0;
                if !unsat {
                    for m in 0..total {
                        let ok_u = (1..=nvars).all(|v| {
                            let ev = bb.eval_lit(lit_pos(v));
                            ev == 0 || (ev > 0) == eval_lit_mask(m, lit_pos(v))
                        });
                        let ok_e = ok_u
                            && equivs
                                .iter()
                                .all(|&(a, b)| eval_lit_mask(m, a) == eval_lit_mask(m, b));
                        let ok_b = ok_e
                            && bins
                                .iter()
                                .all(|&(a, b)| eval_lit_mask(m, a) || eval_lit_mask(m, b));
                        let ok_x = ok_b && xors.iter().all(|xc| eval_xor_mask(m, xc));
                        if ok_x {
                            mask_out |= 1u64 << m;
                        }
                    }
                }
                writeln!(
                    out,
                    "{} {:x} {} {} {} {}",
                    if unsat { 1 } else { 0 },
                    mask_out,
                    units.len(),
                    equivs.len(),
                    bins.len(),
                    xors.len()
                )
                .unwrap();
                out.flush().unwrap();
            }
            _ => {}
        }
    }
}
