//! Exercise the public interpreter with debug conservation checks enabled.
use blackboard_sat::{
    lit::Formula,
    pilot::{reset_slot_peak, run_pilot_io, slot_peak, PilotConfig},
};
use std::io::Cursor;

fn run(source: &str) -> (String, usize) {
    let mut out = vec![];
    reset_slot_peak();
    run_pilot_io(
        Formula::parse_dimacs(include_str!("v46/u.cnf")).unwrap(),
        PilotConfig {
            solo: true,
            json_mode: true,
            ..Default::default()
        },
        Cursor::new(source),
        &mut out,
    );
    (String::from_utf8(out).unwrap(), slot_peak())
}

#[test]
fn tail_macro_and_function_peak_is_independent_of_depth() {
    let mut peak = None;
    for n in [20, 10000] {
        let (log, slots) = run(&format!("set-live-slots 128\nset-fuel 200000 500000\nfn tally(n,a) = n == 0 ? a : tally(n-1,a+1)\nmacro again = {{ set scratch[0] = scratch[0]+1 ; if scratch[0] < {n} then again }}\neval-seq probe {{ again }} ; set search.done = tally(scratch[0],0)\nregisters\n"));
        assert!(log.contains(&format!(r#""done":{n}}}"#)), "{log}");
        assert_eq!(*peak.get_or_insert(slots), slots);
    }
}

#[test]
fn non_tail_exhaustion_has_an_exact_repeatable_boundary() {
    let program = "fn down(n) = n == 0 ? 0 : 1+down(n-1)\neval-seq set search.answer = down(100)\nregisters\n";
    let (ok, peak) = run(program);
    assert!(ok.contains(r#""answer":100"#), "{ok}");
    for limit in [peak - 1, peak - 1, peak] {
        let (log, _) = run(&format!(
            "set-live-slots {limit}\n{program}eval-seq set search.next = 7\nregisters\n"
        ));
        assert_eq!(
            log.contains(&format!(
                "storage requested {peak} slots, available {limit}"
            )),
            limit < peak,
            "{log}"
        );
        assert_eq!(log.contains(r#""answer":100"#), limit == peak, "{log}");
        assert!(log.contains(r#""next":7"#), "{log}");
    }
}

#[test]
fn scoped_tail_call_keeps_then_restores_the_topic() {
    let (log, _) = run("macro readtopic = set search.inside = var(_)\nmacro forward = if 1 == 1 then { let _ = 2 ; readtopic }\neval-seq let _ = 1 ; forward ; set search.outside = var(_)\nregisters\n");
    assert!(log.contains(r#""inside":2,"outside":1"#), "{log}");
}
