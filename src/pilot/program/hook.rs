//! Entry point for return hooks, executed by the shared Pilot interpreter.
use super::*;

pub(in crate::pilot) fn run_hook(
    mem: &mut memory::Memory,
    macros: &Macros,
    call: &str,
    work: &mut Work,
    config: &PilotConfig,
    retained: usize,
) -> Result<Vec<String>, String> {
    let (name, args, body) = params::hook_call(call, macros)?;
    let formals = params::hook_formals(macros, name)?;
    let frame = PilotFrame {
        formula: Formula {
            num_vars: 0,
            lit_slab: Vec::new(),
            clause_offs: vec![0],
            unit_lits: Vec::new(),
            unsat_on_load: false,
        },
        label: "hook".into(),
        work: Work::default(),
        depth: 0,
        subtree_flags: Default::default(),
        siblings: Siblings::Empty,
        explored_siblings: Vec::new(),
    };
    // The combined cutoff is observed by search after the atomic return.
    let hook_config = PilotConfig {
        hook_fuel: config.hook_fuel,
        live_slots: config.live_slots,
        ..Default::default()
    };
    let config = &hook_config;
    let capture_slots = formals
        .iter()
        .map(|name| 1 + name.len().div_ceil(128))
        .sum::<usize>();
    reserve_slots(
        retained + capture_slots + 2 * mem.slots(),
        config.live_slots,
    )?;
    let prior = History::default();
    let ctx = Context {
        frame: &frame,
        config,
        macros,
        limit: None,
        prior: prior.clone(),
    };
    let mut prog = Program::new_state(&frame, config, call, None, &prior);
    prog.suspended = retained + mem.slots();
    prog.mode = ExecMode::Hook;
    prog.fuel = config.hook_fuel;
    prog.compute_fuel = config.hook_fuel;
    prog.bulk.fuel = config.hook_fuel;
    prog.call_stack = vec![name.to_owned()];
    for (formal, value) in formals.iter().zip(args) {
        let value = value
            .parse::<i64>()
            .map_err(|_| "Invalid stored hook capture")?;
        prog.integers.declare(formal, value)?;
        prog.hook_captures.insert((*formal).to_owned());
    }
    let stmts = macros.compile(name, body, &prog.integers.keys_set())?;
    prog.memory = mem.clone();
    prog.work = *work;
    let result = prog.execute_stmts(&ctx, stmts, 0, 0);
    *work = prog.work;
    result.map_err(String::from)?;
    *mem = prog.memory;
    Ok(prog.hook_writes)
}
