//! Entry point for return hooks, executed by the shared Pilot interpreter.
use super::*;

pub(in crate::pilot) fn run_hook(
    mem: &mut memory::Memory,
    macros: &Macros,
    call: &str,
    work: &mut Work,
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
    let config = PilotConfig::default();
    let prior = History::default();
    let ctx = Context {
        frame: &frame,
        config: &config,
        macros,
        compiled: Default::default(),
        limit: None,
        prior: prior.clone(),
    };
    let mut prog = Program::new_state(&frame, &config, call, None, &prior);
    prog.mode = ExecMode::Hook;
    prog.fuel = 65_536;
    prog.compute_fuel = 65_536;
    prog.bulk.fuel = 65_536;
    prog.call_stack = vec![name.to_owned()];
    for (formal, value) in formals.iter().zip(args) {
        let value = value.parse::<i64>().map_err(|_| "Invalid stored hook capture")?;
        prog.integers.declare(formal, value)?;
        prog.hook_captures.insert((*formal).to_owned());
    }
    let stmts = ast::parse_seq_with_locals(body, &prog.integers.keys_set())?;
    prog.memory = std::mem::take(mem);
    prog.work = *work;
    let result = prog.execute_stmts(&ctx, &stmts, 0);
    *mem = std::mem::take(&mut prog.memory);
    *work = prog.work;
    result.map_err(String::from)?;
    Ok(prog.hook_writes)
}
