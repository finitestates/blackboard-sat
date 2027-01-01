//! Numeric macro bindings and bounded Cartesian parameter sweeps.
use super::program::Macros;
use super::*;

pub fn signature(text: &str) -> Result<(&str, Vec<&str>), String> {
    if let Some((name, args)) = text.split_once('(') {
        let args = args.strip_suffix(')').ok_or("Expected NAME(P,Q)")?;
        let fields: Vec<_> = args.split(',').map(str::trim).collect();
        if fields.is_empty() || fields.iter().any(|x| x.is_empty()) {
            return Err("Empty parameter".into());
        }
        Ok((name, fields))
    } else {
        Ok((text, vec![]))
    }
}
/// Split expressions without splitting function calls or array indices.
pub(super) fn expressions(text: &str) -> Result<Vec<&str>, String> {
    if text.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut stack = Vec::new();
    let mut start = 0;
    let mut out = Vec::new();
    for (i, c) in text.char_indices() {
        match c {
            '(' => stack.push(')'),
            '[' => stack.push(']'),
            ')' | ']' => {
                if stack.pop() != Some(c) {
                    return Err("Unbalanced hook arguments".into());
                }
            }
            ',' if stack.is_empty() => {
                out.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if !stack.is_empty() {
        return Err("Unbalanced hook arguments".into());
    }
    out.push(text[start..].trim());
    if out.iter().any(|s| s.is_empty()) {
        return Err("Empty hook argument".into());
    }
    Ok(out)
}

pub(super) fn hook_call<'a>(
    call: &'a str,
    macros: &'a Macros,
) -> Result<(&'a str, Vec<&'a str>, &'a str), String> {
    let (name, args) = match call.split_once('(') {
        Some((name, rest)) => (
            name.trim(),
            expressions(
                rest.strip_suffix(')')
                    .ok_or("Expected closing ')' in hook")?,
            )?,
        ),
        None => (call.trim(), Vec::new()),
    };
    if !name.starts_with(|c: char| c.is_ascii_alphabetic())
        || !name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        return Err("Invalid hook name".into());
    }
    let (formals, body) = definition(macros, name)?;
    if formals.len() != args.len() {
        return Err(format!("Hook '{name}' expects {} captures", formals.len()));
    }
    validate(&formals)?;
    Ok((name, args, body))
}

pub(super) fn hook_formals<'a>(macros: &'a Macros, name: &str) -> Result<Vec<&'a str>, String> {
    Ok(definition(macros, name)?.0)
}

pub fn validate(fields: &[&str]) -> Result<(), String> {
    if fields.iter().collect::<BTreeSet<_>>().len() != fields.len()
        || fields.iter().any(|s| {
            matches!(
                *s,
                "is_node"
                    | "is_probe"
                    | "is_hook"
                    | "if"
                    | "else"
                    | "then"
                    | "for"
                    | "while"
                    | "repeat"
                    | "loop"
                    | "break"
                    | "continue"
                    | "return"
                    | "probe"
                    | "try"
                    | "int"
                    | "set"
                    | "do"
            ) || !s.starts_with(|c: char| c.is_ascii_alphabetic())
                || !s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    {
        return Err("Use distinct parameter names".into());
    }
    Ok(())
}
fn definition<'a>(macros: &'a Macros, name: &str) -> Result<(Vec<&'a str>, &'a str), String> {
    let (key, body) = macros
        .iter()
        .find(|(key, _)| key.split('(').next() == Some(name))
        .ok_or_else(|| format!("Unknown macro '{name}'"))?;
    Ok((signature(key)?.1, body))
}
fn is_valid_arg(a: &str) -> bool {
    if a.is_empty() || a.len() > 64 {
        return false;
    }
    if a.parse::<f64>().is_ok_and(f64::is_finite) {
        return true;
    }
    let lower = a.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "nan" | "+nan" | "-nan" | "inf" | "+inf" | "-inf" | "infinity" | "+infinity" | "-infinity"
    ) {
        return false;
    }
    let sel = a.strip_prefix('-').unwrap_or(a);
    if let Some(name) = sel.strip_prefix('@') {
        return !name.is_empty()
            && name.as_bytes()[0].is_ascii_alphanumeric()
            && name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-');
    }
    a.starts_with(|c: char| c.is_ascii_alphabetic())
        && a.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}
pub fn bind(macros: &Macros, call: &str) -> Result<String, String> {
    let (name, args) = signature(call)?;
    let (params, body) = definition(macros, name)?;
    if args.len() != params.len() || args.iter().any(|a| !is_valid_arg(a)) {
        return Err(format!(
            "{name} expects {} finite numeric, selector, or identifier arguments",
            params.len()
        ));
    }
    let mut out = String::new();
    for token in body.split_inclusive(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        let word = token.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        let replacement = params
            .iter()
            .position(|x| *x == word)
            .map_or(word, |i| args[i]);
        let suffix = &token[word.len()..];
        let need = replacement.len() + suffix.len();
        if need > 1_048_576 - out.len() {
            return Err(format!(
                "Macro expansion too large: requested {} bytes, available 1048576",
                out.len() + need
            ));
        }
        out.try_reserve(need)
            .map_err(|_| "Macro allocation failed")?;
        out.push_str(replacement);
        out.push_str(suffix);
    }
    Ok(out)
}

pub(super) fn values(spec: &str) -> Result<Vec<String>, String> {
    if let Some((lo, tail)) = spec.split_once("..") {
        let (hi, step) = tail.split_once(':').unwrap_or((tail, "1"));
        let num = |s: &str| {
            s.parse::<i64>()
                .map_err(|_| "Expected integer range LOW..HIGH:STEP")
        };
        let (a, b, k) = (num(lo)?, num(hi)?, num(step)?);
        if k <= 0 || a > b {
            return Err("Expected ascending range and positive step".into());
        }
        let mut v = vec![];
        let mut x = a;
        while x <= b {
            if v.len() == 1024 {
                return Err("Sweep exceeds 1024 trials".into());
            }
            v.push(x.to_string());
            let Some(next) = x.checked_add(k) else { break };
            x = next;
        }
        Ok(v)
    } else {
        let v: Vec<_> = spec.split(',').map(|s| s.trim().to_owned()).collect();
        if v.is_empty() || v.iter().any(|s| !is_valid_arg(s)) {
            return Err("Expected numeric, selector, or identifier values".into());
        }
        Ok(v)
    }
}
pub fn sweep<W: Write>(
    out: &mut PilotOutput<W>,
    frame: &PilotFrame,
    cfg: &PilotConfig,
    macros: &Macros,
    limit: Option<u64>,
    mut rest: &str,
) -> Result<(), String> {
    let mut trial_budget: Option<u64> = None;
    while let Some(flag) = rest.split_whitespace().next() {
        if let Some(val) = flag.strip_prefix("--budget=") {
            if trial_budget.is_some() {
                return Err("Duplicate --budget= option in sweep-param".into());
            }
            let b = val
                .parse::<u64>()
                .ok()
                .filter(|&n| n > 0)
                .ok_or("Expected positive integer in --budget=COST")?;
            trial_budget = Some(b);
            rest = rest.trim_start()[flag.len()..].trim_start();
        } else {
            break;
        }
    }
    let mut local = cfg.clone();
    if let Some(b) = trial_budget {
        local.flight.total = Some(b.min(cfg.flight.total.unwrap_or(u64::MAX)));
    }
    for call in grid(macros, rest.split_whitespace(), &mut Work::default())? {
        let start = Instant::now();
        let res = program::Program::run(frame, &local, macros, &call, limit)
            .and_then(|p| search::Search::evaluate(&p, frame, &local, macros, limit, None, false));
        let run = match res {
            Ok(r) => r,
            Err(e) => {
                emit_error(out, local.json_mode, "sweep-param", &format!("{call}: {e}"));
                continue;
            }
        };
        let s = &run.score;
        let cost = s.cost();
        let total = cost.saturating_add(run.selector_cost);
        if local.json_mode {
            let _ = writeln!(
                out,
                r#"{{"event":"sweep_param","call":"{call}","verdict":"{}","solver_cost":{cost},"selector_cost":{},"total_cost":{total},"native_calls":{},"policy_nodes":{},"selector_ns":{},"wall_ms":{:.3},"policy_profile":{},"by_depth":{},{}}}"#,
                s.verdict(),
                run.selector_cost,
                run.native_calls,
                run.policy_nodes,
                run.selector_ns,
                start.elapsed().as_secs_f64() * 1000.,
                run.profile_json(&local, limit),
                run.telemetry(),
                s.details()
            );
        } else {
            let _ = writeln!(
                out,
                "{call} -> {} solver={cost} selector={} total={total} nodes={}",
                s.verdict(),
                run.selector_cost,
                run.policy_nodes
            );
        }
    }
    Ok(())
}

pub(super) fn grid<'a>(
    macros: &Macros,
    mut args: impl Iterator<Item = &'a str>,
    work: &mut Work,
) -> Result<Vec<String>, String> {
    let name = args
        .next()
        .ok_or("Expected sweep-param NAME P=LOW..HIGH:STEP")?;
    let (params, _) = definition(macros, name)?;
    if params.is_empty() {
        return Err("Expected parameterized macro".into());
    }
    let mut grid = BTreeMap::new();
    for arg in args {
        let (k, s) = arg.split_once('=').ok_or("Expected PARAM=VALUES")?;
        let vals = values(s)?;
        work.tick(vals.len().max(1) as u64);
        if !params.contains(&k) || grid.insert(k, vals).is_some() {
            return Err(format!("Unknown or repeated parameter {k}"));
        }
    }
    let mut calls = vec![vec![]];
    let width = params.len();
    for p in params {
        let vals = grid
            .get(p)
            .ok_or_else(|| format!("Missing parameter {p}"))?;
        if calls.len().saturating_mul(vals.len()) > 1024 {
            return Err("Sweep exceeds 1024 trials".into());
        }
        let slots = calls.len() * vals.len() * width;
        if slots > 524_288 {
            return Err(format!(
                "Sweep storage requested {slots} slots, available 524288"
            ));
        }
        let mut next = vec![];
        for prefix in calls {
            for val in vals {
                let mut c = prefix.clone();
                c.push(val.as_str());
                next.push(c);
            }
        }
        work.tick(next.len() as u64);
        calls = next;
    }
    let mut names = Vec::with_capacity(calls.len());
    let mut bytes = 0usize;
    for args in calls {
        bytes =
            bytes.saturating_add(name.len() + 2 + args.iter().map(|s| s.len() + 1).sum::<usize>());
        if bytes > 8_388_608 {
            return Err(format!(
                "Sweep storage requested {bytes} bytes, available 8388608"
            ));
        }
        let call = format!("{}({})", name, args.join(","));
        names.push(call);
    }
    work.tick(names.len() as u64);
    Ok(names)
}
