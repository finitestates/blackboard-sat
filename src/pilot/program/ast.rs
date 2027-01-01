//! Compiled top-level AST for Pilot policy sequences and macros.
//!
//! Parsing into `Stmt` eagerly validates control-flow structure, conditions,
//! loop bounds, binding names, and `split ... recurse ... [after HOOK]` syntax
//! across all arms (including untaken `if`/`else`/`try` branches) before execution.
use super::*;

#[derive(Clone, Debug)]
pub(super) enum IfCond {
    Compiled(CondExpr),
    Interpolated(String),
}

#[derive(Clone, Debug)]
pub(super) struct SplitSpec {
    pub expr_operand: Option<control::ExprAst>,
    pub op: String,
    pub usage: &'static str,
    pub first_arg: String,
    pub raw_args_pre: String,
    pub pos: usize,
    pub order_token: Option<String>,
    pub target: String,
    pub after: Option<String>,
}

#[derive(Clone, Debug)]
pub(super) enum ModelSource {
    Scratch,
    Table(String),
}

#[derive(Clone, Debug)]
pub(super) enum ForBounds {
    Active,
    Range(control::ExprAst, control::ExprAst),
}
#[derive(Clone, Debug)]
pub(super) enum Count {
    Compiled(control::ExprAst),
    Interpolated(String),
}
#[derive(Clone, Debug)]
pub(super) enum Stmt {
    Extra(String, String),
    Interpolated(String),
    ParamCall(String),
    Set {
        args: String,
        rhs: control::ExprAst,
    },
    ClearScratch,
    Int {
        name: String,
        expr: control::ExprAst,
    },
    For {
        name: String,
        bounds: ForBounds,
        body: usize,
    },
    SymChain {
        args: String,
    },
    Solve {
        leaf: bool,
    },
    Solve2Sat,
    SolveHorn,
    Probe(usize, Option<u64>),
    TryModel {
        source: ModelSource,
        range: String,
    },
    Restart,
    Split(SplitSpec),
    Repeat {
        count: Count,
        body: usize,
    },
    Loop(usize),
    Let {
        name: String,
        expr: String,
    },
    Try {
        primary: usize,
        fallback: usize,
    },
    Noop,
    Break,
    Continue,
    Return,
    While {
        cond: CondExpr,
        body: usize,
    },
    If {
        cond: IfCond,
        yes: usize,
        no: Option<usize>,
    },
    Block(usize),
    CallOrPrimitive {
        raw: String,
        op: String,
        args: String,
    },
}

pub(super) fn is_valid_let_name(name: &str) -> bool {
    if matches!(name, "remaining_live_slots" | "used_live_slots") {
        return false;
    }
    if name == "_" {
        return true;
    }
    name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !matches!(
            name,
            "repeat"
                | "if"
                | "else"
                | "then"
                | "has"
                | "active"
                | "and"
                | "or"
                | "not"
                | "while"
                | "do"
                | "noop"
                | "break"
                | "continue"
                | "return"
                | "loop"
                | "int"
                | "is_node"
                | "is_probe"
                | "is_hook"
                | "let"
                | "try"
                | "set"
                | "get"
                | "after"
                | "recurse"
        )
}

fn compile_expr(source: &str, locals: &BTreeSet<String>) -> Result<control::ExprAst, String> {
    let expr = control::parse_expr(source)?;
    control::validate_ast(&expr, locals, &mut |_| true)?;
    Ok(expr)
}

fn split_top_level_words(s: &str) -> Result<Vec<&str>, String> {
    let mut words = Vec::new();
    let mut stack = Vec::new();
    let mut start = 0;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => stack.push(')'),
            '[' => stack.push(']'),
            '{' => stack.push('}'),
            ')' | ']' | '}' => {
                if stack.pop() != Some(ch) {
                    return Err(format!("Unmatched '{ch}'"));
                }
            }
            _ if stack.is_empty() && ch.is_ascii_whitespace() => {
                if start < i {
                    words.push(&s[start..i])
                }
                start = i + 1
            }
            _ => {}
        }
    }
    if let Some(close) = stack.pop() {
        return Err(format!("Expected '{close}'"));
    }
    if start < s.len() {
        words.push(&s[start..])
    }
    Ok(words)
}
fn split_seq_top_level(text: &str) -> Result<Vec<&str>, String> {
    let mut out = Vec::new();
    let mut brace = 0usize;
    let mut start = 0;
    for (i, ch) in text.char_indices() {
        match ch {
            '{' => brace += 1,
            '}' => {
                if brace == 0 {
                    return Err("Unmatched '}'".into());
                }
                brace -= 1;
            }
            ';' if brace == 0 => {
                let piece = text[start..i].trim();
                if !piece.is_empty() {
                    out.push(piece);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    if brace != 0 {
        return Err("Unclosed '{'".into());
    }
    let tail = text[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    Ok(out)
}

fn strip_outer_braces(s: &str) -> Result<Option<&str>, String> {
    let s = s.trim();
    if !(s.starts_with('{') && s.ends_with('}')) {
        return Ok(None);
    }
    let mut brace = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '{' => brace += 1,
            '}' => {
                if brace == 0 {
                    return Err("Unmatched '}'".into());
                }
                brace -= 1;
                if brace == 0 && i + 1 < s.len() {
                    return Ok(None);
                }
            }
            _ => {}
        }
    }
    if brace != 0 {
        return Err("Unclosed '{'".into());
    }
    Ok(Some(s[1..s.len() - 1].trim()))
}

fn find_top_level_word(s: &str, kw: &str) -> Result<Option<(usize, usize)>, String> {
    let bytes = s.as_bytes();
    let mut brace = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => {
                brace += 1;
                i += 1;
            }
            b'}' => {
                if brace == 0 {
                    return Err("Unmatched '}'".into());
                }
                brace -= 1;
                i += 1;
            }
            b if b.is_ascii_whitespace() => i += 1,
            _ => {
                let start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && bytes[i] != b'{'
                    && bytes[i] != b'}'
                {
                    i += 1;
                }
                if brace == 0 && &s[start..i] == kw {
                    return Ok(Some((start, i)));
                }
            }
        }
    }
    if brace != 0 {
        return Err("Unclosed '{'".into());
    }
    Ok(None)
}

fn split_after(s: &str) -> Result<(&str, Option<String>), String> {
    if let Some((start, end)) = find_top_level_word(s, "after")? {
        let hook = s[end..].trim();
        if hook.is_empty() {
            return Err("Expected hook after 'after'".into());
        }
        Ok((s[..start].trim(), Some(hook.to_owned())))
    } else {
        Ok((s, None))
    }
}

fn has_top_level_word(s: &str, kws: &[&str]) -> Result<bool, String> {
    for &kw in kws {
        if find_top_level_word(s, kw)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) type Code = Arc<Vec<Vec<Stmt>>>;

struct Pending<'a> {
    input: &'a str,
    locals: Arc<BTreeSet<String>>,
    prefix: Option<Stmt>,
}

pub(super) fn parse_seq_with_locals<'a>(
    text: &'a str,
    initial: &BTreeSet<String>,
) -> Result<Vec<Vec<Stmt>>, String> {
    parse_sequence(text, initial, false)
}
pub(super) fn parse_sequence(
    text: &str,
    initial: &BTreeSet<String>,
    reversible: bool,
) -> Result<Vec<Vec<Stmt>>, String> {
    if text.len() > 1_048_576 {
        return Err(format!(
            "Statement source requested {} bytes, available 1048576",
            text.len()
        ));
    }
    if !reversible
        && text
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .any(|s| {
                matches!(
                    s,
                    "free_der_slots"
                        | "free_der_lits"
                        | "free_ext"
                        | "used_der_slots"
                        | "probe.peak_slots"
                        | "probe.dslots"
                        | "last_probe_peak_slots"
                        | "last_probe_dslots"
                )
            })
    {
        return Err("Reversible-only space register".into());
    }
    // Charge each materialized scope snapshot before cloning its keys.
    let mut copies = 0usize;
    charge_locals(&mut copies, initial)?;
    let mut pending = vec![Pending {
        input: text,
        locals: Arc::new(initial.clone()),
        prefix: None,
    }];
    let mut blocks = Vec::new();
    let mut scanned = 0usize;
    while blocks.len() < pending.len() {
        let i = blocks.len();
        let Pending {
            input,
            mut locals,
            prefix,
        } = std::mem::replace(
            &mut pending[i],
            Pending {
                input: "",
                locals: Arc::default(),
                prefix: None,
            },
        );
        scanned = scanned.saturating_add(input.len());
        if scanned > 268_435_456 {
            return Err(format!(
                "Statement compilation requested {scanned} scan bytes, available 268435456"
            ));
        }
        let mut out = Vec::new();
        out.extend(prefix);
        for step in split_seq_top_level(input)? {
            out.try_reserve(1)
                .map_err(|_| "Statement allocation failed")?;
            out.push(parse_step(
                step,
                &mut pending,
                &mut locals,
                &mut copies,
                reversible,
            )?)
        }
        if out.is_empty() {
            return Err("Expected at least one sequence step".into());
        }
        blocks
            .try_reserve(1)
            .map_err(|_| "Block allocation failed")?;
        blocks.push(out);
    }
    Ok(blocks)
}

fn parse_seq_depth<'a>(
    input: &'a str,
    pending: &mut Vec<Pending<'a>>,
    locals: &mut Arc<BTreeSet<String>>,
) -> Result<usize, String> {
    let id = pending.len();
    pending
        .try_reserve(1)
        .map_err(|_| "Block allocation failed")?;
    pending.push(Pending {
        input,
        locals: std::mem::take(locals),
        prefix: None,
    });
    Ok(id)
}

/// Record the first operator at each precedence while checking delimiter pairs.
/// A selector's colon and a cube separator are ordinary operand characters.
#[derive(Default)]
struct Operators {
    question: Option<usize>,
    colon: Option<usize>,
    fallback: Option<usize>,
    pipe: Option<usize>,
}

fn operators(s: &str) -> Result<Operators, String> {
    let mut ops = Operators::default();
    let mut stack = Vec::new();
    let mut pending = 0;
    for (i, ch) in s.char_indices() {
        let before = &s[..i];
        let after = &s[i + ch.len_utf8()..];
        match ch {
            '(' => stack.push(')'),
            '[' => stack.push(']'),
            '{' => stack.push('}'),
            ')' | ']' | '}' => {
                if stack.pop() != Some(ch) {
                    return Err(format!("Unmatched '{ch}'"));
                }
            }
            _ if !stack.is_empty() => {}
            '|' if !before.ends_with('|') => {
                if after.starts_with('|') && !after.starts_with("||") {
                    ops.fallback.get_or_insert(i);
                } else if after.starts_with('>') {
                    ops.pipe.get_or_insert(i);
                }
            }
            '?' | ':'
                if (before.is_empty()
                    || before.ends_with(char::is_whitespace)
                    || before.ends_with([')', '}']))
                    && (after.is_empty()
                        || after.starts_with(char::is_whitespace)
                        || after.starts_with(['(', '{'])) =>
            {
                if ch == '?' {
                    ops.question.get_or_insert(i);
                    pending += 1;
                } else if pending > 0 {
                    pending -= 1;
                    if pending == 0 {
                        ops.colon.get_or_insert(i);
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(close) = stack.pop() {
        return Err(format!("Unclosed delimiter, expected '{close}'"));
    }
    if pending != 0 {
        return Err("Expected ':' to match '?' in ternary conditional".into());
    }
    Ok(ops)
}

fn condition(src: &str, locals: &BTreeSet<String>) -> Result<IfCond, String> {
    if src.contains('{') {
        Ok(IfCond::Interpolated(src.to_owned()))
    } else {
        Ok(IfCond::Compiled(parse_cond_expr_with_locals(
            &src.split_whitespace().collect::<Vec<_>>(),
            locals,
        )?))
    }
}

fn charge_locals(used: &mut usize, names: &BTreeSet<String>) -> Result<(), String> {
    for name in names {
        *used = used.saturating_add(64 + name.len());
        if *used > 16_777_216 {
            return Err(format!(
                "Compilation scope storage requested {used} bytes, available 16777216"
            ));
        }
    }
    Ok(())
}

fn parse_step<'a>(
    step: &'a str,
    pending: &mut Vec<Pending<'a>>,
    locals: &mut Arc<BTreeSet<String>>,
    copies: &mut usize,
    reversible: bool,
) -> Result<Stmt, String> {
    let step = step.trim();
    if step.is_empty() {
        return Err("Expected at least one sequence step".into());
    }
    if let Some(inner) = strip_outer_braces(step)? {
        if inner.is_empty() {
            return Err("Expected at least one step inside '{ ... }'".into());
        }
        let mut block_locals = locals.clone();
        return Ok(Stmt::Block(parse_seq_depth(
            inner,
            pending,
            &mut block_locals,
        )?));
    }
    let head = step.split_whitespace().next().unwrap();
    if !matches!(
        head.to_ascii_lowercase().as_str(),
        "if" | "while" | "for" | "repeat" | "loop" | "try" | "int" | "set" | "let"
    ) {
        let ops = operators(step)?;
        let mut arm = |s: &'a str| parse_seq_depth(s, pending, &mut locals.clone());
        if let (Some(q), Some(c)) = (
            ops.question.filter(|_| !head.eq_ignore_ascii_case("split")),
            ops.colon,
        ) {
            let (cond, yes, no) = (
                step[..q].trim(),
                step[q + 1..c].trim(),
                step[c + 1..].trim(),
            );
            if cond.is_empty() || yes.is_empty() || no.is_empty() {
                return Err("Expected non-empty condition and arms around '?' and ':'".into());
            }
            return Ok(Stmt::If {
                cond: condition(cond, locals)?,
                yes: arm(yes)?,
                no: Some(arm(no)?),
            });
        }
        if let Some(i) = ops.fallback {
            let (lhs, rhs) = (step[..i].trim(), step[i + 2..].trim());
            if lhs.is_empty() || rhs.is_empty() {
                return Err("Expected non-empty arms around '||'".into());
            }
            return Ok(Stmt::Try {
                primary: arm(lhs)?,
                fallback: arm(rhs)?,
            });
        }
        if let Some(i) = ops.pipe {
            let (lhs, rhs) = (step[..i].trim(), step[i + 2..].trim());
            if lhs.is_empty() || rhs.is_empty() {
                return Err("Expected non-empty arms around '|>'".into());
            }
            let prefix = Stmt::Let {
                name: "_".into(),
                expr: lhs.into(),
            };
            let body = arm(rhs)?;
            pending[body].prefix = Some(prefix);
            return Ok(Stmt::Block(body));
        }
    }
    // Defer parsing of steps that require runtime `{expr}` interpolation before dispatch.
    if step.contains('{')
        && !matches!(
            head,
            "for" | "if" | "try" | "while" | "repeat" | "probe" | "loop"
        )
    {
        // Check scoring syntax even in untaken split arms. Values remain node-local.
        if head == "split" {
            for field in step.split('{').skip(1) {
                let (expr, _) = field.split_once('}').ok_or("Missing '}' in target")?;
                control::validate_expr(expr, locals, &mut |_| true)?;
            }
        }
        return Ok(Stmt::Interpolated(step.to_owned()));
    }
    if let Some((head_name, rest)) = step.split_once('(') {
        if let Some(inner) = rest.strip_suffix(')') {
            if !head_name.is_empty()
                && !head_name.contains(char::is_whitespace)
                && head_name.starts_with(|c: char| c.is_ascii_alphabetic())
                && head_name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
                && !inner.contains(['(', ')'])
            {
                return Ok(Stmt::ParamCall(step.to_owned()));
            }
        }
    }
    let (raw_op, args) = step.split_once(char::is_whitespace).unwrap_or((step, ""));
    let args = args.trim();
    let op = raw_op.to_ascii_lowercase();
    match op.as_str() {
        "set" => {
            let (target, rhs) = args
                .split_once('=')
                .ok_or("Expected set TARGET = integer")?;
            if matches!(target.trim(), "remaining_live_slots" | "used_live_slots") {
                return Err("Read-only status register".into());
            }
            let rhs = compile_expr(rhs, locals)?;
            Ok(Stmt::Set {
                rhs,
                args: args.to_owned(),
            })
        }
        "candidate-init" | "candidate-flip" | "candidate-verify" | "decay" => {
            Ok(Stmt::Extra(op, args.to_string()))
        }
        "clear" => {
            if args != "scratch" {
                return Err("Expected clear scratch".into());
            }
            Ok(Stmt::ClearScratch)
        }
        "sym-chain" => Ok(Stmt::SymChain {
            args: args.to_owned(),
        }),
        "int" => {
            let (name, expr) = args.split_once('=').ok_or("Expected NAME = expression")?;
            let name = name.trim();
            if !control::identifier(name) || !is_valid_let_name(name) {
                return Err("Invalid integer name".into());
            }
            let expr = compile_expr(expr, locals)?;
            if Arc::strong_count(locals) > 1 {
                charge_locals(copies, locals)?;
            }
            Arc::make_mut(locals).insert(name.to_owned());
            Ok(Stmt::Int {
                name: name.to_owned(),
                expr,
            })
        }
        "for" => {
            let (name, expr) = args.split_once('=').ok_or("Expected NAME = expression")?;
            let name = name.trim();
            if !control::identifier(name) || !is_valid_let_name(name) {
                return Err("Invalid integer name".into());
            }
            let (do_start, do_end) =
                find_top_level_word(expr, "do")?.ok_or("Expected for NAME = LOW..HIGH do STEP")?;
            let range = expr[..do_start].trim();
            let body_src = expr[do_end..].trim();
            let (lo, hi) = if range == "active" {
                ("", "")
            } else {
                range
                    .split_once("..")
                    .filter(|(a, b)| !a.trim().is_empty() && !b.trim().is_empty())
                    .ok_or("Expected LOW..HIGH")?
            };
            charge_locals(copies, locals)?;
            let mut body_locals = locals.clone();
            Arc::make_mut(&mut body_locals).insert(name.to_owned());
            let body = parse_seq_depth(body_src, pending, &mut body_locals)?;
            Ok(Stmt::For {
                name: name.to_owned(),
                bounds: if lo.is_empty() {
                    ForBounds::Active
                } else {
                    ForBounds::Range(compile_expr(lo, locals)?, compile_expr(hi, locals)?)
                },
                body,
            })
        }
        "solve" | "solve-leaf" => {
            if !args.is_empty() {
                return Err(format!("{op} takes no arguments"));
            }
            Ok(Stmt::Solve {
                leaf: op == "solve-leaf",
            })
        }
        "solve-2sat" => {
            if !args.is_empty() {
                return Err("solve-2sat takes no arguments".into());
            }
            Ok(Stmt::Solve2Sat)
        }
        "solve-horn" => {
            if !args.is_empty() {
                return Err("solve-horn takes no arguments".into());
            }
            Ok(Stmt::SolveHorn)
        }
        "probe" => {
            if args.is_empty() {
                return Err("Expected probe { STEPS }".into());
            }
            let (budget, body_src) = match args.strip_prefix("budget=") {
                Some(rest) if reversible => {
                    let (k, _) = rest
                        .split_once('{')
                        .ok_or("Expected probe budget=K { STEPS }")?;
                    (
                        Some(k.trim().parse().map_err(|_| "Invalid probe budget")?),
                        strip_outer_braces(&rest[k.len()..])?.ok_or("Expected probe block")?,
                    )
                }
                _ => (None, strip_outer_braces(args)?.unwrap_or(args)),
            };
            if body_src.is_empty() {
                return Err("Expected at least one step inside probe { ... }".into());
            }
            let mut probe_locals = locals.clone();
            let body = parse_seq_depth(body_src, pending, &mut probe_locals)?;
            Ok(Stmt::Probe(body, budget))
        }
        "try-model" => {
            let (kind, rest) = args
                .split_once(char::is_whitespace)
                .ok_or("Expected try-model scratch LO..HI or try-model table NAME LO..HI")?;
            let rest = rest.trim();
            if kind == "scratch" {
                if !rest.contains("..") {
                    return Err("Expected try-model scratch LO..HI".into());
                }
                Ok(Stmt::TryModel {
                    source: ModelSource::Scratch,
                    range: rest.to_owned(),
                })
            } else if kind == "table" {
                let (tname, range) = rest
                    .split_once(char::is_whitespace)
                    .ok_or("Expected try-model table NAME LO..HI")?;
                memory::table_name(tname)?;
                let range = range.trim();
                if !range.contains("..") {
                    return Err("Expected try-model table NAME LO..HI".into());
                }
                Ok(Stmt::TryModel {
                    source: ModelSource::Table(tname.to_owned()),
                    range: range.to_owned(),
                })
            } else {
                Err("Expected try-model scratch LO..HI or try-model table NAME LO..HI".into())
            }
        }
        "restart" => {
            if !args.is_empty() {
                return Err("restart takes no arguments".into());
            }
            Ok(Stmt::Restart)
        }
        "factor" => {
            let usage = "Expected factor [compact] recurse NAME [after HOOK]";
            let (args, after) = split_after(args)?;
            let parts: Vec<_> = args.split_whitespace().collect();
            let compact = parts.first() == Some(&"compact");
            let target = match &parts[usize::from(compact)..] {
                [] => "rec",
                ["recurse" | "->", name] => name,
                _ => return Err(usage.into()),
            };
            Ok(Stmt::Split(SplitSpec {
                expr_operand: None,
                op,
                usage,
                first_arg: if compact {
                    "compact".into()
                } else {
                    String::new()
                },
                raw_args_pre: String::new(),
                pos: 0,
                order_token: None,
                target: target.to_owned(),
                after,
            }))
        }
        "choicesplit" | "split" | "eqsplit" | "xorsplit" | "clausesplit" | "cubesplit" => {
            let usage = match op.as_str() {
                "split" => "Expected split LITERAL recurse NAME",
                "eqsplit" => "Expected eqsplit V1 V2 recurse NAME",
                "xorsplit" => "Expected xorsplit V1 V2 [V3 ...] recurse NAME",
                "cubesplit" => {
                    "Expected cubesplit (@split:<rule> | CUBE1 | CUBE2 ...) recurse NAME"
                }
                _ => "Expected clausesplit L1 [L2 ...] recurse NAME",
            };
            let (args, after) = split_after(args)?;
            let parts = split_top_level_words(args)?;
            let pos = parts
                .iter()
                .position(|w| matches!(*w, "recurse" | "->"))
                .unwrap_or(parts.len());
            let target = match &parts[pos..] {
                [] => "rec",
                [_, name] if !matches!(*name, "recurse" | "->") => name,
                _ => return Err(usage.into()),
            };
            if pos == 0 {
                return Err(usage.into());
            }
            let raw_args_pre = if op == "choicesplit" {
                parts[0].to_owned()
            } else {
                parts[..pos].join(" ")
            };
            let operand = raw_args_pre.trim();
            let unsigned = operand.strip_prefix('-').unwrap_or(operand);
            let expr_operand = if op == "split"
                && operand.parse::<i32>().is_err()
                && !unsigned.starts_with('@')
                && !is_valid_let_name(unsigned)
            {
                Some(compile_expr(operand, locals)?)
            } else {
                None
            };
            Ok(Stmt::Split(SplitSpec {
                expr_operand,
                op,
                usage,
                first_arg: parts[0].to_owned(),
                raw_args_pre,
                pos,
                order_token: parts[..pos].get(1).map(|s| (*s).to_owned()),
                target: target.to_owned(),
                after,
            }))
        }
        "repeat" => {
            let (start, end) =
                find_top_level_word(args, "do")?.ok_or("Expected repeat EXPRESSION do STEP")?;
            let count = args[..start].trim();
            if count.is_empty() {
                return Err("Expected repeat EXPRESSION do STEP".into());
            }
            let mut body_locals = locals.clone();
            let body = parse_seq_depth(args[end..].trim(), pending, &mut body_locals)?;
            Ok(Stmt::Repeat {
                count: if count.contains('{') {
                    Count::Interpolated(count.into())
                } else {
                    Count::Compiled(compile_expr(count, locals)?)
                },
                body,
            })
        }
        "loop" => {
            let mut body_locals = locals.clone();
            Ok(Stmt::Loop(parse_seq_depth(
                args,
                pending,
                &mut body_locals,
            )?))
        }
        "let" => {
            let (name, expr) = args.split_once('=').ok_or("Expected let NAME = EXPR")?;
            let name = name.trim();
            let expr = expr.trim();
            if !is_valid_let_name(name) {
                return Err(format!("Invalid binding name '{name}'"));
            }
            if expr.is_empty() {
                return Err("Expected expression after '=' in let".into());
            }
            Ok(Stmt::Let {
                name: name.to_owned(),
                expr: expr.to_owned(),
            })
        }
        "try" => {
            let (else_start, else_end) = find_top_level_word(args, "else")?
                .ok_or_else(|| "Expected try STEP else FALLBACK".to_string())?;
            let primary_src = args[..else_start].trim();
            let fallback_src = args[else_end..].trim();
            if primary_src.is_empty() || fallback_src.is_empty() {
                return Err(
                    "Expected non-empty STEP and FALLBACK in try STEP else FALLBACK".into(),
                );
            }
            if strip_outer_braces(primary_src)?.is_none() {
                let first = primary_src.split_whitespace().next().unwrap_or("");
                if matches!(first, "if" | "try")
                    || has_top_level_word(primary_src, &["then", "try"])?
                {
                    return Err(
                        "Wrap nested if/try in { ... } or use named macros for nested conditionals or try blocks"
                            .into(),
                    );
                }
            }
            let mut p_locals = locals.clone();
            let mut f_locals = locals.clone();
            let primary = parse_seq_depth(primary_src, pending, &mut p_locals)?;
            let fallback = parse_seq_depth(fallback_src, pending, &mut f_locals)?;
            Ok(Stmt::Try { primary, fallback })
        }
        "noop" => {
            if !args.is_empty() {
                return Err("Expected noop with no arguments".into());
            }
            Ok(Stmt::Noop)
        }
        "break" => {
            if !args.is_empty() {
                return Err("Expected break with no arguments".into());
            }
            Ok(Stmt::Break)
        }
        "continue" | "return" => {
            if !args.is_empty() {
                return Err(format!("Expected {op} with no arguments"));
            }
            Ok(if op == "continue" {
                Stmt::Continue
            } else {
                Stmt::Return
            })
        }
        "while" => {
            let (do_start, do_end) =
                find_top_level_word(args, "do")?.ok_or("Expected while CONDITION do STEP")?;
            let head = args[..do_start].trim();
            if head.is_empty() {
                return Err("Expected while CONDITION do STEP (numeric caps are removed)".into());
            }
            let cond =
                parse_cond_expr_with_locals(&head.split_whitespace().collect::<Vec<_>>(), locals)?;
            let mut body_locals = locals.clone();
            let body = parse_seq_depth(args[do_end..].trim(), pending, &mut body_locals)?;
            Ok(Stmt::While { cond, body })
        }
        "if" => {
            let (then_start, then_end) = find_top_level_word(args, "then")?
                .ok_or_else(|| "Expected if CONDITION then STEP [else STEP]".to_string())?;
            let cond_src = args[..then_start].trim();
            if cond_src.is_empty() {
                return Err("Expected condition before 'then'".into());
            }
            let cond = condition(cond_src, locals)?;
            let rest = args[then_end..].trim();
            let (yes_src, no_src) = match find_top_level_word(rest, "else")? {
                Some((es, ee)) => (rest[..es].trim(), Some(rest[ee..].trim())),
                None => (rest, None),
            };
            if yes_src.is_empty() || no_src.is_some_and(str::is_empty) {
                return Err("Expected step after 'then' and 'else'".into());
            }
            if strip_outer_braces(yes_src)?.is_none() {
                let first = yes_src.split_whitespace().next().unwrap_or("");
                if matches!(first, "if" | "try") || has_top_level_word(yes_src, &["then", "try"])? {
                    return Err(
                        "Wrap nested if/try in { ... } or use named macros for nested conditionals"
                            .into(),
                    );
                }
            }
            if let Some(no_s) = no_src {
                if strip_outer_braces(no_s)?.is_none() {
                    let first = no_s.split_whitespace().next().unwrap_or("");
                    if !matches!(first, "if" | "try")
                        && has_top_level_word(no_s, &["else", "then", "try"])?
                    {
                        return Err(
                            "Wrap nested if/try in { ... } or use named macros for nested conditionals"
                                .into(),
                        );
                    }
                }
            }
            let mut yes_locals = locals.clone();
            let yes = parse_seq_depth(yes_src, pending, &mut yes_locals)?;
            let no = match no_src {
                Some(a) => {
                    let mut no_locals = locals.clone();
                    Some(parse_seq_depth(a, pending, &mut no_locals)?)
                }
                None => None,
            };
            Ok(Stmt::If { cond, yes, no })
        }
        _ => Ok(Stmt::CallOrPrimitive {
            raw: step.to_owned(),
            op,
            args: args.to_owned(),
        }),
    }
}

impl Stmt {
    pub(super) fn operation(&self) -> &str {
        use Stmt::*;
        match self {
            Extra(op, _) | CallOrPrimitive { op, .. } => op,
            Split(spec) => &spec.op,
            Solve { leaf: true } => "solve-leaf",
            Solve { leaf: false } => "solve",
            Solve2Sat => "solve-2sat",
            SolveHorn => "solve-horn",
            Probe(..) => "probe",
            If { .. } => "if",
            Try { .. } => "try",
            Noop => "noop",
            Let { .. } => "let",
            Int { .. } => "int",
            Set { .. } => "set",
            Repeat { .. } => "repeat",
            While { .. } => "while",
            Loop(_) => "loop",
            For { .. } => "for",
            Block(_) => "block",
            Restart => "restart",
            ClearScratch => "clear",
            TryModel { .. } => "try-model",
            SymChain { .. } => "sym-chain",
            Break => "break",
            Continue => "continue",
            Return => "return",
            ParamCall(s) => s.split('(').next().unwrap_or(""),
            Interpolated(s) => s.split_whitespace().next().unwrap_or(""),
        }
    }
}
