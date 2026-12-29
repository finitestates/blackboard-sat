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
pub(super) enum Stmt {
    Interpolated(String),
    ParamCall(String),
    Set { args: String },
    Int { name: String, expr: String },
    For {
        name: String,
        lo: String,
        hi: String,
        body: Vec<Stmt>,
    },
    SymChain { args: String },
    Solve { leaf: bool },
    Split(SplitSpec),
    Repeat { count: usize, body: Vec<Stmt> },
    Let { name: String, expr: String },
    Try { primary: Vec<Stmt>, fallback: Vec<Stmt> },
    Noop,
    While {
        bound: usize,
        cond: CondExpr,
        body: Vec<Stmt>,
    },
    If {
        cond: IfCond,
        yes: Vec<Stmt>,
        no: Option<Vec<Stmt>>,
    },
    CallOrPrimitive {
        raw: String,
        op: String,
        args: String,
    },
}

fn is_valid_let_name(name: &str) -> bool {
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
                | "let"
                | "try"
                | "set"
                | "get"
                | "after"
                | "recurse"
        )
}

pub(super) fn parse_seq(text: &str) -> Result<Vec<Stmt>, String> {
    parse_seq_depth(text, 0)
}

fn parse_seq_depth(text: &str, depth: usize) -> Result<Vec<Stmt>, String> {
    if depth > 24 {
        return Err("Macro recursion or nesting exceeds 24 levels".into());
    }
    let mut out = Vec::new();
    for step in text.split(';').map(str::trim).filter(|s| !s.is_empty()) {
        out.push(parse_step(step, depth)?);
    }
    if out.is_empty() {
        return Err("Expected at least one sequence step".into());
    }
    Ok(out)
}

pub(super) fn parse_step(step: &str, depth: usize) -> Result<Stmt, String> {
    if depth > 24 {
        return Err("Macro recursion or nesting exceeds 24 levels".into());
    }
    let step = step.trim();
    if step.is_empty() {
        return Err("Expected at least one sequence step".into());
    }
    let head = step.split_whitespace().next().unwrap();
    // Defer parsing of steps that require runtime `{expr}` interpolation before dispatch.
    if step.contains('{') && !matches!(head, "for" | "if" | "try" | "while" | "repeat") {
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
        "set" => Ok(Stmt::Set {
            args: args.to_owned(),
        }),
        "sym-chain" => Ok(Stmt::SymChain {
            args: args.to_owned(),
        }),
        "int" => {
            let (name, expr) = args.split_once('=').ok_or("Expected NAME = expression")?;
            let name = name.trim();
            if !control::identifier(name) {
                return Err("Invalid integer name".into());
            }
            Ok(Stmt::Int {
                name: name.to_owned(),
                expr: expr.to_owned(),
            })
        }
        "for" => {
            let (name, expr) = args.split_once('=').ok_or("Expected NAME = expression")?;
            let name = name.trim();
            if !control::identifier(name) {
                return Err("Invalid integer name".into());
            }
            let (range, body_src) = expr
                .split_once(" do ")
                .ok_or("Expected for NAME = LOW..HIGH do STEP")?;
            let (lo, hi) = range.split_once("..").ok_or("Expected LOW..HIGH")?;
            let body = parse_seq_depth(body_src.trim(), depth + 1)?;
            Ok(Stmt::For {
                name: name.to_owned(),
                lo: lo.to_owned(),
                hi: hi.to_owned(),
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
        "choicesplit" | "split" | "eqsplit" | "xorsplit" | "clausesplit" => {
            let usage = match op.as_str() {
                "split" => "Expected split LITERAL recurse NAME",
                "eqsplit" => "Expected eqsplit V1 V2 recurse NAME",
                "xorsplit" => "Expected xorsplit V1 V2 [V3 ...] recurse NAME",
                _ => "Expected clausesplit L1 [L2 ...] recurse NAME",
            };
            let parts: Vec<_> = args.split_whitespace().collect();
            let recurse_positions: Vec<usize> = parts
                .iter()
                .enumerate()
                .filter_map(|(i, &w)| (w == "recurse").then_some(i))
                .collect();
            if recurse_positions.len() != 1 {
                return Err(usage.into());
            }
            let pos = recurse_positions[0];
            let after = if parts.len() == pos + 4 && parts[pos + 2] == "after" {
                Some(parts[pos + 3].to_owned())
            } else {
                None
            };
            if pos == 0 || (after.is_none() && pos + 2 != parts.len()) {
                return Err(usage.into());
            }
            let raw_args_pre = if op == "choicesplit" {
                parts[0].to_owned()
            } else {
                parts[..pos].join(" ")
            };
            Ok(Stmt::Split(SplitSpec {
                op,
                usage,
                first_arg: parts[0].to_owned(),
                raw_args_pre,
                pos,
                order_token: parts.get(1).map(|s| (*s).to_owned()),
                target: parts[pos + 1].to_owned(),
                after,
            }))
        }
        "repeat" => {
            let (count, body_src) = args
                .split_once(char::is_whitespace)
                .ok_or("Expected repeat COUNT STEP")?;
            let count = count
                .parse::<usize>()
                .ok()
                .filter(|n| (1..=256).contains(n))
                .ok_or("Repeat count must be 1..=256")?;
            let body = parse_seq_depth(body_src, depth + 1)?;
            Ok(Stmt::Repeat { count, body })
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
            let words: Vec<&str> = args.split_whitespace().collect();
            let else_pos = words
                .iter()
                .position(|&w| w == "else")
                .ok_or_else(|| "Expected try STEP else FALLBACK".to_string())?;
            if else_pos == 0 || else_pos + 1 >= words.len() {
                return Err("Expected non-empty STEP and FALLBACK in try STEP else FALLBACK".into());
            }
            if matches!(words[0], "if" | "try")
                || words[..else_pos].contains(&"then")
                || words[..else_pos].contains(&"try")
            {
                return Err("Use named macros for nested conditionals or try blocks".into());
            }
            let primary = parse_seq_depth(&words[..else_pos].join(" "), depth + 1)?;
            let fallback = parse_seq_depth(&words[else_pos + 1..].join(" "), depth + 1)?;
            Ok(Stmt::Try { primary, fallback })
        }
        "noop" => {
            if !args.is_empty() {
                return Err("Expected noop with no arguments".into());
            }
            Ok(Stmt::Noop)
        }
        "while" => {
            let words: Vec<_> = args.split_whitespace().collect();
            let do_pos = words
                .iter()
                .position(|&w| w == "do")
                .ok_or_else(|| "Expected while [N] CONDITION do STEP".to_string())?;
            if do_pos == 0 || do_pos + 1 >= words.len() {
                return Err("Expected while [N] CONDITION do STEP".into());
            }
            let (bound, cond_words) = if let Ok(n) = words[0].parse::<usize>() {
                if !(1..=256).contains(&n) {
                    return Err("while count must be between 1 and 256".into());
                }
                if do_pos < 2 {
                    return Err("Expected condition after while bound".into());
                }
                (n, &words[1..do_pos])
            } else {
                (256usize, &words[..do_pos])
            };
            let cond = parse_cond_expr(cond_words)?;
            let body = parse_seq_depth(&words[do_pos + 1..].join(" "), depth + 1)?;
            Ok(Stmt::While { bound, cond, body })
        }
        "if" => {
            let words: Vec<_> = args.split_whitespace().collect();
            let then_pos = words
                .iter()
                .position(|&w| w == "then")
                .ok_or_else(|| "Expected if CONDITION then STEP [else STEP]".to_string())?;
            if then_pos == 0 {
                return Err("Expected condition before 'then'".into());
            }
            let cond_src = words[..then_pos].join(" ");
            let cond = if cond_src.contains('{') {
                IfCond::Interpolated(cond_src)
            } else {
                IfCond::Compiled(parse_cond_expr(
                    &cond_src.split_whitespace().collect::<Vec<_>>(),
                )?)
            };
            let rest = &words[then_pos + 1..];
            let (yes_w, no_w) = match rest.iter().position(|&w| w == "else") {
                Some(pos) => (&rest[..pos], Some(&rest[pos + 1..])),
                None => (rest, None),
            };
            if yes_w.is_empty() || no_w.is_some_and(|a| a.is_empty()) {
                return Err("Expected step after 'then' and 'else'".into());
            }
            if matches!(yes_w[0], "if" | "try")
                || yes_w.contains(&"then")
                || yes_w.contains(&"try")
                || no_w.is_some_and(|a| {
                    !matches!(a[0], "if" | "try")
                        && (a.contains(&"else") || a.contains(&"then") || a.contains(&"try"))
                })
            {
                return Err("Use named macros for nested conditionals".into());
            }
            let yes = parse_seq_depth(&yes_w.join(" "), depth + 1)?;
            let no = no_w
                .map(|a| parse_seq_depth(&a.join(" "), depth + 1))
                .transpose()?;
            Ok(Stmt::If { cond, yes, no })
        }
        _ => Ok(Stmt::CallOrPrimitive {
            raw: step.to_owned(),
            op,
            args: args.to_owned(),
        }),
    }
}
