use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ReduceKind {
    ArgMax,
    ArgMin,
    Sum,
    Count,
    MaxVal,
    MinVal,
    All,
    Any,
}
#[derive(Clone, Debug)]
pub(super) enum Domain {
    Active,
    Clauses,
    Occ(Id),
    Clause(Id),
    Range(Id, Id),
}
#[derive(Clone, Debug)]
pub(super) enum ReduceBody {
    Single(Id),
    Tuple(Vec<Id>),
}
#[derive(Clone, Debug)]
pub(super) struct Reduction {
    pub kind: ReduceKind,
    pub rank: usize,
    pub domain: Domain,
    pub var: String,
    pub filter: Option<Id>,
    pub body: ReduceBody,
}
pub(super) type Id = usize;

#[derive(Clone, Copy, Debug)]
pub(in crate::pilot) enum BinOp {
    Or,
    Xor,
    And,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Debug)]
pub(in crate::pilot) struct ExprAst(pub(super) Arc<[Node]>);

#[derive(Debug)]
pub(super) enum Node {
    Int(i64),
    Ident(String),
    Neg(Id),
    Not(Id),
    Binary(Id, BinOp, Id),
    Ternary(Id, Id, Id),
    Call {
        name: String,
        args: Vec<Id>,
    },
    Get {
        scope: String,
        index: Option<Id>,
    },
    TableReduce {
        kind: ReduceKind,
        table: String,
        range: Option<(Id, Id)>,
    },
    Reduce(Box<Reduction>),
}
use Node::*;
use ReduceKind::*;

fn arity(name: &str) -> Option<usize> {
    Some(match name {
        "min" | "max" | "binding_lit" | "lit_occ_clause" | "clause_lit" | "path_cube_lit" => 2,
        "clamp" => 3,
        "abs"
        | "isqrt"
        | "hash"
        | "var_pos_deg"
        | "var_neg_deg"
        | "var_bin_deg"
        | "var"
        | "lit"
        | "binding_len"
        | "lit_var"
        | "lit_sign"
        | "var_active"
        | "lit_occ_count"
        | "clause_len"
        | "unit_lit"
        | "table_len"
        | "original_var"
        | "local_var"
        | "path_kind"
        | "path_cube_len"
        | "last_child_cube_lit"
        | "candidate_value"
        | "candidate_break"
        | "candidate_make"
        | "candidate_unsat_clause"
        | "path_lit" => 1,
        _ => return None,
    })
}
fn canonical(name: &str) -> &str {
    match name {
        "pos" => "var_pos_deg",
        "neg" => "var_neg_deg",
        "bdeg" => "var_bin_deg",
        "argmax" | "max_active" => "argmax_active",
        "argmin" | "min_active" => "argmin_active",
        "cnt" => "count",
        _ => name,
    }
}
fn reduction(name: &str) -> Option<ReduceKind> {
    Some(match name {
        "argmax_active" | ">/" => ArgMax,
        "argmin_active" | "</" => ArgMin,
        "sum" | "sum_active" | "+/" => Sum,
        "count" | "#/" => Count,
        ">>/" => MaxVal,
        "<</" => MinVal,
        "&/" | "all" => All,
        "|/" | "any" => Any,
        _ => return None,
    })
}
pub(in crate::pilot::program) fn reduction_name(name: &str) -> bool {
    reduction(canonical(name.split_once('#').map_or(name, |(op, _)| op))).is_some()
}
pub(in crate::pilot::program) fn builtin(name: &str) -> bool {
    let n = canonical(name);
    arity(n).is_some() || reduction(n).is_some() || n == "get" || n.starts_with("recent_scc_")
}
struct Parser<'a> {
    tail: &'a str,
    topics: usize,
}
impl<'a> Parser<'a> {
    fn eat(&mut self, s: &str) -> bool {
        self.tail = self.tail.trim_start();
        if let Some(rest) = self.tail.strip_prefix(s) {
            self.tail = rest;
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> Result<(), String> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("Expected '{s}' in integer expression"))
        }
    }
    fn token(&mut self) -> &'a str {
        self.tail = self.tail.trim_start();
        let n = self
            .tail
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let (word, rest) = self.tail.split_at(n);
        self.tail = rest;
        word
    }
    fn ident(&mut self, topic: bool) -> Result<String, String> {
        let word = self.token();
        if identifier(word) || (topic && word == "_") {
            Ok(word.into())
        } else {
            Err(format!("Expected identifier argument, got '{word}'"))
        }
    }
    fn operator(&mut self, min: u8) -> Option<(u8, BinOp)> {
        use BinOp::*;
        self.tail = self.tail.trim_start();
        if ["||", "|>", "&&"].iter().any(|s| self.tail.starts_with(s)) {
            return None;
        }
        let (s, p, op) = [
            ("<<", 5, Shl),
            (">>", 5, Shr),
            ("==", 1, Eq),
            ("!=", 1, Ne),
            ("<=", 1, Le),
            (">=", 1, Ge),
            ("<", 1, Lt),
            (">", 1, Gt),
            ("|", 2, Or),
            ("^", 3, Xor),
            ("&", 4, And),
            ("+", 6, Add),
            ("-", 6, Sub),
            ("*", 7, Mul),
            ("/", 7, Div),
            ("%", 7, Rem),
        ]
        .into_iter()
        .find(|(s, _, _)| self.tail.starts_with(s))?;
        if p < min {
            return None;
        }
        self.tail = &self.tail[s.len()..];
        Some((p, op))
    }
}

// Every completed subtree ends at the last node. Parents retain indices,
// so cloning, formatting and dropping a program never follow child links.
enum Task<'a> {
    Parse(u8),
    More(u8),
    Unary(bool),
    Combine(Id, BinOp),
    Then(Id),
    Else(Id, Id),
    Need(&'static str),
    Index(String, &'static str),
    Args(&'a str, Vec<Id>),
    DomainArg(Box<Reduction>, bool),
    Low(Box<Reduction>),
    High(Box<Reduction>, Id),
    Body(Box<Reduction>, bool),
    First(Box<Reduction>, bool),
    TableHigh(String, Id),
    SingleKey(Box<Reduction>),
    TupleKey(Box<Reduction>, Vec<Id>),
}
pub(in crate::pilot) fn parse_expr(s: &str) -> Result<ExprAst, String> {
    use Task::*;
    if s.len() > 1_048_576 {
        return Err(format!(
            "Expression source requested {} bytes, available 1048576",
            s.len()
        ));
    }
    let mut p = Parser { tail: s, topics: 0 };
    let mut code = Vec::new();
    let mut todo = vec![Parse(0)];
    while let Some(task) = todo.pop() {
        let used = code.len() + todo.len();
        if used + 5 > 524_288 {
            return Err(format!(
                "Expression compilation requested {} slots, available 524288",
                used + 5
            ));
        }
        todo.try_reserve(4)
            .map_err(|_| "Parser allocation failed")?;
        code.try_reserve(1).map_err(|_| "Code allocation failed")?;
        let last = code.len().saturating_sub(1);
        match task {
            Need(s) => p.need(s)?,
            Unary(neg) => code.push(if neg { Neg(last) } else { Not(last) }),
            Combine(left, op) => code.push(Binary(left, op, last)),
            Then(c) => {
                p.need(":")?;
                todo.extend([Else(c, last), Parse(0)])
            }
            Else(c, a) => code.push(Ternary(c, a, last)),
            More(min) => {
                if let Some((prec, op)) = p.operator(min) {
                    todo.extend([More(min), Combine(last, op), Parse(prec + 1)])
                } else if min == 0 && p.eat("?") {
                    todo.extend([Then(last), Parse(0)])
                }
            }
            Index(scope, end) => {
                p.need(end)?;
                code.push(Get {
                    scope,
                    index: Some(last),
                })
            }
            Args(name, mut args) => {
                args.try_reserve(1)
                    .map_err(|_| "Argument allocation failed")?;
                args.push(last);
                if p.eat(")") {
                    if arity(name).is_some_and(|n| args.len() != n) {
                        return Err(format!("Wrong number of arguments to {name}"));
                    }
                    code.push(Call {
                        name: name.into(),
                        args,
                    })
                } else {
                    p.need(",")?;
                    todo.extend([Args(name, args), Parse(0)])
                }
            }
            DomainArg(mut r, occ) => {
                p.need(")")?;
                p.need("]")?;
                r.domain = if occ {
                    Domain::Occ(last)
                } else {
                    Domain::Clause(last)
                };
                todo.push(Body(r, false))
            }
            Low(r) => {
                if !p.eat("..") {
                    return Err("Unknown reduction domain".into());
                }
                todo.extend([High(r, last), Parse(0)])
            }
            High(mut r, lo) => {
                p.need("]")?;
                r.domain = Domain::Range(lo, last);
                todo.push(Body(r, false))
            }
            Body(mut r, table) => {
                p.need("(")?;
                let start = p.tail;
                let word = p.token();
                if table && identifier(word) && matches!(r.kind, ArgMax | ArgMin) && p.eat(")") {
                    code.push(TableReduce {
                        kind: r.kind,
                        table: word.into(),
                        range: None,
                    });
                    continue;
                }
                if identifier(word) && p.eat(",") {
                    r.var = word.into()
                } else {
                    p.tail = start;
                    p.topics += 1;
                }
                if p.eat("[") {
                    if !matches!(r.kind, ArgMax | ArgMin) {
                        return Err("Lexicographic tuples are only valid for >/ and </".into());
                    }
                    if p.eat("]") {
                        return Err("Expected at least one tuple key".into());
                    }
                    todo.extend([TupleKey(r, vec![]), Parse(0)])
                } else {
                    todo.extend([First(r, table), Parse(0)])
                }
            }
            First(mut r, table) => {
                if p.eat("=>") {
                    r.filter = Some(last);
                    if p.eat("[") {
                        if !matches!(r.kind, ArgMax | ArgMin) {
                            return Err("Lexicographic tuples are only valid for >/ and </".into());
                        }
                        todo.extend([TupleKey(r, vec![]), Parse(0)])
                    } else {
                        todo.extend([SingleKey(r), Parse(0)])
                    }
                } else if table && r.kind == Sum && r.var != "_" && p.eat(",") {
                    todo.extend([TableHigh(r.var, last), Parse(0)])
                } else {
                    todo.push(SingleKey(r))
                }
            }
            TableHigh(table, lo) => {
                p.need(")")?;
                code.push(TableReduce {
                    kind: Sum,
                    table,
                    range: Some((lo, last)),
                })
            }
            SingleKey(mut r) => {
                r.body = ReduceBody::Single(last);
                p.need(")")?;
                if r.var == "_" {
                    p.topics -= 1
                }
                code.push(Reduce(r))
            }
            TupleKey(mut r, mut keys) => {
                keys.try_reserve(1).map_err(|_| "Key allocation failed")?;
                keys.push(last);
                if p.eat("]") {
                    p.need(")")?;
                    r.body = ReduceBody::Tuple(keys);
                    if r.var == "_" {
                        p.topics -= 1
                    }
                    code.push(Reduce(r))
                } else {
                    p.need(",")?;
                    todo.extend([TupleKey(r, keys), Parse(0)])
                }
            }
            Parse(min) => {
                todo.push(More(min));
                if p.eat("(") {
                    todo.extend([Need(")"), Parse(0)]);
                    continue;
                }
                if p.eat("-") {
                    // Its magnitude cannot be represented as a positive i64.
                    if p.eat("9223372036854775808") {
                        code.push(Int(i64::MIN));
                        continue;
                    }
                    todo.extend([Unary(true), Parse(8)]);
                    continue;
                }
                if p.eat("!") {
                    todo.extend([Unary(false), Parse(8)]);
                    continue;
                }
                let op = [">>/", "<</", ">/", "</", "+/", "#/", "&/", "|/"]
                    .into_iter()
                    .find(|s| p.eat(s));
                let word = op.unwrap_or_else(|| p.token());
                if let Ok(x) = word.parse() {
                    code.push(Int(x));
                    continue;
                }
                if word == "_" && p.topics > 0 {
                    code.push(Ident(word.into()));
                    continue;
                }
                if op.is_none() && !identifier(word) {
                    return Err("Expected signed integer expression".into());
                }
                if word == "table" && p.eat(".") {
                    let t = p.ident(false)?;
                    memory::table_name(&t)?;
                    p.need("[")?;
                    todo.extend([Index(format!("table.{t}"), "]"), Parse(0)]);
                    continue;
                }
                if matches!(word, "scratch" | "path" | "search") && p.eat("[") {
                    todo.extend([Index(word.into(), "]"), Parse(0)]);
                    continue;
                }
                let name = canonical(word);
                if let Some(kind) = reduction(name).filter(|_| {
                    op.is_some()
                        || p.tail.starts_with('#')
                        || p.tail.trim_start().starts_with(['[', '('])
                }) {
                    let ranked = p.tail.starts_with('#');
                    let rank = if ranked {
                        if !matches!(kind, ArgMax | ArgMin) {
                            return Err("Ranked selection '#K' is only valid for >/ and </".into());
                        }
                        let rest = &p.tail[1..];
                        let n = rest.bytes().take_while(u8::is_ascii_digit).count();
                        p.tail = &rest[n..];
                        rest[..n]
                            .parse::<usize>()
                            .ok()
                            .filter(|n| *n > 0)
                            .ok_or("Reduction rank must be positive")?
                    } else {
                        1
                    };
                    let mut r = Box::new(Reduction {
                        kind,
                        rank,
                        domain: Domain::Active,
                        var: "_".into(),
                        filter: None,
                        body: ReduceBody::Tuple(vec![]),
                    });
                    if p.eat("[") {
                        let start = p.tail;
                        let domain = p.token();
                        if matches!(domain, "active" | "clauses") && p.eat("]") {
                            if domain == "clauses" {
                                r.domain = Domain::Clauses
                            }
                            todo.push(Body(r, false))
                        } else if matches!(domain, "occ" | "clause") && p.eat("(") {
                            todo.extend([DomainArg(r, domain == "occ"), Parse(0)])
                        } else {
                            p.tail = start;
                            todo.extend([Low(r), Parse(0)])
                        }
                    } else {
                        todo.push(Body(
                            r,
                            !ranked
                                && (name == "sum"
                                    || (!name.ends_with('/') && matches!(kind, ArgMax | ArgMin))),
                        ))
                    }
                    continue;
                }
                if !p.eat("(") {
                    code.push(Ident(word.into()));
                    continue;
                }
                if name == "get" {
                    let i = p.tail.find([',', ')']).ok_or("Expected register")?;
                    let scope = p.tail[..i].trim().to_owned();
                    p.tail = &p.tail[i..];
                    if p.eat(",") {
                        todo.extend([Index(scope, ")"), Parse(0)])
                    } else {
                        p.need(")")?;
                        code.push(Get { scope, index: None })
                    }
                } else if name.starts_with("recent_scc_") {
                    let k = p
                        .token()
                        .parse::<usize>()
                        .ok()
                        .filter(|k| (1..=32).contains(k))
                        .ok_or("Expected SCC window of 1..32 attempts")?;
                    p.need(")")?;
                    code.push(Ident(format!("{name}({k})")))
                } else if p.eat(")") {
                    if arity(name).is_some() {
                        return Err(format!("Wrong number of arguments to {name}"));
                    }
                    code.push(Call {
                        name: name.into(),
                        args: vec![],
                    })
                } else {
                    todo.push(Args(name, vec![]));
                    if matches!(
                        name,
                        "table_len" | "binding_len" | "binding_lit" | "var" | "lit"
                    ) {
                        code.push(Ident(p.ident(name != "table_len")?))
                    } else {
                        todo.push(Parse(0))
                    }
                }
            }
        }
    }
    if !p.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    Ok(ExprAst(code.into()))
}
