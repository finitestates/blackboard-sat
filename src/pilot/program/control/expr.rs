use super::*;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(in crate::pilot) enum ReduceKind {
    ArgMax,
    ArgMin,
    Sum,
    Count,
}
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
pub(in crate::pilot) enum ExprAst {
    Int(i64),
    Ident(String),
    Neg(Box<Self>),
    Not(Box<Self>),
    // Keep the left spine flat so long left-associative expressions
    // consume constant evaluation and drop stack space.
    Binary(Box<Self>, Vec<(BinOp, Self)>),
    Ternary(Box<Self>, Box<Self>, Box<Self>),
    Call {
        name: String,
        args: Vec<Self>,
    },
    Get {
        scope: String,
        index: Option<Box<Self>>,
    },
    TableReduce {
        kind: ReduceKind,
        table: String,
        range: Option<(Box<Self>, Box<Self>)>,
    },
    ActiveReduce {
        kind: ReduceKind,
        var: String,
        body: Box<Self>,
    },
}
use ExprAst::*;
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
        _ => return None,
    })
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
    fn reduce(&mut self, name: &str, kind: ReduceKind, d: u8) -> Result<ExprAst, String> {
        let shorthand = name.ends_with('/');
        let start = self.tail;
        let var = if shorthand {
            let word = self.token();
            if self.eat(",") {
                if !identifier(word) {
                    return Err("Expected reduction variable".into());
                }
                word.to_string()
            } else {
                self.tail = start;
                "_".into()
            }
        } else {
            let var = self.ident(false)?;
            if matches!(kind, ArgMax | ArgMin) && self.eat(")") {
                return Ok(TableReduce {
                    kind,
                    table: var,
                    range: None,
                });
            }
            self.need(",")?;
            var
        };
        if var == "_" {
            self.topics += 1
        }
        let body = Box::new(self.parse(0, d)?);
        if var == "_" {
            self.topics -= 1
        }
        if name == "sum" && self.eat(",") {
            let hi = Box::new(self.parse(0, d)?);
            self.need(")")?;
            return Ok(TableReduce {
                kind,
                table: var,
                range: Some((body, hi)),
            });
        }
        self.need(")")?;
        Ok(ActiveReduce { kind, var, body })
    }
    fn primary(&mut self, d: u8) -> Result<ExprAst, String> {
        if self.eat("(") {
            let e = self.parse(0, d)?;
            self.need(")")?;
            return Ok(e);
        }
        if self.eat("-") {
            return Ok(Neg(Box::new(self.parse(8, d)?)));
        }
        if self.eat("!") {
            return Ok(Not(Box::new(self.parse(8, d)?)));
        }
        for op in [">/", "</", "+/", "#/"] {
            if self.eat(op) {
                self.need("(")?;
                return self.reduce(op, reduction(op).unwrap(), d);
            }
        }
        let word = self.token();
        if let Ok(x) = word.parse() {
            return Ok(Int(x));
        }
        if word == "_" && self.topics > 0 {
            return Ok(Ident(word.into()));
        }
        if !identifier(word) {
            return Err("Expected signed integer expression".into());
        }
        if word == "table" && self.eat(".") {
            let t = self.ident(false)?;
            memory::table_name(&t)?;
            self.need("[")?;
            let index = Some(Box::new(self.parse(0, d)?));
            self.need("]")?;
            return Ok(Get {
                scope: format!("table.{t}"),
                index,
            });
        }
        if matches!(word, "scratch" | "path" | "search") && self.eat("[") {
            let index = Some(Box::new(self.parse(0, d)?));
            self.need("]")?;
            return Ok(Get {
                scope: word.into(),
                index,
            });
        }
        if !self.eat("(") {
            return Ok(Ident(word.into()));
        }
        let name = canonical(word);
        if let Some(kind) = reduction(name) {
            return self.reduce(name, kind, d);
        }
        if name == "get" {
            let i = self.tail.find([',', ')']).ok_or("Expected register")?;
            let scope = self.tail[..i].trim().to_owned();
            self.tail = &self.tail[i..];
            let index = if self.eat(",") {
                Some(Box::new(self.parse(0, d)?))
            } else {
                None
            };
            self.need(")")?;
            return Ok(Get { scope, index });
        }
        if name.starts_with("recent_scc_") {
            let k = self
                .token()
                .parse::<usize>()
                .ok()
                .filter(|k| (1..=32).contains(k))
                .ok_or("Expected SCC window of 1..32 attempts")?;
            self.need(")")?;
            return Ok(Ident(format!("{name}({k})")));
        }
        let mut args = Vec::new();
        if !self.eat(")") {
            loop {
                args.push(
                    if args.is_empty()
                        && matches!(
                            name,
                            "table_len" | "binding_len" | "binding_lit" | "var" | "lit"
                        )
                    {
                        Ident(self.ident(name != "table_len")?)
                    } else {
                        self.parse(0, d)?
                    },
                );
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        if arity(name).is_some_and(|n| args.len() != n) {
            return Err(format!("Wrong number of arguments to {name}"));
        }
        Ok(Call {
            name: name.into(),
            args,
        })
    }
    fn parse(&mut self, min: u8, d: u8) -> Result<ExprAst, String> {
        use BinOp::*;
        if d > 32 {
            return Err("Integer nesting exceeds 32".into());
        }
        let mut x = self.primary(d + 1)?;
        let mut chain = Vec::new();
        loop {
            self.tail = self.tail.trim_start();
            if ["||", "|>", "&&"].iter().any(|s| self.tail.starts_with(s)) {
                break;
            }
            let Some((s, p, op)) = [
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
            .find(|(s, _, _)| self.tail.starts_with(s)) else {
                break;
            };
            if p < min {
                break;
            }
            self.tail = &self.tail[s.len()..];
            chain.push((op, self.parse(p + 1, d + 1)?));
        }
        if !chain.is_empty() {
            x = Binary(Box::new(x), chain)
        }
        if min == 0 && self.eat("?") {
            let a = self.parse(0, d + 1)?;
            self.need(":")?;
            x = Ternary(Box::new(x), Box::new(a), Box::new(self.parse(0, d + 1)?))
        }
        Ok(x)
    }
}
pub(in crate::pilot) fn parse_expr(s: &str) -> Result<ExprAst, String> {
    let mut p = Parser { tail: s, topics: 0 };
    let ast = p.parse(0, 0)?;
    if !p.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    Ok(ast)
}
