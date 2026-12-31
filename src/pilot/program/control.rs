//! Metered integer expressions, factor-graph/trail/array introspection,
//! budget-governed loops, validated handles, and compact chain lowering.
use super::*;

pub(in crate::pilot) const MAX_FOR_ITERS: u64 = 65_536;

pub(in crate::pilot) fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic())
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Optional node-level evaluation context for factor-graph, binding, and scratch array reads.
/// Hooks pass `EvalEnv::default()` (all `None`), while `Program` populates formula, bindings,
/// cached active-variable bitmap, and node-local `scratch`.
#[derive(Default)]
pub(in crate::pilot) struct EvalEnv<'a> {
    pub formula: Option<&'a Formula>,
    pub(super) ranges: Option<&'a BTreeSet<String>>,
    pub(super) extra: Option<&'a mut extra::Extra>,
    pub fuel: (usize, usize),
    pub is_probe: bool,
    pub is_hook: bool,
    pub(in crate::pilot) bulk: Option<&'a mut Bulk>,
    pub occ: Option<&'a mut Option<poly::OccCache>>,
    pub bindings: Option<&'a BTreeMap<String, Binding>>,
    pub scratch: Option<&'a mut Vec<i64>>,
}

fn isqrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let mut x = 1u64 << ((64 - n.leading_zeros()).div_ceil(2));
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            return x;
        }
        x = next;
    }
}

fn splitmix64_hash(x: i64) -> i64 {
    let mut z = (x as u64).wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    (z >> 12) as i64
}

// Checked, integer-only Pratt parser. Never route IDs through f64.
struct Expr<'a, 'b> {
    tail: &'a str,
    vars: &'a BTreeMap<String, i64>,
    memory: &'a memory::Memory,
    env: &'a mut EvalEnv<'b>,
    metric: &'a mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
    work: Work,
    validate_only: bool,
    hook_mode: bool,
    hook_locals: Option<&'a BTreeSet<String>>,
}

impl Expr<'_, '_> {
    fn consume(&mut self, c: char) -> Result<(), String> {
        self.tail = self
            .tail
            .trim_start()
            .strip_prefix(c)
            .ok_or_else(|| format!("Expected '{c}'"))?;
        Ok(())
    }

    fn read_ident_arg(&mut self) -> Result<String, String> {
        self.tail = self.tail.trim_start();
        let len = self
            .tail
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let (word, rest) = self.tail.split_at(len);
        self.tail = rest;
        if !identifier(word) {
            return Err(format!("Expected identifier argument, got '{word}'"));
        }
        Ok(word.to_owned())
    }

    fn read_binding_arg(&mut self) -> Result<String, String> {
        if let Some(rest) = self.tail.trim_start().strip_prefix('_') {
            self.tail = rest;
            return Ok("_".into());
        }
        self.read_ident_arg()
    }

    fn var_active_val(&mut self, v: i64) -> Result<i64, String> {
        if self.hook_mode {
            return Err("var_active is not available inside hooks".into());
        }
        if self.validate_only {
            return Ok(0);
        }
        let f = self
            .env
            .formula
            .ok_or("var_active requires an active formula")?;
        if v <= 0 || v as usize > f.num_vars {
            self.work.tick(1);
            return Ok(0);
        }
        let summary = self.env.extra.as_deref_mut().ok_or("No active formula")?;
        summary.active(f, &mut self.work);
        self.work.tick(1);
        Ok(i64::from(summary.bitmap[v as usize]))
    }

    fn binding_scalar(&mut self, name: &str, signed: bool) -> Result<i64, String> {
        if self.hook_mode {
            return Err("Binding accessors are not available inside hooks".into());
        }
        if self.validate_only {
            return Ok(0);
        }
        let bindings = self
            .env
            .bindings
            .ok_or("Binding accessors require node bindings")?;
        let b = bindings
            .get(name)
            .ok_or_else(|| format!("Unknown binding '{name}'"))?;
        self.work.tick(1);
        let lit = match &b.value {
            Some(SelectorValue::Var(v)) => *v as i64,
            Some(SelectorValue::Lit(l)) => *l,
            Some(SelectorValue::Lits(xs)) if xs.len() == 1 => xs[0],
            _ => {
                return Err(format!(
                    "Binding '{name}' does not hold a single variable or literal"
                ))
            }
        };
        Ok(if signed { lit } else { lit.abs() })
    }

    fn ensure_occ(&mut self) -> Result<&mut poly::OccCache, String> {
        let f = self
            .env
            .formula
            .ok_or("Formula introspection requires a formula")?;
        let slot = self
            .env
            .occ
            .as_deref_mut()
            .ok_or("Occurrence cache is unavailable here")?;
        if slot.is_none() {
            let built = poly::OccCache::build(f, &mut self.work);
            *slot = Some(built);
        }
        Ok(slot.as_mut().unwrap())
    }

    fn binding_len_val(&mut self, name: &str) -> Result<i64, String> {
        if self.hook_mode {
            return Err("binding_len is not available inside hooks".into());
        }
        if self.validate_only {
            return Ok(0);
        }
        let bindings = self
            .env
            .bindings
            .ok_or("Binding accessors require node bindings")?;
        let b = bindings
            .get(name)
            .ok_or_else(|| format!("Unknown binding '{name}'"))?;
        self.work.tick(1);
        let len = match &b.value {
            None => 0,
            Some(SelectorValue::Var(_) | SelectorValue::Lit(_)) => 1,
            Some(SelectorValue::ErPair { .. }) => 2,
            Some(SelectorValue::Lits(xs)) => xs.len() as i64,
        };
        Ok(len)
    }

    fn binding_lit_val(&mut self, name: &str, idx: i64) -> Result<i64, String> {
        if self.hook_mode {
            return Err("binding_lit is not available inside hooks".into());
        }
        if self.validate_only {
            return Ok(0);
        }
        let bindings = self
            .env
            .bindings
            .ok_or("Binding accessors require node bindings")?;
        let b = bindings
            .get(name)
            .ok_or_else(|| format!("Unknown binding '{name}'"))?;
        self.work.tick(1);
        let ops = b
            .value
            .as_ref()
            .map(|v| v.operands("let"))
            .unwrap_or_default();
        if idx < 0 || idx as usize >= ops.len() {
            return Err(format!(
                "Binding literal index {idx} out of range for '{name}'"
            ));
        }
        Ok(ops[idx as usize])
    }

    // Keep the enclosing work counter and nesting depth across nested reductions.
    fn score_expr(
        &mut self,
        src: &str,
        vars: &BTreeMap<String, i64>,
        depth: u8,
    ) -> Result<i64, String> {
        let mut inner = Expr {
            tail: src,
            vars,
            memory: self.memory,
            env: self.env,
            metric: self.metric,
            work: self.work,
            validate_only: self.validate_only,
            hook_mode: self.hook_mode,
            hook_locals: self.hook_locals,
        };
        let score = inner.parse(0, depth);
        self.work = inner.work;
        let score = score?;
        if !inner.tail.is_empty() {
            return Err("Unexpected active score suffix".into());
        }
        Ok(score)
    }

    fn parse(&mut self, min: u8, depth: u8) -> Result<i64, String> {
        if depth > 32 {
            return Err("Integer nesting exceeds 32".into());
        }
        self.tail = self.tail.trim_start();
        // Parsing, local names and constants disappear when lowering to Rust.
        let mut x = if let Some(rest) = self.tail.strip_prefix('(') {
            self.tail = rest;
            let v = self.parse(0, depth + 1)?;
            self.tail = self
                .tail
                .trim_start()
                .strip_prefix(')')
                .ok_or("Missing ')' in integer")?;
            v
        } else if let Some(rest) = self.tail.strip_prefix('-') {
            self.tail = rest;
            let v = self.parse(7, depth + 1)?;
            if self.validate_only {
                0
            } else {
                self.work.tick(1);
                v.checked_neg().ok_or("Integer overflow")?
            }
        } else {
            let len = self
                .tail
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count();
            let (word, rest) = self.tail.split_at(len);
            self.tail = rest;
            // Bare words remain available for locals, including inside hooks.
            let word = if rest.starts_with('(') {
                match word {
                    "pos" => "var_pos_deg",
                    "neg" => "var_neg_deg",
                    "bdeg" => "var_bin_deg",
                    "argmax" | "max_active" => "argmax_active",
                    "argmin" | "min_active" => "argmin_active",
                    _ => word,
                }
            } else {
                word
            };
            if self.hook_mode
                && matches!(
                    word,
                    "candidate_unsat"
                        | "candidate_break"
                        | "candidate_make"
                        | "candidate_unsat_clause"
                        | "candidate_value"
                        | "var_active"
                        | "var_pos_deg"
                        | "var_neg_deg"
                        | "var_bin_deg"
                        | "lit_occ_count"
                        | "lit_occ_clause"
                        | "clause_len"
                        | "clause_lit"
                        | "unit_lit"
                        | "binding_len"
                        | "binding_lit"
                        | "original_var"
                        | "local_var"
                        | "argmax_active"
                        | "argmin_active"
                        | "num_vars"
                        | "clause_count"
                        | "unit_count"
                        | "is_2sat"
                        | "is_horn"
                        | "components"
                        | "component_count"
                        | "largest_component_n"
                        | "largest_component_lits"
                        | "remaining_control_fuel"
                        | "remaining_compute_fuel"
                        | "n"
                )
            {
                return Err(format!("{word} is unavailable in Hook"));
            }
            if matches!(word, "is_node" | "is_probe" | "is_hook") {
                self.work.tick(1);
                match word {
                    "is_probe" => i64::from(self.env.is_probe),
                    "is_hook" => i64::from(self.env.is_hook || self.hook_mode),
                    _ => i64::from(!self.env.is_probe && !self.env.is_hook && !self.hook_mode),
                }
            } else if matches!(word, "remaining_control_fuel" | "remaining_compute_fuel") {
                if self.hook_mode {
                    return Err("Fuel is node-only".into());
                }
                self.work.tick(1);
                (if word == "remaining_control_fuel" {
                    self.env.fuel.0
                } else {
                    self.env.fuel.1
                }) as i64
            } else if matches!(
                word,
                "candidate_unsat"
                    | "candidate_break"
                    | "candidate_make"
                    | "candidate_unsat_clause"
                    | "candidate_value"
            ) {
                if self.hook_mode {
                    return Err("Candidate queries are node-only".into());
                }
                let i = if word == "candidate_unsat" {
                    0
                } else {
                    self.consume('(')?;
                    let i = self.parse(0, depth + 1)?;
                    self.consume(')')?;
                    i
                };
                if self.validate_only {
                    0
                } else {
                    self.env
                        .extra
                        .as_ref()
                        .and_then(|e| e.candidate.as_ref())
                        .ok_or("Run candidate-init first")?
                        .query(word, i, &mut self.work)?
                }
            } else if matches!(
                word,
                "components" | "component_count" | "largest_component_n" | "largest_component_lits"
            ) {
                if self.hook_mode {
                    return Err("Component summary is node-only".into());
                }
                if self.validate_only {
                    0
                } else {
                    self.env.extra.as_mut().ok_or("Missing node")?.summary(
                        word,
                        self.env.formula.ok_or("Missing formula")?,
                        &mut self.work,
                    )
                }
            } else if matches!(
                word,
                "path_cube_len"
                    | "path_cube_lit"
                    | "last_child_cube_lit"
                    | "path_kind"
                    | "original_var"
                    | "local_var"
            ) {
                self.consume('(')?;
                let i = self.parse(0, depth + 1)?;
                let j = if word == "path_cube_lit" {
                    self.consume(',')?;
                    self.parse(0, depth + 1)?
                } else {
                    i
                };
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    self.work.tick(1);
                    match word {
                        "original_var" | "local_var" => {
                            if i <= 0 {
                                return Err("Expected positive variable".into());
                            }
                            let mut v = i;
                            let mut frames = self.memory.frames.iter();
                            while let Some(f) = if word == "original_var" {
                                frames.next_back()
                            } else {
                                frames.next()
                            } {
                                self.work.tick(1);
                                if f.ids.is_empty() {
                                    continue;
                                }
                                if word == "original_var" {
                                    v = f.ids.get(v as usize - 1).copied().unwrap_or(0);
                                } else {
                                    v = f.ids.binary_search(&v).map_or(0, |i| i as i64 + 1);
                                }
                                if v == 0 {
                                    break;
                                }
                            }
                            v
                        }
                        _ => {
                            let (f, lit) = if word == "last_child_cube_lit" {
                                (&self.memory.child.decision, &self.memory.child.lit)
                            } else {
                                self.memory
                                    .frames
                                    .get(i as usize)
                                    .zip(self.memory.trail.get(i as usize))
                                    .ok_or("Invalid decision depth")?
                            };
                            match word {
                                "path_kind" => f.kind as i64,
                                "path_cube_len" => f.literals(lit).len() as i64,
                                _ => *f
                                    .literals(lit)
                                    .get(j as usize)
                                    .ok_or("Invalid cube index")?,
                            }
                        }
                    }
                }
            } else if word == "n" && !self.validate_only && self.env.extra.is_some() {
                self.env
                    .extra
                    .as_deref_mut()
                    .unwrap()
                    .active(self.env.formula.unwrap(), &mut self.work)
                    .len() as i64
            } else if matches!(word, "argmax_active" | "argmin_active" | "sum")
                && self.tail.starts_with('(')
            {
                if self.hook_mode && word != "sum" {
                    return Err(format!("{word} is unavailable in Hook"));
                }
                self.consume('(')?;
                let name = self.read_ident_arg()?;
                let mut inline = if word != "sum" && self.tail.trim_start().starts_with(',') {
                    self.consume(',')?;
                    let mut closes = Vec::new();
                    let mut end = None;
                    for (i, ch) in self.tail.char_indices() {
                        match ch {
                            '(' => closes.push(')'),
                            '[' => closes.push(']'),
                            ')' if closes.is_empty() => {
                                end = Some(i);
                                break;
                            }
                            ')' | ']' if closes.pop() != Some(ch) => {
                                return Err(format!("Unmatched '{ch}' in active score"));
                            }
                            _ => {}
                        }
                    }
                    let (src, rest) = self.tail.split_at(end.ok_or("Unclosed active score")?);
                    self.tail = rest;
                    if src.trim().is_empty() {
                        return Err("Expected active score expression".into());
                    }
                    let mut vars = self.vars.clone();
                    vars.insert(name.clone(), 0);
                    Some((src, vars))
                } else {
                    None
                };
                let (lo, hi) = if word == "sum" {
                    self.consume(',')?;
                    let lo = self.parse(0, depth + 1)?;
                    self.consume(',')?;
                    let hi = self.parse(0, depth + 1)?;
                    (lo, hi)
                } else {
                    (0, 0)
                };
                self.consume(')')?;
                if self.validate_only {
                    if let Some((src, vars)) = &inline {
                        self.score_expr(src, vars, depth + 1)?;
                    }
                    0
                } else if word == "sum" {
                    if lo < 0 || hi >= memory::MAX_ARRAY_LEN as i64 {
                        return Err("Array sum range out of bounds".into());
                    }
                    let mut total = 0i64;
                    for i in lo..=hi {
                        let gate = self.env.bulk.as_deref_mut().ok_or("sum requires a node")?;
                        if gate.fuel == 0
                            || gate.remaining.is_some_and(|cap| self.work.cost() > cap)
                        {
                            gate.interrupted = Some(self.work);
                            return Err("Interrupted array reduction".into());
                        }
                        gate.fuel -= 1;
                        let x = self.memory.table_get(&name, i, &mut self.work)?;
                        self.work.tick(1);
                        total = total.checked_add(x).ok_or("Array sum overflow")?;
                    }
                    total
                } else {
                    let ids = self
                        .env
                        .extra
                        .as_mut()
                        .ok_or("Missing node")?
                        .active(self.env.formula.ok_or("Missing formula")?, &mut self.work);
                    let has_compact = self.memory.frames.iter().any(|f| !f.ids.is_empty());
                    let (mut best, mut score) = (0, 0);
                    for &v in ids.iter() {
                        let gate = self
                            .env
                            .bulk
                            .as_deref_mut()
                            .ok_or("active reduction requires a node")?;
                        if gate.fuel == 0
                            || gate.remaining.is_some_and(|cap| self.work.cost() > cap)
                        {
                            gate.interrupted = Some(self.work);
                            return Err("Interrupted array reduction".into());
                        }
                        gate.fuel -= 1;
                        let x = if let Some((src, vars)) = &mut inline {
                            *vars.get_mut(&name).unwrap() = v;
                            self.score_expr(src, vars, depth + 1)?
                        } else {
                            let lookup = if has_compact {
                                let mut orig = v;
                                for f in self.memory.frames.iter().rev() {
                                    if f.ids.is_empty() {
                                        continue;
                                    }
                                    self.work.tick(1);
                                    orig = f.ids.get(orig as usize - 1).copied().unwrap_or(0);
                                    if orig == 0 {
                                        break;
                                    }
                                }
                                orig
                            } else {
                                v
                            };
                            if lookup > 0 {
                                self.memory.table_get(&name, lookup, &mut self.work)?
                            } else {
                                0
                            }
                        };
                        self.work.tick(1);
                        if best == 0
                            || if word == "argmax_active" {
                                x > score
                            } else {
                                x < score
                            }
                        {
                            best = v;
                            score = x;
                        }
                    }
                    best
                }
            } else if word == "get" && self.tail.starts_with('(') {
                self.tail = &self.tail[1..];
                let i = self.tail.find([',', ')']).ok_or("Expected register")?;
                let scope = self.tail[..i].trim();
                self.tail = &self.tail[i..];
                if self.tail.starts_with(',') {
                    self.tail = &self.tail[1..];
                    let index = self.parse(0, depth + 1)?;
                    self.consume(')')?;
                    if scope == "scratch" {
                        if self.validate_only {
                            0
                        } else {
                            let buf = self
                                .env
                                .scratch
                                .as_deref()
                                .ok_or("scratch array is unavailable here")?;
                            memory::scratch_get(buf, index, &mut self.work)?
                        }
                    } else if let Some(tname) = scope.strip_prefix("table.") {
                        memory::table_name(tname)?;
                        if self.validate_only {
                            0
                        } else {
                            self.memory.table_get(tname, index, &mut self.work)?
                        }
                    } else if matches!(scope, "path" | "search") {
                        let key = if self.validate_only {
                            format!("{scope}._0")
                        } else {
                            memory::indexed(scope, index, &mut self.work)?
                        };
                        self.memory.get(&key, &mut self.work)?
                    } else {
                        return Err("Invalid indexed bank".into());
                    }
                } else {
                    self.consume(')')?;
                    self.memory.get(scope, &mut self.work)?
                }
            } else if word == "scratch" && self.tail.starts_with('[') {
                self.consume('[')?;
                let index = self.parse(0, depth + 1)?;
                self.consume(']')?;
                if self.validate_only {
                    0
                } else {
                    let buf = self
                        .env
                        .scratch
                        .as_deref()
                        .ok_or("scratch array is unavailable here")?;
                    memory::scratch_get(buf, index, &mut self.work)?
                }
            } else if word == "table" && self.tail.starts_with('.') {
                self.tail = &self.tail[1..];
                let tname = self.read_ident_arg()?;
                memory::table_name(&tname)?;
                self.consume('[')?;
                let index = self.parse(0, depth + 1)?;
                self.consume(']')?;
                if self.validate_only {
                    0
                } else {
                    self.memory.table_get(&tname, index, &mut self.work)?
                }
            } else if matches!(word, "path" | "search") && self.tail.starts_with('[') {
                self.consume('[')?;
                let index = self.parse(0, depth + 1)?;
                self.consume(']')?;
                let key = if self.validate_only {
                    format!("{word}._0")
                } else {
                    memory::indexed(word, index, &mut self.work)?
                };
                self.memory.get(&key, &mut self.work)?
            } else if word == "table_len" && self.tail.starts_with('(') {
                self.consume('(')?;
                let name = self.read_ident_arg()?;
                self.consume(')')?;
                memory::table_name(&name)?;
                if self.validate_only {
                    0
                } else {
                    self.memory.table_len(&name, &mut self.work)?
                }
            } else if word == "path_lit" && self.tail.starts_with('(') {
                self.consume('(')?;
                let idx = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    self.memory.trail_lit(idx, &mut self.work)?
                }
            } else if word == "clause_len" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("clause_len is not available inside hooks".into());
                }
                self.consume('(')?;
                let cid = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let f = self.env.formula.ok_or("clause_len requires a formula")?;
                    if cid < 0 || cid as usize >= f.num_clauses() {
                        return Err("Clause index out of range".into());
                    }
                    crate::lit::MeteredFormula::new(f, &mut self.work).clause_len(cid as usize)
                        as i64
                }
            } else if word == "clause_lit" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("clause_lit is not available inside hooks".into());
                }
                self.consume('(')?;
                let cid_source = self.tail;
                let cid = self.parse(0, depth + 1)?;
                let mut arg = cid_source[..cid_source.len() - self.tail.len()].trim();
                while let Some(inner) = arg.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
                    arg = inner.trim();
                }
                self.consume(',')?;
                let pos = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let f = self.env.formula.ok_or("clause_lit requires a formula")?;
                    if cid < 0 || cid as usize >= f.num_clauses() {
                        return Err("Clause index out of range".into());
                    }
                    let cl = f.clause(cid as usize);
                    if pos < 0 || pos as usize >= cl.len() {
                        return Err("Clause literal index out of range".into());
                    }
                    // A direct range index streams rows. Arbitrary IDs still pay a
                    // jump. The residual owns the cursor, so rewrites discard it.
                    let linear = self.env.ranges.is_some_and(|ids| ids.contains(arg));
                    let extra = self.env.extra.as_deref_mut().ok_or("Missing node")?;
                    extra.literal_access(cid, pos, linear, &mut self.work);
                    lit_to_dimacs(cl[pos as usize]) as i64
                }
            } else if word == "unit_lit" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("unit_lit is not available inside hooks".into());
                }
                self.consume('(')?;
                let idx = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let f = self.env.formula.ok_or("unit_lit requires a formula")?;
                    if idx < 0 || idx as usize >= f.unit_lits.len() {
                        return Err("Unit literal index out of range".into());
                    }
                    self.work.tick(1);
                    lit_to_dimacs(f.unit_lits[idx as usize]) as i64
                }
            } else if word == "var_active" && self.tail.starts_with('(') {
                self.consume('(')?;
                let v = self.parse(0, depth + 1)?;
                self.consume(')')?;
                self.var_active_val(v)?
            } else if matches!(word, "var_pos_deg" | "var_neg_deg" | "var_bin_deg")
                && self.tail.starts_with('(')
            {
                if self.hook_mode {
                    return Err(format!("{word} is not available inside hooks"));
                }
                self.consume('(')?;
                let v = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    let num_vars = self
                        .env
                        .formula
                        .ok_or_else(|| format!("{word} requires a formula"))?
                        .num_vars;
                    if v <= 0 || v as usize > num_vars {
                        self.work.tick(1);
                        0
                    } else {
                        let occ = self.ensure_occ()?;
                        let val = match word {
                            "var_pos_deg" => occ.pos_occ[v as usize].len() as i64,
                            "var_neg_deg" => occ.neg_occ[v as usize].len() as i64,
                            _ => occ.bin_deg[v as usize] as i64,
                        };
                        self.work.tick(1);
                        val
                    }
                }
            } else if word == "lit_occ_count" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("lit_occ_count is not available inside hooks".into());
                }
                self.consume('(')?;
                let l = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else if l == 0 {
                    return Err("Literal cannot be 0 in lit_occ_count".into());
                } else {
                    let num_vars = self
                        .env
                        .formula
                        .ok_or("lit_occ_count requires a formula")?
                        .num_vars;
                    let v = l.unsigned_abs() as usize;
                    if v == 0 || v > num_vars {
                        self.work.tick(1);
                        0
                    } else {
                        let occ = self.ensure_occ()?;
                        let count = if l > 0 {
                            occ.pos_occ[v].len()
                        } else {
                            occ.neg_occ[v].len()
                        } as i64;
                        self.work.tick(1);
                        count
                    }
                }
            } else if word == "lit_occ_clause" && self.tail.starts_with('(') {
                if self.hook_mode {
                    return Err("lit_occ_clause is not available inside hooks".into());
                }
                self.consume('(')?;
                let l = self.parse(0, depth + 1)?;
                self.consume(',')?;
                let idx = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else if l == 0 {
                    return Err("Literal cannot be 0 in lit_occ_clause".into());
                } else {
                    let num_vars = self
                        .env
                        .formula
                        .ok_or("lit_occ_clause requires a formula")?
                        .num_vars;
                    let v = l.unsigned_abs() as usize;
                    if v == 0 || v > num_vars {
                        return Err("Literal variable out of range in lit_occ_clause".into());
                    }
                    let occ = self.ensure_occ()?;
                    let slice = if l > 0 {
                        &occ.pos_occ[v]
                    } else {
                        &occ.neg_occ[v]
                    };
                    if idx < 0 || idx as usize >= slice.len() {
                        return Err("Occurrence index out of range".into());
                    }
                    let cid = slice[idx as usize] as i64;
                    self.work.tick(1);
                    cid
                }
            } else if word == "binding_len" && self.tail.starts_with('(') {
                self.consume('(')?;
                let name = self.read_binding_arg()?;
                self.consume(')')?;
                self.binding_len_val(&name)?
            } else if word == "binding_lit" && self.tail.starts_with('(') {
                self.consume('(')?;
                let name = self.read_binding_arg()?;
                self.consume(',')?;
                let idx = self.parse(0, depth + 1)?;
                self.consume(')')?;
                self.binding_lit_val(&name, idx)?
            } else if matches!(word, "var" | "lit") && self.tail.starts_with('(') {
                self.consume('(')?;
                let name = self.read_binding_arg()?;
                self.consume(')')?;
                self.binding_scalar(&name, word == "lit")?
            } else if matches!(word, "lit_var" | "lit_sign" | "abs" | "isqrt" | "hash")
                && self.tail.starts_with('(')
            {
                self.consume('(')?;
                let a = self.parse(0, depth + 1)?;
                self.consume(')')?;
                if self.validate_only {
                    0
                } else {
                    self.work.tick(1);
                    match word {
                        "lit_var" | "abs" => a.checked_abs().ok_or("Integer overflow")?,
                        "lit_sign" => a.signum(),
                        "hash" => splitmix64_hash(a),
                        _ => {
                            if a < 0 {
                                return Err("isqrt requires a non-negative integer".into());
                            }
                            isqrt_u64(a as u64) as i64
                        }
                    }
                }
            } else if matches!(word, "min" | "max" | "clamp") && self.tail.starts_with('(') {
                self.consume('(')?;
                let a = self.parse(0, depth + 1)?;
                self.consume(',')?;
                let b = self.parse(0, depth + 1)?;
                self.work.tick(1);
                let result = match word {
                    "min" => a.min(b),
                    "max" => a.max(b),
                    _ => {
                        self.consume(',')?;
                        let c = self.parse(0, depth + 1)?;
                        if !self.validate_only && b > c {
                            return Err("Invalid clamp bounds".into());
                        }
                        if self.validate_only {
                            0
                        } else {
                            a.clamp(b, c)
                        }
                    }
                };
                self.consume(')')?;
                result
            } else if word.starts_with("recent_scc_") && self.tail.starts_with('(') {
                let (window, rest) = self.tail[1..].split_once(')').ok_or("Missing SCC window")?;
                self.tail = rest;
                self.work.tick(1);
                let k = window
                    .trim()
                    .parse::<usize>()
                    .ok()
                    .filter(|k| (1..=32).contains(k))
                    .ok_or("Expected SCC window of 1..32 attempts")?;
                (self.metric)(&format!("{word}({k})"), &mut self.work)?
            } else if matches!(word, "is_2sat" | "is_horn") {
                if self.hook_mode {
                    return Err(format!("{word} is not available inside hooks"));
                }
                if self.validate_only {
                    0
                } else {
                    let f = self
                        .env
                        .formula
                        .ok_or_else(|| format!("{word} requires a formula"))?;
                    let slot = self
                        .env
                        .occ
                        .as_deref_mut()
                        .ok_or("Occurrence cache is unavailable here")?;
                    if slot.is_none() {
                        let built = poly::OccCache::build(f, &mut self.work);
                        *slot = Some(built);
                    }
                    let occ = slot.as_mut().unwrap();
                    self.work.tick(1);
                    let val = match word {
                        "is_2sat" => i64::from(occ.is_2sat),
                        "is_horn" => i64::from(occ.is_horn),
                        _ => unreachable!(),
                    };
                    val
                }
            } else if matches!(word, "num_vars" | "clause_count" | "unit_count") {
                if self.hook_mode {
                    return Err(format!("{word} is not available inside hooks"));
                }
                if self.validate_only {
                    0
                } else {
                    let f = self
                        .env
                        .formula
                        .ok_or_else(|| format!("{word} requires a formula"))?;
                    self.work.tick(1);
                    match word {
                        "num_vars" => f.num_vars as i64,
                        "clause_count" => f.num_clauses() as i64,
                        _ => f.unit_lits.len() as i64,
                    }
                }
            } else if word == "scratch_len" {
                if self.validate_only {
                    0
                } else {
                    let buf = self
                        .env
                        .scratch
                        .as_deref()
                        .ok_or("scratch array is unavailable here")?;
                    self.work.tick(1);
                    buf.len() as i64
                }
            } else if let Some(v) = self.memory.read(word, &mut self.work)? {
                v
            } else if identifier(word) {
                if self.validate_only && self.hook_locals.is_some_and(|set| set.contains(word)) {
                    0
                } else {
                    match self.vars.get(word) {
                        Some(v) => *v,
                        None => (self.metric)(word, &mut self.work)?,
                    }
                }
            } else {
                word.parse::<i64>()
                    .map_err(|_| "Expected signed integer expression")?
            }
        };
        loop {
            self.tail = self.tail.trim_start();
            let (op_code, p, width) = if self.tail.starts_with("<<") {
                (b'L', 4, 2)
            } else if self.tail.starts_with(">>") {
                (b'R', 4, 2)
            } else {
                let Some(op) = self.tail.bytes().next() else {
                    break;
                };
                match op {
                    b'|' => (b'|', 1, 1),
                    b'^' => (b'^', 2, 1),
                    b'&' => (b'&', 3, 1),
                    b'+' | b'-' => (op, 5, 1),
                    b'*' | b'/' | b'%' => (op, 6, 1),
                    _ => break,
                }
            };
            if p < min {
                break;
            }
            self.tail = &self.tail[width..];
            let y = self.parse(p + 1, depth + 1)?;
            self.work.tick(1);
            if self.validate_only {
                x = 0;
            } else {
                x = match op_code {
                    b'|' => x | y,
                    b'^' => x ^ y,
                    b'&' => x & y,
                    b'L' => {
                        if !(0..=63).contains(&y) {
                            return Err("Shift count must be in 0..=63".into());
                        }
                        x.wrapping_shl(y as u32)
                    }
                    b'R' => {
                        if !(0..=63).contains(&y) {
                            return Err("Shift count must be in 0..=63".into());
                        }
                        x.wrapping_shr(y as u32)
                    }
                    b'+' => x
                        .checked_add(y)
                        .ok_or("Integer overflow or division by zero")?,
                    b'-' => x
                        .checked_sub(y)
                        .ok_or("Integer overflow or division by zero")?,
                    b'*' => x
                        .checked_mul(y)
                        .ok_or("Integer overflow or division by zero")?,
                    b'/' => x
                        .checked_div(y)
                        .ok_or("Integer overflow or division by zero")?,
                    _ => x
                        .checked_rem(y)
                        .ok_or("Integer overflow or division by zero")?,
                };
            }
        }
        Ok(x)
    }
}

pub(in crate::pilot) fn validate_expr(
    s: &str,
    locals: &BTreeSet<String>,
    metric_ok: &mut dyn FnMut(&str) -> bool,
) -> Result<(), String> {
    let vars = BTreeMap::new();
    let mem = memory::Memory::default();
    let mut env = EvalEnv::default();
    let mut check = |word: &str, _: &mut Work| -> Result<i64, String> {
        if metric_ok(word) {
            Ok(0)
        } else {
            Err(format!("Unknown integer '{word}'"))
        }
    };
    let mut e = Expr {
        metric: &mut check,
        tail: s,
        vars: &vars,
        memory: &mem,
        env: &mut env,
        work: Work::default(),
        validate_only: true,
        hook_mode: false,
        hook_locals: Some(locals),
    };
    e.parse(0, 0)?;
    if !e.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    Ok(())
}

pub(in crate::pilot) fn value(
    s: &str,
    vars: &BTreeMap<String, i64>,
    memory: &memory::Memory,
    w: &mut Work,
) -> Result<i64, String> {
    let mut env = EvalEnv::default();
    value_in(s, vars, memory, &mut env, w, &mut unknown)
}

pub(in crate::pilot) fn unknown(word: &str, _: &mut Work) -> Result<i64, String> {
    Err(format!("Unknown integer '{word}'"))
}

pub(in crate::pilot) fn value_in(
    s: &str,
    vars: &BTreeMap<String, i64>,
    memory: &memory::Memory,
    env: &mut EvalEnv<'_>,
    w: &mut Work,
    metric: &mut dyn FnMut(&str, &mut Work) -> Result<i64, String>,
) -> Result<i64, String> {
    let hook_mode = env.is_hook;
    let mut e = Expr {
        metric,
        tail: s,
        vars,
        memory,
        env,
        work: Work::default(),
        validate_only: false,
        hook_mode,
        hook_locals: None,
    };
    let result = e.parse(0, 0);
    *w += e.work;
    let x = result?;
    if !e.tail.is_empty() {
        return Err("Unexpected register expression suffix".into());
    }
    Ok(x)
}

#[derive(Clone, Default)]
pub(in crate::pilot) struct Bulk {
    pub fuel: usize,
    pub remaining: Option<u64>,
    pub interrupted: Option<Work>,
}

impl Program {
    pub(super) fn control_bill(&mut self, ctx: &Context, label: &str, ticks: u64) {
        if self.in_hook() { return; }
        self.selector_cache.profile.bill(
            label,
            &self.selector_cache.owner,
            Work::new(ticks),
            &mut self.selector_cost,
            false,
        );
        let mut spent = ctx.prior.work;
        spent += self.work;
        self.check_budget(ctx, &spent);
    }

    pub(super) fn bill_work(&mut self, ctx: &Context, label: &str, w: Work) {
        if self.in_hook() { self.work += w; return; }
        self.selector_cache.profile.bill(
            label,
            &self.selector_cache.owner,
            w,
            &mut self.selector_cost,
            false,
        );
        let mut spent = ctx.prior.work;
        spent += self.work;
        self.check_budget(ctx, &spent);
    }

    pub(super) fn validate(&mut self, key: &str, w: &mut Work) -> Result<bool, String> {
        w.tick(1);
        let cached = self.validated.get(key).copied();
        let alive = if let Some(value) = cached {
            value
        } else {
            let targets = if let Some(b) = self.bindings.get(key) {
                b.value.as_ref().map(|v| v.operands("active"))
            } else {
                Some(vec![key.parse::<i64>().map_err(|_| {
                    format!("Unknown binding '{key}' in active check")
                })?])
            };
            let value = targets.is_some_and(|ls| {
                w.tick(ls.len() as u64);
                live(&self.formula, &ls, w)
            });
            self.validated.insert(key.into(), value);
            value
        };
        self.selector_cache.profile.bill(
            "active",
            &self.selector_cache.owner,
            *w,
            &mut self.selector_cost,
            cached.is_some(),
        );
        Ok(alive)
    }

    pub(super) fn integer(&mut self, ctx: &Context, s: &str) -> Result<i64, String> {
        if self.in_hook() { return self.integer_hook(s); }
        let mut w = Work::default();
        let x = {
            let formula = &self.formula;
            let metrics = &self.metrics;
            let scc_history = &self.scc_history;
            let probes = &self.probes;
            let rows = &self.selector_cache.profile.rows;
            let work = self.work;
            let selector_cost = self.selector_cost;
            let graph_node = self.graph_node;
            let graph_cost = self.graph_cost;
            let mut metric_fn = |word: &str, mw: &mut Work| -> Result<i64, String> {
                eval_exact_int_metric(
                    ctx,
                    formula,
                    metrics,
                    scc_history,
                    probes,
                    rows,
                    work,
                    selector_cost,
                    graph_node,
                    graph_cost,
                    word,
                    mw,
                )
            };
            let mut env = EvalEnv {
                formula: (!self.in_hook()).then_some(formula),
                ranges: Some(&self.ranges),
                occ: Some(&mut self.occ_cache),
                bindings: Some(&self.bindings),
                scratch: Some(&mut self.scratch),
                extra: Some(&mut self.extra),
                fuel: (self.fuel, self.compute_fuel),
                is_probe: self.mode == ExecMode::Probe,
                is_hook: self.mode == ExecMode::Hook,
                bulk: Some(&mut self.bulk),
            };
            value_in(
                s,
                self.integers.values(),
                &self.memory,
                &mut env,
                &mut w,
                &mut metric_fn,
            )
        };
        self.bill_work(ctx, "integer", w);
        x
    }

    pub(super) fn interpolate(&mut self, ctx: &Context, mut s: &str) -> Result<String, String> {
        let mut out = String::new();
        while let Some((a, b)) = s.split_once('{') {
            let (expr, tail) = b.split_once('}').ok_or("Missing '}' in target")?;
            let x = self.integer(ctx, expr)?;
            if self.stopped {
                return Ok(out);
            }
            out.push_str(a);
            out.push_str(&x.to_string());
            s = tail;
        }
        out.push_str(s);
        Ok(out)
    }

    pub(super) fn exec_int(
        &mut self,
        ctx: &Context,
        name: &str,
        expr: &str,
    ) -> Result<(), StepError> {
        if self.loop_vars.contains(name) {
            return Err(format!("Cannot overwrite active loop variable '{name}'").into());
        }
        if self.integers.is_declared_in_current_scope(name) {
            return Err(format!(
                "Integer '{name}' is already declared in this scope; use 'set {name} = ...' to update it"
            )
            .into());
        }
        let x = self.integer(ctx, expr)?;
        if self.stopped {
            return Ok(());
        }
        // Registers and constant aliases have no storage cost. Preserve
        // statement counts in the profile and fuel even for zero-cost moves.
        self.control_bill(ctx, "int", 0);
        if !self.stopped {
            self.integers.declare(name, x)?;
        }
        Ok(())
    }

    pub(super) fn exec_set_local(
        &mut self,
        ctx: &Context,
        name: &str,
        expr: &str,
    ) -> Result<(), StepError> {
        if self.loop_vars.contains(name) {
            return Err(format!("Cannot overwrite active loop variable '{name}'").into());
        }
        if !self.integers.contains_key(name) {
            return Err(format!(
                "Unknown local integer '{name}' (declare it first with 'int {name} = ...')"
            )
            .into());
        }
        let x = self.integer(ctx, expr)?;
        if self.stopped {
            return Ok(());
        }
        self.control_bill(ctx, "set", 0);
        if !self.stopped {
            self.integers.assign(name, x)?;
        }
        Ok(())
    }

    pub(super) fn exec_for(
        &mut self,
        ctx: &Context,
        name: &str,
        lo: &str,
        hi: &str,
        body: &[ast::Stmt],
        depth: usize,
    ) -> Result<(), StepError> {
        if self.loop_vars.contains(name) {
            return Err(
                format!("Loop variable '{name}' already bound by an enclosing loop").into(),
            );
        }
        let active;
        let iter: Box<dyn Iterator<Item = i64> + '_> = if lo.is_empty() && hi.is_empty() {
            let mut w = Work::default();
            active = self.extra.active(&self.formula, &mut w);
            self.bill_work(ctx, "for-active", w);
            Box::new(active.iter().copied())
        } else {
            let lo = self.integer(ctx, lo)?;
            if self.stopped {
                return Ok(());
            }
            let hi = self.integer(ctx, hi)?;
            if hi >= lo && hi.abs_diff(lo) >= MAX_FOR_ITERS {
                return Err(format!("Expected at most {MAX_FOR_ITERS} loop iterations").into());
            }
            Box::new(lo..=hi)
        };
        if self.stopped {
            return Ok(());
        }
        if !lo.is_empty() {
            self.ranges.insert(name.to_owned());
        }
        // A fresh traversal must open its first body, even on a one-row formula.
        self.extra.cursor = None;
        self.loop_vars.insert(name.to_owned());
        self.loop_depth += 1;
        for i in iter {
            if self.in_hook() {
                self.fuel = self.fuel.checked_sub(1).ok_or("Hook exceeded 65536 operations")?;
                self.compute_fuel = self.fuel;
                self.work.tick(1);
            }
            self.control_bill(ctx, "for", 1);
            if self.stopped {
                break;
            }
            self.integers.push();
            let result = match self.integers.declare(name, i) {
                Ok(()) => self.execute_stmts(ctx, body, depth),
                Err(e) => Err(e.into()),
            };
            self.integers.pop();
            if let Err(e) = result {
                self.loop_depth -= 1;
                self.ranges.remove(name);
                self.loop_vars.remove(name);
                return Err(e);
            }
            match self.flow {
                Some(ControlExit::Break) => {
                    self.flow = None;
                    break;
                }
                Some(ControlExit::Continue) => {
                    self.flow = None;
                }
                _ => {}
            }
            if self.flow.is_some() {
                break;
            }
            if self.stopped
                || self.terminal.is_some()
                || self.branch.is_some()
                || self.finish.is_some()
                || self.restart
            {
                break;
            }
        }
        self.loop_depth -= 1;
        self.extra.cursor = None;
        self.ranges.remove(name);
        self.loop_vars.remove(name);
        Ok(())
    }

    pub(super) fn exec_chain(
        &mut self,
        ctx: &Context,
        args: &str,
        depth: usize,
    ) -> Result<(), StepError> {
        self.chain(ctx, args, depth)
    }

    // At each stage discard the leading row and column. Remove excess
    // alternatives by individual swaps before the final <=8 comparisons.
    fn chain(&mut self, ctx: &Context, args: &str, depth: usize) -> Result<(), StepError> {
        let mut args = args.split_whitespace().peekable();
        if args.peek() == Some(&"mode=compact") {
            args.next();
        }
        let (rows, stride) = args
            .next()
            .and_then(|s| s.strip_prefix("blocks="))
            .and_then(|s| s.split_once('x'))
            .ok_or("Expected sym-chain blocks=COUNTxSTRIDE [leave=N] A:B:...")?;
        let positive = |s: &str| {
            s.parse::<usize>()
                .ok()
                .filter(|&v| v > 0)
                .ok_or("Expected positive chain value")
        };
        let rows = positive(rows)?;
        let stride = positive(stride)?;
        let leave = if let Some(s) = args.peek().and_then(|s| s.strip_prefix("leave=")) {
            let n = positive(s)?;
            args.next();
            n
        } else {
            3
        };
        let cycle = args.next().ok_or("Missing chain cycle")?;
        if args.next().is_some() {
            return Err("Expected one chain cycle".into());
        }
        if rows > self.formula.num_vars / stride {
            return Err("Invalid chain dimensions".into());
        }
        // Check dimensions and instruction bound before allocating a range.
        let ids: Vec<usize> = if let Some((start, end)) = cycle.split_once("..") {
            let start = positive(start)?;
            let end = positive(end)?;
            if start > end || end > stride || end - start >= 4096 {
                return Err("Expected an ascending range within the first block (max 4096)".into());
            }
            (start..=end).collect()
        } else {
            let mut ids = Vec::new();
            for token in cycle.split(':') {
                let v = positive(token)?;
                if v > stride || ids.len() >= stride || ids.len() >= 4096 {
                    return Err("Cycle must fit first block (max 4096)".into());
                }
                ids.push(v);
            }
            ids
        };
        let mut seen = std::collections::BTreeSet::new();
        if ids.iter().any(|&v| !seen.insert(v)) {
            return Err("Duplicate chain target".into());
        }
        let k = ids.len();
        if k <= leave || k - leave > rows {
            return Err("Invalid chain dimensions or leave count".into());
        }
        self.control_bill(ctx, "sym-chain", 1 + k as u64);
        for i in 0..k - leave {
            let base = i * stride;
            let mut j = i + 1;
            while j < k {
                if self.stopped || self.terminal.is_some() {
                    return Ok(());
                }
                let end = if k - j > 8 { j + 1 } else { k };
                let mut step = format!(
                    "sym-break mode=compact prefix={} blocks={}x{} {}",
                    end - j,
                    rows - i,
                    stride,
                    base + ids[i]
                );
                for v in &ids[j..end] {
                    step.push_str(&format!(":{}", base + v));
                }
                self.control_bill(ctx, "sym-chain", 1 + (end - j) as u64);
                if self.stopped {
                    return Ok(());
                }
                self.execute(ctx, &step, depth + 1)?;
                j = end;
            }
            if self.stopped || self.terminal.is_some() {
                break;
            }
            self.execute(ctx, "pass t0", depth + 1)?;
        }
        Ok(())
    }
}
