//! A session and its checkpoints carry the same immutable policy definitions.
//! Compiled code is disposable and never part of the checkpoint format.
use super::*;
use std::cell::RefCell;

#[derive(Clone, Debug)]
pub(in crate::pilot) struct Function {
    pub params: Vec<String>,
    pub body: control::ExprAst,
    pub source: String,
}
pub(in crate::pilot) type FnDefs = BTreeMap<String, Function>;

type CacheKey = String;
#[derive(Default, Debug)]
pub(in crate::pilot) struct Macros {
    pub definitions: BTreeMap<String, String>,
    pub fns: FnDefs,
    compiled: RefCell<BTreeMap<CacheKey, ast::Code>>,
    expressions: RefCell<BTreeMap<String, Arc<control::ExprAst>>>,
}
impl Clone for Macros {
    fn clone(&self) -> Self {
        Self {
            definitions: self.definitions.clone(),
            fns: self.fns.clone(),
            ..Default::default()
        }
    }
}
impl std::ops::Deref for Macros {
    type Target = BTreeMap<String, String>;
    fn deref(&self) -> &Self::Target {
        &self.definitions
    }
}
impl<const N: usize> From<[(String, String); N]> for Macros {
    fn from(pairs: [(String, String); N]) -> Self {
        Self {
            definitions: pairs.into(),
            ..Default::default()
        }
    }
}
impl Macros {
    // A replacement coexists with the previous value until validation completes.
    // Include a fixed header for short definitions so entry count is bounded too.
    pub(in crate::pilot) fn admit_definition(&self, payload: usize) -> Result<(), String> {
        let requested = self
            .definitions
            .iter()
            .map(|(k, v)| 64 + k.len() + v.len())
            .chain(self.fns.values().map(|f| 64 + f.source.len()))
            .fold(payload.saturating_add(64), usize::saturating_add);
        if requested > 8_388_608 {
            return Err(format!(
                "Policy storage requested {requested} bytes, available 8388608"
            ));
        }
        Ok(())
    }
    pub fn new() -> Self {
        Self::default()
    }
    // Source and visible local names determine the parse, even after redefinition.
    pub(super) fn compile(
        &self,
        name: &str,
        body: &str,
        locals: &BTreeSet<String>,
    ) -> Result<ast::Code, String> {
        if !locals.is_empty() {
            // A visible-name set may be much larger than the interpolated instruction.
            return Ok(Arc::new(ast::parse_seq_with_locals(body, locals)?));
        }
        if body.len() + name.len() + 1 > 1_048_576 {
            return Ok(Arc::new(ast::parse_seq_with_locals(body, locals)?));
        }
        let key = format!("{name}\0{body}");
        if let Some(hit) = self.compiled.borrow().get(&key) {
            return Ok(hit.clone());
        }
        let code = Arc::new(ast::parse_seq_with_locals(body, locals)?);
        let mut cache = self.compiled.borrow_mut();
        if cache.len() >= 1024
            || cache.keys().map(String::len).sum::<usize>() + key.len() > 1_048_576
        {
            cache.clear()
        }
        cache.insert(key, code.clone());
        Ok(code)
    }
    pub(in crate::pilot) fn expression(
        &self,
        source: &str,
    ) -> Result<Arc<control::ExprAst>, String> {
        if let Some(hit) = self.expressions.borrow().get(source) {
            return Ok(hit.clone());
        }
        let expr = Arc::new(control::parse_expr(source)?);
        let mut cache = self.expressions.borrow_mut();
        if cache.len() >= 1024
            || cache.keys().map(String::len).sum::<usize>() + source.len() > 1_048_576
        {
            cache.clear()
        }
        cache.insert(source.into(), expr.clone());
        Ok(expr)
    }
    pub fn define_fn(&mut self, source: &str) -> Result<String, String> {
        if source.len() > 1_048_576 {
            return Err(format!(
                "Function requested {} source bytes, available 1048576",
                source.len()
            ));
        }
        self.admit_definition(source.len())?;
        let (sig, body) = source
            .split_once('=')
            .ok_or("Expected fn NAME(params) = expression")?;
        let (name, params) = sig
            .trim()
            .strip_suffix(')')
            .and_then(|s| s.split_once('('))
            .ok_or("Expected fn NAME(params) = expression")?;
        let name = name.trim();
        if !ast::is_valid_let_name(name)
            || !control::identifier(name)
            || control::builtin(name)
            || is_known_metric(name)
            || is_dsl_metric_expr(name)
            || matches!(name, "misses" | "fallback_rate")
            || matches!(
                name,
                "fn" | "fns"
                    | "macro"
                    | "macros"
                    | "for"
                    | "split"
                    | "solve"
                    | "leaf"
                    | "rec"
                    | "probe"
                    | "scratch"
                    | "table"
                    | "path"
                    | "search"
                    | "scratch_len"
                    | "num_vars"
                    | "unit_count"
                    | "clause_count"
                    | "candidate_unsat"
                    | "is_horn"
                    | "is_2sat"
                    | "restart"
                    | "factor"
                    | "choicesplit"
                    | "eqsplit"
                    | "xorsplit"
                    | "clausesplit"
                    | "cubesplit"
            )
        {
            return Err(format!("Invalid or reserved function name '{name}'"));
        }
        let mut names = BTreeSet::new();
        let mut formals = Vec::new();
        if !params.trim().is_empty() {
            for p in params.split(',').map(str::trim) {
                if !control::identifier(p) || !names.insert(p.to_owned()) {
                    return Err("Expected distinct parameter identifiers".into());
                }
                formals.push(p.to_owned());
            }
        }
        let ast = control::parse_expr(body)?;
        control::validate_ast(&ast, &names, &mut is_known_metric)?;
        self.fns.insert(
            name.into(),
            Function {
                params: formals,
                body: ast,
                source: source.trim().to_owned(),
            },
        );
        Ok(source.trim().into())
    }
}
