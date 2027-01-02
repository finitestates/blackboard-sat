//! Shared dispatch for computational control flow in nodes, probes and hooks.
use super::*;

pub(super) trait FlowRunner {
    type Error;
    fn declare(&mut self, name: &str, expr: &control::ExprAst) -> Result<(), Self::Error>;
    fn assign(&mut self, args: &str, rhs: &control::ExprAst) -> Result<(), Self::Error>;
    fn clear(&mut self) -> Result<(), Self::Error>;
    fn attempt(&mut self, primary: usize, fallback: usize) -> Result<(), Self::Error>;
    fn scope(&mut self, body: usize) -> Result<(), Self::Error>;
    fn test(&mut self, cond: &ast::IfCond) -> Result<bool, Self::Error>;
    fn count(&mut self, expr: &ast::Count) -> Result<i64, Self::Error>;
    fn exit_negative_count(&mut self) -> Result<(), Self::Error>;
    fn range(
        &mut self,
        name: &str,
        bounds: &ast::ForBounds,
        body: usize,
    ) -> Result<(), Self::Error>;
    fn repeat(
        &mut self,
        body: usize,
        cond: Option<&CondExpr>,
        count: Option<i64>,
    ) -> Result<(), Self::Error>;
    fn exit(&mut self, flow: ControlExit) -> Result<(), Self::Error>;
}

// A braced arm can contain additional single-statement block wrappers.
pub(super) fn record_guard(code: &ast::Code, stmt: &ast::Stmt, mut yes: usize, taken: bool) {
    loop {
        match code[yes].as_slice() {
            [ast::Stmt::Block(inner)] => yes = *inner,
            [ast::Stmt::Solve { leaf: true }] => return,
            _ => break,
        }
    }
    harness::record_branch(std::ptr::from_ref(stmt) as usize, taken);
}

pub(super) fn dispatch<R: FlowRunner>(
    runner: &mut R,
    stmt: &ast::Stmt,
    code: &ast::Code,
) -> Result<bool, R::Error> {
    match stmt {
        ast::Stmt::Int { name, expr } => runner.declare(name, expr)?,
        ast::Stmt::Set { args, rhs } => runner.assign(args, rhs)?,
        ast::Stmt::ClearScratch => runner.clear()?,
        ast::Stmt::Try { primary, fallback } => runner.attempt(*primary, *fallback)?,
        ast::Stmt::Block(body) => runner.scope(*body)?,
        ast::Stmt::If { cond, yes, no } => {
            let taken = runner.test(cond)?;
            record_guard(code, stmt, *yes, taken);
            if taken {
                runner.scope(*yes)?;
            } else if let Some(no) = no {
                runner.scope(*no)?;
            }
        }
        ast::Stmt::For { name, bounds, body } => runner.range(name, bounds, *body)?,
        ast::Stmt::Repeat { count, body } => {
            let count = runner.count(count)?;
            if count < 0 {
                runner.exit_negative_count()?;
            } else {
                runner.repeat(*body, None, Some(count))?;
            }
        }
        ast::Stmt::While { cond, body } => runner.repeat(*body, Some(cond), None)?,
        ast::Stmt::Loop(body) => runner.repeat(*body, None, None)?,
        ast::Stmt::Break => runner.exit(ControlExit::Break)?,
        ast::Stmt::Continue => runner.exit(ControlExit::Continue)?,
        ast::Stmt::Return => runner.exit(ControlExit::Return)?,
        _ => return Ok(false),
    }
    Ok(true)
}
