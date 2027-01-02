//! Local closure escape analysis for scalar replacement (`#2534`).
//!
//! A local lambda bound in a `Block` (`let f = \...` or non-recursive `fun f`)
//! is non-escaping when every occurrence of `f` in its lexical scope is strictly
//! the head of a saturated application `f(a0, ..., a_{n-1})`. Non-escaping closures
//! are lowered to direct internal LLVM functions receiving captures in registers
//! instead of allocating `TAG_CLOSURE` environments on the Perceus heap.

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt};

use super::numeric::LlvmVal;
use super::pattern::collect_pat_binders;
use super::types::LlvmType;

/// Metadata for a scalar-replaced (non-escaping) local closure lifted to a direct
/// internal LLVM function `@<llvm_name>(captures..., params...)`.
#[derive(Debug, Clone)]
pub struct DirectClosure {
    pub llvm_name: String,
    /// Captured outer local names and their LLVM types (passed as leading parameters).
    pub captures: Vec<(String, LlvmType)>,
    /// Formal parameter types of the closure itself.
    pub param_tys: Vec<LlvmType>,
    /// Return type of the lifted function.
    pub ret_ty: LlvmType,
    /// Whether the lifted closure body may raise a synchronous typed error on `wasm32`.
    pub may_fail: bool,
}

/// Returns `true` if `name` (bound with arity `arity`) may escape across `rest_stmts`
/// and `tail`, or is ever referenced in any non-saturated-call position.
#[must_use]
pub fn closure_escapes_in_block(
    name: &str,
    arity: usize,
    rest_stmts: &[SpecStmt],
    tail: &SpecExpr,
) -> bool {
    for stmt in rest_stmts {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                if expr_escapes(value, name, arity) {
                    return true;
                }
                let mut binders = Vec::new();
                collect_pat_binders(pat, &mut binders);
                if binders.contains(&name) {
                    return false;
                }
            }
            SpecStmt::Var {
                name: var_name,
                value,
                ..
            } => {
                if expr_escapes(value, name, arity) {
                    return true;
                }
                if var_name == name {
                    return false;
                }
            }
            SpecStmt::Assign(target, value) => {
                if target == name || expr_escapes(value, name, arity) {
                    return true;
                }
            }
            SpecStmt::Expr(value) => {
                if expr_escapes(value, name, arity) {
                    return true;
                }
            }
            SpecStmt::Fun {
                name: fn_name,
                rec,
                value,
                ..
            } => {
                if *rec && fn_name == name {
                    return false;
                }
                if expr_escapes(value, name, arity) {
                    return true;
                }
                if fn_name == name {
                    return false;
                }
            }
        }
    }
    expr_escapes(tail, name, arity)
}

#[expect(
    clippy::too_many_lines,
    reason = "AST escape walk across all SpecExprKind variants"
)]
fn expr_escapes(expr: &SpecExpr, name: &str, arity: usize) -> bool {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) => n == name,
        SpecExprKind::App { .. } => {
            let mut args = Vec::new();
            let mut head = expr;
            while let SpecExprKind::App { func, arg, .. } = &head.kind {
                args.push(arg.as_ref());
                head = func.as_ref();
            }
            // A saturated direct call to `name` does NOT escape `name` (unless `name`
            // also appears escaping inside one of the argument expressions).
            if matches!(&head.kind, SpecExprKind::Local(n) if n == name) && args.len() == arity {
                return args.iter().any(|a| expr_escapes(a, name, arity));
            }
            expr_escapes(head, name, arity) || args.iter().any(|a| expr_escapes(a, name, arity))
        }
        SpecExprKind::Block(stmts, tail) => closure_escapes_in_block(name, arity, stmts, tail),
        SpecExprKind::If(c, t, e) => {
            expr_escapes(c, name, arity)
                || expr_escapes(t, name, arity)
                || expr_escapes(e, name, arity)
        }
        SpecExprKind::Match(scrut, arms) => {
            if expr_escapes(scrut, name, arity) {
                return true;
            }
            for arm in arms {
                let mut binders = Vec::new();
                collect_pat_binders(&arm.pat, &mut binders);
                if binders.contains(&name) {
                    continue;
                }
                if arm
                    .guard
                    .as_ref()
                    .is_some_and(|g| expr_escapes(g, name, arity))
                {
                    return true;
                }
                if expr_escapes(&arm.body, name, arity) {
                    return true;
                }
            }
            false
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            expr_escapes(l, name, arity) || expr_escapes(r, name, arity)
        }
        SpecExprKind::Within(owner, e) => owner == name || expr_escapes(e, name, arity),
        SpecExprKind::Task(e) => expr_mentions_any(e, name),
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Generate { body: e, .. } => expr_escapes(e, name, arity),
        SpecExprKind::Loop { condition, body } => {
            expr_escapes(condition, name, arity) || expr_escapes(body, name, arity)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_escapes(c, name, arity))
                || expr_escapes(body, name, arity)
        }
        SpecExprKind::LoopExit { value, .. } => {
            value.as_ref().is_some_and(|v| expr_escapes(v, name, arity))
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            es.iter().any(|e| expr_escapes(e, name, arity))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            fields.iter().any(|(_, e)| expr_escapes(e, name, arity))
        }
        SpecExprKind::Storage(_, args, _) => args.iter().any(|a| expr_escapes(a, name, arity)),
        SpecExprKind::Handle(h) => {
            // Conservatively treat any mention inside a handler body or arm as escaping
            // unless it is purely an inlineable scalar tail arm; rejecting here keeps
            // lifetime across suspension sound.
            expr_escapes(&h.body, name, arity)
                || h.ret.as_ref().is_some_and(|r| expr_escapes(r, name, arity))
                || h.effects.iter().any(|eff| {
                    eff.operations
                        .iter()
                        .any(|op| expr_escapes(&op.function, name, arity))
                })
                || h.errors.iter().any(|a| expr_escapes(&a.body, name, arity))
        }
        SpecExprKind::Lambda { params, body } => {
            // A nested lambda might itself escape and capture `name`: treat any free
            // reference to `name` inside a nested lambda as escaping!
            let mut shadowed = false;
            for p in params {
                let mut binders = Vec::new();
                collect_pat_binders(&p.pat, &mut binders);
                if binders.contains(&name) {
                    shadowed = true;
                    break;
                }
            }
            if shadowed {
                false
            } else {
                expr_mentions_any(body, name)
            }
        }
        _ => false,
    }
}

/// Checks if `name` appears anywhere free inside `expr` (used for nested lambdas).
#[expect(
    clippy::too_many_lines,
    reason = "AST free-variable mention walk across all SpecExprKind variants"
)]
fn expr_mentions_any(expr: &SpecExpr, name: &str) -> bool {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) => n == name,
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg)
        | SpecExprKind::WithOwnerEvidence(func, arg) => {
            expr_mentions_any(func, name) || expr_mentions_any(arg, name)
        }
        SpecExprKind::Within(owner, e) => owner == name || expr_mentions_any(e, name),
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Generate { body: e, .. } => expr_mentions_any(e, name),
        SpecExprKind::If(c, t, e) => {
            expr_mentions_any(c, name) || expr_mentions_any(t, name) || expr_mentions_any(e, name)
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        if expr_mentions_any(value, name) {
                            return true;
                        }
                        let mut binders = Vec::new();
                        collect_pat_binders(pat, &mut binders);
                        if binders.contains(&name) {
                            return false;
                        }
                    }
                    SpecStmt::Var {
                        name: vn, value, ..
                    } => {
                        if expr_mentions_any(value, name) {
                            return true;
                        }
                        if vn == name {
                            return false;
                        }
                    }
                    SpecStmt::Assign(t, value) => {
                        if t == name || expr_mentions_any(value, name) {
                            return true;
                        }
                    }
                    SpecStmt::Expr(v) => {
                        if expr_mentions_any(v, name) {
                            return true;
                        }
                    }
                    SpecStmt::Fun {
                        name: fn_name,
                        value,
                        ..
                    } => {
                        if expr_mentions_any(value, name) {
                            return true;
                        }
                        if fn_name == name {
                            return false;
                        }
                    }
                }
            }
            expr_mentions_any(tail, name)
        }
        SpecExprKind::Match(scrut, arms) => {
            expr_mentions_any(scrut, name)
                || arms.iter().any(|arm| {
                    let mut binders = Vec::new();
                    collect_pat_binders(&arm.pat, &mut binders);
                    if binders.contains(&name) {
                        return false;
                    }
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| expr_mentions_any(g, name))
                        || expr_mentions_any(&arm.body, name)
                })
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            es.iter().any(|e| expr_mentions_any(e, name))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            fields.iter().any(|(_, e)| expr_mentions_any(e, name))
        }
        SpecExprKind::Lambda { params, body } => {
            for p in params {
                let mut binders = Vec::new();
                collect_pat_binders(&p.pat, &mut binders);
                if binders.contains(&name) {
                    return false;
                }
            }
            expr_mentions_any(body, name)
        }
        SpecExprKind::Loop { condition, body } => {
            expr_mentions_any(condition, name) || expr_mentions_any(body, name)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_mentions_any(c, name))
                || expr_mentions_any(body, name)
        }
        SpecExprKind::LoopExit { value, .. } => {
            value.as_ref().is_some_and(|v| expr_mentions_any(v, name))
        }
        SpecExprKind::Storage(_, args, _) => args.iter().any(|a| expr_mentions_any(a, name)),
        SpecExprKind::Handle(h) => {
            expr_mentions_any(&h.body, name)
                || h.ret.as_ref().is_some_and(|r| expr_mentions_any(r, name))
                || h.effects.iter().any(|ef| {
                    ef.operations
                        .iter()
                        .any(|op| expr_mentions_any(&op.function, name))
                })
                || h.errors.iter().any(|a| expr_mentions_any(&a.body, name))
        }
        _ => false,
    }
}

/// Checks whether a local capture can be passed by value to a scalar-replaced closure.
#[must_use]
pub fn can_capture_directly(val: &LlvmVal) -> bool {
    // Both scalars, unboxed aggregates, and RC pointers can be passed directly as
    // leading arguments; ownership tracking ensures managed captures stay live.
    !val.repr.is_empty()
}
