//! Non-local `LoopExit` AST scanner used to keep ordinary loops zero-overhead.

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt};

/// Returns `true` if `expr` contains a matching `LoopExit`.
///
/// When `target_id` is `Some(id)`, matches only exits targeting `id` that cross
/// at least one closure, `Task`, `Handle`, or iterable `for` boundary.
/// When `target_id` is `None`, matches any `LoopExit` anywhere inside `expr`.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind AST walk for non-local loop exit detection"
)]
pub(super) fn expr_has_loop_exit(expr: &SpecExpr, target_id: Option<&str>, crossed: bool) -> bool {
    match &expr.kind {
        SpecExprKind::LoopExit { id, value } => {
            let hit = match target_id {
                Some(t) => crossed && id == t,
                None => true,
            };
            hit || value
                .as_deref()
                .is_some_and(|v| expr_has_loop_exit(v, target_id, crossed))
        }
        SpecExprKind::Lambda { body, .. }
        | SpecExprKind::Abstract(_, body)
        | SpecExprKind::Task(body)
        | SpecExprKind::Generate { body, .. } => expr_has_loop_exit(body, target_id, true),
        SpecExprKind::Handle(h) => {
            expr_has_loop_exit(&h.body, target_id, true)
                || h.ret
                    .as_ref()
                    .is_some_and(|r| expr_has_loop_exit(r, target_id, crossed))
                || h.errors
                    .iter()
                    .any(|a| expr_has_loop_exit(&a.body, target_id, crossed))
                || h.effects.iter().any(|ef| {
                    ef.operations
                        .iter()
                        .any(|op| expr_has_loop_exit(&op.function, target_id, true))
                })
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| {
                let v = match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                expr_has_loop_exit(v, target_id, crossed)
            }) || expr_has_loop_exit(tail, target_id, crossed)
        }
        SpecExprKind::If(c, t, e) => {
            expr_has_loop_exit(c, target_id, crossed)
                || expr_has_loop_exit(t, target_id, crossed)
                || expr_has_loop_exit(e, target_id, crossed)
        }
        SpecExprKind::Match(s, arms) => {
            expr_has_loop_exit(s, target_id, crossed)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_has_loop_exit(g, target_id, crossed))
                        || expr_has_loop_exit(&a.body, target_id, crossed)
                })
        }
        SpecExprKind::App { func, arg, .. } => {
            expr_has_loop_exit(func, target_id, crossed)
                || expr_has_loop_exit(arg, target_id, crossed)
        }
        SpecExprKind::Binary(_, l, r) => {
            expr_has_loop_exit(l, target_id, crossed) || expr_has_loop_exit(r, target_id, crossed)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => expr_has_loop_exit(e, target_id, crossed),
        SpecExprKind::List(es) | SpecExprKind::Tuple(es) | SpecExprKind::Storage(_, es, _) => {
            es.iter().any(|e| expr_has_loop_exit(e, target_id, crossed))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => fields
            .iter()
            .any(|(_, e)| expr_has_loop_exit(e, target_id, crossed)),
        SpecExprKind::Loop { condition, body } => {
            expr_has_loop_exit(condition, target_id, crossed)
                || expr_has_loop_exit(body, target_id, crossed)
        }
        SpecExprKind::ControlLoop {
            condition,
            body,
            iterable,
            ..
        } => {
            let next_c = crossed || *iterable;
            condition
                .as_deref()
                .is_some_and(|c| expr_has_loop_exit(c, target_id, next_c))
                || expr_has_loop_exit(body, target_id, next_c)
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            stop.as_deref()
                .is_some_and(|s| expr_has_loop_exit(s, target_id, crossed))
                || expr_has_loop_exit(source, target_id, crossed)
                || expr_has_loop_exit(body, target_id, crossed)
        }
        _ => false,
    }
}
