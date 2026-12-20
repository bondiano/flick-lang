//! Structured single-level loop analysis for direct native `break`/`continue`
//! emission in Go and JS backends (`#2249`).

use flick_ir::{Expr, ExprKind, Lit, Stmt};

/// Classification of a single-level `ControlLoop` eligible for direct native
/// `break` and `continue` emission without `$loop` / `$loop$step` flags.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirectLoop {
    /// Whether at least one `break` targeting this loop carries a non-unit
    /// payload expression (`LoopExit { id, value: Some(v) }` with `v != ()`).
    pub has_value_break: bool,
}

/// Returns `Some(DirectLoop)` when a `ControlLoop` can be lowered directly to
/// native `for`/`while` + `break`/`continue` without completion flags:
/// - not an iterable `for x <- xs` loop,
/// - no `Stmt::Assign` / `Var` / `Local` reference to `id`, `{id}$step`, or
///   `{id}$result` (which an enclosing fallback `loops::lower` injects when an
///   outer loop exits across this loop),
/// - no `LoopExit` targeting `id` inside `condition`,
/// - every `LoopExit` targeting `id` in `body` appears strictly in statement /
///   branch / match-arm position without crossing nested loops, closures,
///   effect handlers (`try`/`scope`/`defer`/`provide`), `Within`,
///   `WithOwnerEvidence`, or expression operands,
/// - `while`-style loops (`condition.is_some()`) never break with a non-unit value.
#[must_use]
pub fn direct_loop(
    id: &str,
    condition: Option<&Expr>,
    body: &Expr,
    iterable: bool,
) -> Option<DirectLoop> {
    if iterable {
        return None;
    }
    let flags = FlagNames::new(id);
    if let Some(cond) = condition
        && !no_exit_or_flag(cond, &flags)
    {
        return None;
    }
    let mut has_value_break = false;
    if !walk_stmt_pos(body, &flags, &mut has_value_break) {
        return None;
    }
    if condition.is_some() && has_value_break {
        return None;
    }
    Some(DirectLoop { has_value_break })
}

struct FlagNames<'a> {
    id: &'a str,
    step: String,
    result: String,
}

impl<'a> FlagNames<'a> {
    fn new(id: &'a str) -> Self {
        Self {
            id,
            step: format!("{id}$step"),
            result: format!("{id}$result"),
        }
    }

    fn matches(&self, name: &str) -> bool {
        name == self.id || name == self.step || name == self.result
    }
}

fn no_exit_or_flag(e: &Expr, flags: &FlagNames<'_>) -> bool {
    match &e.kind {
        ExprKind::LoopExit { id, .. } if id == flags.id => return false,
        ExprKind::Var(name) | ExprKind::Local(name) if flags.matches(name) => return false,
        ExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                if !stmt_no_exit_or_flag(stmt, flags) {
                    return false;
                }
            }
            return no_exit_or_flag(tail, flags);
        }
        _ => {}
    }
    let mut ok = true;
    e.each_child(&mut |child| {
        if ok && !no_exit_or_flag(child, flags) {
            ok = false;
        }
    });
    ok
}

fn stmt_no_exit_or_flag(stmt: &Stmt, flags: &FlagNames<'_>) -> bool {
    match stmt {
        Stmt::Assign(name, value) | Stmt::Var { name, value, .. } => {
            !flags.matches(name) && no_exit_or_flag(value, flags)
        }
        Stmt::Let { value, .. } | Stmt::Expr(value) | Stmt::Fun { value, .. } => {
            no_exit_or_flag(value, flags)
        }
    }
}

fn walk_stmt_pos(e: &Expr, flags: &FlagNames<'_>, has_value_break: &mut bool) -> bool {
    match &e.kind {
        ExprKind::LoopExit { id, value } => {
            if id != flags.id {
                return false;
            }
            if let Some(val) = value {
                if !no_exit_or_flag(val, flags) {
                    return false;
                }
                if !matches!(val.kind, ExprKind::Lit(Lit::Unit)) {
                    *has_value_break = true;
                }
            }
            true
        }
        ExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                let ok = match stmt {
                    Stmt::Expr(inner) => walk_stmt_pos(inner, flags, has_value_break),
                    Stmt::Assign(name, value) | Stmt::Var { name, value, .. } => {
                        !flags.matches(name) && no_exit_or_flag(value, flags)
                    }
                    Stmt::Let { value, .. } | Stmt::Fun { value, .. } => {
                        no_exit_or_flag(value, flags)
                    }
                };
                if !ok {
                    return false;
                }
            }
            walk_stmt_pos(tail, flags, has_value_break)
        }
        ExprKind::If(cond, then_e, else_e) => {
            no_exit_or_flag(cond, flags)
                && walk_stmt_pos(then_e, flags, has_value_break)
                && walk_stmt_pos(else_e, flags, has_value_break)
        }
        ExprKind::Match(scrutinee, arms) => {
            if !no_exit_or_flag(scrutinee, flags) {
                return false;
            }
            arms.iter().all(|arm| {
                arm.guard.as_ref().is_none_or(|g| no_exit_or_flag(g, flags))
                    && walk_stmt_pos(&arm.body, flags, has_value_break)
            })
        }
        ExprKind::Ignore(inner) => walk_stmt_pos(inner, flags, has_value_break),
        _ => no_exit_or_flag(e, flags),
    }
}
