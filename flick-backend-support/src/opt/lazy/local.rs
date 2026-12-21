//! O3: unsynchronized fiber-local lazy cell (`docs/formal/lazy.md` §6).
//!
//! Rewrites `let l = lazy_make t` to `let l = lazy_make_local t` when `l`
//! provably never escapes its creating fiber/scope: every reference to `l` in
//! the rest of its block is a direct `lazy_force l` (or `lazy_read l` /
//! `ignore l`) running synchronously on the creating fiber, and `l` never
//! enters a `task`, closure/lambda, local function, lazy `Seq` generator,
//! handler operation arm, record/constructor/tuple/list field, `Ref`/mutable
//! variable, return value, or non-inlined call argument.

use super::is;
use crate::Known;
use crate::ir::{Expr, ExprKind, Pat, Stmt};
use flick_ir::Lang;

/// Rewrites non-escaping `lazy_make` bindings in `e` to `lazy_make_local`.
/// Returns whether any cell was rewritten.
pub fn localize(e: &mut Expr, lang: &Known<'_>) -> bool {
    let Some((local_mod, local_name)) = lang.get(Lang::LazyMakeLocal) else {
        return false;
    };
    localize_in(e, local_mod, local_name, lang)
}

fn localize_in(e: &mut Expr, local_mod: &str, local_name: &str, lang: &Known<'_>) -> bool {
    let mut changed = false;
    e.walk_preorder_mut(&mut |node| {
        if let ExprKind::Block(stmts, result) = &mut node.kind {
            for i in 0..stmts.len() {
                let (head, rest) = stmts.split_at_mut(i + 1);
                if let Stmt::Let {
                    pat: Pat::Bind(name),
                    value,
                    ..
                } = &mut head[i]
                    && is_lazy_make(value, lang)
                    && value.uses(name) == 0
                    && !rest.iter().any(|s| stmt_escapes(s, name, lang))
                    && !escapes(result, name, lang)
                {
                    rewrite_to_local(value, local_mod, local_name);
                    changed = true;
                }
            }
        }
    });
    changed
}

fn is_lazy_make(e: &Expr, lang: &Known<'_>) -> bool {
    matches!(&e.kind, ExprKind::App { func, .. } if is(func, Lang::LazyMake, lang))
}

fn rewrite_to_local(e: &mut Expr, local_mod: &str, local_name: &str) {
    let ExprKind::App { func, .. } = &mut e.kind else {
        return;
    };
    if let ExprKind::Global { module, name, .. } = &mut func.kind {
        module.clear();
        module.push_str(local_mod);
        name.clear();
        name.push_str(local_name);
    }
}

/// Whether `stmt` uses `l` in any way that might escape its creating fiber/scope.
fn stmt_escapes(stmt: &Stmt, l: &str, lang: &Known<'_>) -> bool {
    match stmt {
        Stmt::Fun { value, .. } => value.uses(l) > 0,
        Stmt::Assign(name, value) => name == l || escapes(value, l, lang),
        Stmt::Let { value, .. } | Stmt::Var { value, .. } | Stmt::Expr(value) => {
            escapes(value, l, lang)
        }
    }
}

/// Strict allowlist escape analysis for local `l`.
///
/// Returns `false` only when every occurrence of `l` in `e` is a direct
/// same-fiber `lazy_force l` (or `lazy_read l` / `ignore l`). Any bare
/// occurrence of `l` or any occurrence inside a deferred/callable boundary
/// returns `true`.
fn escapes(e: &Expr, l: &str, lang: &Known<'_>) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if let ExprKind::App { func, arg, .. } = &cur.kind
            && (is(func, Lang::LazyForce, lang) || is(func, Lang::LazyRead, lang))
            && matches!(&arg.kind, ExprKind::Local(name) if name == l)
        {
            continue;
        }
        if let ExprKind::Ignore(inner) = &cur.kind
            && matches!(&inner.kind, ExprKind::Local(name) if name == l)
        {
            continue;
        }

        match &cur.kind {
            ExprKind::Local(name) | ExprKind::Var(name) | ExprKind::Within(name, _)
                if name == l =>
            {
                return true;
            }
            ExprKind::Lambda { .. }
            | ExprKind::Task(_)
            | ExprKind::Abstract(..)
            | ExprKind::Lift(..)
            | ExprKind::Method { .. } => {
                if cur.uses(l) > 0 {
                    return true;
                }
            }
            ExprKind::Generate {
                strict: false,
                limit,
                body,
                ..
            } => {
                if body.uses(l) > 0 {
                    return true;
                }
                if let Some(lim) = limit {
                    stack.push(lim);
                }
            }
            ExprKind::Handle(h) => {
                if h.effects
                    .iter()
                    .any(|eff| eff.operations.iter().any(|op| op.function.uses(l) > 0))
                    || h.ret.as_ref().is_some_and(|r| r.uses(l) > 0)
                {
                    return true;
                }
                stack.push(&h.body);
                for arm in &h.errors {
                    if let Some(g) = &arm.guard {
                        stack.push(g);
                    }
                    stack.push(&arm.body);
                }
            }
            ExprKind::Dicts(inner, _) => {
                if cur.uses(l) > inner.uses(l) {
                    return true;
                }
                stack.push(inner);
            }
            ExprKind::Block(stmts, result) => {
                for s in stmts {
                    match s {
                        Stmt::Fun { value, .. } => {
                            if value.uses(l) > 0 {
                                return true;
                            }
                        }
                        Stmt::Assign(name, value) => {
                            if name == l {
                                return true;
                            }
                            stack.push(value);
                        }
                        Stmt::Let { value, .. } | Stmt::Var { value, .. } | Stmt::Expr(value) => {
                            stack.push(value);
                        }
                    }
                }
                stack.push(result);
            }
            _ => cur.each_child(&mut |c| stack.push(c)),
        }
    }
    false
}
