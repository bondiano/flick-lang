//! Expression and block simplification: operator lowering, folding, beta
//! reduction, known matches, lazy cell cleanup, block flattening, SROA,
//! propagation, and dead statement elimination.

use std::collections::{HashMap, HashSet};
use std::{mem, ptr};

use super::walk::{Arity, each_strict_use, each_use, inert, partial};
use super::{beta, devirt, fold, known, lazy, specialize, sroa, walk};
use crate::ir::{Expr, ExprKind, IrType, Lit, Pat, Stmt};

/// Simplifies `e` until nothing changes, a few times at most.
pub fn simplify(e: &mut Expr, lang: &crate::Known<'_>) {
    simplify_with(e, &|_, _| None, lang, cfg!(feature = "typed-ir"));
}

/// [`simplify`], knowing how many arguments the functions `arity` names take.
/// Returns whether any simplification pass rewrote `e`.
pub(super) fn simplify_with(
    e: &mut Expr,
    arity: Arity,
    lang: &crate::Known<'_>,
    preserve_types: bool,
) -> bool {
    let mut changed = false;
    for _ in 0..8 {
        if !pass(e, arity, lang, preserve_types) {
            return changed;
        }
        changed = true;
    }
    changed
}

pub(super) fn pass(
    e: &mut Expr,
    arity: Arity,
    lang: &crate::Known<'_>,
    preserve_types: bool,
) -> bool {
    if let ExprKind::WithOwnerEvidence(owner, call) = &mut e.kind {
        let mut changed = pass(owner, arity, lang, preserve_types);
        call.each_child_mut(&mut |child| changed |= pass(child, arity, lang, preserve_types));
        return changed;
    }
    // the owner is the call's: in another shape of it, the first call code
    // generation meets would take it, maybe one inside its argument
    if let ExprKind::Within(_, call) = &mut e.kind {
        let mut changed = false;
        call.each_child_mut(&mut |c| changed |= pass(c, arity, lang, preserve_types));
        return changed;
    }
    if let ExprKind::Binary(..) = e.kind {
        return left_spine(e, arity, lang, preserve_types);
    }
    let mut changed = false;
    e.each_child_mut(&mut |c| changed |= pass(c, arity, lang, preserve_types));
    changed | here(e, arity, lang, preserve_types)
}

/// [`pass`] over an operator and the operators nested on its left: single-use
/// lets inlined into one expression nest them as deep as the chain is long, so
/// they are taken apart and simplified innermost first, in the order recursion
/// would.
fn left_spine(e: &mut Expr, arity: Arity, lang: &crate::Known<'_>, preserve_types: bool) -> bool {
    let unit = |span| Expr::new(ExprKind::Lit(Lit::Unit), span);
    let mut spine = Vec::new();
    let mut first = mem::replace(e, unit(e.span));
    while let ExprKind::Binary(_, l, _) = &mut first.kind {
        let span = l.span;
        let l = mem::replace(&mut **l, unit(span));
        spine.push(mem::replace(&mut first, l));
    }
    let mut changed = pass(&mut first, arity, lang, preserve_types);
    while let Some(mut node) = spine.pop() {
        let ExprKind::Binary(_, l, r) = &mut node.kind else {
            unreachable!("only operators are on the spine");
        };
        **l = first;
        changed |= pass(r, arity, lang, preserve_types);
        changed |= here(&mut node, arity, lang, preserve_types);
        first = node;
    }
    *e = first;
    changed
}

/// The rewrites of [`pass`] at `e`, once its children are simplified.
fn here(e: &mut Expr, arity: Arity, lang: &crate::Known<'_>, preserve_types: bool) -> bool {
    let mut changed = walk::ordered(e, arity);
    changed |= specialize::operator(e, lang, preserve_types)
        | fold::fold(e, lang, preserve_types)
        | beta::beta(e, preserve_types)
        | devirt::known_match(e, lang, preserve_types)
        | lazy::cells(e, lang);
    changed |= known::named_again(e);
    if let ExprKind::Block(stmts, result) = &mut e.kind {
        changed |= devirt::known_lets(stmts);
        changed |= known::scrutinees(stmts, result);
        changed |= lazy::unnamed(stmts, result, lang);
        changed |= lazy::forced_again(stmts, result, lang);
        changed |= lazy::state_once(stmts, result);
        changed |= flatten(stmts, result);
        changed |= sroa::split(stmts, result);
        changed |= propagate(stmts, result, arity);
        changed |= dead(stmts, result, arity);
        if stmts.is_empty() {
            let result = mem::replace(&mut **result, Expr::new(ExprKind::Lit(Lit::Unit), e.span));
            *e = result;
            changed = true;
        }
    }
    changed
}

/// Hoists inner statements from let bindings, expression statements and block results:
/// locals are unique in a definition, so nothing is captured differently.
pub(super) fn flatten(stmts: &mut Vec<Stmt>, result: &mut Box<Expr>) -> bool {
    let nested = |s: &Stmt| {
        matches!(
            s,
            Stmt::Let { value, .. } | Stmt::Expr(value) if matches!(value.kind, ExprKind::Block(..))
        )
    };
    if !stmts.iter().any(nested) && !matches!(result.kind, ExprKind::Block(..)) {
        return false;
    }
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in mem::take(stmts) {
        match stmt {
            Stmt::Let {
                pat: p,
                binder_types,
                value,
            } if matches!(value.kind, ExprKind::Block(..)) => {
                let ExprKind::Block(inner, value) = value.into_kind() else {
                    unreachable!()
                };
                out.extend(inner);
                out.push(Stmt::Let {
                    pat: p,
                    binder_types,
                    value: *value,
                });
            }
            Stmt::Expr(value) if matches!(value.kind, ExprKind::Block(..)) => {
                let ExprKind::Block(inner, value) = value.into_kind() else {
                    unreachable!()
                };
                out.extend(inner);
                out.push(Stmt::Expr(*value));
            }
            other => out.push(other),
        }
    }
    while let ExprKind::Block(inner, value) = &mut result.kind {
        out.append(inner);
        let value = mem::replace(
            &mut **value,
            Expr::new(ExprKind::Lit(Lit::Unit), result.span),
        );
        **result = value;
    }
    *stmts = out;
    true
}

/// A value whose copies are as cheap as the binding: a literal, a name.
pub(super) fn atom(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(Lit::String(s)) => s.len() <= 32,
        ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Global { .. } | ExprKind::Con(_) => true,
        ExprKind::Neg(_, inner) => matches!(inner.kind, ExprKind::Lit(_)),
        _ => false,
    }
}

include!("propagation.rs");

pub(super) fn place_expr(e: &mut Expr, moving: &mut HashMap<String, Expr>) {
    place(e, moving);
}

#[cfg(test)]
pub(super) fn propagate_block(stmts: &mut Vec<Stmt>, result: &mut Expr, arity: Arity) -> bool {
    propagate(stmts, result, arity)
}
