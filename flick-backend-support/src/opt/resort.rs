//! A stable sort of a list already in that order is the list itself:
//! `List.sort` of `List.sort xs`, or of what `List.filter` and `List.take`
//! left of it, keeps the inner sort alone. Both sorts are by the built-in
//! `Ord Int`, which is total and by which equal elements are the same value,
//! so no comparison can fail and no order of ties can show.
//!
//! The rule is read from the expression alone. A sort by another order, a
//! map, a reversal and a call of any other function end the chain; of the
//! branches of an `if` or a `match`, every one must be in order.

use std::mem;

use crate::Known;
use crate::ir::{Dict, Expr, ExprKind, Lang, Lit, Stage};

pub(super) fn drop_repeated(e: &mut Expr, lang: &Known<'_>) -> bool {
    if lang.get(Lang::ListSort).is_none() || !lang.builtin("Instances") {
        return false;
    }
    let mut changed = false;
    e.walk_postorder_mut(&mut |node| {
        if let Some(sorted) = sort_of(node, lang)
            && in_order(sorted, lang)
            && let ExprKind::App { arg, .. } = &mut node.kind
        {
            let unit = Expr::new(ExprKind::Lit(Lit::Unit), arg.span);
            *node = mem::replace(&mut **arg, unit);
            changed = true;
        }
    });
    changed
}

/// The list `List.sort` sorts here by the built-in `Ord Int`.
fn sort_of<'a>(e: &'a Expr, lang: &Known<'_>) -> Option<&'a Expr> {
    let ExprKind::App {
        func,
        arg,
        stage: Stage::Pure,
        ..
    } = &e.kind
    else {
        return None;
    };
    let ExprKind::Dicts(sort, dicts) = &func.kind else {
        return None;
    };
    let by_int = matches!(&dicts[..], [Dict::Instance { module, name, args }]
        if module == "Instances" && name == "Ord Int" && args.is_empty());
    let is_sort = matches!(&sort.kind, ExprKind::Global { module, name, .. }
        if lang.is(Lang::ListSort, module, name));
    (by_int && is_sort).then_some(arg)
}

/// Whether the list `e` gives, when it gives one, is in the order of
/// `Ord Int`.
fn in_order(e: &Expr, lang: &Known<'_>) -> bool {
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        if sort_of(e, lang).is_some() {
            continue;
        }
        match &e.kind {
            ExprKind::App {
                func,
                arg,
                stage: Stage::Pure,
                ..
            } => {
                let (head, args) = func.pure_spine();
                let keeps = matches!(&head.kind, ExprKind::Global { module, name, .. }
                    if lang.is(Lang::ListFilter, module, name)
                        || lang.is(Lang::ListTake, module, name));
                if !keeps || args.len() != 1 {
                    return false;
                }
                pending.push(arg);
            }
            ExprKind::If(_, yes, no) => pending.extend([&**yes, &**no]),
            ExprKind::Match(_, arms) => pending.extend(arms.iter().map(|arm| &arm.body)),
            ExprKind::Block(_, result) => pending.push(result),
            _ => return false,
        }
    }
    true
}
