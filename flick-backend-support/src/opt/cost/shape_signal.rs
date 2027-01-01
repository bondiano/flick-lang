//! Target-neutral shape and callback-substitution benefit analysis for the
//! unified call-site decision engine (migrated from legacy `inline/shaped.rs`).

use std::collections::{HashMap, HashSet};

use crate::ir::{Expr, ExprKind, Pat, Stmt};
use crate::opt::devirt::built;
use crate::opt::inline::{reads_mutable_var, used_in_deferred};
use crate::opt::known::chooses;

use super::candidates::{Callee, CalleeOrigin};

/// How an argument may be substituted directly into an inlined body without
/// materializing an intermediate closure or callback record.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SubstKind {
    None,
    Callable,
    CallbackRecord,
}

/// Whether `body` reads `name` once, to call it.
pub(super) fn called_once(body: &Expr, name: &str) -> bool {
    fn called(e: &Expr, name: &str) -> bool {
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            if let ExprKind::App { func, .. } = &cur.kind
                && matches!(&func.kind, ExprKind::Local(l) if l == name)
            {
                return true;
            }
            cur.each_child(&mut |c| stack.push(c));
        }
        false
    }
    body.uses(name) == 1 && called(body, name)
}

/// If `body` only reads fields of `name` and reads each field at most once,
/// returns `Some(distinct_fields_read)`; otherwise returns `None`.
pub(super) fn record_fields_read_at_most_once(body: &Expr, name: &str) -> Option<usize> {
    let mut seen = Vec::new();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Field(rec, rf) = &cur.kind
            && matches!(&rec.kind, ExprKind::Local(l) if l == name)
        {
            if seen.contains(&rf.label) {
                return None;
            }
            seen.push(rf.label.clone());
            continue;
        }
        if matches!(&cur.kind, ExprKind::Local(l) if l == name) {
            return None;
        }
        cur.each_child(&mut |c| stack.push(c));
    }
    Some(seen.len())
}

/// Whether `arg` is a record of pure lambdas/atoms whose fields `body` reads at
/// most once (e.g. `Option.match_ { onNone = ...; onSome = ... }`).
pub(super) fn is_callback_record(body: &Expr, name: &str, arg: &Expr) -> bool {
    let ExprKind::Record(fields) = &arg.kind else {
        return false;
    };
    !fields.is_empty()
        && fields
            .iter()
            .any(|(_, v)| matches!(v.kind, ExprKind::Lambda { .. }))
        && fields.iter().all(|(_, v)| {
            matches!(
                v.kind,
                ExprKind::Lambda { .. }
                    | ExprKind::Global { .. }
                    | ExprKind::Local(_)
                    | ExprKind::Lit(_)
                    | ExprKind::Con(_)
            )
        })
        && !reads_mutable_var(arg)
        && !used_in_deferred(body, name)
        && record_fields_read_at_most_once(body, name).is_some_and(|n| n > 0)
}

/// Whether `body` is, under its statements and the matches that only take a
/// value apart, a `match` of the local `name`, alone or in a tuple.
pub(super) fn takes_apart(body: &Expr, name: &str) -> bool {
    let is_name = |e: &Expr| matches!(&e.kind, ExprKind::Local(l) if l == name);
    match &body.kind {
        ExprKind::Block(_, tail) => takes_apart(tail, name),
        ExprKind::Match(scrutinee, arms) => {
            is_name(scrutinee)
                || matches!(&scrutinee.kind, ExprKind::Tuple(items) if items.iter().any(is_name))
                || matches!(&arms[..], [only] if only.guard.is_none() && takes_apart(&only.body, name))
        }
        _ => false,
    }
}

/// Whether the call gives a known case to a parameter that the callee takes
/// apart, as `taken` says.
pub(super) fn gives_a_known_case(taken: &[bool], args: &[&Expr], data: &[String]) -> bool {
    (taken.iter().zip(args)).any(|(&taken, a)| taken && is_known_data(a, data))
}

/// Whether every branch of `e` ends in a tuple literal (such as `Option.partition_map`).
pub(super) fn ends_in_tuple(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block(_, tail) => ends_in_tuple(tail),
        ExprKind::If(_, then_br, else_br) => ends_in_tuple(then_br) && ends_in_tuple(else_br),
        ExprKind::Match(_, arms) => !arms.is_empty() && arms.iter().all(|a| ends_in_tuple(&a.body)),
        ExprKind::Tuple(_) => true,
        _ => false,
    }
}

/// Whether `e` is a choice whose branches end in constructors or locals in `data`.
pub(super) fn chooses_with_data(e: &Expr, data: &[String]) -> bool {
    fn ends(tree: &Expr, data: &[String]) -> bool {
        match &tree.kind {
            ExprKind::Block(_, tail) => ends(tail, data),
            ExprKind::If(_, t, f) => ends(t, data) && ends(f, data),
            ExprKind::Match(_, arms) => {
                !arms.is_empty() && arms.iter().all(|a| ends(&a.body, data))
            }
            ExprKind::Local(l) => data.contains(l),
            _ => built(tree),
        }
    }
    chooses(e)
        || (matches!(
            e.kind,
            ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..)
        ) && ends(e, data))
}

/// Whether `arg` is statically known constructed data or a choice of data.
pub(super) fn is_known_data(arg: &Expr, data: &[String]) -> bool {
    built(arg)
        || chooses_with_data(arg, data)
        || matches!(&arg.kind, ExprKind::Local(l) if data.contains(l))
}

/// Collects every local name directly matched (`match name with ...`) anywhere
/// inside `stmts` or `result` in a single linear pass.
pub(super) fn collect_matched_locals(stmts: &[Stmt], result: &Expr) -> HashSet<String> {
    fn visit_expr(e: &Expr, out: &mut HashSet<String>) {
        e.walk_preorder(&mut |node| {
            if let ExprKind::Match(scrutinee, _) = &node.kind
                && let ExprKind::Local(l) = &scrutinee.kind
            {
                out.insert(l.clone());
            }
        });
    }
    let mut out = HashSet::new();
    for stmt in stmts {
        let (Stmt::Let { value: v, .. }
        | Stmt::Var { value: v, .. }
        | Stmt::Assign(_, v)
        | Stmt::Expr(v)
        | Stmt::Fun { value: v, .. }) = stmt;
        visit_expr(v, &mut out);
    }
    visit_expr(result, &mut out);
    out
}

/// Puts `value` where `e` reads the local `name` (consumed once).
pub(super) fn substitute_once(e: &mut Expr, name: &str, value: &mut Option<Expr>) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if matches!(&cur.kind, ExprKind::Local(l) if l == name) {
            if let Some(value) = value.take() {
                *cur = value;
            }
            return;
        }
        cur.each_child_mut(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}

/// Replaces each `name.<label>` field read with the corresponding record field expression.
pub(super) fn substitute_record_fields(
    e: &mut Expr,
    name: &str,
    fields: &mut HashMap<String, Expr>,
) {
    let mut stack = vec![e];
    let mut children = Vec::new();
    while let Some(cur) = stack.pop() {
        if let ExprKind::Field(rec, rf) = &cur.kind
            && matches!(&rec.kind, ExprKind::Local(l) if l == name)
            && let Some(val) = fields.remove(&rf.label)
        {
            *cur = val;
            continue;
        }
        cur.each_child_mut(&mut |c| children.push(c));
        stack.extend(children.drain(..).rev());
    }
}

/// Evaluates whether target-neutral shape signals (single-use callable or
/// callback-record argument, known data scrutinee, immediately taken-apart
/// result, or built-in forwarding wrapper) prove that inlining `callee` at this
/// call site eliminates a closure, branch, or intermediate allocation.
pub(super) fn evaluate_shape_benefit(
    callee: &Callee,
    args: &[&Expr],
    data: &[String],
    taken_apart: bool,
) -> Option<Vec<SubstKind>> {
    if !callee.flags.is_shaped_eligible() && !callee.flags.is_forwarding_wrapper_eligible() {
        return None;
    }
    let is_own = callee.origin == CalleeOrigin::SameModule;
    let subst: Vec<SubstKind> = callee
        .params
        .iter()
        .zip(args)
        .map(|(p, a)| match &p.pat {
            Pat::Bind(x)
                if matches!(&a.kind, ExprKind::Lambda { .. } | ExprKind::Method { .. })
                    && !reads_mutable_var(a)
                    // a lambda is applied where it lands, also under a loop's
                    // step; a method would be looked up there each time
                    && (matches!(a.kind, ExprKind::Lambda { .. })
                        || !used_in_deferred(&callee.body, x))
                    && called_once(&callee.body, x) =>
            {
                SubstKind::Callable
            }
            Pat::Bind(x) if is_callback_record(&callee.body, x, a) => SubstKind::CallbackRecord,
            _ => SubstKind::None,
        })
        .collect();
    let apart = gives_a_known_case(&callee.takes_apart_params, args, data);
    let forwarding_wrapper = callee.flags.is_forwarding_wrapper_eligible()
        && callee.params.iter().zip(args).any(|(p, a)| {
            matches!(
                &p.pat,
                Pat::Bind(x)
                    if (is_known_data(a, data) || matches!(a.kind, ExprKind::Lambda { .. }))
                        && callee.body.uses(x) == 1
            )
        });
    let has_called = subst.iter().any(|k| *k != SubstKind::None);
    let unhinted_own = is_own && callee.inline.is_none();
    let taken_result = taken_apart
        && (callee.flags.ends_in_data() || (!unhinted_own && callee.flags.ends_in_tuple()));
    let profitable = if unhinted_own {
        apart || taken_result
    } else {
        has_called || apart || taken_result || forwarding_wrapper
    };
    profitable.then_some(subst)
}
