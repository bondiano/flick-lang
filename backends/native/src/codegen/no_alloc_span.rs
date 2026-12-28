//! Evaluation-order span locator for `@no_alloc` (`FLICK-T145`) diagnostics.

use std::collections::BTreeMap;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt, SymbolId};
use flick_ir::{BinOp, Span, StorageOp};

use super::no_alloc::{FailureKind, FailurePath};
use super::tail_trampoline::FnSig;

/// Locates the first expression in `body` (in evaluation order) responsible for `hit`.
pub(super) fn locate_failure_span(
    body: &SpecExpr,
    sigs: &BTreeMap<SymbolId, FnSig>,
    llvm_to_sym: &BTreeMap<String, SymbolId>,
    hit: &FailurePath,
) -> Option<Span> {
    let target_sym = hit
        .first_hop
        .as_deref()
        .and_then(|llvm| llvm_to_sym.get(llvm));
    let inner = match &body.kind {
        SpecExprKind::Lambda { body, .. } => body.as_ref(),
        _ => body,
    };
    find_span_in_expr(inner, sigs, hit.kind, target_sym)
}

#[expect(
    clippy::too_many_lines,
    reason = "evaluation-order AST walk locating the offending allocation or call site"
)]
fn find_span_in_expr(
    expr: &SpecExpr,
    sigs: &BTreeMap<SymbolId, FnSig>,
    kind: FailureKind,
    target_sym: Option<&SymbolId>,
) -> Option<Span> {
    match &expr.kind {
        SpecExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                let val = match stmt {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                if let Some(sp) = find_span_in_expr(val, sigs, kind, target_sym) {
                    return Some(sp);
                }
            }
            find_span_in_expr(tail, sigs, kind, target_sym)
        }
        SpecExprKind::If(c, t, e) => find_span_in_expr(c, sigs, kind, target_sym)
            .or_else(|| find_span_in_expr(t, sigs, kind, target_sym))
            .or_else(|| find_span_in_expr(e, sigs, kind, target_sym)),
        SpecExprKind::Match(s, arms) => {
            if let Some(sp) = find_span_in_expr(s, sigs, kind, target_sym) {
                return Some(sp);
            }
            for arm in arms {
                if let Some(g) = &arm.guard
                    && let Some(sp) = find_span_in_expr(g, sigs, kind, target_sym)
                {
                    return Some(sp);
                }
                if let Some(sp) = find_span_in_expr(&arm.body, sigs, kind, target_sym) {
                    return Some(sp);
                }
            }
            None
        }
        SpecExprKind::Binary(op, l, r) => {
            if let Some(sp) = find_span_in_expr(l, sigs, kind, target_sym) {
                return Some(sp);
            }
            if let Some(sp) = find_span_in_expr(r, sigs, kind, target_sym) {
                return Some(sp);
            }
            if target_sym.is_none()
                && kind == FailureKind::Alloc
                && matches!(op, BinOp::Concat | BinOp::ListConcat)
            {
                return Some(expr.span);
            }
            None
        }
        SpecExprKind::App { .. } => {
            let mut args = Vec::new();
            let mut head = expr;
            while let SpecExprKind::App { func, arg, .. } = &head.kind {
                args.push(arg.as_ref());
                head = func.as_ref();
                loop {
                    match &head.kind {
                        SpecExprKind::Lift(inner, _)
                        | SpecExprKind::Box { expr: inner, .. }
                        | SpecExprKind::Unbox { expr: inner, .. } => head = inner.as_ref(),
                        SpecExprKind::Dicts(inner, dicts) if dicts.is_empty() => {
                            head = inner.as_ref();
                        }
                        _ => break,
                    }
                }
            }
            args.reverse();
            for a in &args {
                if let Some(sp) = find_span_in_expr(a, sigs, kind, target_sym) {
                    return Some(sp);
                }
            }
            match &head.kind {
                SpecExprKind::CallDirect { target, .. }
                | SpecExprKind::CallFallback { target, .. } => {
                    if target_sym == Some(target) {
                        return Some(expr.span);
                    }
                    if target_sym.is_none()
                        && let Some(sig) = sigs.get(target)
                        && args.len() != sig.params.len()
                    {
                        return Some(expr.span);
                    }
                    None
                }
                SpecExprKind::CallForeign { .. } => {
                    if target_sym.is_none()
                        && matches!(kind, FailureKind::Alloc | FailureKind::HostImport)
                    {
                        return Some(expr.span);
                    }
                    None
                }
                SpecExprKind::Construct { .. } => {
                    if target_sym.is_none() && kind == FailureKind::Alloc {
                        return Some(expr.span);
                    }
                    None
                }
                SpecExprKind::Lambda { body, .. } => {
                    find_span_in_expr(body, sigs, kind, target_sym)
                }
                _ => {
                    if let Some(sp) = find_span_in_expr(head, sigs, kind, target_sym) {
                        return Some(sp);
                    }
                    if target_sym.is_none() && kind == FailureKind::Indirect {
                        return Some(expr.span);
                    }
                    None
                }
            }
        }
        SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } => {
            if target_sym == Some(target) {
                return Some(expr.span);
            }
            None
        }
        SpecExprKind::List(es) => {
            for e in es {
                if let Some(sp) = find_span_in_expr(e, sigs, kind, target_sym) {
                    return Some(sp);
                }
            }
            if target_sym.is_none() && kind == FailureKind::Alloc {
                return Some(expr.span);
            }
            None
        }
        SpecExprKind::Tuple(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                if let Some(sp) = find_span_in_expr(e, sigs, kind, target_sym) {
                    return Some(sp);
                }
            }
            if target_sym.is_none()
                && kind == FailureKind::Alloc
                && matches!(
                    &expr.kind,
                    SpecExprKind::Storage(
                        StorageOp::Alloc { .. }
                            | StorageOp::ArrayMake { .. }
                            | StorageOp::ArrayFromList { .. }
                            | StorageOp::ArrayToList { .. },
                        ..
                    )
                )
            {
                return Some(expr.span);
            }
            None
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                if let Some(sp) = find_span_in_expr(e, sigs, kind, target_sym) {
                    return Some(sp);
                }
            }
            None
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
        | SpecExprKind::FieldByLabel { record: e, .. } => {
            find_span_in_expr(e, sigs, kind, target_sym)
        }
        SpecExprKind::Generate { body, .. } => {
            if target_sym.is_none() && kind == FailureKind::Alloc {
                return Some(expr.span);
            }
            find_span_in_expr(body, sigs, kind, target_sym)
        }
        SpecExprKind::Loop { condition, body } => {
            find_span_in_expr(condition, sigs, kind, target_sym)
                .or_else(|| find_span_in_expr(body, sigs, kind, target_sym))
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => condition
            .as_ref()
            .and_then(|c| find_span_in_expr(c, sigs, kind, target_sym))
            .or_else(|| find_span_in_expr(body, sigs, kind, target_sym)),
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            find_span_in_expr(v, sigs, kind, target_sym)
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => stop
            .as_ref()
            .and_then(|s| find_span_in_expr(s, sigs, kind, target_sym))
            .or_else(|| find_span_in_expr(source, sigs, kind, target_sym))
            .or_else(|| find_span_in_expr(body, sigs, kind, target_sym)),
        SpecExprKind::Handle(h) => find_span_in_expr(&h.body, sigs, kind, target_sym)
            .or_else(|| {
                h.ret
                    .as_ref()
                    .and_then(|r| find_span_in_expr(r, sigs, kind, target_sym))
            })
            .or_else(|| {
                h.errors
                    .iter()
                    .find_map(|a| find_span_in_expr(&a.body, sigs, kind, target_sym))
            }),
        SpecExprKind::Lambda { .. } => {
            if target_sym.is_none() && kind == FailureKind::Alloc {
                return Some(expr.span);
            }
            None
        }
        _ => None,
    }
}
