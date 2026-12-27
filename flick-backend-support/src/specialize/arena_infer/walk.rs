//! AST traversal, fast bail-out scanning, and allocation classification helpers
//! for conservative bounded-arena inference (`#2564`).

use std::collections::BTreeSet;
use std::ptr;

use flick_ir::{BinOp, IrType, TypeRef};

use super::{ArenaAllocKind, ArenaConfig};
use crate::specialize::{SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt};

#[inline]
pub(super) fn expr_id(expr: &SpecExpr) -> usize {
    ptr::from_ref(expr) as usize
}

pub(super) fn unwrap_body(expr: &SpecExpr) -> (&[SpecParam], &SpecExpr) {
    match &expr.kind {
        SpecExprKind::Lambda { params, body } => (params.as_slice(), body.as_ref()),
        _ => (&[], expr),
    }
}

pub(super) fn strip_lifts(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn flatten_app(expr: &SpecExpr) -> (&SpecExpr, Vec<&SpecExpr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let SpecExprKind::App { func, arg, .. } = &head.kind {
        args.push(arg.as_ref());
        head = func.as_ref();
    }
    args.reverse();
    (head, args)
}

pub(super) fn collect_pat_names(pat: &SpecPat, out: &mut Vec<String>) {
    match pat {
        SpecPat::Bind(name) => out.push(name.clone()),
        SpecPat::Tuple(ps) | SpecPat::Con { args: ps, .. } | SpecPat::Or(ps) => {
            for p in ps {
                collect_pat_names(p, out);
            }
        }
        SpecPat::List(ps, rest) => {
            for p in ps {
                collect_pat_names(p, out);
            }
            if let Some(r) = rest {
                collect_pat_names(r, out);
            }
        }
        SpecPat::Record { fields, .. } => {
            for (_, _, p) in fields {
                collect_pat_names(p, out);
            }
        }
        SpecPat::As(inner, name) => {
            out.push(name.clone());
            collect_pat_names(inner, out);
        }
        SpecPat::Wild | SpecPat::Lit(_) => {}
    }
}

pub(super) fn is_scalar_type(ty: Option<&TypeRef>, config: &ArenaConfig) -> bool {
    let Some(t) = ty else {
        return false;
    };
    match &**t {
        IrType::Named {
            module, name, args, ..
        } => {
            args.is_empty()
                && config
                    .scalar_types
                    .contains(&(module.clone(), name.clone()))
        }
        _ => false,
    }
}

pub(super) fn is_borrowing_foreign(module: &str, name: &str) -> bool {
    matches!(
        (module, name),
        (
            "String" | "flick:String",
            "length"
                | "slice"
                | "flickSlice"
                | "charCodeAt"
                | "flickCharCodeAt"
                | "indexOf"
                | "flickIndexOf"
                | "lastIndexOf"
                | "flickLastIndexOf"
        ) | (
            "Bytes" | "flick:rt",
            "bytesLength"
                | "bytesAt"
                | "bytesGet"
                | "bytesSlice"
                | "bytesEqualConstantTime"
                | "bytesEncodeUtf8"
                | "bytesDecodeUtf8"
                | "bytesToList"
                | "listLength"
        ) | (
            "Host" | "Console" | "IO",
            "println" | "print_line" | "raw_stdout_line"
        ) | (
            "Int" | "Int32",
            "to_string"
                | "to_float"
                | "shift_left"
                | "shift_right"
                | "shift_right_unsigned"
                | "unsafe_div"
                | "unsafe_rem"
        )
    )
}

pub(super) fn is_slice_copying_foreign(module: &str, name: &str) -> bool {
    matches!(
        (module, name),
        ("String" | "flick:String", "slice" | "flickSlice") | ("Bytes" | "flick:rt", "bytesSlice")
    )
}

pub(super) fn classify_alloc(expr: &SpecExpr) -> Option<(ArenaAllocKind, bool)> {
    match &expr.kind {
        SpecExprKind::Tuple(es) if !es.is_empty() => Some((ArenaAllocKind::Tuple, false)),
        SpecExprKind::Record { fields, boxed } if !fields.is_empty() => {
            Some((ArenaAllocKind::Record, *boxed))
        }
        SpecExprKind::List(_) => Some((ArenaAllocKind::List, false)),
        SpecExprKind::Binary(BinOp::Concat, _, _) => Some((ArenaAllocKind::StringConcat, false)),
        SpecExprKind::App { .. } => {
            let mut head = expr;
            let mut argc = 0usize;
            while let SpecExprKind::App { func, .. } = &head.kind {
                argc += 1;
                head = func.as_ref();
            }
            match &head.kind {
                SpecExprKind::Construct { boxed, .. } if argc > 0 => {
                    Some((ArenaAllocKind::Adt, *boxed))
                }
                SpecExprKind::CallForeign { module, name, .. } => {
                    match (module.as_str(), name.as_str()) {
                        ("String" | "flick:String", "slice" | "flickSlice") if argc == 3 => {
                            Some((ArenaAllocKind::StringSlice, false))
                        }
                        ("Int" | "Int32", "to_string") if argc == 1 => {
                            Some((ArenaAllocKind::StringFromInt, false))
                        }
                        ("Bytes" | "flick:rt", "bytesEmpty" | "bytesSlice") => {
                            Some((ArenaAllocKind::Bytes, false))
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct QuickScan {
    pub(super) has_alloc: bool,
    pub(super) has_effect_or_suspend: bool,
}

pub(super) fn quick_scan(expr: &SpecExpr, out: &mut QuickScan) {
    if classify_alloc(expr).is_some() {
        out.has_alloc = true;
    }
    match &expr.kind {
        SpecExprKind::Perform { .. }
        | SpecExprKind::Handle(_)
        | SpecExprKind::Await(_)
        | SpecExprKind::Task(_)
        | SpecExprKind::Yield(_)
        | SpecExprKind::Within(..)
        | SpecExprKind::Storage(..)
        | SpecExprKind::ReadOwnerEvidence
        | SpecExprKind::WithOwnerEvidence(..)
        | SpecExprKind::Generate { .. }
        | SpecExprKind::Abstract(..)
        | SpecExprKind::Dicts(..)
        | SpecExprKind::MethodCall { .. }
        | SpecExprKind::Dictionary(_) => {
            out.has_effect_or_suspend = true;
            return;
        }
        SpecExprKind::CallDirect { dicts, .. }
        | SpecExprKind::CallFallback { dicts, .. }
        | SpecExprKind::CallForeign { dicts, .. }
        | SpecExprKind::Construct { dicts, .. }
            if !dicts.is_empty() =>
        {
            out.has_effect_or_suspend = true;
            return;
        }
        _ => {}
    }
    visit_children(expr, &mut |child| quick_scan(child, out));
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive child-expression dispatch across all SpecExprKind variants"
)]
pub(super) fn visit_children<'a>(expr: &'a SpecExpr, f: &mut impl FnMut(&'a SpecExpr)) {
    match &expr.kind {
        SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Not(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Abstract(_, e) => f(e),
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::Loop {
            condition: l,
            body: r,
        }
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            f(l);
            f(r);
        }
        SpecExprKind::If(c, t, e) => {
            f(c);
            f(t);
            f(e);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Fun { value, .. }
                    | SpecStmt::Expr(value) => f(value),
                }
            }
            f(tail);
        }
        SpecExprKind::Match(scrut, arms) => {
            f(scrut);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    f(g);
                }
                f(&arm.body);
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                f(e);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                f(e);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            f(record);
            for (_, _, _, e) in fields {
                f(e);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            f(record);
            for (_, e) in fields {
                f(e);
            }
        }
        SpecExprKind::Lambda { body, .. } => f(body),
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                f(c);
            }
            f(body);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => f(v),
        SpecExprKind::Generate { body, limit, .. } => {
            if let Some(l) = limit {
                f(l);
            }
            f(body);
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                f(s);
            }
            f(source);
            f(body);
        }
        SpecExprKind::Handle(h) => {
            f(&h.body);
            if let Some(r) = &h.ret {
                f(r);
            }
            for eff in &h.effects {
                for op in &eff.operations {
                    f(&op.function);
                }
            }
            for err in &h.errors {
                f(&err.body);
            }
        }
        _ => {}
    }
}

pub(super) fn expr_mentions_any(expr: &SpecExpr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    if let SpecExprKind::Local(n) | SpecExprKind::Var(n) = &expr.kind {
        return names.contains(n);
    }
    let mut hit = false;
    visit_children(expr, &mut |child| {
        if !hit && expr_mentions_any(child, names) {
            hit = true;
        }
    });
    hit
}

pub(super) fn collect_free_vars(
    expr: &SpecExpr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = bound.clone();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        collect_free_vars(value, &inner, out);
                        let mut names = Vec::new();
                        collect_pat_names(pat, &mut names);
                        inner.extend(names);
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        collect_free_vars(value, &inner, out);
                        inner.insert(name.clone());
                    }
                    SpecStmt::Assign(target, value) => {
                        if !inner.contains(target) {
                            out.insert(target.clone());
                        }
                        collect_free_vars(value, &inner, out);
                    }
                    SpecStmt::Expr(value) => collect_free_vars(value, &inner, out),
                }
            }
            collect_free_vars(tail, &inner, out);
        }
        SpecExprKind::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                let mut names = Vec::new();
                collect_pat_names(&p.pat, &mut names);
                inner.extend(names);
            }
            collect_free_vars(body, &inner, out);
        }
        SpecExprKind::Match(scrut, arms) => {
            collect_free_vars(scrut, bound, out);
            for arm in arms {
                let mut inner = bound.clone();
                let mut names = Vec::new();
                collect_pat_names(&arm.pat, &mut names);
                inner.extend(names);
                if let Some(g) = &arm.guard {
                    collect_free_vars(g, &inner, out);
                }
                collect_free_vars(&arm.body, &inner, out);
            }
        }
        _ => {
            visit_children(expr, &mut |child| collect_free_vars(child, bound, out));
        }
    }
}
