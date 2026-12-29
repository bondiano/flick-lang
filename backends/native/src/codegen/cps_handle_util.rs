//! Capture and return-clause helpers for selective-CPS deep handlers (`#2532`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, ValueRep,
};
use flick_ir::{Span, TypeRef};

use super::CodegenError;
use super::cps::lower_cps_expr;
use super::expr::{FnLower, TailContext};
use super::numeric::LlvmVal;
use super::ownership::collect_used_locals;
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};

/// Capture entry `(name, value_type, is_mutable_var_ptr)`.
pub(super) type HandlerCap = (String, LlvmType, bool);

pub(super) fn apply_return_clause(
    sub: &mut FnLower<'_>,
    ret_clause: &SpecExpr,
    body_val: LlvmVal,
    body_ty: Option<&TypeRef>,
    ret_ty: LlvmType,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    let lambda_expr = strip_coercions_expr(ret_clause);
    let SpecExprKind::Lambda { params, body } = &lambda_expr.kind else {
        return Err(CodegenError::at(span, "return clause must be a lambda"));
    };
    let param_ty_owned = lambda_expr
        .ty
        .as_ref()
        .and_then(|t| split_fun_type(t, 1).0.into_iter().next())
        .or_else(|| body_ty.cloned());
    let (param_pat, ret_body, _) = match params.first() {
        Some(p) => collapse_single_match(&p.pat, body),
        None => (SpecPat::Wild, body.as_ref(), None),
    };
    let ret_body = strip_outer_box(ret_body);
    let mut used = BTreeSet::new();
    collect_used_locals(ret_body, &sub.direct_closures, &mut used);
    sub.bind_irrefutable_pat(&param_pat, body_val, param_ty_owned.as_ref(), &used, span)?;
    let out = sub.lower_expr_live(ret_body, &BTreeSet::new())?;
    Ok(sub.coerce(out, ret_ty))
}

pub(super) fn strip_coercions_expr(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. }
            | SpecExprKind::Lift(inner, _) => expr = inner,
            _ => return expr,
        }
    }
}

pub(super) fn strip_outer_box(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Box { expr: inner, .. } = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn collapse_single_match<'a>(
    outer_pat: &SpecPat,
    body: &'a SpecExpr,
) -> (SpecPat, &'a SpecExpr, Option<&'a ValueRep>) {
    if let SpecPat::Bind(outer_name) = outer_pat
        && let SpecExprKind::Match(scrut, arms) = &body.kind
        && matches!(&strip_coercions_expr(scrut).kind, SpecExprKind::Local(n) if n == outer_name)
        && arms.len() == 1
        && arms[0].guard.is_none()
        && matches!(
            &arms[0].pat,
            SpecPat::Bind(_)
                | SpecPat::Wild
                | SpecPat::Tuple(_)
                | SpecPat::Record { .. }
                | SpecPat::Con { .. }
                | SpecPat::As(_, _)
        )
    {
        let rep = arms[0].binder_reps.first().map(|(_, r)| r);
        return (arms[0].pat.clone(), &arms[0].body, rep);
    }
    (outer_pat.clone(), body, None)
}

pub(super) fn resolve_capture_slots(
    lower: &FnLower<'_>,
    locals: &BTreeSet<String>,
    vars: &BTreeSet<String>,
) -> Vec<HandlerCap> {
    let mut out = Vec::new();
    for name in locals {
        if let Some(v) = lower.locals.get(name) {
            out.push((name.clone(), v.ty, false));
        }
    }
    for name in vars {
        if let Some((_, ty)) = lower.vars.get(name) {
            out.push((name.clone(), *ty, true));
        }
    }
    out
}

pub(super) fn append_capture_arg(
    lower: &mut FnLower<'_>,
    cap: &HandlerCap,
    live_after: &BTreeSet<String>,
    span: Span,
    out: &mut String,
) -> Result<(), CodegenError> {
    let (name, _, is_var) = cap;
    if *is_var {
        let (slot, _) = &lower.vars[name];
        let _ = write!(out, "ptr {slot}, ");
        Ok(())
    } else {
        let val = lower.use_local_owned(name, live_after, span)?;
        let _ = write!(out, "{} {}, ", val.ty.ir_name(), val.repr);
        Ok(())
    }
}

pub(super) fn bind_capture_in_sub(sub: &mut FnLower<'_>, cap: &HandlerCap, param_repr: &str) {
    let (name, ty, is_var) = cap;
    if *is_var {
        // Borrow the enclosing stack `alloca` slot directly; do not register in `var_scopes`.
        sub.vars.insert(name.clone(), (param_repr.to_owned(), *ty));
    } else {
        sub.bind_param(name.clone(), LlvmVal::new(*ty, param_repr));
    }
}

pub(super) fn format_cap_params(caps: &[HandlerCap], prefix: &str) -> String {
    let mut hdr = String::new();
    for (idx, (_, ty, is_var)) in caps.iter().enumerate() {
        let pty = if *is_var { "ptr".into() } else { ty.ir_name() };
        let _ = write!(hdr, "{pty} %{prefix}.{idx}, ");
    }
    hdr
}

pub(super) fn emit_handler_body_fn(
    lower: &mut FnLower<'_>,
    body_fn: &str,
    body_caps: &[HandlerCap],
    body: &SpecExpr,
    body_ty: LlvmType,
) -> Result<(), CodegenError> {
    let mut sub = FnLower::new(
        lower.program,
        lower.specialized,
        lower.sigs,
        lower.tail_plan,
        lower.registry,
        lower.cps_plan,
        lower.catalog,
        lower.mw,
        lower.rt,
        TailContext::None,
    );
    sub.inline_handlers = lower.inline_handlers.clone();
    sub.boxed_vars = lower.boxed_vars.clone();
    sub.fw.start_block("entry");
    for (idx, cap) in body_caps.iter().enumerate() {
        bind_capture_in_sub(&mut sub, cap, &format!("%bc.{idx}"));
    }
    lower_cps_expr(&mut sub, body, "%cps.out", body_ty)?;

    let mut hdr = format_cap_params(body_caps, "bc");
    hdr.push_str("ptr %cps.out");
    sub.mw.push_function(&format!(
        "define internal i32 @{body_fn}({hdr}) {{\n{}}}",
        sub.fw
    ));
    Ok(())
}

/// Resolves the unboxed argument type for a CPS handler arm.
///
/// `Perform` always strips outer `Box` before packing into `arg_bits`. When
/// `ir_opt` collapses a handler arm's single-arm `Match`, the parameter may keep
/// `ValueRep::Boxed` with `ty: None` while the body unboxes it or the `Perform`
/// site packs an unboxed value; recover the unboxed `TypeRef` from the lambda
/// signature, match binder rep, body `Unbox`, or module-wide `Perform` sites.
pub(super) fn resolve_handler_arg_ty(
    sub: &mut FnLower<'_>,
    op_key: (&str, &str),
    arm_param_ty: Option<&TypeRef>,
    collapsed_rep: Option<&ValueRep>,
    first_param: Option<&SpecParam>,
    param_pat: &SpecPat,
    arm_body: &SpecExpr,
) -> (LlvmType, Option<TypeRef>) {
    if let Some(ty_ref) = arm_param_ty {
        return (
            sub.catalog.resolve_type(sub.program, ty_ref),
            Some(ty_ref.clone()),
        );
    }
    if let Some(ValueRep::Unboxed(ty_ref)) = collapsed_rep {
        return (
            sub.catalog.resolve_type(sub.program, ty_ref),
            Some(ty_ref.clone()),
        );
    }
    if let Some(p) = first_param
        && let ValueRep::Unboxed(ty_ref) = &p.rep
    {
        return (
            sub.catalog.resolve_type(sub.program, ty_ref),
            Some(ty_ref.clone()),
        );
    }
    if let SpecPat::Bind(param_name) = param_pat
        && let Some(ty_ref) = find_param_unbox_ty(arm_body, param_name)
    {
        return (
            sub.catalog.resolve_type(sub.program, ty_ref),
            Some(ty_ref.clone()),
        );
    }
    if let Some(Some(ty_ref)) = sub
        .cps_plan
        .op_arg_types
        .get(&(op_key.0.to_owned(), op_key.1.to_owned()))
    {
        return (
            sub.catalog.resolve_type(sub.program, ty_ref),
            Some(ty_ref.clone()),
        );
    }
    let fallback = match (collapsed_rep, first_param) {
        (Some(rep), _) => llvm_type_of_rep_unboxed(sub.program, sub.catalog, rep, None),
        (None, Some(p)) => llvm_type_of_rep_unboxed(sub.program, sub.catalog, &p.rep, None),
        (None, None) => LlvmType::I32,
    };
    (fallback, None)
}

fn find_param_unbox_ty<'a>(expr: &'a SpecExpr, name: &str) -> Option<&'a TypeRef> {
    match &expr.kind {
        SpecExprKind::Unbox { expr: inner, to_ty } if matches!(&inner.kind, SpecExprKind::Local(n) if n == name) => {
            Some(to_ty)
        }
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg) => {
            find_param_unbox_ty(func, name).or_else(|| find_param_unbox_ty(arg, name))
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => find_param_unbox_ty(e, name),
        SpecExprKind::If(c, t, e) => find_param_unbox_ty(c, name)
            .or_else(|| find_param_unbox_ty(t, name))
            .or_else(|| find_param_unbox_ty(e, name)),
        SpecExprKind::Block(stmts, tail) => stmts
            .iter()
            .find_map(|s| {
                let val = match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                find_param_unbox_ty(val, name)
            })
            .or_else(|| find_param_unbox_ty(tail, name)),
        SpecExprKind::Match(scrut, arms) => find_param_unbox_ty(scrut, name).or_else(|| {
            arms.iter().find_map(|a| {
                a.guard
                    .as_ref()
                    .and_then(|g| find_param_unbox_ty(g, name))
                    .or_else(|| find_param_unbox_ty(&a.body, name))
            })
        }),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            es.iter().find_map(|e| find_param_unbox_ty(e, name))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => fields
            .iter()
            .find_map(|(_, e)| find_param_unbox_ty(e, name)),
        SpecExprKind::Storage(_, args, _) => args.iter().find_map(|a| find_param_unbox_ty(a, name)),
        _ => None,
    }
}
