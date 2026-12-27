//! Capture and return-clause helpers for selective-CPS deep handlers (`#2532`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat, ValueRep};
use flick_ir::{Span, TypeRef};

use super::CodegenError;
use super::cps::lower_cps_expr;
use super::expr::{FnLower, TailContext};
use super::numeric::LlvmVal;
use super::ownership::collect_used_locals;
use super::types::{LlvmType, split_fun_type};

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
    sub.fw.start_block("entry");
    for (idx, cap) in body_caps.iter().enumerate() {
        bind_capture_in_sub(&mut sub, cap, &format!("%bc.{idx}"));
    }
    lower_cps_expr(&mut sub, body, "%cps.out", body_ty)?;

    let mut hdr = format_cap_params(body_caps, "bc");
    hdr.push_str("ptr %cps.out");
    sub.mw.push_function(&format!(
        "define internal i32 @{body_fn}({hdr}) {{\n{}}}",
        sub.fw.buf
    ));
    Ok(())
}
