//! Fast-path handler lowering for `flick/native` (`#2530`, `#2532`, `#2540`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::rc::Rc;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecHandler, SpecOpArm, SpecPat, SpecStmt, SpecializedDef, SymbolId,
    ValueRep,
};
use flick_ir::{OpClass, Span, TypeRef};

use super::CodegenError;
use super::cps_analyze::CpsPlan;
use super::cps_handle::{ResumeHandle, ResumeKind};
use super::cps_handle_util::{
    apply_return_clause, collapse_single_match, strip_coercions_expr, strip_outer_box,
};
use super::cps_pack::split_app_chain;
use super::expr::{FnLower, TailContext};
use super::ir_writer::SourceMapEntry;
use super::numeric::LlvmVal;
use super::ownership::collect_used_locals;
use super::pattern::{
    InlineOpArm, collect_inline_handlers, collect_pat_binders, simple_param_name,
};
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};

/// Zero-frame fast-path lowering before selective-CPS deep handler lowering.
pub(super) fn try_lower_fast_handle(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    whole: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<Option<LlvmVal>, CodegenError> {
    if !handler.errors.is_empty() {
        return Ok(None);
    }
    let span = whole.span;
    let body_ty = llvm_type_of_rep_unboxed(
        lower.program,
        lower.catalog,
        &handler.body.rep,
        handler.body.ty.as_ref(),
    );
    let ret_ty = resolve_handler_ret_ty(lower, handler, whole, body_ty);

    // Path 1: closed pure tail-resumptive inline handlers.
    if let Ok(added) = collect_inline_handlers(&handler.effects, span) {
        let mut next_covered: BTreeSet<(String, String)> =
            lower.inline_handlers.keys().cloned().collect();
        next_covered.extend(added.keys().cloned());

        // 1a. Lexical effects only.
        if !lower.cps_plan.expr_calls_cps_fn(&handler.body)
            && !lower
                .cps_plan
                .expr_may_suspend(&handler.body, &next_covered)
        {
            let mut body_live = live_after.clone();
            if let Some(rc) = &handler.ret {
                collect_used_locals(rc, &lower.direct_closures, &mut body_live);
            }
            let saved = lower.inline_handlers.clone();
            lower
                .inline_handlers
                .extend(added.into_iter().map(|(k, arm)| (k, Rc::new(arm))));
            let body_val = lower.lower_expr_live(&handler.body, &body_live)?;
            lower.inline_handlers = saved;
            let out = finish_with_ret(lower, handler, body_val, ret_ty, live_after, span)?;
            return Ok(Some(out));
        }

        // 1b. Direct call to a closed self-tail-recursive callee.
        if let Some(out) = try_lower_specialized_callee(
            lower,
            handler,
            &added,
            &next_covered,
            ret_ty,
            live_after,
            span,
        )? {
            return Ok(Some(out));
        }
    }

    // Path 2: direct single-perform body when release optimizations are enabled.
    if !lower.handler_fast_path {
        return Ok(None);
    }
    try_lower_direct_single_perform(lower, handler, body_ty, ret_ty, live_after, span)
}

pub(super) fn resolve_handler_ret_ty(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    whole: &SpecExpr,
    body_ty: LlvmType,
) -> LlvmType {
    if let Some(r) = &handler.ret {
        if whole.ty.is_some() || !matches!(whole.rep, ValueRep::Boxed) {
            llvm_type_of_rep_unboxed(lower.program, lower.catalog, &whole.rep, whole.ty.as_ref())
        } else if let Some(t) = r.ty.as_ref() {
            let (_, rty) = split_fun_type(t, 1);
            lower.catalog.resolve_type(lower.program, &rty)
        } else if let SpecExprKind::Lambda { body, .. } = &strip_coercions_expr(r).kind {
            let ret_body = strip_outer_box(body);
            llvm_type_of_rep_unboxed(
                lower.program,
                lower.catalog,
                &ret_body.rep,
                ret_body.ty.as_ref(),
            )
        } else {
            body_ty
        }
    } else {
        body_ty
    }
}

fn finish_with_ret(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    body_val: LlvmVal,
    ret_ty: LlvmType,
    live_after: &BTreeSet<String>,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    if let Some(ret_clause) = &handler.ret {
        let saved_locals = lower.locals.clone();
        let out = apply_return_clause(
            lower,
            ret_clause,
            body_val,
            handler.body.ty.as_ref(),
            ret_ty,
            span,
        )?;
        lower.trim_owned(live_after);
        lower.locals = saved_locals;
        Ok(out)
    } else {
        Ok(lower.coerce(body_val, ret_ty))
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "specializes a closed self-tail-recursive callee under pure inline handlers"
)]
fn try_lower_specialized_callee(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    added: &BTreeMap<(String, String), InlineOpArm>,
    next_covered: &BTreeSet<(String, String)>,
    ret_ty: LlvmType,
    live_after: &BTreeSet<String>,
    span: Span,
) -> Result<Option<LlvmVal>, CodegenError> {
    // Handler arms must not capture outer locals when specializing a standalone callee.
    if added
        .values()
        .any(|arm| inline_arm_captures_outer(arm, lower))
    {
        return Ok(None);
    }
    let body_stripped = strip_coercions_expr(&handler.body);
    let (head, args) = split_app_chain(body_stripped);
    let SpecExprKind::CallDirect { target, dicts } = &head.kind else {
        return Ok(None);
    };
    if !dicts.is_empty() || !lower.cps_plan.fn_may_suspend(target) {
        return Ok(None);
    }
    if args
        .iter()
        .any(|a| lower.cps_plan.expr_may_suspend(a, next_covered))
    {
        return Ok(None);
    }
    let Some(def) = lower.specialized.definitions.get(target) else {
        return Ok(None);
    };
    let Some(sig) = lower.sigs.get(target).cloned() else {
        return Ok(None);
    };
    if args.len() != sig.params.len() {
        return Ok(None);
    }
    let def_body = match &def.body.kind {
        SpecExprKind::Lambda { body, .. } => body.as_ref(),
        _ => &def.body,
    };
    if !callee_body_specializable(def_body, target, next_covered, lower.cps_plan, true) {
        return Ok(None);
    }

    let spec_id = lower.mw.source_map.len();
    let spec_fn = format!("__flick_hspec_{spec_id}");
    lower.mw.source_map.push(SourceMapEntry {
        symbol: spec_fn.clone(),
        file: "<handle:spec>".into(),
        line: 0,
        column: 0,
    });

    let param_slots: Vec<(String, LlvmType)> = sig
        .params
        .iter()
        .enumerate()
        .map(|(i, (_, pty))| (format!("%tparam.{i}"), *pty))
        .collect();
    let tail_ctx = TailContext::LoopSelf {
        self_sym: target.clone(),
        header_lbl: "tail.loop".into(),
        param_slots: param_slots.clone(),
    };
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
        tail_ctx,
    );
    sub.fn_ret_ty = sig.ret;
    sub.wasm_fail_plan = lower.wasm_fail_plan;
    sub.inline_handlers = lower.inline_handlers.clone();
    sub.inline_handlers.extend(
        added
            .iter()
            .map(|(k, arm)| (k.clone(), Rc::new(arm.clone()))),
    );
    sub.fw.start_block("entry");
    for (idx, (slot, pty)) in param_slots.iter().enumerate() {
        sub.fw.emit(&format!("{slot} = alloca {}", pty.ir_name()));
        sub.fw
            .emit(&format!("store {} %p.{idx}, ptr {slot}", pty.ir_name()));
    }
    sub.fw.emit_term("br label %tail.loop");
    sub.fw.start_block("tail.loop");
    let mut loop_vals = Vec::with_capacity(sig.params.len());
    for (idx, ((_, pty), (slot, _))) in sig.params.iter().zip(&param_slots).enumerate() {
        let reg = format!("%pv.{idx}");
        sub.fw
            .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
        loop_vals.push(LlvmVal::new(*pty, reg));
    }
    bind_specialized_params(&mut sub, def, &sig.params, &loop_vals, span)?;
    sub.lower_tail(def_body, sig.ret)?;

    let mut param_sig = String::new();
    for (idx, (_, pty)) in sig.params.iter().enumerate() {
        if idx > 0 {
            param_sig.push_str(", ");
        }
        let _ = write!(param_sig, "{} %p.{idx}", pty.ir_name());
    }
    sub.mw.push_function(&format!(
        "define internal {} @{spec_fn}({param_sig}) nounwind {{\n{}}}",
        sig.ret.ir_name(),
        sub.fw.buf
    ));

    let mut arg_live = live_after.clone();
    if let Some(rc) = &handler.ret {
        collect_used_locals(rc, &lower.direct_closures, &mut arg_live);
    }
    let evaled = lower.eval_args(&args, &sig.params, &arg_live)?;
    let mut call_args = String::new();
    for (idx, val) in evaled.iter().enumerate() {
        if idx > 0 {
            call_args.push_str(", ");
        }
        let _ = write!(call_args, "{} {}", val.ty.ir_name(), val.repr);
    }
    let res = lower.fw.fresh_reg("hspec.out");
    lower.fw.emit(&format!(
        "{res} = call {} @{spec_fn}({call_args})",
        sig.ret.ir_name()
    ));
    let body_val = LlvmVal::new(sig.ret, res);
    let out = finish_with_ret(lower, handler, body_val, ret_ty, live_after, span)?;
    Ok(Some(out))
}

fn bind_specialized_params(
    sub: &mut FnLower<'_>,
    def: &SpecializedDef,
    sig_params: &[(String, LlvmType)],
    vals: &[LlvmVal],
    span: Span,
) -> Result<(), CodegenError> {
    if let SpecExprKind::Lambda { params, body } = &def.body.kind
        && params.len() == vals.len()
    {
        let param_tys = def
            .ty
            .as_ref()
            .map_or_default(|t| split_fun_type(t, params.len()).0);
        let mut used = BTreeSet::new();
        collect_used_locals(body, &sub.direct_closures, &mut used);
        for (idx, (p, val)) in params.iter().zip(vals).enumerate() {
            sub.bind_irrefutable_pat(&p.pat, val.clone(), param_tys.get(idx), &used, span)?;
        }
        return Ok(());
    }
    for ((name, _), val) in sig_params.iter().zip(vals) {
        sub.bind_param(name.clone(), val.clone());
    }
    Ok(())
}

fn inline_arm_captures_outer(arm: &InlineOpArm, lower: &FnLower<'_>) -> bool {
    let mut param_binders = Vec::new();
    collect_pat_binders(&arm.param_pat, &mut param_binders);
    let bound: BTreeSet<&str> = param_binders.into_iter().collect();
    let mut used = BTreeSet::new();
    collect_used_locals(&arm.body, &lower.direct_closures, &mut used);
    used.iter()
        .any(|name| !bound.contains(name.as_str()) && lower.locals.contains_key(name))
}

fn callee_body_specializable(
    expr: &SpecExpr,
    self_sym: &SymbolId,
    covered: &BTreeSet<(String, String)>,
    cps_plan: &CpsPlan,
    in_tail: bool,
) -> bool {
    match &expr.kind {
        SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. }
        | SpecExprKind::Lift(inner, _) => {
            callee_body_specializable(inner, self_sym, covered, cps_plan, in_tail)
        }
        SpecExprKind::If(c, t, e) => {
            !cps_plan.expr_may_suspend(c, covered)
                && callee_body_specializable(t, self_sym, covered, cps_plan, in_tail)
                && callee_body_specializable(e, self_sym, covered, cps_plan, in_tail)
        }
        SpecExprKind::Match(s, arms) => {
            !cps_plan.expr_may_suspend(s, covered)
                && arms.iter().all(|a| {
                    a.guard
                        .as_ref()
                        .is_none_or(|g| !cps_plan.expr_may_suspend(g, covered))
                        && callee_body_specializable(&a.body, self_sym, covered, cps_plan, in_tail)
                })
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().all(|s| match s {
                SpecStmt::Let { value, .. }
                | SpecStmt::Var { value, .. }
                | SpecStmt::Assign(_, value)
                | SpecStmt::Expr(value)
                | SpecStmt::Fun { value, .. } => !cps_plan.expr_may_suspend(value, covered),
            }) && callee_body_specializable(tail, self_sym, covered, cps_plan, in_tail)
        }
        SpecExprKind::App { .. } => {
            let (head, args) = split_app_chain(expr);
            if args.iter().any(|a| cps_plan.expr_may_suspend(a, covered)) {
                return false;
            }
            match &head.kind {
                SpecExprKind::CallDirect { target, dicts }
                    if dicts.is_empty() && target == self_sym =>
                {
                    in_tail
                }
                SpecExprKind::CallDirect { target, .. } => !cps_plan.fn_may_suspend(target),
                SpecExprKind::Perform { effect, op, .. } => {
                    covered.contains(&(effect.clone(), op.clone()))
                }
                _ => !cps_plan.expr_calls_cps_fn(expr) && !cps_plan.expr_may_suspend(expr, covered),
            }
        }
        SpecExprKind::CallDirect { target, .. } => !cps_plan.fn_may_suspend(target),
        _ => !cps_plan.expr_calls_cps_fn(expr) && !cps_plan.expr_may_suspend(expr, covered),
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "reduces direct single-perform handler arms inline with one-shot resume guard"
)]
fn try_lower_direct_single_perform(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    body_ty: LlvmType,
    ret_ty: LlvmType,
    live_after: &BTreeSet<String>,
    span: Span,
) -> Result<Option<LlvmVal>, CodegenError> {
    let body_stripped = strip_coercions_expr(&handler.body);
    let covered: BTreeSet<(String, String)> = lower.inline_handlers.keys().cloned().collect();
    let (effect, op, arg_opt): (&str, &str, Option<&SpecExpr>) = match &body_stripped.kind {
        SpecExprKind::Perform { effect, op, .. } => (effect.as_str(), op.as_str(), None),
        SpecExprKind::App {
            func,
            arg,
            arg_first: false,
            ..
        } => {
            let SpecExprKind::Perform { effect, op, .. } = &strip_coercions_expr(func).kind else {
                return Ok(None);
            };
            if lower.cps_plan.expr_may_suspend(arg, &covered) {
                return Ok(None);
            }
            (effect.as_str(), op.as_str(), Some(arg.as_ref()))
        }
        _ => return Ok(None),
    };

    let Some(op_arm) = find_op_arm(handler, effect, op) else {
        return Ok(None);
    };
    let lambda_expr = strip_coercions_expr(&op_arm.function);
    let SpecExprKind::Lambda { params, body } = &lambda_expr.kind else {
        return Ok(None);
    };
    let arm_param_tys = lambda_expr
        .ty
        .as_ref()
        .map_or_default(|t| split_fun_type(t, params.len()).0);
    let (param_pat, raw_arm_body, collapsed_rep) = match params.first() {
        Some(p) => collapse_single_match(&p.pat, body),
        None => (SpecPat::Wild, body.as_ref(), None),
    };
    let arm_body = strip_outer_box(raw_arm_body);
    let arg_ty = match (collapsed_rep, params.first()) {
        (Some(rep), _) => {
            llvm_type_of_rep_unboxed(lower.program, lower.catalog, rep, arm_param_tys.first())
        }
        (None, Some(p)) => {
            llvm_type_of_rep_unboxed(lower.program, lower.catalog, &p.rep, arm_param_tys.first())
        }
        (None, None) => LlvmType::I32,
    };

    let mut arg_live = live_after.clone();
    collect_used_locals(arm_body, &lower.direct_closures, &mut arg_live);
    if let Some(rc) = &handler.ret {
        collect_used_locals(rc, &lower.direct_closures, &mut arg_live);
    }
    let arg_val = if let Some(arg_expr) = arg_opt {
        let v = lower.lower_expr_live(strip_outer_box(arg_expr), &arg_live)?;
        lower.coerce(v, arg_ty)
    } else {
        LlvmVal::unit()
    };

    let saved_locals = lower.locals.clone();
    let mut body_used = BTreeSet::new();
    collect_used_locals(arm_body, &lower.direct_closures, &mut body_used);
    lower.bind_irrefutable_pat(&param_pat, arg_val, arm_param_tys.first(), &body_used, span)?;

    let mut post_arm_live = live_after.clone();
    if let Some(rc) = &handler.ret {
        collect_used_locals(rc, &lower.direct_closures, &mut post_arm_live);
    }

    let result = match op_arm.class {
        OpClass::Abort => {
            let val = lower.lower_expr_live(arm_body, live_after)?;
            lower.coerce(val, ret_ty)
        }
        OpClass::Tail => {
            let val = lower.lower_expr_live(arm_body, &post_arm_live)?;
            finish_with_ret(lower, handler, val, ret_ty, live_after, span)?
        }
        OpClass::Control => {
            let resume_name = params
                .get(1)
                .map_or_else(|| "resume".into(), |p| simple_param_name(&p.pat, 1));
            let consumed_slot = lower.fw.fresh_reg("dres.used");
            lower.fw.emit_alloca(&consumed_slot, "i1");
            lower
                .fw
                .emit(&format!("store i1 false, ptr {consumed_slot}"));
            let prev_handle = lower.resume_handles.insert(
                resume_name.clone(),
                ResumeHandle {
                    consumed_slot,
                    ret_ty,
                    kind: ResumeKind::DirectReturn {
                        ret_clause: handler.ret.clone().map(Box::new),
                        body_ty,
                        body_ty_ref: handler.body.ty.clone(),
                        span,
                    },
                },
            );
            let val = lower.lower_expr_live(arm_body, &post_arm_live)?;
            if let Some(old) = prev_handle {
                lower.resume_handles.insert(resume_name, old);
            } else {
                lower.resume_handles.remove(&resume_name);
            }
            lower.coerce(val, ret_ty)
        }
    };
    lower.trim_owned(live_after);
    lower.locals = saved_locals;
    Ok(Some(result))
}

#[expect(
    clippy::too_many_arguments,
    reason = "lowers direct single-perform one-shot resume with double-resume guard and optional return clause"
)]
pub(super) fn lower_direct_resume(
    lower: &mut FnLower<'_>,
    consumed_slot: &str,
    ret_clause: Option<&SpecExpr>,
    body_ty: LlvmType,
    body_ty_ref: Option<&TypeRef>,
    ret_ty: LlvmType,
    span: Span,
    arg: &LlvmVal,
) -> Result<LlvmVal, CodegenError> {
    let already = lower.fw.fresh_reg("dres.dup");
    let lbl_dup = lower.fw.fresh_label("dres.trap");
    let lbl_go = lower.fw.fresh_label("dres.go");
    lower
        .fw
        .emit(&format!("{already} = load i1, ptr {consumed_slot}"));
    lower.fw.emit_term(&format!(
        "br i1 {already}, label %{lbl_dup}, label %{lbl_go}"
    ));
    lower.fw.start_block(&lbl_dup);
    lower.fw.emit("call void @llvm.trap()");
    lower.fw.emit_term("unreachable");

    lower.fw.start_block(&lbl_go);
    lower
        .fw
        .emit(&format!("store i1 true, ptr {consumed_slot}"));
    let body_val = lower.coerce(arg.clone(), body_ty);
    if let Some(rc) = ret_clause {
        let saved_locals = lower.locals.clone();
        let out = apply_return_clause(lower, rc, body_val, body_ty_ref, ret_ty, span)?;
        lower.locals = saved_locals;
        Ok(out)
    } else {
        Ok(lower.coerce(body_val, ret_ty))
    }
}

fn find_op_arm<'a>(handler: &'a SpecHandler, effect: &str, op: &str) -> Option<&'a SpecOpArm> {
    handler
        .effects
        .iter()
        .find(|ef| ef.effect == effect)
        .and_then(|ef| ef.operations.iter().find(|a| a.name == op))
}
