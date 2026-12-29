//! Dynamic effect handler body/arm helper emission and `ControlTailOrAbort` analysis.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecOpArm, SpecParam, SpecStmt, SymbolId,
};
use flick_ir::{OpClass, Span};

use super::CodegenError;
use super::cps_analyze::CpsPlan;
use super::cps_handle_util::{
    HandlerCap, bind_capture_in_sub, collapse_single_match, resolve_handler_arg_ty,
    strip_coercions_expr, strip_outer_box,
};
use super::cps_pack::split_app_chain;
use super::dyn_analyze::{is_direct_resume_app, peel_arm_function};
use super::expr::{FnLower, TailContext};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, compute_block_liveness, emit_retain_val};
use super::pattern::simple_param_name;
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};
use super::unboxed_box::{emit_box_value, emit_unbox_value};

fn strip_abstract_expr(expr: &SpecExpr) -> &SpecExpr {
    let mut cur = strip_coercions_expr(expr);
    while let SpecExprKind::Abstract(_, inner) = &cur.kind {
        cur = strip_coercions_expr(inner);
    }
    cur
}

pub(super) fn load_caps_in_sub(
    parent_boxed_vars: &BTreeMap<String, LlvmType>,
    sub: &mut FnLower<'_>,
    ctx_param: &str,
    struct_ty: &str,
    caps: &[HandlerCap],
    field_offset: usize,
    used: &BTreeSet<String>,
) {
    for (idx, (name, ty, is_var)) in caps.iter().enumerate() {
        let fp = sub.fw.fresh_reg("dc.p");
        let fv = sub.fw.fresh_reg("dc.v");
        sub.fw.emit(&format!(
            "{fp} = getelementptr inbounds {struct_ty}, ptr {ctx_param}, i32 0, i32 {}",
            idx + field_offset
        ));
        if *is_var {
            sub.fw.emit(&format!("{fv} = load ptr, ptr {fp}"));
            bind_capture_in_sub(sub, &(name.clone(), *ty, true), &fv);
        } else {
            sub.fw
                .emit(&format!("{fv} = load {}, ptr {fp}", ty.ir_name()));
            let loaded = LlvmVal::new(*ty, fv);
            if sub.catalog.is_managed(*ty) {
                if used.contains(name) {
                    emit_retain_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &loaded);
                    sub.bind_param(name.clone(), loaded);
                }
            } else {
                sub.locals.insert(name.clone(), loaded);
            }
            if let Some(&bty) = parent_boxed_vars.get(name) {
                sub.boxed_vars.insert(name.clone(), bty);
            }
        }
    }
}

pub(super) fn emit_dyn_body_helper(
    lower: &mut FnLower<'_>,
    helper: &str,
    ctx_ty: &str,
    caps: &[HandlerCap],
    body: &SpecExpr,
    body_ty: LlvmType,
    ret_ty: LlvmType,
) -> Result<(), CodegenError> {
    let mut used = BTreeSet::new();
    collect_used_locals(body, &BTreeMap::new(), &mut used);
    let parent_boxed = lower.boxed_vars.clone();
    let parent_inline = lower.inline_handlers.clone();
    let parent_wasm_fail = lower.wasm_fail_plan;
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
    sub.fn_ret_ty = ret_ty;
    sub.loop_scope_prefix.clone_from(&lower.loop_scope_prefix);
    sub.wasm_fail_plan = parent_wasm_fail;
    sub.inline_handlers = parent_inline;
    sub.direct_closures = lower.direct_closures.clone();
    sub.fw.start_block("entry");
    load_caps_in_sub(&parent_boxed, &mut sub, "%ctx", ctx_ty, caps, 1, &used);
    let raw = sub.lower_expr(body)?;
    let coerced = sub.coerce(raw, body_ty);
    if !sub.fw.terminated {
        let outp = sub.fw.fresh_reg("db.outp");
        let out_slot = sub.fw.fresh_reg("db.slot");
        sub.fw.emit(&format!(
            "{outp} = getelementptr inbounds {ctx_ty}, ptr %ctx, i32 0, i32 0"
        ));
        sub.fw.emit(&format!("{out_slot} = load ptr, ptr {outp}"));
        sub.fw.emit(&format!(
            "store {} {}, ptr {out_slot}",
            body_ty.ir_name(),
            coerced.repr
        ));
        sub.trim_owned(&BTreeSet::new());
        sub.fw.emit_term("ret void");
    }
    sub.mw.push_function(&format!(
        "define internal void @{helper}(ptr %ctx) {{\n{}}}",
        sub.fw
    ));
    Ok(())
}

pub(super) fn emit_dyn_op_helper(
    lower: &mut FnLower<'_>,
    op_sym: &str,
    env_ty: &str,
    caps: &[HandlerCap],
    effect: &str,
    op_arm: &SpecOpArm,
    span: Span,
) -> Result<(), CodegenError> {
    let (dict_names, params, raw_body) = peel_arm_function(&op_arm.function);
    let is_control = op_arm.class == OpClass::Control;
    let val_params = if is_control && !params.is_empty() {
        &params[..params.len() - 1]
    } else {
        params
    };
    let resume_name = is_control
        .then(|| {
            params
                .last()
                .map(|p| simple_param_name(&p.pat, params.len() - 1))
        })
        .flatten();

    let mut used = BTreeSet::new();
    collect_used_locals(raw_body, &BTreeMap::new(), &mut used);

    let parent_boxed = lower.boxed_vars.clone();
    let parent_inline = lower.inline_handlers.clone();
    let parent_wasm_fail = lower.wasm_fail_plan;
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
    sub.wasm_fail_plan = parent_wasm_fail;
    sub.inline_handlers = parent_inline;
    sub.direct_closures = lower.direct_closures.clone();
    sub.fw.start_block("entry");
    load_caps_in_sub(&parent_boxed, &mut sub, "%env", env_ty, caps, 0, &used);

    let arm_body = bind_dyn_arm_params(
        &mut sub,
        effect,
        op_arm,
        &dict_names,
        val_params,
        raw_body,
        "%args",
        &used,
        span,
    )?;

    if let Some(res_name) = resume_name {
        lower_dyn_control_tail(&mut sub, arm_body, &res_name, "%frame")?;
    } else {
        let val = sub.lower_expr(arm_body)?;
        if !sub.fw.terminated {
            let boxed = emit_box_value(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &val);
            sub.trim_owned(&BTreeSet::new());
            sub.fw.emit_term(&format!("ret ptr {}", boxed.repr));
        }
    }

    sub.mw.push_function(&format!(
        "define internal ptr @{op_sym}(ptr %env, ptr %args, i32 %nargs, ptr %frame) {{\n{}}}",
        sub.fw
    ));
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "unpacks dict and value parameters from boxed args array into sub lowering environment"
)]
fn bind_dyn_arm_params<'a>(
    sub: &mut FnLower<'_>,
    effect: &str,
    op_arm: &SpecOpArm,
    dict_names: &[String],
    val_params: &[SpecParam],
    raw_body: &'a SpecExpr,
    args_ptr: &str,
    used: &BTreeSet<String>,
    span: Span,
) -> Result<&'a SpecExpr, CodegenError> {
    let mut slot_idx = 0usize;
    for dname in dict_names {
        let dp = sub.fw.fresh_reg("dd.p");
        let dv = sub.fw.fresh_reg("dd.v");
        sub.fw.emit(&format!(
            "{dp} = getelementptr inbounds ptr, ptr {args_ptr}, i32 {slot_idx}"
        ));
        sub.fw.emit(&format!("{dv} = load ptr, ptr {dp}"));
        sub.bind_param(dname.clone(), LlvmVal::new(LlvmType::Ptr, dv));
        slot_idx += 1;
    }

    let lambda_expr = strip_abstract_expr(&op_arm.function);
    let fun_param_tys = lambda_expr
        .ty
        .as_ref()
        .map_or_default(|t| split_fun_type(t, val_params.len()).0);

    if val_params.len() == 1 && dict_names.is_empty() {
        let (param_pat, collapsed_body, collapsed_rep) =
            collapse_single_match(&val_params[0].pat, raw_body);
        let arm_body = strip_outer_box(collapsed_body);
        let (arg_ty, arg_ty_ref) = resolve_handler_arg_ty(
            sub,
            (effect, &op_arm.name),
            fun_param_tys.first(),
            collapsed_rep,
            val_params.first(),
            &param_pat,
            arm_body,
        );
        let ap = sub.fw.fresh_reg("da.p");
        let av = sub.fw.fresh_reg("da.v");
        sub.fw.emit(&format!(
            "{ap} = getelementptr inbounds ptr, ptr {args_ptr}, i32 {slot_idx}"
        ));
        sub.fw.emit(&format!("{av} = load ptr, ptr {ap}"));
        let unboxed = emit_unbox_value(
            sub.catalog,
            sub.mw,
            sub.rt,
            &mut sub.fw,
            &LlvmVal::new(LlvmType::Ptr, av),
            arg_ty,
            true,
        );
        let mut body_used = used.clone();
        collect_used_locals(arm_body, &sub.direct_closures, &mut body_used);
        sub.bind_irrefutable_pat(&param_pat, unboxed, arg_ty_ref.as_ref(), &body_used, span)?;
        return Ok(arm_body);
    }

    let arm_body = strip_outer_box(raw_body);
    let mut body_used = used.clone();
    collect_used_locals(arm_body, &sub.direct_closures, &mut body_used);
    for (idx, p) in val_params.iter().enumerate() {
        let ty_ref = fun_param_tys.get(idx);
        let arg_ty = llvm_type_of_rep_unboxed(sub.program, sub.catalog, &p.rep, ty_ref);
        let ap = sub.fw.fresh_reg("da.p");
        let av = sub.fw.fresh_reg("da.v");
        sub.fw.emit(&format!(
            "{ap} = getelementptr inbounds ptr, ptr {args_ptr}, i32 {slot_idx}"
        ));
        sub.fw.emit(&format!("{av} = load ptr, ptr {ap}"));
        let unboxed = emit_unbox_value(
            sub.catalog,
            sub.mw,
            sub.rt,
            &mut sub.fw,
            &LlvmVal::new(LlvmType::Ptr, av),
            arg_ty,
            true,
        );
        sub.bind_irrefutable_pat(&p.pat, unboxed, ty_ref, &body_used, span)?;
        slot_idx += 1;
    }
    Ok(arm_body)
}

pub(super) fn lower_abort_arm_inline(
    lower: &mut FnLower<'_>,
    effect: &str,
    op_arm: &SpecOpArm,
    args_slot: &str,
    ret_ty: LlvmType,
    live_after: &BTreeSet<String>,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    let (dict_names, params, raw_body) = peel_arm_function(&op_arm.function);
    let mut used = live_after.clone();
    collect_used_locals(raw_body, &lower.direct_closures, &mut used);
    let arm_body = bind_dyn_arm_params(
        lower,
        effect,
        op_arm,
        &dict_names,
        params,
        raw_body,
        args_slot,
        &used,
        span,
    )?;
    let val = lower.lower_expr_live(arm_body, live_after)?;
    Ok(lower.coerce(val, ret_ty))
}

fn lower_dyn_control_tail(
    sub: &mut FnLower<'_>,
    expr: &SpecExpr,
    resume_name: &str,
    frame_reg: &str,
) -> Result<(), CodegenError> {
    let raw = strip_coercions_expr(expr);
    if let Some(arg) = is_direct_resume_app(raw, resume_name) {
        let v = sub.lower_expr(arg)?;
        if !sub.fw.terminated {
            let boxed = emit_box_value(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &v);
            sub.trim_owned(&BTreeSet::new());
            sub.fw.emit_term(&format!("ret ptr {}", boxed.repr));
        }
        return Ok(());
    }
    match &raw.kind {
        SpecExprKind::Block(stmts, tail) => {
            let saved_locals = sub.locals.clone();
            let saved_direct = sub.direct_closures.clone();
            let saved_vars = sub.vars.clone();
            sub.var_scopes.push(Vec::new());
            let mut shadowed_owned = BTreeMap::new();
            let mut block_locals = Vec::new();
            let live_vec =
                compute_block_liveness(stmts, tail, &BTreeSet::new(), &sub.direct_closures);
            for (idx, stmt) in stmts.iter().enumerate() {
                sub.lower_stmt_live_ctx(
                    stmt,
                    &stmts[idx + 1..],
                    tail,
                    &live_vec[idx],
                    &BTreeSet::new(),
                    &mut shadowed_owned,
                    &mut block_locals,
                )?;
                if sub.fw.terminated {
                    sub.var_scopes.pop();
                    sub.locals = saved_locals;
                    sub.direct_closures = saved_direct;
                    sub.vars = saved_vars;
                    return Ok(());
                }
            }
            lower_dyn_control_tail(sub, tail, resume_name, frame_reg)?;
            sub.var_scopes.pop();
            sub.locals = saved_locals;
            sub.direct_closures = saved_direct;
            sub.vars = saved_vars;
            Ok(())
        }
        SpecExprKind::If(cond, then_br, else_br) => {
            let mut branch_used = BTreeSet::new();
            collect_used_locals(then_br, &sub.direct_closures, &mut branch_used);
            collect_used_locals(else_br, &sub.direct_closures, &mut branch_used);
            let c = sub.lower_expr_live(cond, &branch_used)?;
            let c = sub.coerce(c, LlvmType::I1);
            let lt = sub.fw.fresh_label("dc.t");
            let le = sub.fw.fresh_label("dc.e");
            sub.emit_cond_br(&c.repr, &lt, &le);
            let saved_owned = sub.owned.clone();
            sub.fw.start_block(&lt);
            lower_dyn_control_tail(sub, then_br, resume_name, frame_reg)?;
            sub.owned = saved_owned;
            sub.fw.start_block(&le);
            lower_dyn_control_tail(sub, else_br, resume_name, frame_reg)?;
            Ok(())
        }
        _ => {
            let val = sub.lower_expr(raw)?;
            if !sub.fw.terminated {
                let boxed = emit_box_value(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &val);
                sub.trim_owned(&BTreeSet::new());
                sub.fw.emit(&format!(
                    "call void @flick_dyn_control_abort(ptr {frame_reg}, ptr {})",
                    boxed.repr
                ));
                sub.fw.emit_term("unreachable");
            }
            Ok(())
        }
    }
}

pub(super) fn callee_body_specializable(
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
        SpecExprKind::Handle(_) => false,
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
                SpecExprKind::CallDirect { target, .. } => !cps_plan.fn_has_any_effect(target),
                SpecExprKind::Perform { effect, op, .. } => {
                    covered.contains(&(effect.clone(), op.clone()))
                }
                _ => {
                    !cps_plan.expr_calls_cps_fn(expr)
                        && !cps_plan.expr_calls_effectful_fn(expr, covered)
                        && !cps_plan.expr_may_suspend(expr, covered)
                }
            }
        }
        SpecExprKind::CallDirect { target, .. } => !cps_plan.fn_has_any_effect(target),
        _ => {
            !cps_plan.expr_calls_cps_fn(expr)
                && !cps_plan.expr_calls_effectful_fn(expr, covered)
                && !cps_plan.expr_may_suspend(expr, covered)
        }
    }
}

/// Returns `true` if `expr` contains a direct call to any `may_suspend` function.
pub(super) fn expr_calls_cps_fn(expr: &SpecExpr, may_suspend: &BTreeSet<SymbolId>) -> bool {
    match &expr.kind {
        SpecExprKind::CallDirect { target, .. } => may_suspend.contains(target),
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg) => {
            expr_calls_cps_fn(func, may_suspend) || expr_calls_cps_fn(arg, may_suspend)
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
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Dicts(e, _) => expr_calls_cps_fn(e, may_suspend),
        SpecExprKind::If(c, t, e) => {
            expr_calls_cps_fn(c, may_suspend)
                || expr_calls_cps_fn(t, may_suspend)
                || expr_calls_cps_fn(e, may_suspend)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| {
                let v = match s {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                expr_calls_cps_fn(v, may_suspend)
            }) || expr_calls_cps_fn(tail, may_suspend)
        }
        SpecExprKind::Match(s, arms) => {
            expr_calls_cps_fn(s, may_suspend)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_calls_cps_fn(g, may_suspend))
                        || expr_calls_cps_fn(&a.body, may_suspend)
                })
        }
        SpecExprKind::Loop { condition, body } => {
            expr_calls_cps_fn(condition, may_suspend) || expr_calls_cps_fn(body, may_suspend)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_calls_cps_fn(c, may_suspend))
                || expr_calls_cps_fn(body, may_suspend)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => expr_calls_cps_fn(v, may_suspend),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            es.iter().any(|e| expr_calls_cps_fn(e, may_suspend))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => fields
            .iter()
            .any(|(_, e)| expr_calls_cps_fn(e, may_suspend)),
        _ => false,
    }
}
