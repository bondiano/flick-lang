//! Selective-CPS deep handler lowering (`#2532`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecHandler, SpecOpArm, SpecPat};
use flick_ir::{OpClass, Span};

use super::CodegenError;
use super::cps_analyze::effect_op_ids;
use super::cps_handle_util::{
    HandlerCap, append_capture_arg, apply_return_clause, bind_capture_in_sub,
    collapse_single_match, emit_handler_body_fn, format_cap_params, resolve_capture_slots,
    resolve_handler_arg_ty, strip_coercions_expr, strip_outer_box,
};
use super::cps_pack::{collect_used_vars, pack_val_to_i64, unpack_i64_to_val};
use super::expr::{FnLower, TailContext};
use super::handle_fast::{lower_direct_resume, resolve_handler_ret_ty};
use super::ir_writer::SourceMapEntry;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_retain_val};
use super::pattern::{simple_param_name, unwrap_tail_resume_any};
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};
use flick_ir::TypeRef;

/// Direct (zero-closure-alloc) one-shot `resume` handle bound inside a handler arm.
#[derive(Debug, Clone)]
pub struct ResumeHandle {
    pub consumed_slot: String,
    pub ret_ty: LlvmType,
    pub kind: ResumeKind,
}

/// Strategy for lowering a direct one-shot `resume(arg)` invocation.
#[derive(Debug, Clone)]
pub enum ResumeKind {
    /// Drives a suspended CPS continuation frame and re-enters the deep dispatcher.
    CpsFrame {
        frame_repr: String,
        dispatch_fn: String,
        dispatch_caps: Vec<(String, LlvmType, bool)>,
    },
    /// Direct single-perform handler: continuation is just the optional `return` clause.
    DirectReturn {
        ret_clause: Option<Box<SpecExpr>>,
        body_ty: LlvmType,
        body_ty_ref: Option<TypeRef>,
        span: Span,
    },
}

/// Lowers a non-inlineable `SpecHandler` via selective CPS + deep handler dispatch.
pub fn lower_cps_handle(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    whole: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    let span = whole.span;
    if !handler.errors.is_empty() {
        return Err(CodegenError::at(
            span,
            "error handler clauses are not yet supported in selective CPS",
        ));
    }
    lower.rt.require_cps(lower.mw);
    lower.rt.require_trap(lower.mw);

    let body_ty = llvm_type_of_rep_unboxed(
        lower.program,
        lower.catalog,
        &handler.body.rep,
        handler.body.ty.as_ref(),
    );
    let ret_ty = resolve_handler_ret_ty(lower, handler, whole, body_ty);

    let mut body_locals = BTreeSet::new();
    let mut body_vars = BTreeSet::new();
    collect_used_locals(&handler.body, &lower.direct_closures, &mut body_locals);
    collect_used_vars(&handler.body, &mut body_vars);
    let body_caps = resolve_capture_slots(lower, &body_locals, &body_vars);

    let mut arm_locals = BTreeSet::new();
    let mut arm_vars = BTreeSet::new();
    if let Some(r) = &handler.ret {
        collect_used_locals(r, &lower.direct_closures, &mut arm_locals);
        collect_used_vars(r, &mut arm_vars);
    }
    for eff in &handler.effects {
        for op in &eff.operations {
            collect_used_locals(&op.function, &lower.direct_closures, &mut arm_locals);
            collect_used_vars(&op.function, &mut arm_vars);
        }
    }
    let hdl_caps = resolve_capture_slots(lower, &arm_locals, &arm_vars);

    let hdl_id = lower.mw.source_map.len();
    let body_fn = format!("__flick_cps_body_{hdl_id}");
    let dispatch_fn = format!("__flick_hdl_dispatch_{hdl_id}");
    lower.mw.source_map.push(SourceMapEntry {
        symbol: body_fn.clone(),
        file: "<cps:body>".into(),
        line: 0,
        column: 0,
    });
    lower.mw.source_map.push(SourceMapEntry {
        symbol: dispatch_fn.clone(),
        file: "<cps:dispatch>".into(),
        line: 0,
        column: 0,
    });

    // 1. Emit `@__flick_cps_body_<id>(body_caps..., ptr %cps.out) -> i32`.
    emit_handler_body_fn(lower, &body_fn, &body_caps, &handler.body, body_ty)?;

    // 2. Emit deep handler dispatcher `@__flick_hdl_dispatch_<id>(hdl_caps..., ptr %res_in) -> <ret_ty>`.
    emit_handler_dispatch_fn(
        lower,
        &dispatch_fn,
        &hdl_caps,
        handler,
        body_ty,
        ret_ty,
        span,
    )?;

    // 3. Emit call site: invoke body step, then dispatch result!
    let mut body_live = live_after.clone();
    for (name, _, is_var) in &hdl_caps {
        if !*is_var {
            body_live.insert(name.clone());
        }
    }
    let mut body_arg_str = String::new();
    for (idx, cap) in body_caps.iter().enumerate() {
        let mut cap_live = body_live.clone();
        for (later, _, iv) in &body_caps[idx + 1..] {
            if !*iv {
                cap_live.insert(later.clone());
            }
        }
        append_capture_arg(lower, cap, &cap_live, span, &mut body_arg_str)?;
    }
    let res_slot = lower.fw.fresh_reg("hdl.res");
    lower.fw.emit_alloca(&res_slot, "%flick_cps_res");
    let _ = write!(body_arg_str, "ptr {res_slot}");
    let body_tag = lower.fw.fresh_reg("hdl.btag");
    lower
        .fw
        .emit(&format!("{body_tag} = call i32 @{body_fn}({body_arg_str})"));

    let mut disp_arg_str = String::new();
    for (idx, cap) in hdl_caps.iter().enumerate() {
        let mut cap_live = live_after.clone();
        for (later, _, iv) in &hdl_caps[idx + 1..] {
            if !*iv {
                cap_live.insert(later.clone());
            }
        }
        append_capture_arg(lower, cap, &cap_live, span, &mut disp_arg_str)?;
    }
    let _ = write!(disp_arg_str, "ptr {res_slot}");
    let out = lower.fw.fresh_reg("hdl.out");
    lower.fw.emit(&format!(
        "{out} = call {} @{dispatch_fn}({disp_arg_str})",
        ret_ty.ir_name()
    ));
    Ok(LlvmVal::new(ret_ty, out))
}

/// Emits an invocation of a direct one-shot `ResumeHandle` (`resume(arg)`).
pub fn lower_resume_call(
    lower: &mut FnLower<'_>,
    handle: &ResumeHandle,
    arg: &LlvmVal,
) -> Result<LlvmVal, CodegenError> {
    lower.rt.require_trap(lower.mw);
    match &handle.kind {
        ResumeKind::DirectReturn {
            ret_clause,
            body_ty,
            body_ty_ref,
            span,
        } => lower_direct_resume(
            lower,
            &handle.consumed_slot,
            ret_clause.as_deref(),
            *body_ty,
            body_ty_ref.as_ref(),
            handle.ret_ty,
            *span,
            arg,
        ),
        ResumeKind::CpsFrame {
            frame_repr,
            dispatch_fn,
            dispatch_caps,
        } => {
            lower.rt.require_cps(lower.mw);
            let arg_bits = pack_val_to_i64(lower.catalog, lower.mw, lower.rt, &mut lower.fw, arg);
            let next_res = lower.fw.fresh_reg("res.next");
            lower.fw.emit_alloca(&next_res, "%flick_cps_res");
            lower
                .fw
                .emit(&format!("store i1 true, ptr {}", handle.consumed_slot));
            let tag = lower.fw.fresh_reg("res.tag");
            lower.fw.emit(&format!(
                "{tag} = call i32 @flick_cps_frame_drive(ptr {frame_repr}, i64 {arg_bits}, ptr {next_res})"
            ));
            let is_err = lower.fw.fresh_reg("res.iserr");
            let lbl_err = lower.fw.fresh_label("res.err");
            let lbl_ok = lower.fw.fresh_label("res.ok");
            lower.fw.emit(&format!("{is_err} = icmp eq i32 {tag}, 2"));
            lower.fw.emit_term(&format!(
                "br i1 {is_err}, label %{lbl_err}, label %{lbl_ok}"
            ));
            lower.fw.start_block(&lbl_err);
            lower.fw.emit("call void @llvm.trap()");
            lower.fw.emit_term("unreachable");

            lower.fw.start_block(&lbl_ok);
            let mut call_args = String::new();
            for (idx, (_, ty, is_var)) in dispatch_caps.iter().enumerate() {
                if !*is_var && lower.catalog.is_managed(*ty) {
                    let cap_v = LlvmVal::new(*ty, format!("%hcap.{idx}"));
                    emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &cap_v);
                }
                let pty = if *is_var { "ptr".into() } else { ty.ir_name() };
                let _ = write!(call_args, "{pty} %hcap.{idx}, ");
            }
            let _ = write!(call_args, "ptr {next_res}");
            let out = lower.fw.fresh_reg("res.val");
            lower.fw.emit(&format!(
                "{out} = call {} @{dispatch_fn}({call_args})",
                handle.ret_ty.ir_name(),
            ));
            Ok(LlvmVal::new(handle.ret_ty, out))
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "emits deep handler dispatch loop matching DONE, ERROR, and each handled operation arm"
)]
fn emit_handler_dispatch_fn(
    lower: &mut FnLower<'_>,
    dispatch_fn: &str,
    hdl_caps: &[HandlerCap],
    handler: &SpecHandler,
    body_ty: LlvmType,
    ret_ty: LlvmType,
    span: Span,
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
    for (idx, cap) in hdl_caps.iter().enumerate() {
        bind_capture_in_sub(&mut sub, cap, &format!("%hcap.{idx}"));
    }

    let cur_slot = sub.fw.fresh_reg("disp.cur");
    sub.fw.emit(&format!("{cur_slot} = alloca %flick_cps_res"));
    let init_res = sub.fw.fresh_reg("disp.init");
    sub.fw
        .emit(&format!("{init_res} = load %flick_cps_res, ptr %res_in"));
    sub.fw
        .emit(&format!("store %flick_cps_res {init_res}, ptr {cur_slot}"));
    sub.fw.emit_term("br label %disp.loop");

    sub.fw.start_block("disp.loop");
    let tag = sub.fw.fresh_reg("disp.tag");
    sub.fw.emit(&format!("{tag} = load i32, ptr {cur_slot}"));
    let is_done = sub.fw.fresh_reg("isdone");
    sub.fw.emit(&format!("{is_done} = icmp eq i32 {tag}, 0"));
    sub.fw.emit_term(&format!(
        "br i1 {is_done}, label %disp.done, label %disp.chk"
    ));

    // DONE branch: unpack body result and apply `handler.ret` if present.
    let saved_locals = sub.locals.clone();
    let saved_owned = sub.owned.clone();
    sub.fw.start_block("disp.done");
    let vp = sub.fw.fresh_reg("dvp");
    let vbits = sub.fw.fresh_reg("dvbits");
    sub.fw.emit(&format!(
        "{vp} = getelementptr inbounds %flick_cps_res, ptr {cur_slot}, i32 0, i32 2"
    ));
    sub.fw.emit(&format!("{vbits} = load i64, ptr {vp}"));
    let body_val = unpack_i64_to_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &vbits, body_ty);
    let final_val = if let Some(ret_clause) = &handler.ret {
        apply_return_clause(
            &mut sub,
            ret_clause,
            body_val,
            handler.body.ty.as_ref(),
            ret_ty,
            span,
        )?
    } else {
        sub.coerce(body_val, ret_ty)
    };
    sub.release_all_owned_and_vars();
    sub.fw.emit_ret(ret_ty, &final_val.repr);

    // Check SUSPEND vs ERROR.
    sub.locals = saved_locals.clone();
    sub.owned = saved_owned.clone();
    sub.fw.start_block("disp.chk");
    let is_susp = sub.fw.fresh_reg("issusp");
    sub.fw.emit(&format!("{is_susp} = icmp eq i32 {tag}, 1"));
    sub.fw.emit_term(&format!(
        "br i1 {is_susp}, label %disp.susp, label %disp.trap"
    ));

    // SUSPEND branch: read `(effect_id, op_id, arg_bits)` from suspended frame.
    sub.fw.start_block("disp.susp");
    let frp = sub.fw.fresh_reg("frp");
    let frame = sub.fw.fresh_reg("frame");
    sub.fw.emit(&format!(
        "{frp} = getelementptr inbounds %flick_cps_res, ptr {cur_slot}, i32 0, i32 3"
    ));
    sub.fw.emit(&format!("{frame} = load ptr, ptr {frp}"));
    let eff_p = sub.fw.fresh_reg("effp");
    let eff_id = sub.fw.fresh_reg("effid");
    let op_p = sub.fw.fresh_reg("opp");
    let op_id = sub.fw.fresh_reg("opid");
    let arg_p = sub.fw.fresh_reg("argp");
    let arg_bits = sub.fw.fresh_reg("argbits");
    sub.fw.emit(&format!(
        "{eff_p} = getelementptr inbounds %flick_cps_frame, ptr {frame}, i32 0, i32 6"
    ));
    sub.fw.emit(&format!("{eff_id} = load i64, ptr {eff_p}"));
    sub.fw.emit(&format!(
        "{op_p} = getelementptr inbounds %flick_cps_frame, ptr {frame}, i32 0, i32 8"
    ));
    sub.fw.emit(&format!("{op_id} = load i32, ptr {op_p}"));
    sub.fw.emit(&format!(
        "{arg_p} = getelementptr inbounds %flick_cps_frame, ptr {frame}, i32 0, i32 7"
    ));
    sub.fw.emit(&format!("{arg_bits} = load i64, ptr {arg_p}"));

    let mut arm_idx = 0usize;
    for handled in &handler.effects {
        for op_arm in &handled.operations {
            let (want_eff, want_op) = effect_op_ids(&handled.effect, &op_arm.name);
            let lbl_match = format!("disp.arm.{arm_idx}");
            let lbl_next = format!("disp.next.{arm_idx}");
            arm_idx += 1;

            let eq_eff = sub.fw.fresh_reg("eqe");
            let eq_op = sub.fw.fresh_reg("eqo");
            let eq_both = sub.fw.fresh_reg("eqb");
            sub.fw
                .emit(&format!("{eq_eff} = icmp eq i64 {eff_id}, {want_eff}"));
            sub.fw
                .emit(&format!("{eq_op} = icmp eq i32 {op_id}, {want_op}"));
            sub.fw
                .emit(&format!("{eq_both} = and i1 {eq_eff}, {eq_op}"));
            sub.fw.emit_term(&format!(
                "br i1 {eq_both}, label %{lbl_match}, label %{lbl_next}"
            ));

            sub.locals = saved_locals.clone();
            sub.owned = saved_owned.clone();
            sub.fw.start_block(&lbl_match);
            emit_handler_arm(
                &mut sub,
                &handled.effect,
                op_arm,
                &frame,
                &arg_bits,
                &cur_slot,
                dispatch_fn,
                hdl_caps,
                ret_ty,
                span,
            )?;

            sub.locals = saved_locals.clone();
            sub.owned = saved_owned.clone();
            sub.fw.start_block(&lbl_next);
        }
    }

    sub.fw.emit_term("br label %disp.trap");
    sub.fw.start_block("disp.trap");
    sub.fw.emit("call void @llvm.trap()");
    sub.fw.emit_term("unreachable");

    let mut hdr = format_cap_params(hdl_caps, "hcap");
    hdr.push_str("ptr %res_in");
    sub.mw.push_function(&format!(
        "define internal {} @{dispatch_fn}({hdr}) {{\n{}}}",
        ret_ty.ir_name(),
        sub.fw
    ));
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits Tail, Abort, or Control handler arm"
)]
fn emit_handler_arm(
    sub: &mut FnLower<'_>,
    effect: &str,
    op_arm: &SpecOpArm,
    frame: &str,
    arg_bits: &str,
    cur_slot: &str,
    dispatch_fn: &str,
    disp_caps: &[HandlerCap],
    ret_ty: LlvmType,
    span: Span,
) -> Result<(), CodegenError> {
    let lambda_expr = strip_coercions_expr(&op_arm.function);
    let SpecExprKind::Lambda { params, body } = &lambda_expr.kind else {
        return Err(CodegenError::at(span, "CPS handler arm must be a lambda"));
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
    let (arg_ty, arg_ty_ref) = resolve_handler_arg_ty(
        sub,
        (effect, &op_arm.name),
        arm_param_tys.first(),
        collapsed_rep,
        params.first(),
        &param_pat,
        arm_body,
    );
    let arg_val = unpack_i64_to_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, arg_bits, arg_ty);

    let cap_live: BTreeSet<String> = sub.owned.keys().cloned().collect();
    let mut body_used = BTreeSet::new();
    collect_used_locals(arm_body, &sub.direct_closures, &mut body_used);
    sub.bind_irrefutable_pat(&param_pat, arg_val, arg_ty_ref.as_ref(), &body_used, span)?;

    match op_arm.class {
        OpClass::Tail => {
            let val = sub.lower_expr_live(arm_body, &cap_live)?;
            sub.trim_owned(&cap_live);
            let rbits = pack_val_to_i64(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &val);
            let drv_tag = sub.fw.fresh_reg("tail.drv");
            sub.fw.emit(&format!(
                "{drv_tag} = call i32 @flick_cps_frame_drive(ptr {frame}, i64 {rbits}, ptr {cur_slot})"
            ));
            sub.fw.emit_term("br label %disp.loop");
            Ok(())
        }
        OpClass::Abort => {
            sub.fw
                .emit(&format!("call void @flick_cps_frame_drop(ptr {frame})"));
            let val = sub.lower_expr_live(arm_body, &BTreeSet::new())?;
            let coerced = sub.coerce(val, ret_ty);
            sub.release_all_owned_and_vars();
            sub.fw.emit_ret(ret_ty, &coerced.repr);
            Ok(())
        }
        OpClass::Control => {
            let resume_name = params
                .get(1)
                .map_or_else(|| "resume".into(), |p| simple_param_name(&p.pat, 1));
            // Tail-resumptive `Control` arm: loop directly on `disp.loop` in O(1) stack!
            if let Some(tail_arg) = unwrap_tail_resume_any(arm_body, &resume_name) {
                let val = sub.lower_expr_live(&tail_arg, &cap_live)?;
                sub.trim_owned(&cap_live);
                let rbits = pack_val_to_i64(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &val);
                let drv_tag = sub.fw.fresh_reg("ctail.drv");
                sub.fw.emit(&format!(
                    "{drv_tag} = call i32 @flick_cps_frame_drive(ptr {frame}, i64 {rbits}, ptr {cur_slot})"
                ));
                let is_err = sub.fw.fresh_reg("ctail.err");
                sub.fw.emit(&format!("{is_err} = icmp eq i32 {drv_tag}, 2"));
                sub.fw.emit_term(&format!(
                    "br i1 {is_err}, label %disp.trap, label %disp.loop"
                ));
                return Ok(());
            }
            let consumed_slot = sub.fw.fresh_reg("res.used");
            sub.fw.emit_alloca(&consumed_slot, "i1");
            sub.fw.emit(&format!("store i1 false, ptr {consumed_slot}"));
            sub.resume_handles.insert(
                resume_name.clone(),
                ResumeHandle {
                    consumed_slot: consumed_slot.clone(),
                    ret_ty,
                    kind: ResumeKind::CpsFrame {
                        frame_repr: frame.to_owned(),
                        dispatch_fn: dispatch_fn.to_owned(),
                        dispatch_caps: disp_caps.to_vec(),
                    },
                },
            );
            let val = sub.lower_expr_live(arm_body, &cap_live)?;
            sub.resume_handles.remove(&resume_name);

            let was_used = sub.fw.fresh_reg("wasused");
            let lbl_drop = sub.fw.fresh_label("arm.dropfr");
            let lbl_ret = sub.fw.fresh_label("arm.ret");
            sub.fw
                .emit(&format!("{was_used} = load i1, ptr {consumed_slot}"));
            sub.fw.emit_term(&format!(
                "br i1 {was_used}, label %{lbl_ret}, label %{lbl_drop}"
            ));
            sub.fw.start_block(&lbl_drop);
            sub.fw
                .emit(&format!("call void @flick_cps_frame_drop(ptr {frame})"));
            sub.fw.emit_term(&format!("br label %{lbl_ret}"));

            sub.fw.start_block(&lbl_ret);
            let coerced = sub.coerce(val, ret_ty);
            sub.release_all_owned_and_vars();
            sub.fw.emit_ret(ret_ty, &coerced.repr);
            Ok(())
        }
    }
}
