//! Continuation frame splitting and subexpression thunk emission for selective CPS (`#2532`).
//!
//! Splits a suspending subexpression from its continuation `(bind_name -> rest_stmts + tail)`,
//! computing the exact minimal live variable set so dead locals never occupy continuation
//! frame slots, while keeping synchronous completion on a zero-allocation fast path.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt, SpecializedDef};

use super::CodegenError;
use super::cgu::FnLinkage;
use super::cps::{lower_cps_block, lower_cps_expr};
use super::cps_analyze::effect_op_ids;
use super::cps_handle_util::strip_coercions_expr;
use super::cps_pack::{
    collect_stmt_used, collect_stmt_vars, collect_used_vars, emit_cps_drop_slots,
    emit_cps_ret_suspend, pack_val_to_i64, unpack_i64_to_val,
};
use super::expr::{FnLower, TailContext};
use super::expr_pat_bind::bind_def_params;
use super::ir_writer::{FuncWriter, SourceMapEntry};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::tail_trampoline::FnSig;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

type SubCapList = Vec<(String, LlvmType, bool)>;

/// Emits a top-level `may_suspend` function's CPS step entry `@__flick_cps_<llvm_name>(..., ptr %out) -> i32`
/// plus a direct wrapper `@<llvm_name>(...)` for top-level / non-CPS callers.
pub fn emit_cps_definition(
    lower_builder: &mut FnLower<'_>,
    def: &SpecializedDef,
    sig: &FnSig,
    body: &SpecExpr,
    linkage: FnLinkage,
) -> Result<(), CodegenError> {
    lower_builder.rt.require_cps(lower_builder.mw);
    let lk = linkage.ir_keyword();
    let mut sub = FnLower::new(
        lower_builder.program,
        lower_builder.specialized,
        lower_builder.sigs,
        lower_builder.tail_plan,
        lower_builder.registry,
        lower_builder.cps_plan,
        lower_builder.catalog,
        lower_builder.mw,
        lower_builder.rt,
        TailContext::None,
    );
    sub.fw.start_block("entry");
    let entry_vals: Vec<LlvmVal> = sig
        .params
        .iter()
        .enumerate()
        .map(|(idx, (_, pty))| LlvmVal::new(*pty, format!("%p.{idx}")))
        .collect();
    bind_def_params(&mut sub, def, sig, &entry_vals)?;
    lower_cps_expr(&mut sub, body, "%cps.out", sig.ret)?;

    let mut hdr = String::new();
    for (idx, (_, pty)) in sig.params.iter().enumerate() {
        let _ = write!(hdr, "{} %p.{idx}, ", pty.ir_name());
    }
    hdr.push_str("ptr %cps.out");
    sub.mw.push_function(&format!(
        "define {lk} i32 @__flick_cps_{}({hdr}) {{\n{}}}",
        sig.llvm_name, sub.fw
    ));

    // Direct wrapper invokes CPS entry; if DONE returns value, otherwise traps.
    sub.rt.require_trap(sub.mw);
    let mut w_fw = FuncWriter::new();
    w_fw.start_block("entry");
    w_fw.emit("%out = alloca %flick_cps_res");
    let mut call_args = String::new();
    for (idx, (_, pty)) in sig.params.iter().enumerate() {
        let _ = write!(call_args, "{} %p.{idx}, ", pty.ir_name());
    }
    call_args.push_str("ptr %out");
    w_fw.emit(&format!(
        "%tag = call i32 @__flick_cps_{}({call_args})",
        sig.llvm_name
    ));
    w_fw.emit("%ok = icmp eq i32 %tag, 0");
    w_fw.emit_term("br i1 %ok, label %done, label %unhandled");
    w_fw.start_block("done");
    w_fw.emit("%vp = getelementptr inbounds %flick_cps_res, ptr %out, i32 0, i32 2");
    w_fw.emit("%bits = load i64, ptr %vp");
    let ret_val = unpack_i64_to_val(sub.catalog, sub.mw, sub.rt, &mut w_fw, "%bits", sig.ret);
    w_fw.emit_ret(sig.ret, &ret_val.repr);
    w_fw.start_block("unhandled");
    w_fw.emit("call void @llvm.trap()");
    w_fw.emit_term("unreachable");

    let mut p_sig = String::new();
    for (idx, (_, pty)) in sig.params.iter().enumerate() {
        if idx > 0 {
            p_sig.push_str(", ");
        }
        let _ = write!(p_sig, "{} %p.{idx}", pty.ir_name());
    }
    sub.mw.push_function(&format!(
        "define {lk} {} @{}({p_sig}) {{\n{}}}",
        sig.ret.ir_name(),
        sig.llvm_name,
        w_fw
    ));
    Ok(())
}

/// Splits `sub_expr` from its continuation `(bind_name -> rest_stmts + tail)`.
#[expect(
    clippy::too_many_lines,
    reason = "emits compact continuation frame, drop callback, fast-path DONE, and parent chaining"
)]
pub(super) fn split_and_continue(
    lower: &mut FnLower<'_>,
    sub_expr: &SpecExpr,
    bind_name: &str,
    rest_stmts: &[SpecStmt],
    tail: &SpecExpr,
    out_ptr: &str,
    expected_ret: LlvmType,
) -> Result<(), CodegenError> {
    lower.rt.require_cps(lower.mw);
    let sub_ty = llvm_type_of_rep_unboxed(
        lower.program,
        lower.catalog,
        &sub_expr.rep,
        sub_expr.ty.as_ref(),
    );

    // 1. Exact minimal live set of outer locals and `var` pointers needed by continuation.
    let mut cont_used = BTreeSet::new();
    let mut cont_vars = BTreeSet::new();
    collect_used_locals(tail, &lower.direct_closures, &mut cont_used);
    collect_used_vars(tail, &mut cont_vars);
    for s in rest_stmts {
        collect_stmt_used(s, &lower.direct_closures, &mut cont_used);
        collect_stmt_vars(s, &mut cont_vars);
    }
    cont_used.remove(bind_name);
    let mut live_slots: Vec<(String, LlvmType, bool)> = cont_used
        .iter()
        .filter_map(|name| lower.locals.get(name).map(|v| (name.clone(), v.ty, false)))
        .collect();
    for vname in &cont_vars {
        if let Some((_, vty)) = lower.vars.get(vname) {
            live_slots.push((vname.clone(), *vty, true));
        }
    }

    // 2. Emit compact continuation step function `@__flick_cps_cont_<id>(ptr %frame, i64 %bits, ptr %out)`.
    let cont_id = lower.mw.source_map.len();
    let cont_fn = format!("__flick_cps_cont_{cont_id}");
    lower.mw.source_map.push(SourceMapEntry {
        symbol: cont_fn.clone(),
        file: "<cps:cont>".into(),
        line: 0,
        column: 0,
    });

    {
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
        let slots_base = if live_slots.is_empty() {
            String::new()
        } else {
            let base = sub.fw.fresh_reg("sbase");
            sub.fw.emit(&format!(
                "{base} = getelementptr inbounds %flick_cps_frame, ptr %frame, i32 1"
            ));
            base
        };
        for (slot_idx, (vname, vty, is_var)) in live_slots.iter().enumerate() {
            let sp = sub.fw.fresh_reg("sp");
            let raw = sub.fw.fresh_reg("sv");
            sub.fw.emit(&format!(
                "{sp} = getelementptr inbounds i64, ptr {slots_base}, i32 {slot_idx}"
            ));
            sub.fw.emit(&format!("{raw} = load i64, ptr {sp}"));
            if *is_var {
                let p = sub.fw.fresh_reg("vp");
                sub.fw.emit(&format!("{p} = inttoptr i64 {raw} to ptr"));
                sub.vars.insert(vname.clone(), (p, *vty));
            } else {
                let unpacked =
                    unpack_i64_to_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &raw, *vty);
                sub.bind_param(vname.clone(), unpacked);
            }
        }
        let resumed_val = unpack_i64_to_val(
            sub.catalog,
            sub.mw,
            sub.rt,
            &mut sub.fw,
            "%resume_bits",
            sub_ty,
        );
        if bind_name == "$cps_ign" {
            emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &resumed_val);
        } else {
            sub.bind_param(bind_name.to_owned(), resumed_val);
        }
        lower_cps_block(&mut sub, rest_stmts, tail, "%cps.out", expected_ret)?;
        sub.mw.push_function(&format!(
            "define internal i32 @{cont_fn}(ptr %frame, i64 %resume_bits, ptr %cps.out) {{\n{}}}",
            sub.fw
        ));
    }

    // 3. Emit LIFO drop callback releasing owned heap slots on cancel/abort.
    let drop_fn = emit_cps_drop_slots(lower.mw, lower.rt, cont_id, &live_slots);

    // 3b. Direct-perform single-frame fast path: when `sub_expr` is directly
    //     `Eff.op arg` (with pure `arg`), allocate ONLY the continuation frame
    //     and attach suspend metadata inline (eliminates the identity frame,
    //     subexpression thunk, and `push_parent` trampoline hop).
    let covered: BTreeSet<(String, String)> = lower.inline_handlers.keys().cloned().collect();
    if let Some((eff_name, op_name, arg_opt)) =
        direct_perform_parts(sub_expr, &covered, lower.cps_plan)
    {
        let arg_val = if let Some(arg_expr) = arg_opt {
            let raw_arg = match &arg_expr.kind {
                SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
                _ => arg_expr,
            };
            lower.lower_expr_live(raw_arg, &cont_used)?
        } else {
            LlvmVal::unit()
        };
        let arg_bits = pack_val_to_i64(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &arg_val);
        let slot_count = u32::try_from(live_slots.len()).unwrap_or(0);
        let outer_fr = lower.fw.fresh_reg("cps.pfr");
        lower.fw.emit(&format!(
            "{outer_fr} = call ptr @flick_cps_frame_alloc(ptr @{cont_fn}, i32 {cont_id}, i32 {slot_count}, ptr {drop_fn})"
        ));
        emit_store_live_slots(lower, &outer_fr, &live_slots, tail.span)?;
        lower.release_all_owned_and_vars();
        let (eff_id, op_id) = effect_op_ids(eff_name, op_name);
        let eff_p = lower.fw.fresh_reg("peff");
        let arg_p = lower.fw.fresh_reg("parg");
        let op_p = lower.fw.fresh_reg("pop");
        lower.fw.emit(&format!(
            "{eff_p} = getelementptr inbounds %flick_cps_frame, ptr {outer_fr}, i32 0, i32 6"
        ));
        lower.fw.emit(&format!("store i64 {eff_id}, ptr {eff_p}"));
        lower.fw.emit(&format!(
            "{arg_p} = getelementptr inbounds %flick_cps_frame, ptr {outer_fr}, i32 0, i32 7"
        ));
        lower.fw.emit(&format!("store i64 {arg_bits}, ptr {arg_p}"));
        lower.fw.emit(&format!(
            "{op_p} = getelementptr inbounds %flick_cps_frame, ptr {outer_fr}, i32 0, i32 8"
        ));
        lower.fw.emit(&format!("store i32 {op_id}, ptr {op_p}"));
        emit_cps_ret_suspend(&mut lower.fw, out_ptr, &arg_bits, &outer_fr);
        return Ok(());
    }

    // 4. Lower `sub_expr` into a step helper so we can branch cleanly on DONE vs SUSPEND.
    let (sub_step_fn, sub_caps) = emit_cps_subexpr_thunk(lower, sub_expr, sub_ty)?;
    let mut sub_call_args = String::new();
    for (idx, (cname, cty, is_var)) in sub_caps.iter().enumerate() {
        if *is_var {
            let (slot, _) = &lower.vars[cname];
            let _ = write!(sub_call_args, "ptr {slot}, ");
        } else {
            let mut cap_live = cont_used.clone();
            for (later, _, iv) in &sub_caps[idx + 1..] {
                if !*iv {
                    cap_live.insert(later.clone());
                }
            }
            let cv = lower.use_local_owned(cname, &cap_live, sub_expr.span)?;
            let coerced = lower.coerce(cv, *cty);
            let _ = write!(sub_call_args, "{} {}, ", coerced.ty.ir_name(), coerced.repr);
        }
    }
    let sub_out = lower.fw.fresh_reg("cps.sub");
    lower.fw.emit_alloca(&sub_out, "%flick_cps_res");
    let _ = write!(sub_call_args, "ptr {sub_out}");
    let tag = lower.fw.fresh_reg("cps.tag");
    lower
        .fw
        .emit(&format!("{tag} = call i32 @{sub_step_fn}({sub_call_args})"));

    let lbl_done = lower.fw.fresh_label("cps.fast");
    let lbl_susp = lower.fw.fresh_label("cps.susp");
    let lbl_err = lower.fw.fresh_label("cps.err");
    let is_done = lower.fw.fresh_reg("isdone");
    lower.fw.emit(&format!("{is_done} = icmp eq i32 {tag}, 0"));
    lower.fw.emit_term(&format!(
        "br i1 {is_done}, label %{lbl_done}, label %{lbl_susp}"
    ));

    // Fast synchronous completion path: ZERO continuation frame allocated!
    let saved_owned = lower.owned.clone();
    let saved_locals = lower.locals.clone();
    lower.fw.start_block(&lbl_done);
    let vp = lower.fw.fresh_reg("vp");
    let bits = lower.fw.fresh_reg("vbits");
    lower.fw.emit(&format!(
        "{vp} = getelementptr inbounds %flick_cps_res, ptr {sub_out}, i32 0, i32 2"
    ));
    lower.fw.emit(&format!("{bits} = load i64, ptr {vp}"));
    let fast_val = unpack_i64_to_val(
        lower.catalog,
        lower.mw,
        lower.rt,
        &mut lower.fw,
        &bits,
        sub_ty,
    );
    if bind_name == "$cps_ign" {
        emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &fast_val);
    } else {
        lower.bind_param(bind_name.to_owned(), fast_val);
    }
    lower_cps_block(lower, rest_stmts, tail, out_ptr, expected_ret)?;

    // Suspended path: allocate compact frame with ONLY `live_slots` and chain as parent!
    lower.owned = saved_owned;
    lower.locals = saved_locals;
    lower.fw.start_block(&lbl_susp);
    let is_susp = lower.fw.fresh_reg("issusp");
    lower.fw.emit(&format!("{is_susp} = icmp eq i32 {tag}, 1"));
    let lbl_chain = lower.fw.fresh_label("cps.chain");
    lower.fw.emit_term(&format!(
        "br i1 {is_susp}, label %{lbl_chain}, label %{lbl_err}"
    ));

    lower.fw.start_block(&lbl_chain);
    let slot_count = u32::try_from(live_slots.len()).unwrap_or(0);
    let outer_fr = lower.fw.fresh_reg("cps.ofr");
    lower.fw.emit(&format!(
        "{outer_fr} = call ptr @flick_cps_frame_alloc(ptr @{cont_fn}, i32 {cont_id}, i32 {slot_count}, ptr {drop_fn})"
    ));
    emit_store_live_slots(lower, &outer_fr, &live_slots, tail.span)?;
    lower.release_all_owned_and_vars();
    let ifrp = lower.fw.fresh_reg("ifrp");
    let ifr = lower.fw.fresh_reg("ifr");
    let ivp = lower.fw.fresh_reg("ivp");
    let ibits = lower.fw.fresh_reg("ibits");
    lower.fw.emit(&format!(
        "{ifrp} = getelementptr inbounds %flick_cps_res, ptr {sub_out}, i32 0, i32 3"
    ));
    lower.fw.emit(&format!("{ifr} = load ptr, ptr {ifrp}"));
    lower.fw.emit(&format!(
        "{ivp} = getelementptr inbounds %flick_cps_res, ptr {sub_out}, i32 0, i32 2"
    ));
    lower.fw.emit(&format!("{ibits} = load i64, ptr {ivp}"));
    let chained = lower.fw.fresh_reg("chain");
    lower.fw.emit(&format!(
        "{chained} = call ptr @flick_cps_frame_push_parent(ptr {ifr}, ptr {outer_fr})"
    ));
    emit_cps_ret_suspend(&mut lower.fw, out_ptr, &ibits, &chained);

    lower.fw.start_block(&lbl_err);
    let loaded_err = lower.fw.fresh_reg("erres");
    lower.fw.emit(&format!(
        "{loaded_err} = load %flick_cps_res, ptr {sub_out}"
    ));
    lower
        .fw
        .emit(&format!("store %flick_cps_res {loaded_err}, ptr {out_ptr}"));
    lower.fw.emit_term("ret i32 2");
    Ok(())
}

fn direct_perform_parts<'a>(
    sub_expr: &'a SpecExpr,
    covered: &BTreeSet<(String, String)>,
    cps_plan: &super::cps_analyze::CpsPlan,
) -> Option<(&'a str, &'a str, Option<&'a SpecExpr>)> {
    match &strip_coercions_expr(sub_expr).kind {
        SpecExprKind::Perform { effect, op, .. }
            if !covered.contains(&(effect.clone(), op.clone())) =>
        {
            Some((effect.as_str(), op.as_str(), None))
        }
        SpecExprKind::App {
            func,
            arg,
            arg_first: false,
            ..
        } => {
            let SpecExprKind::Perform { effect, op, .. } = &strip_coercions_expr(func).kind else {
                return None;
            };
            if covered.contains(&(effect.clone(), op.clone()))
                || cps_plan.expr_may_suspend(arg, covered)
            {
                return None;
            }
            Some((effect.as_str(), op.as_str(), Some(arg.as_ref())))
        }
        _ => None,
    }
}

fn emit_store_live_slots(
    lower: &mut FnLower<'_>,
    frame_reg: &str,
    live_slots: &[(String, LlvmType, bool)],
    span: flick_ir::Span,
) -> Result<(), CodegenError> {
    if live_slots.is_empty() {
        return Ok(());
    }
    let slots_base = lower.fw.fresh_reg("osbase");
    lower.fw.emit(&format!(
        "{slots_base} = getelementptr inbounds %flick_cps_frame, ptr {frame_reg}, i32 1"
    ));
    for (slot_idx, (vname, _, is_var)) in live_slots.iter().enumerate() {
        let packed = if *is_var {
            let (slot, _) = &lower.vars[vname];
            let p2i = lower.fw.fresh_reg("vp2i");
            lower
                .fw
                .emit(&format!("{p2i} = ptrtoint ptr {slot} to i64"));
            p2i
        } else {
            let mut rem_live = BTreeSet::new();
            for (later, _, iv) in &live_slots[slot_idx + 1..] {
                if !*iv {
                    rem_live.insert(later.clone());
                }
            }
            let val = lower.use_local_owned(vname, &rem_live, span)?;
            pack_val_to_i64(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &val)
        };
        let sp = lower.fw.fresh_reg("osp");
        lower.fw.emit(&format!(
            "{sp} = getelementptr inbounds i64, ptr {slots_base}, i32 {slot_idx}"
        ));
        lower.fw.emit(&format!("store i64 {packed}, ptr {sp}"));
    }
    Ok(())
}

fn emit_cps_subexpr_thunk(
    lower: &mut FnLower<'_>,
    sub_expr: &SpecExpr,
    sub_ty: LlvmType,
) -> Result<(String, SubCapList), CodegenError> {
    let mut sub_free = BTreeSet::new();
    let mut sub_vars = BTreeSet::new();
    collect_used_locals(sub_expr, &lower.direct_closures, &mut sub_free);
    collect_used_vars(sub_expr, &mut sub_vars);
    let mut sub_caps: SubCapList = sub_free
        .iter()
        .filter_map(|n| lower.locals.get(n).map(|v| (n.clone(), v.ty, false)))
        .collect();
    for vname in &sub_vars {
        if let Some((_, ty)) = lower.vars.get(vname) {
            sub_caps.push((vname.clone(), *ty, true));
        }
    }

    let id = lower.mw.source_map.len();
    let fn_name = format!("__flick_cps_sub_{id}");
    lower.mw.source_map.push(SourceMapEntry {
        symbol: fn_name.clone(),
        file: "<cps:sub>".into(),
        line: 0,
        column: 0,
    });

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
    for (idx, (cname, cty, is_var)) in sub_caps.iter().enumerate() {
        if *is_var {
            sub.vars.insert(cname.clone(), (format!("%c.{idx}"), *cty));
        } else {
            sub.bind_param(cname.clone(), LlvmVal::new(*cty, format!("%c.{idx}")));
        }
    }
    lower_cps_expr(&mut sub, sub_expr, "%cps.out", sub_ty)?;

    let mut hdr = String::new();
    for (idx, (_, cty, is_var)) in sub_caps.iter().enumerate() {
        let pty = if *is_var { "ptr".into() } else { cty.ir_name() };
        let _ = write!(hdr, "{pty} %c.{idx}, ");
    }
    hdr.push_str("ptr %cps.out");
    sub.mw.push_function(&format!(
        "define internal i32 @{fn_name}({hdr}) {{\n{}}}",
        sub.fw
    ));
    Ok((fn_name, sub_caps))
}
