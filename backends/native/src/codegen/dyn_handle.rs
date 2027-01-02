//! POSIX dynamic effect handler stack lowering (`par_dyn_eff.c`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecHandler, SpecOpArm, ValueRep};
use flick_ir::OpClass;

use super::CodegenError;
use super::cps_analyze::{CpsPlan, effect_op_ids};
use super::cps_handle_util::{HandlerCap, apply_return_clause, resolve_capture_slots};
use super::cps_pack::collect_used_vars;
use super::dyn_handle_arms::{emit_dyn_body_helper, emit_dyn_op_helper, lower_abort_arm_inline};
use super::expr::FnLower;
use super::expr_util::collect_free_locals;
use super::handle_fast::resolve_handler_ret_ty;
use super::ir_writer::SourceMapEntry;
use super::numeric::LlvmVal;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed_box::emit_unbox_value;

pub(super) const DYN_MAX_ARGS: usize = 16;
const DYN_ENTRY_TY: &str = "{ i64, i32, i32, i32, ptr, ptr }";

/// Whether `handler` should lower via the POSIX dynamic handler stack instead of selective CPS.
#[must_use]
pub(super) fn is_dyn_handleable(handler: &SpecHandler, cps_plan: &CpsPlan) -> bool {
    cps_plan.dynamic_posix
        && handler
            .effects
            .iter()
            .all(|ef| cps_plan.is_dyn_effect(&ef.effect))
}

impl FnLower<'_> {
    pub(super) fn require_dyn_eff_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        self.mw.declare_extern(
            "flick_dyn_handle_run",
            "declare i32 @flick_dyn_handle_run(ptr, i32, ptr, ptr, ptr, ptr, ptr, ptr, ptr)",
        );
        self.mw.declare_extern(
            "flick_dyn_perform",
            "declare i32 @flick_dyn_perform(i64, i32, ptr, ptr, ptr, i32, ptr)",
        );
        self.mw.declare_extern(
            "flick_dyn_control_abort",
            "declare void @flick_dyn_control_abort(ptr, ptr) noreturn",
        );
    }
}

/// Lowers a POSIX `SpecHandler` using the dynamic thread-local effect stack.
#[expect(
    clippy::too_many_lines,
    reason = "emits body trampoline, per-op arm helpers, dyn_handle_run call, and OK/ERR/ABORT/RESULT branches"
)]
pub(super) fn lower_dyn_handle(
    lower: &mut FnLower<'_>,
    handler: &SpecHandler,
    whole: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    let span = whole.span;
    lower.ensure_posix_par(span)?;
    lower.require_dyn_eff_decls();

    let body_ty = llvm_type_of_rep_unboxed(
        lower.program,
        lower.catalog,
        &handler.body.rep,
        handler.body.ty.as_ref(),
    );
    let ret_ty = resolve_handler_ret_ty(lower, handler, whole, body_ty);

    let mut body_free = BTreeSet::new();
    collect_free_locals(
        &handler.body,
        &BTreeSet::new(),
        &lower.locals,
        &mut body_free,
    );
    let mut body_vars = BTreeSet::new();
    collect_used_vars(&handler.body, &mut body_vars);
    add_direct_closure_caps(lower, &handler.body, &mut body_free, &mut body_vars);
    let body_caps = resolve_capture_slots(lower, &body_free, &body_vars);
    let mut body_ctx_ty = String::from("{ ptr");
    for (_, ty, is_var) in &body_caps {
        let _ = write!(
            body_ctx_ty,
            ", {}",
            if *is_var { "ptr".into() } else { ty.ir_name() }
        );
    }
    body_ctx_ty.push_str(" }");

    let id = lower.mw.source_map.len();
    let body_helper = format!("__flick_dyn_body_{id}");
    lower.mw.source_map.push(SourceMapEntry {
        symbol: body_helper.clone(),
        file: "<dyn:body>".into(),
        line: 0,
        column: 0,
    });
    emit_dyn_body_helper(
        lower,
        &body_helper,
        &body_ctx_ty,
        &body_caps,
        &handler.body,
        body_ty,
        ret_ty,
    )?;

    let mut arm_locals = BTreeSet::new();
    let mut arm_vars = BTreeSet::new();
    for eff in &handler.effects {
        for op in &eff.operations {
            if op.class != OpClass::Abort {
                collect_free_locals(
                    &op.function,
                    &BTreeSet::new(),
                    &lower.locals,
                    &mut arm_locals,
                );
                collect_used_vars(&op.function, &mut arm_vars);
                add_direct_closure_caps(lower, &op.function, &mut arm_locals, &mut arm_vars);
            }
        }
    }
    let arm_caps = resolve_capture_slots(lower, &arm_locals, &arm_vars);
    let arm_env_ty = if arm_caps.is_empty() {
        "{ i8 }".to_owned()
    } else {
        let mut s = String::from("{ ");
        for (i, (_, ty, is_var)) in arm_caps.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            let _ = write!(s, "{}", if *is_var { "ptr".into() } else { ty.ir_name() });
        }
        s.push_str(" }");
        s
    };

    let mut entries: Vec<(u64, u32, u32, i32, Option<String>)> = Vec::new();
    let mut abort_arms: Vec<(&str, &SpecOpArm)> = Vec::new();
    for eff in &handler.effects {
        for op in &eff.operations {
            let (eff_id, op_id) = effect_op_ids(&eff.effect, &op.name);
            if op.class == OpClass::Abort {
                let aidx = i32::try_from(abort_arms.len()).unwrap_or(0);
                abort_arms.push((&eff.effect, op));
                entries.push((eff_id, op_id, 1, aidx, None));
            } else {
                let kind = match op.class {
                    OpClass::Control => 2,
                    _ if eff.record => 3,
                    _ => 0,
                };
                let op_sym = format!("__flick_dyn_op_{id}_{}", entries.len());
                lower.mw.source_map.push(SourceMapEntry {
                    symbol: op_sym.clone(),
                    file: "<dyn:op>".into(),
                    line: 0,
                    column: 0,
                });
                emit_dyn_op_helper(
                    lower,
                    &op_sym,
                    &arm_env_ty,
                    &arm_caps,
                    &eff.effect,
                    op,
                    span,
                )?;
                entries.push((eff_id, op_id, kind, 0, Some(op_sym)));
            }
        }
    }

    let ok_slot = lower.fw.fresh_reg("dyn.okslot");
    let body_ctx_slot = lower.fw.fresh_reg("dyn.bctx");
    let arm_env_slot = lower.fw.fresh_reg("dyn.env");
    let ent_count = entries.len().max(1);
    let ent_arr_ty = format!("[{ent_count} x {DYN_ENTRY_TY}]");
    let ent_slot = lower.fw.fresh_reg("dyn.ents");
    let abort_arm_slot = lower.fw.fresh_reg("dyn.aarm");
    let abort_args_slot = lower.fw.fresh_reg("dyn.aargs");
    let abort_count_slot = lower.fw.fresh_reg("dyn.acnt");
    let err_bits_slot = lower.fw.fresh_reg("dyn.ebits");
    let err_ptr_slot = lower.fw.fresh_reg("dyn.eptr");

    lower.fw.emit_alloca(&ok_slot, &body_ty.ir_name());
    lower.fw.emit_alloca(&body_ctx_slot, &body_ctx_ty);
    lower.fw.emit_alloca(&arm_env_slot, &arm_env_ty);
    lower.fw.emit_alloca(&ent_slot, &ent_arr_ty);
    lower.fw.emit_alloca(&abort_arm_slot, "i32");
    lower
        .fw
        .emit_alloca(&abort_args_slot, &format!("[{DYN_MAX_ARGS} x ptr]"));
    lower.fw.emit_alloca(&abort_count_slot, "i32");
    lower.fw.emit_alloca(&err_bits_slot, "i64");
    lower.fw.emit_alloca(&err_ptr_slot, "i32");

    let bp0 = lower.fw.fresh_reg("dyn.bp0");
    lower.fw.emit(&format!(
        "{bp0} = getelementptr inbounds {body_ctx_ty}, ptr {body_ctx_slot}, i32 0, i32 0"
    ));
    lower.fw.emit(&format!("store ptr {ok_slot}, ptr {bp0}"));
    store_caps_into_struct(lower, &body_ctx_slot, &body_ctx_ty, &body_caps, 1);
    store_caps_into_struct(lower, &arm_env_slot, &arm_env_ty, &arm_caps, 0);

    for (idx, (eff_id, op_id, kind, aidx, fn_sym)) in entries.iter().enumerate() {
        let ep = lower.fw.fresh_reg("dyn.ep");
        lower.fw.emit(&format!(
            "{ep} = getelementptr inbounds {ent_arr_ty}, ptr {ent_slot}, i32 0, i32 {idx}"
        ));
        let r0 = lower.fw.fresh_reg("de");
        lower.fw.emit(&format!(
            "{r0} = insertvalue {DYN_ENTRY_TY} zeroinitializer, i64 {eff_id}, 0"
        ));
        let r1 = lower.fw.fresh_reg("de");
        lower.fw.emit(&format!(
            "{r1} = insertvalue {DYN_ENTRY_TY} {r0}, i32 {op_id}, 1"
        ));
        let r2 = lower.fw.fresh_reg("de");
        lower.fw.emit(&format!(
            "{r2} = insertvalue {DYN_ENTRY_TY} {r1}, i32 {kind}, 2"
        ));
        let r3 = lower.fw.fresh_reg("de");
        lower.fw.emit(&format!(
            "{r3} = insertvalue {DYN_ENTRY_TY} {r2}, i32 {aidx}, 3"
        ));
        let fn_lit = fn_sym
            .as_ref()
            .map_or_else(|| "null".to_owned(), |s| format!("@{s}"));
        let r4 = lower.fw.fresh_reg("de");
        lower.fw.emit(&format!(
            "{r4} = insertvalue {DYN_ENTRY_TY} {r3}, ptr {fn_lit}, 4"
        ));
        let r5 = lower.fw.fresh_reg("de");
        lower.fw.emit(&format!(
            "{r5} = insertvalue {DYN_ENTRY_TY} {r4}, ptr {arm_env_slot}, 5"
        ));
        lower
            .fw
            .emit(&format!("store {DYN_ENTRY_TY} {r5}, ptr {ep}"));
    }

    let status = lower.fw.fresh_reg("dyn.st");
    lower.fw.emit(&format!(
        "{status} = call i32 @flick_dyn_handle_run(ptr {ent_slot}, i32 {}, ptr @{body_helper}, ptr {body_ctx_slot}, ptr {abort_arm_slot}, ptr {abort_args_slot}, ptr {abort_count_slot}, ptr {err_bits_slot}, ptr {err_ptr_slot})",
        entries.len()
    ));

    let lbl_ok = lower.fw.fresh_label("dyn.ok");
    let lbl_err = lower.fw.fresh_label("dyn.err");
    let lbl_abort = lower.fw.fresh_label("dyn.abort");
    let lbl_abres = lower.fw.fresh_label("dyn.abres");
    let lbl_join = lower.fw.fresh_label("dyn.join");
    lower.fw.emit_term(&format!(
        "switch i32 {status}, label %{lbl_err} [ i32 0, label %{lbl_ok} i32 2, label %{lbl_abort} i32 3, label %{lbl_abres} ]"
    ));

    let saved_owned = lower.owned.clone();
    let saved_locals = lower.locals.clone();
    let mut incoming: Vec<(LlvmVal, String)> = Vec::new();
    let mut post_owned = None;

    lower.fw.start_block(&lbl_ok);
    let ok_raw = lower.fw.fresh_reg("dyn.okv");
    lower.fw.emit(&format!(
        "{ok_raw} = load {}, ptr {ok_slot}",
        body_ty.ir_name()
    ));
    let ok_val = if let Some(ret_clause) = &handler.ret {
        apply_return_clause(
            lower,
            ret_clause,
            LlvmVal::new(body_ty, ok_raw),
            handler.body.ty.as_ref(),
            ret_ty,
            span,
        )?
    } else {
        lower.coerce(LlvmVal::new(body_ty, ok_raw), ret_ty)
    };
    if !lower.fw.terminated {
        lower.trim_owned(live_after);
        incoming.push((ok_val, lower.fw.current_block.clone()));
        post_owned = Some(lower.owned.clone());
        lower.fw.emit_term(&format!("br label %{lbl_join}"));
    }

    lower.owned = saved_owned.clone();
    lower.locals = saved_locals.clone();
    lower.fw.start_block(&lbl_err);
    let eb = lower.fw.fresh_reg("dyn.eb");
    let ep = lower.fw.fresh_reg("dyn.ep");
    lower
        .fw
        .emit(&format!("{eb} = load i64, ptr {err_bits_slot}"));
    lower
        .fw
        .emit(&format!("{ep} = load i32, ptr {err_ptr_slot}"));
    if handler.errors.is_empty() {
        lower.trim_owned(&BTreeSet::new());
        lower
            .fw
            .emit(&format!("call void @flick_err_throw(i64 {eb}, i32 {ep})"));
        lower.fw.emit_term("unreachable");
    } else {
        let uncatch = lower.fw.fresh_reg("dyn.unc");
        let is_unc = lower.fw.fresh_reg("dyn.isunc");
        let lbl_rethrow = lower.fw.fresh_label("dyn.rethrow");
        let lbl_typed = lower.fw.fresh_label("dyn.typed");
        lower.fw.emit(&format!("{uncatch} = and i32 {ep}, 126"));
        lower
            .fw
            .emit(&format!("{is_unc} = icmp ne i32 {uncatch}, 0"));
        lower.fw.emit_term(&format!(
            "br i1 {is_unc}, label %{lbl_rethrow}, label %{lbl_typed}"
        ));
        lower.fw.start_block(&lbl_rethrow);
        lower.trim_owned(&BTreeSet::new());
        if !handler.effects.is_empty() {
            lower.mw.declare_extern(
                "flick_par_cause_elect_mixed",
                "declare noalias ptr @flick_par_cause_elect_mixed(i64, i32) nounwind",
            );
            let is_c = lower.fw.fresh_reg("dyn.isc");
            let is_d = lower.fw.fresh_reg("dyn.isd");
            let c_b = lower.fw.fresh_reg("dyn.cb");
            let d_b = lower.fw.fresh_reg("dyn.db");
            let need_el = lower.fw.fresh_reg("dyn.el");
            let lbl_el = lower.fw.fresh_label("dyn.elect");
            let lbl_raw = lower.fw.fresh_label("dyn.rawth");
            lower.fw.emit(&format!("{is_c} = and i32 {ep}, 64"));
            lower.fw.emit(&format!("{is_d} = and i32 {ep}, 2"));
            lower.fw.emit(&format!("{c_b} = icmp ne i32 {is_c}, 0"));
            lower.fw.emit(&format!("{d_b} = icmp ne i32 {is_d}, 0"));
            lower.fw.emit(&format!("{need_el} = and i1 {c_b}, {d_b}"));
            lower.fw.emit_term(&format!(
                "br i1 {need_el}, label %{lbl_el}, label %{lbl_raw}"
            ));
            lower.fw.start_block(&lbl_el);
            let elp = lower.fw.fresh_reg("dyn.elp");
            let elb = lower.fw.fresh_reg("dyn.elb");
            lower.fw.emit(&format!(
                "{elp} = call ptr @flick_par_cause_elect_mixed(i64 {eb}, i32 {ep})"
            ));
            lower.fw.emit(&format!("{elb} = ptrtoint ptr {elp} to i64"));
            lower
                .fw
                .emit(&format!("call void @flick_err_throw(i64 {elb}, i32 67)"));
            lower.fw.emit_term("unreachable");
            lower.fw.start_block(&lbl_raw);
        }
        lower
            .fw
            .emit(&format!("call void @flick_err_throw(i64 {eb}, i32 {ep})"));
        lower.fw.emit_term("unreachable");

        lower.fw.start_block(&lbl_typed);
        let eptr = lower.fw.fresh_reg("dyn.eobj");
        lower.fw.emit(&format!("{eptr} = inttoptr i64 {eb} to ptr"));
        let err_local = format!("$dyn_err_{id}");
        let err_val = LlvmVal::new(LlvmType::Ptr, eptr);
        lower.locals.insert(err_local.clone(), err_val.clone());
        lower.owned.insert(err_local.clone(), err_val);
        let scrut = SpecExpr {
            kind: SpecExprKind::Local(err_local.clone()),
            span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        let err_raw =
            lower.lower_match_impl(&scrut, &handler.errors, whole, live_after, Some((&eb, &ep)))?;
        lower.locals.remove(&err_local);
        let err_out = lower.coerce(err_raw, ret_ty);
        if !lower.fw.terminated {
            lower.trim_owned(live_after);
            incoming.push((err_out, lower.fw.current_block.clone()));
            if post_owned.is_none() {
                post_owned = Some(lower.owned.clone());
            }
            lower.fw.emit_term(&format!("br label %{lbl_join}"));
        }
    }

    lower.owned = saved_owned.clone();
    lower.locals = saved_locals.clone();
    lower.fw.start_block(&lbl_abort);
    if abort_arms.is_empty() {
        lower.rt.require_trap(lower.mw);
        lower.fw.emit("call void @llvm.trap()");
        lower.fw.emit_term("unreachable");
    } else {
        let aidx_val = lower.fw.fresh_reg("dyn.ai");
        lower
            .fw
            .emit(&format!("{aidx_val} = load i32, ptr {abort_arm_slot}"));
        let lbl_ab_def = lower.fw.fresh_label("dyn.abdef");
        let mut sw = format!("switch i32 {aidx_val}, label %{lbl_ab_def} [");
        let mut arm_lbls = Vec::with_capacity(abort_arms.len());
        for i in 0..abort_arms.len() {
            let l = lower.fw.fresh_label(&format!("dyn.ab.{i}"));
            let _ = write!(sw, " i32 {i}, label %{l}");
            arm_lbls.push(l);
        }
        sw.push_str(" ]");
        lower.fw.emit_term(&sw);
        for ((eff_name, op_arm), arm_lbl) in abort_arms.iter().zip(arm_lbls) {
            lower.owned = saved_owned.clone();
            lower.locals = saved_locals.clone();
            lower.fw.start_block(&arm_lbl);
            let val = lower_abort_arm_inline(
                lower,
                eff_name,
                op_arm,
                &abort_args_slot,
                ret_ty,
                live_after,
                span,
            )?;
            if !lower.fw.terminated {
                lower.trim_owned(live_after);
                incoming.push((val, lower.fw.current_block.clone()));
                if post_owned.is_none() {
                    post_owned = Some(lower.owned.clone());
                }
                lower.fw.emit_term(&format!("br label %{lbl_join}"));
            }
        }
        lower.fw.start_block(&lbl_ab_def);
        lower.rt.require_trap(lower.mw);
        lower.fw.emit("call void @llvm.trap()");
        lower.fw.emit_term("unreachable");
    }

    lower.owned = saved_owned;
    lower.locals = saved_locals;
    lower.fw.start_block(&lbl_abres);
    let rptr = lower.fw.fresh_reg("dyn.rptr");
    lower
        .fw
        .emit(&format!("{rptr} = load ptr, ptr {abort_args_slot}"));
    let rval = emit_unbox_value(
        lower.catalog,
        lower.mw,
        lower.rt,
        &mut lower.fw,
        &LlvmVal::new(LlvmType::Ptr, rptr),
        ret_ty,
        true,
    );
    lower.trim_owned(live_after);
    incoming.push((rval, lower.fw.current_block.clone()));
    if post_owned.is_none() {
        post_owned = Some(lower.owned.clone());
    }
    lower.fw.emit_term(&format!("br label %{lbl_join}"));

    if incoming.is_empty() {
        return Ok(LlvmVal::new(ret_ty, ret_ty.zero_lit()));
    }
    if let Some(po) = post_owned {
        lower.owned = po;
    }
    lower.fw.start_block(&lbl_join);
    if incoming.len() == 1 {
        return Ok(incoming.into_iter().next().expect("checked len == 1").0);
    }
    let out = lower.fw.fresh_reg("dyn.res");
    let mut phi = format!("{out} = phi {}", ret_ty.ir_name());
    for (idx, (v, blk)) in incoming.iter().enumerate() {
        if idx > 0 {
            phi.push(',');
        }
        let _ = write!(phi, " [ {}, %{blk} ]", v.repr);
    }
    lower.fw.emit(&phi);
    Ok(LlvmVal::new(ret_ty, out))
}

fn store_caps_into_struct(
    lower: &mut FnLower<'_>,
    slot: &str,
    struct_ty: &str,
    caps: &[HandlerCap],
    field_offset: usize,
) {
    for (idx, (name, ty, is_var)) in caps.iter().enumerate() {
        let p = lower.fw.fresh_reg("cap.p");
        lower.fw.emit(&format!(
            "{p} = getelementptr inbounds {struct_ty}, ptr {slot}, i32 0, i32 {}",
            idx + field_offset
        ));
        if *is_var {
            let (vslot, _) = &lower.vars[name];
            lower.fw.emit(&format!("store ptr {vslot}, ptr {p}"));
        } else {
            let val = &lower.locals[name];
            lower
                .fw
                .emit(&format!("store {} {}, ptr {p}", ty.ir_name(), val.repr));
        }
    }
}

pub(super) fn add_direct_closure_caps(
    lower: &FnLower<'_>,
    expr: &SpecExpr,
    free_locals: &mut BTreeSet<String>,
    used_vars: &mut BTreeSet<String>,
) {
    if lower.direct_closures.is_empty() {
        return;
    }
    let mut used = BTreeSet::new();
    super::ownership::collect_used_locals(expr, &lower.direct_closures, &mut used);
    super::expr::expand_direct_closure_captures(&mut used, &lower.direct_closures);
    for name in used {
        if lower.vars.contains_key(&name) {
            used_vars.insert(name);
        } else if lower.locals.contains_key(&name) {
            free_locals.insert(name);
        }
    }
}
