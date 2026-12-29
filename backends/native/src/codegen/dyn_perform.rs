//! POSIX dynamic `Perform` lowering and unapplied perform closure wrappers.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr};
use flick_ir::{IrType, Span, Stage, TypeRef};

use super::CodegenError;
use super::closure::lower_closure_call;
use super::closure_abi::{closure_abi_tag, emit_boxed_closure_thunk, emit_dual_abi_closure};
use super::cps_analyze::effect_op_ids;
use super::expr::{FnLower, TailContext};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};
use super::unboxed_box::{emit_box_value, emit_unbox_value};

/// Lowers a POSIX dynamic `Perform { effect, op, stages, dicts }` applied to `args`.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "evaluates dicts and args, handles partial/over-application, invokes flick_dyn_perform, and falls back to Host.*"
)]
pub(super) fn lower_dyn_perform(
    lower: &mut FnLower<'_>,
    effect: &str,
    op: &str,
    stages: &[Stage],
    dicts: &[SpecDict],
    args: &[&SpecExpr],
    whole: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    let span = whole.span;
    lower.ensure_posix_par(span)?;
    lower.require_dyn_eff_decls();

    let op_arity = if !stages.is_empty() {
        stages.len()
    } else if args.is_empty()
        && whole
            .ty
            .as_ref()
            .is_some_and(|ty| matches!(&**peel_forall_ty(ty), IrType::Fun { .. }))
    {
        1
    } else {
        args.len()
    };

    if args.len() < op_arity
        && let Some(ty) = whole.ty.as_ref()
    {
        return emit_partial_perform_closure(
            lower,
            effect,
            op,
            dicts,
            args,
            op_arity - args.len(),
            ty,
            live_after,
            span,
        );
    }

    let (perf_args, extra_args) = if args.len() > op_arity && op_arity > 0 {
        (&args[..op_arity], &args[op_arity..])
    } else {
        (args, &[][..])
    };
    let mut dict_live = live_after.clone();
    for a in args {
        collect_used_locals(a, &lower.direct_closures, &mut dict_live);
    }
    let mut boxed_items = Vec::with_capacity(dicts.len() + perf_args.len());
    for d in dicts {
        boxed_items.push(lower.lower_spec_dict(d, &dict_live, span)?);
    }
    let mut arg_live = vec![BTreeSet::new(); perf_args.len()];
    let mut acc = live_after.clone();
    for a in extra_args {
        collect_used_locals(a, &lower.direct_closures, &mut acc);
    }
    for i in (0..perf_args.len()).rev() {
        arg_live[i].clone_from(&acc);
        collect_used_locals(perf_args[i], &lower.direct_closures, &mut acc);
    }
    let mut raw_arg_vals = Vec::with_capacity(perf_args.len());
    for (a, lv) in perf_args.iter().zip(&arg_live) {
        let v = lower.lower_expr_live(a, lv)?;
        let b = emit_box_value(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &v);
        raw_arg_vals.push(b.clone());
        boxed_items.push(b);
    }

    let nargs = boxed_items.len();
    let arr_slot = if nargs == 0 {
        "null".to_owned()
    } else {
        let s = lower.fw.fresh_reg("dp.args");
        lower.fw.emit_alloca(&s, &format!("[{nargs} x ptr]"));
        for (i, item) in boxed_items.iter().enumerate() {
            let p = lower.fw.fresh_reg("dp.ap");
            lower.fw.emit(&format!(
                "{p} = getelementptr inbounds [{nargs} x ptr], ptr {s}, i32 0, i32 {i}"
            ));
            lower.fw.emit(&format!("store ptr {}, ptr {p}", item.repr));
        }
        s
    };

    let out_slot = lower.fw.fresh_reg("dp.out");
    lower.fw.emit_alloca(&out_slot, "ptr");
    lower.fw.emit(&format!("store ptr null, ptr {out_slot}"));
    let (eff_id, op_id) = effect_op_ids(effect, op);
    let eff_cstr = lower.intern_cstr(effect);
    let op_cstr = lower.intern_cstr(op);
    let handled = lower.fw.fresh_reg("dp.h");
    let is_h = lower.fw.fresh_reg("dp.ish");
    lower.fw.emit(&format!(
        "{handled} = call i32 @flick_dyn_perform(i64 {eff_id}, i32 {op_id}, ptr {eff_cstr}, ptr {op_cstr}, ptr {arr_slot}, i32 {nargs}, ptr {out_slot})"
    ));
    lower.fw.emit(&format!("{is_h} = icmp ne i32 {handled}, 0"));

    let ret_ty = if extra_args.is_empty() {
        llvm_type_of_rep_unboxed(lower.program, lower.catalog, &whole.rep, whole.ty.as_ref())
    } else {
        LlvmType::Ptr
    };
    let lbl_hit = lower.fw.fresh_label("dp.hit");
    let lbl_miss = lower.fw.fresh_label("dp.miss");
    let lbl_done = lower.fw.fresh_label("dp.done");
    lower.fw.emit_term(&format!(
        "br i1 {is_h}, label %{lbl_hit}, label %{lbl_miss}"
    ));

    lower.fw.start_block(&lbl_hit);
    let raw_out = lower.fw.fresh_reg("dp.raw");
    lower
        .fw
        .emit(&format!("{raw_out} = load ptr, ptr {out_slot}"));
    let hit_val = emit_unbox_value(
        lower.catalog,
        lower.mw,
        lower.rt,
        &mut lower.fw,
        &LlvmVal::new(LlvmType::Ptr, raw_out),
        ret_ty,
        true,
    );
    let hit_blk = lower.fw.current_block.clone();
    lower.fw.emit_term(&format!("br label %{lbl_done}"));

    lower.fw.start_block(&lbl_miss);
    let miss_val = if let Some(host_v) =
        lower.try_lower_builtin_host_from_boxed(effect, op, &raw_arg_vals, whole)
    {
        for d in &boxed_items[..dicts.len()] {
            emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, d);
        }
        let coerced = lower.coerce(host_v, ret_ty);
        let miss_blk = lower.fw.current_block.clone();
        lower.fw.emit_term(&format!("br label %{lbl_done}"));
        Some((coerced, miss_blk))
    } else {
        for item in &boxed_items {
            emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, item);
        }
        let msg = lower.intern_cstr(&format!("unhandled effect operation: {effect}.{op}"));
        lower.rt.require_posix(lower.mw);
        lower
            .fw
            .emit(&format!("call void @flick_defect_cstr(ptr {msg})"));
        lower.fw.emit_term("unreachable");
        None
    };

    lower.fw.start_block(&lbl_done);
    let perf_res = if let Some((mv, mblk)) = miss_val {
        let phi = lower.fw.fresh_reg("dp.v");
        lower.fw.emit(&format!(
            "{phi} = phi {} [ {}, %{hit_blk} ], [ {}, %{mblk} ]",
            ret_ty.ir_name(),
            hit_val.repr,
            mv.repr
        ));
        LlvmVal::new(ret_ty, phi)
    } else {
        hit_val
    };
    if extra_args.is_empty() {
        return Ok(perf_res);
    }
    let mut ex_live = vec![BTreeSet::new(); extra_args.len()];
    let mut ex_acc = live_after.clone();
    for i in (0..extra_args.len()).rev() {
        ex_live[i].clone_from(&ex_acc);
        collect_used_locals(extra_args[i], &lower.direct_closures, &mut ex_acc);
    }
    let mut ex_vals = Vec::with_capacity(extra_args.len());
    for (a, lv) in extra_args.iter().zip(&ex_live) {
        ex_vals.push(lower.lower_expr_live(a, lv)?);
    }
    let final_ty =
        llvm_type_of_rep_unboxed(lower.program, lower.catalog, &whole.rep, whole.ty.as_ref());
    let out = lower_closure_call(lower, &perf_res, &ex_vals, final_ty);
    emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &perf_res);
    Ok(out)
}

fn peel_forall_ty(mut ty: &TypeRef) -> &TypeRef {
    while let IrType::Forall { body, .. } = &**ty {
        ty = body;
    }
    ty
}

#[expect(
    clippy::too_many_arguments,
    reason = "builds curried closure chain capturing dicts and applied args until full perform arity"
)]
fn emit_partial_perform_closure(
    lower: &mut FnLower<'_>,
    effect: &str,
    op: &str,
    dicts: &[SpecDict],
    args: &[&SpecExpr],
    missing: usize,
    fn_ty: &TypeRef,
    live_after: &BTreeSet<String>,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    let mut dict_live = live_after.clone();
    for a in args {
        collect_used_locals(a, &lower.direct_closures, &mut dict_live);
    }
    let mut captured = Vec::with_capacity(dicts.len() + args.len());
    for d in dicts {
        captured.push(lower.lower_spec_dict(d, &dict_live, span)?);
    }
    let mut arg_live = vec![BTreeSet::new(); args.len()];
    let mut acc = live_after.clone();
    for i in (0..args.len()).rev() {
        arg_live[i].clone_from(&acc);
        collect_used_locals(args[i], &lower.direct_closures, &mut acc);
    }
    for (a, lv) in args.iter().zip(&arg_live) {
        let v = lower.lower_expr_live(a, lv)?;
        captured.push(emit_box_value(
            lower.catalog,
            lower.mw,
            lower.rt,
            &mut lower.fw,
            &v,
        ));
    }
    let (rem_refs, ret_ty_ref) = split_fun_type(fn_ty, missing);
    let mut rem_tys: Vec<LlvmType> = rem_refs
        .iter()
        .map(|r| lower.catalog.resolve_type(lower.program, r))
        .collect();
    while rem_tys.len() < missing {
        rem_tys.push(LlvmType::Ptr);
    }
    let final_ret_ty = lower.catalog.resolve_type(lower.program, &ret_ty_ref);
    let (abi_tag, box_sym, spec_sym) =
        emit_perform_pap_step(lower, effect, op, captured.len(), &rem_tys, 0, final_ret_ty);
    let bfn = LlvmVal::new(LlvmType::Ptr, format!("@{box_sym}"));
    let sfn = LlvmVal::new(LlvmType::Ptr, format!("@{spec_sym}"));
    Ok(emit_dual_abi_closure(
        lower.mw,
        &mut lower.fw,
        lower.catalog,
        lower.rt,
        abi_tag,
        &bfn,
        &sfn,
        &captured,
    ))
}

#[expect(
    clippy::too_many_lines,
    reason = "emits one curried dual-ABI partial-perform step closure and final flick_dyn_perform dispatch"
)]
fn emit_perform_pap_step(
    lower: &mut FnLower<'_>,
    effect: &str,
    op: &str,
    cap_len: usize,
    rem_tys: &[LlvmType],
    step: usize,
    final_ret_ty: LlvmType,
) -> (u32, String, String) {
    let is_last = step + 1 >= rem_tys.len();
    let next_step = (!is_last).then(|| {
        emit_perform_pap_step(
            lower,
            effect,
            op,
            cap_len + 1,
            rem_tys,
            step + 1,
            final_ret_ty,
        )
    });
    let param_ty = rem_tys[step];
    let step_ret = if is_last { final_ret_ty } else { LlvmType::Ptr };
    let abi_tag = closure_abi_tag(lower.catalog, Some(param_ty), step_ret);
    let hdr_ptrs = if abi_tag == 0 { 1 } else { 2 };
    let sym = lower.fresh_tramp_name("perf_cl", "<perform:cl>");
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
    sub.fw.start_block("entry");
    let env = LlvmVal::new(LlvmType::Ptr, "%cl.env");
    let ftypes = vec![LlvmType::Ptr; hdr_ptrs + cap_len];
    let mut items = Vec::with_capacity(cap_len + 1);
    for i in 0..cap_len {
        let cv =
            sub.rt
                .emit_load_aggregate_field(&mut sub.fw, sub.catalog, &env, &ftypes, hdr_ptrs + i);
        emit_retain_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &cv);
        items.push(cv);
    }
    let arg_b = emit_box_value(
        sub.catalog,
        sub.mw,
        sub.rt,
        &mut sub.fw,
        &LlvmVal::new(param_ty, "%p.0"),
    );
    items.push(arg_b);
    if let Some((ntag, nbox, nspec)) = next_step {
        let bfn = LlvmVal::new(LlvmType::Ptr, format!("@{nbox}"));
        let sfn = LlvmVal::new(LlvmType::Ptr, format!("@{nspec}"));
        let next_cl = emit_dual_abi_closure(
            sub.mw,
            &mut sub.fw,
            sub.catalog,
            sub.rt,
            ntag,
            &bfn,
            &sfn,
            &items,
        );
        sub.fw.emit_ret(LlvmType::Ptr, &next_cl.repr);
    } else {
        let nargs = items.len();
        let arr = sub.fw.fresh_reg("pc.args");
        sub.fw.emit_alloca(&arr, &format!("[{nargs} x ptr]"));
        for (i, it) in items.iter().enumerate() {
            let p = sub.fw.fresh_reg("pc.p");
            sub.fw.emit(&format!(
                "{p} = getelementptr inbounds [{nargs} x ptr], ptr {arr}, i32 0, i32 {i}"
            ));
            sub.fw.emit(&format!("store ptr {}, ptr {p}", it.repr));
        }
        let out_slot = sub.fw.fresh_reg("pc.out");
        sub.fw.emit_alloca(&out_slot, "ptr");
        sub.fw.emit(&format!("store ptr null, ptr {out_slot}"));
        let (eff_id, op_id) = effect_op_ids(effect, op);
        let eff_cstr = sub.intern_cstr(effect);
        let op_cstr = sub.intern_cstr(op);
        sub.require_dyn_eff_decls();
        let h = sub.fw.fresh_reg("pc.h");
        let ish = sub.fw.fresh_reg("pc.ish");
        sub.fw.emit(&format!(
            "{h} = call i32 @flick_dyn_perform(i64 {eff_id}, i32 {op_id}, ptr {eff_cstr}, ptr {op_cstr}, ptr {arr}, i32 {nargs}, ptr {out_slot})"
        ));
        sub.fw.emit(&format!("{ish} = icmp ne i32 {h}, 0"));
        let l_hit = sub.fw.fresh_label("pc.hit");
        let l_miss = sub.fw.fresh_label("pc.miss");
        sub.fw
            .emit_term(&format!("br i1 {ish}, label %{l_hit}, label %{l_miss}"));
        sub.fw.start_block(&l_hit);
        let raw = sub.fw.fresh_reg("pc.raw");
        sub.fw.emit(&format!("{raw} = load ptr, ptr {out_slot}"));
        let out = emit_unbox_value(
            sub.catalog,
            sub.mw,
            sub.rt,
            &mut sub.fw,
            &LlvmVal::new(LlvmType::Ptr, raw),
            final_ret_ty,
            true,
        );
        sub.fw.emit_ret(final_ret_ty, &out.repr);
        sub.fw.start_block(&l_miss);
        for it in &items {
            emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, it);
        }
        let msg = sub.intern_cstr(&format!("unhandled effect operation: {effect}.{op}"));
        sub.rt.require_posix(sub.mw);
        sub.fw
            .emit(&format!("call void @flick_defect_cstr(ptr {msg})"));
        sub.fw.emit_term("unreachable");
    }
    sub.mw.push_function(&format!(
        "define internal {} @{sym}(ptr %cl.env, {} %p.0) {{\n{}}}",
        step_ret.ir_name(),
        param_ty.ir_name(),
        sub.fw
    ));
    let box_sym = if abi_tag == 0 {
        sym.clone()
    } else {
        emit_boxed_closure_thunk(
            lower.catalog,
            lower.mw,
            lower.rt,
            &sym,
            Some(param_ty),
            step_ret,
        )
    };
    (abi_tag, box_sym, sym)
}

impl FnLower<'_> {
    /// Fallback for built-in POSIX `Host.*` services when `flick_dyn_perform` returns `0`.
    pub(super) fn try_lower_builtin_host_from_boxed(
        &mut self,
        effect: &str,
        op: &str,
        boxed_args: &[LlvmVal],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let release_all = |this: &mut Self| {
            for a in boxed_args {
                emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, a);
            }
        };
        match (effect, op) {
            ("Host.Console", "stdout_line") if boxed_args.len() == 1 => {
                self.rt
                    .emit_posix_println_utf16(self.mw, &mut self.fw, &boxed_args[0]);
                release_all(self);
                Some(LlvmVal::unit())
            }
            ("Host.Console", "stderr_line") if boxed_args.len() == 1 => {
                self.rt.usage.mark_posix();
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_posix_eprintln_utf16",
                    "declare i32 @flick_posix_eprintln_utf16(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "call i32 @flick_posix_eprintln_utf16(ptr {})",
                    boxed_args[0].repr
                ));
                release_all(self);
                Some(LlvmVal::unit())
            }
            ("Host.Console", "stdout_write") if boxed_args.len() == 1 => {
                self.rt.usage.mark_posix();
                self.rt.require_utf16(self.mw);
                self.mw.declare_extern(
                    "flick_posix_write_stdout_utf16",
                    "declare i32 @flick_posix_write_stdout_utf16(ptr nocapture readonly) nounwind",
                );
                self.fw.emit(&format!(
                    "call i32 @flick_posix_write_stdout_utf16(ptr {})",
                    boxed_args[0].repr
                ));
                release_all(self);
                Some(LlvmVal::unit())
            }
            ("Host.Arguments", "args") => {
                release_all(self);
                Some(self.emit_posix_args())
            }
            ("Host.Environment", "env") if boxed_args.len() == 1 => {
                let out = self.emit_posix_env_lookup(&boxed_args[0], whole.ty.as_ref());
                release_all(self);
                Some(out)
            }
            ("Host.Environment", "vars") => {
                release_all(self);
                Some(self.emit_posix_env_vars(whole.ty.as_ref()))
            }
            ("Host.Clock", "current_time_millis") => {
                release_all(self);
                self.rt.usage.mark_posix();
                self.mw.declare_extern(
                    "flick_posix_current_time_millis",
                    "declare double @flick_posix_current_time_millis() nounwind",
                );
                let out = self.fw.fresh_reg("nowms");
                self.fw.emit(&format!(
                    "{out} = call double @flick_posix_current_time_millis()"
                ));
                Some(LlvmVal::new(LlvmType::F64, out))
            }
            ("Host.Clock", "current_time_nanos" | "monotonic_time_nanos") => {
                release_all(self);
                Some(self.emit_posix_time_nanos(op == "monotonic_time_nanos"))
            }
            ("Host.Random", "next") => {
                release_all(self);
                self.rt.usage.mark_posix();
                self.mw.declare_extern(
                    "flick_posix_random_next",
                    "declare double @flick_posix_random_next() nounwind",
                );
                let out = self.fw.fresh_reg("rnd");
                self.fw
                    .emit(&format!("{out} = call double @flick_posix_random_next()"));
                Some(LlvmVal::new(LlvmType::F64, out))
            }
            ("Http.Router.RouteContext", "params") => {
                release_all(self);
                Some(self.emit_http_route_params_list(whole.ty.as_ref()))
            }
            _ => None,
        }
    }
}
