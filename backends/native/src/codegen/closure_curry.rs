//! Curried partial-application closures and uniform 1-arg indirect closure calls.
//!
//! Every escaping Perceus heap closure (`TAG_CLOSURE`) with `k >= 1` parameters
//! uses a uniform 1-arg curried entry ABI `(ptr %cl.env, T0 %p.0) -> R`, where
//! intermediate steps return a freshly allocated closure (`ptr`) capturing the
//! supplied arguments. Zero-argument thunks (`Task`, `Scope`) keep `(ptr %cl.env) -> R`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::TypeRef;

use super::CodegenError;
use super::closure_abi::{
    closure_abi_tag, emit_boxed_closure_thunk, emit_closure_step_call, emit_dual_abi_closure,
};
use super::expr::{FnLower, format_call_args};
use super::ir_writer::{FuncWriter, ModuleWriter, SourceMapEntry};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::FnSig;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, split_fun_type};
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_coerce_agg, emit_unbox_value};

/// Emits a Perceus RC partial-application closure wrapping a direct top-level function
/// `sig` with `captured_args` already evaluated (`captured_args.len() < sig.params.len()`).
///
/// Adapts parameter and return types between `expected_ty` (the closure type expected
/// by the caller, e.g. `Pair -> String`) and `sig.params`/`sig.ret` (which may differ
/// for synthesized methods like `deriving Show` or polymorphic fallbacks).
pub fn emit_partial_application(
    lower: &mut FnLower<'_>,
    sig: &FnSig,
    captured_args: &[LlvmVal],
    expected_ty: Option<&TypeRef>,
) -> LlvmVal {
    let rem_count = sig.params.len() - captured_args.len();
    let default_sig = || {
        (
            sig.params[captured_args.len()..]
                .iter()
                .map(|(_, t)| *t)
                .collect(),
            sig.ret,
        )
    };
    let (exp_params, exp_ret) = if lower.is_fallback_abi() {
        (vec![LlvmType::Ptr; rem_count], LlvmType::Ptr)
    } else {
        expected_ty.map_or_else(default_sig, |ety| {
            let (ps, r) = split_fun_type(ety, rem_count);
            if ps.len() == rem_count {
                let ptys: Vec<LlvmType> = ps
                    .iter()
                    .map(|p| lower.catalog.resolve_type(lower.program, p))
                    .collect();
                let rty = lower.catalog.resolve_type(lower.program, &r);
                (ptys, rty)
            } else {
                default_sig()
            }
        })
    };

    let base_id = lower.mw.source_map.len();
    let cap_tys: Vec<LlvmType> = captured_args.iter().map(|v| v.ty).collect();
    let (abi_tag, boxed_sym, spec_sym) = emit_pap_step(
        lower.catalog,
        lower.mw,
        lower.rt,
        sig,
        &cap_tys,
        &exp_params,
        exp_ret,
        base_id,
        0,
    );
    let boxed_fn = LlvmVal::new(LlvmType::Ptr, format!("@{boxed_sym}"));
    let spec_fn = LlvmVal::new(LlvmType::Ptr, format!("@{spec_sym}"));
    emit_dual_abi_closure(
        lower.mw,
        &mut lower.fw,
        lower.catalog,
        lower.rt,
        abi_tag,
        &boxed_fn,
        &spec_fn,
        captured_args,
    )
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits one 1-arg curried PAP step with dual-ABI adaptation on the final call"
)]
fn emit_pap_step(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    sig: &FnSig,
    cap_tys: &[LlvmType],
    rem_exp_tys: &[LlvmType],
    exp_ret: LlvmType,
    base_id: usize,
    step: usize,
) -> (u32, String, String) {
    let fn_name = if step == 0 {
        format!("__flick_pap_{base_id}")
    } else {
        format!("__flick_pap_{base_id}_{step}")
    };
    mw.source_map.push(SourceMapEntry {
        symbol: fn_name.clone(),
        file: "<closure:pap>".into(),
        line: 0,
        column: 0,
    });

    let next_exp_pty = rem_exp_tys[0];
    let target_pty = sig.params[cap_tys.len()].1;
    let is_last = rem_exp_tys.len() == 1;
    let step_ret = if is_last { exp_ret } else { LlvmType::Ptr };
    let abi_tag = closure_abi_tag(catalog, Some(next_exp_pty), step_ret);
    let header_ptrs = if abi_tag == 0 { 1 } else { 2 };

    let mut env_field_types = Vec::with_capacity(header_ptrs + cap_tys.len());
    for _ in 0..header_ptrs {
        env_field_types.push(LlvmType::Ptr);
    }
    env_field_types.extend_from_slice(cap_tys);

    let next_step = if is_last {
        None
    } else {
        let mut next_cap_tys = cap_tys.to_vec();
        next_cap_tys.push(target_pty);
        Some(emit_pap_step(
            catalog,
            mw,
            rt,
            sig,
            &next_cap_tys,
            &rem_exp_tys[1..],
            exp_ret,
            base_id,
            step + 1,
        ))
    };

    let mut sub_fw = FuncWriter::new();
    sub_fw.start_block("entry");
    let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");

    let mut vals = Vec::with_capacity(cap_tys.len() + 1);
    for idx in 0..cap_tys.len() {
        let loaded = rt.emit_load_aggregate_field(
            &mut sub_fw,
            catalog,
            &env_ptr,
            &env_field_types,
            idx + header_ptrs,
        );
        if catalog.is_managed(loaded.ty) {
            emit_retain_val(catalog, mw, rt, &mut sub_fw, &loaded);
        }
        vals.push(loaded);
    }
    let raw_arg = LlvmVal::new(next_exp_pty, "%p.0");
    let adapted_arg = adapt_pap_val(catalog, mw, rt, &mut sub_fw, raw_arg, target_pty);
    vals.push(adapted_arg);

    if let Some((next_tag, next_box, next_spec)) = next_step {
        let next_b = LlvmVal::new(LlvmType::Ptr, format!("@{next_box}"));
        let next_s = LlvmVal::new(LlvmType::Ptr, format!("@{next_spec}"));
        let next_cl = emit_dual_abi_closure(
            mw,
            &mut sub_fw,
            catalog,
            rt,
            next_tag,
            &next_b,
            &next_s,
            &vals,
        );
        sub_fw.emit_ret(LlvmType::Ptr, &next_cl.repr);
    } else {
        let args_str = format_call_args(&vals);
        let res = sub_fw.fresh_reg("pap");
        sub_fw.emit(&format!(
            "{res} = call {} @{}({args_str})",
            sig.ret.ir_name(),
            sig.llvm_name
        ));
        let adapted_ret = adapt_pap_val(
            catalog,
            mw,
            rt,
            &mut sub_fw,
            LlvmVal::new(sig.ret, res),
            exp_ret,
        );
        sub_fw.emit_ret(exp_ret, &adapted_ret.repr);
    }

    let fn_ir = format!(
        "define internal {} @{fn_name}(ptr %cl.env, {} %p.0) {{\n{}}}",
        step_ret.ir_name(),
        next_exp_pty.ir_name(),
        sub_fw
    );
    mw.push_function(&fn_ir);
    let boxed_name = if abi_tag == 0 {
        fn_name.clone()
    } else {
        emit_boxed_closure_thunk(catalog, mw, rt, &fn_name, Some(next_exp_pty), step_ret)
    };
    (abi_tag, boxed_name, fn_name)
}

fn adapt_pap_val(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: LlvmVal,
    target: LlvmType,
) -> LlvmVal {
    if val.ty == target {
        return val;
    }
    match (val.ty, target) {
        (LlvmType::Agg(a), LlvmType::Agg(b)) => emit_coerce_agg(catalog, mw, rt, fw, &val, a, b),
        (_, LlvmType::Ptr) => emit_box_value(catalog, mw, rt, fw, &val),
        (LlvmType::Ptr, t) => emit_unbox_value(catalog, mw, rt, fw, &val, t, true),
        (a, LlvmType::I1) if a.int_bits().is_some() => {
            let r = fw.fresh_reg("pap.b");
            fw.emit(&format!("{r} = icmp ne {} {}, 0", a.ir_name(), val.repr));
            LlvmVal::new(LlvmType::I1, r)
        }
        (a, b) if a.int_bits().is_some() && b.int_bits().is_some() => {
            let op = if a.int_bits().unwrap_or(32) < b.int_bits().unwrap_or(32) {
                "sext"
            } else {
                "trunc"
            };
            let r = fw.fresh_reg("pap.c");
            fw.emit(&format!(
                "{r} = {op} {} {} to {}",
                a.ir_name(),
                val.repr,
                b.ir_name()
            ));
            LlvmVal::new(b, r)
        }
        _ => LlvmVal::new(target, target.zero_lit()),
    }
}

/// Emits an indirect call through a borrowed closure value `cl(args...)`, applying
/// arguments one at a time via the uniform 1-arg curried closure ABI (or 0-arg for
/// nullary thunks).
pub fn lower_closure_call(
    lower: &mut FnLower<'_>,
    cl_val: &LlvmVal,
    args: &[LlvmVal],
    ret_ty: LlvmType,
) -> LlvmVal {
    if args.is_empty() {
        return emit_closure_step_call(
            lower.catalog,
            lower.mw,
            lower.rt,
            &mut lower.fw,
            cl_val,
            None,
            ret_ty,
        );
    }
    let mut cur_cl = cl_val.clone();
    for (idx, arg) in args.iter().enumerate() {
        let is_last = idx + 1 == args.len();
        let step_ret = if is_last { ret_ty } else { LlvmType::Ptr };
        let tmark = lower.wasm_temps_mark();
        if !is_last {
            for rem in &args[idx + 1..] {
                lower.wasm_push_temp(rem);
            }
        }
        let next = emit_closure_step_call(
            lower.catalog,
            lower.mw,
            lower.rt,
            &mut lower.fw,
            &cur_cl,
            Some(arg),
            step_ret,
        );
        if idx > 0 {
            emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &cur_cl);
        }
        if is_last {
            return next;
        }
        lower.emit_wasm_err_check(true);
        lower.wasm_truncate_temps(tmark);
        cur_cl = next;
    }
    unreachable!("non-empty args returns on final iteration")
}

/// Emits a curried indirect closure call inside an arbitrary [`FuncWriter`]
/// (used by C-ABI callback trampolines such as fold/map/reduce).
pub fn emit_curried_closure_call_in_fw(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    cl_val: &LlvmVal,
    args: &[LlvmVal],
    ret_ty: LlvmType,
) -> LlvmVal {
    if args.is_empty() {
        return emit_closure_step_call(catalog, mw, rt, fw, cl_val, None, ret_ty);
    }
    let mut cur_cl = cl_val.clone();
    for (idx, arg) in args.iter().enumerate() {
        let is_last = idx + 1 == args.len();
        let step_ret = if is_last { ret_ty } else { LlvmType::Ptr };
        let next = emit_closure_step_call(catalog, mw, rt, fw, &cur_cl, Some(arg), step_ret);
        if idx > 0 {
            emit_release_val(catalog, mw, rt, fw, &cur_cl);
        }
        if is_last {
            return next;
        }
        cur_cl = next;
    }
    unreachable!("non-empty args returns on final iteration")
}

/// Lowers an indirect curried closure application (`head arg0 arg1 ...`),
/// preserving strict left-to-right step-by-step evaluation when `arg_first` is absent
/// and pipe-first order when `arg_first` is set.
pub(super) fn lower_indirect_apply(
    lower: &mut FnLower<'_>,
    head: &SpecExpr,
    args: &[&SpecExpr],
    arg_first_flags: &[bool],
    expr: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    let ret_ty = match &expr.rep {
        ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(lower.program, lower.catalog, t),
        ValueRep::Boxed => LlvmType::Ptr,
    };
    let dicts_adapted = matches!(
        &head.kind,
        SpecExprKind::Dicts(inner, d)
            if !d.is_empty() && !matches!(inner.kind, SpecExprKind::MethodCall { .. })
    ) && !lower.is_fallback_abi();
    let boxed_call = !dicts_adapted
        && matches!(expr.rep, ValueRep::Boxed)
        && matches!(head.rep, ValueRep::Boxed);
    let (expected_ptys, param_ty_refs, call_ret): (Vec<LlvmType>, Vec<TypeRef>, LlvmType) =
        if boxed_call {
            (vec![LlvmType::Ptr; args.len()], Vec::new(), ret_ty)
        } else if let Some(t) = head.ty.as_ref() {
            let (ps, r) = split_fun_type(t, args.len());
            let ptys = ps
                .iter()
                .map(|pt| lower.catalog.resolve_type(lower.program, pt))
                .collect();
            let cret = if dicts_adapted && ps.len() == args.len() {
                lower.catalog.resolve_type(lower.program, &r)
            } else {
                ret_ty
            };
            (ptys, ps, cret)
        } else {
            (Vec::new(), Vec::new(), ret_ty)
        };
    if !arg_first_flags.iter().any(|&f| f) {
        let raw = lower_indirect_apply_strict(
            lower,
            head,
            args,
            &expected_ptys,
            &param_ty_refs,
            call_ret,
            live_after,
        )?;
        return Ok(lower.coerce(raw, ret_ty));
    }
    let tmark = lower.wasm_temps_mark();
    let evaled_args;
    let (cl_val, rel_cl) = if arg_first_flags.first().copied().unwrap_or(false) {
        let mut acc = live_after.clone();
        collect_used_locals(head, &lower.direct_closures, &mut acc);
        evaled_args = eval_closure_args(lower, args, &expected_ptys, &param_ty_refs, &acc)?;
        lower.borrow_expr(head, live_after)?
    } else {
        let mut head_live = live_after.clone();
        for a in args {
            collect_used_locals(a, &lower.direct_closures, &mut head_live);
        }
        let borrowed = lower.borrow_expr(head, &head_live)?;
        if borrowed.1 {
            lower.wasm_push_temp(&borrowed.0);
        }
        let mut arg_base = live_after.clone();
        if !borrowed.1 {
            collect_used_locals(head, &lower.direct_closures, &mut arg_base);
        }
        evaled_args = eval_closure_args(lower, args, &expected_ptys, &param_ty_refs, &arg_base)?;
        borrowed
    };
    lower.wasm_truncate_temps(tmark);
    let mut cur_cl = cl_val;
    let mut cur_rel = rel_cl;
    let mut start = 0;
    let raw = loop {
        let end = start + 1;
        let is_last = end == evaled_args.len();
        let step_ret = if is_last { call_ret } else { LlvmType::Ptr };
        let stage_tmark = lower.wasm_temps_mark();
        for remaining in &evaled_args[end..] {
            lower.wasm_push_temp(remaining);
        }
        let next = lower_closure_call(lower, &cur_cl, &evaled_args[start..end], step_ret);
        if cur_rel {
            emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &cur_cl);
        } else {
            lower.trim_owned(live_after);
        }
        lower.emit_wasm_err_check(true);
        lower.wasm_truncate_temps(stage_tmark);
        if is_last {
            break next;
        }
        cur_cl = next;
        cur_rel = true;
        start = end;
    };
    Ok(lower.coerce(raw, ret_ty))
}

fn lower_indirect_apply_strict(
    lower: &mut FnLower<'_>,
    head: &SpecExpr,
    args: &[&SpecExpr],
    expected_ptys: &[LlvmType],
    param_ty_refs: &[TypeRef],
    ret_ty: LlvmType,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    let mut head_live = live_after.clone();
    for a in args {
        collect_used_locals(a, &lower.direct_closures, &mut head_live);
    }
    let (mut cur_cl, mut cur_rel) = lower.borrow_expr(head, &head_live)?;
    let mut start = 0;
    Ok(loop {
        let is_last = start + 1 == args.len();
        let mut step_live = live_after.clone();
        for rem in &args[start + 1..] {
            collect_used_locals(rem, &lower.direct_closures, &mut step_live);
        }
        let mut eval_live = step_live.clone();
        if !cur_rel {
            collect_used_locals(head, &lower.direct_closures, &mut eval_live);
        }
        let stage_tmark = lower.wasm_temps_mark();
        if cur_rel {
            lower.wasm_push_temp(&cur_cl);
        }
        let expected = expected_ptys.get(start).copied();
        let raw_expr = match &args[start].kind {
            SpecExprKind::Box { expr: inner, .. }
                if expected.is_some_and(|t| t != LlvmType::Ptr) =>
            {
                inner.as_ref()
            }
            _ => args[start],
        };
        let raw_a = lower.lower_expr_live(raw_expr, &eval_live)?;
        let coerced_a = if expected == Some(LlvmType::Ptr)
            && param_ty_refs.is_empty()
            && !matches!(
                super::expr::strip_noop_lift(raw_expr).kind,
                SpecExprKind::Box { .. }
            ) {
            lower.emit_box_large_agg_if_needed(raw_a, raw_expr.ty.as_ref())
        } else {
            expected.map_or(raw_a.clone(), |pty| lower.coerce(raw_a, pty))
        };
        let coerced_a = match param_ty_refs.get(start) {
            Some(dst_ty) => lower.adapt_closure_arg_if_needed(coerced_a, raw_expr, dst_ty),
            None => coerced_a,
        };
        let call_ret = if is_last { ret_ty } else { LlvmType::Ptr };
        let next = lower_closure_call(lower, &cur_cl, &[coerced_a], call_ret);
        if cur_rel {
            emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &cur_cl);
        } else {
            lower.trim_owned(&step_live);
        }
        lower.emit_wasm_err_check(true);
        lower.wasm_truncate_temps(stage_tmark);
        if is_last {
            break next;
        }
        cur_cl = next;
        cur_rel = true;
        start += 1;
    })
}

fn eval_closure_args(
    lower: &mut FnLower<'_>,
    args: &[&SpecExpr],
    expected_ptys: &[LlvmType],
    param_ty_refs: &[TypeRef],
    base_live: &BTreeSet<String>,
) -> Result<Vec<LlvmVal>, CodegenError> {
    let mut arg_live = vec![BTreeSet::new(); args.len()];
    let mut acc = base_live.clone();
    for i in (0..args.len()).rev() {
        arg_live[i].clone_from(&acc);
        collect_used_locals(args[i], &lower.direct_closures, &mut acc);
    }
    let mut out = Vec::with_capacity(args.len());
    for (idx, (a, lv)) in args.iter().zip(&arg_live).enumerate() {
        let expected = expected_ptys.get(idx).copied();
        let raw_a = match &a.kind {
            SpecExprKind::Box { expr: inner, .. }
                if expected.is_some_and(|t| t != LlvmType::Ptr) =>
            {
                inner.as_ref()
            }
            _ => *a,
        };
        let v = lower.lower_expr_live(raw_a, lv)?;
        let c = if expected == Some(LlvmType::Ptr)
            && param_ty_refs.is_empty()
            && !matches!(
                super::expr::strip_noop_lift(raw_a).kind,
                SpecExprKind::Box { .. }
            ) {
            lower.emit_box_large_agg_if_needed(v, raw_a.ty.as_ref())
        } else {
            match expected {
                Some(t) => lower.coerce(v, t),
                None => v,
            }
        };
        let c = match param_ty_refs.get(idx) {
            Some(dst_ty) => lower.adapt_closure_arg_if_needed(c, raw_a, dst_ty),
            None => c,
        };
        lower.wasm_push_temp(&c);
        out.push(c);
    }
    Ok(out)
}
