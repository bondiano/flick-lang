//! Closure lifting, non-escaping closure scalar replacement (`#2534`), and
//! indirect invocation over Perceus RC environments.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecParam, SpecPat, ValueRep};
use flick_ir::TypeRef;

use super::CodegenError;
use super::escape::DirectClosure;
use super::expr::{FnLower, TailContext, format_call_args};
use super::expr_util::collect_free_locals;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_retain_val};
use super::pattern::{collect_pat_binders, simple_param_name};
use super::tail_trampoline::FnSig;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, split_fun_type};

/// Emits a Perceus RC partial-application closure wrapping `sig` with `captured_args`.
pub fn emit_partial_application(
    lower: &mut FnLower<'_>,
    sig: &FnSig,
    captured_args: &[LlvmVal],
) -> LlvmVal {
    let closure_id = lower.mw.source_map.len();
    let fn_name = format!("__flick_pap_{closure_id}");
    lower.mw.source_map.push(super::ir_writer::SourceMapEntry {
        symbol: fn_name.clone(),
        file: "<closure:pap>".into(),
        line: 0,
        column: 0,
    });

    let mut env_field_types = Vec::with_capacity(1 + captured_args.len());
    env_field_types.push(LlvmType::Ptr);
    for val in captured_args {
        env_field_types.push(val.ty);
    }

    let remaining = &sig.params[captured_args.len()..];
    let mut sub_fw = super::ir_writer::FuncWriter::new();
    sub_fw.start_block("entry");
    let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");

    let mut call_args = Vec::with_capacity(sig.params.len());
    for idx in 0..captured_args.len() {
        let loaded = lower.rt.emit_load_aggregate_field(
            &mut sub_fw,
            lower.catalog,
            &env_ptr,
            &env_field_types,
            idx + 1,
        );
        if lower.catalog.is_managed(loaded.ty) {
            emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut sub_fw, &loaded);
        }
        call_args.push(loaded);
    }
    for (idx, (_, pty)) in remaining.iter().enumerate() {
        call_args.push(LlvmVal::new(*pty, format!("%p.{idx}")));
    }
    let args_str = format_call_args(&call_args);
    let res = sub_fw.fresh_reg("pap");
    sub_fw.emit(&format!(
        "{res} = call {} @{}({args_str})",
        sig.ret.ir_name(),
        sig.llvm_name
    ));
    sub_fw.emit_ret(sig.ret, &res);

    let mut hdr = String::from("ptr %cl.env");
    for (idx, (_, pty)) in remaining.iter().enumerate() {
        let _ = write!(hdr, ", {} %p.{idx}", pty.ir_name());
    }
    let fn_ir = format!(
        "define internal {} @{fn_name}({hdr}) {{\n{}}}",
        sig.ret.ir_name(),
        sub_fw.buf
    );
    lower.mw.push_function(&fn_ir);

    let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
    lower.rt.emit_closure_heap_aggregate(
        lower.mw,
        &mut lower.fw,
        lower.catalog,
        &entry_fn,
        captured_args,
    )
}

/// Lifts a non-escaping lambda into a direct internal LLVM function.
pub fn lower_direct_lambda(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> Result<DirectClosure, CodegenError> {
    lower_direct_lambda_impl(lower, None, params, body, whole, CaptureOwnership::Owned)
}

/// Lifts a non-escaping lambda with borrowed captures (zero RC traffic per call).
pub fn lower_direct_lambda_borrowed(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> Result<DirectClosure, CodegenError> {
    lower_direct_lambda_impl(lower, None, params, body, whole, CaptureOwnership::Borrowed)
}

/// Lifts a non-escaping lambda, optionally binding `self_name` for self-recursion.
pub fn lower_direct_lambda_named(
    lower: &mut FnLower<'_>,
    self_name: Option<&str>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> Result<DirectClosure, CodegenError> {
    lower_direct_lambda_impl(
        lower,
        self_name,
        params,
        body,
        whole,
        CaptureOwnership::Owned,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CaptureOwnership {
    Owned,
    Borrowed,
}

#[expect(
    clippy::too_many_lines,
    reason = "emits direct SROA lambda with optional LoopLocal self-tail-call header"
)]
fn lower_direct_lambda_impl(
    lower: &mut FnLower<'_>,
    self_name: Option<&str>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
    cap_ownership: CaptureOwnership,
) -> Result<DirectClosure, CodegenError> {
    let LambdaSig {
        params: param_sig_vec,
        param_types: param_type_refs,
        ret_ty,
        mut free,
    } = analyze_lambda_signature(lower, params, body, whole);
    if let Some(name) = self_name {
        free.remove(name);
    }

    let captures: Vec<(String, LlvmType)> = free
        .into_iter()
        .filter_map(|name| lower.locals.get(&name).map(|v| (name, v.ty)))
        .collect();
    let closure_id = lower.mw.source_map.len();
    let fn_name = format!("__flick_sroa_cl_{closure_id}");
    lower.mw.source_map.push(super::ir_writer::SourceMapEntry {
        symbol: fn_name.clone(),
        file: "<closure:sroa>".into(),
        line: 0,
        column: 0,
    });
    let may_fail = lower
        .wasm_fail_plan
        .is_some_and(|p| p.expr_may_fail(lower.program, body));
    let dc = DirectClosure {
        llvm_name: fn_name.clone(),
        captures: captures.clone(),
        param_tys: param_sig_vec.iter().map(|(_, t)| *t).collect(),
        ret_ty,
        may_fail,
    };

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
        sub.range_opt_enabled = lower.range_opt_enabled;
        sub.fn_ret_ty = ret_ty;
        sub.wasm_fail_plan = lower.wasm_fail_plan;
        if let Some(name) = self_name {
            sub.direct_closures.insert(name.to_owned(), dc.clone());
        }
        sub.fw.start_block("entry");
        let mut body_used = BTreeSet::new();
        collect_used_locals(body, &sub.direct_closures, &mut body_used);
        let mut capture_names = BTreeSet::new();
        for (idx, (cap_name, cap_ty)) in captures.iter().enumerate() {
            let cap_val = LlvmVal::new(*cap_ty, format!("%cap.{idx}"));
            match cap_ownership {
                CaptureOwnership::Owned => sub.bind_param(cap_name.clone(), cap_val),
                CaptureOwnership::Borrowed => {
                    sub.locals.insert(cap_name.clone(), cap_val);
                    sub.borrowed_locals.insert(cap_name.clone());
                }
            }
            capture_names.insert(cap_name.clone());
        }
        if let Some(name) = self_name {
            let mut param_slots = Vec::with_capacity(param_sig_vec.len());
            for (idx, (_, pty)) in param_sig_vec.iter().enumerate() {
                let slot = sub.fw.fresh_reg(&format!("lp.{idx}"));
                sub.fw.emit_alloca(&slot, &pty.ir_name());
                sub.fw
                    .emit(&format!("store {} %p.{idx}, ptr {slot}", pty.ir_name()));
                param_slots.push((slot, *pty));
            }
            let header_lbl = sub.fw.fresh_label("sroa.loop");
            sub.fw.emit_term(&format!("br label %{header_lbl}"));
            sub.fw.start_block(&header_lbl);
            let mut loaded_vals = Vec::with_capacity(param_slots.len());
            for (idx, (slot, pty)) in param_slots.iter().enumerate() {
                let reg = sub.fw.fresh_reg(&format!("lv.{idx}"));
                sub.fw
                    .emit(&format!("{reg} = load {}, ptr {slot}", pty.ir_name()));
                loaded_vals.push(LlvmVal::new(*pty, reg));
            }
            sub.loop_outer_owned.push(capture_names.clone());
            bind_lambda_params_vals(
                &mut sub,
                params,
                &param_sig_vec,
                &param_type_refs,
                &loaded_vals,
                &body_used,
                whole.span,
            )?;
            sub.tail_ctx = TailContext::LoopLocal {
                self_name: name.to_owned(),
                header_lbl,
                param_slots,
                capture_names,
            };
            sub.lower_tail(body, ret_ty)?;
            sub.loop_outer_owned.pop();
        } else {
            bind_lambda_params(
                &mut sub,
                params,
                &param_sig_vec,
                &param_type_refs,
                &body_used,
                whole.span,
            )?;
            sub.lower_tail(body, ret_ty)?;
        }

        let mut hdr = String::new();
        for (idx, (_, cap_ty)) in captures.iter().enumerate() {
            if idx > 0 {
                hdr.push_str(", ");
            }
            let _ = write!(hdr, "{} %cap.{idx}", cap_ty.ir_name());
        }
        for (idx, (_, pty)) in param_sig_vec.iter().enumerate() {
            if !hdr.is_empty() {
                hdr.push_str(", ");
            }
            let _ = write!(hdr, "{} %p.{idx}", pty.ir_name());
        }
        let fn_ir = format!(
            "define internal {} @{fn_name}({hdr}) nounwind {{\n{}}}",
            ret_ty.ir_name(),
            sub.fw.buf
        );
        sub.mw.push_function(&fn_ir);
    }

    Ok(dc)
}

/// Lifts an escaping `SpecExprKind::Lambda` into a top-level LLVM closure entry function
/// and returns the allocated Perceus RC closure pointer (owning captured references).
pub fn lower_lambda(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    lower_lambda_named(lower, None, params, body, whole, live_after)
}

/// Lifts an escaping `SpecExprKind::Lambda`, optionally binding `self_name`
/// to the closure's own `%cl.env` pointer for recursive local functions (`let rec`).
#[expect(
    clippy::too_many_lines,
    reason = "curries multi-stage lambdas, captures outer locals, and emits closure entry + env"
)]
pub fn lower_lambda_named(
    lower: &mut FnLower<'_>,
    self_name: Option<&str>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
    live_after: &BTreeSet<String>,
) -> Result<LlvmVal, CodegenError> {
    if params.len() > 1
        && let Some(split) = params.iter().position(|p| p.stage != params[0].stage)
    {
        let inner_ty = whole.ty.as_ref().map(|t| split_fun_type(t, split).1);
        let inner_lambda = SpecExpr {
            kind: SpecExprKind::Lambda {
                params: params[split..].to_vec(),
                body: Box::new(body.clone()),
            },
            span: whole.span,
            ty: inner_ty,
            rep: ValueRep::Boxed,
        };
        return lower_lambda_named(
            lower,
            self_name,
            &params[..split],
            &inner_lambda,
            whole,
            live_after,
        );
    }
    let LambdaSig {
        params: param_sig_vec,
        param_types: param_type_refs,
        ret_ty,
        mut free,
    } = analyze_lambda_signature(lower, params, body, whole);
    if let Some(name) = self_name {
        free.remove(name);
    }

    let capture_names: Vec<String> = free
        .into_iter()
        .filter(|name| lower.locals.contains_key(name))
        .collect();
    let mut captures: Vec<(String, LlvmVal)> = Vec::with_capacity(capture_names.len());
    for (idx, name) in capture_names.iter().enumerate() {
        let mut cap_live = live_after.clone();
        for later in &capture_names[idx + 1..] {
            cap_live.insert(later.clone());
        }
        let val = lower.use_local_owned(name, &cap_live, whole.span)?;
        captures.push((name.clone(), val));
    }

    let closure_id = lower.mw.source_map.len();
    let fn_name = format!("__flick_cl_{closure_id}");
    lower.mw.source_map.push(super::ir_writer::SourceMapEntry {
        symbol: fn_name.clone(),
        file: "<closure>".into(),
        line: 0,
        column: 0,
    });

    let mut env_field_types = Vec::with_capacity(1 + captures.len());
    env_field_types.push(LlvmType::Ptr); // entry function pointer at field index 0
    for (_, val) in &captures {
        env_field_types.push(val.ty);
    }

    let mut body_used = BTreeSet::new();
    collect_used_locals(body, &BTreeMap::new(), &mut body_used);

    // Emit the lifted closure body function. `%cl.env` is borrowed by the callee, so
    // managed captures used by the body are retained on entry and released before return.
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
        sub.fn_ret_ty = ret_ty;
        sub.wasm_fail_plan = lower.wasm_fail_plan;
        sub.fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        if let Some(name) = self_name
            && body_used.contains(name)
        {
            emit_retain_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &env_ptr);
            sub.bind_param(name.to_owned(), env_ptr.clone());
        }
        for (idx, (cap_name, _)) in captures.iter().enumerate() {
            let loaded = sub.rt.emit_load_aggregate_field(
                &mut sub.fw,
                sub.catalog,
                &env_ptr,
                &env_field_types,
                idx + 1,
            );
            if sub.catalog.is_managed(loaded.ty) {
                if body_used.contains(cap_name) {
                    emit_retain_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &loaded);
                    sub.bind_param(cap_name.clone(), loaded);
                }
            } else {
                sub.locals.insert(cap_name.clone(), loaded);
            }
        }
        bind_lambda_params(
            &mut sub,
            params,
            &param_sig_vec,
            &param_type_refs,
            &body_used,
            whole.span,
        )?;
        sub.lower_tail(body, ret_ty)?;

        let mut hdr = String::from("ptr %cl.env");
        for (idx, (_, pty)) in param_sig_vec.iter().enumerate() {
            let _ = write!(hdr, ", {} %p.{idx}", pty.ir_name());
        }
        let fn_ir = format!(
            "define internal {} @{fn_name}({hdr}) {{\n{}}}",
            ret_ty.ir_name(),
            sub.fw.buf
        );
        sub.mw.push_function(&fn_ir);
    }

    let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
    let cap_vals: Vec<LlvmVal> = captures.into_iter().map(|(_, v)| v).collect();
    Ok(lower.rt.emit_closure_heap_aggregate(
        lower.mw,
        &mut lower.fw,
        lower.catalog,
        &entry_fn,
        &cap_vals,
    ))
}

/// Emits an indirect call through a borrowed closure value `cl(args...)`.
pub fn lower_closure_call(
    lower: &mut FnLower<'_>,
    cl_val: &LlvmVal,
    args: &[LlvmVal],
    ret_ty: LlvmType,
) -> LlvmVal {
    let entry_ptr = lower.rt.emit_load_aggregate_field(
        &mut lower.fw,
        lower.catalog,
        cl_val,
        &[LlvmType::Ptr],
        0,
    );
    let mut call_args = Vec::with_capacity(1 + args.len());
    call_args.push(cl_val.clone());
    call_args.extend_from_slice(args);
    let args_str = format_call_args(&call_args);
    let res = lower.fw.fresh_reg("clcall");
    lower.fw.emit(&format!(
        "{res} = call {} {}({args_str})",
        ret_ty.ir_name(),
        entry_ptr.repr
    ));
    LlvmVal::new(ret_ty, res)
}

fn bind_lambda_params(
    sub: &mut FnLower<'_>,
    params: &[SpecParam],
    param_sig_vec: &[(String, LlvmType)],
    param_type_refs: &[Option<TypeRef>],
    body_used: &BTreeSet<String>,
    span: flick_ir::Span,
) -> Result<(), CodegenError> {
    let vals: Vec<LlvmVal> = param_sig_vec
        .iter()
        .enumerate()
        .map(|(idx, (_, pty))| LlvmVal::new(*pty, format!("%p.{idx}")))
        .collect();
    bind_lambda_params_vals(
        sub,
        params,
        param_sig_vec,
        param_type_refs,
        &vals,
        body_used,
        span,
    )
}

fn bind_lambda_params_vals(
    sub: &mut FnLower<'_>,
    params: &[SpecParam],
    param_sig_vec: &[(String, LlvmType)],
    param_type_refs: &[Option<TypeRef>],
    param_vals: &[LlvmVal],
    body_used: &BTreeSet<String>,
    span: flick_ir::Span,
) -> Result<(), CodegenError> {
    for (idx, ((p, (pname, _)), pval)) in
        params.iter().zip(param_sig_vec).zip(param_vals).enumerate()
    {
        if matches!(p.pat, SpecPat::Bind(_)) {
            sub.bind_param(pname.clone(), pval.clone());
        } else {
            sub.bind_irrefutable_pat(
                &p.pat,
                pval.clone(),
                param_type_refs.get(idx).and_then(Option::as_ref),
                body_used,
                span,
            )?;
        }
    }
    Ok(())
}

struct LambdaSig {
    params: Vec<(String, LlvmType)>,
    param_types: Vec<Option<TypeRef>>,
    ret_ty: LlvmType,
    free: BTreeSet<String>,
}

fn analyze_lambda_signature(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> LambdaSig {
    let mut bound = BTreeSet::new();
    for p in params {
        let mut names = Vec::new();
        collect_pat_binders(&p.pat, &mut names);
        for n in names {
            bound.insert(n.to_owned());
        }
    }
    let mut free = BTreeSet::new();
    collect_free_locals(body, &bound, &lower.locals, &mut free);

    let (fun_param_tys, fun_ret_ty) = match whole.ty.as_ref() {
        Some(t) => {
            let (ps, r) = split_fun_type(t, params.len());
            (ps, Some(r))
        }
        None => (Vec::new(), None),
    };
    let mut param_sig_vec = Vec::with_capacity(params.len());
    let mut param_type_refs = Vec::with_capacity(params.len());
    for (idx, p) in params.iter().enumerate() {
        let pname = simple_param_name(&p.pat, idx);
        let pty_ref = match &p.rep {
            ValueRep::Unboxed(t) => Some(t.clone()),
            ValueRep::Boxed => fun_param_tys.get(idx).cloned(),
        };
        let pty = match &p.rep {
            ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(lower.program, lower.catalog, t),
            ValueRep::Boxed => LlvmType::Ptr,
        };
        param_sig_vec.push((pname, pty));
        param_type_refs.push(pty_ref);
    }
    let ret_ty = match &body.rep {
        ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(lower.program, lower.catalog, t),
        ValueRep::Boxed => {
            if body.ty.is_none()
                && !matches!(body.kind, SpecExprKind::Box { .. })
                && let Some(t) = fun_ret_ty.as_ref()
            {
                llvm_type_of_ref_unboxed(lower.program, lower.catalog, t)
            } else {
                LlvmType::Ptr
            }
        }
    };
    LambdaSig {
        params: param_sig_vec,
        param_types: param_type_refs,
        ret_ty,
        free,
    }
}
