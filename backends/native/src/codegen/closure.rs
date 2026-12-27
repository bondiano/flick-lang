//! Closure lifting, non-escaping closure scalar replacement (`#2534`), and
//! indirect invocation over Perceus RC environments.
//!
//! - Non-escaping local closures lift directly to `@__flick_sroa_cl_<id>(caps..., args...)`
//!   with zero heap allocation and zero indirect calls.
//! - Escaping capturing lambdas allocate `{ %flick_header, i32 0, ptr @entry, caps... }`
//!   via `flick_rc_alloc(TAG_CLOSURE)` with a drop helper releasing only captured slots
//!   (`start_index = 1`) and invoke `@entry(ptr %closure, args...)`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecParam, SpecStmt, ValueRep};

use super::CodegenError;
use super::escape::DirectClosure;
use super::expr::{FnLower, TailContext, format_call_args};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_retain_val};
use super::pattern::{collect_pat_binders, simple_param_name};
use super::tail_trampoline::FnSig;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, llvm_type_of_rep_unboxed, split_fun_type};

/// Emits a Perceus RC partial-application closure wrapping a direct top-level function
/// `sig` with `captured_args` already evaluated (`captured_args.len() < sig.params.len()`).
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

/// Lifts a proven non-escaping local lambda into a direct internal LLVM function
/// receiving captured outer locals directly in registers (zero heap allocation).
pub fn lower_direct_lambda(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> Result<DirectClosure, CodegenError> {
    lower_direct_lambda_named(lower, None, params, body, whole)
}

/// Lifts a proven non-escaping local lambda, optionally binding `self_name`
/// for direct self-recursion inside its own body.
pub fn lower_direct_lambda_named(
    lower: &mut FnLower<'_>,
    self_name: Option<&str>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> Result<DirectClosure, CodegenError> {
    let (param_sig_vec, ret_ty, mut free) = analyze_lambda_signature(lower, params, body, whole);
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
    let dc = DirectClosure {
        llvm_name: fn_name.clone(),
        captures: captures.clone(),
        param_tys: param_sig_vec.iter().map(|(_, t)| *t).collect(),
        ret_ty,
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
        if let Some(name) = self_name {
            sub.direct_closures.insert(name.to_owned(), dc.clone());
        }
        sub.fw.start_block("entry");
        for (idx, (cap_name, cap_ty)) in captures.iter().enumerate() {
            sub.bind_param(
                cap_name.clone(),
                LlvmVal::new(*cap_ty, format!("%cap.{idx}")),
            );
        }
        for (idx, (pname, pty)) in param_sig_vec.iter().enumerate() {
            sub.bind_param(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
        }
        sub.lower_tail(body, ret_ty)?;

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
    let (param_sig_vec, ret_ty, free) = analyze_lambda_signature(lower, params, body, whole);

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
        sub.fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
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
        for (idx, (pname, pty)) in param_sig_vec.iter().enumerate() {
            sub.bind_param(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
        }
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

fn analyze_lambda_signature(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> (Vec<(String, LlvmType)>, LlvmType, BTreeSet<String>) {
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
    for (idx, p) in params.iter().enumerate() {
        let pname = simple_param_name(&p.pat, idx);
        let pty =
            llvm_type_of_rep_unboxed(lower.program, lower.catalog, &p.rep, fun_param_tys.get(idx));
        param_sig_vec.push((pname, pty));
    }
    let ret_ty = match &body.rep {
        ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(lower.program, lower.catalog, t),
        ValueRep::Boxed => body
            .ty
            .as_ref()
            .or(fun_ret_ty.as_ref())
            .map_or(LlvmType::I32, |t| {
                llvm_type_of_ref_unboxed(lower.program, lower.catalog, t)
            }),
    };
    (param_sig_vec, ret_ty, free)
}

#[expect(
    clippy::too_many_lines,
    reason = "AST walk across SpecExprKind variants collecting free outer locals"
)]
fn collect_free_locals(
    expr: &SpecExpr,
    bound: &BTreeSet<String>,
    available: &BTreeMap<String, LlvmVal>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        SpecExprKind::Local(name) => {
            if !bound.contains(name) && available.contains_key(name) {
                out.insert(name.clone());
            }
        }
        SpecExprKind::Binary(_, l, r) | SpecExprKind::RecordOverlay(l, r) => {
            collect_free_locals(l, bound, available, out);
            collect_free_locals(r, bound, available, out);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => {
            collect_free_locals(e, bound, available, out);
        }
        SpecExprKind::App { func, arg, .. } => {
            collect_free_locals(func, bound, available, out);
            collect_free_locals(arg, bound, available, out);
        }
        SpecExprKind::If(c, t, e) => {
            collect_free_locals(c, bound, available, out);
            collect_free_locals(t, bound, available, out);
            collect_free_locals(e, bound, available, out);
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = bound.clone();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        collect_free_locals(value, &inner, available, out);
                        let mut names = Vec::new();
                        collect_pat_binders(pat, &mut names);
                        for n in names {
                            inner.insert(n.to_owned());
                        }
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        collect_free_locals(value, &inner, available, out);
                        inner.insert(name.clone());
                    }
                    SpecStmt::Assign(_, value) | SpecStmt::Expr(value) => {
                        collect_free_locals(value, &inner, available, out);
                    }
                }
            }
            collect_free_locals(tail, &inner, available, out);
        }
        SpecExprKind::Match(scrut, arms) => {
            collect_free_locals(scrut, bound, available, out);
            for arm in arms {
                let mut inner = bound.clone();
                let mut names = Vec::new();
                collect_pat_binders(&arm.pat, &mut names);
                for n in names {
                    inner.insert(n.to_owned());
                }
                if let Some(g) = &arm.guard {
                    collect_free_locals(g, &inner, available, out);
                }
                collect_free_locals(&arm.body, &inner, available, out);
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            for e in es {
                collect_free_locals(e, bound, available, out);
            }
        }
        SpecExprKind::Record { fields, .. } => {
            for (_, e) in fields {
                collect_free_locals(e, bound, available, out);
            }
        }
        SpecExprKind::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                let mut names = Vec::new();
                collect_pat_binders(&p.pat, &mut names);
                for n in names {
                    inner.insert(n.to_owned());
                }
            }
            collect_free_locals(body, &inner, available, out);
        }
        SpecExprKind::Loop { condition, body } => {
            collect_free_locals(condition, bound, available, out);
            collect_free_locals(body, bound, available, out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                collect_free_locals(c, bound, available, out);
            }
            collect_free_locals(body, bound, available, out);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            collect_free_locals(v, bound, available, out);
        }
        _ => {}
    }
}
