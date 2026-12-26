//! Closure lifting and indirect invocation over Perceus RC environments.
//!
//! Each capturing lambda allocates `{ %flick_header, i32 0, ptr @entry, caps... }`
//! via `flick_rc_alloc(TAG_CLOSURE)` and invokes `@entry(ptr %closure, args...)`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecParam, SpecStmt, ValueRep};

use super::CodegenError;
use super::expr::{FnLower, TailContext, format_call_args};
use super::numeric::LlvmVal;
use super::pattern::{collect_pat_binders, simple_param_name};
use super::runtime_calls::TAG_CLOSURE;
use super::types::{LlvmType, llvm_type_of_ref, llvm_type_of_rep, split_fun_type};

/// Lifts a local `SpecExprKind::Lambda` into a top-level LLVM closure entry function
/// and returns the allocated Perceus RC closure pointer.
pub fn lower_lambda(
    lower: &mut FnLower<'_>,
    params: &[SpecParam],
    body: &SpecExpr,
    whole: &SpecExpr,
) -> Result<LlvmVal, CodegenError> {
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
        let pty = llvm_type_of_rep(lower.program, &p.rep, fun_param_tys.get(idx));
        param_sig_vec.push((pname, pty));
    }
    let ret_ty = match &body.rep {
        ValueRep::Unboxed(t) => llvm_type_of_ref(lower.program, t),
        ValueRep::Boxed => body
            .ty
            .as_ref()
            .or(fun_ret_ty.as_ref())
            .map_or(LlvmType::I32, |t| llvm_type_of_ref(lower.program, t)),
    };

    let captures: Vec<(String, LlvmVal)> = free
        .into_iter()
        .filter_map(|name| lower.locals.get(&name).cloned().map(|v| (name, v)))
        .collect();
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

    // Emit the lifted closure body function.
    {
        let mut sub = FnLower::new(
            lower.program,
            lower.specialized,
            lower.sigs,
            lower.tail_plan,
            lower.registry,
            lower.mw,
            lower.rt,
            TailContext::None,
        );
        sub.fw.start_block("entry");
        let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
        for (idx, (cap_name, _)) in captures.iter().enumerate() {
            let loaded =
                sub.rt
                    .emit_load_aggregate_field(&mut sub.fw, &env_ptr, &env_field_types, idx + 1);
            sub.locals.insert(cap_name.clone(), loaded);
        }
        for (idx, (pname, pty)) in param_sig_vec.iter().enumerate() {
            sub.locals
                .insert(pname.clone(), LlvmVal::new(*pty, format!("%p.{idx}")));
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

    // Allocate the closure environment object holding `[entry_fn, cap0, cap1, ...]`.
    let mut agg_vals = Vec::with_capacity(1 + captures.len());
    agg_vals.push(LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}")));
    for (_, v) in captures {
        agg_vals.push(v);
    }
    Ok(lower
        .rt
        .emit_heap_aggregate(lower.mw, &mut lower.fw, TAG_CLOSURE, 0, &agg_vals))
}

/// Emits an indirect call through a closure value `cl(args...)`.
pub fn lower_closure_call(
    lower: &mut FnLower<'_>,
    cl_val: &LlvmVal,
    args: &[LlvmVal],
    ret_ty: LlvmType,
) -> LlvmVal {
    let entry_ptr = lower
        .rt
        .emit_load_aggregate_field(&mut lower.fw, cl_val, &[LlvmType::Ptr], 0);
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
                    SpecStmt::Var { name, value, .. } => {
                        collect_free_locals(value, &inner, available, out);
                        inner.insert(name.clone());
                    }
                    SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => {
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
        _ => {}
    }
}
