//! Application (`App`), non-escaping closure SROA calls, inline `Perform`,
//! escaping closure invocation, and checked built-in foreign binding lowering.

use std::collections::BTreeSet;
use std::rc::Rc;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::CodegenError;
use super::closure::{emit_partial_application, lower_closure_call, lower_direct_lambda};
use super::expr::{FnLower, format_call_args};
use super::numeric::{LlvmVal, emit_shift, emit_unsafe_div_rem};
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches direct, SROA closure, immediately-invoked lambda, constructor, inline perform, foreign, and closure calls"
    )]
    pub(super) fn lower_app(
        &mut self,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut args = Vec::new();
        let mut arg_first_flags = Vec::new();
        let mut head = expr;
        while let SpecExprKind::App {
            func,
            arg,
            arg_first,
            ..
        } = &head.kind
        {
            args.push(arg.as_ref());
            arg_first_flags.push(*arg_first);
            head = func.as_ref();
        }
        args.reverse();
        arg_first_flags.reverse();

        match &head.kind {
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                let sig = self
                    .sigs
                    .get(target)
                    .ok_or_else(|| {
                        CodegenError::at(expr.span, format!("unknown function `{target}`"))
                    })?
                    .clone();
                if args.len() > sig.params.len() {
                    return Err(CodegenError::at(
                        expr.span,
                        format!(
                            "arity mismatch calling `{target}`: expected {}, got {}",
                            sig.params.len(),
                            args.len()
                        ),
                    ));
                }
                let evaled = self.eval_args(&args, &sig.params[..args.len()], live_after)?;
                if args.len() < sig.params.len() {
                    return Ok(emit_partial_application(self, &sig, &evaled));
                }
                let args_str = format_call_args(&evaled);
                let res = self.fw.fresh_reg("call");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    sig.ret.ir_name(),
                    sig.llvm_name
                ));
                Ok(LlvmVal::new(sig.ret, res))
            }
            // Direct one-shot `resume(arg)` inside a selective-CPS handler arm (`#2532`):
            // invokes `flick_cps_frame_drive` directly with zero closure heap allocation!
            SpecExprKind::Local(name)
                if args.len() == 1 && self.resume_handles.contains_key(name) =>
            {
                let handle = self.resume_handles[name].clone();
                let raw_arg = match &args[0].kind {
                    SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
                    _ => args[0],
                };
                let arg_val = self.lower_expr_live(raw_arg, live_after)?;
                Ok(super::cps_handle::lower_resume_call(
                    self, &handle, &arg_val,
                ))
            }
            // Non-escaping scalar-replaced local closure (`#2534`): direct register call!
            SpecExprKind::Local(name)
                if self
                    .direct_closures
                    .get(name)
                    .is_some_and(|dc| dc.param_tys.len() == args.len()) =>
            {
                let dc = self.direct_closures[name].clone();
                let mut arg_live = vec![BTreeSet::new(); args.len()];
                let mut acc = live_after.clone();
                for (cap_name, _) in &dc.captures {
                    acc.insert(cap_name.clone());
                }
                for i in (0..args.len()).rev() {
                    arg_live[i].clone_from(&acc);
                    collect_used_locals(args[i], &self.direct_closures, &mut acc);
                }
                let mut evaled_args = Vec::with_capacity(args.len());
                for ((a, &pty), lv) in args.iter().zip(&dc.param_tys).zip(&arg_live) {
                    let v = self.lower_expr_live(a, lv)?;
                    evaled_args.push(self.coerce(v, pty));
                }
                let mut call_vals = Vec::with_capacity(dc.captures.len() + evaled_args.len());
                for (idx, (cap_name, cap_ty)) in dc.captures.iter().enumerate() {
                    let mut cap_live = live_after.clone();
                    for (later, _) in &dc.captures[idx + 1..] {
                        cap_live.insert(later.clone());
                    }
                    let cv = self.use_local_owned(cap_name, &cap_live, expr.span)?;
                    call_vals.push(self.coerce(cv, *cap_ty));
                }
                call_vals.extend(evaled_args);
                let args_str = format_call_args(&call_vals);
                let res = self.fw.fresh_reg("sroa");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                Ok(LlvmVal::new(dc.ret_ty, res))
            }
            // Immediately invoked lambda `(\x -> body)(arg)`: zero heap allocation!
            SpecExprKind::Lambda { params, body } if params.len() == args.len() => {
                let dc = lower_direct_lambda(self, params, body, head)?;
                let mut arg_live = vec![BTreeSet::new(); args.len()];
                let mut acc = live_after.clone();
                for (cap_name, _) in &dc.captures {
                    acc.insert(cap_name.clone());
                }
                for i in (0..args.len()).rev() {
                    arg_live[i].clone_from(&acc);
                    collect_used_locals(args[i], &self.direct_closures, &mut acc);
                }
                let mut evaled_args = Vec::with_capacity(args.len());
                for ((a, &pty), lv) in args.iter().zip(&dc.param_tys).zip(&arg_live) {
                    let v = self.lower_expr_live(a, lv)?;
                    evaled_args.push(self.coerce(v, pty));
                }
                let mut call_vals = Vec::with_capacity(dc.captures.len() + evaled_args.len());
                for (idx, (cap_name, cap_ty)) in dc.captures.iter().enumerate() {
                    let mut cap_live = live_after.clone();
                    for (later, _) in &dc.captures[idx + 1..] {
                        cap_live.insert(later.clone());
                    }
                    let cv = self.use_local_owned(cap_name, &cap_live, expr.span)?;
                    call_vals.push(self.coerce(cv, *cap_ty));
                }
                call_vals.extend(evaled_args);
                let args_str = format_call_args(&call_vals);
                let res = self.fw.fresh_reg("immcl");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                Ok(LlvmVal::new(dc.ret_ty, res))
            }
            SpecExprKind::Construct { ctor, .. } => {
                let info = self
                    .registry
                    .lookup(&ctor.module, &ctor.name)
                    .cloned()
                    .ok_or_else(|| {
                        CodegenError::at(
                            expr.span,
                            format!("unknown constructor `{}.{}`", ctor.module, ctor.name),
                        )
                    })?;
                let field_tys =
                    self.catalog
                        .resolve_ctor_fields(self.program, ctor, expr.ty.as_ref());
                let use_tys = if field_tys.len() == args.len() {
                    field_tys
                } else {
                    info.field_types.clone()
                };
                let mut arg_live = vec![BTreeSet::new(); args.len()];
                let mut acc = live_after.clone();
                for i in (0..args.len()).rev() {
                    arg_live[i].clone_from(&acc);
                    collect_used_locals(args[i], &self.direct_closures, &mut acc);
                }
                let mut vals = Vec::with_capacity(args.len());
                for ((arg, fty), lv) in args.iter().zip(&use_tys).zip(&arg_live) {
                    let v = self.lower_expr_live(arg, lv)?;
                    vals.push(self.coerce(v, *fty));
                }
                let adt_ty = self
                    .catalog
                    .resolve_ctor_type(self.program, ctor, expr.ty.as_ref());
                if let LlvmType::Agg(agg_id) = adt_ty {
                    return Ok(emit_construct_unboxed(
                        self.catalog,
                        &mut self.fw,
                        agg_id,
                        info.tag,
                        &vals,
                    ));
                }
                let reuse_tok = self.pending_reuse.take();
                Ok(self.rt.emit_heap_aggregate_with_reuse(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    reuse_tok.as_ref(),
                    TAG_ADT,
                    &info.tag.to_string(),
                    &vals,
                ))
            }
            SpecExprKind::Perform { effect, op, .. } => {
                let key = (effect.clone(), op.clone());
                let Some(inline_arm) = self.inline_handlers.get(&key).map(Rc::clone) else {
                    return Err(CodegenError::at(
                        expr.span,
                        format!("unhandled or non-inlineable effect perform `{effect}.{op}`"),
                    ));
                };
                if args.len() != 1 {
                    return Err(CodegenError::at(
                        expr.span,
                        format!("inline effect `{effect}.{op}` expects 1 argument"),
                    ));
                }
                let mut body_live = live_after.clone();
                collect_used_locals(&inline_arm.body, &self.direct_closures, &mut body_live);
                let arg_val = self.lower_expr_live(args[0], &body_live)?;
                let saved_locals = self.locals.clone();
                self.bind_irrefutable_pat(
                    &inline_arm.param_pat,
                    arg_val,
                    args[0].ty.as_ref(),
                    &body_live,
                    expr.span,
                )?;
                let out = self.lower_expr_live(&inline_arm.body, live_after)?;
                self.locals = saved_locals;
                Ok(out)
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                self.lower_foreign_call(module, name, &args, expr, live_after)
            }
            _ => {
                let mut evaled_args = Vec::with_capacity(args.len());
                let (cl_val, rel_cl) = if arg_first_flags.first().copied().unwrap_or(false) {
                    let mut arg_live = vec![BTreeSet::new(); args.len()];
                    let mut acc = live_after.clone();
                    collect_used_locals(head, &self.direct_closures, &mut acc);
                    for i in (0..args.len()).rev() {
                        arg_live[i].clone_from(&acc);
                        collect_used_locals(args[i], &self.direct_closures, &mut acc);
                    }
                    for (a, lv) in args.iter().zip(&arg_live) {
                        evaled_args.push(self.lower_expr_live(a, lv)?);
                    }
                    self.borrow_expr(head, live_after)?
                } else {
                    let mut head_live = live_after.clone();
                    for a in &args {
                        collect_used_locals(a, &self.direct_closures, &mut head_live);
                    }
                    let borrowed = self.borrow_expr(head, &head_live)?;
                    let mut arg_live = vec![BTreeSet::new(); args.len()];
                    let mut acc = live_after.clone();
                    for i in (0..args.len()).rev() {
                        arg_live[i].clone_from(&acc);
                        collect_used_locals(args[i], &self.direct_closures, &mut acc);
                    }
                    for (a, lv) in args.iter().zip(&arg_live) {
                        evaled_args.push(self.lower_expr_live(a, lv)?);
                    }
                    borrowed
                };
                let ret_ty = llvm_type_of_rep_unboxed(
                    self.program,
                    self.catalog,
                    &expr.rep,
                    expr.ty.as_ref(),
                );
                let out = lower_closure_call(self, &cl_val, &evaled_args, ret_ty);
                if rel_cl {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cl_val);
                }
                Ok(out)
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches built-in foreign intrinsics with borrow-aware lowering"
    )]
    pub(super) fn lower_foreign_call(
        &mut self,
        module: &str,
        name: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let Some(val) =
            self.try_lower_dense_foreign_call(module, name, args, whole, live_after)?
        {
            return Ok(val);
        }
        let span = whole.span;
        let binding = self.lookup_foreign_binding(module, name);
        let is_kernel = binding
            .as_ref()
            .is_some_and(|(m, _)| m == "flick:rt" || m == "flick:String");
        // Kernel intrinsics are lowered directly to typed LLVM operations and
        // never need generic heap-boxed arguments added by polymorphic foreign calls.
        let unboxed_args: Vec<&SpecExpr> = args
            .iter()
            .map(|&a| {
                if is_kernel && let SpecExprKind::Box { expr: inner, .. } = &a.kind {
                    inner.as_ref()
                } else {
                    a
                }
            })
            .collect();
        let args = unboxed_args.as_slice();

        // Strictly borrowing read-only kernels avoid retain+release pairs on live
        // locals inside tight fused loops (`#2561`).
        if let Some((fmod, fname)) = binding.as_ref()
            && let Some(val) =
                self.try_lower_borrowed_kernel_foreign(fmod, fname, args, whole, live_after)?
        {
            return Ok(val);
        }

        // Strictly borrowing string/host foreigns avoid retain+release pairs on live locals.
        match (module, name) {
            ("String", "length") if args.len() == 1 => {
                let (s_val, rel_s) = self.borrow_expr(args[0], live_after)?;
                let out = self.rt.emit_utf16_len(self.mw, &mut self.fw, &s_val);
                if rel_s {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s_val);
                }
                return Ok(out);
            }
            ("Host", "raw_stdout_line") | ("Console" | "IO", "println" | "print_line")
                if args.len() == 1 =>
            {
                if !self.rt.profile.supports_posix_host {
                    return Err(CodegenError::at(
                        span,
                        format!(
                            "POSIX host I/O `{module}.{name}` is not supported on freestanding `{}`",
                            self.rt.profile.triple
                        ),
                    ));
                }
                let (s_val, rel_s) = self.borrow_expr(args[0], live_after)?;
                self.rt
                    .emit_posix_println_utf16(self.mw, &mut self.fw, &s_val);
                if rel_s {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s_val);
                }
                return Ok(LlvmVal::unit());
            }
            _ => {}
        }

        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for i in (0..args.len()).rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let mut evaled = Vec::with_capacity(args.len());
        for (a, lv) in args.iter().zip(&arg_live) {
            evaled.push(self.lower_expr_live(a, lv)?);
        }
        match (module, name) {
            ("Int" | "Int32", "shift_left") if evaled.len() == 2 => Ok(emit_shift(
                &mut self.fw,
                LlvmType::I32,
                "shl",
                &evaled[0].repr,
                &evaled[1].repr,
            )),
            ("Int" | "Int32", "shift_right") if evaled.len() == 2 => Ok(emit_shift(
                &mut self.fw,
                LlvmType::I32,
                "ashr",
                &evaled[0].repr,
                &evaled[1].repr,
            )),
            ("Int" | "Int32", "shift_right_unsigned") if evaled.len() == 2 => Ok(emit_shift(
                &mut self.fw,
                LlvmType::I32,
                "lshr",
                &evaled[0].repr,
                &evaled[1].repr,
            )),
            ("Int" | "Int32", "unsafe_div") if evaled.len() == 2 => {
                self.rt.require_trap(self.mw);
                Ok(emit_unsafe_div_rem(
                    &mut self.fw,
                    LlvmType::I32,
                    32,
                    true,
                    false,
                    &evaled[0].repr,
                    &evaled[1].repr,
                ))
            }
            ("Int" | "Int32", "unsafe_rem") if evaled.len() == 2 => {
                self.rt.require_trap(self.mw);
                Ok(emit_unsafe_div_rem(
                    &mut self.fw,
                    LlvmType::I32,
                    32,
                    true,
                    true,
                    &evaled[0].repr,
                    &evaled[1].repr,
                ))
            }
            ("Int" | "Int32", "to_string") if evaled.len() == 1 => {
                self.rt.require_utf16(self.mw);
                let ext = self.fw.fresh_reg("sext");
                let out = self.fw.fresh_reg("itos");
                self.fw
                    .emit(&format!("{ext} = sext i32 {} to i64", evaled[0].repr));
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_utf16_from_i64(i64 {ext})"
                ));
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("Int" | "Int32", "to_float") if evaled.len() == 1 => {
                let out = self.fw.fresh_reg("itof");
                self.fw
                    .emit(&format!("{out} = sitofp i32 {} to double", evaled[0].repr));
                Ok(LlvmVal::new(LlvmType::F64, out))
            }
            _ => {
                if let Some(val) = self.try_lower_kernel_foreign(module, name, &evaled, args, whole)
                {
                    return Ok(val);
                }
                self.lower_wit_foreign_call(module, name, &evaled, span)
            }
        }
    }
}
