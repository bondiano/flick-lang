//! Application (`App`), non-escaping closure SROA calls, inline `Perform`,
//! escaping closure invocation, and checked built-in foreign binding lowering.

use std::collections::BTreeSet;
use std::rc::Rc;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};

use super::CodegenError;
use super::closure::{emit_partial_application, lower_closure_call, lower_direct_lambda};
use super::expr::{FnLower, format_call_args};
use super::expr_foreign_call::ArgAdapt;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::{LlvmType, llvm_type_of_ref_unboxed};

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
        let mut stages = Vec::new();
        let mut arg_first_flags = Vec::new();
        let mut head = expr;
        while let SpecExprKind::App {
            func,
            arg,
            stage,
            arg_first,
        } = &head.kind
        {
            args.push(arg.as_ref());
            stages.push(*stage);
            arg_first_flags.push(*arg_first);
            let mut next = func.as_ref();
            loop {
                match &next.kind {
                    SpecExprKind::Lift(inner, _)
                    | SpecExprKind::Box { expr: inner, .. }
                    | SpecExprKind::Unbox { expr: inner, .. } => next = inner.as_ref(),
                    SpecExprKind::Dicts(inner, dicts) if dicts.is_empty() => {
                        next = inner.as_ref();
                    }
                    _ => break,
                }
            }
            head = next;
        }
        args.reverse();
        stages.reverse();
        arg_first_flags.reverse();

        match &head.kind {
            SpecExprKind::CallDirect { target, dicts }
            | SpecExprKind::CallFallback { target, dicts } => {
                let sig = self
                    .sigs
                    .get(target)
                    .ok_or_else(|| {
                        CodegenError::at(expr.span, format!("unknown function `{target}`"))
                    })?
                    .clone();
                if dicts.is_empty()
                    && args.len() == 2
                    && matches!(
                        target.0.as_str(),
                        "Int.unsafe_div"
                            | "Int.unsafe_rem"
                            | "Int32.unsafe_div"
                            | "Int32.unsafe_rem"
                    )
                {
                    let is_rem = target.0.ends_with("unsafe_rem");
                    let evaled = self.eval_args_ordered(
                        &args,
                        &sig.params[..2],
                        &arg_first_flags,
                        live_after,
                    )?;
                    let msg_ptr =
                        if self.rt.profile.supports_posix_host {
                            self.rt.require_posix(self.mw);
                            let kind = if is_rem { "unsafe_rem" } else { "unsafe_div" };
                            let loc = self
                                .mw
                                .format_span_location(expr.span)
                                .map_or_else(String::new, |l| format!("\n  at {l}"));
                            Some(self.intern_cstr(&format!(
                                "RangeError: Int.{kind}: division by zero{loc}"
                            )))
                        } else {
                            self.rt.require_trap(self.mw);
                            None
                        };
                    return Ok(super::numeric::emit_unsafe_div_rem(
                        &mut self.fw,
                        LlvmType::I32,
                        32,
                        true,
                        is_rem,
                        &evaled[0].repr,
                        &evaled[1].repr,
                        msg_ptr.as_deref(),
                    ));
                }
                if dicts.is_empty()
                    && args.len() == 1
                    && (target.0 == "Http.Router.param"
                        || target.0.starts_with("Http.Router.param$"))
                    && self
                        .cps_plan
                        .direct_host_services
                        .contains("Http.Router.RouteContext")
                {
                    return self.lower_http_route_param_direct(args[0], expr, live_after);
                }
                let has_arg_first = arg_first_flags.iter().any(|&f| f);
                if !has_arg_first
                    && dicts.is_empty()
                    && let Some(fast) =
                        self.try_lower_string_direct_call(target, &args, &sig, live_after)?
                {
                    return Ok(fast);
                }
                if !has_arg_first
                    && matches!(head.kind, SpecExprKind::CallDirect { .. })
                    && let Some(fast) = self.try_lower_owned_slice_direct_call(
                        target, dicts, &args, expr, &sig, live_after,
                    )?
                {
                    return Ok(fast);
                }
                if !has_arg_first
                    && let Some(fast) = self.try_lower_list_or_bigint_direct_call(
                        target, dicts, &args, expr, &sig, live_after,
                    )?
                {
                    return Ok(fast);
                }
                if dicts.is_empty()
                    && let Some(fast) =
                        self.try_lower_fln_direct_call(target, &args, expr, &sig, live_after)?
                {
                    return Ok(fast);
                }
                let mut dict_live = live_after.clone();
                for a in &args {
                    collect_used_locals(a, &self.direct_closures, &mut dict_live);
                }
                let mut dict_vals = Vec::with_capacity(dicts.len());
                for d in dicts {
                    dict_vals.push(self.lower_spec_dict(d, &dict_live, expr.span)?);
                }
                let val_param_count = sig.params.len().saturating_sub(dict_vals.len());
                if args.len() > val_param_count {
                    if sig.ret != LlvmType::Ptr {
                        return Err(CodegenError::at(
                            expr.span,
                            format!(
                                "arity mismatch calling `{target}`: expected {}, got {}",
                                val_param_count,
                                args.len()
                            ),
                        ));
                    }
                    let split = val_param_count;
                    let rest = &args[split..];
                    let rest_first = arg_first_flags.get(split).copied().unwrap_or(false);
                    let tmark = self.wasm_temps_mark();
                    let first_rest_val = if rest_first {
                        let mut pre_live = live_after.clone();
                        for a in &args[..split] {
                            collect_used_locals(a, &self.direct_closures, &mut pre_live);
                        }
                        for a in &rest[1..] {
                            collect_used_locals(a, &self.direct_closures, &mut pre_live);
                        }
                        let v = self.lower_expr_live(rest[0], &pre_live)?;
                        self.wasm_push_temp(&v);
                        Some(v)
                    } else {
                        None
                    };
                    let mut first_live = live_after.clone();
                    for a in &rest[usize::from(rest_first)..] {
                        collect_used_locals(a, &self.direct_closures, &mut first_live);
                    }
                    let mode = if matches!(head.kind, SpecExprKind::CallFallback { .. }) {
                        ArgAdapt::BoxBoundary
                    } else {
                        ArgAdapt::Coerce
                    };
                    let mut head_args = self.eval_args_with_mode(
                        &args[..split],
                        &sig.params[dict_vals.len()..dict_vals.len() + split],
                        &arg_first_flags[..split],
                        &first_live,
                        mode,
                    )?;
                    if matches!(head.kind, SpecExprKind::CallDirect { .. }) {
                        self.adapt_direct_call_closure_args(target, &args[..split], &mut head_args);
                    }
                    let mut all_head = dict_vals;
                    all_head.extend(head_args);
                    let head_str = format_call_args(&all_head);
                    let cl_reg = self.fw.fresh_reg("callcl");
                    self.fw.emit(&format!(
                        "{cl_reg} = call ptr @{}({head_str})",
                        sig.llvm_name
                    ));
                    let head_may_fail = self.fn_may_fail(target);
                    self.emit_wasm_err_check(head_may_fail);
                    let cl_val = LlvmVal::new(LlvmType::Ptr, cl_reg);
                    self.wasm_push_temp(&cl_val);
                    let mut rest_vals = Vec::with_capacity(rest.len());
                    if let Some(v0) = first_rest_val {
                        rest_vals.push(v0);
                    }
                    let rem_rest = &rest[usize::from(rest_first)..];
                    let mut rest_live = vec![BTreeSet::new(); rem_rest.len()];
                    let mut acc = live_after.clone();
                    for i in (0..rem_rest.len()).rev() {
                        rest_live[i].clone_from(&acc);
                        collect_used_locals(rem_rest[i], &self.direct_closures, &mut acc);
                    }
                    for (a, lv) in rem_rest.iter().zip(&rest_live) {
                        let v = self.lower_expr_live(a, lv)?;
                        self.wasm_push_temp(&v);
                        rest_vals.push(v);
                    }
                    self.wasm_truncate_temps(tmark);
                    let expr_ret_ty = match &expr.rep {
                        ValueRep::Unboxed(t) => {
                            llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                        }
                        ValueRep::Boxed => LlvmType::Ptr,
                    };
                    let call_ret_ty = if matches!(head.kind, SpecExprKind::CallDirect { .. }) {
                        if let Some(ht) = head.ty.as_ref().or_else(|| {
                            self.specialized
                                .definitions
                                .get(target)
                                .and_then(|d| d.ty.as_ref())
                        }) {
                            let (_, rref) = super::types::split_fun_type(ht, args.len());
                            self.catalog.resolve_type(self.program, &rref)
                        } else if let Some(et) = expr.ty.as_ref() {
                            self.catalog.resolve_type(self.program, et)
                        } else {
                            expr_ret_ty
                        }
                    } else {
                        expr_ret_ty
                    };
                    let raw_out = lower_closure_call(self, &cl_val, &rest_vals, call_ret_ty);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cl_val);
                    self.emit_wasm_err_check(true);
                    return Ok(self.coerce(raw_out, expr_ret_ty));
                }
                let is_fallback_call = matches!(head.kind, SpecExprKind::CallFallback { .. });
                let mode = if is_fallback_call {
                    ArgAdapt::BoxBoundary
                } else {
                    ArgAdapt::Coerce
                };
                let mut evaled = self.eval_args_with_mode(
                    &args,
                    &sig.params[dict_vals.len()..dict_vals.len() + args.len()],
                    &arg_first_flags,
                    live_after,
                    mode,
                )?;
                if matches!(head.kind, SpecExprKind::CallDirect { .. }) {
                    self.adapt_direct_call_closure_args(target, &args, &mut evaled);
                }
                let mut all_args = dict_vals;
                all_args.extend(evaled);
                if all_args.len() < sig.params.len() {
                    let pap_ty = (matches!(head.kind, SpecExprKind::CallDirect { .. })
                        && matches!(expr.rep, ValueRep::Unboxed(_)))
                    .then_some(expr.ty.as_ref())
                    .flatten();
                    return Ok(emit_partial_application(self, &sig, &all_args, pap_ty));
                }
                let args_str = format_call_args(&all_args);
                let res = self.fw.fresh_reg("call");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    sig.ret.ir_name(),
                    sig.llvm_name
                ));
                let callee_may_fail = self.fn_may_fail(target);
                self.emit_wasm_err_check(callee_may_fail);
                let out = LlvmVal::new(sig.ret, res);
                if is_fallback_call
                    && !self.is_fallback_abi()
                    && sig.ret == LlvmType::Ptr
                    && let Some(ety) = expr.ty.as_ref()
                    && self.catalog.resolve_type(self.program, ety) == LlvmType::Ptr
                {
                    return Ok(self.emit_unbox_ptr_container(out, ety));
                }
                Ok(out)
            }
            SpecExprKind::MethodCall { dict, name } => {
                self.lower_method_call_app(dict, name, &args, expr, live_after)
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
                super::cps_handle::lower_resume_call(self, &handle, &arg_val)
            }
            // Non-escaping scalar-replaced local closure (`#2534`): direct register call!
            SpecExprKind::Local(name)
                if self
                    .direct_closures
                    .get(name)
                    .is_some_and(|dc| dc.param_tys.len() == args.len()) =>
            {
                let dc = self.direct_closures[name].clone();
                self.emit_direct_closure_call(&dc, &args, "sroa", expr.span, live_after)
            }
            // Immediately invoked lambda `(\x -> body)(arg)`: zero heap allocation!
            SpecExprKind::Lambda { params, body } if params.len() == args.len() => {
                let dc = lower_direct_lambda(self, params, body, head)?;
                self.emit_direct_closure_call(&dc, &args, "immcl", expr.span, live_after)
            }
            SpecExprKind::Construct { ctor, dicts, .. } => {
                self.lower_ctor_apply(ctor, dicts, &args, expr, live_after)
            }
            SpecExprKind::Perform {
                effect,
                op,
                stages: op_stages,
                dicts,
            } => {
                let key = (effect.clone(), op.clone());
                let Some(inline_arm) = self.inline_handlers.get(&key).map(Rc::clone) else {
                    if let Some(val) =
                        self.try_lower_direct_host_perform(effect, op, &args, expr, live_after)?
                    {
                        return Ok(val);
                    }
                    if self.cps_plan.is_dyn_effect(effect) {
                        return super::dyn_perform::lower_dyn_perform(
                            self, effect, op, op_stages, dicts, &args, expr, live_after,
                        );
                    }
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
            SpecExprKind::CallForeign {
                module,
                name,
                dicts,
                ..
            } => self.lower_foreign_call(
                module,
                name,
                dicts,
                &args,
                &arg_first_flags,
                expr,
                live_after,
            ),
            _ => {
                let _ = &stages;
                super::closure_curry::lower_indirect_apply(
                    self,
                    head,
                    &args,
                    &arg_first_flags,
                    expr,
                    live_after,
                )
            }
        }
    }
}
