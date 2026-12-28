//! Application (`App`), non-escaping closure SROA calls, inline `Perform`,
//! escaping closure invocation, and checked built-in foreign binding lowering.

use std::collections::BTreeSet;
use std::rc::Rc;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};

use super::CodegenError;
use super::closure::{emit_partial_application, lower_closure_call, lower_direct_lambda};
use super::expr::{FnLower, format_call_args};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::{LlvmType, llvm_type_of_ref_unboxed, split_fun_type};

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
            | SpecExprKind::CallFallback { target, dicts }
                if dicts.is_empty() =>
            {
                let sig = self
                    .sigs
                    .get(target)
                    .ok_or_else(|| {
                        CodegenError::at(expr.span, format!("unknown function `{target}`"))
                    })?
                    .clone();
                if args.len() > sig.params.len() {
                    if sig.ret != LlvmType::Ptr {
                        return Err(CodegenError::at(
                            expr.span,
                            format!(
                                "arity mismatch calling `{target}`: expected {}, got {}",
                                sig.params.len(),
                                args.len()
                            ),
                        ));
                    }
                    let split = sig.params.len();
                    let mut first_live = live_after.clone();
                    for a in &args[split..] {
                        collect_used_locals(a, &self.direct_closures, &mut first_live);
                    }
                    let head_args = self.eval_args(&args[..split], &sig.params, &first_live)?;
                    let head_str = format_call_args(&head_args);
                    let cl_reg = self.fw.fresh_reg("callcl");
                    self.fw.emit(&format!(
                        "{cl_reg} = call ptr @{}({head_str})",
                        sig.llvm_name
                    ));
                    let head_may_fail = self.fn_may_fail(target);
                    self.emit_wasm_err_check(head_may_fail);
                    let cl_val = LlvmVal::new(LlvmType::Ptr, cl_reg);
                    let rest = &args[split..];
                    let mut rest_live = vec![BTreeSet::new(); rest.len()];
                    let mut acc = live_after.clone();
                    for i in (0..rest.len()).rev() {
                        rest_live[i].clone_from(&acc);
                        collect_used_locals(rest[i], &self.direct_closures, &mut acc);
                    }
                    let tmark = self.wasm_temps_mark();
                    self.wasm_push_temp(&cl_val);
                    let mut rest_vals = Vec::with_capacity(rest.len());
                    for (a, lv) in rest.iter().zip(&rest_live) {
                        let v = self.lower_expr_live(a, lv)?;
                        self.wasm_push_temp(&v);
                        rest_vals.push(v);
                    }
                    self.wasm_truncate_temps(tmark);
                    let ret_ty = match &expr.rep {
                        ValueRep::Unboxed(t) => {
                            llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                        }
                        ValueRep::Boxed => LlvmType::Ptr,
                    };
                    let out = lower_closure_call(self, &cl_val, &rest_vals, ret_ty);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cl_val);
                    self.emit_wasm_err_check(true);
                    return Ok(out);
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
                let callee_may_fail = self.fn_may_fail(target);
                self.emit_wasm_err_check(callee_may_fail);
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
                let mut arg_live = vec![BTreeSet::new(); args.len()];
                let mut acc = live_after.clone();
                for (cap_name, _) in &dc.captures {
                    acc.insert(cap_name.clone());
                }
                for i in (0..args.len()).rev() {
                    arg_live[i].clone_from(&acc);
                    collect_used_locals(args[i], &self.direct_closures, &mut acc);
                }
                let tmark = self.wasm_temps_mark();
                let mut evaled_args = Vec::with_capacity(args.len());
                for ((a, &pty), lv) in args.iter().zip(&dc.param_tys).zip(&arg_live) {
                    let v = self.lower_expr_live(a, lv)?;
                    let c = self.coerce(v, pty);
                    self.wasm_push_temp(&c);
                    evaled_args.push(c);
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
                self.wasm_truncate_temps(tmark);
                call_vals.extend(evaled_args);
                let args_str = format_call_args(&call_vals);
                let res = self.fw.fresh_reg("sroa");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                self.emit_wasm_err_check(dc.may_fail);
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
                let tmark = self.wasm_temps_mark();
                let mut evaled_args = Vec::with_capacity(args.len());
                for ((a, &pty), lv) in args.iter().zip(&dc.param_tys).zip(&arg_live) {
                    let v = self.lower_expr_live(a, lv)?;
                    let c = self.coerce(v, pty);
                    self.wasm_push_temp(&c);
                    evaled_args.push(c);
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
                self.wasm_truncate_temps(tmark);
                call_vals.extend(evaled_args);
                let args_str = format_call_args(&call_vals);
                let res = self.fw.fresh_reg("immcl");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    dc.ret_ty.ir_name(),
                    dc.llvm_name
                ));
                self.emit_wasm_err_check(dc.may_fail);
                Ok(LlvmVal::new(dc.ret_ty, res))
            }
            SpecExprKind::Construct { ctor, .. } => {
                self.lower_ctor_apply(ctor, &args, expr, live_after)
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
                let expected_ptys: Vec<LlvmType> =
                    if matches!(expr.rep, ValueRep::Boxed) && matches!(head.rep, ValueRep::Boxed) {
                        vec![LlvmType::Ptr; args.len()]
                    } else {
                        head.ty.as_ref().map_or_default(|t| {
                            let (ps, _) = split_fun_type(t, args.len());
                            ps.iter()
                                .map(|pt| self.catalog.resolve_type(self.program, pt))
                                .collect()
                        })
                    };
                let tmark = self.wasm_temps_mark();
                let mut evaled_args = Vec::with_capacity(args.len());
                let (cl_val, rel_cl) = if arg_first_flags.first().copied().unwrap_or(false) {
                    let mut arg_live = vec![BTreeSet::new(); args.len()];
                    let mut acc = live_after.clone();
                    collect_used_locals(head, &self.direct_closures, &mut acc);
                    for i in (0..args.len()).rev() {
                        arg_live[i].clone_from(&acc);
                        collect_used_locals(args[i], &self.direct_closures, &mut acc);
                    }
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
                        let v = self.lower_expr_live(raw_a, lv)?;
                        let c = match expected {
                            Some(t) => self.coerce(v, t),
                            None => v,
                        };
                        self.wasm_push_temp(&c);
                        evaled_args.push(c);
                    }
                    self.borrow_expr(head, live_after)?
                } else {
                    let mut head_live = live_after.clone();
                    for a in &args {
                        collect_used_locals(a, &self.direct_closures, &mut head_live);
                    }
                    let borrowed = self.borrow_expr(head, &head_live)?;
                    if borrowed.1 {
                        self.wasm_push_temp(&borrowed.0);
                    }
                    let mut arg_live = vec![BTreeSet::new(); args.len()];
                    let mut acc = live_after.clone();
                    for i in (0..args.len()).rev() {
                        arg_live[i].clone_from(&acc);
                        collect_used_locals(args[i], &self.direct_closures, &mut acc);
                    }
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
                        let v = self.lower_expr_live(raw_a, lv)?;
                        let c = match expected {
                            Some(t) => self.coerce(v, t),
                            None => v,
                        };
                        self.wasm_push_temp(&c);
                        evaled_args.push(c);
                    }
                    borrowed
                };
                self.wasm_truncate_temps(tmark);
                let ret_ty = match &expr.rep {
                    ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                    ValueRep::Boxed => LlvmType::Ptr,
                };
                let mut cur_cl = cl_val;
                let mut cur_rel = rel_cl;
                let mut start = 0;
                let out = loop {
                    let st = stages[start];
                    let mut end = start + 1;
                    while end < stages.len() && stages[end] == st {
                        end += 1;
                    }
                    let is_last = end == stages.len();
                    let call_ret = if is_last { ret_ty } else { LlvmType::Ptr };
                    let stage_tmark = self.wasm_temps_mark();
                    for remaining in &evaled_args[end..] {
                        self.wasm_push_temp(remaining);
                    }
                    let next =
                        lower_closure_call(self, &cur_cl, &evaled_args[start..end], call_ret);
                    if cur_rel {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cur_cl);
                    }
                    self.emit_wasm_err_check(true);
                    self.wasm_truncate_temps(stage_tmark);
                    if is_last {
                        break next;
                    }
                    cur_cl = next;
                    cur_rel = true;
                    start = end;
                };
                Ok(out)
            }
        }
    }
}
