//! Application (`App`), inline `Perform`, closure invocation, and checked
//! built-in foreign binding lowering.

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::Span;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::{FnLower, format_call_args};
use super::numeric::{LlvmVal, emit_shift, emit_unsafe_div_rem};
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, llvm_type_of_rep};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches saturated direct, constructor, inline perform, foreign, and closure calls"
    )]
    pub(super) fn lower_app(&mut self, expr: &SpecExpr) -> Result<LlvmVal, CodegenError> {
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
                let sig = self.sigs.get(target).ok_or_else(|| {
                    CodegenError::at(expr.span, format!("unknown function `{target}`"))
                })?;
                if args.len() != sig.params.len() {
                    return Err(CodegenError::at(
                        expr.span,
                        format!(
                            "arity mismatch calling `{target}`: expected {}, got {}",
                            sig.params.len(),
                            args.len()
                        ),
                    ));
                }
                let evaled = self.eval_args(&args, &sig.params)?;
                let args_str = format_call_args(&evaled);
                let res = self.fw.fresh_reg("call");
                self.fw.emit(&format!(
                    "{res} = call {} @{}({args_str})",
                    sig.ret.ir_name(),
                    sig.llvm_name
                ));
                Ok(LlvmVal::new(sig.ret, res))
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
                let mut vals = Vec::with_capacity(args.len());
                for (arg, fty) in args.iter().zip(&info.field_types) {
                    let v = self.lower_expr(arg)?;
                    vals.push(self.coerce(v, *fty));
                }
                Ok(self
                    .rt
                    .emit_heap_aggregate(self.mw, &mut self.fw, TAG_ADT, info.tag, &vals))
            }
            SpecExprKind::Perform { effect, op, .. } => {
                let key = (effect.clone(), op.clone());
                let Some(inline_arm) = self.inline_handlers.get(&key).cloned() else {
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
                // Evaluate the operation argument strictly once before substituting into arm body.
                let arg_val = self.lower_expr(args[0])?;
                let saved = self.locals.clone();
                self.bind_irrefutable_pat(
                    &inline_arm.param_pat,
                    arg_val,
                    args[0].ty.as_ref(),
                    expr.span,
                )?;
                let out = self.lower_expr(&inline_arm.body)?;
                self.locals = saved;
                Ok(out)
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                self.lower_foreign_call(module, name, &args, expr.span)
            }
            _ => {
                let mut evaled_args = Vec::with_capacity(args.len());
                let cl_val = if arg_first_flags.first().copied().unwrap_or(false) {
                    for a in &args {
                        evaled_args.push(self.lower_expr(a)?);
                    }
                    self.lower_expr(head)?
                } else {
                    let c = self.lower_expr(head)?;
                    for a in &args {
                        evaled_args.push(self.lower_expr(a)?);
                    }
                    c
                };
                let ret_ty = llvm_type_of_rep(self.program, &expr.rep, expr.ty.as_ref());
                Ok(lower_closure_call(self, &cl_val, &evaled_args, ret_ty))
            }
        }
    }

    fn lower_foreign_call(
        &mut self,
        module: &str,
        name: &str,
        args: &[&SpecExpr],
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let mut evaled = Vec::with_capacity(args.len());
        for a in args {
            evaled.push(self.lower_expr(a)?);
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
            ("String", "length") if evaled.len() == 1 => {
                Ok(self.rt.emit_utf16_len(self.mw, &mut self.fw, &evaled[0]))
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
            ("Host", "raw_stdout_line") | ("Console" | "IO", "println" | "print_line")
                if evaled.len() == 1 =>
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
                self.rt
                    .emit_posix_println_utf16(self.mw, &mut self.fw, &evaled[0]);
                Ok(LlvmVal::unit())
            }
            _ => Err(CodegenError::at(
                span,
                format!(
                    "unsupported foreign binding `{module}.{name}` on native target `{}`",
                    self.rt.profile.triple
                ),
            )),
        }
    }
}
