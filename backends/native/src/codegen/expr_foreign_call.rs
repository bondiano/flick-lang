//! Checked built-in foreign binding lowering for `FnLower`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind, SpecPat, ValueRep};

use super::CodegenError;
use super::expr::{FnLower, strip_noop_lift};
use super::numeric::{LlvmVal, emit_shift, emit_unsafe_div_rem};
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        clippy::too_many_arguments,
        reason = "dispatches built-in foreign intrinsics with borrow-aware lowering and class dicts"
    )]
    pub(super) fn lower_foreign_call(
        &mut self,
        module: &str,
        name: &str,
        dicts: &[SpecDict],
        args: &[&SpecExpr],
        arg_first_flags: &[bool],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let has_arg_first = args.len() > 1 && arg_first_flags.iter().any(|&f| f);
        if !has_arg_first
            && let Some(val) =
                self.try_lower_dense_foreign_call(module, name, args, whole, live_after)?
        {
            return Ok(val);
        }
        let span = whole.span;
        let binding = self.lookup_foreign_binding(module, name);
        if self.rt.profile.kind == super::target::TargetKind::Wasm32
            && let Some(("flick:rt", member)) =
                binding.as_ref().map(|(m, n)| (m.as_str(), n.as_str()))
            && (member.starts_with("arena")
                || member.starts_with("bufferPool")
                || member == "staticArea")
        {
            return Err(CodegenError::at(
                span,
                format!(
                    "direct Wasm does not support arenas or buffer pools: `{module}.{name}` needs the vm, js or go target"
                ),
            ));
        }
        let is_kernel = module == "$transient"
            || binding.as_ref().is_some_and(|(m, _)| {
                matches!(
                    m.as_str(),
                    "flick:rt"
                        | "flick:String"
                        | "flick:Stream"
                        | "flick:Channel"
                        | "flick:Scope"
                        | "flick:ScopedRef"
                        | "flick:Resource"
                        | "flick:Duration"
                        | "flick:Clock"
                        | "flick:Exit"
                        | "flick:Cause"
                        | "flick:Random"
                        | "flick:Record"
                        | "flick:Struct"
                        | "flick:Effect"
                        | "flick:Queue"
                        | "flick:Fiber"
                        | "flick:Deferred"
                        | "flick:Layer"
                        | "flick:Result"
                        | "flick:Schedule"
                        | "flick:JsonPointer"
                        | "flick:JsonPatch"
                        | "flick:Arbitrary"
                        | "flick:Schema"
                        | "flick:http/HttpRouter"
                        | "flick:http/HttpServer"
                        | "flick:http/HttpServerResponse"
                        | "flick:http/Etag"
                        | "flick:http/HttpPlatform"
                )
            });
        // Kernel intrinsics are lowered directly to typed LLVM operations and
        // never need generic heap-boxed arguments or boxed-callback wrappers
        // added by polymorphic foreign calls.
        let unboxed_args: Vec<&SpecExpr> = args
            .iter()
            .map(|&a| if is_kernel { unwrap_kernel_arg(a) } else { a })
            .collect();
        let args = unboxed_args.as_slice();

        // Fused `Stream.range` / `Stream.from_queue` fold pipelines work for both
        // direct calls and `|>` pipelines (`arg_first_flags[2] == true`), honoring
        // source evaluation order (`stream_first`).
        if let Some((fmod, fname)) = binding.as_ref()
            && fmod == "flick:Stream"
            && matches!(fname.as_str(), "flickRunFold" | "flickRunFoldEffect")
            && args.len() == 3
            && !arg_first_flags.first().copied().unwrap_or(false)
            && !arg_first_flags.get(1).copied().unwrap_or(false)
        {
            let stream_first = arg_first_flags.get(2).copied().unwrap_or(false);
            if let Some(val) = self.try_lower_fused_stream_fold(
                args[0],
                args[1],
                args[2],
                stream_first,
                whole,
                live_after,
            )? {
                return Ok(val);
            }
        }

        // Strictly borrowing read-only kernels avoid retain+release pairs on live
        // locals inside tight fused loops (`#2561`).
        if !has_arg_first
            && let Some((fmod, fname)) = binding.as_ref()
            && let Some(val) =
                self.try_lower_borrowed_kernel_foreign(fmod, fname, args, whole, live_after)?
        {
            return Ok(val);
        }

        // Over-applied kernel foreign (e.g. `Ref.get fn_ref ()` where `Ref.get` has arity 1):
        // evaluate the saturated foreign call returning a closure, then apply extra args.
        if is_kernel
            && let Some(arity) = self.declared_foreign_arity(module, name)
            && arity > 0
            && args.len() > arity
        {
            let mut extra_live = live_after.clone();
            for &ea in &args[arity..] {
                collect_used_locals(ea, &self.direct_closures, &mut extra_live);
            }
            let base_whole = SpecExpr {
                kind: whole.kind.clone(),
                span: whole.span,
                ty: None,
                rep: ValueRep::Boxed,
            };
            let fn_val = self.lower_foreign_call(
                module,
                name,
                dicts,
                &args[..arity],
                &arg_first_flags[..arity.min(arg_first_flags.len())],
                &base_whole,
                &extra_live,
            )?;
            let mut extra_vals = Vec::with_capacity(args.len() - arity);
            for (idx, &ea) in args[arity..].iter().enumerate() {
                let mut rest_live = live_after.clone();
                for &rem in &args[arity + idx + 1..] {
                    collect_used_locals(rem, &self.direct_closures, &mut rest_live);
                }
                extra_vals.push(self.lower_expr_live(ea, &rest_live)?);
            }
            let ret_ty = super::types::llvm_type_of_rep_unboxed(
                self.program,
                self.catalog,
                &whole.rep,
                whole.ty.as_ref(),
            );
            let res = super::closure::lower_closure_call(self, &fn_val, &extra_vals, ret_ty);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fn_val);
            return Ok(res);
        }

        // Partial / first-class application of a kernel foreign returns an eta-expanded closure.
        if is_kernel
            && let Some(val) =
                self.try_lower_partial_kernel_foreign(module, name, args, whole, live_after)?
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

        let order = arg_eval_order(args.len(), arg_first_flags);
        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for &i in order.iter().rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let tmark = self.wasm_temps_mark();
        let mut slots: Vec<Option<LlvmVal>> = vec![None; args.len()];
        for &i in &order {
            let v = self.lower_expr_live(args[i], &arg_live[i])?;
            self.wasm_push_temp(&v);
            slots[i] = Some(v);
        }
        self.wasm_truncate_temps(tmark);
        let evaled: Vec<LlvmVal> = slots
            .into_iter()
            .map(|o| o.unwrap_or_else(LlvmVal::unit))
            .collect();
        match (module, name) {
            ("Int" | "Int32", "shift_left") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::I32);
                let b = self.coerce(evaled[1].clone(), LlvmType::I32);
                Ok(emit_shift(
                    &mut self.fw,
                    LlvmType::I32,
                    "shl",
                    &a.repr,
                    &b.repr,
                ))
            }
            ("Int" | "Int32", "shift_right") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::I32);
                let b = self.coerce(evaled[1].clone(), LlvmType::I32);
                Ok(emit_shift(
                    &mut self.fw,
                    LlvmType::I32,
                    "ashr",
                    &a.repr,
                    &b.repr,
                ))
            }
            ("Int" | "Int32", "shift_right_unsigned") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::I32);
                let b = self.coerce(evaled[1].clone(), LlvmType::I32);
                Ok(emit_shift(
                    &mut self.fw,
                    LlvmType::I32,
                    "lshr",
                    &a.repr,
                    &b.repr,
                ))
            }
            ("Int" | "Int32", "unsafe_div" | "unsafe_rem") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::I32);
                let b = self.coerce(evaled[1].clone(), LlvmType::I32);
                let is_rem = name == "unsafe_rem";
                let msg_ptr = if self.rt.profile.supports_posix_host {
                    self.rt.require_posix(self.mw);
                    let kind = if is_rem { "unsafe_rem" } else { "unsafe_div" };
                    let loc = self
                        .mw
                        .format_span_location(span)
                        .map_or_else(String::new, |l| format!("\n  at {l}"));
                    Some(
                        self.intern_cstr(&format!("RangeError: Int.{kind}: division by zero{loc}")),
                    )
                } else {
                    self.rt.require_trap(self.mw);
                    None
                };
                Ok(emit_unsafe_div_rem(
                    &mut self.fw,
                    LlvmType::I32,
                    32,
                    true,
                    is_rem,
                    &a.repr,
                    &b.repr,
                    msg_ptr.as_deref(),
                ))
            }
            ("Int" | "Int32", "to_string") if evaled.len() == 1 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::I32);
                let ext = self.fw.fresh_reg("sext");
                self.fw.emit(&format!("{ext} = sext i32 {} to i64", a.repr));
                if let Some((arena_reg, _)) = self.active_arena_for(whole) {
                    return Ok(self.rt.emit_arena_utf16_from_i64(
                        self.mw,
                        &mut self.fw,
                        &arena_reg,
                        &ext,
                    ));
                }
                self.rt.require_utf16(self.mw);
                let out = self.fw.fresh_reg("itos");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_utf16_from_i64(i64 {ext})"
                ));
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("Int" | "Int32", "to_float") if evaled.len() == 1 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::I32);
                let out = self.fw.fresh_reg("itof");
                self.fw
                    .emit(&format!("{out} = sitofp i32 {} to double", a.repr));
                Ok(LlvmVal::new(LlvmType::F64, out))
            }
            _ => {
                if let Some((fmod, fname)) = binding.as_ref()
                    && let Some(val) = self.try_lower_test_foreign(
                        fmod, fname, dicts, &evaled, args, whole, live_after,
                    )?
                {
                    return Ok(val);
                }
                if let Some((fmod, fname)) = binding.as_ref()
                    && let Some(val) = self.try_lower_record_row_foreign(
                        fmod, fname, dicts, &evaled, args, whole, live_after,
                    )?
                {
                    return Ok(val);
                }
                if let Some(val) =
                    self.try_lower_kernel_foreign(module, name, &evaled, args, whole)?
                {
                    return Ok(val);
                }
                self.lower_wit_foreign_call(module, name, &evaled, span)
            }
        }
    }

    fn declared_foreign_arity(&self, module: &str, name: &str) -> Option<usize> {
        self.catalog.index.declared_foreign_arity(module, name)
    }

    pub(super) fn eval_args(
        &mut self,
        args: &[&SpecExpr],
        params: &[(String, LlvmType)],
        live_after: &BTreeSet<String>,
    ) -> Result<Vec<LlvmVal>, CodegenError> {
        self.eval_args_ordered(args, params, &[], live_after)
    }

    pub(super) fn eval_args_ordered(
        &mut self,
        args: &[&SpecExpr],
        params: &[(String, LlvmType)],
        arg_first_flags: &[bool],
        live_after: &BTreeSet<String>,
    ) -> Result<Vec<LlvmVal>, CodegenError> {
        self.eval_args_with_mode(args, params, arg_first_flags, live_after, ArgAdapt::Coerce)
    }

    pub(super) fn eval_args_with_mode(
        &mut self,
        args: &[&SpecExpr],
        params: &[(String, LlvmType)],
        arg_first_flags: &[bool],
        live_after: &BTreeSet<String>,
        mode: ArgAdapt,
    ) -> Result<Vec<LlvmVal>, CodegenError> {
        let order = arg_eval_order(args.len(), arg_first_flags);
        let skip_live = self.owned.is_empty() && live_after.is_empty();
        let live_after_arg = if skip_live {
            Vec::new()
        } else {
            let mut v = vec![BTreeSet::new(); args.len()];
            let mut acc = live_after.clone();
            for &idx in order.iter().rev() {
                v[idx].clone_from(&acc);
                collect_used_locals(args[idx], &self.direct_closures, &mut acc);
            }
            v
        };
        let tmark = self.wasm_temps_mark();
        let mut slots: Vec<Option<LlvmVal>> = vec![None; args.len()];
        for &idx in &order {
            let lv = if skip_live {
                live_after
            } else {
                &live_after_arg[idx]
            };
            let v = self.lower_expr_live(args[idx], lv)?;
            let c = if matches!(mode, ArgAdapt::BoxBoundary)
                && params[idx].1 == LlvmType::Ptr
                && !matches!(strip_noop_lift(args[idx]).kind, SpecExprKind::Box { .. })
            {
                if v.ty == LlvmType::Ptr {
                    self.emit_box_ptr_record_or_tuple(v, args[idx].ty.as_ref())
                } else {
                    self.emit_box_large_agg_if_needed(v, args[idx].ty.as_ref())
                }
            } else {
                self.coerce(v, params[idx].1)
            };
            self.wasm_push_temp(&c);
            slots[idx] = Some(c);
        }
        self.wasm_truncate_temps(tmark);
        Ok(slots
            .into_iter()
            .map(|o| o.unwrap_or_else(LlvmVal::unit))
            .collect())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArgAdapt {
    Coerce,
    BoxBoundary,
}

pub(super) fn arg_eval_order(len: usize, arg_first_flags: &[bool]) -> Vec<usize> {
    fn go(n: usize, flags: &[bool], out: &mut Vec<usize>) {
        if n == 0 {
            return;
        }
        if flags.get(n - 1).copied().unwrap_or(false) {
            out.push(n - 1);
            go(n - 1, flags, out);
        } else {
            go(n - 1, flags, out);
            out.push(n - 1);
        }
    }
    let mut out = Vec::with_capacity(len);
    go(len, arg_first_flags, &mut out);
    out
}

/// Strips outer `Box` coercions and synthetic `adapt_lambda_for_boxed_abi`
/// (`$box_arg_cb_*` / `$box_arg_*`) wrappers around kernel callback arguments.
pub(super) fn unwrap_kernel_arg(mut expr: &SpecExpr) -> &SpecExpr {
    loop {
        match &expr.kind {
            SpecExprKind::Box { expr: inner, .. } => {
                expr = inner.as_ref();
            }
            SpecExprKind::Lambda { params, body }
                if !params.is_empty()
                    && params.iter().all(|p| match &p.pat {
                        SpecPat::Bind(n) => n.starts_with("$box_arg_"),
                        _ => false,
                    }) =>
            {
                let mut cur = body.as_ref();
                while let SpecExprKind::Box { expr: inner, .. } = &cur.kind {
                    cur = inner.as_ref();
                }
                let mut app_args = Vec::new();
                while let SpecExprKind::App { func, arg, .. } = &cur.kind {
                    app_args.push(arg.as_ref());
                    cur = func.as_ref();
                }
                app_args.reverse();
                let matches_params = app_args.len() == params.len()
                    && params.iter().zip(&app_args).all(|(p, a)| {
                        let SpecPat::Bind(pname) = &p.pat else {
                            return false;
                        };
                        let mut a_cur = *a;
                        loop {
                            match &a_cur.kind {
                                SpecExprKind::Box { expr: inner, .. }
                                | SpecExprKind::Unbox { expr: inner, .. } => a_cur = inner.as_ref(),
                                SpecExprKind::Local(n) => break n == pname,
                                _ => break false,
                            }
                        }
                    });
                if matches_params {
                    expr = cur;
                } else {
                    return expr;
                }
            }
            _ => return expr,
        }
    }
}
