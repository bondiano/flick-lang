//! Checked built-in foreign binding lowering for `FnLower`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_shift, emit_unsafe_div_rem};
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::LlvmType;

impl FnLower<'_> {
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
                        | "flick:Scope"
                        | "flick:Exit"
                        | "flick:Effect"
                        | "flick:Queue"
                        | "flick:Fiber"
                        | "flick:Deferred"
                        | "flick:Layer"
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

        // Strictly borrowing read-only kernels avoid retain+release pairs on live
        // locals inside tight fused loops (`#2561`).
        if let Some((fmod, fname)) = binding.as_ref()
            && let Some(val) =
                self.try_lower_borrowed_kernel_foreign(fmod, fname, args, whole, live_after)?
        {
            return Ok(val);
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

        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for i in (0..args.len()).rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let tmark = self.wasm_temps_mark();
        let mut evaled = Vec::with_capacity(args.len());
        for (a, lv) in args.iter().zip(&arg_live) {
            let v = self.lower_expr_live(a, lv)?;
            self.wasm_push_temp(&v);
            evaled.push(v);
        }
        self.wasm_truncate_temps(tmark);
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
                let ext = self.fw.fresh_reg("sext");
                self.fw
                    .emit(&format!("{ext} = sext i32 {} to i64", evaled[0].repr));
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
                let out = self.fw.fresh_reg("itof");
                self.fw
                    .emit(&format!("{out} = sitofp i32 {} to double", evaled[0].repr));
                Ok(LlvmVal::new(LlvmType::F64, out))
            }
            _ => {
                if let Some(val) =
                    self.try_lower_kernel_foreign(module, name, &evaled, args, whole)?
                {
                    return Ok(val);
                }
                self.lower_wit_foreign_call(module, name, &evaled, span)
            }
        }
    }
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
