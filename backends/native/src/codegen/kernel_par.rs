//! Native POSIX `Task`/`Await`, owner evidence, and typed-error `try` lowering (`#2540`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecHandler, ValueRep};
use flick_ir::Span;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::{FnLower, TailContext};
use super::expr_util::collect_free_locals;
use super::handle_fast::resolve_handler_ret_ty;
use super::ir_writer::SourceMapEntry;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_ref_unboxed, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    pub(super) fn ensure_posix_par(&mut self, span: Span) -> Result<(), CodegenError> {
        if !self.rt.profile.supports_posix_host {
            return Err(CodegenError::at(
                span,
                format!(
                    "POSIX parallel streams are unsupported on `{}`",
                    self.rt.profile.triple
                ),
            ));
        }
        self.rt.require_par_stream(self.mw);
        Ok(())
    }

    pub(super) fn lower_task_expr(
        &mut self,
        body: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut free = BTreeSet::new();
        collect_free_locals(body, &BTreeSet::new(), &self.locals, &mut free);
        let capture_names: Vec<String> = free.into_iter().collect();
        let mut captures = Vec::with_capacity(capture_names.len());
        for (idx, name) in capture_names.iter().enumerate() {
            let mut cap_live = live_after.clone();
            cap_live.extend(capture_names[idx + 1..].iter().cloned());
            let val = self.use_local_owned(name, &cap_live, whole.span)?;
            captures.push((name.clone(), val));
        }
        // Every `Eff` closure uses one uniform ABI `ptr(ptr %cl.env)` returning
        // a uniformly boxed value so polymorphic and specialized combinators
        // (`Resource.acquire_release`, `Effect.ensuring`, `Lazy.make`, etc.)
        // can invoke any `Eff` thunk without return-type mismatches.
        let id = self.mw.source_map.len();
        let fn_name = format!("__flick_task_{id}");
        self.mw.source_map.push(SourceMapEntry {
            symbol: fn_name.clone(),
            file: "<task>".into(),
            line: 0,
            column: 0,
        });
        let mut env_field_types = Vec::with_capacity(1 + captures.len());
        env_field_types.push(LlvmType::Ptr);
        env_field_types.extend(captures.iter().map(|(_, v)| v.ty));
        let mut body_used = BTreeSet::new();
        collect_used_locals(body, &BTreeMap::new(), &mut body_used);
        {
            let mut sub = FnLower::new(
                self.program,
                self.specialized,
                self.sigs,
                self.tail_plan,
                self.registry,
                self.cps_plan,
                self.catalog,
                self.mw,
                self.rt,
                TailContext::None,
            );
            sub.fn_ret_ty = LlvmType::Ptr;
            sub.wasm_fail_plan = self.wasm_fail_plan;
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
                if let Some(&bty) = self.boxed_vars.get(cap_name) {
                    sub.boxed_vars.insert(cap_name.clone(), bty);
                }
            }
            sub.lower_tail(body, LlvmType::Ptr)?;
            sub.mw.push_function(&format!(
                "define internal ptr @{fn_name}(ptr %cl.env) {{\n{}}}",
                sub.fw
            ));
        }
        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
        let cap_vals: Vec<LlvmVal> = captures.into_iter().map(|(_, v)| v).collect();
        Ok(self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &cap_vals,
        ))
    }

    /// Lowers `SpecExprKind::Await(inner)` by invoking the 0-arg thunk and releasing it.
    pub(super) fn lower_await_expr(
        &mut self,
        inner: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let thunk = self.lower_expr_live(inner, live_after)?;
        let ret_ty = match &whole.rep {
            ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
            ValueRep::Boxed => LlvmType::Ptr,
        };
        let raw = lower_closure_call(self, &thunk, &[], LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &thunk);
        self.emit_wasm_err_check(true);
        Ok(self.coerce(raw, ret_ty))
    }

    pub(super) fn lower_read_owner_evidence(&mut self) -> LlvmVal {
        self.require_scope_runtime();
        let reg = self.fw.fresh_reg("scope.cur");
        self.fw
            .emit(&format!("{reg} = call ptr @flick_par_scope_current()"));
        LlvmVal::new(LlvmType::Ptr, reg)
    }

    /// Lowers `inner` with `owner` as the current scope and puts the previous
    /// one back; `emit_wasm_err_unwind` does so for an error on wasm32.
    fn lower_in_scope(
        &mut self,
        owner: &LlvmVal,
        inner: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        self.require_scope_runtime();
        let prev = self.fw.fresh_reg("scope.prev");
        self.fw.emit(&format!(
            "{prev} = call ptr @flick_par_scope_swap(ptr {})",
            owner.repr
        ));
        self.wasm_scope_swaps.push(prev.clone());
        let out = self.lower_expr_live(inner, live_after)?;
        self.wasm_scope_swaps.pop();
        if !self.fw.terminated {
            self.fw
                .emit(&format!("call ptr @flick_par_scope_swap(ptr {prev})"));
        }
        Ok(out)
    }

    pub(super) fn lower_with_owner_evidence(
        &mut self,
        owner_expr: &SpecExpr,
        inner: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut owner_live = live_after.clone();
        collect_used_locals(inner, &self.direct_closures, &mut owner_live);
        let owner = self.lower_expr_live(owner_expr, &owner_live)?;
        let out = self.lower_in_scope(&owner, inner, live_after)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &owner);
        }
        Ok(out)
    }

    pub(super) fn lower_within_owner(
        &mut self,
        owner_name: &str,
        inner: &SpecExpr,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let owner = self.locals.get(owner_name).cloned().ok_or_else(|| {
            CodegenError::at(span, format!("unresolved owner evidence `{owner_name}`"))
        })?;
        self.lower_in_scope(&owner, inner, live_after)
    }

    /// Lowers error-only `try body with | ErrPat -> ...` using thread-local `flick_err_try_call`.
    #[expect(
        clippy::too_many_lines,
        reason = "emits setjmp body helper, catches typed error, and dispatches pattern arms"
    )]
    pub(super) fn lower_error_handle(
        &mut self,
        handler: &SpecHandler,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if !self.rt.profile.supports_posix_host {
            return self.lower_wasm_error_handle(handler, whole, live_after);
        }
        self.ensure_posix_par(whole.span)?;
        let body_ty = llvm_type_of_rep_unboxed(
            self.program,
            self.catalog,
            &handler.body.rep,
            handler.body.ty.as_ref(),
        );
        let ret_ty = resolve_handler_ret_ty(self, handler, whole, body_ty);

        let mut free = BTreeSet::new();
        collect_free_locals(&handler.body, &BTreeSet::new(), &self.locals, &mut free);
        let mut used_vars = BTreeSet::new();
        super::cps_pack::collect_used_vars(&handler.body, &mut used_vars);
        super::dyn_handle::add_direct_closure_caps(self, &handler.body, &mut free, &mut used_vars);
        let caps = super::cps_handle_util::resolve_capture_slots(self, &free, &used_vars);
        let mut ctx_ty = String::from("{ ptr");
        for (_, ty, is_var) in &caps {
            let _ = write!(
                ctx_ty,
                ", {}",
                if *is_var { "ptr".into() } else { ty.ir_name() }
            );
        }
        ctx_ty.push_str(" }");

        let id = self.mw.source_map.len();
        let helper = format!("__flick_try_{id}");
        self.mw.source_map.push(SourceMapEntry {
            symbol: helper.clone(),
            file: "<try>".into(),
            line: 0,
            column: 0,
        });
        {
            let mut body_used = BTreeSet::new();
            collect_used_locals(&handler.body, &self.direct_closures, &mut body_used);
            let parent_boxed = self.boxed_vars.clone();
            let parent_direct = self.direct_closures.clone();
            let parent_prefix = self.loop_scope_prefix.clone();
            let mut sub = FnLower::new(
                self.program,
                self.specialized,
                self.sigs,
                self.tail_plan,
                self.registry,
                self.cps_plan,
                self.catalog,
                self.mw,
                self.rt,
                TailContext::None,
            );
            sub.fn_ret_ty = ret_ty;
            sub.loop_scope_prefix = parent_prefix;
            sub.wasm_fail_plan = self.wasm_fail_plan;
            sub.direct_closures = parent_direct;
            sub.fw.start_block("entry");
            super::dyn_handle_arms::load_caps_in_sub(
                &parent_boxed,
                &mut sub,
                "%ctx",
                &ctx_ty,
                &caps,
                1,
                &body_used,
            );
            let raw = sub.lower_expr(&handler.body)?;
            let coerced = sub.coerce(raw, body_ty);
            if !sub.fw.terminated {
                let outp = sub.fw.fresh_reg("tc.outp");
                let out_slot = sub.fw.fresh_reg("tc.slot");
                sub.fw.emit(&format!(
                    "{outp} = getelementptr inbounds {ctx_ty}, ptr %ctx, i32 0, i32 0"
                ));
                sub.fw.emit(&format!("{out_slot} = load ptr, ptr {outp}"));
                sub.fw.emit(&format!(
                    "store {} {}, ptr {out_slot}",
                    body_ty.ir_name(),
                    coerced.repr
                ));
                sub.trim_owned(&BTreeSet::new());
                sub.fw.emit_term("ret void");
            }
            sub.mw.push_function(&format!(
                "define internal void @{helper}(ptr %ctx) {{\n{}}}",
                sub.fw
            ));
        }

        let ok_slot = self.fw.fresh_reg("try.okslot");
        let ctx_slot = self.fw.fresh_reg("try.ctx");
        let err_bits_slot = self.fw.fresh_reg("try.ebits");
        let err_ptr_slot = self.fw.fresh_reg("try.eptr");
        self.fw.emit_alloca(&ok_slot, &body_ty.ir_name());
        self.fw.emit_alloca(&ctx_slot, &ctx_ty);
        self.fw.emit_alloca(&err_bits_slot, "i64");
        self.fw.emit_alloca(&err_ptr_slot, "i32");

        let p0 = self.fw.fresh_reg("ctx.p0");
        self.fw.emit(&format!(
            "{p0} = getelementptr inbounds {ctx_ty}, ptr {ctx_slot}, i32 0, i32 0"
        ));
        self.fw.emit(&format!("store ptr {ok_slot}, ptr {p0}"));
        for (idx, (name, ty, is_var)) in caps.iter().enumerate() {
            let pi = self.fw.fresh_reg("ctx.pi");
            self.fw.emit(&format!(
                "{pi} = getelementptr inbounds {ctx_ty}, ptr {ctx_slot}, i32 0, i32 {}",
                idx + 1
            ));
            if *is_var {
                if let Some((slot, _)) = self.vars.get(name) {
                    self.fw.emit(&format!("store ptr {slot}, ptr {pi}"));
                }
            } else if let Some(val) = self.locals.get(name) {
                self.fw
                    .emit(&format!("store {} {}, ptr {pi}", ty.ir_name(), val.repr));
            }
        }

        let failed = self.fw.fresh_reg("try.failed");
        self.fw.emit(&format!(
            "{failed} = call i32 @flick_err_try_call(ptr @{helper}, ptr {ctx_slot}, ptr {err_bits_slot}, ptr {err_ptr_slot})"
        ));
        let is_err = self.fw.fresh_reg("try.iserr");
        self.fw.emit(&format!("{is_err} = icmp ne i32 {failed}, 0"));
        let lbl_ok = self.fw.fresh_label("try.ok");
        let lbl_err = self.fw.fresh_label("try.err");
        let lbl_join = self.fw.fresh_label("try.join");
        self.fw.emit_term(&format!(
            "br i1 {is_err}, label %{lbl_err}, label %{lbl_ok}"
        ));

        let saved_owned = self.owned.clone();
        let saved_locals = self.locals.clone();

        self.fw.start_block(&lbl_ok);
        let ok_raw = self.fw.fresh_reg("try.okval");
        self.fw.emit(&format!(
            "{ok_raw} = load {}, ptr {ok_slot}",
            body_ty.ir_name()
        ));
        let ok_val = if let Some(ret_clause) = &handler.ret {
            super::cps_handle_util::apply_return_clause(
                self,
                ret_clause,
                LlvmVal::new(body_ty, ok_raw),
                handler.body.ty.as_ref(),
                ret_ty,
                whole.span,
            )?
        } else {
            self.coerce(LlvmVal::new(body_ty, ok_raw), ret_ty)
        };
        self.trim_owned(live_after);
        let ok_end = self.fw.current_block.clone();
        let ok_live = !self.fw.terminated;
        if ok_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }
        let ok_post_owned = self.owned.clone();

        self.owned = saved_owned;
        self.locals = saved_locals;
        self.fw.start_block(&lbl_err);
        let eb = self.fw.fresh_reg("try.eb");
        let ep = self.fw.fresh_reg("try.ep");
        self.fw
            .emit(&format!("{eb} = load i64, ptr {err_bits_slot}"));
        self.fw
            .emit(&format!("{ep} = load i32, ptr {err_ptr_slot}"));
        // Typed-error `try ... with` must never swallow defects (2), interrupts (4),
        // effect handler aborts (8), arm failures (16), non-local loop exits (32),
        // or multi-reason causes (64).
        let uncatch = self.fw.fresh_reg("try.uncatch");
        let is_uncatch = self.fw.fresh_reg("try.isuncatch");
        let lbl_rethrow = self.fw.fresh_label("try.rethrow");
        let lbl_typed = self.fw.fresh_label("try.typed");
        self.fw.emit(&format!("{uncatch} = and i32 {ep}, 126"));
        self.fw
            .emit(&format!("{is_uncatch} = icmp ne i32 {uncatch}, 0"));
        self.fw.emit_term(&format!(
            "br i1 {is_uncatch}, label %{lbl_rethrow}, label %{lbl_typed}"
        ));
        self.fw.start_block(&lbl_rethrow);
        self.trim_owned(&BTreeSet::new());
        self.fw
            .emit(&format!("call void @flick_err_throw(i64 {eb}, i32 {ep})"));
        self.fw.emit_term("unreachable");

        self.fw.start_block(&lbl_typed);
        let eptr = self.fw.fresh_reg("try.eobj");
        self.fw.emit(&format!("{eptr} = inttoptr i64 {eb} to ptr"));
        let err_local = format!("$err_caught_{id}");
        let err_val = LlvmVal::new(LlvmType::Ptr, eptr);
        self.locals.insert(err_local.clone(), err_val.clone());
        self.owned.insert(err_local.clone(), err_val);
        let scrut = SpecExpr {
            kind: SpecExprKind::Local(err_local.clone()),
            span: whole.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        let err_res_raw =
            self.lower_match_impl(&scrut, &handler.errors, whole, live_after, Some((&eb, &ep)))?;
        self.locals.remove(&err_local);
        let err_val_out = self.coerce(err_res_raw, ret_ty);
        let err_live = !self.fw.terminated;
        if err_live {
            self.trim_owned(live_after);
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }
        let err_end = self.fw.current_block.clone();

        if !ok_live && !err_live {
            return Ok(LlvmVal::new(ret_ty, ret_ty.zero_lit()));
        }
        if ok_live {
            self.owned = ok_post_owned;
        }
        self.fw.start_block(&lbl_join);
        match (ok_live, err_live) {
            (true, true) => {
                let res = self.fw.fresh_reg("try.res");
                self.fw.emit(&format!(
                    "{res} = phi {} [ {}, %{ok_end} ], [ {}, %{err_end} ]",
                    ret_ty.ir_name(),
                    ok_val.repr,
                    err_val_out.repr
                ));
                Ok(LlvmVal::new(ret_ty, res))
            }
            (true, false) => Ok(ok_val),
            (false, true) => Ok(err_val_out),
            (false, false) => unreachable!(),
        }
    }
}
