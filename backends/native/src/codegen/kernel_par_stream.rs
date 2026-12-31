//! Native POSIX parallel stream, scope, exit, and `from_result` kernel foreigns (`#2540`).

use flick_backend_support::specialize::{SpecExpr, ValueRep};
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::pattern::aggregate_field_types;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, llvm_type_of_rep_unboxed, split_fun_type};
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag};

impl FnLower<'_> {
    /// Lowers POSIX parallel stream, scope, exit, and `from_result` kernel foreigns.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Exit, Scope, Effect, fromResult, and Stream foreign kernels"
    )]
    pub(super) fn try_lower_par_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match (fmod, fname) {
            ("flick:Exit", "flickIsSuccess") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                let out = self.fw.fresh_reg("ex.ok");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_exit_is_success(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Exit", "flickIsFailure") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                let ok = self.fw.fresh_reg("ex.ok");
                let neg = self.fw.fresh_reg("ex.fail");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {})",
                    evaled[0].repr
                ));
                self.fw.emit(&format!("{neg} = xor i1 {ok}, true"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, neg)))
            }
            ("flick:Exit", "flickHasInterrupts") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                let out = self.fw.fresh_reg("ex.int");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_exit_has_interrupts(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:rt", "awaitEff") | ("flick:Effect", "uninterruptible") if evaled.len() == 1 => {
                let thunk_ret_ty = match &whole.rep {
                    ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                    ValueRep::Boxed => LlvmType::Ptr,
                };
                let raw = lower_closure_call(self, &evaled[0], &[], LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                self.emit_wasm_err_check(true);
                Ok(Some(self.coerce(raw, thunk_ret_ty)))
            }
            ("flick:rt", "fromResult") if evaled.len() == 1 => {
                if self.rt.profile.supports_posix_host {
                    self.ensure_posix_par(whole.span)?;
                }
                Ok(Some(self.lower_from_result(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    ret_ty,
                )))
            }
            ("flick:rt", "scopeCurrent") if evaled.len() == 1 => {
                self.require_scope_runtime();
                let reg = self.fw.fresh_reg("scope.cur");
                self.fw
                    .emit(&format!("{reg} = call ptr @flick_par_scope_current()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, reg)))
            }
            ("flick:rt", "scopeRun") if evaled.len() == 1 => {
                self.require_scope_runtime();
                let (_, cb_ret) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, ret_ty);
                let tramp = self.emit_scope_body_tramp(cb_ret, ret_ty);
                let out_slot = self.fw.fresh_reg("sc.out");
                self.fw.emit_alloca(&out_slot, &ret_ty.ir_name());
                self.fw.emit(&format!(
                    "call void @flick_par_scope_run(ptr @{tramp}, ptr {}, ptr {out_slot})",
                    evaled[0].repr
                ));
                self.emit_wasm_err_check(true);
                let res = self.fw.fresh_reg("sc.val");
                self.fw.emit(&format!(
                    "{res} = load {}, ptr {out_slot}",
                    ret_ty.ir_name()
                ));
                Ok(Some(LlvmVal::new(ret_ty, res)))
            }
            ("flick:Scope", "flickAddClose") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                let (_, cb_ret) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I32);
                let tramp = self.emit_close_tramp(cb_ret);
                self.fw.emit(&format!(
                    "call void @flick_par_scope_add_close(ptr null, ptr @{tramp}, ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Stream", "range") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                let out = self.fw.fresh_reg("st.rng");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_range(i32 {}, i32 {})",
                    evaled[0].repr, evaled[1].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "filter" | "filterEffect") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                let elem_ty = self.resolve_stream_elem_ty(
                    raw_args[1].ty.as_ref(),
                    raw_args[0].ty.as_ref(),
                    0,
                );
                let tramp = self.emit_pred_tramp(elem_ty);
                let out = self.fw.fresh_reg("st.flt");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_filter(ptr {}, ptr @{tramp}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "flickMapEffectPar") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                let (conc, unord) = self.extract_par_options(&evaled[0], raw_args[0].ty.as_ref());
                let in_ty = self.resolve_stream_elem_ty(
                    raw_args[2].ty.as_ref(),
                    raw_args[1].ty.as_ref(),
                    0,
                );
                let out_ty =
                    self.resolve_stream_elem_ty(whole.ty.as_ref(), raw_args[1].ty.as_ref(), 1);
                let out_is_ptr = u32::from(matches!(out_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tramp = self.emit_map_tramp(in_ty, out_ty);
                let out = self.fw.fresh_reg("st.mpar");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_map_par(ptr {}, i32 {}, i32 {}, ptr @{tramp}, ptr {}, i32 {out_is_ptr})",
                    evaled[2].repr, conc.repr, unord.repr, evaled[1].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "flickRunFold" | "flickRunFoldEffect") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                let acc_ty = evaled[0].ty;
                let elem_ty = self.resolve_stream_elem_ty(
                    raw_args[2].ty.as_ref(),
                    raw_args[1].ty.as_ref(),
                    1,
                );
                let fold_tramp = self.emit_fold_tramp(acc_ty, elem_ty, raw_args[1]);
                let acc_drop = self.emit_acc_drop_tramp(acc_ty);
                let acc_slot = self.fw.fresh_reg("st.acc");
                self.fw.emit_alloca(&acc_slot, &acc_ty.ir_name());
                self.fw.emit(&format!(
                    "store {} {}, ptr {acc_slot}",
                    acc_ty.ir_name(),
                    evaled[0].repr
                ));
                self.fw.emit(&format!(
                    "call void @flick_par_stream_run_fold(ptr {}, ptr {acc_slot}, ptr {acc_drop}, ptr @{fold_tramp}, ptr {})",
                    evaled[2].repr, evaled[1].repr
                ));
                let res = self.fw.fresh_reg("st.fres");
                self.fw.emit(&format!(
                    "{res} = load {}, ptr {acc_slot}",
                    acc_ty.ir_name()
                ));
                Ok(Some(self.coerce(LlvmVal::new(acc_ty, res), ret_ty)))
            }
            _ => {
                if let Some(val) =
                    self.try_lower_par_stream_ops_foreign(fmod, fname, evaled, raw_args, whole)?
                {
                    return Ok(Some(val));
                }
                if let Some(val) =
                    self.try_lower_par_queue_foreign(fmod, fname, evaled, raw_args, whole)?
                {
                    return Ok(Some(val));
                }
                self.try_lower_effect_foreign(fmod, fname, evaled, raw_args, whole)
            }
        }
    }

    pub(super) fn lower_from_result(
        &mut self,
        res_val: &LlvmVal,
        res_ty_ref: Option<&TypeRef>,
        ret_ty: LlvmType,
    ) -> LlvmVal {
        let err_tag = self.registry.lookup("Prelude", "Err").map_or(0, |c| c.tag);
        let ok_tag = self.registry.lookup("Prelude", "Ok").map_or(1, |c| c.tag);
        let err_ty = match res_ty_ref.map(|t| &**t) {
            Some(IrType::Named { args, .. }) if !args.is_empty() => {
                self.catalog.resolve_type(self.program, &args[0])
            }
            _ => LlvmType::Ptr,
        };
        let is_err = if let LlvmType::Agg(agg_id) = res_val.ty {
            emit_test_unboxed_tag(self.catalog, &mut self.fw, res_val, agg_id, err_tag)
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut self.fw, res_val);
            let cmp = self.fw.fresh_reg("fr.iserr");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {}, {err_tag}", tag.repr));
            LlvmVal::new(LlvmType::I1, cmp)
        };
        let lbl_err = self.fw.fresh_label("fr.err");
        let lbl_ok = self.fw.fresh_label("fr.ok");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_err}, label %{lbl_ok}",
            is_err.repr
        ));

        self.fw.start_block(&lbl_err);
        let err_val = if let LlvmType::Agg(agg_id) = res_val.ty {
            let v =
                emit_extract_unboxed_field(self.catalog, &mut self.fw, res_val, agg_id, err_tag, 0);
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            v
        } else {
            let raw = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                res_val,
                &[LlvmType::Ptr],
                0,
            );
            if err_ty == LlvmType::Ptr {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                raw
            } else {
                super::unboxed::emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &raw,
                    err_ty,
                    false,
                )
            }
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, res_val);
        let (ebits, eptr) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &err_val);
        if self.rt.profile.supports_posix_host {
            self.fw.emit(&format!(
                "call void @flick_err_throw(i64 {ebits}, i32 {eptr})"
            ));
            self.fw.emit_term("unreachable");
        } else {
            self.emit_wasm_err_raise(&ebits, &eptr.to_string());
        }

        self.fw.start_block(&lbl_ok);
        let ok_val = if let LlvmType::Agg(agg_id) = res_val.ty {
            let v =
                emit_extract_unboxed_field(self.catalog, &mut self.fw, res_val, agg_id, ok_tag, 0);
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            v
        } else {
            let raw = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                res_val,
                &[LlvmType::Ptr],
                0,
            );
            if ret_ty == LlvmType::Ptr {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                raw
            } else {
                super::unboxed::emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &raw,
                    ret_ty,
                    false,
                )
            }
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, res_val);
        self.coerce(ok_val, ret_ty)
    }

    fn extract_par_options(
        &mut self,
        opts: &LlvmVal,
        opts_ty_ref: Option<&TypeRef>,
    ) -> (LlvmVal, LlvmVal) {
        let (conc_opt, unord_b) = if let LlvmType::Agg(agg_id) = opts.ty {
            (
                emit_extract_unboxed_field(self.catalog, &mut self.fw, opts, agg_id, 0, 0),
                emit_extract_unboxed_field(self.catalog, &mut self.fw, opts, agg_id, 0, 1),
            )
        } else {
            let ftypes = aggregate_field_types(self.program, self.catalog, opts_ty_ref)
                .unwrap_or_else(|| vec![LlvmType::Ptr, LlvmType::I1]);
            (
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, opts, &ftypes, 0),
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, opts, &ftypes, 1),
            )
        };
        let some_tag = self.registry.lookup("Prelude", "Some").map_or(1, |c| c.tag);
        let conc_i32 = match conc_opt.ty {
            LlvmType::Agg(opt_id) => {
                let has =
                    emit_test_unboxed_tag(self.catalog, &mut self.fw, &conc_opt, opt_id, some_tag);
                let val = emit_extract_unboxed_field(
                    self.catalog,
                    &mut self.fw,
                    &conc_opt,
                    opt_id,
                    some_tag,
                    0,
                );
                let sel = self.fw.fresh_reg("par.conc");
                self.fw.emit(&format!(
                    "{sel} = select i1 {}, i32 {}, i32 0",
                    has.repr, val.repr
                ));
                LlvmVal::new(LlvmType::I32, sel)
            }
            LlvmType::Ptr => {
                let tag = self.rt.emit_load_ctor_tag(&mut self.fw, &conc_opt);
                let is_s = self.fw.fresh_reg("par.issome");
                self.fw
                    .emit(&format!("{is_s} = icmp eq i32 {}, {some_tag}", tag.repr));
                let l_s = self.fw.fresh_label("par.some");
                let l_n = self.fw.fresh_label("par.none");
                let l_j = self.fw.fresh_label("par.optj");
                self.fw
                    .emit_term(&format!("br i1 {is_s}, label %{l_s}, label %{l_n}"));
                self.fw.start_block(&l_s);
                let loaded = self.rt.emit_load_aggregate_field(
                    &mut self.fw,
                    self.catalog,
                    &conc_opt,
                    &[LlvmType::I32],
                    0,
                );
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_n);
                self.fw.emit_term(&format!("br label %{l_j}"));
                self.fw.start_block(&l_j);
                let out = self.fw.fresh_reg("par.conc");
                self.fw.emit(&format!(
                    "{out} = phi i32 [ {}, %{l_s} ], [ 0, %{l_n} ]",
                    loaded.repr
                ));
                LlvmVal::new(LlvmType::I32, out)
            }
            _ => LlvmVal::new(LlvmType::I32, "0"),
        };
        let unord_i32 = self.fw.fresh_reg("par.unord");
        self.fw
            .emit(&format!("{unord_i32} = zext i1 {} to i32", unord_b.repr));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        (conc_i32, LlvmVal::new(LlvmType::I32, unord_i32))
    }

    pub(super) fn resolve_stream_elem_ty(
        &mut self,
        stream_ty: Option<&TypeRef>,
        cb_ty: Option<&TypeRef>,
        cb_slot: usize,
    ) -> LlvmType {
        if let Some(IrType::Named { args, .. }) = stream_ty.map(|t| &**t)
            && let Some(elem) = args.last()
        {
            return self.catalog.resolve_type(self.program, elem);
        }
        if let Some(t) = cb_ty {
            let (ps, ret) = split_fun_type(t, cb_slot.max(1));
            if cb_slot < ps.len() {
                return self.catalog.resolve_type(self.program, &ps[cb_slot]);
            }
            return self.catalog.resolve_type(self.program, &ret);
        }
        LlvmType::I32
    }
}
