//! `Exit.match_`, `Lazy`, runtime `Arena`, `ScopedRef`, and `Duration`
//! kernel foreigns for `flick/native`.

use std::slice;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Exit.match_, Lazy, Arena, ScopedRef, and Duration kernels"
    )]
    pub(super) fn try_lower_effect_cells_foreign(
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
            ("flick:Exit", "flickMatch") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ex = &evaled[2];
                let ok = self.fw.fresh_reg("exm.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {})",
                    ex.repr
                ));
                let l_ok = self.fw.fresh_label("exm.lok");
                let l_fl = self.fw.fresh_label("exm.lfl");
                let l_jn = self.fw.fresh_label("exm.ljn");
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_fl}"));

                self.fw.start_block(&l_ok);
                let (ok_p, ok_r) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, ret_ty);
                let val = self.emit_exit_value_unpacked(ex, ok_p);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, ex);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let ok_raw = lower_closure_call(self, &evaled[0], &[val], ok_r);
                let ok_out = self.coerce(ok_raw, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let ok_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_fl);
                let (_, fl_r) = self.resolve_cb_param_ret(raw_args[1], LlvmType::Ptr, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let fl_raw = lower_closure_call(self, &evaled[1], slice::from_ref(ex), fl_r);
                let fl_out = self.coerce(fl_raw, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let fl_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_jn);
                let res = self.fw.fresh_reg("exm.res");
                self.fw.emit(&format!(
                    "{res} = phi {} [ {}, %{ok_end} ], [ {}, %{fl_end} ]",
                    ret_ty.ir_name(),
                    ok_out.repr,
                    fl_out.repr
                ));
                Ok(Some(LlvmVal::new(ret_ty, res)))
            }

            ("flick:rt", "lazyMake" | "lazyMakeLocal") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let val_ty = self.resolve_lazy_inner_ty(whole.ty.as_ref(), raw_args[0]);
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let out = self.fw.fresh_reg("lz.mk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_lazy_make(ptr @{tr}, ptr {}, i32 {is_ptr})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "lazyDone") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("lz.dn");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_lazy_done(i64 {bits}, i32 {is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "lazyForce") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let bits = self.fw.fresh_reg("lz.fc");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_lazy_force(ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }

            ("flick:rt", "arenaMake") if evaled.len() <= 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let out = self.fw.fresh_reg("ar.mk");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_par_arena_make(ptr null)"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "arenaAlloc") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let out = self.fw.fresh_reg("ar.al");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_arena_alloc(ptr {}, i64 {bits}, i32 {is_ptr})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "arenaGet") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let bits = self.fw.fresh_reg("ar.gt");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_arena_get(ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }

            ("flick:ScopedRef", "flickFromAcquire") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let val_ty = self.resolve_eff_type_arg(whole.ty.as_ref(), LlvmType::Ptr);
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let out = self.fw.fresh_reg("sr.fa");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_sref_from_acquire(ptr null, ptr @{tr}, ptr {}, i32 {is_ptr})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:ScopedRef", "flickMake") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let val_ty = self.resolve_eff_type_arg(whole.ty.as_ref(), LlvmType::Ptr);
                let (_, cb_r) = self.resolve_cb_param_ret(raw_args[0], LlvmType::I32, val_ty);
                let raw_v = lower_closure_call(self, &evaled[0], &[LlvmVal::unit()], cb_r);
                let val = self.coerce(raw_v, val_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                let out = self.fw.fresh_reg("sr.mk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_sref_make(ptr null, i64 {bits}, i32 {is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:ScopedRef", "flickUse") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let val_ty = self.resolve_eff_type_arg(raw_args[0].ty.as_ref(), LlvmType::Ptr);
                let (cb_param, cb_ret) = self.resolve_cb_param_ret(raw_args[1], val_ty, ret_ty);
                let tr = self.emit_eff_unary_tramp(val_ty, cb_param, cb_ret, ret_ty);
                let bits = self.fw.fresh_reg("sr.us");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_sref_use(ptr {}, ptr @{tr}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                )))
            }
            ("flick:ScopedRef", "flickSet") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let val_ty = self.resolve_eff_type_arg(raw_args[1].ty.as_ref(), LlvmType::Ptr);
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                self.fw.emit(&format!(
                    "call void @flick_par_sref_set(ptr {}, ptr @{tr}, ptr {}, i32 {is_ptr})",
                    evaled[1].repr, evaled[0].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }

            _ => Ok(self.try_lower_effect_monad_foreign(fmod, fname, evaled, raw_args, whole)),
        }
    }

    /// Safely unpacks an `Exit` success payload into `target_ty`, branching on
    /// `flick_par_exit_is_ptr` so both boxed (`Ptr`) and raw scalar payloads work.
    pub(super) fn emit_exit_value_unpacked(
        &mut self,
        ex: &LlvmVal,
        target_ty: LlvmType,
    ) -> LlvmVal {
        let vb = self.fw.fresh_reg("exu.vb");
        let ip = self.fw.fresh_reg("exu.ip");
        let is_p = self.fw.fresh_reg("exu.isp");
        self.fw.emit(&format!(
            "{vb} = call i64 @flick_par_exit_value_retained(ptr {})",
            ex.repr
        ));
        self.fw.emit(&format!(
            "{ip} = call i32 @flick_par_exit_is_ptr(ptr {})",
            ex.repr
        ));
        self.fw.emit(&format!("{is_p} = icmp ne i32 {ip}, 0"));
        self.emit_cond_phi(
            &is_p,
            target_ty,
            "exu",
            |this| {
                let raw = unpack_from_i64(
                    this.catalog,
                    this.mw,
                    this.rt,
                    &mut this.fw,
                    &vb,
                    LlvmType::Ptr,
                    true,
                );
                this.coerce(raw, target_ty)
            },
            |this| {
                if matches!(target_ty, LlvmType::Ptr | LlvmType::Agg(_)) {
                    let tr = this.fw.fresh_reg("exu.i32");
                    this.fw.emit(&format!("{tr} = trunc i64 {vb} to i32"));
                    this.coerce(LlvmVal::new(LlvmType::I32, tr), target_ty)
                } else {
                    unpack_from_i64(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &vb,
                        target_ty,
                        true,
                    )
                }
            },
        )
    }

    pub(super) fn emit_rethrow_exit(&mut self, ex: &LlvmVal) {
        self.mw.declare_extern(
            "flick_effect_fail_cause",
            "declare void @flick_effect_fail_cause(ptr) noreturn",
        );
        self.fw.emit(&format!(
            "call void @flick_effect_fail_cause(ptr {})",
            ex.repr
        ));
        self.fw.emit_term("unreachable");
    }

    pub(super) fn resolve_eff_type_arg(
        &mut self,
        ty: Option<&TypeRef>,
        fallback: LlvmType,
    ) -> LlvmType {
        if let Some(IrType::Named { args, .. }) = ty.map(|t| &**t)
            && let Some(last) = args.last()
        {
            return self.catalog.resolve_type(self.program, last);
        }
        fallback
    }

    fn resolve_lazy_inner_ty(
        &mut self,
        lazy_ty: Option<&TypeRef>,
        task_expr: &SpecExpr,
    ) -> LlvmType {
        if let Some(IrType::Named { args, .. }) = lazy_ty.map(|t| &**t)
            && let Some(last) = args.last()
        {
            return self.catalog.resolve_type(self.program, last);
        }
        self.resolve_eff_value_ty(task_expr, LlvmType::Ptr)
    }
}
