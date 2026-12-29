//! POSIX `Resource`, `Effect.Core`, and `Effect.Errors` kernel foreigns (`#2540`).

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::kernel_par_tramp::unpack_from_i64;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Resource, Effect.Core, and Effect.Errors kernel intrinsics"
    )]
    pub(super) fn try_lower_effect_foreign(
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
            ("flick:rt", "acquireRelease") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (rel_param, rel_ret) =
                    self.resolve_cb_param_ret(raw_args[1], ret_ty, LlvmType::I32);
                let acq_fn = self.emit_eff_thunk_tramp(ret_ty);
                let rel_fn = self.emit_eff_release_tramp(ret_ty, rel_param, rel_ret);
                let is_ptr = u32::from(matches!(ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let bits = self.fw.fresh_reg("ar.val");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_acquire_release(ptr @{acq_fn}, ptr {}, ptr @{rel_fn}, ptr {}, i32 {is_ptr})",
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
            ("flick:rt", "bracket") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let item_ty = self.resolve_eff_value_ty(raw_args[0], LlvmType::Ptr);
                let (use_param, use_ret) = self.resolve_cb_param_ret(raw_args[1], item_ty, ret_ty);
                let (rel_param, rel_ret) =
                    self.resolve_cb_param_ret(raw_args[2], item_ty, LlvmType::I32);
                let acq_fn = self.emit_eff_thunk_tramp(item_ty);
                let use_fn = self.emit_eff_unary_tramp(item_ty, use_param, use_ret, ret_ty);
                let rel_fn = self.emit_eff_release_tramp(item_ty, rel_param, rel_ret);
                let val_ptr = u32::from(matches!(item_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let out_ptr = u32::from(matches!(ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let bits = self.fw.fresh_reg("brk.val");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_bracket(ptr @{acq_fn}, ptr {}, ptr @{use_fn}, ptr {}, ptr @{rel_fn}, ptr {}, i32 {val_ptr}, i32 {out_ptr})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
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
            ("flick:Effect", "void") if evaled.is_empty() => {
                let unit_box = super::unboxed_box::emit_static_boxed_unit(self.mw, self.rt);
                let fn_name = self.fresh_tramp_name("eff_void", "<eff:void>");
                self.mw.push_function(&format!(
                    "define internal ptr @{fn_name}(ptr %cl) nounwind {{\nentry:\n  ret ptr {}\n}}",
                    unit_box.repr
                ));
                let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
                Ok(Some(self.rt.emit_closure_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    &entry_fn,
                    &[],
                )))
            }
            ("flick:Effect", "die") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let msg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.fw
                    .emit(&format!("call void @flick_effect_die(ptr {})", msg.repr));
                self.fw.emit_term("unreachable");
                Ok(Some(LlvmVal::new(ret_ty, ret_ty.zero_lit())))
            }
            ("flick:Effect", "flickNever") if evaled.len() <= 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                self.fw.emit("call void @flick_effect_never()");
                self.fw.emit_term("unreachable");
                Ok(Some(LlvmVal::new(ret_ty, ret_ty.zero_lit())))
            }
            ("flick:Effect", "flickYieldNow" | "yieldNowWith") if evaled.len() <= 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                self.fw.emit("call void @flick_effect_yield_now()");
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Effect", "sleep") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ms = self.emit_unbox_duration_ms(&evaled[0]);
                self.fw.emit(&format!(
                    "call void @flick_effect_sleep_ms(double {})",
                    ms.repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Effect", "delay") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ms = self.emit_unbox_duration_ms(&evaled[0]);
                self.fw.emit(&format!(
                    "call void @flick_effect_sleep_ms(double {})",
                    ms.repr
                ));
                let raw = lower_closure_call(self, &evaled[1], &[], LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(self.coerce(raw, ret_ty)))
            }
            ("flick:Effect", "timed") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let t0 = self.fw.fresh_reg("tm.t0");
                self.fw
                    .emit(&format!("{t0} = call i64 @flick_posix_monotonic_ns()"));
                let val_ty = self.resolve_eff_value_ty(raw_args[0], LlvmType::Ptr);
                let raw = lower_closure_call(self, &evaled[0], &[], LlvmType::Ptr);
                let val = self.coerce(raw, val_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let t1 = self.fw.fresh_reg("tm.t1");
                let diff = self.fw.fresh_reg("tm.diff");
                let df = self.fw.fresh_reg("tm.df");
                let ms = self.fw.fresh_reg("tm.ms");
                self.fw
                    .emit(&format!("{t1} = call i64 @flick_posix_monotonic_ns()"));
                self.fw.emit(&format!("{diff} = sub i64 {t1}, {t0}"));
                self.fw.emit(&format!("{df} = uitofp i64 {diff} to double"));
                self.fw.emit(&format!("{ms} = fdiv double {df}, 1.0e6"));
                let dur = self.emit_box_duration_ms(&LlvmVal::new(LlvmType::F64, ms));
                Ok(Some(self.emit_pair(dur, val, whole.ty.as_ref())))
            }
            ("flick:Effect", "flickExit") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let tr = self.emit_eff_thunk_tramp(LlvmType::Ptr);
                let out = self.fw.fresh_reg("ef.ex");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_effect_exit(ptr @{tr}, ptr {}, i32 1)",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Effect", "ensuring") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let fin_fn = self.emit_eff_thunk_tramp(LlvmType::I32);
                let task_fn = self.emit_eff_thunk_tramp(ret_ty);
                let out_ptr = u32::from(matches!(ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let bits = self.fw.fresh_reg("ens.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_ensuring(ptr @{fin_fn}, ptr {}, ptr @{task_fn}, ptr {}, i32 {out_ptr})",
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
            ("flick:Effect", "orDie") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let tr = self.emit_eff_thunk_tramp(ret_ty);
                let bits = self.fw.fresh_reg("ord.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_or_die(ptr @{tr}, ptr {})",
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
            ("flick:Effect", "flickOnError" | "flickTapCause") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (cb_param, cb_ret) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I32);
                let cb_fn =
                    self.emit_eff_unary_tramp(LlvmType::Ptr, cb_param, cb_ret, LlvmType::I32);
                let tk_fn = self.emit_eff_thunk_tramp(ret_ty);
                let bits = self.fw.fresh_reg("one.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_on_error(ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {})",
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
            ("flick:Effect", "flickOnExit") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (cb_param, cb_ret) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I32);
                let cb_fn =
                    self.emit_eff_unary_tramp(LlvmType::Ptr, cb_param, cb_ret, LlvmType::I32);
                let tk_fn = self.emit_eff_thunk_tramp(LlvmType::Ptr);
                let bits = self.fw.fresh_reg("onx.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_on_exit(ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {}, i32 1)",
                    evaled[0].repr, evaled[1].repr
                ));
                let raw = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    LlvmType::Ptr,
                    true,
                );
                Ok(Some(self.coerce(raw, ret_ty)))
            }
            ("flick:Effect", "flickIgnore" | "flickIgnoreCause") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let val_ty = self.resolve_eff_value_ty(raw_args[1], LlvmType::I32);
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let all = i32::from(fname == "flickIgnoreCause");
                self.fw.emit(&format!(
                    "call void @flick_effect_ignore(ptr @{tr}, ptr {}, i32 {is_ptr}, i32 {all})",
                    evaled[1].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Effect", "flickCatchDefect") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let (cb_param, cb_ret) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, ret_ty);
                let cb_fn = self.emit_eff_unary_tramp(LlvmType::Ptr, cb_param, cb_ret, ret_ty);
                let tk_fn = self.emit_eff_thunk_tramp(ret_ty);
                let bits = self.fw.fresh_reg("cd.v");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_catch_defect(ptr @{cb_fn}, ptr {}, ptr @{tk_fn}, ptr {})",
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
            ("flick:Effect", "flickCatchCause") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let tr = self.emit_eff_thunk_tramp(ret_ty);
                let is_ptr = u32::from(matches!(ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let ex = self.fw.fresh_reg("cc.ex");
                self.fw.emit(&format!(
                    "{ex} = call ptr @flick_effect_exit(ptr @{tr}, ptr {}, i32 {is_ptr})",
                    evaled[1].repr
                ));
                let ok = self.fw.fresh_reg("cc.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {ex})"
                ));
                let l_ok = self.fw.fresh_label("cc.lok");
                let l_fl = self.fw.fresh_label("cc.lfl");
                let l_jn = self.fw.fresh_label("cc.ljn");
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_fl}"));

                self.fw.start_block(&l_ok);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let vb = self.fw.fresh_reg("cc.vb");
                self.fw.emit(&format!(
                    "{vb} = call i64 @flick_par_exit_value_retained(ptr {ex})"
                ));
                let ex_v = LlvmVal::new(LlvmType::Ptr, ex.clone());
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ex_v);
                let ok_v = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &vb,
                    ret_ty,
                    true,
                );
                let ok_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_fl);
                let (_, cb_r) = self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, ret_ty);
                let fl_raw = lower_closure_call(self, &evaled[0], &[ex_v], cb_r);
                let fl_v = self.coerce(fl_raw, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let fl_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_jn);
                let res = self.fw.fresh_reg("cc.res");
                self.fw.emit(&format!(
                    "{res} = phi {} [ {}, %{ok_end} ], [ {}, %{fl_end} ]",
                    ret_ty.ir_name(),
                    ok_v.repr,
                    fl_v.repr
                ));
                Ok(Some(LlvmVal::new(ret_ty, res)))
            }
            ("flick:Effect", "zip") if evaled.len() == 2 => {
                let a_ty = self.resolve_eff_value_ty(raw_args[1], LlvmType::Ptr);
                let b_ty = self.resolve_eff_value_ty(raw_args[0], LlvmType::Ptr);
                let raw_a = lower_closure_call(self, &evaled[1], &[], LlvmType::Ptr);
                let va = self.coerce(raw_a, a_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let raw_b = lower_closure_call(self, &evaled[0], &[], LlvmType::Ptr);
                let vb = self.coerce(raw_b, b_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(self.emit_pair(va, vb, whole.ty.as_ref())))
            }
            ("flick:Effect", "zipWith") if evaled.len() == 3 => {
                let (p0, p1, f_ret) =
                    raw_args[1]
                        .ty
                        .as_ref()
                        .map_or((LlvmType::Ptr, LlvmType::Ptr, ret_ty), |fty| {
                            let (ps, r) = super::types::split_fun_type(fty, 2);
                            let t0 = ps.first().map_or(LlvmType::Ptr, |t| {
                                self.catalog.resolve_type(self.program, t)
                            });
                            let t1 = ps.get(1).map_or(LlvmType::Ptr, |t| {
                                self.catalog.resolve_type(self.program, t)
                            });
                            (t0, t1, self.catalog.resolve_type(self.program, &r))
                        });
                let raw_a = lower_closure_call(self, &evaled[2], &[], LlvmType::Ptr);
                let va = self.coerce(raw_a, p0);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let raw_b = lower_closure_call(self, &evaled[0], &[], LlvmType::Ptr);
                let vb = self.coerce(raw_b, p1);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = lower_closure_call(self, &evaled[1], &[va, vb], f_ret);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(self.coerce(out, ret_ty)))
            }
            _ => self.try_lower_effect_par_foreign(fmod, fname, evaled, raw_args, whole),
        }
    }
}
