//! POSIX `parallel`, `timeout`, `Scope` finalizers, `Debug.echo`, `Exit`, and
//! `Failure` kernel foreigns for `flick/native`.

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches parallel, timeout, Scope finalizers, Debug.echo, Exit, and Failure kernels"
    )]
    pub(super) fn try_lower_effect_par_foreign(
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
            ("flick:rt", "parallel") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let a_ty = self.resolve_eff_value_ty(raw_args[0], LlvmType::Ptr);
                let b_ty = self.resolve_eff_value_ty(raw_args[1], LlvmType::Ptr);
                let tr_a = self.emit_eff_thunk_tramp(a_ty);
                let tr_b = self.emit_eff_thunk_tramp(b_ty);
                let a_ptr = u32::from(matches!(a_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let b_ptr = u32::from(matches!(b_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let sa = self.fw.fresh_reg("par.oa");
                let sb = self.fw.fresh_reg("par.ob");
                self.fw.emit_alloca(&sa, "i64");
                self.fw.emit_alloca(&sb, "i64");
                self.fw.emit(&format!(
                    "call void @flick_effect_parallel(ptr @{tr_a}, ptr {}, i32 {a_ptr}, ptr @{tr_b}, ptr {}, i32 {b_ptr}, ptr {sa}, ptr {sb})",
                    evaled[0].repr, evaled[1].repr
                ));
                let ba = self.fw.fresh_reg("par.ba");
                let bb = self.fw.fresh_reg("par.bb");
                self.fw.emit(&format!("{ba} = load i64, ptr {sa}"));
                self.fw.emit(&format!("{bb} = load i64, ptr {sb}"));
                let va = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &ba,
                    a_ty,
                    true,
                );
                let vb = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bb,
                    b_ty,
                    true,
                );
                Ok(Some(self.emit_pair(va, vb, whole.ty.as_ref())))
            }
            ("flick:rt", "timeout" | "timeoutOption") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ms = self.coerce(evaled[0].clone(), LlvmType::F64);
                let is_opt = fname == "timeoutOption";
                let val_ty = self
                    .resolve_eff_value_ty(raw_args[1], if is_opt { LlvmType::Ptr } else { ret_ty });
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let to_slot = self.fw.fresh_reg("to.flag");
                self.fw.emit_alloca(&to_slot, "i32");
                let bits = self.fw.fresh_reg("to.bits");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_timeout(double {}, ptr @{tr}, ptr {}, i32 {is_ptr}, ptr {to_slot})",
                    ms.repr, evaled[1].repr
                ));
                let to_i = self.fw.fresh_reg("to.i");
                let timed_out = self.fw.fresh_reg("to.b");
                self.fw.emit(&format!("{to_i} = load i32, ptr {to_slot}"));
                self.fw
                    .emit(&format!("{timed_out} = icmp ne i32 {to_i}, 0"));
                if is_opt {
                    let ok = self.fw.fresh_reg("to.ok");
                    self.fw.emit(&format!("{ok} = xor i1 {timed_out}, true"));
                    let opt = self.emit_cond_option(&ok, whole.ty.as_ref(), |this| {
                        unpack_from_i64(
                            this.catalog,
                            this.mw,
                            this.rt,
                            &mut this.fw,
                            &bits,
                            val_ty,
                            true,
                        )
                    });
                    return Ok(Some(self.coerce(opt, ret_ty)));
                }
                let l_to = self.fw.fresh_label("to.err");
                let l_ok = self.fw.fresh_label("to.ok");
                self.fw
                    .emit_term(&format!("br i1 {timed_out}, label %{l_to}, label %{l_ok}"));
                self.fw.start_block(&l_to);
                let tag = self
                    .registry
                    .lookup("Std.Base", "TimeoutError")
                    .map_or(0, |c| c.tag);
                let err_obj = self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    tag,
                    &[],
                );
                let (eb, ep) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &err_obj);
                self.fw
                    .emit(&format!("call void @flick_err_throw(i64 {eb}, i32 {ep})"));
                self.fw.emit_term("unreachable");

                self.fw.start_block(&l_ok);
                let val = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    val_ty,
                    true,
                );
                Ok(Some(self.coerce(val, ret_ty)))
            }
            ("flick:Effect", "flickTimeoutOrElse") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ms = self.emit_unbox_duration_ms(&evaled[0]);
                let tr = self.emit_eff_thunk_tramp(ret_ty);
                let is_ptr = u32::from(matches!(ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let to_slot = self.fw.fresh_reg("toe.f");
                self.fw.emit_alloca(&to_slot, "i32");
                let bits = self.fw.fresh_reg("toe.b");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_timeout(double {}, ptr @{tr}, ptr {}, i32 {is_ptr}, ptr {to_slot})",
                    ms.repr, evaled[2].repr
                ));
                let to_i = self.fw.fresh_reg("toe.i");
                let timed_out = self.fw.fresh_reg("toe.to");
                self.fw.emit(&format!("{to_i} = load i32, ptr {to_slot}"));
                self.fw
                    .emit(&format!("{timed_out} = icmp ne i32 {to_i}, 0"));
                let l_fb = self.fw.fresh_label("toe.fb");
                let l_ok = self.fw.fresh_label("toe.ok");
                let l_jn = self.fw.fresh_label("toe.jn");
                self.fw
                    .emit_term(&format!("br i1 {timed_out}, label %{l_fb}, label %{l_ok}"));

                self.fw.start_block(&l_fb);
                let fb_raw = lower_closure_call(self, &evaled[1], &[], LlvmType::Ptr);
                let fb_v = self.coerce(fb_raw, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let fb_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_ok);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let ok_v = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                );
                let ok_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_jn);
                let res = self.fw.fresh_reg("toe.res");
                self.fw.emit(&format!(
                    "{res} = phi {} [ {}, %{fb_end} ], [ {}, %{ok_end} ]",
                    ret_ty.ir_name(),
                    fb_v.repr,
                    ok_v.repr
                ));
                Ok(Some(LlvmVal::new(ret_ty, res)))
            }
            ("flick:Scope", "flickAddFinalizer") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let tr = self.emit_eff_thunk_tramp(LlvmType::I32);
                self.fw.emit(&format!(
                    "call void @flick_par_scope_add_thunk(ptr null, ptr @{tr}, ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Scope", "flickAddFinalizerExit") | ("flick:Effect", "flickAddFinalizer")
                if evaled.len() == 1 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let opt_ty = raw_args[0]
                    .ty
                    .as_ref()
                    .and_then(|fty| split_fun_type(fty, 1).0.into_iter().next())
                    .or_else(|| {
                        if self.is_fallback_abi() {
                            None
                        } else {
                            let rc = flick_ir::TypeRef::new(flick_ir::IrType::Named {
                                module: "Prelude".into(),
                                name: "RawCause".into(),
                                args: Vec::new(),
                            });
                            Some(flick_ir::TypeRef::new(flick_ir::IrType::Named {
                                module: "Prelude".into(),
                                name: "Option".into(),
                                args: vec![rc],
                            }))
                        }
                    });
                let tr = self.emit_opt_cause_close_tramp(opt_ty.as_ref());
                self.fw.emit(&format!(
                    "call void @flick_par_scope_add_close(ptr null, ptr @{tr}, ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:rt", "flickEcho") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let place = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let val = &evaled[1];
                let (val_ptr, rel_tmp) = if val.ty == LlvmType::Ptr {
                    (val.clone(), false)
                } else {
                    if self.catalog.is_managed(val.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
                    }
                    (
                        super::unboxed::emit_box_value(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            val,
                        ),
                        true,
                    )
                };
                self.fw.emit(&format!(
                    "call void @flick_debug_echo_val(ptr {}, ptr {})",
                    place.repr, val_ptr.repr
                ));
                if rel_tmp {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val_ptr);
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &place);
                Ok(Some(val.clone()))
            }
            ("flick:Exit", "flickHasFails") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let out = self.fw.fresh_reg("ex.fl");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_exit_has_fails(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Exit", "flickHasDies") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let out = self.fw.fresh_reg("ex.die");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_exit_has_dies(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Exit", "flickSucceed" | "flickFail" | "flickDie") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let code = match fname {
                    "flickSucceed" => 0,
                    "flickFail" => 1,
                    _ => 3,
                };
                let payload = if code == 0 {
                    self.coerce(evaled[0].clone(), LlvmType::Ptr)
                } else {
                    evaled[0].clone()
                };
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &payload);
                let out = self.fw.fresh_reg("ex.mk");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_exit_new(i32 {code}, i64 {bits}, i32 {is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Exit", "flickVoid") if evaled.is_empty() => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ubox = self.coerce(LlvmVal::unit(), LlvmType::Ptr);
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &ubox);
                let out = self.fw.fresh_reg("ex.vd");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_exit_new(i32 0, i64 {bits}, i32 {is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Exit", "flickFailCause") | ("flick:rt", "failureRawCause")
                if evaled.len() == 1 =>
            {
                Ok(Some(evaled[0].clone()))
            }
            ("flick:rt", "exitValue") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ex = &evaled[0];
                let ok = self.fw.fresh_reg("exv.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {})",
                    ex.repr
                ));
                let payload_ty = self.option_payload_type(whole.ty.as_ref());
                let opt = self.emit_cond_option(&ok, whole.ty.as_ref(), |this| {
                    this.emit_exit_value_unpacked(ex, payload_ty)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, ex);
                Ok(Some(self.coerce(opt, ret_ty)))
            }
            ("flick:rt", "exitFailure") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let ex = &evaled[0];
                let ok = self.fw.fresh_reg("exf.ok");
                let is_fail = self.fw.fresh_reg("exf.fl");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {})",
                    ex.repr
                ));
                self.fw.emit(&format!("{is_fail} = xor i1 {ok}, true"));
                let opt = self.emit_cond_option(&is_fail, whole.ty.as_ref(), |this| {
                    emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, ex);
                    ex.clone()
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, ex);
                Ok(Some(self.coerce(opt, ret_ty)))
            }
            ("flick:rt", "failurePrimary") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let fl = &evaled[0];
                let has = self.fw.fresh_reg("fp.has");
                self.fw.emit(&format!(
                    "{has} = call i1 @flick_par_exit_has_fails(ptr {})",
                    fl.repr
                ));
                let payload_ty = self.option_payload_type(whole.ty.as_ref());
                let opt = self.emit_cond_option(&has, whole.ty.as_ref(), |this| {
                    let bits = this.fw.fresh_reg("fp.b");
                    this.fw.emit(&format!(
                        "{bits} = call i64 @flick_par_exit_value_retained(ptr {})",
                        fl.repr
                    ));
                    unpack_from_i64(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &bits,
                        payload_ty,
                        true,
                    )
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, fl);
                Ok(Some(self.coerce(opt, ret_ty)))
            }
            ("flick:rt", "failureRethrow") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                self.emit_rethrow_exit(&evaled[0]);
                Ok(Some(LlvmVal::new(ret_ty, ret_ty.zero_lit())))
            }
            ("flick:Effect", "flickFailCauseSync") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_effect_decls();
                let fl = lower_closure_call(self, &evaled[0], &[LlvmVal::unit()], LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                self.emit_rethrow_exit(&fl);
                Ok(Some(LlvmVal::new(ret_ty, ret_ty.zero_lit())))
            }
            _ => self.try_lower_effect_cells_foreign(fmod, fname, evaled, raw_args, whole),
        }
    }
}
