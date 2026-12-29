//! Sequential `Stream` & `Channel` kernel foreigns: constructors, transforms,
//! lifecycle hooks, `catch`, `Channel.acquire_release`, and runners (`run_collect`, `run_count`, `run_drain`, `zip`).

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::kernel_par_stream_tramp::stream_elem_ref;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches sequential Stream and Channel constructors, transforms, hooks, and runners"
    )]
    pub(super) fn try_lower_par_stream_ops_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_llvm =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match (fmod, fname) {
            ("flick:Stream", "empty") if evaled.is_empty() => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let out = self.fw.fresh_reg("st.emp");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_par_stream_empty()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "never") if evaled.is_empty() => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let out = self.fw.fresh_reg("st.nev");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_par_stream_never()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "succeed") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("st.sng");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_single(i64 {bits}, i32 {is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "fail") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("st.fl");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_fail(i64 {bits}, i32 {is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "make" | "fromArray") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let arr = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out_ip = self.stream_out_is_ptr(whole.ty.as_ref());
                let out = self.fw.fresh_reg("st.arr");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_from_array(ptr {}, i32 {out_ip})",
                    arr.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "fromIterable") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let seq = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out_ip = self.stream_out_is_ptr(whole.ty.as_ref());
                let out = self.fw.fresh_reg("st.seq");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_from_seq(ptr {}, i32 {out_ip})",
                    seq.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "fromChannel") if evaled.len() == 1 => {
                Ok(Some(self.coerce(evaled[0].clone(), LlvmType::Ptr)))
            }
            ("flick:Stream", "rechunk" | "drop" | "take") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let n = self.coerce(evaled[0].clone(), LlvmType::I32);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let sym = match fname {
                    "rechunk" => "flick_par_stream_rechunk",
                    "drop" => "flick_par_stream_drop",
                    _ => "flick_par_stream_take",
                };
                let out = self.fw.fresh_reg("st.dt");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(ptr {}, i32 {})",
                    src.repr, n.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "flickScan" | "flickScanEffect") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let state_ty = evaled[0].ty;
                let elem_ty = self.resolve_stream_elem_ty(raw_args[2].ty.as_ref(), None, 0);
                let (cb_s, cb_e, cb_r) =
                    self.resolve_cb2_abi(raw_args[1], state_ty, elem_ty, state_ty);
                let (init_bits, init_ip) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let tr = self.emit_stream_scan_tramp(state_ty, elem_ty, cb_s, cb_e, cb_r);
                let src = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let cl = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.scn");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_scan(ptr {}, i64 {init_bits}, i32 {init_ip}, ptr @{tr}, ptr {}, i32 {init_ip})",
                    src.repr, cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "collect") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let inner_list = stream_elem_ref(whole.ty.as_ref()).cloned();
                let (esz, ekind, dp, rp, bp, up) =
                    self.list_elem_c_hooks(collection_item_type(inner_list.as_ref()));
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.col");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_collect(ptr {}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    src.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "concat") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let second = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let first = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.cat");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_concat(ptr {}, ptr {})",
                    first.repr, second.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "zip") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let right = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let left = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let a_ty = self.resolve_stream_elem_ty(raw_args[1].ty.as_ref(), None, 0);
                let b_ty = self.resolve_stream_elem_ty(raw_args[0].ty.as_ref(), None, 0);
                let pair_ref = stream_elem_ref(whole.ty.as_ref()).cloned();
                let pair_tr = self.emit_stream_pair_tramp(a_ty, b_ty, pair_ref.as_ref());
                let out = self.fw.fresh_reg("st.zip");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_zip(ptr {}, ptr {}, ptr @{pair_tr}, i32 1)",
                    left.repr, right.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "onStart" | "ensuring") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let tr = self.emit_stream_thunk_void_tramp();
                let cl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let sym = if fname == "onStart" {
                    "flick_par_stream_on_start"
                } else {
                    "flick_par_stream_ensuring"
                };
                let out = self.fw.fresh_reg("st.hk");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(ptr {}, ptr @{tr}, ptr {})",
                    src.repr, cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "onFirst" | "flickOnError" | "flickOnExit") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let def_arg = if fname == "onFirst" {
                    self.resolve_stream_elem_ty(raw_args[1].ty.as_ref(), raw_args[0].ty.as_ref(), 0)
                } else {
                    LlvmType::Ptr
                };
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], def_arg, LlvmType::I32);
                let in_ty = if fname == "onFirst" {
                    def_arg
                } else if fname == "flickOnExit" {
                    LlvmType::Ptr
                } else {
                    cb_p
                };
                let tr = self.emit_stream_uvoid_tramp(in_ty, cb_p, cb_r);
                let cl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let sym = match fname {
                    "onFirst" => "flick_par_stream_on_first",
                    "flickOnError" => "flick_par_stream_on_error",
                    _ => "flick_par_stream_on_exit",
                };
                let out = self.fw.fresh_reg("st.uhk");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(ptr {}, ptr @{tr}, ptr {})",
                    src.repr, cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "catch") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let (cb_p, _) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::Ptr);
                let tr = self.emit_stream_unary_ptr_tramp(cb_p, cb_p);
                let cl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let src = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.cat");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_catch(ptr {}, ptr @{tr}, ptr {})",
                    src.repr, cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Channel", "flickAcquireRelease") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let acq_tr = self.emit_eff_thunk_tramp(LlvmType::Ptr);
                let (fin_p, fin_r) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::I32);
                let cleanup_fn = self.emit_stream_uvoid_tramp(LlvmType::Ptr, fin_p, fin_r);
                let elem_is_ptr = self.resolve_channel_chunk_elem_is_ptr(raw_args[1].ty.as_ref());
                let rel_cl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let acq_cl = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ch.ar");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_channel_acquire_release(ptr @{acq_tr}, ptr {}, ptr @{cleanup_fn}, ptr {}, i32 {elem_is_ptr})",
                    acq_cl.repr, rel_cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "runCollect") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let (esz, ekind, dp, rp, bp, up) =
                    self.list_elem_c_hooks(collection_item_type(whole.ty.as_ref()));
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.rc");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_run_collect(ptr {}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    src.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "runCount") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("st.cnt");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_par_stream_run_count(ptr {})",
                    src.repr
                ));
                Ok(Some(
                    self.coerce(LlvmVal::new(LlvmType::I32, out), ret_llvm),
                ))
            }
            ("flick:Stream", "runDrain") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_stream_ops_decls();
                let src = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.fw.emit(&format!(
                    "call void @flick_par_stream_run_drain(ptr {})",
                    src.repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            _ => self.try_lower_par_stream_comb_foreign(fmod, fname, evaled, raw_args, whole),
        }
    }
}
