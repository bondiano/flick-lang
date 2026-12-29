//! Budgeted `Arena`, `BufferPool`, `Static.area`, `borrowOwned`, and `identity`
//! kernel foreigns for `flick/native`.

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::emit_extract_unboxed_field;

impl FnLower<'_> {
    pub(super) fn require_arena_pool_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (sym, decl) in [
            (
                "flick_par_arena_support",
                "declare noalias ptr @flick_par_arena_support(i32) nounwind",
            ),
            (
                "flick_par_arena_make_in",
                "declare ptr @flick_par_arena_make_in(ptr, i32, i32) nounwind",
            ),
            (
                "flick_par_arena_remaining",
                "declare i32 @flick_par_arena_remaining(ptr) nounwind",
            ),
            (
                "flick_par_arena_offset",
                "declare i32 @flick_par_arena_offset(ptr) nounwind",
            ),
            (
                "flick_par_arena_place",
                "declare ptr @flick_par_arena_place(ptr, i64, i32)",
            ),
            (
                "flick_par_arena_buffer_in",
                "declare ptr @flick_par_arena_buffer_in(ptr, i32, i32, i64)",
            ),
            (
                "flick_par_abuf_capacity",
                "declare i32 @flick_par_abuf_capacity(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_abuf_code",
                "declare i32 @flick_par_abuf_code(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_abuf_unbox_val",
                "declare i64 @flick_par_abuf_unbox_val(i32, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_abuf_box_val",
                "declare noalias ptr @flick_par_abuf_box_val(i32, i64) nounwind",
            ),
            (
                "flick_par_abuf_alignment",
                "declare i32 @flick_par_abuf_alignment(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_abuf_read_u64",
                "declare i64 @flick_par_abuf_read_u64(ptr nocapture readonly, i32)",
            ),
            (
                "flick_par_abuf_write_u64",
                "declare void @flick_par_abuf_write_u64(ptr, i32, i64)",
            ),
            (
                "flick_par_abuf_elements",
                "declare noalias ptr @flick_par_abuf_elements(ptr nocapture readonly)",
            ),
            (
                "flick_par_bpool_make",
                "declare ptr @flick_par_bpool_make(ptr, i32, i32, i32, i64)",
            ),
            (
                "flick_par_static_area",
                "declare noalias ptr @flick_par_static_area(i32, i32, i64) nounwind",
            ),
            (
                "flick_par_bpool_free",
                "declare i32 @flick_par_bpool_free(ptr) nounwind",
            ),
            (
                "flick_par_bpool_acquire",
                "declare ptr @flick_par_bpool_acquire(ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_bpool_release",
                "declare void @flick_par_bpool_release(ptr)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    fn emit_abuf_unbox(&mut self, code_ir: &str, val: &LlvmVal) -> LlvmVal {
        let bits = self.fw.fresh_reg("ab.ub");
        self.fw.emit(&format!(
            "{bits} = call i64 @flick_par_abuf_unbox_val(i32 {code_ir}, ptr {})",
            val.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        LlvmVal::new(LlvmType::I64, bits)
    }

    pub(super) fn pack_abuf_scalar_by_spec(&mut self, val: LlvmVal, spec: &LlvmVal) -> LlvmVal {
        if val.ty == LlvmType::Ptr {
            let code = self.fw.fresh_reg("ab.cd");
            self.fw.emit(&format!("{code} = srem i32 {}, 8", spec.repr));
            self.emit_abuf_unbox(&code, &val)
        } else {
            self.pack_scalar_to_i64(val)
        }
    }

    pub(super) fn pack_abuf_scalar_by_buf(&mut self, val: LlvmVal, buf: &LlvmVal) -> LlvmVal {
        if val.ty == LlvmType::Ptr {
            let code = self.fw.fresh_reg("ab.cd");
            self.fw.emit(&format!(
                "{code} = call i32 @flick_par_abuf_code(ptr {})",
                buf.repr
            ));
            self.emit_abuf_unbox(&code, &val)
        } else {
            self.pack_scalar_to_i64(val)
        }
    }

    pub(super) fn unpack_abuf_scalar_by_buf(
        &mut self,
        raw: LlvmVal,
        buf: &LlvmVal,
        ret_ty: LlvmType,
    ) -> LlvmVal {
        if ret_ty == LlvmType::Ptr {
            let code = self.fw.fresh_reg("ab.cd");
            self.fw.emit(&format!(
                "{code} = call i32 @flick_par_abuf_code(ptr {})",
                buf.repr
            ));
            let boxed = self.fw.fresh_reg("ab.bx");
            self.fw.emit(&format!(
                "{boxed} = call ptr @flick_par_abuf_box_val(i32 {code}, i64 {})",
                raw.repr
            ));
            LlvmVal::new(LlvmType::Ptr, boxed)
        } else {
            self.unpack_scalar_from_i64(raw, ret_ty)
        }
    }

    fn emit_nullable_ptr_option(&mut self, ptr_val: LlvmVal, whole: &SpecExpr) -> LlvmVal {
        let ok = self.fw.fresh_reg("np.ok");
        self.fw
            .emit(&format!("{ok} = icmp ne ptr {}, null", ptr_val.repr));
        self.emit_cond_option(&ok, whole.ty.as_ref(), |_| ptr_val)
    }

    fn extract_i32_pair(&mut self, tup: &LlvmVal) -> (LlvmVal, LlvmVal) {
        if let LlvmType::Agg(agg_id) = tup.ty {
            let a = emit_extract_unboxed_field(self.catalog, &mut self.fw, tup, agg_id, 0, 0);
            let b = emit_extract_unboxed_field(self.catalog, &mut self.fw, tup, agg_id, 0, 1);
            (self.coerce(a, LlvmType::I32), self.coerce(b, LlvmType::I32))
        } else {
            let ftypes = [LlvmType::Ptr, LlvmType::Ptr];
            let a = self
                .rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, tup, &ftypes, 0);
            let b = self
                .rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, tup, &ftypes, 1);
            let ca = self.coerce(a, LlvmType::I32);
            let cb = self.coerce(b, LlvmType::I32);
            (ca, cb)
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Arena, BufferPool, Static, borrowOwned, and identity foreigns"
    )]
    pub(super) fn try_lower_arena_pool_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" {
            return Ok(None);
        }
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match fname {
            "identity" if evaled.len() == 1 => Ok(Some(self.coerce(evaled[0].clone(), ret_ty))),
            "borrowOwned" if evaled.len() == 2 => {
                let owner = evaled[0].clone();
                let cb = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[1], owner.ty, ret_ty);
                let arg = self.coerce(owner, cb_p);
                let out = lower_closure_call(self, &cb, &[arg], cb_r);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cb);
                Ok(Some(self.coerce(out, ret_ty)))
            }
            "arenaSupport" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let s = self.fw.fresh_reg("ar.sup");
                self.fw.emit(&format!(
                    "{s} = call ptr @flick_par_arena_support(i32 {})",
                    code.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, s)))
            }
            "arenaMakeIn" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let bytes = self.coerce(evaled[1].clone(), LlvmType::I32);
                let p = self.fw.fresh_reg("ar.mi");
                self.fw.emit(&format!(
                    "{p} = call ptr @flick_par_arena_make_in(ptr null, i32 {}, i32 {})",
                    code.repr, bytes.repr
                ));
                Ok(Some(self.emit_nullable_ptr_option(
                    LlvmVal::new(LlvmType::Ptr, p),
                    whole,
                )))
            }
            "arenaRemaining" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("ar.rem");
                self.fw.emit(&format!(
                    "{r} = call i32 @flick_par_arena_remaining(ptr {})",
                    a.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::I32, r)))
            }
            "arenaOffset" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("ar.off");
                self.fw.emit(&format!(
                    "{r} = call i32 @flick_par_arena_offset(ptr {})",
                    a.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::I32, r)))
            }
            "arenaPlace" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let val_ty = evaled[1].ty;
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let view = self.fw.fresh_reg("ar.pl");
                self.fw.emit(&format!(
                    "{view} = call ptr @flick_par_arena_place(ptr {}, i64 {bits}, i32 {is_ptr})",
                    a.repr
                ));
                let ok = self.fw.fresh_reg("ar.plok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {view}, null"));
                let l_ok = self.fw.fresh_label("ar.pl.ok");
                let l_er = self.fw.fresh_label("ar.pl.er");
                let l_jn = self.fw.fresh_label("ar.pl.jn");
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_er}"));

                self.fw.start_block(&l_ok);
                let ok_v = self.emit_result_ctor(
                    "Ok",
                    1,
                    LlvmVal::new(LlvmType::Ptr, view),
                    whole.ty.as_ref(),
                );
                let ok_c = self.coerce(ok_v, ret_ty);
                let ok_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_er);
                let orig = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    val_ty,
                    false,
                );
                let er_v = self.emit_result_ctor("Err", 0, orig, whole.ty.as_ref());
                let er_c = self.coerce(er_v, ret_ty);
                let er_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_jn);
                let res = self.fw.fresh_reg("ar.plres");
                self.fw.emit(&format!(
                    "{res} = phi {} [ {}, %{ok_end} ], [ {}, %{er_end} ]",
                    ret_ty.ir_name(),
                    ok_c.repr,
                    er_c.repr
                ));
                Ok(Some(LlvmVal::new(ret_ty, res)))
            }
            "arenaBufferIn" if evaled.len() == 4 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let spec = self.coerce(evaled[1].clone(), LlvmType::I32);
                let count = self.coerce(evaled[2].clone(), LlvmType::I32);
                let fill = self.pack_abuf_scalar_by_spec(evaled[3].clone(), &spec);
                let h = self.fw.fresh_reg("ar.buf");
                self.fw.emit(&format!(
                    "{h} = call ptr @flick_par_arena_buffer_in(ptr {}, i32 {}, i32 {}, i64 {})",
                    a.repr, spec.repr, count.repr, fill.repr
                ));
                Ok(Some(self.emit_nullable_ptr_option(
                    LlvmVal::new(LlvmType::Ptr, h),
                    whole,
                )))
            }
            "arenaCapacity" | "arenaAlignment" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let h = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sym = if fname == "arenaCapacity" {
                    "flick_par_abuf_capacity"
                } else {
                    "flick_par_abuf_alignment"
                };
                let r = self.fw.fresh_reg("ar.ca");
                self.fw
                    .emit(&format!("{r} = call i32 @{sym}(ptr {})", h.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &h);
                Ok(Some(LlvmVal::new(LlvmType::I32, r)))
            }
            "arenaRead" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let h = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let idx = self.coerce(evaled[1].clone(), LlvmType::I32);
                let raw = self.fw.fresh_reg("ar.rd");
                self.fw.emit(&format!(
                    "{raw} = call i64 @flick_par_abuf_read_u64(ptr {}, i32 {})",
                    h.repr, idx.repr
                ));
                let out =
                    self.unpack_abuf_scalar_by_buf(LlvmVal::new(LlvmType::I64, raw), &h, ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &h);
                Ok(Some(self.coerce(out, ret_ty)))
            }
            "arenaWrite" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let h = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let idx = self.coerce(evaled[1].clone(), LlvmType::I32);
                let val = self.pack_abuf_scalar_by_buf(evaled[2].clone(), &h);
                self.fw.emit(&format!(
                    "call void @flick_par_abuf_write_u64(ptr {}, i32 {}, i64 {})",
                    h.repr, idx.repr, val.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &h);
                Ok(Some(LlvmVal::unit()))
            }
            "arenaElements" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let h = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let list = self.fw.fresh_reg("ar.el");
                self.fw.emit(&format!(
                    "{list} = call ptr @flick_par_abuf_elements(ptr {})",
                    h.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &h);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, list)))
            }
            "bufferPoolMake" if evaled.len() == 4 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let spec = self.coerce(evaled[1].clone(), LlvmType::I32);
                let (ec, sc) = self.extract_i32_pair(&evaled[2]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let fill = self.pack_abuf_scalar_by_spec(evaled[3].clone(), &spec);
                let p = self.fw.fresh_reg("bp.mk");
                self.fw.emit(&format!(
                    "{p} = call ptr @flick_par_bpool_make(ptr {}, i32 {}, i32 {}, i32 {}, i64 {})",
                    a.repr, spec.repr, ec.repr, sc.repr, fill.repr
                ));
                Ok(Some(self.emit_nullable_ptr_option(
                    LlvmVal::new(LlvmType::Ptr, p),
                    whole,
                )))
            }
            "bufferPoolFree" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let p = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("bp.fr");
                self.fw.emit(&format!(
                    "{r} = call i32 @flick_par_bpool_free(ptr {})",
                    p.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::I32, r)))
            }
            "bufferPoolAcquire" | "bufferPoolAcquireZeroed" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let p = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let zeroed = i32::from(fname == "bufferPoolAcquireZeroed");
                let lease = self.fw.fresh_reg("bp.aq");
                self.fw.emit(&format!(
                    "{lease} = call ptr @flick_par_bpool_acquire(ptr null, ptr {}, i32 {zeroed})",
                    p.repr
                ));
                Ok(Some(self.emit_nullable_ptr_option(
                    LlvmVal::new(LlvmType::Ptr, lease),
                    whole,
                )))
            }
            "bufferPoolRelease" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let lease = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                self.fw.emit(&format!(
                    "call void @flick_par_bpool_release(ptr {})",
                    lease.repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            "staticArea" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let spec = self.coerce(evaled[0].clone(), LlvmType::I32);
                let count = self.coerce(evaled[1].clone(), LlvmType::I32);
                let fill = self.pack_abuf_scalar_by_spec(evaled[2].clone(), &spec);
                let p = self.fw.fresh_reg("st.ar");
                self.fw.emit(&format!(
                    "{p} = call ptr @flick_par_static_area(i32 {}, i32 {}, i64 {})",
                    spec.repr, count.repr, fill.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, p)))
            }
            _ => Ok(None),
        }
    }
}
