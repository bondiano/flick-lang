//! Extended POSIX `Exit.*` kernel foreign lowering and shared `Cause`/`Exit`
//! Result/Option unpacking helpers for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::kernel_par_tramp::unpack_from_i64;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag, emit_unbox_value};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches extended Exit.* kernel foreigns"
    )]
    pub(super) fn try_lower_exit_ext_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match fname {
            "flickInterrupt" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let (has_fid, fid) = self.emit_unpack_opt_f64(&evaled[0]);
                let out = self.fw.fresh_reg("ex.int");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_cause_interrupt(i32 {has_fid}, double {fid})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickIsSuccess" | "flickIsFailure" | "flickHasInterrupts" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let sym = if fname == "flickHasInterrupts" {
                    "flick_par_exit_has_interrupts"
                } else {
                    "flick_par_exit_is_success"
                };
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("ex.flb");
                self.fw
                    .emit(&format!("{raw} = call i1 @{sym}(ptr {})", arg.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                if fname == "flickIsFailure" {
                    let inv = self.fw.fresh_reg("ex.isf");
                    self.fw.emit(&format!("{inv} = xor i1 {raw}, true"));
                    Ok(Some(LlvmVal::new(LlvmType::I1, inv)))
                } else {
                    Ok(Some(LlvmVal::new(LlvmType::I1, raw)))
                }
            }
            "flickMap" | "flickMapError" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let (cb_p, cb_r) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::Ptr);
                let (in_ty, out_ty, is_p) = if fname == "flickMap" {
                    (LlvmType::Ptr, LlvmType::Ptr, 1u32)
                } else {
                    (
                        cb_p,
                        cb_r,
                        u32::from(matches!(cb_r, LlvmType::Ptr | LlvmType::Agg(_))),
                    )
                };
                let tr = self.emit_eff_unary_tramp(in_ty, cb_p, cb_r, out_ty);
                let sym = if fname == "flickMap" {
                    "flick_par_exit_map"
                } else {
                    "flick_par_exit_map_error"
                };
                let out = self.fw.fresh_reg("ex.mp");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(ptr @{tr}, ptr {}, ptr {}, i32 {is_p})",
                    evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            "flickMapBoth" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let ex = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let ok = self.fw.fresh_reg("emb.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {})",
                    ex.repr
                ));
                let l_ok = self.fw.fresh_label("emb.lok");
                let l_fl = self.fw.fresh_label("emb.lfl");
                let l_jn = self.fw.fresh_label("emb.ljn");
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_fl}"));

                self.fw.start_block(&l_ok);
                let (ok_p, ok_r) =
                    self.resolve_cb_param_ret(raw_args[1], LlvmType::Ptr, LlvmType::Ptr);
                let tr_ok = self.emit_eff_unary_tramp(LlvmType::Ptr, ok_p, ok_r, LlvmType::Ptr);
                let ok_v = self.fw.fresh_reg("emb.ov");
                self.fw.emit(&format!(
                    "{ok_v} = call ptr @flick_par_exit_map(ptr @{tr_ok}, ptr {}, ptr {}, i32 1)",
                    evaled[1].repr, ex.repr
                ));
                let ok_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_fl);
                let (fl_p, fl_r) =
                    self.resolve_cb_param_ret(raw_args[0], LlvmType::Ptr, LlvmType::Ptr);
                let tr_fl = self.emit_eff_unary_tramp(fl_p, fl_p, fl_r, fl_r);
                let fl_ptr = u32::from(matches!(fl_r, LlvmType::Ptr | LlvmType::Agg(_)));
                let fl_v = self.fw.fresh_reg("emb.fv");
                self.fw.emit(&format!(
                    "{fl_v} = call ptr @flick_par_exit_map_error(ptr @{tr_fl}, ptr {}, ptr {}, i32 {fl_ptr})",
                    evaled[0].repr, ex.repr
                ));
                let fl_end = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{l_jn}"));

                self.fw.start_block(&l_jn);
                let res = self.fw.fresh_reg("emb.r");
                self.fw.emit(&format!(
                    "{res} = phi ptr [ {ok_v}, %{ok_end} ], [ {fl_v}, %{fl_end} ]"
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ex);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, res)))
            }
            "flickFindDefect" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                Ok(Some(
                    self.emit_find_ptr_result(fname, &evaled[0], whole, ret_ty),
                ))
            }
            "flickFindError" | "flickFindErrorOption" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                Ok(Some(self.emit_find_error_val(
                    fname == "flickFindErrorOption",
                    &evaled[0],
                    whole,
                    ret_ty,
                )))
            }
            "flickFilterSuccess" | "flickFilterFailure" | "flickFilterCause"
                if evaled.len() == 1 =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let ex = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let ok_raw = self.fw.fresh_reg("ef.ok");
                self.fw.emit(&format!(
                    "{ok_raw} = call i1 @flick_par_exit_is_success(ptr {})",
                    ex.repr
                ));
                let cond = if fname == "flickFilterSuccess" {
                    ok_raw
                } else {
                    let inv = self.fw.fresh_reg("ef.inv");
                    self.fw.emit(&format!("{inv} = xor i1 {ok_raw}, true"));
                    inv
                };
                let out = self.emit_cond_result(
                    &cond,
                    whole.ty.as_ref(),
                    |this| {
                        emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &ex);
                        ex.clone()
                    },
                    |this| {
                        emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &ex);
                        ex.clone()
                    },
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ex);
                Ok(Some(self.coerce(out, ret_ty)))
            }
            "flickFilterValue" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let ex = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let ok = self.fw.fresh_reg("efv.ok");
                self.fw.emit(&format!(
                    "{ok} = call i1 @flick_par_exit_is_success(ptr {})",
                    ex.repr
                ));
                let ok_ty = self.result_ok_type(whole.ty.as_ref());
                let out = self.emit_cond_result(
                    &ok,
                    whole.ty.as_ref(),
                    |this| this.emit_exit_value_unpacked(&ex, ok_ty),
                    |this| {
                        emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &ex);
                        ex.clone()
                    },
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ex);
                Ok(Some(self.coerce(out, ret_ty)))
            }
            "flickAsVoid" | "flickAsVoidAll" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_cause_decls();
                let sym = if fname == "flickAsVoid" {
                    "flick_par_exit_as_void"
                } else {
                    "flick_par_exit_as_void_all"
                };
                let arg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ex.av");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(ptr {})", arg.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn emit_find_ptr_result(
        &mut self,
        fname: &str,
        raw: &LlvmVal,
        whole: &SpecExpr,
        ret_ty: LlvmType,
    ) -> LlvmVal {
        let sym = match fname {
            "flickFindFail" => "flick_par_cause_find_fail",
            "flickFindDie" => "flick_par_cause_find_die",
            "flickFindDefect" => "flick_par_cause_find_defect",
            _ => "flick_par_cause_find_interrupt",
        };
        let arg = self.coerce(raw.clone(), LlvmType::Ptr);
        let found = self.fw.fresh_reg("cf.p");
        let ok = self.fw.fresh_reg("cf.ok");
        self.fw
            .emit(&format!("{found} = call ptr @{sym}(ptr {})", arg.repr));
        self.fw.emit(&format!("{ok} = icmp ne ptr {found}, null"));
        let out = self.emit_cond_result(
            &ok,
            whole.ty.as_ref(),
            |_| LlvmVal::new(LlvmType::Ptr, found.clone()),
            |this| {
                emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &arg);
                arg.clone()
            },
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
        self.coerce(out, ret_ty)
    }

    pub(super) fn emit_find_error_val(
        &mut self,
        is_opt: bool,
        raw: &LlvmVal,
        whole: &SpecExpr,
        ret_ty: LlvmType,
    ) -> LlvmVal {
        let arg = self.coerce(raw.clone(), LlvmType::Ptr);
        let b_slot = self.fw.fresh_reg("cfe.bs");
        let p_slot = self.fw.fresh_reg("cfe.ps");
        self.fw.emit_alloca(&b_slot, "i64");
        self.fw.emit_alloca(&p_slot, "i32");
        let has_i = self.fw.fresh_reg("cfe.hi");
        let has_b = self.fw.fresh_reg("cfe.hb");
        self.fw.emit(&format!(
            "{has_i} = call i32 @flick_par_cause_find_error(ptr {}, ptr {b_slot}, ptr {p_slot})",
            arg.repr
        ));
        self.fw.emit(&format!("{has_b} = icmp ne i32 {has_i}, 0"));
        let payload_ty = if is_opt {
            self.option_payload_type(whole.ty.as_ref())
        } else {
            self.result_ok_type(whole.ty.as_ref())
        };
        let out = if is_opt {
            self.emit_cond_option(&has_b, whole.ty.as_ref(), |this| {
                let bits = this.fw.fresh_reg("cfe.b");
                this.fw.emit(&format!("{bits} = load i64, ptr {b_slot}"));
                unpack_from_i64(
                    this.catalog,
                    this.mw,
                    this.rt,
                    &mut this.fw,
                    &bits,
                    payload_ty,
                    true,
                )
            })
        } else {
            self.emit_cond_result(
                &has_b,
                whole.ty.as_ref(),
                |this| {
                    let bits = this.fw.fresh_reg("cfe.b");
                    this.fw.emit(&format!("{bits} = load i64, ptr {b_slot}"));
                    unpack_from_i64(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &bits,
                        payload_ty,
                        true,
                    )
                },
                |this| {
                    emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &arg);
                    arg.clone()
                },
            )
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arg);
        self.coerce(out, ret_ty)
    }

    pub(super) fn emit_cond_result(
        &mut self,
        cond_reg: &str,
        result_ty: Option<&TypeRef>,
        build_ok: impl FnOnce(&mut Self) -> LlvmVal,
        build_err: impl FnOnce(&mut Self) -> LlvmVal,
    ) -> LlvmVal {
        let l_ok = self.fw.fresh_label("res.ok");
        let l_err = self.fw.fresh_label("res.err");
        let l_jn = self.fw.fresh_label("res.jn");
        self.fw
            .emit_term(&format!("br i1 {cond_reg}, label %{l_ok}, label %{l_err}"));
        let out_llvm = result_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });

        self.fw.start_block(&l_ok);
        let ok_p = build_ok(self);
        let ok_v = self.emit_result_ctor("Ok", 1, ok_p, result_ty);
        let ok_c = self.coerce(ok_v, out_llvm);
        let ok_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_jn}"));

        self.fw.start_block(&l_err);
        let err_p = build_err(self);
        let err_v = self.emit_result_ctor("Err", 0, err_p, result_ty);
        let err_c = self.coerce(err_v, out_llvm);
        let err_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_jn}"));

        self.fw.start_block(&l_jn);
        let out = self.fw.fresh_reg("res.v");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{ok_blk} ], [ {}, %{err_blk} ]",
            out_llvm.ir_name(),
            ok_c.repr,
            err_c.repr
        ));
        LlvmVal::new(out_llvm, out)
    }

    pub(super) fn emit_unpack_opt_f64(&mut self, opt: &LlvmVal) -> (String, String) {
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(1);
        let is_some = if let LlvmType::Agg(aid) = opt.ty {
            emit_test_unboxed_tag(self.catalog, &mut self.fw, opt, aid, some_tag)
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut self.fw, opt);
            let cmp = self.fw.fresh_reg("of.is");
            self.fw
                .emit(&format!("{cmp} = icmp eq i32 {}, {some_tag}", tag.repr));
            LlvmVal::new(LlvmType::I1, cmp)
        };
        let l_s = self.fw.fresh_label("of.some");
        let l_n = self.fw.fresh_label("of.none");
        let l_j = self.fw.fresh_label("of.jn");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{l_s}, label %{l_n}",
            is_some.repr
        ));
        self.fw.start_block(&l_s);
        let f_some = if let LlvmType::Agg(aid) = opt.ty {
            let v = emit_extract_unboxed_field(self.catalog, &mut self.fw, opt, aid, some_tag, 0);
            self.coerce(v, LlvmType::F64)
        } else {
            let raw = self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                opt,
                &[LlvmType::Ptr],
                0,
            );
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw,
                LlvmType::F64,
                false,
            )
        };
        let s_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_j}"));
        self.fw.start_block(&l_n);
        let n_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_j}"));
        self.fw.start_block(&l_j);
        let has_i = self.fw.fresh_reg("of.h");
        let f_val = self.fw.fresh_reg("of.v");
        self.fw.emit(&format!(
            "{has_i} = phi i32 [ 1, %{s_blk} ], [ 0, %{n_blk} ]"
        ));
        self.fw.emit(&format!(
            "{f_val} = phi double [ {}, %{s_blk} ], [ 0.0, %{n_blk} ]",
            f_some.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opt);
        (has_i, f_val)
    }

    fn result_ok_type(&mut self, result_ty: Option<&TypeRef>) -> LlvmType {
        if let Some(IrType::Named { args, .. }) = result_ty.map(|t| &**t)
            && let Some(ok_t) = args.last()
        {
            return self.catalog.resolve_type(self.program, ok_t);
        }
        LlvmType::Ptr
    }
}
