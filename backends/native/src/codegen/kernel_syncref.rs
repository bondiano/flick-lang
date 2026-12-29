//! `flick:SynchronizedRef` mutex-serialized effectful reference lowering for `flick/native`.

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::closure_curry::emit_curried_closure_call_in_fw;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::emit_extract_unboxed_field;

impl FnLower<'_> {
    fn require_syncref_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (sym, decl) in [
            (
                "flick_par_syncref_make",
                "declare noalias ptr @flick_par_syncref_make(ptr) nounwind",
            ),
            (
                "flick_par_syncref_get",
                "declare ptr @flick_par_syncref_get(ptr) nounwind",
            ),
            (
                "flick_par_syncref_swap",
                "declare ptr @flick_par_syncref_swap(ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_syncref_apply",
                "declare ptr @flick_par_syncref_apply(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_par_syncref_modify_box",
                "declare ptr @flick_par_syncref_modify_box(ptr, ptr, ptr)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    fn emit_syncref_unary_tramp(&mut self, cb_p: LlvmType, cb_r: LlvmType) -> String {
        let name = self.fresh_tramp_name("sr_u1", "<syncref:u1>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let arg_p = fw.fresh_reg("sr.ap");
        fw.emit(&format!("{arg_p} = inttoptr i64 %cur to ptr"));
        let a = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, arg_p),
            cb_p,
        );
        let res = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            cb_r,
        );
        let boxed = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, res, LlvmType::Ptr);
        let bits = fw.fresh_reg("sr.p2i");
        fw.emit(&format!("{bits} = ptrtoint ptr {} to i64", boxed.repr));
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %cur) {{\n{fw}}}"
        ));
        name
    }

    fn emit_syncref_extract_pair(
        &mut self,
        fw: &mut FuncWriter,
        pair: &LlvmVal,
    ) -> (LlvmVal, LlvmVal) {
        if let LlvmType::Agg(pid) = pair.ty {
            let a = emit_extract_unboxed_field(self.catalog, fw, pair, pid, 0, 0);
            let b = emit_extract_unboxed_field(self.catalog, fw, pair, pid, 0, 1);
            if self.catalog.is_managed(a.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, fw, &a);
            }
            if self.catalog.is_managed(b.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, fw, &b);
            }
            emit_release_val(self.catalog, self.mw, self.rt, fw, pair);
            (a, b)
        } else {
            let fts = [LlvmType::Ptr, LlvmType::Ptr];
            let a = self
                .rt
                .emit_load_aggregate_field(fw, self.catalog, pair, &fts, 0);
            let b = self
                .rt
                .emit_load_aggregate_field(fw, self.catalog, pair, &fts, 1);
            emit_retain_val(self.catalog, self.mw, self.rt, fw, &a);
            emit_retain_val(self.catalog, self.mw, self.rt, fw, &b);
            emit_release_val(self.catalog, self.mw, self.rt, fw, pair);
            (a, b)
        }
    }

    /// Emits a `modify_box` trampoline. `kind`:
    /// `0` = `modify` (`a -> (b, a)`),
    /// `1` = `updateSome` (`a -> Option a`, ret null),
    /// `2` = `getAndUpdateSome` (`a -> Option a`, ret old),
    /// `3` = `updateSomeAndGet` (`a -> Option a`, ret final),
    /// `4` = `modifySome` (`a -> (b, Option a)`).
    fn emit_syncref_modify_tramp(&mut self, cb_p: LlvmType, cb_r: LlvmType, kind: u8) -> String {
        let name = self.fresh_tramp_name("sr_mod", "<syncref:mod>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cur_v = LlvmVal::new(LlvmType::Ptr, "%cur");
        if matches!(kind, 2 | 3) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &cur_v);
        }
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, cur_v.clone(), cb_p);
        let res = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            cb_r,
        );
        match kind {
            0 => {
                let (b, next_a) = self.emit_syncref_extract_pair(&mut fw, &res);
                let bp = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b, LlvmType::Ptr);
                let ap = coerce_in_fw(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut fw,
                    next_a,
                    LlvmType::Ptr,
                );
                fw.emit(&format!("store ptr {}, ptr %ret_out", bp.repr));
                fw.emit(&format!("store ptr {}, ptr %next_out", ap.repr));
                fw.emit("store i32 1, ptr %has_next");
                fw.emit_term("ret void");
            }
            1..=3 => {
                let l_some = fw.fresh_label("srm.some");
                let l_none = fw.fresh_label("srm.none");
                let inner = self.emit_seq_branch_option(&mut fw, &res, &l_some, &l_none);
                let vp = coerce_in_fw(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut fw,
                    inner,
                    LlvmType::Ptr,
                );
                fw.emit(&format!("store ptr {}, ptr %next_out", vp.repr));
                fw.emit("store i32 1, ptr %has_next");
                if kind == 1 {
                    fw.emit("store ptr null, ptr %ret_out");
                } else if kind == 2 {
                    fw.emit("store ptr %cur, ptr %ret_out");
                } else {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &cur_v);
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &vp);
                    fw.emit(&format!("store ptr {}, ptr %ret_out", vp.repr));
                }
                fw.emit_term("ret void");
                fw.start_block(&l_none);
                emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &res);
                fw.emit("store i32 0, ptr %has_next");
                if kind == 1 {
                    fw.emit("store ptr null, ptr %ret_out");
                } else {
                    fw.emit("store ptr %cur, ptr %ret_out");
                }
                fw.emit_term("ret void");
            }
            _ => {
                let (b, opt_a) = self.emit_syncref_extract_pair(&mut fw, &res);
                let bp = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b, LlvmType::Ptr);
                fw.emit(&format!("store ptr {}, ptr %ret_out", bp.repr));
                let l_some = fw.fresh_label("srm.some");
                let l_none = fw.fresh_label("srm.none");
                let inner = self.emit_seq_branch_option(&mut fw, &opt_a, &l_some, &l_none);
                let vp = coerce_in_fw(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut fw,
                    inner,
                    LlvmType::Ptr,
                );
                fw.emit(&format!("store ptr {}, ptr %next_out", vp.repr));
                fw.emit("store i32 1, ptr %has_next");
                fw.emit_term("ret void");
                fw.start_block(&l_none);
                emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &opt_a);
                fw.emit("store i32 0, ptr %has_next");
                fw.emit_term("ret void");
            }
        }
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, ptr %cur, ptr %ret_out, ptr %next_out, ptr %has_next) {{\n{fw}}}"
        ));
        name
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all flick:SynchronizedRef foreign operations"
    )]
    pub(super) fn try_lower_syncref_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:SynchronizedRef" {
            return Ok(None);
        }
        self.ensure_posix_par(whole.span)?;
        self.require_syncref_decls();
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match fname {
            "make" if evaled.len() == 1 => {
                let v = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("sr.mk");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_par_syncref_make(ptr {})",
                    v.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            "get" if evaled.len() == 1 => {
                let sr = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let v = self.fw.fresh_reg("sr.gt");
                self.fw.emit(&format!(
                    "{v} = call ptr @flick_par_syncref_get(ptr {})",
                    sr.repr
                ));
                Ok(Some(self.coerce(LlvmVal::new(LlvmType::Ptr, v), ret_ty)))
            }
            "set" | "getAndSet" | "setAndGet" if evaled.len() == 2 => {
                let nv = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sr = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let ret_new = i32::from(fname == "setAndGet");
                let out = self.fw.fresh_reg("sr.sw");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_syncref_swap(ptr {}, ptr {}, i32 {ret_new})",
                    sr.repr, nv.repr
                ));
                let ov = LlvmVal::new(LlvmType::Ptr, out);
                if fname == "set" {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ov);
                    Ok(Some(LlvmVal::unit()))
                } else {
                    Ok(Some(self.coerce(ov, ret_ty)))
                }
            }
            "update" | "updateEffect" | "getAndUpdate" | "getAndUpdateEffect" | "updateAndGet"
            | "updateAndGetEffect"
                if evaled.len() == 2 =>
            {
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sr = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let elem_ty = collection_item_type(raw_args[1].ty.as_ref())
                    .map_or(LlvmType::Ptr, |t| {
                        self.catalog.resolve_type(self.program, t)
                    });
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], elem_ty, elem_ty);
                let tr = self.emit_syncref_unary_tramp(cb_p, cb_r);
                let mode = if fname.starts_with("getAnd") {
                    1
                } else if fname.starts_with("updateAnd") {
                    2
                } else {
                    0
                };
                let out = self.fw.fresh_reg("sr.ap");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_syncref_apply(ptr {}, ptr @{tr}, ptr {}, i32 {mode})",
                    sr.repr, f.repr
                ));
                if mode == 0 {
                    Ok(Some(LlvmVal::unit()))
                } else {
                    Ok(Some(self.coerce(LlvmVal::new(LlvmType::Ptr, out), ret_ty)))
                }
            }
            "modify"
            | "modifyEffect"
            | "updateSome"
            | "updateSomeEffect"
            | "getAndUpdateSome"
            | "getAndUpdateSomeEffect"
            | "updateSomeAndGet"
            | "updateSomeAndGetEffect"
            | "modifySome"
            | "modifySomeEffect"
                if evaled.len() == 2 =>
            {
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let sr = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let elem_ty = collection_item_type(raw_args[1].ty.as_ref())
                    .map_or(LlvmType::Ptr, |t| {
                        self.catalog.resolve_type(self.program, t)
                    });
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], elem_ty, LlvmType::Ptr);
                let kind = match fname {
                    "modify" | "modifyEffect" => 0,
                    "updateSome" | "updateSomeEffect" => 1,
                    "getAndUpdateSome" | "getAndUpdateSomeEffect" => 2,
                    "updateSomeAndGet" | "updateSomeAndGetEffect" => 3,
                    _ => 4,
                };
                let tr = self.emit_syncref_modify_tramp(cb_p, cb_r, kind);
                let out = self.fw.fresh_reg("sr.md");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_syncref_modify_box(ptr {}, ptr @{tr}, ptr {})",
                    sr.repr, f.repr
                ));
                if kind == 1 {
                    Ok(Some(LlvmVal::unit()))
                } else {
                    Ok(Some(self.coerce(LlvmVal::new(LlvmType::Ptr, out), ret_ty)))
                }
            }
            _ => Ok(None),
        }
    }
}
