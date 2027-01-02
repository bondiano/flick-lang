//! `NonEmpty`, `Redacted`, and shared ADT/record helpers for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::collections::{
    collection_elem_layout, collection_item_type, emit_array_element_load, emit_array_element_store,
};
use super::collections_agg::emit_array_new_layout;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag, emit_unbox_value};

impl FnLower<'_> {
    /// Extracts a named field from either an unboxed record `Agg` or a boxed/dict record `Ptr`.
    pub(super) fn extract_named_record_field(
        &mut self,
        rec: &LlvmVal,
        label: &str,
        sorted_idx: usize,
        target_ty: LlvmType,
    ) -> LlvmVal {
        if let LlvmType::Agg(agg_id) = rec.ty {
            let idx = self
                .catalog
                .get(agg_id)
                .record_labels
                .as_ref()
                .and_then(|ls| ls.iter().position(|l| l == label))
                .unwrap_or(sorted_idx);
            let out = emit_extract_unboxed_field(self.catalog, &mut self.fw, rec, agg_id, 0, idx);
            if self.catalog.is_managed(out.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &out);
            }
            return self.coerce(out, target_ty);
        }
        self.emit_dict_record_get(rec, label, sorted_idx, target_ty)
    }

    /// Tests whether `adt_val` has `ctor_tag` (`i1`).
    pub(super) fn emit_adt_has_tag(&mut self, adt_val: &LlvmVal, ctor_tag: u32) -> LlvmVal {
        if let LlvmType::Agg(agg_id) = adt_val.ty {
            return emit_test_unboxed_tag(self.catalog, &mut self.fw, adt_val, agg_id, ctor_tag);
        }
        let tag = self.rt.emit_load_ctor_tag(&mut self.fw, adt_val);
        let eq = self.fw.fresh_reg("adt.istag");
        self.fw
            .emit(&format!("{eq} = icmp eq i32 {}, {ctor_tag}", tag.repr));
        LlvmVal::new(LlvmType::I1, eq)
    }

    /// Extracts field 0 of a single-payload ADT (`Option`/`Result`) as an owned value of `field_ty`.
    pub(super) fn emit_adt_payload_owned(
        &mut self,
        adt_val: &LlvmVal,
        ctor_tag: u32,
        field_ty: LlvmType,
    ) -> LlvmVal {
        if let LlvmType::Agg(agg_id) = adt_val.ty {
            let v = emit_extract_unboxed_field(
                self.catalog,
                &mut self.fw,
                adt_val,
                agg_id,
                ctor_tag,
                0,
            );
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            return self.coerce(v, field_ty);
        }
        let raw = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            adt_val,
            &[LlvmType::Ptr],
            0,
        );
        if field_ty == LlvmType::Ptr {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
            return raw;
        }
        emit_unbox_value(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &raw,
            field_ty,
            false,
        )
    }

    pub(super) fn emit_cond_phi(
        &mut self,
        cond_reg: &str,
        out_ty: LlvmType,
        pfx: &str,
        on_true: impl FnOnce(&mut Self) -> LlvmVal,
        on_false: impl FnOnce(&mut Self) -> LlvmVal,
    ) -> LlvmVal {
        let lbl_true = self.fw.fresh_label(&format!("{pfx}.t"));
        let lbl_false = self.fw.fresh_label(&format!("{pfx}.f"));
        let lbl_join = self.fw.fresh_label(&format!("{pfx}.j"));
        self.fw.emit_term(&format!(
            "br i1 {cond_reg}, label %{lbl_true}, label %{lbl_false}"
        ));
        self.fw.start_block(&lbl_true);
        let tv = on_true(self);
        let tc = self.coerce(tv, out_ty);
        let tb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));
        self.fw.start_block(&lbl_false);
        let fv = on_false(self);
        let fc = self.coerce(fv, out_ty);
        let fb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));
        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg(&format!("{pfx}.res"));
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{tb} ], [ {}, %{fb} ]",
            out_ty.ir_name(),
            tc.repr,
            fc.repr
        ));
        LlvmVal::new(out_ty, out)
    }

    /// Dispatches `NonEmpty`, `Redacted`, `flick:Result`, and `Duration` kernels.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches NonEmpty, Redacted, flick:Result, and Duration kernels"
    )]
    pub(super) fn try_lower_std_data_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        if let Some(val) = self.try_lower_duration_foreign(fmod, fname, evaled, whole) {
            return Some(val);
        }
        let ret_ty = whole.ty.as_ref();
        let ret_llvm = llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, ret_ty);
        match (fmod, fname) {
            ("flick:rt", "nonEmptyFromList") if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let xs = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let len = self.fw.fresh_reg("ne.len");
                let pos = self.fw.fresh_reg("ne.pos");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_array_len(ptr {})",
                    xs.repr
                ));
                self.fw.emit(&format!("{pos} = icmp sgt i32 {len}, 0"));
                Some(self.emit_cond_phi(
                    &pos,
                    ret_llvm,
                    "nefl",
                    |this| this.emit_option_some(xs.clone(), ret_ty),
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &xs);
                        this.emit_option_none(ret_ty)
                    },
                ))
            }
            ("flick:rt", "listSingleton") if evaled.len() == 1 => {
                let elem_ref = collection_item_type(ret_ty);
                let (ety, esz, ekind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let arr_reg = emit_array_new_layout(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    "1",
                    "1",
                    ety,
                    esz,
                    ekind,
                    TAG_LIST,
                    "lsing",
                );
                let arr = LlvmVal::new(LlvmType::Ptr, arr_reg);
                emit_array_element_store(
                    self,
                    &arr,
                    &LlvmVal::new(LlvmType::I32, "0"),
                    evaled[0].clone(),
                    ety,
                    esz,
                    ekind,
                );
                Some(arr)
            }
            ("flick:rt", "nonEmptyCons") if evaled.len() == 2 => {
                let tail = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let elem_ref = collection_item_type(raw_args[1].ty.as_ref())
                    .or_else(|| collection_item_type(ret_ty));
                let (ety, esz, ekind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let head_reg = emit_array_new_layout(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    "1",
                    "1",
                    ety,
                    esz,
                    ekind,
                    TAG_LIST,
                    "nehd",
                );
                let head_arr = LlvmVal::new(LlvmType::Ptr, head_reg);
                emit_array_element_store(
                    self,
                    &head_arr,
                    &LlvmVal::new(LlvmType::I32, "0"),
                    evaled[0].clone(),
                    ety,
                    esz,
                    ekind,
                );
                let out = self.fw.fresh_reg("necons");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_array_concat(ptr {}, ptr {})",
                    head_arr.repr, tail.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &head_arr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tail);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            ("flick:rt", "nonEmptyHead") if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let xs = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let elem_ref = collection_item_type(raw_args[0].ty.as_ref());
                let (ety, esz, ekind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let elem = emit_array_element_load(
                    self,
                    &xs,
                    &LlvmVal::new(LlvmType::I32, "0"),
                    ety,
                    esz,
                    ekind,
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
                Some(self.coerce(elem, ret_llvm))
            }
            ("flick:rt", "redactedMake" | "redactedReveal") if evaled.len() == 1 => {
                Some(self.coerce(evaled[0].clone(), ret_llvm))
            }
            ("flick:Result", _) => self.lower_result_foreign(fname, evaled, raw_args, whole),
            _ => None,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "lowers short-circuiting Result.all list loop with exact element layout"
    )]
    pub(super) fn lower_result_all(
        &mut self,
        xs_raw: &LlvmVal,
        xs_ty: Option<&TypeRef>,
        ret_ty: Option<&TypeRef>,
        ret_llvm: LlvmType,
    ) -> LlvmVal {
        fn named_arg(ty: Option<&TypeRef>, idx: usize) -> Option<&TypeRef> {
            match ty.map(|t| &**t) {
                Some(IrType::Named { args, .. }) => args.get(idx),
                _ => None,
            }
        }
        let ok_tag = self.result_ctor_tag("Ok").unwrap_or(0);
        let err_tag = self.result_ctor_tag("Err").unwrap_or(1);
        let xs = self.coerce(xs_raw.clone(), LlvmType::Ptr);
        let (in_ty, in_sz, in_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            collection_item_type(xs_ty),
            self.rt.profile.pointer_bits,
        );
        let (out_ty, out_sz, out_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            collection_item_type(named_arg(ret_ty, 1)),
            self.rt.profile.pointer_bits,
        );
        let err_llvm = named_arg(ret_ty, 0).map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let len = self.fw.fresh_reg("rall.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            xs.repr
        ));
        let dst_reg = emit_array_new_layout(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &len,
            &len,
            out_ty,
            out_sz,
            out_kind,
            TAG_LIST,
            "rall.dst",
        );
        let dst = LlvmVal::new(LlvmType::Ptr, dst_reg);
        self.mw.declare_extern(
            "flick_array_set_len",
            "declare void @flick_array_set_len(ptr, i32) nounwind",
        );
        self.fw.emit(&format!(
            "call void @flick_array_set_len(ptr {}, i32 0)",
            dst.repr
        ));
        let idx_slot = self.fw.fresh_reg("rall.i");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let lbl_head = self.fw.fresh_label("rall.hd");
        let lbl_body = self.fw.fresh_label("rall.bd");
        let lbl_ok = self.fw.fresh_label("rall.ok");
        let lbl_err = self.fw.fresh_label("rall.er");
        let lbl_done = self.fw.fresh_label("rall.dn");
        let lbl_join = self.fw.fresh_label("rall.jn");
        self.fw.emit_term(&format!("br label %{lbl_head}"));

        self.fw.start_block(&lbl_head);
        let iv = self.fw.fresh_reg("rall.iv");
        let cmp = self.fw.fresh_reg("rall.cmp");
        self.fw.emit(&format!("{iv} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{cmp} = icmp slt i32 {iv}, {len}"));
        self.fw.emit_term(&format!(
            "br i1 {cmp}, label %{lbl_body}, label %{lbl_done}"
        ));

        self.fw.start_block(&lbl_body);
        let iv_val = LlvmVal::new(LlvmType::I32, iv.clone());
        let item = emit_array_element_load(self, &xs, &iv_val, in_ty, in_sz, in_kind);
        let is_ok = self.emit_adt_has_tag(&item, ok_tag);
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_ok}, label %{lbl_err}",
            is_ok.repr
        ));

        self.fw.start_block(&lbl_ok);
        let xv = self.emit_adt_payload_owned(&item, ok_tag, out_ty);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &item);
        let nx = self.fw.fresh_reg("rall.nx");
        self.fw.emit(&format!("{nx} = add i32 {iv}, 1"));
        self.fw.emit(&format!(
            "call void @flick_array_set_len(ptr {}, i32 {nx})",
            dst.repr
        ));
        emit_array_element_store(self, &dst, &iv_val, xv, out_ty, out_sz, out_kind);
        self.fw.emit(&format!("store i32 {nx}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_head}"));

        self.fw.start_block(&lbl_err);
        let ev = self.emit_adt_payload_owned(&item, err_tag, err_llvm);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &item);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dst);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        let er_res = self.emit_result_ctor("Err", err_tag, ev, ret_ty);
        let er_c = self.coerce(er_res, ret_llvm);
        let er_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_done);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &xs);
        let ok_res = self.emit_result_ctor("Ok", ok_tag, dst, ret_ty);
        let ok_c = self.coerce(ok_res, ret_llvm);
        let ok_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_join}"));

        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("rall.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{ok_blk} ], [ {}, %{er_blk} ]",
            ret_llvm.ir_name(),
            ok_c.repr,
            er_c.repr
        ));
        LlvmVal::new(ret_llvm, out)
    }
}
