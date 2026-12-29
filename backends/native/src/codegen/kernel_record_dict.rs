//! Freestanding `Record.ReadonlyRecord` (`flick:Record`, `flick:Struct`)
//! dictionary kernel lowering for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::collections::{
    collection_elem_layout, collection_item_type, emit_array_element_load, emit_array_element_store,
};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn require_ro_dict_decls(&mut self) {
        self.rt.require_dict(self.mw);
        self.rt.require_array(self.mw);
        for (sym, decl) in [
            (
                "flick_dict_ro_new",
                "declare noalias ptr @flick_dict_ro_new(i32) nounwind",
            ),
            (
                "flick_dict_ro_set",
                "declare void @flick_dict_ro_set(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_dict_ro_clone_set",
                "declare noalias ptr @flick_dict_ro_clone_set(ptr nocapture readonly, ptr, ptr) nounwind",
            ),
            (
                "flick_dict_ro_clone_remove",
                "declare noalias ptr @flick_dict_ro_clone_remove(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dict_ro_len",
                "declare i32 @flick_dict_ro_len(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dict_ro_has",
                "declare i32 @flick_dict_ro_has(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dict_ro_get",
                "declare ptr @flick_dict_ro_get(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dict_ro_key_at",
                "declare ptr @flick_dict_ro_key_at(ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_dict_ro_val_at",
                "declare ptr @flick_dict_ro_val_at(ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_dict_ro_diff",
                "declare noalias ptr @flick_dict_ro_diff(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches core ReadonlyRecord constructors and lookup kernels"
    )]
    pub(super) fn try_lower_record_dict_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        if fmod == "flick:Struct" && fname == "Record" && evaled.len() == 2 {
            self.require_ro_dict_decls();
            let ks = self.coerce(evaled[0].clone(), LlvmType::Ptr);
            let v_box = self.ro_box_if_needed(&evaled[1]);
            let len = self.fw.fresh_reg("rfk.n");
            self.fw.emit(&format!(
                "{len} = call i32 @flick_array_len(ptr {})",
                ks.repr
            ));
            let dict = self.fw.fresh_reg("rfk.d");
            self.fw
                .emit(&format!("{dict} = call ptr @flick_dict_ro_new(i32 {len})"));
            self.emit_ro_idx_loop(&len, |this, i| {
                let k = this.fw.fresh_reg("rfk.k");
                this.fw.emit(&format!(
                    "{k} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {i})",
                    ks.repr
                ));
                this.fw.emit(&format!(
                    "call void @flick_dict_ro_set(ptr {dict}, ptr {k}, ptr {})",
                    v_box.repr
                ));
                emit_release_val(
                    this.catalog,
                    this.mw,
                    this.rt,
                    &mut this.fw,
                    &LlvmVal::new(LlvmType::Ptr, k),
                );
            });
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ks);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v_box);
            return Some(LlvmVal::new(LlvmType::Ptr, dict));
        }
        if fmod != "flick:Record" {
            return None;
        }
        self.require_ro_dict_decls();
        match fname {
            "empty" if evaled.len() <= 1 => {
                let out = self.fw.fresh_reg("ro.emp");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_dict_ro_new(i32 0)"));
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "isEmptyReadonlyRecord" | "size" if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let n = self.fw.fresh_reg("ro.n");
                self.fw.emit(&format!(
                    "{n} = call i32 @flick_dict_ro_len(ptr {})",
                    d.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                if fname == "size" {
                    Some(LlvmVal::new(LlvmType::I32, n))
                } else {
                    let b = self.fw.fresh_reg("ro.ie");
                    self.fw.emit(&format!("{b} = icmp eq i32 {n}, 0"));
                    Some(LlvmVal::new(LlvmType::I1, b))
                }
            }
            "singleton" if evaled.len() == 2 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let v = self.ro_box_if_needed(&evaled[1]);
                let d = self.fw.fresh_reg("ro.sg");
                self.fw
                    .emit(&format!("{d} = call ptr @flick_dict_ro_new(i32 1)"));
                self.fw.emit(&format!(
                    "call void @flick_dict_ro_set(ptr {d}, ptr {}, ptr {})",
                    k.repr, v.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                Some(LlvmVal::new(LlvmType::Ptr, d))
            }
            "keys" if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let n = self.fw.fresh_reg("rok.n");
                self.fw.emit(&format!(
                    "{n} = call i32 @flick_dict_ro_len(ptr {})",
                    d.repr
                ));
                let ptr_sz = u32::from(self.rt.profile.pointer_bits) / 8;
                let arr = self.emit_array_new_for_layout(
                    &n,
                    &n,
                    LlvmType::Ptr,
                    ptr_sz,
                    1,
                    TAG_LIST,
                    "rok.a",
                );
                let arr_v = LlvmVal::new(LlvmType::Ptr, arr);
                self.emit_ro_idx_loop(&n, |this, i| {
                    let k = this.fw.fresh_reg("rok.k");
                    this.fw.emit(&format!(
                        "{k} = call ptr @flick_dict_ro_key_at(ptr {}, i32 {i})",
                        d.repr
                    ));
                    this.fw.emit(&format!(
                        "call void @flick_array_store_ptr(ptr {}, i32 {i}, ptr {k})",
                        arr_v.repr
                    ));
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(arr_v)
            }
            "values" if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let elem_ref = collection_item_type(ret_ty);
                let (et, es, ek) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let n = self.fw.fresh_reg("rov.n");
                self.fw.emit(&format!(
                    "{n} = call i32 @flick_dict_ro_len(ptr {})",
                    d.repr
                ));
                let arr = self.emit_array_new_for_layout(&n, &n, et, es, ek, TAG_LIST, "rov.a");
                let arr_v = LlvmVal::new(LlvmType::Ptr, arr);
                self.emit_ro_idx_loop(&n, |this, i| {
                    let raw = this.fw.fresh_reg("rov.p");
                    this.fw.emit(&format!(
                        "{raw} = call ptr @flick_dict_ro_val_at(ptr {}, i32 {i})",
                        d.repr
                    ));
                    let v = this.ro_unbox_if_needed(LlvmVal::new(LlvmType::Ptr, raw), et);
                    emit_array_element_store(
                        this,
                        &arr_v,
                        &LlvmVal::new(LlvmType::I32, i.to_owned()),
                        v,
                        et,
                        es,
                        ek,
                    );
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(arr_v)
            }
            "fromEntries" if evaled.len() == 1 => {
                let pairs = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let elem_ref = collection_item_type(raw_args[0].ty.as_ref());
                let (et, es, ek) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let n = self.fw.fresh_reg("rfe.n");
                self.fw.emit(&format!(
                    "{n} = call i32 @flick_array_len(ptr {})",
                    pairs.repr
                ));
                let dict = self.fw.fresh_reg("rfe.d");
                self.fw
                    .emit(&format!("{dict} = call ptr @flick_dict_ro_new(i32 {n})"));
                self.emit_ro_idx_loop(&n, |this, i| {
                    let pair = emit_array_element_load(
                        this,
                        &pairs,
                        &LlvmVal::new(LlvmType::I32, i.to_owned()),
                        et,
                        es,
                        ek,
                    );
                    let (k, v) = this.ro_extract_pair_kv(&pair);
                    let vb = this.ro_box_if_needed(&v);
                    this.fw.emit(&format!(
                        "call void @flick_dict_ro_set(ptr {dict}, ptr {}, ptr {})",
                        k.repr, vb.repr
                    ));
                    emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &k);
                    emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &vb);
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &pairs);
                Some(LlvmVal::new(LlvmType::Ptr, dict))
            }
            "toEntries" if evaled.len() == 1 => {
                let d = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let pair_ref = collection_item_type(ret_ty);
                let (et, es, ek) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    pair_ref,
                    self.rt.profile.pointer_bits,
                );
                let val_ty = self.ro_val_type(raw_args[0].ty.as_ref());
                let n = self.fw.fresh_reg("rte.n");
                self.fw.emit(&format!(
                    "{n} = call i32 @flick_dict_ro_len(ptr {})",
                    d.repr
                ));
                let arr = self.emit_array_new_for_layout(&n, &n, et, es, ek, TAG_LIST, "rte.a");
                let arr_v = LlvmVal::new(LlvmType::Ptr, arr);
                self.emit_ro_idx_loop(&n, |this, i| {
                    let k = this.fw.fresh_reg("rte.k");
                    let vr = this.fw.fresh_reg("rte.v");
                    this.fw.emit(&format!(
                        "{k} = call ptr @flick_dict_ro_key_at(ptr {}, i32 {i})",
                        d.repr
                    ));
                    this.fw.emit(&format!(
                        "{vr} = call ptr @flick_dict_ro_val_at(ptr {}, i32 {i})",
                        d.repr
                    ));
                    let v = this.ro_unbox_if_needed(LlvmVal::new(LlvmType::Ptr, vr), val_ty);
                    let pair = this.emit_pair(LlvmVal::new(LlvmType::Ptr, k), v, pair_ref);
                    emit_array_element_store(
                        this,
                        &arr_v,
                        &LlvmVal::new(LlvmType::I32, i.to_owned()),
                        pair,
                        et,
                        es,
                        ek,
                    );
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(arr_v)
            }
            "has" if evaled.len() == 2 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let h = self.fw.fresh_reg("ro.h");
                let b = self.fw.fresh_reg("ro.hb");
                self.fw.emit(&format!(
                    "{h} = call i32 @flick_dict_ro_has(ptr {}, ptr {})",
                    d.repr, k.repr
                ));
                self.fw.emit(&format!("{b} = icmp ne i32 {h}, 0"));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(LlvmVal::new(LlvmType::I1, b))
            }
            "get" if evaled.len() == 2 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("rog.p");
                let ok = self.fw.fresh_reg("rog.ok");
                self.fw.emit(&format!(
                    "{raw} = call ptr @flick_dict_ro_get(ptr {}, ptr {})",
                    d.repr, k.repr
                ));
                self.fw.emit(&format!("{ok} = icmp ne ptr {raw}, null"));
                let payload_ty = self.option_payload_type(ret_ty);
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    this.ro_unbox_if_needed(LlvmVal::new(LlvmType::Ptr, raw.clone()), payload_ty)
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(out)
            }
            "set" if evaled.len() == 3 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let v = self.ro_box_if_needed(&evaled[1]);
                let d = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ros.d");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dict_ro_clone_set(ptr {}, ptr {}, ptr {})",
                    d.repr, k.repr, v.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "remove" if evaled.len() == 2 => {
                let k = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("ror.d");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dict_ro_clone_remove(ptr {}, ptr {})",
                    d.repr, k.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &k);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &d);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "difference" if evaled.len() == 2 => {
                let that = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let self_d = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("rod.d");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dict_ro_diff(ptr {}, ptr {})",
                    self_d.repr, that.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &that);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &self_d);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            _ => self.try_lower_record_dict_ext_foreign(fname, evaled, raw_args, ret_ty),
        }
    }
}
