//! Row-polymorphic `Record.*` kernel lowering (`recordGet`, `recordExtend`,
//! `recordRemove`, `recordProject`, `recordMergeDisjoint`, `recordLabels`).

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind};
use flick_ir::Lit;

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::record_dict::resolve_record_shape;
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn require_record_row_decls(&mut self) {
        self.require_ro_dict_decls();
        for (sym, decl) in [
            (
                "flick_rec_get_utf16",
                "declare ptr @flick_rec_get_utf16(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_rec_extend_utf16",
                "declare noalias ptr @flick_rec_extend_utf16(ptr nocapture readonly, ptr, ptr) nounwind",
            ),
            (
                "flick_rec_remove_utf16",
                "declare noalias ptr @flick_rec_remove_utf16(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_rec_merge_any",
                "declare noalias ptr @flick_rec_merge_any(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_rec_sorted_keys_dict",
                "declare noalias ptr @flick_rec_sorted_keys_dict(ptr nocapture readonly) nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    /// Lowers row-polymorphic `Record.*` intrinsics (`recordGet`, `recordExtend`,
    /// `recordRemove`, `recordProject`, `recordMergeDisjoint`, `recordLabels`).
    #[expect(
        clippy::too_many_lines,
        clippy::too_many_arguments,
        reason = "dispatches all 6 row-polymorphic Record.* primitives with unboxed/dict interop"
    )]
    pub(super) fn try_lower_record_row_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        dicts: &[SpecDict],
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" {
            return Ok(None);
        }
        if !matches!(
            fname,
            "recordGet"
                | "recordExtend"
                | "recordRemove"
                | "recordProject"
                | "recordMergeDisjoint"
                | "recordLabels"
        ) {
            return Ok(None);
        }
        self.require_record_row_decls();
        let ret_ty = super::types::llvm_type_of_rep_unboxed(
            self.program,
            self.catalog,
            &whole.rep,
            whole.ty.as_ref(),
        );
        let finish_rec = |this: &mut Self, dict_reg: String| -> LlvmVal {
            let dval = LlvmVal::new(LlvmType::Ptr, dict_reg);
            if !this.is_fallback_abi()
                && let Some(ty) = whole.ty.as_ref()
            {
                let u = this.emit_unbox_large_agg_if_needed(dval, ty);
                return this.coerce(u, ret_ty);
            }
            this.coerce(dval, ret_ty)
        };
        match fname {
            "recordGet" if evaled.len() == 2 => {
                let lbl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                if let Some(rty) = raw_args[1].ty.as_ref()
                    && let Some(layout) = super::storage_layout::storage_layout_of(rty)
                    && layout.tail.is_none()
                {
                    let rec = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                    let field_names: Vec<String> =
                        layout.fields.iter().map(|(n, _)| n.clone()).collect();
                    let is_atomic = super::storage_layout::is_atomic_record_layout(Some(rty));
                    let lbl_inner = super::kernel_list::strip_wrappers(raw_args[0]);
                    let static_lbl = match &lbl_inner.kind {
                        SpecExprKind::Label(s) | SpecExprKind::Lit(Lit::String(s)) => {
                            Some(s.as_str())
                        }
                        _ => None,
                    };
                    if let Some(name) = static_lbl
                        && let Ok((slot_idx, fty_ref)) = super::storage_layout::local_record_slot(
                            Some(rty),
                            name,
                            false,
                            whole.span,
                        )
                    {
                        self.rt.require_array(self.mw);
                        let loaded = if is_atomic {
                            self.lower_atomic_record_load(&rec, Some(rty), name, whole.span)?
                        } else {
                            let target_ty = self.catalog.resolve_type(self.program, &fty_ref);
                            self.load_local_record_slot(&rec, Some(rty), slot_idx, target_ty)
                        };
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lbl);
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                        return Ok(Some(self.coerce(loaded, ret_ty)));
                    }
                    self.rt.require_array(self.mw);
                    let res_slot = self.fw.fresh_reg("rrow.ms");
                    self.fw.emit_alloca(&res_slot, &ret_ty.ir_name());
                    self.fw.emit(&format!(
                        "store {} {}, ptr {res_slot}",
                        ret_ty.ir_name(),
                        ret_ty.zero_lit()
                    ));
                    let l_done = self.fw.fresh_label("rrow.mdone");
                    for name in &field_names {
                        let Ok((slot_idx, fty_ref)) = super::storage_layout::local_record_slot(
                            Some(rty),
                            name,
                            false,
                            whole.span,
                        ) else {
                            continue;
                        };
                        let lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, name);
                        let eq = self
                            .rt
                            .emit_utf16_eq(self.mw, &mut self.fw, &lbl, &lit, false);
                        let l_hit = self.fw.fresh_label("rrow.mhit");
                        let l_nx = self.fw.fresh_label("rrow.mnx");
                        self.fw.emit_term(&format!(
                            "br i1 {}, label %{l_hit}, label %{l_nx}",
                            eq.repr
                        ));
                        self.fw.start_block(&l_hit);
                        let loaded = if is_atomic {
                            self.lower_atomic_record_load(&rec, Some(rty), name, whole.span)?
                        } else {
                            let target_ty = self.catalog.resolve_type(self.program, &fty_ref);
                            self.load_local_record_slot(&rec, Some(rty), slot_idx, target_ty)
                        };
                        let coerced = self.coerce(loaded, ret_ty);
                        self.fw.emit(&format!(
                            "store {} {}, ptr {res_slot}",
                            ret_ty.ir_name(),
                            coerced.repr
                        ));
                        self.fw.emit_term(&format!("br label %{l_done}"));
                        self.fw.start_block(&l_nx);
                    }
                    self.fw.emit_term(&format!("br label %{l_done}"));
                    self.fw.start_block(&l_done);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lbl);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                    let out = self.fw.fresh_reg("rrow.mv");
                    self.fw.emit(&format!(
                        "{out} = load {}, ptr {res_slot}",
                        ret_ty.ir_name()
                    ));
                    return Ok(Some(LlvmVal::new(ret_ty, out)));
                }
                let rec =
                    self.emit_box_large_agg_if_needed(evaled[1].clone(), raw_args[1].ty.as_ref());
                let raw = self.fw.fresh_reg("rrow.g");
                self.fw.emit(&format!(
                    "{raw} = call ptr @flick_rec_get_utf16(ptr {}, ptr {})",
                    rec.repr, lbl.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lbl);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                let val = LlvmVal::new(LlvmType::Ptr, raw);
                let out = if !self.is_fallback_abi()
                    && let Some(ty) = whole.ty.as_ref()
                {
                    let u = self.emit_unbox_boundary_field(val, ty);
                    self.coerce(u, ret_ty)
                } else {
                    self.coerce(val, ret_ty)
                };
                Ok(Some(out))
            }
            "recordExtend" if evaled.len() == 3 => {
                let lbl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let val =
                    self.emit_box_large_agg_if_needed(evaled[1].clone(), raw_args[1].ty.as_ref());
                let rec =
                    self.emit_box_large_agg_if_needed(evaled[2].clone(), raw_args[2].ty.as_ref());
                let out = self.fw.fresh_reg("rrow.ext");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_rec_extend_utf16(ptr {}, ptr {}, ptr {})",
                    rec.repr, lbl.repr, val.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lbl);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                Ok(Some(finish_rec(self, out)))
            }
            "recordRemove" if evaled.len() == 2 => {
                let lbl = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let rec =
                    self.emit_box_large_agg_if_needed(evaled[1].clone(), raw_args[1].ty.as_ref());
                let out = self.fw.fresh_reg("rrow.rem");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_rec_remove_utf16(ptr {}, ptr {})",
                    rec.repr, lbl.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lbl);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                Ok(Some(finish_rec(self, out)))
            }
            "recordMergeDisjoint" if evaled.len() == 2 => {
                let a =
                    self.emit_box_large_agg_if_needed(evaled[0].clone(), raw_args[0].ty.as_ref());
                let b =
                    self.emit_box_large_agg_if_needed(evaled[1].clone(), raw_args[1].ty.as_ref());
                let out = self.fw.fresh_reg("rrow.mrg");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_rec_merge_any(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                Ok(Some(finish_rec(self, out)))
            }
            "recordProject" if evaled.len() == 1 || evaled.len() == 2 => {
                let rec_idx = evaled.len() - 1;
                let rec = self.emit_box_large_agg_if_needed(
                    evaled[rec_idx].clone(),
                    raw_args[rec_idx].ty.as_ref(),
                );
                if let Some((fields, false)) =
                    resolve_record_shape(self.program, &self.catalog.index, whole.ty.as_ref())
                {
                    let d = self.fw.fresh_reg("rrow.pd");
                    self.fw.emit(&format!(
                        "{d} = call ptr @flick_dict_new(i32 {})",
                        fields.len()
                    ));
                    for (idx, (label, _)) in fields.iter().enumerate() {
                        let kptr = self.intern_cstr(label);
                        let fv = self.fw.fresh_reg("rrow.pf");
                        self.fw.emit(&format!(
                            "{fv} = call ptr @flick_record_get_ptr(ptr {}, ptr {kptr}, i32 {idx})",
                            rec.repr
                        ));
                        self.fw.emit(&format!(
                            "call void @flick_dict_set(ptr {d}, ptr {kptr}, ptr {fv})"
                        ));
                        emit_release_val(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &LlvmVal::new(LlvmType::Ptr, fv),
                        );
                    }
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                    return Ok(Some(finish_rec(self, d)));
                }
                let labels_list = if evaled.len() == 2 {
                    self.coerce(evaled[0].clone(), LlvmType::Ptr)
                } else if let Some(d0) = dicts.first() {
                    self.lower_spec_dict(d0, live_after, whole.span)?
                } else {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                    let empty = self.fw.fresh_reg("rrow.pe");
                    self.fw
                        .emit(&format!("{empty} = call ptr @flick_dict_ro_new(i32 0)"));
                    return Ok(Some(finish_rec(self, empty)));
                };
                let n = self.fw.fresh_reg("rrow.pn");
                self.fw.emit(&format!(
                    "{n} = call i32 @flick_array_len(ptr {})",
                    labels_list.repr
                ));
                let d = self.fw.fresh_reg("rrow.pd");
                self.fw
                    .emit(&format!("{d} = call ptr @flick_dict_ro_new(i32 {n})"));
                self.emit_ro_idx_loop(&n, |this, i| {
                    let k = this.fw.fresh_reg("rrow.pk");
                    this.fw.emit(&format!(
                        "{k} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {i})",
                        labels_list.repr
                    ));
                    let v = this.fw.fresh_reg("rrow.pv");
                    this.fw.emit(&format!(
                        "{v} = call ptr @flick_rec_get_utf16(ptr {}, ptr {k})",
                        rec.repr
                    ));
                    this.fw.emit(&format!(
                        "call void @flick_dict_ro_set(ptr {d}, ptr {k}, ptr {v})"
                    ));
                    emit_release_val(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &LlvmVal::new(LlvmType::Ptr, v),
                    );
                    emit_release_val(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &LlvmVal::new(LlvmType::Ptr, k),
                    );
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &labels_list);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                let sorted = self.fw.fresh_reg("rrow.ps");
                self.fw.emit(&format!(
                    "{sorted} = call ptr @flick_rec_sorted_keys_dict(ptr {d})"
                ));
                emit_release_val(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, d),
                );
                Ok(Some(finish_rec(self, sorted)))
            }
            "recordLabels" if evaled.len() == 1 => {
                let rec =
                    self.emit_box_large_agg_if_needed(evaled[0].clone(), raw_args[0].ty.as_ref());
                let sorted = self.fw.fresh_reg("rrow.sd");
                self.fw.emit(&format!(
                    "{sorted} = call ptr @flick_rec_sorted_keys_dict(ptr {})",
                    rec.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                let n = self.fw.fresh_reg("rrow.ln");
                self.fw
                    .emit(&format!("{n} = call i32 @flick_dict_ro_len(ptr {sorted})"));
                let ptr_sz = u32::from(self.rt.profile.pointer_bits) / 8;
                let arr = self.emit_array_new_for_layout(
                    &n,
                    &n,
                    LlvmType::Ptr,
                    ptr_sz,
                    1,
                    TAG_LIST,
                    "rrow.la",
                );
                let arr_v = LlvmVal::new(LlvmType::Ptr, arr);
                self.emit_ro_idx_loop(&n, |this, i| {
                    let k = this.fw.fresh_reg("rrow.lk");
                    this.fw.emit(&format!(
                        "{k} = call ptr @flick_dict_ro_key_at(ptr {sorted}, i32 {i})"
                    ));
                    this.fw.emit(&format!(
                        "call void @flick_array_store_ptr(ptr {}, i32 {i}, ptr {k})",
                        arr_v.repr
                    ));
                });
                emit_release_val(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, sorted),
                );
                Ok(Some(arr_v))
            }
            _ => Ok(None),
        }
    }
}
