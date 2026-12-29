//! Local mutable storage (`storage.local`: `Local` records and `Local.Array`)
//! lowering for the LLVM native backend.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::StorageOp;

use super::CodegenError;
use super::collections::{
    collection_elem_layout, emit_array_element_load, emit_array_element_store,
};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::{TAG_ARRAY, TAG_LIST};
use super::storage_layout::{array_elem_type_from_expr, local_record_slot};
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers `SpecExprKind::Storage` (`storage.local` regions, `Local` records, and `Local.Array`).
    #[expect(
        clippy::too_many_lines,
        reason = "handles all storage.local operations over contiguous C99 array/record buffers"
    )]
    pub(super) fn lower_storage(
        &mut self,
        op: &StorageOp,
        args: &[SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let SpecExprKind::Storage(_, _, Some(request)) = &whole.kind {
            request
                .validate(op)
                .map_err(|why| CodegenError::at(whole.span, why))?;
        }
        if self.rt.profile.kind == super::target::TargetKind::Wasm32
            && matches!(
                op,
                StorageOp::SlotLength
                    | StorageOp::SlotLoad { .. }
                    | StorageOp::SlotStore { .. }
                    | StorageOp::SlotToList { .. }
            )
        {
            return Err(CodegenError::at(
                whole.span,
                "direct Wasm does not support arenas or buffer pools: a pool slot needs the vm, js or go target",
            ));
        }
        if let Some(val) = self.try_lower_dense_storage_access(op, args, whole, live_after)? {
            return Ok(val);
        }
        match (op, args) {
            (StorageOp::Region { .. }, [body]) => {
                self.rt.require_array(self.mw);
                self.fw.emit("call void @flick_local_region_enter()");
                self.local_region_depth += 1;
                let out = self.lower_expr_live(body, live_after)?;
                self.local_region_depth -= 1;
                if !self.fw.terminated {
                    self.fw.emit("call void @flick_local_region_exit()");
                }
                Ok(out)
            }
            (StorageOp::RegionParam { .. } | StorageOp::AtOnce, [body]) => {
                self.lower_expr_live(body, live_after)
            }
            (StorageOp::Alloc { labels, .. }, values) if labels.len() == values.len() => {
                // Store each field in an 8-byte slot inside a `flick_array_t` (using boxed ptrs
                // when any field is managed so drop releases all managed fields automatically).
                let count = u32::try_from(values.len()).unwrap_or(0);
                let mut live_vec = vec![BTreeSet::new(); values.len()];
                let mut acc = live_after.clone();
                for i in (0..values.len()).rev() {
                    live_vec[i].clone_from(&acc);
                    collect_used_locals(&values[i], &self.direct_closures, &mut acc);
                }
                let tmark = self.wasm_temps_mark();
                let mut evaled = Vec::with_capacity(values.len());
                for (v, lv) in values.iter().zip(&live_vec) {
                    let ev = self.lower_expr_live(v, lv)?;
                    self.wasm_push_temp(&ev);
                    evaled.push(ev);
                }
                self.wasm_truncate_temps(tmark);
                let boxed_slots = self.local_record_boxed_slots(whole.ty.as_ref());
                let elem_size = 8u32;
                let elem_kind = u32::from(boxed_slots);
                self.rt.require_array(self.mw);
                let arr = self.fw.fresh_reg("lrec");
                self.fw.emit(&format!(
                    "{arr} = call ptr @flick_array_new(i32 {count}, i32 {count}, i32 {elem_size}, i32 {elem_kind}, i16 {TAG_ARRAY})"
                ));
                let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
                for (label, val) in labels.iter().zip(evaled) {
                    let (slot_idx, fty_ref) =
                        local_record_slot(whole.ty.as_ref(), label, false, whole.span)?;
                    let idx_val = LlvmVal::new(LlvmType::I32, slot_idx.to_string());
                    if boxed_slots {
                        let boxed = self.coerce(val, LlvmType::Ptr);
                        self.fw.emit(&format!(
                            "call void @flick_array_store_ptr(ptr {}, i32 {}, ptr {})",
                            arr_val.repr, idx_val.repr, boxed.repr
                        ));
                    } else {
                        let target_ty = self.catalog.resolve_type(self.program, &fty_ref);
                        let coerced = self.coerce(val, target_ty);
                        let packed = self.pack_scalar_to_i64(coerced);
                        emit_array_element_store(
                            self,
                            &arr_val,
                            &idx_val,
                            packed,
                            LlvmType::I64,
                            elem_size,
                            0,
                        );
                    }
                }
                Ok(arr_val)
            }
            (StorageOp::Load { field, .. }, [receiver]) => {
                let (slot_idx, fty_ref) =
                    local_record_slot(receiver.ty.as_ref(), field, false, whole.span)?;
                let target_ty = self.catalog.resolve_type(self.program, &fty_ref);
                let (rec, rel_rec) = self.borrow_expr(receiver, live_after)?;
                self.rt.require_array(self.mw);
                let out =
                    self.load_local_record_slot(&rec, receiver.ty.as_ref(), slot_idx, target_ty);
                if rel_rec {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                }
                Ok(out)
            }
            (StorageOp::Store { field, .. }, [receiver, value]) => {
                let (slot_idx, fty_ref) =
                    local_record_slot(receiver.ty.as_ref(), field, true, whole.span)?;
                let target_ty = self.catalog.resolve_type(self.program, &fty_ref);
                let mut rec_live = live_after.clone();
                collect_used_locals(value, &self.direct_closures, &mut rec_live);
                let tmark = self.wasm_temps_mark();
                let (rec, rel_rec) = self.borrow_expr(receiver, &rec_live)?;
                if rel_rec {
                    self.wasm_push_temp(&rec);
                }
                let mut val_live = live_after.clone();
                if !rel_rec {
                    collect_used_locals(receiver, &self.direct_closures, &mut val_live);
                }
                let val = self.lower_expr_live(value, &val_live)?;
                self.wasm_truncate_temps(tmark);
                self.rt.require_array(self.mw);
                self.store_local_record_slot(&rec, receiver.ty.as_ref(), slot_idx, val, target_ty);
                if rel_rec {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                } else {
                    self.trim_owned(live_after);
                }
                Ok(LlvmVal::unit())
            }
            (StorageOp::ArrayMake { .. }, [len_expr, init_expr]) => {
                let mut len_live = live_after.clone();
                collect_used_locals(init_expr, &self.direct_closures, &mut len_live);
                let len_raw = self.lower_expr_live(len_expr, &len_live)?;
                let init_val = self.lower_expr_live(init_expr, live_after)?;
                let elem_ref =
                    array_elem_type_from_expr(whole.ty.as_ref()).or(init_expr.ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                self.rt.require_array(self.mw);

                // Clamp negative length to 0.
                let neg = self.fw.fresh_reg("aneg");
                let clen = self.fw.fresh_reg("alen");
                self.fw
                    .emit(&format!("{neg} = icmp slt i32 {}, 0", len_raw.repr));
                self.fw.emit(&format!(
                    "{clen} = select i1 {neg}, i32 0, i32 {}",
                    len_raw.repr
                ));
                let arr = self.emit_array_new_for_layout(
                    &clen, &clen, elem_ty, elem_size, elem_kind, TAG_ARRAY, "arr",
                );
                let arr_val = LlvmVal::new(LlvmType::Ptr, arr);

                // Fill 0..clen with `init_val` (retaining each copy if managed).
                let idx_slot = self.fw.fresh_reg("am.i");
                self.fw.emit_alloca(&idx_slot, "i32");
                self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
                let lbl_c = self.fw.fresh_label("am.cond");
                let lbl_b = self.fw.fresh_label("am.body");
                let lbl_d = self.fw.fresh_label("am.done");
                self.fw.emit_term(&format!("br label %{lbl_c}"));
                self.fw.start_block(&lbl_c);
                let i_reg = self.fw.fresh_reg("am.idx");
                self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
                let cmp = self.fw.fresh_reg("am.cmp");
                self.fw
                    .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {clen}"));
                self.fw
                    .emit_term(&format!("br i1 {cmp}, label %{lbl_b}, label %{lbl_d}"));
                self.fw.start_block(&lbl_b);
                let store_v = if elem_kind == 1 {
                    let boxed = self.coerce(init_val.clone(), LlvmType::Ptr);
                    super::ownership::emit_retain_val(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut self.fw,
                        &boxed,
                    );
                    boxed
                } else {
                    let c = self.coerce(init_val.clone(), elem_ty);
                    if elem_kind == 2 {
                        super::ownership::emit_retain_val(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &c,
                        );
                    }
                    c
                };
                emit_array_element_store(
                    self,
                    &arr_val,
                    &LlvmVal::new(LlvmType::I32, i_reg.clone()),
                    store_v,
                    elem_ty,
                    elem_size,
                    elem_kind,
                );
                let next_i = self.fw.fresh_reg("am.next");
                self.fw.emit(&format!("{next_i} = add nuw i32 {i_reg}, 1"));
                self.fw.emit(&format!("store i32 {next_i}, ptr {idx_slot}"));
                self.fw.emit_term(&format!("br label %{lbl_c}"));
                self.fw.start_block(&lbl_d);
                if self.catalog.is_managed(init_val.ty) {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &init_val);
                }
                Ok(arr_val)
            }
            (StorageOp::ArrayLength | StorageOp::SlotLength, [arr_expr]) => {
                let (arr, rel) = self.borrow_expr(arr_expr, live_after)?;
                self.rt.require_array(self.mw);
                let out = self.fw.fresh_reg("alen");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_array_len(ptr {})",
                    arr.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arr);
                }
                Ok(LlvmVal::new(LlvmType::I32, out))
            }
            (StorageOp::ArrayLoad { .. } | StorageOp::SlotLoad { .. }, [arr_expr, idx_expr]) => {
                let mut arr_live = live_after.clone();
                collect_used_locals(idx_expr, &self.direct_closures, &mut arr_live);
                let tmark = self.wasm_temps_mark();
                let (arr, rel) = self.borrow_expr(arr_expr, &arr_live)?;
                if rel {
                    self.wasm_push_temp(&arr);
                }
                let mut idx_live = live_after.clone();
                if !rel {
                    collect_used_locals(arr_expr, &self.direct_closures, &mut idx_live);
                }
                let idx = self.lower_expr_live(idx_expr, &idx_live)?;
                self.wasm_truncate_temps(tmark);
                let elem_ref = whole
                    .ty
                    .as_ref()
                    .or_else(|| array_elem_type_from_expr(arr_expr.ty.as_ref()));
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                self.rt.require_array(self.mw);
                self.emit_array_bounds_check(&arr, &idx);
                let loaded =
                    emit_array_element_load(self, &arr, &idx, elem_ty, elem_size, elem_kind);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arr);
                } else {
                    self.trim_owned(live_after);
                }
                let target_ty = whole
                    .ty
                    .as_ref()
                    .map_or(elem_ty, |t| self.catalog.resolve_type(self.program, t));
                Ok(self.coerce(loaded, target_ty))
            }
            (
                StorageOp::ArrayStore { .. } | StorageOp::SlotStore { .. },
                [arr_expr, idx_expr, val_expr],
            ) => {
                let mut arr_live = live_after.clone();
                collect_used_locals(idx_expr, &self.direct_closures, &mut arr_live);
                collect_used_locals(val_expr, &self.direct_closures, &mut arr_live);
                let tmark = self.wasm_temps_mark();
                let (arr, rel) = self.borrow_expr(arr_expr, &arr_live)?;
                if rel {
                    self.wasm_push_temp(&arr);
                }
                let mut val_live = live_after.clone();
                if !rel {
                    collect_used_locals(arr_expr, &self.direct_closures, &mut val_live);
                }
                let mut idx_live = val_live.clone();
                collect_used_locals(val_expr, &self.direct_closures, &mut idx_live);
                let idx = self.lower_expr_live(idx_expr, &idx_live)?;
                let val = self.lower_expr_live(val_expr, &val_live)?;
                self.wasm_truncate_temps(tmark);
                let elem_ref =
                    array_elem_type_from_expr(arr_expr.ty.as_ref()).or(val_expr.ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                self.rt.require_array(self.mw);
                self.emit_array_bounds_check(&arr, &idx);
                let store_v = if elem_kind == 1 {
                    self.coerce(val, LlvmType::Ptr)
                } else {
                    if elem_kind == 2 {
                        let d = self.fw.fresh_reg("as.d");
                        self.fw.emit(&format!(
                            "{d} = call ptr @flick_array_data(ptr {})",
                            arr.repr
                        ));
                        let old = super::collections::emit_raw_data_load(
                            self, &d, &idx, elem_ty, elem_size,
                        );
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old);
                    }
                    self.coerce(val, elem_ty)
                };
                emit_array_element_store(self, &arr, &idx, store_v, elem_ty, elem_size, elem_kind);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &arr);
                } else {
                    self.trim_owned(live_after);
                }
                Ok(LlvmVal::unit())
            }
            (
                StorageOp::ArrayFromList { .. }
                | StorageOp::ArrayToList { .. }
                | StorageOp::SlotToList { .. },
                [src_expr],
            ) => {
                let (src, rel) = self.borrow_expr(src_expr, live_after)?;
                self.rt.require_array(self.mw);
                let tag = if matches!(op, StorageOp::ArrayFromList { .. }) {
                    TAG_ARRAY
                } else {
                    TAG_LIST
                };
                let out = self.fw.fresh_reg("aclone");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_array_clone(ptr {}, i16 {tag})",
                    src.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &src);
                }
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            _ => Err(CodegenError::at(
                whole.span,
                format!("unsupported storage operation `{op:?}` on native target"),
            )),
        }
    }
}
