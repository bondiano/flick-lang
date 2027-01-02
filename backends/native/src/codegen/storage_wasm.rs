//! Slot helpers of local records.

use flick_ir::TypeRef;

use super::collections::{emit_array_element_load, emit_array_element_store};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn local_record_boxed_slots(&mut self, rec_ty: Option<&TypeRef>) -> bool {
        let Some(ty) = rec_ty else {
            return true;
        };
        let Some(layout) = super::storage_layout::storage_layout_of(ty) else {
            return true;
        };
        layout.fields.iter().any(|(label, t)| {
            let fty = layout.slot(label).map_or(t, |(_, inner)| inner);
            !self.catalog.resolve_type(self.program, fty).is_scalar()
        })
    }

    pub(super) fn load_local_record_slot(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        slot_idx: usize,
        target_ty: LlvmType,
    ) -> LlvmVal {
        let idx_val = LlvmVal::new(LlvmType::I32, slot_idx.to_string());
        if self.local_record_boxed_slots(rec_ty) {
            let loaded = self.fw.fresh_reg("lrf");
            self.fw.emit(&format!(
                "{loaded} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {})",
                rec.repr, idx_val.repr
            ));
            self.coerce(LlvmVal::new(LlvmType::Ptr, loaded), target_ty)
        } else {
            let raw = emit_array_element_load(self, rec, &idx_val, LlvmType::I64, 8, 0);
            self.unpack_scalar_from_i64(raw, target_ty)
        }
    }

    pub(super) fn store_local_record_slot(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        slot_idx: usize,
        val: LlvmVal,
        target_ty: LlvmType,
    ) {
        let idx_val = LlvmVal::new(LlvmType::I32, slot_idx.to_string());
        if self.local_record_boxed_slots(rec_ty) {
            let boxed = self.coerce(val, LlvmType::Ptr);
            self.fw.emit(&format!(
                "call void @flick_array_store_ptr(ptr {}, i32 {}, ptr {})",
                rec.repr, idx_val.repr, boxed.repr
            ));
        } else {
            let coerced = self.coerce(val, target_ty);
            let packed = self.pack_scalar_to_i64(coerced);
            emit_array_element_store(self, rec, &idx_val, packed, LlvmType::I64, 8, 0);
        }
    }

    pub(super) fn pack_scalar_to_i64(&mut self, val: LlvmVal) -> LlvmVal {
        match val.ty {
            LlvmType::I64 => val,
            LlvmType::F64 => {
                let r = self.fw.fresh_reg("f2i");
                self.fw
                    .emit(&format!("{r} = bitcast double {} to i64", val.repr));
                LlvmVal::new(LlvmType::I64, r)
            }
            LlvmType::F32 => {
                let b = self.fw.fresh_reg("f32i");
                let r = self.fw.fresh_reg("zext");
                self.fw
                    .emit(&format!("{b} = bitcast float {} to i32", val.repr));
                self.fw.emit(&format!("{r} = zext i32 {b} to i64"));
                LlvmVal::new(LlvmType::I64, r)
            }
            t if t.int_bits().is_some() => {
                let r = self.fw.fresh_reg("zext");
                self.fw
                    .emit(&format!("{r} = zext {} {} to i64", t.ir_name(), val.repr));
                LlvmVal::new(LlvmType::I64, r)
            }
            _ => self.coerce(val, LlvmType::I64),
        }
    }

    pub(super) fn unpack_scalar_from_i64(&mut self, raw: LlvmVal, target: LlvmType) -> LlvmVal {
        match target {
            LlvmType::I64 => raw,
            LlvmType::F64 => {
                let r = self.fw.fresh_reg("i2f");
                self.fw
                    .emit(&format!("{r} = bitcast i64 {} to double", raw.repr));
                LlvmVal::new(LlvmType::F64, r)
            }
            LlvmType::F32 => {
                let t = self.fw.fresh_reg("tr");
                let r = self.fw.fresh_reg("i2f32");
                self.fw
                    .emit(&format!("{t} = trunc i64 {} to i32", raw.repr));
                self.fw.emit(&format!("{r} = bitcast i32 {t} to float"));
                LlvmVal::new(LlvmType::F32, r)
            }
            t if t.int_bits().is_some() => {
                let r = self.fw.fresh_reg("tr");
                self.fw
                    .emit(&format!("{r} = trunc i64 {} to {}", raw.repr, t.ir_name()));
                LlvmVal::new(t, r)
            }
            _ => raw,
        }
    }

    pub(super) fn emit_array_bounds_check(&mut self, arr: &LlvmVal, idx: &LlvmVal) {
        let idx_i32 = self.coerce(idx.clone(), LlvmType::I32);
        let len = self.fw.fresh_reg("blen");
        let ok = self.fw.fresh_reg("bok");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            arr.repr
        ));
        self.fw
            .emit(&format!("{ok} = icmp ult i32 {}, {len}", idx_i32.repr));
        let lbl_ok = self.fw.fresh_label("bchk.ok");
        let lbl_trap = self.fw.fresh_label("bchk.trap");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{lbl_ok}, label %{lbl_trap}"));
        self.fw.start_block(&lbl_trap);
        self.rt.require_trap(self.mw);
        self.fw.emit("call void @llvm.trap()");
        self.fw.emit_term("unreachable");
        self.fw.start_block(&lbl_ok);
    }
}
