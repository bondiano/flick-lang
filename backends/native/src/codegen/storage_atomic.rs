//! Atomic storage record operations (`storage.atomic`) and buffer-pool slot
//! storage operations (`StorageOp::Slot*`) for `flick/native`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{Span, StorageFieldMode, StorageOp, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::storage_layout::atomic_record_fields;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn lower_atomic_record_alloc(
        &mut self,
        labels: &[String],
        evaled: Vec<LlvmVal>,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        self.ensure_posix_par(whole.span)?;
        self.require_atomic_decls();
        self.mw.declare_extern(
            "flick_atomic_rec_new",
            "declare noalias ptr @flick_atomic_rec_new(i32, i32, ptr) nounwind",
        );
        self.mw.declare_extern(
            "flick_atomic_rec_slot_ptr",
            "declare ptr @flick_atomic_rec_slot_ptr(ptr, i32) nounwind",
        );
        let fields = atomic_record_fields(whole.ty.as_ref(), whole.span)?;
        let count = u32::try_from(fields.len()).unwrap_or(0);
        let mut ptr_mask: u32 = 0;
        let mut cstr_syms = Vec::with_capacity(fields.len());
        for (i, (fname, mode, fty)) in fields.iter().enumerate() {
            cstr_syms.push(self.intern_cstr(fname));
            if *mode != StorageFieldMode::Atomic
                && !self.catalog.resolve_type(self.program, fty).is_scalar()
                && i < 32
            {
                ptr_mask |= 1u32 << i;
            }
        }
        let tbl_id = self.mw.source_map.len() + self.mw.globals.len();
        let tbl_sym = format!("@.albl.{tbl_id}");
        let elems_ir: Vec<String> = cstr_syms.iter().map(|s| format!("ptr {s}")).collect();
        let _ = writeln!(
            self.mw.globals,
            "{tbl_sym} = private unnamed_addr constant [{} x ptr] [{}]",
            fields.len(),
            elems_ir.join(", ")
        );
        let rec = self.fw.fresh_reg("arec");
        self.fw.emit(&format!(
            "{rec} = call ptr @flick_atomic_rec_new(i32 {count}, i32 {ptr_mask}, ptr {tbl_sym})"
        ));
        for (label, val) in labels.iter().zip(evaled) {
            let Some((slot_idx, (_, mode, fty))) =
                fields.iter().enumerate().find(|(_, (n, _, _))| n == label)
            else {
                return Err(CodegenError::at(
                    whole.span,
                    format!("unknown atomic record field `{label}`"),
                ));
            };
            let target_ty = self.catalog.resolve_type(self.program, fty);
            let slot_p = self.fw.fresh_reg("aslot");
            self.fw.emit(&format!(
                "{slot_p} = call ptr @flick_atomic_rec_slot_ptr(ptr {rec}, i32 {slot_idx})"
            ));
            let bits = if *mode != StorageFieldMode::Atomic && !target_ty.is_scalar() {
                let p = self.coerce(val, LlvmType::Ptr);
                let r = self.fw.fresh_reg("ap2i");
                self.fw
                    .emit(&format!("{r} = ptrtoint ptr {} to i64", p.repr));
                r
            } else {
                let c = self.coerce(val, target_ty);
                self.pack_scalar_to_i64(c).repr
            };
            self.fw
                .emit(&format!("store i64 {bits}, ptr {slot_p}, align 8"));
        }
        Ok(LlvmVal::new(LlvmType::Ptr, rec))
    }

    pub(super) fn lower_atomic_record_load(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        field: &str,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        self.ensure_posix_par(span)?;
        self.require_atomic_decls();
        self.mw.declare_extern(
            "flick_atomic_rec_slot_ptr",
            "declare ptr @flick_atomic_rec_slot_ptr(ptr, i32) nounwind",
        );
        let fields = atomic_record_fields(rec_ty, span)?;
        let Some((slot_idx, (_, mode, fty))) =
            fields.iter().enumerate().find(|(_, (n, _, _))| n == field)
        else {
            return Err(CodegenError::at(
                span,
                format!("unknown atomic record field `{field}`"),
            ));
        };
        let target_ty = self.catalog.resolve_type(self.program, fty);
        let slot_p = self.fw.fresh_reg("aslot");
        self.fw.emit(&format!(
            "{slot_p} = call ptr @flick_atomic_rec_slot_ptr(ptr {}, i32 {slot_idx})",
            rec.repr
        ));
        let raw = self.fw.fresh_reg("ald");
        self.fw.emit(&format!(
            "{raw} = load atomic i64, ptr {slot_p} seq_cst, align 8"
        ));
        if *mode != StorageFieldMode::Atomic && !target_ty.is_scalar() {
            let p = self.fw.fresh_reg("ai2p");
            self.fw.emit(&format!("{p} = inttoptr i64 {raw} to ptr"));
            let pv = LlvmVal::new(LlvmType::Ptr, p);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &pv);
            Ok(self.coerce(pv, target_ty))
        } else {
            Ok(self.unpack_scalar_from_i64(LlvmVal::new(LlvmType::I64, raw), target_ty))
        }
    }

    pub(super) fn lower_atomic_record_store(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        field: &str,
        val: LlvmVal,
        span: Span,
    ) -> Result<(), CodegenError> {
        self.ensure_posix_par(span)?;
        self.require_atomic_decls();
        self.mw.declare_extern(
            "flick_atomic_rec_slot_ptr",
            "declare ptr @flick_atomic_rec_slot_ptr(ptr, i32) nounwind",
        );
        let fields = atomic_record_fields(rec_ty, span)?;
        let Some((slot_idx, (_, mode, fty))) =
            fields.iter().enumerate().find(|(_, (n, _, _))| n == field)
        else {
            return Err(CodegenError::at(
                span,
                format!("unknown atomic record field `{field}`"),
            ));
        };
        let target_ty = self.catalog.resolve_type(self.program, fty);
        let slot_p = self.fw.fresh_reg("aslot");
        self.fw.emit(&format!(
            "{slot_p} = call ptr @flick_atomic_rec_slot_ptr(ptr {}, i32 {slot_idx})",
            rec.repr
        ));
        if *mode != StorageFieldMode::Atomic && !target_ty.is_scalar() {
            let p = self.coerce(val, LlvmType::Ptr);
            let nb = self.fw.fresh_reg("ap2i");
            self.fw
                .emit(&format!("{nb} = ptrtoint ptr {} to i64", p.repr));
            let old = self.fw.fresh_reg("aold");
            self.fw.emit(&format!(
                "{old} = atomicrmw xchg ptr {slot_p}, i64 {nb} seq_cst, align 8"
            ));
            let op = self.fw.fresh_reg("ao2p");
            self.fw.emit(&format!("{op} = inttoptr i64 {old} to ptr"));
            emit_release_val(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &LlvmVal::new(LlvmType::Ptr, op),
            );
        } else {
            let c = self.coerce(val, target_ty);
            let bits = self.pack_scalar_to_i64(c);
            self.fw.emit(&format!(
                "store atomic i64 {}, ptr {slot_p} seq_cst, align 8",
                bits.repr
            ));
        }
        Ok(())
    }

    pub(super) fn try_lower_slot_storage(
        &mut self,
        op: &StorageOp,
        args: &[SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        match (op, args) {
            (StorageOp::SlotLength, [slot_expr]) => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let (slot, rel) = self.borrow_expr(slot_expr, live_after)?;
                let out = self.fw.fresh_reg("slen");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_par_abuf_capacity(ptr {})",
                    slot.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &slot);
                }
                Ok(Some(LlvmVal::new(LlvmType::I32, out)))
            }
            (StorageOp::SlotLoad { .. }, [slot_expr, idx_expr]) => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let mut slot_live = live_after.clone();
                collect_used_locals(idx_expr, &self.direct_closures, &mut slot_live);
                let (slot, rel) = self.borrow_expr(slot_expr, &slot_live)?;
                let mut idx_live = live_after.clone();
                if !rel {
                    collect_used_locals(slot_expr, &self.direct_closures, &mut idx_live);
                }
                let idx_raw = self.lower_expr_live(idx_expr, &idx_live)?;
                let idx = self.coerce(idx_raw, LlvmType::I32);
                let raw = self.fw.fresh_reg("sld");
                self.fw.emit(&format!(
                    "{raw} = call i64 @flick_par_abuf_read_u64(ptr {}, i32 {})",
                    slot.repr, idx.repr
                ));
                let target_ty = whole.ty.as_ref().map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let out = self.unpack_abuf_scalar_by_buf(
                    LlvmVal::new(LlvmType::I64, raw),
                    &slot,
                    target_ty,
                );
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &slot);
                } else {
                    self.trim_owned(live_after);
                }
                Ok(Some(self.coerce(out, target_ty)))
            }
            (StorageOp::SlotStore { .. }, [slot_expr, idx_expr, val_expr]) => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let mut slot_live = live_after.clone();
                collect_used_locals(idx_expr, &self.direct_closures, &mut slot_live);
                collect_used_locals(val_expr, &self.direct_closures, &mut slot_live);
                let (slot, rel) = self.borrow_expr(slot_expr, &slot_live)?;
                let mut val_live = live_after.clone();
                if !rel {
                    collect_used_locals(slot_expr, &self.direct_closures, &mut val_live);
                }
                let mut idx_live = val_live.clone();
                collect_used_locals(val_expr, &self.direct_closures, &mut idx_live);
                let idx_raw = self.lower_expr_live(idx_expr, &idx_live)?;
                let idx = self.coerce(idx_raw, LlvmType::I32);
                let val = self.lower_expr_live(val_expr, &val_live)?;
                let bits = self.pack_abuf_scalar_by_buf(val, &slot);
                self.fw.emit(&format!(
                    "call void @flick_par_abuf_write_u64(ptr {}, i32 {}, i64 {})",
                    slot.repr, idx.repr, bits.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &slot);
                } else {
                    self.trim_owned(live_after);
                }
                Ok(Some(LlvmVal::unit()))
            }
            (StorageOp::SlotToList { .. }, [slot_expr]) => {
                self.ensure_posix_par(whole.span)?;
                self.require_arena_pool_decls();
                let (slot, rel) = self.borrow_expr(slot_expr, live_after)?;
                let out = self.fw.fresh_reg("stolist");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_abuf_elements(ptr {})",
                    slot.repr
                ));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &slot);
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn lower_storage_array_make(
        &mut self,
        len_expr: &SpecExpr,
        init_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut len_live = live_after.clone();
        collect_used_locals(init_expr, &self.direct_closures, &mut len_live);
        let len_raw = self.lower_expr_live(len_expr, &len_live)?;
        let len_i32 = self.coerce(len_raw, LlvmType::I32);
        let init_val = self.lower_expr_live(init_expr, live_after)?;
        let elem_ref = super::storage_layout::array_elem_type_from_expr(whole.ty.as_ref())
            .or(init_expr.ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = super::collections::collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let neg = self.fw.fresh_reg("aneg");
        let clen = self.fw.fresh_reg("alen");
        self.fw
            .emit(&format!("{neg} = icmp slt i32 {}, 0", len_i32.repr));
        self.fw.emit(&format!(
            "{clen} = select i1 {neg}, i32 0, i32 {}",
            len_i32.repr
        ));
        let arr = self.emit_array_new_for_layout(
            &clen,
            &clen,
            elem_ty,
            elem_size,
            elem_kind,
            super::runtime_calls::TAG_ARRAY,
            "arr",
        );
        let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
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
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
            boxed
        } else {
            let c = self.coerce(init_val.clone(), elem_ty);
            if elem_kind == 2 {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &c);
            }
            c
        };
        super::collections::emit_array_element_store(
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
}
