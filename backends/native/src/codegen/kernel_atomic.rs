//! Thread-safe `Atomic.*` (`storage.atomic`) and `AtomicRef.*`
//! (`storage.publication.rc`) kernel foreigns for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::{emit_construct_unboxed, emit_extract_unboxed_field};

impl FnLower<'_> {
    pub(super) fn require_atomic_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (sym, decl) in [
            (
                "flick_atomic_unbox_scalar",
                "declare i64 @flick_atomic_unbox_scalar(i32, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_atomic_box_scalar",
                "declare noalias ptr @flick_atomic_box_scalar(i32, i64) nounwind",
            ),
            (
                "flick_atomic_field_load",
                "declare i64 @flick_atomic_field_load(i32, ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_atomic_field_store",
                "declare void @flick_atomic_field_store(i32, ptr nocapture readonly, i64, ptr) nounwind",
            ),
            (
                "flick_atomic_field_swap",
                "declare i64 @flick_atomic_field_swap(i32, ptr nocapture readonly, i64, ptr) nounwind",
            ),
            (
                "flick_atomic_field_fetch_add",
                "declare i64 @flick_atomic_field_fetch_add(i32, ptr nocapture readonly, i64, i32, ptr) nounwind",
            ),
            (
                "flick_atomic_field_cas",
                "declare i32 @flick_atomic_field_cas(i32, ptr nocapture readonly, i64, i64, ptr, ptr) nounwind",
            ),
            (
                "flick_atomic_ref_make",
                "declare noalias ptr @flick_atomic_ref_make(ptr) nounwind",
            ),
            (
                "flick_atomic_ref_load",
                "declare ptr @flick_atomic_ref_load(ptr) nounwind",
            ),
            (
                "flick_atomic_ref_value",
                "declare ptr @flick_atomic_ref_value(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_atomic_ref_version",
                "declare i64 @flick_atomic_ref_version(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_atomic_ref_same_pub",
                "declare i32 @flick_atomic_ref_same_pub(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_atomic_ref_store",
                "declare ptr @flick_atomic_ref_store(ptr, ptr) nounwind",
            ),
            (
                "flick_atomic_ref_swap",
                "declare ptr @flick_atomic_ref_swap(ptr, ptr) nounwind",
            ),
            (
                "flick_atomic_ref_cas",
                "declare i32 @flick_atomic_ref_cas(ptr nocapture readonly, ptr, ptr, ptr) nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    fn atomic_val_to_u64(&mut self, code: &LlvmVal, val: &LlvmVal) -> LlvmVal {
        if val.ty == LlvmType::Ptr {
            let r = self.fw.fresh_reg("at.unb");
            self.fw.emit(&format!(
                "{r} = call i64 @flick_atomic_unbox_scalar(i32 {}, ptr {})",
                code.repr, val.repr
            ));
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
            LlvmVal::new(LlvmType::I64, r)
        } else {
            self.pack_scalar_to_i64(val.clone())
        }
    }

    fn atomic_u64_to_val(&mut self, code: &LlvmVal, raw: LlvmVal, target_ty: LlvmType) -> LlvmVal {
        if target_ty == LlvmType::Ptr {
            let r = self.fw.fresh_reg("at.box");
            self.fw.emit(&format!(
                "{r} = call ptr @flick_atomic_box_scalar(i32 {}, i64 {})",
                code.repr, raw.repr
            ));
            LlvmVal::new(LlvmType::Ptr, r)
        } else {
            self.unpack_scalar_from_i64(raw, target_ty)
        }
    }

    fn extract_tuple_elem(
        &mut self,
        tup: &LlvmVal,
        arity: usize,
        index: usize,
        hint_ty: LlvmType,
    ) -> LlvmVal {
        if let LlvmType::Agg(agg_id) = tup.ty {
            let v = emit_extract_unboxed_field(self.catalog, &mut self.fw, tup, agg_id, 0, index);
            if self.catalog.is_managed(v.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            }
            v
        } else {
            let ftypes = vec![LlvmType::Ptr; arity];
            let v =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, tup, &ftypes, index);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
            if hint_ty == LlvmType::Ptr {
                v
            } else {
                self.coerce(v, hint_ty)
            }
        }
    }

    fn build_pair_val(&mut self, a: LlvmVal, b: LlvmVal, whole: &SpecExpr) -> LlvmVal {
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        if let LlvmType::Agg(agg_id) = out_ty {
            let fields = self.catalog.get(agg_id).fields.clone();
            let ca = self.coerce(a, fields[0]);
            let cb = self.coerce(b, fields[1]);
            emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &[ca, cb])
        } else {
            let pa = self.coerce(a, LlvmType::Ptr);
            let pb = self.coerce(b, LlvmType::Ptr);
            self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                super::runtime_calls::TAG_ADT,
                0,
                &[pa, pb],
            )
        }
    }

    fn pair_second_type(&mut self, ty: Option<&TypeRef>) -> LlvmType {
        if let Some(IrType::Tuple(elems)) = ty.map(|t| &**t)
            && elems.len() >= 2
        {
            return self.catalog.resolve_type(self.program, &elems[1]);
        }
        LlvmType::Ptr
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all Atomic.* and AtomicRef.* kernel foreign bindings"
    )]
    pub(super) fn try_lower_atomic_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" {
            return Ok(None);
        }
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match fname {
            "atomicFieldLoad" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let label = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let rec = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("af.ld");
                self.fw.emit(&format!(
                    "{raw} = call i64 @flick_atomic_field_load(i32 {}, ptr {}, ptr {})",
                    code.repr, label.repr, rec.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &label);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                Ok(Some(self.atomic_u64_to_val(
                    &code,
                    LlvmVal::new(LlvmType::I64, raw),
                    ret_ty,
                )))
            }
            "atomicFieldStore" if evaled.len() == 4 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let label = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let val_u64 = self.atomic_val_to_u64(&code, &evaled[2]);
                let rec = self.coerce(evaled[3].clone(), LlvmType::Ptr);
                self.fw.emit(&format!(
                    "call void @flick_atomic_field_store(i32 {}, ptr {}, i64 {}, ptr {})",
                    code.repr, label.repr, val_u64.repr, rec.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &label);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                Ok(Some(LlvmVal::unit()))
            }
            "atomicFieldSwap" if evaled.len() == 4 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let label = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let val_u64 = self.atomic_val_to_u64(&code, &evaled[2]);
                let rec = self.coerce(evaled[3].clone(), LlvmType::Ptr);
                let raw = self.fw.fresh_reg("af.sw");
                self.fw.emit(&format!(
                    "{raw} = call i64 @flick_atomic_field_swap(i32 {}, ptr {}, i64 {}, ptr {})",
                    code.repr, label.repr, val_u64.repr, rec.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &label);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                Ok(Some(self.atomic_u64_to_val(
                    &code,
                    LlvmVal::new(LlvmType::I64, raw),
                    ret_ty,
                )))
            }
            "atomicFieldFetchAdd" | "atomicFieldFetchSub" if evaled.len() == 4 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let label = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let delta_raw = self.extract_tuple_elem(&evaled[2], 2, 1, LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let delta_u64 = self.atomic_val_to_u64(&code, &delta_raw);
                let rec = self.coerce(evaled[3].clone(), LlvmType::Ptr);
                let is_sub = i32::from(fname == "atomicFieldFetchSub");
                let raw = self.fw.fresh_reg("af.fa");
                self.fw.emit(&format!(
                    "{raw} = call i64 @flick_atomic_field_fetch_add(i32 {}, ptr {}, i64 {}, i32 {is_sub}, ptr {})",
                    code.repr, label.repr, delta_u64.repr, rec.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &label);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                Ok(Some(self.atomic_u64_to_val(
                    &code,
                    LlvmVal::new(LlvmType::I64, raw),
                    ret_ty,
                )))
            }
            "atomicFieldCompareExchange" if evaled.len() == 4 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let code = self.coerce(evaled[0].clone(), LlvmType::I32);
                let label = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let exp_raw = self.extract_tuple_elem(&evaled[2], 3, 1, LlvmType::Ptr);
                let des_raw = self.extract_tuple_elem(&evaled[2], 3, 2, LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[2]);
                let exp_u64 = self.atomic_val_to_u64(&code, &exp_raw);
                let des_u64 = self.atomic_val_to_u64(&code, &des_raw);
                let rec = self.coerce(evaled[3].clone(), LlvmType::Ptr);
                let prev_slot = self.fw.fresh_reg("af.ps");
                self.fw.emit_alloca(&prev_slot, "i64");
                self.fw.emit(&format!("store i64 0, ptr {prev_slot}"));
                let ok_i = self.fw.fresh_reg("af.ok");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_atomic_field_cas(i32 {}, ptr {}, i64 {}, i64 {}, ptr {}, ptr {prev_slot})",
                    code.repr, label.repr, exp_u64.repr, des_u64.repr, rec.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &label);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                let ok_b = self.fw.fresh_reg("af.okb");
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                let prev_u64 = self.fw.fresh_reg("af.pv");
                self.fw
                    .emit(&format!("{prev_u64} = load i64, ptr {prev_slot}"));
                let val_ty = self.pair_second_type(whole.ty.as_ref());
                let prev_val =
                    self.atomic_u64_to_val(&code, LlvmVal::new(LlvmType::I64, prev_u64), val_ty);
                Ok(Some(self.build_pair_val(
                    LlvmVal::new(LlvmType::I1, ok_b),
                    prev_val,
                    whole,
                )))
            }
            "atomicRefMake" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let init_p = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("ar.mk");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_atomic_ref_make(ptr {})",
                    init_p.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            "atomicRefLoad" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let rf = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let s = self.fw.fresh_reg("ar.ld");
                self.fw.emit(&format!(
                    "{s} = call ptr @flick_atomic_ref_load(ptr {})",
                    rf.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rf);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, s)))
            }
            "atomicRefValue" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let snap = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let vp = self.fw.fresh_reg("ar.val");
                self.fw.emit(&format!(
                    "{vp} = call ptr @flick_atomic_ref_value(ptr {})",
                    snap.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &snap);
                Ok(Some(self.coerce(LlvmVal::new(LlvmType::Ptr, vp), ret_ty)))
            }
            "atomicRefVersion" if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let snap = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let v = self.fw.fresh_reg("ar.ver");
                self.fw.emit(&format!(
                    "{v} = call i64 @flick_atomic_ref_version(ptr {})",
                    snap.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &snap);
                Ok(Some(LlvmVal::new(LlvmType::I64, v)))
            }
            "atomicRefSamePublication" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let eq_i = self.fw.fresh_reg("ar.sp");
                self.fw.emit(&format!(
                    "{eq_i} = call i32 @flick_atomic_ref_same_pub(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &a);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b);
                let eq_b = self.fw.fresh_reg("ar.spb");
                self.fw.emit(&format!("{eq_b} = icmp ne i32 {eq_i}, 0"));
                Ok(Some(LlvmVal::new(LlvmType::I1, eq_b)))
            }
            "atomicRefStore" | "atomicRefSwap" if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let next_p = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let rf = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let sym = if fname == "atomicRefStore" {
                    "flick_atomic_ref_store"
                } else {
                    "flick_atomic_ref_swap"
                };
                let s = self.fw.fresh_reg("ar.st");
                self.fw.emit(&format!(
                    "{s} = call ptr @{sym}(ptr {}, ptr {})",
                    next_p.repr, rf.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rf);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, s)))
            }
            "atomicRefCompareExchange" if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_atomic_decls();
                let exp = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let des = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let rf = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let snap_slot = self.fw.fresh_reg("ar.ss");
                self.fw.emit_alloca(&snap_slot, "ptr");
                self.fw.emit(&format!("store ptr null, ptr {snap_slot}"));
                let ok_i = self.fw.fresh_reg("ar.ok");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_atomic_ref_cas(ptr {}, ptr {}, ptr {}, ptr {snap_slot})",
                    exp.repr, des.repr, rf.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &exp);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rf);
                let ok_b = self.fw.fresh_reg("ar.okb");
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                let snap = self.fw.fresh_reg("ar.sn");
                self.fw.emit(&format!("{snap} = load ptr, ptr {snap_slot}"));
                Ok(Some(self.build_pair_val(
                    LlvmVal::new(LlvmType::I1, ok_b),
                    LlvmVal::new(LlvmType::Ptr, snap),
                    whole,
                )))
            }
            _ => Ok(None),
        }
    }
}
