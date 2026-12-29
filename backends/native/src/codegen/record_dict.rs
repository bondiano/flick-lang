//! Dictionary-backed (`FLICK_TAG_DICT`) record lowering for row-polymorphic,
//! boxed, open, and unknown-layout records, plus large (`> 4` field) record/tuple
//! boundary boxing and unboxing adapters.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat, ValueRep};
use flick_ir::{IrType, Span, TypeInterner, TypeRef, cmp_utf16};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_drop_reuse_ptr, emit_release_val};
use super::types::LlvmType;
use super::unboxed::{emit_box_value, emit_unbox_value};

fn expand_alias_once(
    program: &flick_ir::Program,
    index: &super::program_index::ProgramIndex,
    ty: &TypeRef,
) -> Option<TypeRef> {
    let IrType::Named { module, name, args } = &**ty else {
        return None;
    };
    let td = index.find_type_decl(program, module, name)?;
    let alias = td.alias.as_ref()?;
    if args.is_empty() {
        return Some(alias.clone());
    }
    if td.params.len() != args.len() {
        return None;
    }
    let pairs: Vec<(&str, &TypeRef)> = td
        .params
        .iter()
        .map(String::as_str)
        .zip(args.iter())
        .collect();
    let mut interner = TypeInterner::new();
    Some(alias.substitute(&pairs, &mut interner))
}

/// Resolves a record type (following aliases) into `(sorted_fields, has_tail)`.
pub(super) fn resolve_record_shape(
    program: &flick_ir::Program,
    index: &super::program_index::ProgramIndex,
    ty: Option<&TypeRef>,
) -> Option<(Vec<(String, TypeRef)>, bool)> {
    let mut cur = ty?.clone();
    for _ in 0..8 {
        match &*cur {
            IrType::Record { fields, tail } => {
                let mut sorted: Vec<(String, TypeRef)> =
                    fields.iter().map(|(l, t)| (l.clone(), t.clone())).collect();
                sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                return Some((sorted, tail.is_some()));
            }
            IrType::Named { .. } => cur = expand_alias_once(program, index, &cur)?,
            _ => return None,
        }
    }
    None
}

impl FnLower<'_> {
    /// Whether `ty` is an open, empty, or non-closed/unknown record type that
    /// cannot use a fixed closed-record layout (and therefore uses `FLICK_TAG_DICT`).
    pub(super) fn is_open_or_unknown_record_ty(&self, ty: Option<&TypeRef>) -> bool {
        let Some(t) = ty else {
            return true;
        };
        match resolve_record_shape(self.program, &self.catalog.index, Some(t)) {
            Some((fields, has_tail)) => has_tail || fields.is_empty(),
            None => true,
        }
    }

    /// Whether a `LlvmType::Ptr` holding a record of type `ty` is represented at
    /// runtime as a `FLICK_TAG_DICT` (rather than a monomorphic `> 4`-field `TAG_ADT`).
    pub(super) fn is_dict_record_ty(&mut self, ty: Option<&TypeRef>) -> bool {
        let Some(t) = ty else {
            return true;
        };
        if self.catalog.resolve_type(self.program, t).is_agg() {
            return true;
        }
        self.is_open_or_unknown_record_ty(Some(t))
    }

    /// Whether a `LlvmType::Ptr` produced by `expr` holds a `FLICK_TAG_DICT` record.
    pub(super) fn is_dict_record_expr(&mut self, expr: &SpecExpr) -> bool {
        if matches!(expr.rep, ValueRep::Boxed) {
            return true;
        }
        let ty = expr.ty.as_ref().or(match &expr.rep {
            ValueRep::Unboxed(t) => Some(t),
            ValueRep::Boxed => None,
        });
        self.is_dict_record_ty(ty)
    }

    /// Lowers a dictionary-backed record update (`{ ...r; k = v }`) for open/boxed records.
    pub(super) fn lower_dict_record_update(
        &mut self,
        record: &SpecExpr,
        updates: &[(String, SpecExpr)],
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut base_live = live_after.clone();
        for (_, expr) in updates {
            collect_used_locals(expr, &self.direct_closures, &mut base_live);
        }
        let base_raw = self.lower_expr_live(record, &base_live)?;
        let base_ptr = self.emit_box_large_agg_if_needed(base_raw, record.ty.as_ref());
        let mut live_vec = vec![BTreeSet::new(); updates.len()];
        let mut acc = live_after.clone();
        for i in (0..updates.len()).rev() {
            live_vec[i].clone_from(&acc);
            collect_used_locals(&updates[i].1, &self.direct_closures, &mut acc);
        }
        let mut evaled = Vec::with_capacity(updates.len());
        for ((label, expr), lv) in updates.iter().zip(&live_vec) {
            evaled.push((label.clone(), self.lower_expr_live(expr, lv)?));
        }
        let out = self.emit_dict_record_update(&base_ptr, &evaled);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &base_ptr);
        Ok(out)
    }

    /// Lowers a dictionary-backed record overlay (`l ++ r`) for open/boxed records.
    pub(super) fn lower_dict_record_overlay(
        &mut self,
        left: &SpecExpr,
        right: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut left_live = live_after.clone();
        collect_used_locals(right, &self.direct_closures, &mut left_live);
        let lraw = self.lower_expr_live(left, &left_live)?;
        let rraw = self.lower_expr_live(right, live_after)?;
        let lptr = self.emit_box_large_agg_if_needed(lraw, left.ty.as_ref());
        let rptr = self.emit_box_large_agg_if_needed(rraw, right.ty.as_ref());
        let out = self.emit_dict_record_overlay(&lptr, &rptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lptr);
        Ok(out)
    }

    /// Tests a single field of a `FLICK_TAG_DICT` record pattern without leaking
    /// on mismatch paths.
    #[expect(
        clippy::too_many_arguments,
        reason = "loads a dict record field for pattern testing with borrow-safe RC"
    )]
    pub(super) fn test_dict_record_pat_field(
        &mut self,
        val: &LlvmVal,
        label: &str,
        fallback_idx: usize,
        field_ir: Option<&TypeRef>,
        sub: &SpecPat,
        span: Span,
        fail_lbl: &str,
        binders: &mut Vec<super::expr_pat::ExtractedBinder>,
        moved_unboxed_slots: &mut Vec<usize>,
    ) -> Result<(), CodegenError> {
        if matches!(sub, SpecPat::Wild) {
            return Ok(());
        }
        let target_ty = field_ir.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let owned = self.emit_dict_record_get(val, label, fallback_idx, target_ty);
        if !self.catalog.is_managed(owned.ty) {
            return self.test_pat_short_circuit(
                sub,
                &owned,
                field_ir,
                span,
                fail_lbl,
                false,
                None,
                binders,
                moved_unboxed_slots,
            );
        }
        if let SpecPat::Bind(name) = sub {
            binders.push(super::expr_pat::ExtractedBinder {
                name: name.clone(),
                val: owned,
                is_whole_scrutinee: false,
                pre_owned: true,
            });
            return Ok(());
        }
        // Release the extra retain from `flick_record_get_ptr` so the value is borrowed
        // from `val` (which remains alive until `settle_arm_ownership`) and cannot leak on fail.
        if owned.ty == LlvmType::Ptr {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &owned);
            return self.test_pat_short_circuit(
                sub,
                &owned,
                field_ir,
                span,
                fail_lbl,
                false,
                None,
                binders,
                moved_unboxed_slots,
            );
        }
        // Managed `Agg` inside a nested pattern: reload raw `Ptr` borrowed from `val`.
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &owned);
        let raw = self.emit_dict_record_get(val, label, fallback_idx, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
        self.test_pat_short_circuit(
            sub,
            &raw,
            field_ir,
            span,
            fail_lbl,
            false,
            None,
            binders,
            moved_unboxed_slots,
        )
    }

    /// Allocates a `FLICK_TAG_DICT` populated with `(label, owned_val)` pairs,
    /// boxing non-pointer field values and releasing the temporary boxed refs after set.
    pub(super) fn emit_record_dict(&mut self, fields: &[(String, LlvmVal)]) -> LlvmVal {
        self.rt.require_dict(self.mw);
        let cap = fields.len();
        let dreg = self.fw.fresh_reg("rdict");
        self.fw
            .emit(&format!("{dreg} = call ptr @flick_dict_new(i32 {cap})"));
        for (label, val) in fields {
            let boxed = if val.ty == LlvmType::Ptr {
                val.clone()
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, val)
            };
            let kptr = self.intern_cstr(label);
            self.fw.emit(&format!(
                "call void @flick_dict_set(ptr {dreg}, ptr {kptr}, ptr {})",
                boxed.repr
            ));
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
        }
        LlvmVal::new(LlvmType::Ptr, dreg)
    }

    /// Reads field `label` from a `FLICK_TAG_DICT` (or boxed `TAG_ADT` fallback at
    /// `fallback_idx`) and returns an owned value coerced/unboxed to `target_ty`.
    pub(super) fn emit_dict_record_get(
        &mut self,
        rec: &LlvmVal,
        label: &str,
        fallback_idx: usize,
        target_ty: LlvmType,
    ) -> LlvmVal {
        self.rt.require_dict(self.mw);
        let kptr = self.intern_cstr(label);
        let got = self.fw.fresh_reg("rfld");
        self.fw.emit(&format!(
            "{got} = call ptr @flick_record_get_ptr(ptr {}, ptr {kptr}, i32 {fallback_idx})",
            rec.repr
        ));
        let got_val = LlvmVal::new(LlvmType::Ptr, got);
        if target_ty == LlvmType::Ptr {
            got_val
        } else {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &got_val,
                target_ty,
                true,
            )
        }
    }

    /// Clones a `FLICK_TAG_DICT` record and applies owned `(label, val)` updates.
    pub(super) fn emit_dict_record_update(
        &mut self,
        base: &LlvmVal,
        updates: &[(String, LlvmVal)],
    ) -> LlvmVal {
        self.rt.require_dict(self.mw);
        let extra = updates.len();
        let dreg = self.fw.fresh_reg("rupd");
        self.fw.emit(&format!(
            "{dreg} = call ptr @flick_dict_clone(ptr {}, i32 {extra})",
            base.repr
        ));
        for (label, val) in updates {
            let boxed = if val.ty == LlvmType::Ptr {
                val.clone()
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, val)
            };
            let kptr = self.intern_cstr(label);
            self.fw.emit(&format!(
                "call void @flick_dict_set(ptr {dreg}, ptr {kptr}, ptr {})",
                boxed.repr
            ));
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
        }
        LlvmVal::new(LlvmType::Ptr, dreg)
    }

    /// Merges two `FLICK_TAG_DICT` records (`right` overrides `left`).
    pub(super) fn emit_dict_record_overlay(&mut self, left: &LlvmVal, right: &LlvmVal) -> LlvmVal {
        self.rt.require_dict(self.mw);
        let dreg = self.fw.fresh_reg("rov");
        self.fw.emit(&format!(
            "{dreg} = call ptr @flick_dict_merge(ptr {}, ptr {})",
            left.repr, right.repr
        ));
        LlvmVal::new(LlvmType::Ptr, dreg)
    }

    /// Loads constructor/enum discriminant tag from a `Ptr` that may be either a
    /// `TAG_BOX` boxed enum (`i32` payload at field 2) or a `TAG_ADT` (tag at field 1).
    pub(super) fn emit_ptr_ctor_or_box_tag(&mut self, rec: &LlvmVal) -> LlvmVal {
        let hp = self.fw.fresh_reg("tag.hp");
        let ht = self.fw.fresh_reg("tag.ht");
        let is_box = self.fw.fresh_reg("tag.isb");
        let l_box = self.fw.fresh_label("tag.box");
        let l_adt = self.fw.fresh_label("tag.adt");
        let l_end = self.fw.fresh_label("tag.end");
        self.fw.emit(&format!(
            "{hp} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 1",
            rec.repr
        ));
        self.fw.emit(&format!("{ht} = load i16, ptr {hp}"));
        self.fw.emit(&format!("{is_box} = icmp eq i16 {ht}, 1"));
        self.fw
            .emit_term(&format!("br i1 {is_box}, label %{l_box}, label %{l_adt}"));
        self.fw.start_block(&l_box);
        let bv =
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, rec, &[LlvmType::I32], 0);
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_adt);
        let av = self.rt.emit_load_ctor_tag(&mut self.fw, rec);
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let res = self.fw.fresh_reg("tag.v");
        self.fw.emit(&format!(
            "{res} = phi i32 [ {}, %{l_box} ], [ {}, %{l_adt} ]",
            bv.repr, av.repr
        ));
        LlvmVal::new(LlvmType::I32, res)
    }

    pub(super) fn lower_record_overlay(
        &mut self,
        left: &SpecExpr,
        right: &SpecExpr,
        out_ty: Option<&TypeRef>,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut r_uncoerced = right;
        while let SpecExprKind::Box { expr, .. }
        | SpecExprKind::Unbox { expr, .. }
        | SpecExprKind::Lift(expr, _) = &r_uncoerced.kind
        {
            r_uncoerced = expr;
        }
        if let SpecExprKind::Record { fields, .. } = &r_uncoerced.kind {
            return self.lower_record_update_by_label(left, fields, out_ty, span, live_after);
        }
        if self.is_fallback_abi()
            || self.is_open_or_unknown_record_ty(out_ty)
            || (out_ty.is_none()
                && (matches!(left.rep, ValueRep::Boxed) || matches!(right.rep, ValueRep::Boxed)))
        {
            return self.lower_dict_record_overlay(left, right, live_after);
        }
        let lty = left.ty.as_ref().or(match &left.rep {
            ValueRep::Unboxed(t) => Some(t),
            ValueRep::Boxed => None,
        });
        let rty = right.ty.as_ref().or(match &right.rep {
            ValueRep::Unboxed(t) => Some(t),
            ValueRep::Boxed => None,
        });
        let (Some(left_fields), Some(right_fields), Some(out_fields)) = (
            self.resolve_record_fields(lty.or(out_ty)),
            self.resolve_record_fields(rty),
            self.resolve_record_fields(out_ty),
        ) else {
            let dict = self.lower_dict_record_overlay(left, right, live_after)?;
            return Ok(match out_ty {
                Some(t) => self.emit_unbox_large_agg_if_needed(dict, t),
                None => dict,
            });
        };

        let mut left_live = live_after.clone();
        collect_used_locals(right, &self.direct_closures, &mut left_live);
        let (lval, rel_l) = self.borrow_expr(left, &left_live)?;
        let mut right_live = live_after.clone();
        if !rel_l {
            collect_used_locals(left, &self.direct_closures, &mut right_live);
        }
        let (rval, rel_r) = self.borrow_expr(right, &right_live)?;
        let ltypes: Vec<LlvmType> = left_fields.iter().map(|(_, t)| *t).collect();
        let rtypes: Vec<LlvmType> = right_fields.iter().map(|(_, t)| *t).collect();
        let l_is_dict = lval.ty == LlvmType::Ptr
            && (matches!(left.rep, ValueRep::Boxed) || self.is_dict_record_ty(lty));
        let r_is_dict = rval.ty == LlvmType::Ptr
            && (matches!(right.rep, ValueRep::Boxed) || self.is_dict_record_ty(rty));
        let lboxed = lty
            .or(out_ty)
            .is_some_and(|t| self.catalog.resolve_type(self.program, t).is_agg());
        let rboxed = rty.is_some_and(|t| self.catalog.resolve_type(self.program, t).is_agg());

        let mut vals = Vec::with_capacity(out_fields.len());
        for (label, fty) in &out_fields {
            let v = if let Some(idx) = right_fields.iter().position(|(l, _)| l == label) {
                self.extract_record_or_dict_field(
                    &rval, r_is_dict, label, &rtypes, idx, rboxed, *fty, span,
                )?
            } else if let Some(idx) = left_fields.iter().position(|(l, _)| l == label) {
                self.extract_record_or_dict_field(
                    &lval, l_is_dict, label, &ltypes, idx, lboxed, *fty, span,
                )?
            } else {
                return Err(CodegenError::at(
                    span,
                    format!("missing field `{label}` in record overlay"),
                ));
            };
            vals.push(self.coerce(v, *fty));
        }
        if rel_r {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rval);
        }
        let out_is_unboxed =
            out_ty.is_some_and(|t| self.catalog.resolve_type(self.program, t).is_agg());
        let reuse_tok = if !out_is_unboxed && rel_l && lval.ty == LlvmType::Ptr {
            Some(emit_drop_reuse_ptr(self.mw, self.rt, &mut self.fw, &lval))
        } else {
            if rel_l {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lval);
            } else {
                self.trim_owned(live_after);
            }
            (!out_is_unboxed)
                .then(|| self.pending_reuse.take())
                .flatten()
        };
        Ok(self.finish_record_build(vals, out_ty, reuse_tok))
    }
}
