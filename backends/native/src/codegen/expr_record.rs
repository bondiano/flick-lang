//! Closed-record field projection, update, and overlay lowering.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{IrType, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{
    collect_used_locals, emit_drop_reuse_ptr, emit_release_val, emit_retain_val,
};
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::{emit_construct_unboxed, emit_extract_unboxed_field};

fn uncoerced(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Box { expr: inner, .. }
    | SpecExprKind::Unbox { expr: inner, .. }
    | SpecExprKind::Lift(inner, _) = &expr.kind
    {
        expr = inner;
    }
    expr
}

fn expr_type(expr: &SpecExpr) -> Option<&TypeRef> {
    if let Some(ty) = &expr.ty {
        return Some(ty);
    }
    if let ValueRep::Unboxed(ty) = &expr.rep {
        return Some(ty);
    }
    match &expr.kind {
        SpecExprKind::Box {
            from_ty: Some(ty), ..
        }
        | SpecExprKind::Unbox { to_ty: ty, .. } => Some(ty),
        SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) => expr_type(inner),
        _ => None,
    }
}

impl FnLower<'_> {
    fn extract_record_field(
        &mut self,
        rec: &LlvmVal,
        ftypes: &[LlvmType],
        index: usize,
        uniformly_boxed: bool,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        match rec.ty {
            LlvmType::Agg(agg_id) => {
                let out =
                    emit_extract_unboxed_field(self.catalog, &mut self.fw, rec, agg_id, 0, index);
                if self.catalog.is_managed(out.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &out);
                }
                Ok(out)
            }
            LlvmType::Ptr => Ok(self.load_heap_field_owned(rec, ftypes, index, uniformly_boxed)),
            _ => Err(CodegenError::at(
                span,
                "field projection on non-aggregate value",
            )),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles _tag, dict records, Agg records, and closed heap ADT record field reads"
    )]
    pub(super) fn lower_field_by_label(
        &mut self,
        record: &SpecExpr,
        label: &str,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let span = whole.span;
        if let SpecExprKind::Local(rname) = &uncoerced(record).kind
            && self
                .moved_record_field
                .as_ref()
                .is_some_and(|(mname, mlabel, _, _)| mname == rname && mlabel == label)
            && let Some((_, _, _, moved_val)) = self.moved_record_field.take()
        {
            return Ok(moved_val);
        }
        let target_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let (rec, rel_rec) = self.borrow_expr(record, live_after)?;
        if label == "_tag" && self.resolve_record_fields(expr_type(record)).is_none() {
            let tag = match rec.ty {
                LlvmType::I32 => rec.clone(),
                LlvmType::Agg(_) => {
                    let r = self.fw.fresh_reg("adt.tag");
                    self.fw.emit(&format!(
                        "{r} = extractvalue {} {}, 0",
                        rec.ty.ir_name(),
                        rec.repr
                    ));
                    LlvmVal::new(LlvmType::I32, r)
                }
                LlvmType::Ptr => self.emit_ptr_ctor_or_box_tag(&rec),
                _ => {
                    return Err(CodegenError::at(
                        span,
                        "cannot extract constructor tag from non-ADT value",
                    ));
                }
            };
            if rel_rec {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
            }
            return Ok(tag);
        }
        if rec.ty == LlvmType::Ptr && self.is_dict_record_ty(expr_type(record)) {
            let fallback_idx = self
                .resolve_record_fields(expr_type(record))
                .and_then(|fs| fs.iter().position(|(l, _)| l == label))
                .unwrap_or(0);
            let out = self.emit_dict_record_get(&rec, label, fallback_idx, target_ty);
            if rel_rec {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
            }
            return Ok(out);
        }
        let Some(fields) = self.resolve_record_fields(expr_type(record)) else {
            if let LlvmType::Agg(agg_id) = rec.ty
                && let Some(idx) = self
                    .catalog
                    .get(agg_id)
                    .record_labels
                    .as_ref()
                    .and_then(|ls| ls.iter().position(|l| l == label))
            {
                let out =
                    emit_extract_unboxed_field(self.catalog, &mut self.fw, &rec, agg_id, 0, idx);
                if self.catalog.is_managed(out.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &out);
                }
                if rel_rec {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                }
                return Ok(self.coerce(out, target_ty));
            }
            if rec.ty == LlvmType::Ptr {
                let out = self.emit_dict_record_get(&rec, label, 0, target_ty);
                if rel_rec {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                }
                return Ok(out);
            }
            return Err(CodegenError::at(
                span,
                format!(
                    "cannot resolve closed record layout for `.{label}` (ty={:?})",
                    expr_type(record)
                ),
            ));
        };
        let index = fields
            .iter()
            .position(|(l, _)| l == label)
            .ok_or_else(|| CodegenError::at(span, format!("unknown record field `{label}`")))?;
        let ftypes: Vec<LlvmType> = fields.iter().map(|(_, t)| *t).collect();
        let out = if rec.ty == LlvmType::Ptr {
            let raw = self.emit_heap_record_field_get(&rec, label, &ftypes, index);
            if matches!(whole.rep, ValueRep::Boxed) {
                self.coerce(raw, target_ty)
            } else {
                raw
            }
        } else {
            self.extract_record_field(&rec, &ftypes, index, false, span)?
        };
        if rel_rec {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
        }
        Ok(self.adapt_field_closure_if_needed(
            out,
            expr_type(record),
            label,
            whole.ty.as_ref(),
            &whole.rep,
        ))
    }

    pub(super) fn finish_record_build(
        &mut self,
        vals: Vec<LlvmVal>,
        out_ty: Option<&TypeRef>,
        reuse_tok: Option<LlvmVal>,
    ) -> LlvmVal {
        if let Some(t) = out_ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            if let Some(tok) = reuse_tok {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tok);
            }
            let expected = self.catalog.get(agg_id).fields.clone();
            let coerced: Vec<LlvmVal> = vals
                .into_iter()
                .zip(expected)
                .map(|(v, fty)| self.coerce(v, fty))
                .collect();
            return emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, 0, &coerced);
        }
        self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            TAG_ADT,
            "0",
            &vals,
        )
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles Perceus last-use unique-field move and general closed-record update"
    )]
    pub(super) fn lower_record_update_by_label(
        &mut self,
        record: &SpecExpr,
        updates: &[(String, SpecExpr)],
        out_ty: Option<&TypeRef>,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if self.is_fallback_abi()
            || self.is_open_or_unknown_record_ty(out_ty)
            || (out_ty.is_none() && matches!(record.rep, ValueRep::Boxed))
        {
            return self.lower_dict_record_update(record, updates, live_after);
        }
        let base_fields = self
            .resolve_record_fields(expr_type(record).or(out_ty))
            .ok_or_else(|| CodegenError::at(span, "cannot resolve record update base layout"))?;
        let out_fields = self
            .resolve_record_fields(out_ty.or_else(|| expr_type(record)))
            .ok_or_else(|| CodegenError::at(span, "cannot resolve record update result layout"))?;

        let mut base_live = live_after.clone();
        for (_, expr) in updates {
            collect_used_locals(expr, &self.direct_closures, &mut base_live);
        }
        let base_rec = uncoerced(record);
        if let SpecExprKind::Local(base_name) = &base_rec.kind
            && updates.len() == 1
            && out_fields.len() == base_fields.len()
            && self.owned.contains_key(base_name)
            && !live_after.contains(base_name)
            && !self.is_protected_outer(base_name)
            && self.moved_record_field.is_none()
            && let Some(base_val) = self.locals.get(base_name).cloned()
            && let LlvmType::Agg(agg_id) = base_val.ty
            && let Some(upd_idx) = base_fields.iter().position(|(l, _)| l == &updates[0].0)
            && let Some(uses_field) = super::expr_borrow::single_record_field_use(
                &updates[0].1,
                base_name,
                &updates[0].0,
                upd_idx,
            )
        {
            self.owned.remove(base_name);
            let mut extracted = Vec::with_capacity(base_fields.len());
            for i in 0..base_fields.len() {
                extracted.push(emit_extract_unboxed_field(
                    self.catalog,
                    &mut self.fw,
                    &base_val,
                    agg_id,
                    0,
                    i,
                ));
            }
            let old_upd = extracted[upd_idx].clone();
            if uses_field {
                self.moved_record_field =
                    Some((base_name.clone(), updates[0].0.clone(), upd_idx, old_upd));
            } else if self.catalog.is_managed(old_upd.ty) {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old_upd);
            }
            let upd_val = self.lower_expr_live(&updates[0].1, live_after)?;
            if let Some((_, _, _, unconsumed)) = self.moved_record_field.take()
                && self.catalog.is_managed(unconsumed.ty)
            {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unconsumed);
            }
            let mut vals = Vec::with_capacity(out_fields.len());
            for (label, fty) in &out_fields {
                if label == &updates[0].0 {
                    vals.push(self.coerce(upd_val.clone(), *fty));
                } else if let Some(idx) = base_fields.iter().position(|(l, _)| l == label) {
                    vals.push(self.coerce(extracted[idx].clone(), *fty));
                } else {
                    return Err(CodegenError::at(
                        span,
                        format!("missing field `{label}` in record update"),
                    ));
                }
            }
            let out_is_unboxed = out_ty.is_some_and(|t| {
                matches!(self.catalog.resolve_type(self.program, t), LlvmType::Agg(_))
            });
            let reuse_tok = if out_is_unboxed {
                None
            } else {
                self.pending_reuse.take()
            };
            return Ok(self.finish_record_build(vals, out_ty, reuse_tok));
        }
        let (base_val, rel_base) = self.borrow_expr(base_rec, &base_live)?;

        let mut live_vec = vec![BTreeSet::new(); updates.len()];
        let mut acc = live_after.clone();
        collect_used_locals(base_rec, &self.direct_closures, &mut acc);
        for i in (0..updates.len()).rev() {
            live_vec[i].clone_from(&acc);
            collect_used_locals(&updates[i].1, &self.direct_closures, &mut acc);
        }
        let mut evaled_updates: BTreeMap<String, LlvmVal> = BTreeMap::new();
        for ((label, expr), lv) in updates.iter().zip(&live_vec) {
            let v = self.lower_expr_live(expr, lv)?;
            evaled_updates.insert(label.clone(), v);
        }

        let base_ftypes: Vec<LlvmType> = base_fields.iter().map(|(_, t)| *t).collect();
        let base_is_dict = base_val.ty == LlvmType::Ptr
            && (matches!(record.rep, ValueRep::Boxed) || self.is_dict_record_ty(expr_type(record)));
        let base_boxed = expr_type(record)
            .or(out_ty)
            .is_some_and(|t| self.catalog.resolve_type(self.program, t).is_agg());
        let mut vals = Vec::with_capacity(out_fields.len());
        for (label, fty) in &out_fields {
            if let Some(updated) = evaled_updates.remove(label) {
                vals.push(self.coerce(updated, *fty));
            } else if let Some(idx) = base_fields.iter().position(|(l, _)| l == label) {
                let extracted = if base_val.ty == LlvmType::Ptr && !base_boxed {
                    self.emit_heap_record_field_get(&base_val, label, &base_ftypes, idx)
                } else if base_is_dict {
                    self.emit_dict_record_get(&base_val, label, idx, *fty)
                } else {
                    self.extract_record_field(&base_val, &base_ftypes, idx, base_boxed, span)?
                };
                vals.push(self.coerce(extracted, *fty));
            } else {
                return Err(CodegenError::at(
                    span,
                    format!("missing field `{label}` in record update"),
                ));
            }
        }
        let release_base_local = !rel_base
            && match &base_rec.kind {
                SpecExprKind::Local(name)
                    if self.owned.contains_key(name)
                        && !live_after.contains(name)
                        && !self.is_protected_outer(name) =>
                {
                    self.owned.remove(name);
                    true
                }
                _ => false,
            };
        let release_base = rel_base || release_base_local;
        let out_is_unboxed =
            out_ty.is_some_and(|t| self.catalog.resolve_type(self.program, t).is_agg());
        let reuse_tok = if !out_is_unboxed && release_base && base_val.ty == LlvmType::Ptr {
            Some(emit_drop_reuse_ptr(
                self.mw,
                self.rt,
                &mut self.fw,
                &base_val,
            ))
        } else {
            if release_base {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &base_val);
            }
            (!out_is_unboxed)
                .then(|| self.pending_reuse.take())
                .flatten()
        };
        Ok(self.finish_record_build(vals, out_ty, reuse_tok))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "extracts a field from either a dict-backed or fixed-layout record"
    )]
    pub(super) fn extract_record_or_dict_field(
        &mut self,
        rec: &LlvmVal,
        is_dict: bool,
        label: &str,
        ftypes: &[LlvmType],
        idx: usize,
        boxed: bool,
        target_ty: LlvmType,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        if rec.ty == LlvmType::Ptr && !boxed {
            Ok(self.emit_heap_record_field_get(rec, label, ftypes, idx))
        } else if is_dict {
            Ok(self.emit_dict_record_get(rec, label, idx, target_ty))
        } else {
            self.extract_record_field(rec, ftypes, idx, boxed, span)
        }
    }

    pub(super) fn coerce_large_tuple_vals(
        &mut self,
        vals: Vec<LlvmVal>,
        elems: &[SpecExpr],
        whole: &SpecExpr,
    ) -> Vec<LlvmVal> {
        if matches!(whole.rep, ValueRep::Boxed) || self.is_fallback_abi() {
            return vals
                .into_iter()
                .map(|v| self.coerce(v, LlvmType::Ptr))
                .collect();
        }
        if let Some(IrType::Tuple(elem_tys)) = whole.ty.as_deref()
            && elem_tys.len() == vals.len()
        {
            return vals
                .into_iter()
                .zip(elems)
                .zip(elem_tys)
                .map(|((v, e), ety)| {
                    let v = if matches!(e.rep, ValueRep::Boxed) && v.ty == LlvmType::Ptr {
                        self.emit_unbox_large_agg_if_needed(v, ety)
                    } else {
                        v
                    };
                    let fty = self.catalog.resolve_type(self.program, ety);
                    self.coerce(v, fty)
                })
                .collect();
        }
        vals
    }

    pub(super) fn coerce_large_record_vals(
        &mut self,
        vals: Vec<LlvmVal>,
        whole: &SpecExpr,
    ) -> Vec<LlvmVal> {
        if let Some((fields, false)) = super::record_dict::resolve_record_shape(
            self.program,
            &self.catalog.index,
            whole.ty.as_ref(),
        ) && fields.len() == vals.len()
        {
            return vals
                .into_iter()
                .zip(&fields)
                .map(|(v, (_, fty_ref))| {
                    let fty = self.catalog.resolve_type(self.program, fty_ref);
                    self.coerce(v, fty)
                })
                .collect();
        }
        vals
    }
}
