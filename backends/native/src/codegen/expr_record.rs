//! Closed-record field-by-label projection, record updates, and `RecordOverlay`
//! lowering with unboxed SSA struct reconstruction and Perceus `DropReuse` fallback.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{IrType, Span, TypeInterner, TypeRef, cmp_utf16};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{
    collect_used_locals, emit_drop_reuse_ptr, emit_release_val, emit_retain_val,
};
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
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

fn expand_type_alias(program: &flick_ir::Program, ty: &TypeRef) -> Option<TypeRef> {
    let IrType::Named { module, name, args } = &**ty else {
        return None;
    };
    let td = program
        .modules
        .iter()
        .find_map(|m| (m.name == *module).then(|| m.types.iter().find(|td| td.name == *name))?)?;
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

impl FnLower<'_> {
    pub(super) fn resolve_record_fields_for_pat(
        &mut self,
        ty: Option<&TypeRef>,
    ) -> Option<Vec<(String, LlvmType, TypeRef)>> {
        let mut cur = ty?.clone();
        for _ in 0..8 {
            match &*cur {
                IrType::Record { fields, .. } => {
                    let mut sorted: Vec<(String, TypeRef)> =
                        fields.iter().map(|(l, t)| (l.clone(), t.clone())).collect();
                    sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                    return Some(
                        sorted
                            .into_iter()
                            .map(|(l, t)| {
                                let lt = self.catalog.resolve_type(self.program, &t);
                                (l, lt, t)
                            })
                            .collect(),
                    );
                }
                IrType::Named { .. } => {
                    cur = expand_type_alias(self.program, &cur)?;
                }
                _ => return None,
            }
        }
        None
    }

    fn resolve_record_fields(&mut self, ty: Option<&TypeRef>) -> Option<Vec<(String, LlvmType)>> {
        let mut cur = ty?.clone();
        for _ in 0..8 {
            match &*cur {
                IrType::Record { fields, .. } => {
                    let mut sorted: Vec<(String, TypeRef)> =
                        fields.iter().map(|(l, t)| (l.clone(), t.clone())).collect();
                    sorted.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
                    return Some(
                        sorted
                            .into_iter()
                            .map(|(l, t)| (l, self.catalog.resolve_type(self.program, &t)))
                            .collect(),
                    );
                }
                IrType::Named { .. } => {
                    cur = expand_type_alias(self.program, &cur)?;
                }
                _ => return None,
            }
        }
        None
    }

    fn extract_record_field(
        &mut self,
        rec: &LlvmVal,
        ftypes: &[LlvmType],
        index: usize,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let out = match rec.ty {
            LlvmType::Agg(agg_id) => {
                emit_extract_unboxed_field(self.catalog, &mut self.fw, rec, agg_id, 0, index)
            }
            LlvmType::Ptr => {
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, rec, ftypes, index)
            }
            _ => {
                return Err(CodegenError::at(
                    span,
                    "field projection on non-aggregate value",
                ));
            }
        };
        if self.catalog.is_managed(out.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &out);
        }
        Ok(out)
    }

    pub(super) fn extract_record_field_borrowed(
        &mut self,
        rec: &LlvmVal,
        record_expr: &SpecExpr,
        label: &str,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let fields = self
            .resolve_record_fields(expr_type(record_expr))
            .ok_or_else(|| {
                CodegenError::at(span, format!("cannot resolve layout for `.{label}`"))
            })?;
        let index = fields
            .iter()
            .position(|(l, _)| l == label)
            .ok_or_else(|| CodegenError::at(span, format!("unknown record field `{label}`")))?;
        let ftypes: Vec<LlvmType> = fields.iter().map(|(_, t)| *t).collect();
        match rec.ty {
            LlvmType::Agg(agg_id) => Ok(emit_extract_unboxed_field(
                self.catalog,
                &mut self.fw,
                rec,
                agg_id,
                0,
                index,
            )),
            LlvmType::Ptr => Ok(self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                rec,
                &ftypes,
                index,
            )),
            _ => Err(CodegenError::at(
                span,
                "field projection on non-aggregate value",
            )),
        }
    }

    pub(super) fn lower_field_by_label(
        &mut self,
        record: &SpecExpr,
        label: &str,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let SpecExprKind::Local(rname) = &uncoerced(record).kind
            && self
                .moved_record_field
                .as_ref()
                .is_some_and(|(mname, mlabel, _, _)| mname == rname && mlabel == label)
            && let Some((_, _, _, moved_val)) = self.moved_record_field.take()
        {
            return Ok(moved_val);
        }
        let Some(fields) = self.resolve_record_fields(expr_type(record)) else {
            if label == "_tag" {
                let (rec, rel_rec) = self.borrow_expr(record, live_after)?;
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
                    LlvmType::Ptr => self.rt.emit_load_ctor_tag(&mut self.fw, &rec),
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
        let (rec, rel_rec) = self.borrow_expr(record, live_after)?;
        let out = self.extract_record_field(&rec, &ftypes, index, span)?;
        if rel_rec {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
        }
        Ok(out)
    }

    fn finish_record_build(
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
        let mut vals = Vec::with_capacity(out_fields.len());
        for (label, fty) in &out_fields {
            if let Some(updated) = evaled_updates.remove(label) {
                vals.push(self.coerce(updated, *fty));
            } else if let Some(idx) = base_fields.iter().position(|(l, _)| l == label) {
                let extracted = self.extract_record_field(&base_val, &base_ftypes, idx, span)?;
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
        let out_is_unboxed = out_ty.is_some_and(|t| {
            matches!(self.catalog.resolve_type(self.program, t), LlvmType::Agg(_))
        });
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
            if out_is_unboxed {
                None
            } else {
                self.pending_reuse.take()
            }
        };
        Ok(self.finish_record_build(vals, out_ty, reuse_tok))
    }

    pub(super) fn lower_record_overlay(
        &mut self,
        left: &SpecExpr,
        right: &SpecExpr,
        out_ty: Option<&TypeRef>,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let SpecExprKind::Record { fields, .. } = &uncoerced(right).kind {
            return self.lower_record_update_by_label(left, fields, out_ty, span, live_after);
        }
        let left_fields = self
            .resolve_record_fields(expr_type(left).or(out_ty))
            .ok_or_else(|| CodegenError::at(span, "cannot resolve left record overlay layout"))?;
        let right_fields = self
            .resolve_record_fields(expr_type(right))
            .ok_or_else(|| CodegenError::at(span, "cannot resolve right record overlay layout"))?;
        let out_fields = self
            .resolve_record_fields(out_ty)
            .ok_or_else(|| CodegenError::at(span, "cannot resolve record overlay result layout"))?;

        let mut left_live = live_after.clone();
        collect_used_locals(right, &self.direct_closures, &mut left_live);
        let (lval, rel_l) = self.borrow_expr(left, &left_live)?;
        let (rval, rel_r) = self.borrow_expr(right, live_after)?;
        let ltypes: Vec<LlvmType> = left_fields.iter().map(|(_, t)| *t).collect();
        let rtypes: Vec<LlvmType> = right_fields.iter().map(|(_, t)| *t).collect();

        let mut vals = Vec::with_capacity(out_fields.len());
        for (label, fty) in &out_fields {
            let v = if let Some(idx) = right_fields.iter().position(|(l, _)| l == label) {
                self.extract_record_field(&rval, &rtypes, idx, span)?
            } else if let Some(idx) = left_fields.iter().position(|(l, _)| l == label) {
                self.extract_record_field(&lval, &ltypes, idx, span)?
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
        let out_is_unboxed = out_ty.is_some_and(|t| {
            matches!(self.catalog.resolve_type(self.program, t), LlvmType::Agg(_))
        });
        let reuse_tok = if !out_is_unboxed && rel_l && lval.ty == LlvmType::Ptr {
            Some(emit_drop_reuse_ptr(self.mw, self.rt, &mut self.fw, &lval))
        } else {
            if rel_l {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lval);
            }
            if out_is_unboxed {
                None
            } else {
                self.pending_reuse.take()
            }
        };
        Ok(self.finish_record_build(vals, out_ty, reuse_tok))
    }
}
