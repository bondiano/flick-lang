//! Zero-allocation static devirtualization for `SpecDict::Structural` (`Show`,
//! `Eq`, `Ord`, `Hash` on tuples and closed records) and typed HAMT key
//! comparator generation for composite/BigInt `HashMap` keys on `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{IrType, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::{emit_extract_unboxed_field, emit_unbox_value};

fn unwrap_box(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}

fn expr_type_deep(expr: &SpecExpr) -> Option<&TypeRef> {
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
        SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) => {
            expr_type_deep(inner)
        }
        _ => None,
    }
}

pub(super) struct StructuralLayout {
    is_record: bool,
    is_unboxed_agg_ty: bool,
    labels: Vec<String>,
    field_llvm: Vec<LlvmType>,
    field_ir: Vec<TypeRef>,
}

impl FnLower<'_> {
    /// Attempts direct unboxed lowering of `App(MethodCall { dict, name }, args)`
    /// for `SpecDict::Structural` (and `Super(Structural, "Eq")`), avoiding all
    /// dictionary allocation and field boxing.
    pub(super) fn try_lower_static_method_app(
        &mut self,
        dict: &SpecDict,
        method: &str,
        args: &[&SpecExpr],
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let resolved = resolve_structural_dict(dict);
        let Some((class, field_dicts)) = resolved else {
            return Ok(None);
        };
        match (class.as_str(), method, args.len()) {
            ("Show", "show", 1) => {
                let raw0 = unwrap_box(args[0]);
                let ty0 = expr_type_deep(args[0]).or_else(|| expr_type_deep(raw0));
                let Some(layout) = self.resolve_structural_layout(ty0, &field_dicts) else {
                    return Ok(None);
                };
                let v = self.lower_expr_live(raw0, live_after)?;
                let out =
                    self.emit_structural_show(&v, &layout, &field_dicts, live_after, expr.span)?;
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                Ok(Some(out))
            }
            ("Eq", "eq", 2) => {
                let raw0 = unwrap_box(args[0]);
                let raw1 = unwrap_box(args[1]);
                let ty = expr_type_deep(args[0])
                    .or_else(|| expr_type_deep(raw0))
                    .or_else(|| expr_type_deep(args[1]))
                    .or_else(|| expr_type_deep(raw1));
                let Some(layout) = self.resolve_structural_layout(ty, &field_dicts) else {
                    return Ok(None);
                };
                let mut l_live = live_after.clone();
                collect_used_locals(raw1, &self.direct_closures, &mut l_live);
                let lv = self.lower_expr_live(raw0, &l_live)?;
                let rv = self.lower_expr_live(raw1, live_after)?;
                let out = self.emit_structural_eq(
                    &lv,
                    &rv,
                    &layout,
                    &field_dicts,
                    live_after,
                    expr.span,
                )?;
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rv);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lv);
                Ok(Some(out))
            }
            ("Ord", "compare", 2) => {
                let raw0 = unwrap_box(args[0]);
                let raw1 = unwrap_box(args[1]);
                let ty = expr_type_deep(args[0])
                    .or_else(|| expr_type_deep(raw0))
                    .or_else(|| expr_type_deep(args[1]))
                    .or_else(|| expr_type_deep(raw1));
                let Some(layout) = self.resolve_structural_layout(ty, &field_dicts) else {
                    return Ok(None);
                };
                let mut l_live = live_after.clone();
                collect_used_locals(raw1, &self.direct_closures, &mut l_live);
                let lv = self.lower_expr_live(raw0, &l_live)?;
                let rv = self.lower_expr_live(raw1, live_after)?;
                let out = self.emit_structural_ord(
                    &lv,
                    &rv,
                    &layout,
                    &field_dicts,
                    live_after,
                    expr.span,
                )?;
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rv);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lv);
                Ok(Some(out))
            }
            ("Hash", "hash", 1) => {
                let raw0 = unwrap_box(args[0]);
                let ty0 = expr_type_deep(args[0]).or_else(|| expr_type_deep(raw0));
                let Some(layout) = self.resolve_structural_layout(ty0, &field_dicts) else {
                    return Ok(None);
                };
                let v = self.lower_expr_live(raw0, live_after)?;
                let out =
                    self.emit_structural_hash(&v, &layout, &field_dicts, live_after, expr.span)?;
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                Ok(Some(out))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn resolve_structural_layout(
        &mut self,
        ty: Option<&TypeRef>,
        field_dicts: &[SpecDict],
    ) -> Option<StructuralLayout> {
        let t = ty?;
        if let IrType::Tuple(elems) = &**t
            && elems.len() == field_dicts.len()
        {
            let field_llvm = elems
                .iter()
                .map(|et| self.catalog.resolve_type(self.program, et))
                .collect();
            return Some(StructuralLayout {
                is_record: false,
                is_unboxed_agg_ty: self.catalog.resolve_type(self.program, t).is_agg(),
                labels: Vec::new(),
                field_llvm,
                field_ir: elems.clone(),
            });
        }
        if let Some(rec) = self.resolve_record_fields_for_pat(Some(t))
            && rec.len() == field_dicts.len()
        {
            return Some(StructuralLayout {
                is_record: true,
                is_unboxed_agg_ty: self.catalog.resolve_type(self.program, t).is_agg(),
                labels: rec.iter().map(|(l, _, _)| l.clone()).collect(),
                field_llvm: rec.iter().map(|(_, lt, _)| *lt).collect(),
                field_ir: rec.into_iter().map(|(_, _, it)| it).collect(),
            });
        }
        None
    }

    fn extract_structural_field(
        &mut self,
        val: &LlvmVal,
        layout: &StructuralLayout,
        idx: usize,
    ) -> LlvmVal {
        if val.ty == LlvmType::Ptr
            && layout.is_record
            && (self.is_fallback_abi() || layout.is_unboxed_agg_ty || layout.labels.is_empty())
        {
            return self.emit_dict_record_get(
                val,
                &layout.labels[idx],
                idx,
                layout.field_llvm[idx],
            );
        }
        if val.ty == LlvmType::Ptr
            && !layout.is_record
            && (self.is_fallback_abi()
                || layout.field_llvm.len() <= super::unboxed::MAX_UNBOXED_FIELDS)
        {
            let ptr_tys = vec![LlvmType::Ptr; layout.field_llvm.len()];
            let raw =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, val, &ptr_tys, idx);
            let fty = layout.field_llvm[idx];
            if fty == LlvmType::Ptr {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                return raw;
            }
            return emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw,
                fty,
                false,
            );
        }
        let fld = match val.ty {
            LlvmType::Agg(agg_id) => {
                emit_extract_unboxed_field(self.catalog, &mut self.fw, val, agg_id, 0, idx)
            }
            LlvmType::Ptr => self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                val,
                &layout.field_llvm,
                idx,
            ),
            _ => val.clone(),
        };
        if self.catalog.is_managed(fld.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &fld);
        }
        fld
    }

    pub(super) fn emit_structural_show(
        &mut self,
        val: &LlvmVal,
        layout: &StructuralLayout,
        field_dicts: &[SpecDict],
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let open = if layout.is_record {
            if layout.labels.is_empty() {
                "{  }"
            } else {
                "{ "
            }
        } else {
            "("
        };
        let mut acc = self.rt.emit_utf16_literal(self.mw, &mut self.fw, open);
        if layout.is_record && layout.labels.is_empty() {
            return Ok(acc);
        }
        let comma = self.rt.emit_utf16_literal(self.mw, &mut self.fw, ", ");
        for i in 0..field_dicts.len() {
            if i > 0 {
                acc = self
                    .rt
                    .emit_utf16_concat_owned(self.mw, &mut self.fw, &acc, &comma);
            }
            if layout.is_record {
                let prefix = format!("{} = ", layout.labels[i]);
                let p_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, &prefix);
                acc = self
                    .rt
                    .emit_utf16_concat_owned(self.mw, &mut self.fw, &acc, &p_lit);
            }
            let fld = self.extract_structural_field(val, layout, i);
            let shown = self.emit_dict_method_on_vals(
                &field_dicts[i],
                "show",
                &[fld],
                Some(&layout.field_ir[i]),
                LlvmType::Ptr,
                live_after,
                span,
            )?;
            acc = self
                .rt
                .emit_utf16_concat_owned(self.mw, &mut self.fw, &acc, &shown);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &shown);
        }
        let close = if layout.is_record { " }" } else { ")" };
        let close_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, close);
        acc = self
            .rt
            .emit_utf16_concat_owned(self.mw, &mut self.fw, &acc, &close_lit);
        Ok(acc)
    }

    pub(super) fn emit_structural_eq(
        &mut self,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
        layout: &StructuralLayout,
        field_dicts: &[SpecDict],
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        if field_dicts.is_empty() {
            return Ok(LlvmVal::new(LlvmType::I1, "true"));
        }
        let res_slot = self.fw.fresh_reg("seq.res");
        self.fw.emit_alloca(&res_slot, "i1");
        self.fw.emit(&format!("store i1 false, ptr {res_slot}"));
        let lbl_done = self.fw.fresh_label("seq.done");
        for i in 0..field_dicts.len() {
            let lf = self.extract_structural_field(lhs, layout, i);
            let rf = self.extract_structural_field(rhs, layout, i);
            let eq = self.emit_dict_method_on_vals(
                &field_dicts[i],
                "eq",
                &[lf, rf],
                Some(&layout.field_ir[i]),
                LlvmType::I1,
                live_after,
                span,
            )?;
            let lbl_next = self.fw.fresh_label("seq.next");
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_next}, label %{lbl_done}",
                eq.repr
            ));
            self.fw.start_block(&lbl_next);
        }
        self.fw.emit(&format!("store i1 true, ptr {res_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_done}"));
        self.fw.start_block(&lbl_done);
        let out = self.fw.fresh_reg("seq.out");
        self.fw.emit(&format!("{out} = load i1, ptr {res_slot}"));
        Ok(LlvmVal::new(LlvmType::I1, out))
    }

    pub(super) fn emit_structural_ord(
        &mut self,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
        layout: &StructuralLayout,
        field_dicts: &[SpecDict],
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        if field_dicts.is_empty() {
            return Ok(LlvmVal::new(LlvmType::I32, "1"));
        }
        let res_slot = self.fw.fresh_reg("sord.res");
        self.fw.emit_alloca(&res_slot, "i32");
        self.fw.emit(&format!("store i32 1, ptr {res_slot}"));
        let lbl_done = self.fw.fresh_label("sord.done");
        for i in 0..field_dicts.len() {
            let lf = self.extract_structural_field(lhs, layout, i);
            let rf = self.extract_structural_field(rhs, layout, i);
            let cmp = self.emit_dict_method_on_vals(
                &field_dicts[i],
                "compare",
                &[lf, rf],
                Some(&layout.field_ir[i]),
                LlvmType::I32,
                live_after,
                span,
            )?;
            self.fw
                .emit(&format!("store i32 {}, ptr {res_slot}", cmp.repr));
            let is_eq = self.fw.fresh_reg("sord.eq");
            self.fw
                .emit(&format!("{is_eq} = icmp eq i32 {}, 1", cmp.repr));
            let lbl_next = self.fw.fresh_label("sord.next");
            self.fw.emit_term(&format!(
                "br i1 {is_eq}, label %{lbl_next}, label %{lbl_done}"
            ));
            self.fw.start_block(&lbl_next);
        }
        self.fw.emit_term(&format!("br label %{lbl_done}"));
        self.fw.start_block(&lbl_done);
        let out = self.fw.fresh_reg("sord.out");
        self.fw.emit(&format!("{out} = load i32, ptr {res_slot}"));
        Ok(LlvmVal::new(LlvmType::I32, out))
    }

    pub(super) fn emit_structural_hash(
        &mut self,
        val: &LlvmVal,
        layout: &StructuralLayout,
        field_dicts: &[SpecDict],
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let mut h = LlvmVal::new(LlvmType::I32, "11");
        for i in 0..field_dicts.len() {
            let fld = self.extract_structural_field(val, layout, i);
            let fh = self.emit_dict_method_on_vals(
                &field_dicts[i],
                "hash",
                &[fld],
                Some(&layout.field_ir[i]),
                LlvmType::I32,
                live_after,
                span,
            )?;
            let mul = self.fw.fresh_reg("sh.m");
            let add = self.fw.fresh_reg("sh.a");
            self.fw.emit(&format!("{mul} = mul i32 {}, 31", h.repr));
            self.fw.emit(&format!("{add} = add i32 {mul}, {}", fh.repr));
            h = LlvmVal::new(LlvmType::I32, add);
        }
        Ok(h)
    }
}

pub(super) fn resolve_structural_dict(dict: &SpecDict) -> Option<(String, Vec<SpecDict>)> {
    match dict {
        SpecDict::Structural { class, fields } => Some((class.clone(), fields.clone())),
        SpecDict::Super { dict: inner, class } if class == "Eq" => {
            let (_, fields) = resolve_structural_dict(inner)?;
            let eq_fields = fields
                .into_iter()
                .map(|f| SpecDict::Super {
                    dict: Box::new(f),
                    class: "Eq".to_owned(),
                })
                .collect();
            Some(("Eq".to_owned(), eq_fields))
        }
        _ => None,
    }
}
