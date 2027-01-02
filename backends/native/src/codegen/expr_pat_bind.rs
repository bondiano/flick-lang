//! Irrefutable pattern destructuring (`let`, lambda, and top-level function parameters).

use std::collections::BTreeSet;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecializedDef, ValueRep,
};
use flick_ir::{IrType, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::aggregate_field_types;
use super::tail_trampoline::FnSig;
use super::types::{LlvmType, split_fun_type};
use super::unboxed::emit_extract_unboxed_field;

/// Binds top-level definition parameters, destructuring any non-trivial parameter patterns.
pub(super) fn bind_def_params(
    lower: &mut FnLower<'_>,
    def: &SpecializedDef,
    sig: &FnSig,
    vals: &[LlvmVal],
) -> Result<(), CodegenError> {
    let dcount = sig.dict_count.min(vals.len());
    for ((dname, _), val) in sig.params[..dcount].iter().zip(&vals[..dcount]) {
        lower.bind_param(dname.clone(), val.clone());
    }
    let val_sig = &sig.params[dcount..];
    let val_args = &vals[dcount..];
    let (params, body): (&[SpecParam], &SpecExpr) = match &def.body.kind {
        SpecExprKind::Lambda { params, body } => (params.as_slice(), body.as_ref()),
        _ => (&[], &def.body),
    };
    let fun_param_tys: Vec<TypeRef> = def
        .ty
        .as_ref()
        .or(def.body.ty.as_ref())
        .map_or_default(|t| split_fun_type(t, val_sig.len()).0);
    if !lower.is_fallback_abi() {
        for ((pname, _), pty) in val_sig.iter().zip(&fun_param_tys) {
            if let Some((fp, fr)) = FnLower::peel_one_fun(pty) {
                let pt = lower.catalog.resolve_type(lower.program, &fp);
                let rt = lower.catalog.resolve_type(lower.program, &fr);
                lower.local_lambda_abis.insert(pname.clone(), (pt, rt));
            }
        }
    }
    if params.len() != val_sig.len() || params.iter().all(|p| matches!(p.pat, SpecPat::Bind(_))) {
        for ((pname, _), val) in val_sig.iter().zip(val_args) {
            lower.bind_param(pname.clone(), val.clone());
            if lower.is_fallback_abi() {
                lower.boxed_params.insert(pname.clone());
            }
        }
        return Ok(());
    }
    let mut body_used = BTreeSet::new();
    collect_used_locals(body, &lower.direct_closures, &mut body_used);
    for (idx, ((p, (pname, _)), val)) in params.iter().zip(val_sig).zip(val_args).enumerate() {
        if matches!(p.pat, SpecPat::Bind(_)) {
            lower.bind_param(pname.clone(), val.clone());
            if lower.is_fallback_abi() {
                lower.boxed_params.insert(pname.clone());
            }
        } else {
            let pty_ref = match &p.rep {
                ValueRep::Unboxed(t) => Some(t),
                ValueRep::Boxed => fun_param_tys.get(idx),
            };
            lower.bind_irrefutable_pat(&p.pat, val.clone(), pty_ref, &body_used, def.span)?;
        }
    }
    Ok(())
}

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "irrefutable destructuring for wild, bind, as, tuple, record, and newtype patterns"
    )]
    pub(super) fn bind_irrefutable_pat(
        &mut self,
        pat: &SpecPat,
        val: LlvmVal,
        ty: Option<&TypeRef>,
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<(), CodegenError> {
        match pat {
            SpecPat::Wild | SpecPat::Lit(flick_ir::Lit::Unit) => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                Ok(())
            }
            SpecPat::Bind(name) => {
                self.bind_local_owned(name.clone(), val, live_after);
                Ok(())
            }
            SpecPat::As(inner, name) => {
                if self.catalog.is_managed(val.ty) && live_after.contains(name) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                }
                self.bind_local_owned(name.clone(), val.clone(), live_after);
                self.bind_irrefutable_pat(inner, val, ty, live_after, span)
            }
            SpecPat::Tuple(pats) => {
                let elem_tys: &[TypeRef] = match ty.map(|t| &**t) {
                    Some(IrType::Tuple(ts)) => ts.as_slice(),
                    _ => &[],
                };
                let val = if val.ty == LlvmType::Ptr
                    && let Some(t) = ty
                    && self.catalog.resolve_type(self.program, t).is_agg()
                {
                    self.emit_unbox_large_agg_if_needed(val, t)
                } else {
                    val
                };
                if let LlvmType::Agg(agg_id) = val.ty {
                    for (i, sub) in pats.iter().enumerate() {
                        let fld = emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            &val,
                            agg_id,
                            0,
                            i,
                        );
                        self.bind_irrefutable_pat(sub, fld, elem_tys.get(i), live_after, span)?;
                    }
                    return Ok(());
                }
                let ftypes = aggregate_field_types(self.program, self.catalog, ty)
                    .unwrap_or_else(|| vec![LlvmType::Ptr; pats.len()]);
                let uniform =
                    pats.len() <= super::unboxed::MAX_UNBOXED_FIELDS || self.is_fallback_abi();
                let slot_tys = if uniform {
                    vec![LlvmType::Ptr; ftypes.len()]
                } else {
                    ftypes.clone()
                };
                for (i, sub) in pats.iter().enumerate() {
                    let raw = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &val,
                        &slot_tys,
                        i,
                    );
                    let fld = if slot_tys[i] == LlvmType::Ptr && ftypes[i] != LlvmType::Ptr {
                        super::unboxed::emit_unbox_value(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &raw,
                            ftypes[i],
                            false,
                        )
                    } else {
                        if self.catalog.is_managed(raw.ty) {
                            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                        }
                        if !self.is_fallback_abi()
                            && raw.ty == LlvmType::Ptr
                            && let Some(ety) = elem_tys.get(i)
                            && self.type_needs_boundary_adapt(ety, 0)
                        {
                            self.emit_unbox_boundary_field(raw, ety)
                        } else {
                            raw
                        }
                    };
                    self.bind_irrefutable_pat(sub, fld, elem_tys.get(i), live_after, span)?;
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                Ok(())
            }
            SpecPat::Record { fields, .. } => {
                let val = if val.ty == LlvmType::Ptr
                    && let Some(t) = ty
                    && self.catalog.resolve_type(self.program, t).is_agg()
                {
                    self.emit_unbox_large_agg_if_needed(val, t)
                } else {
                    val
                };
                if val.ty == LlvmType::Ptr && self.is_dict_record_ty(ty) {
                    let rec_fields = self.resolve_record_fields_for_pat(ty);
                    for (label, _, sub) in fields {
                        let found = rec_fields
                            .as_ref()
                            .and_then(|rf| rf.iter().enumerate().find(|(_, (l, _, _))| l == label));
                        let (fallback_idx, target_ty, field_ir) = found
                            .map_or((0, LlvmType::Ptr, None), |(idx, (_, lt, ir))| {
                                (idx, *lt, Some(ir))
                            });
                        let fld = self.emit_dict_record_get(&val, label, fallback_idx, target_ty);
                        self.bind_irrefutable_pat(sub, fld, field_ir, live_after, span)?;
                    }
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                    return Ok(());
                }
                let rec_fields = self.resolve_record_fields_for_pat(ty).ok_or_else(|| {
                    CodegenError::at(
                        span,
                        "cannot resolve closed record layout for destructuring",
                    )
                })?;
                let ftypes: Vec<LlvmType> = rec_fields.iter().map(|(_, t, _)| *t).collect();
                let mut bound_indices = BTreeSet::new();
                for (label, _, sub) in fields {
                    let idx = rec_fields
                        .iter()
                        .position(|(l, _, _)| l == label)
                        .ok_or_else(|| {
                            CodegenError::at(
                                span,
                                format!("unknown record pattern field `{label}`"),
                            )
                        })?;
                    bound_indices.insert(idx);
                    let fld = match val.ty {
                        LlvmType::Agg(agg_id) => emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            &val,
                            agg_id,
                            0,
                            idx,
                        ),
                        LlvmType::Ptr => self.emit_heap_record_field_get(&val, label, &ftypes, idx),
                        _ => {
                            return Err(CodegenError::at(
                                span,
                                "record pattern on non-aggregate value",
                            ));
                        }
                    };
                    self.bind_irrefutable_pat(
                        sub,
                        fld,
                        Some(&rec_fields[idx].2),
                        live_after,
                        span,
                    )?;
                }
                if let LlvmType::Agg(agg_id) = val.ty {
                    for (idx, (_, fty, _)) in rec_fields.iter().enumerate() {
                        if !bound_indices.contains(&idx) && self.catalog.is_managed(*fty) {
                            let fld = emit_extract_unboxed_field(
                                self.catalog,
                                &mut self.fw,
                                &val,
                                agg_id,
                                0,
                                idx,
                            );
                            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fld);
                        }
                    }
                } else if val.ty == LlvmType::Ptr {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                }
                Ok(())
            }
            SpecPat::Con { ctor, args, .. } => {
                let info = self
                    .registry
                    .lookup(&ctor.module, &ctor.name)
                    .cloned()
                    .ok_or_else(|| {
                        CodegenError::at(
                            span,
                            format!(
                                "unknown constructor pattern `{}.{}`",
                                ctor.module, ctor.name
                            ),
                        )
                    })?;
                if info.is_enum
                    || val.ty == LlvmType::I32
                    || matches!(info.rep, flick_ir::Rep::Literal(_))
                {
                    return Ok(());
                }
                let val = if val.ty == LlvmType::Ptr
                    && let LlvmType::Agg(agg_id) =
                        self.catalog.resolve_ctor_type(self.program, ctor, ty)
                {
                    super::unboxed::emit_unbox_value(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut self.fw,
                        &val,
                        LlvmType::Agg(agg_id),
                        true,
                    )
                } else {
                    val
                };
                if let LlvmType::Agg(agg_id) = val.ty {
                    for (i, sub) in args.iter().enumerate() {
                        let fld = emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            &val,
                            agg_id,
                            info.tag,
                            i,
                        );
                        self.bind_irrefutable_pat(sub, fld, ctor.fields.get(i), live_after, span)?;
                    }
                    return Ok(());
                }
                let field_tys = self.catalog.resolve_ctor_fields(self.program, ctor, ty);
                let mut use_tys = if field_tys.len() >= info.field_types.len() {
                    field_tys
                } else {
                    info.field_types.clone()
                };
                if args.len() > use_tys.len() {
                    use_tys.resize(args.len(), LlvmType::Ptr);
                }
                let mut slot_tys = info.field_types;
                if slot_tys.len() < use_tys.len() {
                    slot_tys.resize(use_tys.len(), LlvmType::Ptr);
                }
                for (i, sub) in args.iter().enumerate() {
                    let raw = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &val,
                        &slot_tys,
                        i,
                    );
                    let fld = if slot_tys[i] == LlvmType::Ptr && use_tys[i] != LlvmType::Ptr {
                        super::unboxed::emit_unbox_value(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &raw,
                            use_tys[i],
                            false,
                        )
                    } else {
                        if self.catalog.is_managed(raw.ty) {
                            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                        }
                        raw
                    };
                    self.bind_irrefutable_pat(sub, fld, ctor.fields.get(i), live_after, span)?;
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                Ok(())
            }
            _ => Err(CodegenError::at(
                span,
                "unsupported irrefutable pattern on native target",
            )),
        }
    }

    pub(super) fn resolve_record_fields_for_pat(
        &mut self,
        ty: Option<&TypeRef>,
    ) -> Option<Vec<(String, LlvmType, TypeRef)>> {
        let (sorted, _) =
            super::record_dict::resolve_record_shape(self.program, &self.catalog.index, ty)?;
        Some(
            sorted
                .into_iter()
                .map(|(l, t)| {
                    let lt = self.catalog.resolve_type(self.program, &t);
                    (l, lt, t)
                })
                .collect(),
        )
    }

    pub(super) fn resolve_record_fields(
        &mut self,
        ty: Option<&TypeRef>,
    ) -> Option<Vec<(String, LlvmType)>> {
        let (sorted, _) =
            super::record_dict::resolve_record_shape(self.program, &self.catalog.index, ty)?;
        Some(
            sorted
                .into_iter()
                .map(|(l, t)| (l, self.catalog.resolve_type(self.program, &t)))
                .collect(),
        )
    }

    /// Loads field `index` as an owned value from a heap `TAG_ADT` record/tuple
    /// pointer `rec`, unboxing uniformly-boxed `Ptr` slots when `uniformly_boxed`.
    pub(super) fn load_heap_field_owned(
        &mut self,
        rec: &LlvmVal,
        ftypes: &[LlvmType],
        index: usize,
        uniformly_boxed: bool,
    ) -> LlvmVal {
        if uniformly_boxed {
            let ptr_tys = vec![LlvmType::Ptr; ftypes.len()];
            let raw =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, rec, &ptr_tys, index);
            let fty = ftypes[index];
            if fty == LlvmType::Ptr {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &raw);
                return raw;
            }
            return super::unboxed::emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &raw,
                fty,
                false,
            );
        }
        let loaded =
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, rec, ftypes, index);
        if self.catalog.is_managed(loaded.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
        }
        loaded
    }

    /// Reads field `label`/`index` from a heap record `Ptr` that may be either a
    /// monomorphic `TAG_ADT` or a polymorphic `FLICK_TAG_DICT`.
    pub(super) fn emit_heap_record_field_get(
        &mut self,
        rec: &LlvmVal,
        label: &str,
        ftypes: &[LlvmType],
        index: usize,
    ) -> LlvmVal {
        let fty = ftypes[index];
        self.rt.require_dict(self.mw);
        let is_d = self.fw.fresh_reg("hrec.isd");
        let is_dict = self.fw.fresh_reg("hrec.dict");
        self.fw.emit(&format!(
            "{is_d} = call i32 @flick_struct_is_dict(ptr {})",
            rec.repr
        ));
        self.fw.emit(&format!("{is_dict} = icmp ne i32 {is_d}, 0"));
        let l_dict = self.fw.fresh_label("hrec.d");
        let l_adt = self.fw.fresh_label("hrec.a");
        let l_done = self.fw.fresh_label("hrec.done");
        self.fw
            .emit_term(&format!("br i1 {is_dict}, label %{l_dict}, label %{l_adt}"));
        self.fw.start_block(&l_dict);
        let dv = self.emit_dict_record_get(rec, label, index, fty);
        let dict_end = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_adt);
        let av = self.load_heap_field_owned(rec, ftypes, index, false);
        let adt_end = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_done);
        let res = self.fw.fresh_reg("hrec.v");
        self.fw.emit(&format!(
            "{res} = phi {} [ {}, %{dict_end} ], [ {}, %{adt_end} ]",
            fty.ir_name(),
            dv.repr,
            av.repr
        ));
        LlvmVal::new(fty, res)
    }
}
