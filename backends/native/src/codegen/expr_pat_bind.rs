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
    if params.len() != val_sig.len() || params.iter().all(|p| matches!(p.pat, SpecPat::Bind(_))) {
        for ((pname, _), val) in val_sig.iter().zip(val_args) {
            lower.bind_param(pname.clone(), val.clone());
        }
        return Ok(());
    }
    let fun_param_tys: Vec<TypeRef> = def
        .body
        .ty
        .as_ref()
        .map_or_default(|t| split_fun_type(t, params.len()).0);
    let mut body_used = BTreeSet::new();
    collect_used_locals(body, &lower.direct_closures, &mut body_used);
    for (idx, ((p, (pname, _)), val)) in params.iter().zip(val_sig).zip(val_args).enumerate() {
        if matches!(p.pat, SpecPat::Bind(_)) {
            lower.bind_param(pname.clone(), val.clone());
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
                for (i, sub) in pats.iter().enumerate() {
                    let fld = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &val,
                        &ftypes,
                        i,
                    );
                    if self.catalog.is_managed(fld.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &fld);
                    }
                    self.bind_irrefutable_pat(sub, fld, elem_tys.get(i), live_after, span)?;
                }
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                Ok(())
            }
            SpecPat::Record { fields, .. } => {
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
                        LlvmType::Ptr => {
                            let loaded = self.rt.emit_load_aggregate_field(
                                &mut self.fw,
                                self.catalog,
                                &val,
                                &ftypes,
                                idx,
                            );
                            if self.catalog.is_managed(loaded.ty) {
                                emit_retain_val(
                                    self.catalog,
                                    self.mw,
                                    self.rt,
                                    &mut self.fw,
                                    &loaded,
                                );
                            }
                            loaded
                        }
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
                if info.is_enum || val.ty == LlvmType::I32 {
                    return Ok(());
                }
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
                let use_tys = if field_tys.len() >= args.len() {
                    field_tys
                } else {
                    info.field_types
                };
                for (i, sub) in args.iter().enumerate() {
                    let fld = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &val,
                        &use_tys,
                        i,
                    );
                    if self.catalog.is_managed(fld.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &fld);
                    }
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
}
