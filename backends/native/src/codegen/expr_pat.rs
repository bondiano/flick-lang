//! Short-circuiting pattern matching test lowering (`test_pat_short_circuit`) for `FnLower`.

use flick_backend_support::specialize::SpecPat;
use flick_ir::{BinOp, Lit, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_binary_scalar, emit_scalar_lit};
use super::pattern::aggregate_field_types;
use super::types::LlvmType;
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag};

/// One binder extracted during pattern matching before ownership settlement.
pub(super) struct ExtractedBinder {
    pub(super) name: String,
    pub(super) val: LlvmVal,
    /// True if `val` aliases the whole top-level scrutinee (`Bind` / `As`).
    pub(super) is_whole_scrutinee: bool,
}

impl FnLower<'_> {
    /// Short-circuiting pattern test: branches immediately to `fail_lbl` on mismatch
    /// so fields of a non-matching constructor are never loaded.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "recursive short-circuit pattern matcher tracking top-level scrutinee identity"
    )]
    pub(super) fn test_pat_short_circuit(
        &mut self,
        pat: &SpecPat,
        val: &LlvmVal,
        scrut_ty: Option<&TypeRef>,
        span: Span,
        fail_lbl: &str,
        is_root: bool,
        binders: &mut Vec<ExtractedBinder>,
        moved_unboxed_slots: &mut Vec<usize>,
    ) -> Result<(), CodegenError> {
        match pat {
            SpecPat::Wild => Ok(()),
            SpecPat::Bind(name) => {
                binders.push(ExtractedBinder {
                    name: name.clone(),
                    val: val.clone(),
                    is_whole_scrutinee: is_root,
                });
                Ok(())
            }
            SpecPat::Lit(lit) => {
                let lit_val = match lit {
                    Lit::String(s) => self.rt.emit_utf16_literal(self.mw, &mut self.fw, s),
                    other => emit_scalar_lit(other, span)?.ok_or_else(|| {
                        CodegenError::at(span, "unsupported literal pattern on native")
                    })?,
                };
                let ok = if matches!(lit, Lit::String(_)) {
                    self.rt
                        .emit_utf16_eq(self.mw, &mut self.fw, val, &lit_val, false)
                } else {
                    let coerced = self.coerce(lit_val, val.ty);
                    emit_binary_scalar(&mut self.fw, BinOp::Eq, val, &coerced, None, span)?
                };
                let cont = self.fw.fresh_label("pat.ok");
                self.fw.emit_term(&format!(
                    "br i1 {}, label %{cont}, label %{fail_lbl}",
                    ok.repr
                ));
                self.fw.start_block(&cont);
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
                    let cmp = self.fw.fresh_reg("ptag");
                    self.fw
                        .emit(&format!("{cmp} = icmp eq i32 {}, {}", val.repr, info.tag));
                    let cont = self.fw.fresh_label("pat.ok");
                    self.fw
                        .emit_term(&format!("br i1 {cmp}, label %{cont}, label %{fail_lbl}"));
                    self.fw.start_block(&cont);
                    return Ok(());
                }

                if let LlvmType::Agg(agg_id) = val.ty {
                    let tag_ok =
                        emit_test_unboxed_tag(self.catalog, &mut self.fw, val, agg_id, info.tag);
                    if tag_ok.repr != "true" {
                        let cont = self.fw.fresh_label("pat.ok");
                        self.fw.emit_term(&format!(
                            "br i1 {}, label %{cont}, label %{fail_lbl}",
                            tag_ok.repr
                        ));
                        self.fw.start_block(&cont);
                    }
                    for (i, sub) in args.iter().enumerate() {
                        let fld = emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            val,
                            agg_id,
                            info.tag,
                            i,
                        );
                        moved_unboxed_slots.push(i);
                        self.test_pat_short_circuit(
                            sub,
                            &fld,
                            ctor.fields.get(i),
                            span,
                            fail_lbl,
                            false,
                            binders,
                            moved_unboxed_slots,
                        )?;
                    }
                    return Ok(());
                }

                // Boxed heap ADT (`LlvmType::Ptr`): test tag BEFORE loading any fields.
                let tag_val = self.rt.emit_load_ctor_tag(&mut self.fw, val);
                let cmp = self.fw.fresh_reg("ptag");
                self.fw.emit(&format!(
                    "{cmp} = icmp eq i32 {}, {}",
                    tag_val.repr, info.tag
                ));
                let cont = self.fw.fresh_label("pat.ok");
                self.fw
                    .emit_term(&format!("br i1 {cmp}, label %{cont}, label %{fail_lbl}"));
                self.fw.start_block(&cont);

                let field_tys = self
                    .catalog
                    .resolve_ctor_fields(self.program, ctor, scrut_ty);
                let use_tys = if field_tys.len() >= args.len() {
                    field_tys
                } else {
                    info.field_types
                };
                for (i, sub) in args.iter().enumerate() {
                    let fld = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        val,
                        &use_tys,
                        i,
                    );
                    self.test_pat_short_circuit(
                        sub,
                        &fld,
                        ctor.fields.get(i),
                        span,
                        fail_lbl,
                        false,
                        binders,
                        moved_unboxed_slots,
                    )?;
                }
                Ok(())
            }
            SpecPat::Tuple(pats) => {
                if let LlvmType::Agg(agg_id) = val.ty {
                    for (i, sub) in pats.iter().enumerate() {
                        let fld = emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            val,
                            agg_id,
                            0,
                            i,
                        );
                        self.test_pat_short_circuit(
                            sub,
                            &fld,
                            None,
                            span,
                            fail_lbl,
                            false,
                            binders,
                            moved_unboxed_slots,
                        )?;
                    }
                    return Ok(());
                }
                let ftypes = aggregate_field_types(self.program, self.catalog, scrut_ty)
                    .ok_or_else(|| {
                        CodegenError::at(span, "cannot resolve tuple layout for pattern match")
                    })?;
                for (i, sub) in pats.iter().enumerate() {
                    let fld = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        val,
                        &ftypes,
                        i,
                    );
                    self.test_pat_short_circuit(
                        sub,
                        &fld,
                        None,
                        span,
                        fail_lbl,
                        false,
                        binders,
                        moved_unboxed_slots,
                    )?;
                }
                Ok(())
            }
            SpecPat::As(inner, name) => {
                binders.push(ExtractedBinder {
                    name: name.clone(),
                    val: val.clone(),
                    is_whole_scrutinee: is_root,
                });
                self.test_pat_short_circuit(
                    inner,
                    val,
                    scrut_ty,
                    span,
                    fail_lbl,
                    false,
                    binders,
                    moved_unboxed_slots,
                )
            }
            _ => Err(CodegenError::at(
                span,
                "unsupported pattern form on native target",
            )),
        }
    }
}
