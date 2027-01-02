//! Short-circuiting pattern matching test lowering (`test_pat_short_circuit`) for `FnLower`.

use flick_backend_support::specialize::SpecPat;
use flick_ir::{BinOp, Lit, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_binary_scalar, emit_scalar_lit};
use super::pattern::{aggregate_field_types, collect_pat_binders};
use super::types::LlvmType;
use super::unboxed::{emit_extract_unboxed_field, emit_test_unboxed_tag};

/// One binder extracted during pattern matching before ownership settlement.
pub(super) struct ExtractedBinder {
    pub(super) name: String,
    pub(super) val: LlvmVal,
    /// True if `val` aliases the whole top-level scrutinee (`Bind` / `As`).
    pub(super) is_whole_scrutinee: bool,
    /// True if `val` is already freshly owned (e.g. a `[x, ...rest]` tail slice)
    /// and must NOT be retained again on arm entry (and must be released if unused).
    pub(super) pre_owned: bool,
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
        match_arm_hint: Option<(u32, u32)>,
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
                    pre_owned: false,
                });
                Ok(())
            }
            SpecPat::Lit(Lit::BigInt(s)) => {
                let lit_val = self.emit_bigint_lit(s);
                let vp = self.coerce(val.clone(), LlvmType::Ptr);
                let eq = self.fw.fresh_reg("pbi.eq");
                self.fw.emit(&format!(
                    "{eq} = call i1 @flick_bigint_eq(ptr {}, ptr {})",
                    vp.repr, lit_val.repr
                ));
                let cont = self.fw.fresh_label("pat.ok");
                self.emit_match_br(&eq, &cont, fail_lbl, match_arm_hint);
                self.fw.start_block(&cont);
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
                    let vp = self.coerce(val.clone(), LlvmType::Ptr);
                    self.rt
                        .emit_utf16_eq(self.mw, &mut self.fw, &vp, &lit_val, false)
                } else if val.ty == LlvmType::Ptr {
                    let unboxed = super::unboxed::emit_unbox_value(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut self.fw,
                        val,
                        lit_val.ty,
                        false,
                    );
                    emit_binary_scalar(&mut self.fw, BinOp::Eq, &unboxed, &lit_val, None, span)?
                } else {
                    let coerced = self.coerce(lit_val, val.ty);
                    emit_binary_scalar(&mut self.fw, BinOp::Eq, val, &coerced, None, span)?
                };
                let cont = self.fw.fresh_label("pat.ok");
                self.emit_match_br(&ok.repr, &cont, fail_lbl, match_arm_hint);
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
                if let flick_ir::Rep::Literal(flick_ir::EnumLit::String(ref s)) = info.rep {
                    let lit_val = self.rt.emit_utf16_literal(self.mw, &mut self.fw, s);
                    let vp = self.coerce(val.clone(), LlvmType::Ptr);
                    let eq = self
                        .rt
                        .emit_utf16_eq(self.mw, &mut self.fw, &vp, &lit_val, false);
                    let cont = self.fw.fresh_label("pat.ok");
                    self.emit_match_br(&eq.repr, &cont, fail_lbl, match_arm_hint);
                    self.fw.start_block(&cont);
                    return Ok(());
                }
                if info.is_enum || val.ty == LlvmType::I32 {
                    let tag_repr = if val.ty == LlvmType::Ptr {
                        super::unboxed::emit_unbox_value(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            val,
                            LlvmType::I32,
                            false,
                        )
                        .repr
                    } else {
                        val.repr.clone()
                    };
                    let expected_lit = match info.rep {
                        flick_ir::Rep::Literal(flick_ir::EnumLit::Int(n)) => n.to_string(),
                        _ => info.tag.to_string(),
                    };
                    let cmp = self.fw.fresh_reg("ptag");
                    self.fw
                        .emit(&format!("{cmp} = icmp eq i32 {tag_repr}, {expected_lit}"));
                    let cont = self.fw.fresh_label("pat.ok");
                    self.emit_match_br(&cmp, &cont, fail_lbl, match_arm_hint);
                    self.fw.start_block(&cont);
                    return Ok(());
                }

                if let LlvmType::Agg(agg_id) = val.ty {
                    let tag_ok =
                        emit_test_unboxed_tag(self.catalog, &mut self.fw, val, agg_id, info.tag);
                    if tag_ok.repr != "true" {
                        let cont = self.fw.fresh_label("pat.ok");
                        self.emit_match_br(&tag_ok.repr, &cont, fail_lbl, match_arm_hint);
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
                            None,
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
                self.emit_match_br(&cmp, &cont, fail_lbl, match_arm_hint);
                self.fw.start_block(&cont);

                let field_tys = self
                    .catalog
                    .resolve_ctor_fields(self.program, ctor, scrut_ty);
                let mut use_tys = if field_tys.len() >= info.field_types.len() {
                    field_tys
                } else {
                    info.field_types.clone()
                };
                if args.len() > use_tys.len() {
                    use_tys.resize(args.len(), LlvmType::Ptr);
                }
                let uniformly_boxed = self
                    .catalog
                    .resolve_ctor_type(self.program, ctor, scrut_ty)
                    .is_agg();
                let slot_tys: Vec<LlvmType> = if uniformly_boxed {
                    vec![LlvmType::Ptr; use_tys.len()]
                } else {
                    let mut st = info.field_types;
                    if st.len() < use_tys.len() {
                        st.resize(use_tys.len(), LlvmType::Ptr);
                    }
                    st
                };
                for (i, sub) in args.iter().enumerate() {
                    self.test_heap_agg_field(
                        val,
                        &slot_tys,
                        i,
                        use_tys[i],
                        sub,
                        ctor.fields.get(i),
                        span,
                        fail_lbl,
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
                            None,
                            binders,
                            moved_unboxed_slots,
                        )?;
                    }
                    return Ok(());
                }
                let ftypes = aggregate_field_types(self.program, self.catalog, scrut_ty)
                    .unwrap_or_else(|| vec![LlvmType::Ptr; pats.len()]);
                let uniformly_boxed = pats.len() <= super::unboxed::MAX_UNBOXED_FIELDS
                    || self.is_fallback_abi()
                    || scrut_ty
                        .is_some_and(|t| self.catalog.resolve_type(self.program, t).is_agg());
                let slot_tys = if uniformly_boxed {
                    vec![LlvmType::Ptr; ftypes.len()]
                } else {
                    ftypes.clone()
                };
                for (i, sub) in pats.iter().enumerate() {
                    self.test_heap_agg_field(
                        val,
                        &slot_tys,
                        i,
                        ftypes[i],
                        sub,
                        None,
                        span,
                        fail_lbl,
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
                    pre_owned: false,
                });
                self.test_pat_short_circuit(
                    inner,
                    val,
                    scrut_ty,
                    span,
                    fail_lbl,
                    false,
                    match_arm_hint,
                    binders,
                    moved_unboxed_slots,
                )
            }
            SpecPat::Record { fields, .. } => self.test_record_pat(
                fields,
                val,
                scrut_ty,
                span,
                fail_lbl,
                binders,
                moved_unboxed_slots,
            ),
            SpecPat::List(items, rest) => self.test_list_pat(
                items,
                rest.as_deref(),
                val,
                scrut_ty,
                span,
                fail_lbl,
                match_arm_hint,
                binders,
                moved_unboxed_slots,
            ),
            SpecPat::Or(alts) if !alts.is_empty() => {
                let mut names = Vec::new();
                collect_pat_binders(&alts[0], &mut names);
                if names.is_empty() {
                    let ok_lbl = self.fw.fresh_label("pat.or.ok");
                    for (i, alt) in alts.iter().enumerate() {
                        let next_alt = if i + 1 == alts.len() {
                            fail_lbl.to_owned()
                        } else {
                            self.fw.fresh_label(&format!("pat.or.next{i}"))
                        };
                        self.test_pat_short_circuit(
                            alt,
                            val,
                            scrut_ty,
                            span,
                            &next_alt,
                            false,
                            None,
                            binders,
                            moved_unboxed_slots,
                        )?;
                        self.fw.emit_term(&format!("br label %{ok_lbl}"));
                        if i + 1 < alts.len() {
                            self.fw.start_block(&next_alt);
                        }
                    }
                    self.fw.start_block(&ok_lbl);
                    return Ok(());
                }
                self.test_or_pat_with_binders(alts, &names, val, scrut_ty, span, fail_lbl, binders)
            }
            SpecPat::Or(_) => Err(CodegenError::at(
                span,
                "empty or-pattern is not supported on native target",
            )),
        }
    }
}
