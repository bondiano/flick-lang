//! Short-circuiting pattern matching test lowering (`test_pat_short_circuit`) for `FnLower`.

use flick_backend_support::specialize::SpecPat;
use flick_ir::{BinOp, Lit, Span, TypeRef};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_load};
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_binary_scalar, emit_scalar_lit};
use super::ownership::emit_release_val;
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
                    let cmp = self.fw.fresh_reg("ptag");
                    self.fw
                        .emit(&format!("{cmp} = icmp eq i32 {tag_repr}, {}", info.tag));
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
                        None,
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
                        None,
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
            SpecPat::Record { fields, .. } => {
                let rec_fields = self
                    .resolve_record_fields_for_pat(scrut_ty)
                    .ok_or_else(|| {
                        CodegenError::at(span, "cannot resolve closed record layout for pattern")
                    })?;
                let ftypes: Vec<LlvmType> = rec_fields.iter().map(|(_, t, _)| *t).collect();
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
                    let fld = match val.ty {
                        LlvmType::Agg(agg_id) => emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            val,
                            agg_id,
                            0,
                            idx,
                        ),
                        LlvmType::Ptr => self.rt.emit_load_aggregate_field(
                            &mut self.fw,
                            self.catalog,
                            val,
                            &ftypes,
                            idx,
                        ),
                        _ => {
                            return Err(CodegenError::at(
                                span,
                                "record pattern on non-aggregate value",
                            ));
                        }
                    };
                    self.test_pat_short_circuit(
                        sub,
                        &fld,
                        Some(&rec_fields[idx].2),
                        span,
                        fail_lbl,
                        false,
                        None,
                        binders,
                        moved_unboxed_slots,
                    )?;
                }
                Ok(())
            }
            SpecPat::List(items, rest) => {
                self.rt.require_array(self.mw);
                let len = self.fw.fresh_reg("plen");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_array_len(ptr {})",
                    val.repr
                ));
                let expected = u32::try_from(items.len()).unwrap_or(u32::MAX);
                let cmp_op = if rest.is_some() { "uge" } else { "eq" };
                let cmp = self.fw.fresh_reg("plcmp");
                self.fw
                    .emit(&format!("{cmp} = icmp {cmp_op} i32 {len}, {expected}"));
                let cont = self.fw.fresh_label("pat.lok");
                self.emit_match_br(&cmp, &cont, fail_lbl, match_arm_hint);
                self.fw.start_block(&cont);

                let elem_ref = collection_item_type(scrut_ty).cloned();
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref.as_ref(),
                    self.rt.profile.pointer_bits,
                );
                for (i, sub) in items.iter().enumerate() {
                    let loaded = emit_array_element_load(
                        self,
                        val,
                        &LlvmVal::new(LlvmType::I32, i.to_string()),
                        elem_ty,
                        elem_size,
                        elem_kind,
                    );
                    // `emit_array_element_load` already retained pointer elements; drop one ref
                    // only if not bound so `settle_arm_ownership` retains cleanly.
                    if elem_kind == 1 {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
                    }
                    self.test_pat_short_circuit(
                        sub,
                        &loaded,
                        elem_ref.as_ref(),
                        span,
                        fail_lbl,
                        false,
                        None,
                        binders,
                        moved_unboxed_slots,
                    )?;
                }
                if let Some(rest_pat) = rest {
                    let tail = self.fw.fresh_reg("ptail");
                    self.fw.emit(&format!(
                        "{tail} = call ptr @flick_array_tail_slice(ptr {}, i32 {expected})",
                        val.repr
                    ));
                    let tail_val = LlvmVal::new(LlvmType::Ptr, tail);
                    // Tail slice is freshly allocated (rc == 1); if bound, arm will own it.
                    match &**rest_pat {
                        SpecPat::Wild => {
                            emit_release_val(
                                self.catalog,
                                self.mw,
                                self.rt,
                                &mut self.fw,
                                &tail_val,
                            );
                        }
                        SpecPat::Bind(name) => {
                            binders.push(ExtractedBinder {
                                name: name.clone(),
                                val: tail_val,
                                is_whole_scrutinee: false,
                                pre_owned: true,
                            });
                        }
                        other => {
                            self.test_pat_short_circuit(
                                other,
                                &tail_val,
                                scrut_ty,
                                span,
                                fail_lbl,
                                false,
                                None,
                                binders,
                                moved_unboxed_slots,
                            )?;
                            emit_release_val(
                                self.catalog,
                                self.mw,
                                self.rt,
                                &mut self.fw,
                                &tail_val,
                            );
                        }
                    }
                }
                Ok(())
            }
            SpecPat::Or(alts) if !alts.is_empty() => {
                let mut names = Vec::new();
                collect_pat_binders(&alts[0], &mut names);
                if !names.is_empty() {
                    return Err(CodegenError::at(
                        span,
                        "or-patterns with bindings are not yet supported on native target",
                    ));
                }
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
                Ok(())
            }
            SpecPat::Or(_) => Err(CodegenError::at(
                span,
                "empty or-pattern is not supported on native target",
            )),
        }
    }
}
