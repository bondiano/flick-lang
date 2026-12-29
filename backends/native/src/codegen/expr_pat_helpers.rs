//! Pattern-matching helpers for heap-ADT field unboxing, record patterns, and binding or-patterns.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::SpecPat;
use flick_ir::{Span, TypeRef};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_load};
use super::expr::FnLower;
use super::expr_pat::ExtractedBinder;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::LlvmType;
use super::unboxed::emit_extract_unboxed_field;

/// Whether `pat` is syntactically irrefutable (matches every value of its type).
pub(super) fn is_irrefutable_pat(pat: &SpecPat) -> bool {
    match pat {
        SpecPat::Wild | SpecPat::Bind(_) | SpecPat::Lit(flick_ir::Lit::Unit) => true,
        SpecPat::As(inner, _) => is_irrefutable_pat(inner),
        SpecPat::Tuple(ps) => ps.iter().all(is_irrefutable_pat),
        SpecPat::Record { fields, .. } => fields.iter().all(|(_, _, p)| is_irrefutable_pat(p)),
        _ => false,
    }
}

type RecordPatField = (String, Option<(usize, u64)>, SpecPat);

impl FnLower<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "loads and tests one field of a heap TAG_ADT, unboxing canonical Ptr slots"
    )]
    pub(super) fn test_heap_agg_field(
        &mut self,
        val: &LlvmVal,
        slot_tys: &[LlvmType],
        index: usize,
        target: LlvmType,
        sub: &SpecPat,
        field_ty: Option<&TypeRef>,
        span: Span,
        fail_lbl: &str,
        binders: &mut Vec<ExtractedBinder>,
        moved_unboxed_slots: &mut Vec<usize>,
    ) -> Result<(), CodegenError> {
        let fld = if slot_tys[index] == LlvmType::Ptr && target != LlvmType::Ptr {
            if matches!(sub, SpecPat::Wild) {
                return Ok(());
            }
            let raw =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, val, slot_tys, index);
            if !self.catalog.is_managed(target) {
                super::unboxed::emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &raw,
                    target,
                    false,
                )
            } else if let SpecPat::Bind(name) = sub {
                let unb = super::unboxed::emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &raw,
                    target,
                    false,
                );
                binders.push(ExtractedBinder {
                    name: name.clone(),
                    val: unb,
                    is_whole_scrutinee: false,
                    pre_owned: true,
                });
                return Ok(());
            } else {
                raw
            }
        } else {
            self.rt
                .emit_load_aggregate_field(&mut self.fw, self.catalog, val, slot_tys, index)
        };
        self.test_pat_short_circuit(
            sub,
            &fld,
            field_ty,
            span,
            fail_lbl,
            false,
            None,
            binders,
            moved_unboxed_slots,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches dict-backed, unboxed Agg, and closed TAG_ADT record patterns"
    )]
    pub(super) fn test_record_pat(
        &mut self,
        fields: &[RecordPatField],
        val: &LlvmVal,
        scrut_ty: Option<&TypeRef>,
        span: Span,
        fail_lbl: &str,
        binders: &mut Vec<ExtractedBinder>,
        moved_unboxed_slots: &mut Vec<usize>,
    ) -> Result<(), CodegenError> {
        if val.ty == LlvmType::Ptr && self.is_dict_record_ty(scrut_ty) {
            let rec_fields = self.resolve_record_fields_for_pat(scrut_ty);
            for (label, _, sub) in fields {
                let found = rec_fields
                    .as_ref()
                    .and_then(|rf| rf.iter().enumerate().find(|(_, (l, _, _))| l == label));
                let (fallback_idx, field_ir) =
                    found.map_or((0, None), |(idx, (_, _, ir))| (idx, Some(ir)));
                self.test_dict_record_pat_field(
                    val,
                    label,
                    fallback_idx,
                    field_ir,
                    sub,
                    span,
                    fail_lbl,
                    binders,
                    moved_unboxed_slots,
                )?;
            }
            return Ok(());
        }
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
                    CodegenError::at(span, format!("unknown record pattern field `{label}`"))
                })?;
            match val.ty {
                LlvmType::Agg(agg_id) => {
                    let fld =
                        emit_extract_unboxed_field(self.catalog, &mut self.fw, val, agg_id, 0, idx);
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
                LlvmType::Ptr => {
                    self.test_heap_agg_field(
                        val,
                        &ftypes,
                        idx,
                        ftypes[idx],
                        sub,
                        Some(&rec_fields[idx].2),
                        span,
                        fail_lbl,
                        binders,
                        moved_unboxed_slots,
                    )?;
                }
                _ => {
                    return Err(CodegenError::at(
                        span,
                        "record pattern on non-aggregate value",
                    ));
                }
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "lowers binding or-patterns via normalized owned phi merges across alternatives"
    )]
    pub(super) fn test_or_pat_with_binders(
        &mut self,
        alts: &[SpecPat],
        names: &[&str],
        val: &LlvmVal,
        scrut_ty: Option<&TypeRef>,
        span: Span,
        fail_lbl: &str,
        binders: &mut Vec<ExtractedBinder>,
    ) -> Result<(), CodegenError> {
        let mut uniq: Vec<String> = Vec::new();
        for &n in names {
            if !uniq.iter().any(|u| u == n) {
                uniq.push(n.to_owned());
            }
        }
        let ok_lbl = self.fw.fresh_label("pat.or.ok");
        let mut alt_results: Vec<(String, Vec<(String, LlvmVal)>)> = Vec::with_capacity(alts.len());
        for (i, alt) in alts.iter().enumerate() {
            let next_alt = if i + 1 == alts.len() {
                fail_lbl.to_owned()
            } else {
                self.fw.fresh_label(&format!("pat.or.next{i}"))
            };
            let mut local_binders = Vec::new();
            let mut local_moved = Vec::new();
            self.test_pat_short_circuit(
                alt,
                val,
                scrut_ty,
                span,
                &next_alt,
                false,
                None,
                &mut local_binders,
                &mut local_moved,
            )?;
            let mut owned_vals = Vec::with_capacity(uniq.len());
            for uname in &uniq {
                let b = local_binders
                    .iter()
                    .find(|eb| eb.name == *uname)
                    .ok_or_else(|| {
                        CodegenError::at(
                            span,
                            format!("or-pattern alternative missing binder `{uname}`"),
                        )
                    })?;
                if !b.pre_owned && self.catalog.is_managed(b.val.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                }
                owned_vals.push((uname.clone(), b.val.clone()));
            }
            let end_blk = self.fw.current_block.clone();
            self.fw.emit_term(&format!("br label %{ok_lbl}"));
            alt_results.push((end_blk, owned_vals));
            if i + 1 < alts.len() {
                self.fw.start_block(&next_alt);
            }
        }
        self.fw.start_block(&ok_lbl);
        for (bidx, uname) in uniq.iter().enumerate() {
            let bty = alt_results[0].1[bidx].1.ty;
            let mut incoming = String::new();
            for (ai, (blk, vals)) in alt_results.iter().enumerate() {
                if ai > 0 {
                    incoming.push_str(", ");
                }
                let _ = write!(incoming, "[ {}, %{blk} ]", vals[bidx].1.repr);
            }
            let phi_reg = self.fw.fresh_reg("or.b");
            self.fw
                .emit(&format!("{phi_reg} = phi {} {incoming}", bty.ir_name()));
            binders.push(ExtractedBinder {
                name: uname.clone(),
                val: LlvmVal::new(bty, phi_reg),
                is_whole_scrutinee: false,
                pre_owned: true,
            });
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "tests list length, head elements with safe elem_box lifetimes, and rest slice"
    )]
    pub(super) fn test_list_pat(
        &mut self,
        items: &[SpecPat],
        rest: Option<&SpecPat>,
        val: &LlvmVal,
        scrut_ty: Option<&TypeRef>,
        span: Span,
        fail_lbl: &str,
        match_arm_hint: Option<(u32, u32)>,
        binders: &mut Vec<ExtractedBinder>,
        moved_unboxed_slots: &mut Vec<usize>,
    ) -> Result<(), CodegenError> {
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
        let mut cur_fail = fail_lbl.to_owned();
        for (i, sub) in items.iter().enumerate() {
            let loaded = emit_array_element_load(
                self,
                val,
                &LlvmVal::new(LlvmType::I32, i.to_string()),
                elem_ty,
                elem_size,
                elem_kind,
            );
            if elem_kind == 1 {
                match sub {
                    SpecPat::Wild => {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
                    }
                    SpecPat::Bind(name) => {
                        binders.push(ExtractedBinder {
                            name: name.clone(),
                            val: loaded,
                            is_whole_scrutinee: false,
                            pre_owned: true,
                        });
                    }
                    other => {
                        let sub_fail = self.fw.fresh_label("pat.lrel");
                        self.test_pat_short_circuit(
                            other,
                            &loaded,
                            elem_ref.as_ref(),
                            span,
                            &sub_fail,
                            false,
                            None,
                            binders,
                            moved_unboxed_slots,
                        )?;
                        let ok_next = self.fw.fresh_label("pat.lokn");
                        self.fw.emit_term(&format!("br label %{ok_next}"));
                        self.fw.start_block(&sub_fail);
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
                        self.fw.emit_term(&format!("br label %{cur_fail}"));
                        self.fw.start_block(&ok_next);
                        cur_fail = sub_fail;
                        binders.push(ExtractedBinder {
                            name: String::new(),
                            val: loaded,
                            is_whole_scrutinee: false,
                            pre_owned: true,
                        });
                    }
                }
            } else {
                self.test_pat_short_circuit(
                    sub,
                    &loaded,
                    elem_ref.as_ref(),
                    span,
                    &cur_fail,
                    false,
                    None,
                    binders,
                    moved_unboxed_slots,
                )?;
            }
        }
        if let Some(rest_pat) = rest {
            let tail = self.fw.fresh_reg("ptail");
            self.fw.emit(&format!(
                "{tail} = call ptr @flick_array_tail_slice(ptr {}, i32 {expected})",
                val.repr
            ));
            let tail_val = LlvmVal::new(LlvmType::Ptr, tail);
            match rest_pat {
                SpecPat::Wild => {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tail_val);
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
                        &cur_fail,
                        false,
                        None,
                        binders,
                        moved_unboxed_slots,
                    )?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &tail_val);
                }
            }
        }
        Ok(())
    }

    /// Binds an `Each` element pattern, branching to `on_fail` (after releasing
    /// `elem_val`) when `pat` is refutable and does not match.
    pub(super) fn bind_each_pat_or_skip(
        &mut self,
        pat: &SpecPat,
        elem_val: LlvmVal,
        elem_ref: Option<&TypeRef>,
        body_live: &BTreeSet<String>,
        span: Span,
        on_fail: impl FnOnce(&mut Self),
    ) -> Result<(), CodegenError> {
        if is_irrefutable_pat(pat) {
            return self.bind_irrefutable_pat(pat, elem_val, elem_ref, body_live, span);
        }
        let lbl_pok = self.fw.fresh_label("each.pok");
        let lbl_pfail = self.fw.fresh_label("each.pfail");
        let mut binders = Vec::new();
        let mut moved_slots = Vec::new();
        self.test_pat_short_circuit(
            pat,
            &elem_val,
            elem_ref,
            span,
            &lbl_pfail,
            true,
            None,
            &mut binders,
            &mut moved_slots,
        )?;
        self.fw.emit_term(&format!("br label %{lbl_pok}"));
        self.fw.start_block(&lbl_pfail);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &elem_val);
        on_fail(self);
        self.fw.start_block(&lbl_pok);
        let mut whole_moved = false;
        for b in binders {
            let used = body_live.contains(&b.name);
            if b.is_whole_scrutinee && used && !whole_moved {
                whole_moved = true;
                self.bind_local_owned(b.name, b.val, body_live);
            } else if b.pre_owned {
                if used {
                    self.bind_local_owned(b.name, b.val, body_live);
                } else {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                }
            } else if used {
                if self.catalog.is_managed(b.val.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                }
                self.bind_local_owned(b.name, b.val, body_live);
            }
        }
        if !whole_moved {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &elem_val);
        }
        Ok(())
    }
}
