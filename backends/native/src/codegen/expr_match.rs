//! Pattern matching and irrefutable destructuring lowering for `SpecPat`,
//! supporting unboxed `%flick_agg_*` structs, short-circuiting constructor checks,
//! exact Perceus ownership transfer, and in-place `DropReuse`/`Reuse` (`#2534`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecExprKind, SpecPat};
use flick_ir::{Span, TypeRef};

use super::CodegenError;
use super::expr::{FnLower, expand_direct_closure_captures};
use super::expr_pat::ExtractedBinder;
use super::numeric::LlvmVal;
use super::ownership::{
    arm_unconditionally_constructs_heap_adt, collect_used_locals, emit_drop_reuse_ptr,
    emit_release_val, emit_retain_val,
};
use super::pattern::aggregate_field_types;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::emit_extract_unboxed_field;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "coordinates scrutinee borrowing/ownership, short-circuiting pattern test, DropReuse, and phi join"
    )]
    pub(super) fn lower_match(
        &mut self,
        scrut: &SpecExpr,
        arms: &[SpecArm],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut arms_live = live_after.clone();
        for arm in arms {
            if let Some(g) = &arm.guard {
                collect_used_locals(g, &self.direct_closures, &mut arms_live);
            }
            collect_used_locals(&arm.body, &self.direct_closures, &mut arms_live);
        }
        expand_direct_closure_captures(&mut arms_live, &self.direct_closures);

        // Borrow local scrutinee when still live after/inside arms; move when last use.
        let (val, scrut_owned) = self.eval_match_scrutinee(scrut, &arms_live)?;

        let mut res_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        if whole.ty.is_none()
            && res_ty == LlvmType::Ptr
            && let Some(first) = arms.first()
        {
            let arm_ty = llvm_type_of_rep_unboxed(
                self.program,
                self.catalog,
                &first.body.rep,
                first.body.ty.as_ref(),
            );
            if arm_ty != LlvmType::Ptr {
                res_ty = arm_ty;
            }
        }

        let lbl_done = self.fw.fresh_label("match.done");
        let mut incoming: Vec<(String, String)> = Vec::new();
        let saved_locals = self.locals.clone();
        let saved_owned = self.owned.clone();
        let saved_direct = self.direct_closures.clone();
        let saved_arena_locals = self.arena_locals.clone();
        let mut post_owned: Option<_> = None;

        let match_site = self.next_match_site();
        for (idx, arm) in arms.iter().enumerate() {
            let lbl_arm = self.fw.fresh_label(&format!("match.arm{idx}"));
            let lbl_next = self.fw.fresh_label(&format!("match.next{idx}"));
            let match_arm_hint = u32::try_from(idx).ok().map(|arm_idx| (match_site, arm_idx));

            let mut binders = Vec::new();
            let mut moved_unboxed_slots: Vec<usize> = Vec::new();
            self.test_pat_short_circuit(
                &arm.pat,
                &val,
                scrut.ty.as_ref(),
                whole.span,
                &lbl_next,
                true,
                match_arm_hint,
                &mut binders,
                &mut moved_unboxed_slots,
            )?;

            if let Some(guard) = &arm.guard {
                // Expose bound values for guard evaluation with temporary retains so guard
                // failure cleans up without leaking or double-freeing.
                let lbl_guard_fail = self.fw.fresh_label(&format!("match.gfail{idx}"));
                let guard_saved_locals = self.locals.clone();
                let guard_saved_owned = self.owned.clone();
                let mut guard_live = live_after.clone();
                collect_used_locals(guard, &self.direct_closures, &mut guard_live);
                let mut guard_temps = Vec::new();
                for b in &binders {
                    if self.catalog.is_managed(b.val.ty)
                        && guard_live.contains(&b.name)
                        && !b.pre_owned
                    {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                        self.owned.insert(b.name.clone(), b.val.clone());
                        guard_temps.push(b.name.clone());
                    }
                    self.locals.insert(b.name.clone(), b.val.clone());
                }
                let gv = self.lower_expr_live(guard, &arms_live)?;
                for gname in guard_temps {
                    if let Some(v) = self.owned.remove(&gname) {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                    }
                }
                self.locals = guard_saved_locals;
                self.owned = guard_saved_owned;
                self.fw.emit_term(&format!(
                    "br i1 {}, label %{lbl_arm}, label %{lbl_guard_fail}",
                    gv.repr
                ));
                self.fw.start_block(&lbl_guard_fail);
                for b in &binders {
                    if b.pre_owned {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                    }
                }
                self.fw.emit_term(&format!("br label %{lbl_next}"));
            } else {
                self.fw.emit_term(&format!("br label %{lbl_arm}"));
            }

            // Inside `lbl_arm`: pattern + guard definitely succeeded!
            self.fw.start_block(&lbl_arm);
            let mut arm_body_used = BTreeSet::new();
            collect_used_locals(&arm.body, &self.direct_closures, &mut arm_body_used);
            let mut arm_outer_keep = live_after.clone();
            arm_outer_keep.extend(arm_body_used.iter().cloned());
            expand_direct_closure_captures(&mut arm_outer_keep, &self.direct_closures);
            self.trim_owned(&arm_outer_keep);

            self.settle_arm_ownership(arm, &val, scrut_owned, &binders, &arm_body_used, live_after);

            let body_val = self.lower_expr_live(&arm.body, live_after)?;
            if let Some(unused_tok) = self.pending_reuse.take() {
                // Safety net: never leak an unconsumed reuse token.
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unused_tok);
            }
            if !self.fw.terminated {
                let coerced = self.coerce(body_val, res_ty);
                self.trim_owned(live_after);
                incoming.push((coerced.repr, self.fw.current_block.clone()));
                if post_owned.is_none() {
                    post_owned = Some(self.owned.clone());
                }
                self.fw.emit_term(&format!("br label %{lbl_done}"));
            }

            self.locals.clone_from(&saved_locals);
            self.owned.clone_from(&saved_owned);
            self.direct_closures.clone_from(&saved_direct);
            self.arena_locals.clone_from(&saved_arena_locals);
            self.fw.start_block(&lbl_next);
        }

        self.emit_destroy_all_arenas();
        self.rt.require_trap(self.mw);
        self.fw.emit("call void @llvm.trap()");
        self.fw.emit_term("unreachable");

        self.fw.start_block(&lbl_done);
        if let Some(joined_owned) = post_owned {
            self.owned = joined_owned;
        }
        if incoming.is_empty() {
            return Ok(LlvmVal::new(res_ty, res_ty.zero_lit()));
        }
        let out = self.fw.fresh_reg("matchres");
        let mut phi = format!("{out} = phi {} ", res_ty.ir_name());
        for (i, (v, blk)) in incoming.iter().enumerate() {
            if i > 0 {
                phi.push_str(", ");
            }
            let _ = write!(phi, "[ {v}, %{blk} ]");
        }
        self.fw.emit(&phi);
        Ok(LlvmVal::new(res_ty, out))
    }

    fn eval_match_scrutinee(
        &mut self,
        scrut: &SpecExpr,
        arms_live: &BTreeSet<String>,
    ) -> Result<(LlvmVal, bool), CodegenError> {
        if let SpecExprKind::Local(name) = &scrut.kind
            && let Some(val) = self.locals.get(name).cloned()
        {
            if !self.catalog.is_managed(val.ty) || self.arena_locals.contains(name) {
                return Ok((val, false));
            }
            if self.owned.contains_key(name) {
                if !arms_live.contains(name) && !self.is_protected_outer(name) {
                    self.owned.remove(name);
                    return Ok((val, true));
                }
                return Ok((val, false));
            }
        }
        let is_arena = self.is_arena_value_expr(scrut);
        let val = self.lower_expr_live(scrut, arms_live)?;
        let owned = self.catalog.is_managed(val.ty) && !(is_arena && val.ty == LlvmType::Ptr);
        Ok((val, owned))
    }

    /// Settles RC ownership for pattern binders and the scrutinee on arm entry,
    /// retaining live child pointers before releasing/reusing a unique parent wrapper.
    fn settle_arm_ownership(
        &mut self,
        arm: &SpecArm,
        scrut_val: &LlvmVal,
        scrut_owned: bool,
        binders: &[ExtractedBinder],
        arm_body_used: &BTreeSet<String>,
        live_after: &BTreeSet<String>,
    ) {
        let mut whole_moved = false;
        let mut live_arm_set = arm_body_used.clone();
        live_arm_set.extend(live_after.iter().cloned());

        for b in binders {
            self.arena_locals.remove(&b.name);
            let is_live = arm_body_used.contains(&b.name);
            if !self.catalog.is_managed(b.val.ty) {
                self.locals.insert(b.name.clone(), b.val.clone());
                continue;
            }
            if b.is_whole_scrutinee && scrut_owned && !whole_moved {
                if is_live {
                    whole_moved = true;
                    self.owned.insert(b.name.clone(), b.val.clone());
                    self.locals.insert(b.name.clone(), b.val.clone());
                } else {
                    self.locals.insert(b.name.clone(), b.val.clone());
                }
                continue;
            }
            if b.pre_owned {
                if is_live {
                    self.owned.insert(b.name.clone(), b.val.clone());
                } else {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                }
                self.locals.insert(b.name.clone(), b.val.clone());
                continue;
            }
            if is_live {
                // Retain extracted child BEFORE releasing/reusing parent (nested-ownership safe).
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &b.val);
                self.owned.insert(b.name.clone(), b.val.clone());
            }
            self.locals.insert(b.name.clone(), b.val.clone());
        }

        if scrut_owned && !whole_moved {
            let can_reuse = scrut_val.ty == LlvmType::Ptr
                && matches!(arm.pat, SpecPat::Con { .. } | SpecPat::Tuple(_))
                && arm_unconditionally_constructs_heap_adt(&arm.body);
            if can_reuse {
                let tok = emit_drop_reuse_ptr(self.mw, self.rt, &mut self.fw, scrut_val);
                self.pending_reuse = Some(tok);
            } else {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, scrut_val);
            }
        }
    }

    pub(super) fn bind_irrefutable_pat(
        &mut self,
        pat: &SpecPat,
        val: LlvmVal,
        ty: Option<&TypeRef>,
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<(), CodegenError> {
        match pat {
            SpecPat::Wild => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                Ok(())
            }
            SpecPat::Bind(name) => {
                self.bind_local_owned(name.clone(), val, live_after);
                Ok(())
            }
            SpecPat::Tuple(pats) => {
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
                        self.bind_irrefutable_pat(sub, fld, None, live_after, span)?;
                    }
                    return Ok(());
                }
                let ftypes =
                    aggregate_field_types(self.program, self.catalog, ty).ok_or_else(|| {
                        CodegenError::at(span, "cannot resolve tuple layout for destructuring")
                    })?;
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
                    self.bind_irrefutable_pat(sub, fld, None, live_after, span)?;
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
