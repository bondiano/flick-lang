//! Control-flow (`if`, short-circuit booleans, `while`, `ControlLoop`, `Handle`)
//! and aggregate (`Tuple`, `Record`, nullary `Construct`) lowering with Perceus ownership.

use std::collections::BTreeSet;
use std::rc::Rc;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecHandler};
use flick_ir::{Constructor, Span, TypeRef, cmp_utf16};

use super::CodegenError;
use super::expr::{FnLower, LoopTarget, expand_direct_closure_captures};
use super::expr_loop_range::expr_has_loop_exit;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::pattern::collect_inline_handlers;
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    pub(super) fn lower_if(
        &mut self,
        cond: &SpecExpr,
        then_br: &SpecExpr,
        else_br: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut then_used = live_after.clone();
        let mut else_used = live_after.clone();
        collect_used_locals(then_br, &self.direct_closures, &mut then_used);
        collect_used_locals(else_br, &self.direct_closures, &mut else_used);
        expand_direct_closure_captures(&mut then_used, &self.direct_closures);
        expand_direct_closure_captures(&mut else_used, &self.direct_closures);
        let mut cond_live = then_used.clone();
        cond_live.extend(else_used.iter().cloned());

        let c = self.lower_expr_live(cond, &cond_live)?;
        let res_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let lbl_then = self.fw.fresh_label("if.t");
        let lbl_else = self.fw.fresh_label("if.e");
        let lbl_join = self.fw.fresh_label("if.j");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_then}, label %{lbl_else}",
            c.repr
        ));

        let saved_owned = self.owned.clone();
        let saved_reuse = self.pending_reuse.take();

        self.fw.start_block(&lbl_then);
        self.pending_reuse.clone_from(&saved_reuse);
        self.trim_owned(&then_used);
        let then_raw = self.lower_expr_live(then_br, live_after)?;
        let then_live = !self.fw.terminated;
        let then_val = self.coerce(then_raw, res_ty);
        if then_live {
            if let Some(unused_tok) = self.pending_reuse.take() {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unused_tok);
            }
            self.trim_owned(live_after);
        } else {
            self.pending_reuse = None;
        }
        let then_end = self.fw.current_block.clone();
        if then_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }
        let then_post_owned = self.owned.clone();

        self.owned = saved_owned;
        self.pending_reuse = saved_reuse;
        self.fw.start_block(&lbl_else);
        self.trim_owned(&else_used);
        let else_raw = self.lower_expr_live(else_br, live_after)?;
        let else_live = !self.fw.terminated;
        let else_val = self.coerce(else_raw, res_ty);
        if else_live {
            if let Some(unused_tok) = self.pending_reuse.take() {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unused_tok);
            }
            self.trim_owned(live_after);
        } else {
            self.pending_reuse = None;
        }
        let else_end = self.fw.current_block.clone();
        if else_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }

        if !then_live && !else_live {
            return Ok(LlvmVal::new(res_ty, res_ty.zero_lit()));
        }
        if then_live {
            self.owned = then_post_owned;
        }
        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("ifres");
        match (then_live, else_live) {
            (true, true) => {
                self.fw.emit(&format!(
                    "{out} = phi {} [ {}, %{then_end} ], [ {}, %{else_end} ]",
                    res_ty.ir_name(),
                    then_val.repr,
                    else_val.repr
                ));
                Ok(LlvmVal::new(res_ty, out))
            }
            (true, false) => Ok(then_val),
            (false, true) => Ok(else_val),
            (false, false) => unreachable!(),
        }
    }

    pub(super) fn lower_short_circuit(
        &mut self,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        is_and: bool,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut rhs_used = live_after.clone();
        collect_used_locals(rhs, &self.direct_closures, &mut rhs_used);
        expand_direct_closure_captures(&mut rhs_used, &self.direct_closures);

        let left = self.lower_expr_live(lhs, &rhs_used)?;
        let lbl_rhs = self.fw.fresh_label("sc.rhs");
        let lbl_short = self.fw.fresh_label("sc.short");
        let lbl_done = self.fw.fresh_label("sc.done");
        if is_and {
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_rhs}, label %{lbl_short}",
                left.repr
            ));
        } else {
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_short}, label %{lbl_rhs}",
                left.repr
            ));
        }

        let saved_owned = self.owned.clone();

        self.fw.start_block(&lbl_short);
        self.trim_owned(live_after);
        let short_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_done}"));

        self.owned = saved_owned;
        self.fw.start_block(&lbl_rhs);
        let right = self.lower_expr_live(rhs, live_after)?;
        self.trim_owned(live_after);
        let right_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_done}"));

        self.fw.start_block(&lbl_done);
        let out = self.fw.fresh_reg("sc");
        let short_lit = if is_and { "false" } else { "true" };
        self.fw.emit(&format!(
            "{out} = phi i1 [ {short_lit}, %{short_blk} ], [ {}, %{right_blk} ]",
            right.repr
        ));
        Ok(LlvmVal::new(LlvmType::I1, out))
    }

    pub(super) fn lower_while(
        &mut self,
        cond: &SpecExpr,
        body: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);

        let mut loop_live = live_after.clone();
        collect_used_locals(cond, &self.direct_closures, &mut loop_live);
        collect_used_locals(body, &self.direct_closures, &mut loop_live);

        if self.try_lower_range_guarded_while(cond, body, &loop_live)? {
            self.loop_outer_owned.pop();
            self.trim_owned(live_after);
            return Ok(LlvmVal::unit());
        }

        let lbl_cond = self.fw.fresh_label("while.cond");
        let lbl_body = self.fw.fresh_label("while.body");
        let lbl_done = self.fw.fresh_label("while.done");
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        let c = self.lower_expr_live(cond, &loop_live)?;
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_body}, label %{lbl_done}",
            c.repr
        ));
        self.fw.start_block(&lbl_body);
        let body_val = self.lower_expr_live(body, &loop_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
            self.trim_owned(&BTreeSet::new());
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
        }
        self.fw.start_block(&lbl_done);
        self.loop_outer_owned.pop();
        self.trim_owned(live_after);
        Ok(LlvmVal::unit())
    }

    pub(super) fn lower_control_loop(
        &mut self,
        id: &str,
        cond: Option<&SpecExpr>,
        body: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);

        let res_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let res_slot = self.fw.fresh_reg("loop.res");
        self.fw.emit_alloca(&res_slot, &res_ty.ir_name());
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            res_ty.ir_name(),
            res_ty.zero_lit()
        ));
        let lbl_cond = self.fw.fresh_label("cloop.cond");
        let lbl_body = self.fw.fresh_label("cloop.body");
        let lbl_done = self.fw.fresh_label("cloop.done");
        let var_scope_depth = self.var_scopes.len();
        self.loops.insert(
            id.to_owned(),
            LoopTarget {
                cond_lbl: lbl_cond.clone(),
                exit_lbl: lbl_done.clone(),
                res_slot: res_slot.clone(),
                res_ty,
                var_scope_depth,
            },
        );
        let mut loop_live = live_after.clone();
        if let Some(c) = cond {
            collect_used_locals(c, &self.direct_closures, &mut loop_live);
        }
        collect_used_locals(body, &self.direct_closures, &mut loop_live);

        if let Some(cond_expr) = cond
            && !expr_has_loop_exit(body)
            && self.try_lower_range_guarded_while(cond_expr, body, &loop_live)?
        {
            self.loops.remove(id);
            self.loop_outer_owned.pop();
            self.trim_owned(live_after);
            let out = self.fw.fresh_reg("cloop.out");
            self.fw.emit(&format!(
                "{out} = load {}, ptr {res_slot}",
                res_ty.ir_name()
            ));
            return Ok(LlvmVal::new(res_ty, out));
        }

        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        if let Some(cond_expr) = cond {
            let c = self.lower_expr_live(cond_expr, &loop_live)?;
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_body}, label %{lbl_done}",
                c.repr
            ));
        } else {
            self.fw.emit_term(&format!("br label %{lbl_body}"));
        }
        self.fw.start_block(&lbl_body);
        let body_val = self.lower_expr_live(body, &loop_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
            self.trim_owned(&BTreeSet::new());
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
        }
        self.loops.remove(id);
        self.fw.start_block(&lbl_done);
        self.loop_outer_owned.pop();
        self.trim_owned(live_after);
        let out = self.fw.fresh_reg("cloop.out");
        self.fw.emit(&format!(
            "{out} = load {}, ptr {res_slot}",
            res_ty.ir_name()
        ));
        Ok(LlvmVal::new(res_ty, out))
    }

    pub(super) fn lower_loop_exit(
        &mut self,
        id: &str,
        value: Option<&SpecExpr>,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let Some(target) = self.loops.get(id) else {
            return Err(CodegenError::at(
                whole.span,
                format!("loop exit references unknown loop `{id}`"),
            ));
        };
        let cond_lbl = target.cond_lbl.clone();
        let exit_lbl = target.exit_lbl.clone();
        let res_slot = target.res_slot.clone();
        let res_ty = target.res_ty;
        let var_depth = target.var_scope_depth;
        if let Some(val_expr) = value {
            let v = self.lower_expr_live(val_expr, &BTreeSet::new())?;
            let c = self.coerce(v, res_ty);
            self.fw.emit(&format!(
                "store {} {}, ptr {res_slot}",
                res_ty.ir_name(),
                c.repr
            ));
            self.trim_owned(&BTreeSet::new());
            for scope_idx in (var_depth..self.var_scopes.len()).rev() {
                let names = self.var_scopes[scope_idx].clone();
                for name in names.iter().rev() {
                    self.emit_release_var_slot(name);
                }
            }
            self.fw.emit_term(&format!("br label %{exit_lbl}"));
        } else {
            self.trim_owned(&BTreeSet::new());
            for scope_idx in (var_depth..self.var_scopes.len()).rev() {
                let names = self.var_scopes[scope_idx].clone();
                for name in names.iter().rev() {
                    self.emit_release_var_slot(name);
                }
            }
            self.fw.emit_term(&format!("br label %{cond_lbl}"));
        }
        Ok(LlvmVal::new(res_ty, res_ty.zero_lit()))
    }

    pub(super) fn lower_tuple(
        &mut self,
        elems: &[SpecExpr],
        ty: Option<&TypeRef>,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut live_vec = vec![BTreeSet::new(); elems.len()];
        let mut acc = live_after.clone();
        for i in (0..elems.len()).rev() {
            live_vec[i].clone_from(&acc);
            collect_used_locals(&elems[i], &self.direct_closures, &mut acc);
        }
        let mut vals = Vec::with_capacity(elems.len());
        for (e, lv) in elems.iter().zip(&live_vec) {
            vals.push(self.lower_expr_live(e, lv)?);
        }
        if let Some(t) = ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let coerced: Vec<LlvmVal> = vals
                .into_iter()
                .zip(expected)
                .map(|(v, fty)| self.coerce(v, fty))
                .collect();
            return Ok(emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                0,
                &coerced,
            ));
        }
        let reuse_tok = self.pending_reuse.take();
        Ok(self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            TAG_ADT,
            "0",
            &vals,
        ))
    }

    pub(super) fn lower_record(
        &mut self,
        fields: &[(String, SpecExpr)],
        ty: Option<&TypeRef>,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut live_vec = vec![BTreeSet::new(); fields.len()];
        let mut acc = live_after.clone();
        for i in (0..fields.len()).rev() {
            live_vec[i].clone_from(&acc);
            collect_used_locals(&fields[i].1, &self.direct_closures, &mut acc);
        }
        let mut evaled: Vec<(String, LlvmVal)> = Vec::with_capacity(fields.len());
        for ((label, expr), lv) in fields.iter().zip(&live_vec) {
            evaled.push((label.clone(), self.lower_expr_live(expr, lv)?));
        }
        evaled.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
        let vals: Vec<LlvmVal> = evaled.into_iter().map(|(_, v)| v).collect();
        if let Some(t) = ty
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let coerced: Vec<LlvmVal> = vals
                .into_iter()
                .zip(expected)
                .map(|(v, fty)| self.coerce(v, fty))
                .collect();
            return Ok(emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                0,
                &coerced,
            ));
        }
        let reuse_tok = self.pending_reuse.take();
        Ok(self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            TAG_ADT,
            "0",
            &vals,
        ))
    }

    pub(super) fn lower_nullary_ctor(
        &mut self,
        ctor: &Constructor,
        expr_ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let info = self
            .registry
            .lookup(&ctor.module, &ctor.name)
            .cloned()
            .ok_or_else(|| {
                CodegenError::at(
                    span,
                    format!("unknown constructor `{}.{}`", ctor.module, ctor.name),
                )
            })?;
        if info.is_enum {
            return Ok(LlvmVal::new(LlvmType::I32, info.tag.to_string()));
        }
        let adt_ty = self.catalog.resolve_ctor_type(self.program, ctor, expr_ty);
        if let LlvmType::Agg(agg_id) = adt_ty {
            return Ok(emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                info.tag,
                &[],
            ));
        }
        let reuse_tok = self.pending_reuse.take();
        Ok(self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            TAG_ADT,
            &info.tag.to_string(),
            &[],
        ))
    }

    pub(super) fn lower_handle(
        &mut self,
        handler: &SpecHandler,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if handler.ret.is_none()
            && handler.errors.is_empty()
            && let Ok(added) = collect_inline_handlers(&handler.effects, span)
        {
            let saved = self.inline_handlers.clone();
            self.inline_handlers
                .extend(added.into_iter().map(|(k, arm)| (k, Rc::new(arm))));
            let out = self.lower_expr_live(&handler.body, live_after)?;
            self.inline_handlers = saved;
            return Ok(out);
        }
        super::cps_handle::lower_cps_handle(self, handler, span, live_after)
    }
}

pub(super) fn expr_kind_name(kind: &SpecExprKind) -> &'static str {
    match kind {
        SpecExprKind::Box { .. } => "Box",
        SpecExprKind::Unbox { .. } => "Unbox",
        SpecExprKind::CallFallback { .. } => "CallFallback",
        SpecExprKind::MethodCall { .. } => "MethodCall",
        SpecExprKind::FieldByLabel { .. } => "FieldByLabel",
        SpecExprKind::UpdateOffset { .. } => "UpdateOffset",
        SpecExprKind::UpdateByLabel { .. } => "UpdateByLabel",
        SpecExprKind::RecordOverlay(..) => "RecordOverlay",
        SpecExprKind::Perform { .. } => "Perform",
        SpecExprKind::ServiceTag(_) => "ServiceTag",
        SpecExprKind::Label(_) => "Label",
        SpecExprKind::Generate { .. } => "Generate",
        SpecExprKind::Each { .. } => "Each",
        SpecExprKind::Yield(_) => "Yield",
        SpecExprKind::Dicts(..) => "Dicts",
        SpecExprKind::Abstract(..) => "Abstract",
        SpecExprKind::List(_) => "List",
        SpecExprKind::Dictionary(_) => "Dictionary",
        SpecExprKind::Unwrap(_) => "Unwrap",
        SpecExprKind::Await(_) => "Await",
        SpecExprKind::Task(_) => "Task",
        SpecExprKind::Within(..) => "Within",
        SpecExprKind::Storage(..) => "Storage",
        SpecExprKind::ReadOwnerEvidence => "ReadOwnerEvidence",
        SpecExprKind::WithOwnerEvidence(..) => "WithOwnerEvidence",
        _ => "Expr",
    }
}
