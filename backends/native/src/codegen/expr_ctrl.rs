//! Control-flow (`if`, short-circuit booleans, `while`, `ControlLoop`, `Handle`)
//! and aggregate (`Tuple`, `Record`, nullary `Construct`) lowering with Perceus ownership.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecHandler};
use flick_ir::cmp_utf16;

use super::CodegenError;
use super::expr::{FnLower, LoopTarget, expand_direct_closure_captures};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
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
        let c = self.coerce(c, LlvmType::I1);
        let res_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let lbl_then = self.fw.fresh_label("if.t");
        let lbl_else = self.fw.fresh_label("if.e");
        let lbl_join = self.fw.fresh_label("if.j");
        self.emit_cond_br(&c.repr, &lbl_then, &lbl_else);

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
        let left = self.coerce(left, LlvmType::I1);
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
        let right = self.coerce(right, LlvmType::I1);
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
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);
        let loop_arena = self.enter_loop_arena(whole);

        let mut loop_live = live_after.clone();
        collect_used_locals(cond, &self.direct_closures, &mut loop_live);
        collect_used_locals(body, &self.direct_closures, &mut loop_live);

        if self.try_lower_specialized_while(cond, body, None, &loop_live, loop_arena.as_deref())? {
            self.exit_loop_arena_opt(loop_arena.as_deref());
            self.loop_outer_owned.pop();
            self.trim_owned(live_after);
            return Ok(LlvmVal::unit());
        }

        let lbl_cond = self.fw.fresh_label("while.cond");
        let lbl_body = self.fw.fresh_label("while.body");
        let lbl_done = self.fw.fresh_label("while.done");
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        self.emit_coop_interrupt_poll();
        let c = self.lower_expr_live(cond, &loop_live)?;
        let c = self.coerce(c, LlvmType::I1);
        self.emit_cond_br(&c.repr, &lbl_body, &lbl_done);
        self.fw.start_block(&lbl_body);
        let body_val = self.lower_expr_live(body, &loop_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
            self.trim_owned(&BTreeSet::new());
            self.reset_loop_arena_opt(loop_arena.as_deref());
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
        }
        self.fw.start_block(&lbl_done);
        self.exit_loop_arena_opt(loop_arena.as_deref());
        self.loop_outer_owned.pop();
        self.trim_owned(live_after);
        Ok(LlvmVal::unit())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "lowers while/infinite/iterable ControlLoop with save/restore of shadowed loop IDs"
    )]
    pub(super) fn lower_control_loop(
        &mut self,
        id: &str,
        cond: Option<&SpecExpr>,
        body: &SpecExpr,
        iterable: bool,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);
        let arena_depth = self.active_arenas.len();
        let loop_arena = if iterable {
            None
        } else {
            self.enter_loop_arena(whole)
        };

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
        let local_region_depth = self.local_region_depth;
        let prev_loop = self.loops.insert(
            id.to_owned(),
            LoopTarget {
                cond_lbl: if iterable {
                    lbl_done.clone()
                } else {
                    lbl_cond.clone()
                },
                exit_lbl: lbl_done.clone(),
                res_slot: res_slot.clone(),
                res_ty,
                var_scope_depth,
                arena_depth,
                local_region_depth,
                loop_arena_reg: loop_arena.clone(),
            },
        );
        self.loop_stack.push((id.to_owned(), iterable));
        let mut loop_live = live_after.clone();
        if let Some(c) = cond {
            collect_used_locals(c, &self.direct_closures, &mut loop_live);
        }
        collect_used_locals(body, &self.direct_closures, &mut loop_live);

        let needs_nl = self.rt.profile.supports_posix_host
            && super::expr_loop_scan::expr_has_loop_exit(body, Some(id), false);
        if !iterable
            && !needs_nl
            && let Some(cond_expr) = cond
            && self.try_lower_specialized_while(
                cond_expr,
                body,
                Some(id),
                &loop_live,
                loop_arena.as_deref(),
            )?
        {
            self.restore_loop_target(id, prev_loop);
            self.exit_loop_arena_opt(loop_arena.as_deref());
            self.loop_outer_owned.pop();
            self.trim_owned(live_after);
            let out = self.fw.fresh_reg("cloop.out");
            self.fw.emit(&format!(
                "{out} = load {}, ptr {res_slot}",
                res_ty.ir_name()
            ));
            return Ok(LlvmVal::new(res_ty, out));
        }

        if iterable {
            if self.rt.profile.supports_posix_host {
                self.iterable_loop_catch
                    .push((id.to_owned(), res_slot.clone(), res_ty));
            }
            let body_val = self.lower_expr_live(body, &loop_live)?;
            if self.rt.profile.supports_posix_host {
                self.iterable_loop_catch.pop();
            }
            if !self.fw.terminated {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
                self.trim_owned(&BTreeSet::new());
                self.fw.emit_term(&format!("br label %{lbl_done}"));
            }
        } else {
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
            self.fw.start_block(&lbl_cond);
            self.emit_coop_interrupt_poll();
            if let Some(cond_expr) = cond {
                let c = self.lower_expr_live(cond_expr, &loop_live)?;
                let c = self.coerce(c, LlvmType::I1);
                self.emit_cond_br(&c.repr, &lbl_body, &lbl_done);
            } else {
                self.fw.emit_term(&format!("br label %{lbl_body}"));
            }
            self.fw.start_block(&lbl_body);
            if needs_nl {
                self.lower_nonlocal_control_loop_body(
                    id,
                    body,
                    &lbl_cond,
                    &lbl_done,
                    &res_slot,
                    res_ty,
                    loop_arena.as_deref(),
                    whole,
                )?;
            } else {
                let body_val = self.lower_expr_live(body, &loop_live)?;
                if !self.fw.terminated {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
                    self.trim_owned(&BTreeSet::new());
                    self.reset_loop_arena_opt(loop_arena.as_deref());
                    self.fw.emit_term(&format!("br label %{lbl_cond}"));
                }
            }
        }
        self.restore_loop_target(id, prev_loop);
        self.fw.start_block(&lbl_done);
        self.exit_loop_arena_opt(loop_arena.as_deref());
        self.loop_outer_owned.pop();
        self.trim_owned(live_after);
        let out = self.fw.fresh_reg("cloop.out");
        self.fw.emit(&format!(
            "{out} = load {}, ptr {res_slot}",
            res_ty.ir_name()
        ));
        Ok(LlvmVal::new(res_ty, out))
    }

    fn restore_loop_target(&mut self, id: &str, prev: Option<LoopTarget>) {
        self.loop_stack.pop();
        if let Some(p) = prev {
            self.loops.insert(id.to_owned(), p);
        } else {
            self.loops.remove(id);
        }
    }

    pub(super) fn unwind_loop_exit_scopes(
        &mut self,
        var_depth: usize,
        inner_arena_depth: usize,
        region_depth: usize,
    ) {
        self.trim_owned(&BTreeSet::new());
        for scope_idx in (var_depth..self.var_scopes.len()).rev() {
            let names = self.var_scopes[scope_idx].clone();
            for name in names.iter().rev() {
                self.emit_release_var_slot(name);
            }
        }
        self.emit_destroy_arenas_from(inner_arena_depth);
        for _ in 0..self.local_region_depth.saturating_sub(region_depth) {
            self.rt.require_array(self.mw);
            self.fw.emit("call void @flick_local_region_exit()");
        }
    }

    pub(super) fn lower_tuple(
        &mut self,
        elems: &[SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let tmark = self.wasm_temps_mark();
        let mut vals = Vec::with_capacity(elems.len());
        if self.owned.is_empty() && live_after.is_empty() {
            for e in elems {
                let v = self.lower_expr_live(e, live_after)?;
                self.wasm_push_temp(&v);
                vals.push(v);
            }
        } else {
            let mut live_vec = vec![BTreeSet::new(); elems.len()];
            let mut acc = live_after.clone();
            for i in (0..elems.len()).rev() {
                live_vec[i].clone_from(&acc);
                collect_used_locals(&elems[i], &self.direct_closures, &mut acc);
            }
            for (e, lv) in elems.iter().zip(&live_vec) {
                let v = self.lower_expr_live(e, lv)?;
                self.wasm_push_temp(&v);
                vals.push(v);
            }
        }
        self.wasm_truncate_temps(tmark);
        if let Some(t) = whole.ty.as_ref()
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
        if vals.len() <= super::unboxed::MAX_UNBOXED_FIELDS {
            let boxed: Vec<LlvmVal> = vals
                .into_iter()
                .map(|v| self.coerce(v, LlvmType::Ptr))
                .collect();
            return Ok(self.emit_adt_arena_or_rc(whole, "0", &boxed));
        }
        let vals = self.coerce_large_tuple_vals(vals, elems, whole);
        Ok(self.emit_adt_arena_or_rc(whole, "0", &vals))
    }

    pub(super) fn lower_record(
        &mut self,
        fields: &[(String, SpecExpr)],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let tmark = self.wasm_temps_mark();
        let mut evaled: Vec<(String, LlvmVal, Option<flick_ir::TypeRef>)> =
            Vec::with_capacity(fields.len());
        if self.owned.is_empty() && live_after.is_empty() {
            for (label, expr) in fields {
                let v = self.lower_expr_live(expr, live_after)?;
                self.wasm_push_temp(&v);
                evaled.push((label.clone(), v, expr.ty.clone()));
            }
        } else {
            let mut live_vec = vec![BTreeSet::new(); fields.len()];
            let mut acc = live_after.clone();
            for i in (0..fields.len()).rev() {
                live_vec[i].clone_from(&acc);
                collect_used_locals(&fields[i].1, &self.direct_closures, &mut acc);
            }
            for ((label, expr), lv) in fields.iter().zip(&live_vec) {
                let v = self.lower_expr_live(expr, lv)?;
                self.wasm_push_temp(&v);
                evaled.push((label.clone(), v, expr.ty.clone()));
            }
        }
        self.wasm_truncate_temps(tmark);
        evaled.sort_by(|(a, _, _), (b, _, _)| cmp_utf16(a, b));
        if let Some(t) = whole.ty.as_ref()
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, t)
        {
            let expected = self.catalog.get(agg_id).fields.clone();
            let coerced: Vec<LlvmVal> = evaled
                .into_iter()
                .map(|(_, v, _)| v)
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
        if self.is_dict_record_expr(whole) {
            return Ok(self.emit_record_or_service_dict(evaled, whole.ty.as_ref()));
        }
        let vals: Vec<LlvmVal> = evaled.into_iter().map(|(_, v, _)| v).collect();
        let vals = self.coerce_large_record_vals(vals, whole);
        Ok(self.emit_adt_arena_or_rc(whole, "0", &vals))
    }

    pub(super) fn lower_handle(
        &mut self,
        handler: &SpecHandler,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if !handler.errors.is_empty() && handler.effects.is_empty() {
            return self.lower_error_handle(handler, whole, live_after);
        }
        if let Some(fast) =
            super::handle_fast::try_lower_fast_handle(self, handler, whole, live_after)?
        {
            return Ok(fast);
        }
        if super::dyn_handle::is_dyn_handleable(handler, self.cps_plan) {
            return super::dyn_handle::lower_dyn_handle(self, handler, whole, live_after);
        }
        super::cps_handle::lower_cps_handle(self, handler, whole, live_after)
    }
}
