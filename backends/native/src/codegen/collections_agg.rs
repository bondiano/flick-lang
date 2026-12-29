//! Flat inline managed-aggregate `flick_array_t` helpers (`FLICK_ELEM_AGG_MANAGED`)
//! and exact-size direct-write lowering for `Generate(Each { Yield })`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecPat};

use super::CodegenError;
use super::collections::{
    collection_elem_layout, collection_item_type, emit_raw_data_load, emit_raw_data_store,
};
use super::expr::FnLower;
use super::expr_pat_helpers::is_irrefutable_pat;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::kernel_list::strip_wrappers;
use super::kernel_seq_tramp::{
    ensure_agg_elem_box, ensure_agg_elem_helpers, ensure_agg_elem_unbox_write,
};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::{RuntimeEmitter, TAG_LIST};
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

/// Emits `@flick_array_new` or `@flick_array_new_agg`, attaching `@__flick_ebox_<id>`.
#[expect(
    clippy::too_many_arguments,
    reason = "emits typed flick_array_new or flick_array_new_agg allocation call"
)]
pub(super) fn emit_array_new_layout(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    len_ir: &str,
    cap_ir: &str,
    elem_ty: LlvmType,
    elem_size: u32,
    elem_kind: u32,
    tag: u16,
    reg_prefix: &str,
) -> String {
    rt.require_array(mw);
    let arr = fw.fresh_reg(reg_prefix);
    if elem_kind == 2
        && let LlvmType::Agg(agg_id) = elem_ty
    {
        let (drop_fn, ret_fn) = ensure_agg_elem_helpers(catalog, mw, rt, agg_id);
        mw.declare_extern(
            "flick_array_new_agg",
            "declare noalias ptr @flick_array_new_agg(i32, i32, i32, ptr, ptr, i16) nounwind willreturn",
        );
        fw.emit(&format!(
            "{arr} = call ptr @flick_array_new_agg(i32 {len_ir}, i32 {cap_ir}, i32 {elem_size}, ptr @{drop_fn}, ptr @{ret_fn}, i16 {tag})"
        ));
    } else {
        fw.emit(&format!(
            "{arr} = call ptr @flick_array_new(i32 {len_ir}, i32 {cap_ir}, i32 {elem_size}, i32 {elem_kind}, i16 {tag})"
        ));
    }
    if elem_kind != 1
        && let LlvmType::Agg(agg_id) = elem_ty
    {
        let box_fn = ensure_agg_elem_box(catalog, mw, rt, agg_id);
        let unbox_fn = ensure_agg_elem_unbox_write(catalog, mw, rt, agg_id);
        mw.declare_extern(
            "flick_array_set_box",
            "declare void @flick_array_set_box(ptr, ptr) nounwind",
        );
        mw.declare_extern(
            "flick_array_set_unbox",
            "declare void @flick_array_set_unbox(ptr, ptr) nounwind",
        );
        fw.emit(&format!(
            "call void @flick_array_set_box(ptr {arr}, ptr @{box_fn})"
        ));
        fw.emit(&format!(
            "call void @flick_array_set_unbox(ptr {arr}, ptr @{unbox_fn})"
        ));
    }
    arr
}

impl FnLower<'_> {
    /// Emits a `flick_array_t` allocation supporting all three element kinds
    /// (`SCALAR`, `PTR`, `AGG_MANAGED`).
    #[expect(
        clippy::too_many_arguments,
        reason = "emits typed flick_array_new or flick_array_new_agg allocation call"
    )]
    pub(super) fn emit_array_new_for_layout(
        &mut self,
        len_ir: &str,
        cap_ir: &str,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
        tag: u16,
        reg_prefix: &str,
    ) -> String {
        emit_array_new_layout(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            len_ir,
            cap_ir,
            elem_ty,
            elem_size,
            elem_kind,
            tag,
            reg_prefix,
        )
    }

    /// Hoists `@flick_array_data` outside a dense loop for all contiguous element kinds.
    pub(super) fn hoist_array_data(&mut self, arr_repr: &str, reg_prefix: &str) -> String {
        let d = self.fw.fresh_reg(reg_prefix);
        self.fw
            .emit(&format!("{d} = call ptr @flick_array_data(ptr {arr_repr})"));
        d
    }

    /// Exact-size direct-store fast path for `Generate { Each { stop: None, source, pat, body: Yield(inner) } }`.
    /// Pre-allocates `len(source)` once and writes each element directly to `out_data[i]`
    /// with zero `flick_array_push_bytes` calls and zero reallocations.
    pub(super) fn try_lower_generate_direct_each(
        &mut self,
        body: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let SpecExprKind::Each {
            stop: None,
            source,
            pat,
            body: each_body,
            ..
        } = &strip_wrappers(body).kind
        else {
            return Ok(None);
        };
        let SpecExprKind::Yield(yield_inner) = &strip_wrappers(each_body).kind else {
            return Ok(None);
        };
        if Self::is_seq_type(source.ty.as_ref()) || source.ty.is_none() || !is_irrefutable_pat(pat)
        {
            return Ok(None);
        }

        let mut src_live = live_after.clone();
        collect_used_locals(yield_inner, &self.direct_closures, &mut src_live);
        let (src_val, rel_src) = self.borrow_expr(source, &src_live)?;

        let in_ref = collection_item_type(source.ty.as_ref());
        let (in_ty, in_size, in_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            in_ref,
            self.rt.profile.pointer_bits,
        );
        let out_ref = collection_item_type(whole.ty.as_ref()).or(yield_inner.ty.as_ref());
        let (out_ty, out_size, out_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            out_ref,
            self.rt.profile.pointer_bits,
        );

        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);
        let loop_arena = self.enter_loop_arena(whole);

        self.rt.require_array(self.mw);
        let len = self.fw.fresh_reg("ge.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            src_val.repr
        ));
        let out_arr =
            self.emit_array_new_for_layout(&len, &len, out_ty, out_size, out_kind, TAG_LIST, "ge");
        let out_val = LlvmVal::new(LlvmType::Ptr, out_arr);

        let in_data = self.hoist_array_data(&src_val.repr, "ge.id");
        let out_data = self.hoist_array_data(&out_val.repr, "ge.od");

        let idx_slot = self.fw.fresh_reg("ge.i");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let l_cond = self.fw.fresh_label("ge.c");
        let l_body = self.fw.fresh_label("ge.b");
        let l_done = self.fw.fresh_label("ge.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i_reg = self.fw.fresh_reg("ge.iv");
        self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
        let cmp = self.fw.fresh_reg("ge.lt");
        self.fw
            .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {cmp}, label %{l_body}, label %{l_done}"));

        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i_reg.clone());
        let elem_val = emit_raw_data_load(self, &in_data, &iv, in_ty, in_size);
        if in_kind == 1 || in_kind == 2 {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &elem_val);
        }
        let saved_locals = self.locals.clone();
        let mut body_live = live_after.clone();
        collect_used_locals(yield_inner, &self.direct_closures, &mut body_live);
        self.bind_irrefutable_pat(pat, elem_val, in_ref, &body_live, whole.span)?;
        let produced = self.lower_expr_live(yield_inner, &body_live)?;
        if !self.fw.terminated {
            let stored = if out_kind == 1 {
                self.coerce(produced, LlvmType::Ptr)
            } else {
                self.coerce(produced, out_ty)
            };
            emit_raw_data_store(self, &out_data, &iv, &stored, out_size);
            self.trim_owned(&BTreeSet::new());
            self.reset_loop_arena_opt(loop_arena.as_deref());
            let ni = self.fw.fresh_reg("ge.ni");
            self.fw.emit(&format!("{ni} = add nuw i32 {i_reg}, 1"));
            self.fw.emit(&format!("store i32 {ni}, ptr {idx_slot}"));
            self.fw.emit_term(&format!("br label %{l_cond}"));
        }
        self.locals = saved_locals;
        self.fw.start_block(&l_done);
        self.exit_loop_arena_opt(loop_arena.as_deref());
        self.loop_outer_owned.pop();
        if rel_src {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &src_val);
        }
        self.trim_owned(live_after);
        Ok(Some(out_val))
    }
}

impl FnLower<'_> {
    /// Lowers `SpecExprKind::Each { stop, source, pat, body }` as a contiguous
    /// `0..len` loop that exits early whenever `stop` evaluates to `true`.
    #[expect(
        clippy::too_many_lines,
        reason = "emits contiguous Each loop with continue-latch redirection for iterable ControlLoop"
    )]
    pub(super) fn lower_each(
        &mut self,
        stop: Option<&SpecExpr>,
        source: &SpecExpr,
        pat: &SpecPat,
        body: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let span = whole.span;
        let mut src_live = live_after.clone();
        if let Some(st) = stop {
            collect_used_locals(st, &self.direct_closures, &mut src_live);
        }
        collect_used_locals(body, &self.direct_closures, &mut src_live);
        let (src_val, rel_src) = self.borrow_expr(source, &src_live)?;
        if self.fw.terminated {
            return Ok(LlvmVal::unit());
        }
        let elem_ref = collection_item_type(source.ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let known_list = super::adt_eq::is_list_type(self.program, source.ty.as_ref());
        let lbl_exit = self.fw.fresh_label("each.exit");
        if !known_list {
            let tag_p = self.fw.fresh_reg("etag.p");
            let tag_v = self.fw.fresh_reg("etag.v");
            let is_seq = self.fw.fresh_reg("etag.sq");
            self.fw.emit(&format!(
                "{tag_p} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 1",
                src_val.repr
            ));
            self.fw.emit(&format!("{tag_v} = load i16, ptr {tag_p}"));
            self.fw.emit(&format!(
                "{is_seq} = icmp eq i16 {tag_v}, {}",
                super::runtime_calls::TAG_SEQ
            ));
            let lbl_seq = self.fw.fresh_label("each.seq");
            let lbl_arr = self.fw.fresh_label("each.arr");
            self.fw.emit_term(&format!(
                "br i1 {is_seq}, label %{lbl_seq}, label %{lbl_arr}"
            ));

            self.fw.start_block(&lbl_seq);
            self.lower_each_over_seq(&src_val, rel_src, stop, pat, body, elem_ref, elem_ty, span)?;
            if !self.fw.terminated {
                self.fw.emit_term(&format!("br label %{lbl_exit}"));
            }

            self.fw.start_block(&lbl_arr);
        }
        let gen_stop_slot = self
            .gen_stack
            .last()
            .and_then(|a| a.stop_slot().map(str::to_owned));

        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);
        let arena_depth = self.active_arenas.len();
        let loop_arena = self.enter_loop_arena(whole);

        let len = self.fw.fresh_reg("elen");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            src_val.repr
        ));
        let hoisted_data = self.hoist_array_data(&src_val.repr, "edata");
        let loop_meta = if elem_kind == 0 && stop.is_none() {
            self.dense_each_vector_meta(source, pat, body)
        } else {
            None
        };
        let idx_slot = self.fw.fresh_reg("ei");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));

        let lbl_cond = self.fw.fresh_label("each.cond");
        let lbl_body = self.fw.fresh_label("each.body");
        let lbl_latch = self.fw.fresh_label("each.latch");
        let lbl_done = self.fw.fresh_label("each.done");
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        let i_reg = self.fw.fresh_reg("eidx");
        self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
        let cmp = self.fw.fresh_reg("ecmp");
        self.fw
            .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {len}"));
        let cond_go = if let Some(ss) = &gen_stop_slot {
            let st_b = self.fw.fresh_reg("egst");
            let not_st = self.fw.fresh_reg("egns");
            let both = self.fw.fresh_reg("eggo");
            self.fw.emit(&format!("{st_b} = load i1, ptr {ss}"));
            self.fw.emit(&format!("{not_st} = xor i1 {st_b}, true"));
            self.fw.emit(&format!("{both} = and i1 {cmp}, {not_st}"));
            both
        } else {
            cmp
        };
        if let Some(stop_expr) = stop {
            let lbl_stop = self.fw.fresh_label("each.stop");
            self.fw.emit_term(&format!(
                "br i1 {cond_go}, label %{lbl_stop}, label %{lbl_done}"
            ));
            self.fw.start_block(&lbl_stop);
            let mut stop_live = live_after.clone();
            collect_used_locals(stop_expr, &self.direct_closures, &mut stop_live);
            collect_used_locals(body, &self.direct_closures, &mut stop_live);
            let stop_val = self.lower_expr_live(stop_expr, &stop_live)?;
            let stop_i1 = self.coerce(stop_val, LlvmType::I1);
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_done}, label %{lbl_body}",
                stop_i1.repr
            ));
        } else {
            self.fw.emit_term(&format!(
                "br i1 {cond_go}, label %{lbl_body}, label %{lbl_done}"
            ));
        }

        let saved_iter_target = if let Some((loop_id, true)) = self.loop_stack.last().cloned()
            && let Some(target) = self.loops.get_mut(&loop_id)
        {
            let prev = (
                loop_id,
                target.cond_lbl.clone(),
                target.var_scope_depth,
                target.arena_depth,
                target.local_region_depth,
                target.loop_arena_reg.clone(),
            );
            target.cond_lbl.clone_from(&lbl_latch);
            target.var_scope_depth = self.var_scopes.len();
            target.arena_depth = arena_depth;
            target.local_region_depth = self.local_region_depth;
            target.loop_arena_reg.clone_from(&loop_arena);
            Some(prev)
        } else {
            None
        };

        self.fw.start_block(&lbl_body);
        let idx_val = LlvmVal::new(LlvmType::I32, i_reg);
        let elem_val = emit_raw_data_load(self, &hoisted_data, &idx_val, elem_ty, elem_size);
        if elem_kind == 1 || elem_kind == 2 {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &elem_val);
        }
        let saved_locals = self.locals.clone();
        let mut body_live = live_after.clone();
        if let Some(st) = stop {
            collect_used_locals(st, &self.direct_closures, &mut body_live);
        }
        collect_used_locals(body, &self.direct_closures, &mut body_live);
        self.bind_each_pat_or_skip(pat, elem_val, elem_ref, &body_live, span, |this| {
            this.trim_owned(&BTreeSet::new());
            this.reset_loop_arena_opt(loop_arena.as_deref());
            this.fw.emit_term(&format!("br label %{lbl_latch}"));
        })?;
        let nl_iter = saved_iter_target.as_ref().and_then(|(lid, ..)| {
            if self.rt.profile.supports_posix_host
                && super::expr_loop_scan::expr_has_loop_exit(body, Some(lid), false)
            {
                self.loops
                    .get(lid)
                    .map(|t| (lid.clone(), t.res_slot.clone(), t.res_ty))
            } else {
                None
            }
        });
        if let Some((nl_id, nl_slot, nl_ty)) = nl_iter {
            self.lower_nonlocal_control_loop_body(
                &nl_id,
                body,
                &lbl_latch,
                &lbl_done,
                &nl_slot,
                nl_ty,
                loop_arena.as_deref(),
                body,
            )?;
        } else {
            let res_v = self.lower_expr_live(body, &body_live)?;
            if !self.fw.terminated {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &res_v);
                self.trim_owned(&BTreeSet::new());
                self.reset_loop_arena_opt(loop_arena.as_deref());
                self.fw.emit_term(&format!("br label %{lbl_latch}"));
            }
        }
        self.locals = saved_locals;
        if let Some((loop_id, prev_cond, prev_var, prev_arena, prev_reg, prev_la)) =
            saved_iter_target
            && let Some(target) = self.loops.get_mut(&loop_id)
        {
            target.cond_lbl = prev_cond;
            target.var_scope_depth = prev_var;
            target.arena_depth = prev_arena;
            target.local_region_depth = prev_reg;
            target.loop_arena_reg = prev_la;
        }
        self.fw.start_block(&lbl_latch);
        let step_i = self.fw.fresh_reg("esi");
        let next_i = self.fw.fresh_reg("enxt");
        self.fw
            .emit(&format!("{step_i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{next_i} = add nuw i32 {step_i}, 1"));
        self.fw.emit(&format!("store i32 {next_i}, ptr {idx_slot}"));
        if let Some(meta) = loop_meta {
            self.fw
                .emit_term(&format!("br label %{lbl_cond}, !llvm.loop !{meta}"));
        } else {
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
        }
        self.fw.start_block(&lbl_done);
        self.exit_loop_arena_opt(loop_arena.as_deref());
        self.loop_outer_owned.pop();
        if rel_src {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &src_val);
        }
        self.fw.emit_term(&format!("br label %{lbl_exit}"));
        self.fw.start_block(&lbl_exit);
        self.trim_owned(live_after);
        Ok(LlvmVal::unit())
    }
}
