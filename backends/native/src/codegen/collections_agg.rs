//! Flat inline managed-aggregate `flick_array_t` helpers (`FLICK_ELEM_AGG_MANAGED`)
//! and exact-size direct-write lowering for `Generate(Each { Yield })`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::CodegenError;
use super::collections::{
    collection_elem_layout, collection_item_type, emit_raw_data_load, emit_raw_data_store,
};
use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::kernel_list::strip_wrappers;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::{RuntimeEmitter, TAG_LIST};
use super::types::{AggId, LlvmType};
use super::unboxed::UnboxedCatalog;

/// Emits (once per module) the per-element drop and retain callbacks for an
/// inline managed-aggregate `flick_array_t` storing `%flick_agg_<id>` flat in `data`.
pub(super) fn ensure_agg_elem_helpers(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    agg_id: AggId,
) -> (String, String) {
    let drop_name = format!("__flick_edrop_{}", agg_id.0);
    let ret_name = format!("__flick_eret_{}", agg_id.0);
    let ty = LlvmType::Agg(agg_id);
    if mw.emitted_helpers.insert(drop_name.clone()) {
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let val = fw.fresh_reg("ed.v");
        fw.emit(&format!("{val} = load {}, ptr %elem", ty.ir_name()));
        let lv = LlvmVal::new(ty, val);
        emit_release_val(catalog, mw, rt, &mut fw, &lv);
        fw.emit_term("ret void");
        mw.push_function(&format!(
            "define internal void @{drop_name}(ptr %elem) nounwind {{\n{}}}",
            fw.buf
        ));
    }
    if mw.emitted_helpers.insert(ret_name.clone()) {
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let val = fw.fresh_reg("er.v");
        fw.emit(&format!("{val} = load {}, ptr %elem", ty.ir_name()));
        let lv = LlvmVal::new(ty, val);
        emit_retain_val(catalog, mw, rt, &mut fw, &lv);
        fw.emit_term("ret void");
        mw.push_function(&format!(
            "define internal void @{ret_name}(ptr %elem) nounwind {{\n{}}}",
            fw.buf
        ));
    }
    (drop_name, ret_name)
}

/// Emits either `@flick_array_new` (scalar / pointer elements) or
/// `@flick_array_new_agg` (inline managed aggregate elements with drop/retain hooks).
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
        return arr;
    }
    fw.emit(&format!(
        "{arr} = call ptr @flick_array_new(i32 {len_ir}, i32 {cap_ir}, i32 {elem_size}, i32 {elem_kind}, i16 {tag})"
    ));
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
