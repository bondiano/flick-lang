//! Contiguous `List`, `Generate`/`Each`/`Yield`, and shared array element
//! load/store helpers for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecPat};
use flick_ir::{IrType, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;

/// Computes `(storage_llvm_type, elem_byte_size, elem_kind)` for a contiguous
/// `flick_array_t` holding elements of Flick type `elem_ty`.
///
/// Pure scalars and pointer-free unboxed aggregates store inline (`elem_kind = 0`);
/// pointers store `Ptr` (`elem_kind = 1`); unboxed aggregates containing managed
/// pointers store flat inline (`elem_kind = 2`) with per-element drop/retain hooks.
pub(super) fn collection_elem_layout(
    program: &flick_ir::Program,
    catalog: &mut super::unboxed::UnboxedCatalog,
    elem_ty: Option<&TypeRef>,
    pointer_bits: u8,
) -> (LlvmType, u32, u32) {
    let raw = elem_ty.map_or(LlvmType::Ptr, |t| catalog.resolve_type(program, t));
    match raw {
        LlvmType::Ptr => (LlvmType::Ptr, if pointer_bits == 32 { 4 } else { 8 }, 1),
        LlvmType::Agg(id) if catalog.get(id).has_ptr => {
            let bytes = catalog.byte_size(LlvmType::Agg(id)).max(1);
            (LlvmType::Agg(id), bytes, 2)
        }
        other => {
            let bytes = catalog.byte_size(other).max(1);
            (other, bytes, 0)
        }
    }
}

/// Extracts the element `TypeRef` from `List a`, `OwnedArray a`, `Slice s a`, or `Local.Array s a`.
pub(super) fn collection_item_type(ty: Option<&TypeRef>) -> Option<&TypeRef> {
    let IrType::Named { args, .. } = &**ty? else {
        return None;
    };
    args.last()
}

/// Emits a typed element load at `index` from a `flick_array_t*` (retaining if `elem_kind == 1`).
pub(super) fn emit_array_element_load(
    lower: &mut FnLower<'_>,
    arr: &LlvmVal,
    idx: &LlvmVal,
    elem_ty: LlvmType,
    elem_size: u32,
    elem_kind: u32,
) -> LlvmVal {
    if elem_kind == 1 {
        let ptr_val = lower.fw.fresh_reg("aloadp");
        lower.fw.emit(&format!(
            "{ptr_val} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {})",
            arr.repr, idx.repr
        ));
        return LlvmVal::new(LlvmType::Ptr, ptr_val);
    }
    let data = lower.fw.fresh_reg("adata");
    lower.fw.emit(&format!(
        "{data} = call ptr @flick_array_data(ptr {})",
        arr.repr
    ));
    let out = emit_raw_data_load(lower, &data, idx, elem_ty, elem_size);
    if elem_kind == 2 {
        emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &out);
    }
    out
}

/// Emits a typed element load from a raw contiguous base pointer `data`.
pub(super) fn emit_raw_data_load(
    lower: &mut FnLower<'_>,
    data_ptr: &str,
    idx: &LlvmVal,
    elem_ty: LlvmType,
    elem_size: u32,
) -> LlvmVal {
    let slot = lower.fw.fresh_reg("eslot");
    let sz = lower.rt.profile.usize_ir();
    let idx_ext = if sz == "i64" {
        let r = lower.fw.fresh_reg("iext");
        lower
            .fw
            .emit(&format!("{r} = zext i32 {} to i64", idx.repr));
        r
    } else {
        idx.repr.clone()
    };
    let byte_off = lower.fw.fresh_reg("eoff");
    lower
        .fw
        .emit(&format!("{byte_off} = mul nuw {sz} {idx_ext}, {elem_size}"));
    lower.fw.emit(&format!(
        "{slot} = getelementptr inbounds i8, ptr {data_ptr}, {sz} {byte_off}"
    ));
    if elem_ty == LlvmType::I1 {
        let raw = lower.fw.fresh_reg("eb8");
        let out = lower.fw.fresh_reg("eval");
        lower
            .fw
            .emit(&format!("{raw} = load i8, ptr {slot}, align 1"));
        lower.fw.emit(&format!("{out} = trunc i8 {raw} to i1"));
        return LlvmVal::new(LlvmType::I1, out);
    }
    let out = lower.fw.fresh_reg("eval");
    lower
        .fw
        .emit(&format!("{out} = load {}, ptr {slot}", elem_ty.ir_name()));
    LlvmVal::new(elem_ty, out)
}

/// Emits a typed element store at `index` into a `flick_array_t*`.
pub(super) fn emit_array_element_store(
    lower: &mut FnLower<'_>,
    arr: &LlvmVal,
    idx: &LlvmVal,
    val: LlvmVal,
    elem_ty: LlvmType,
    elem_size: u32,
    elem_kind: u32,
) {
    if elem_kind == 1 {
        let boxed = lower.coerce(val, LlvmType::Ptr);
        lower.fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {}, i32 {}, ptr {})",
            arr.repr, idx.repr, boxed.repr
        ));
        return;
    }
    let coerced = lower.coerce(val, elem_ty);
    let data = lower.fw.fresh_reg("adata");
    lower.fw.emit(&format!(
        "{data} = call ptr @flick_array_data(ptr {})",
        arr.repr
    ));
    emit_raw_data_store(lower, &data, idx, &coerced, elem_size);
}

/// Emits a typed element store into a raw contiguous base pointer `data`.
pub(super) fn emit_raw_data_store(
    lower: &mut FnLower<'_>,
    data_ptr: &str,
    idx: &LlvmVal,
    val: &LlvmVal,
    elem_size: u32,
) {
    let slot = lower.fw.fresh_reg("eslot");
    let sz = lower.rt.profile.usize_ir();
    let idx_ext = if sz == "i64" {
        let r = lower.fw.fresh_reg("iext");
        lower
            .fw
            .emit(&format!("{r} = zext i32 {} to i64", idx.repr));
        r
    } else {
        idx.repr.clone()
    };
    let byte_off = lower.fw.fresh_reg("eoff");
    lower
        .fw
        .emit(&format!("{byte_off} = mul nuw {sz} {idx_ext}, {elem_size}"));
    lower.fw.emit(&format!(
        "{slot} = getelementptr inbounds i8, ptr {data_ptr}, {sz} {byte_off}"
    ));
    if val.ty == LlvmType::I1 {
        let b8 = lower.fw.fresh_reg("eb8s");
        lower.fw.emit(&format!("{b8} = zext i1 {} to i8", val.repr));
        lower
            .fw
            .emit(&format!("store i8 {b8}, ptr {slot}, align 1"));
        return;
    }
    lower.fw.emit(&format!(
        "store {} {}, ptr {slot}",
        val.ty.ir_name(),
        val.repr
    ));
}

/// Active `Generate` builder slot pushed on `FnLower::gen_stack`.
#[derive(Debug, Clone)]
pub(super) struct GenAccumulator {
    pub(super) arr_slot: String,
    pub(super) elem_ty: LlvmType,
    pub(super) elem_kind: u32,
}

impl FnLower<'_> {
    /// Lowers a `List` literal `[e0, e1, ...]` into a contiguous `flick_array_t`.
    pub(super) fn lower_list(
        &mut self,
        elems: &[SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let elem_ref = collection_item_type(whole.ty.as_ref())
            .or_else(|| elems.first().and_then(|e| e.ty.as_ref()));
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let len = u32::try_from(elems.len()).unwrap_or(u32::MAX);
        let mut live_vec = vec![BTreeSet::new(); elems.len()];
        let mut acc = live_after.clone();
        for i in (0..elems.len()).rev() {
            live_vec[i].clone_from(&acc);
            collect_used_locals(&elems[i], &self.direct_closures, &mut acc);
        }
        let tmark = self.wasm_temps_mark();
        let mut vals = Vec::with_capacity(elems.len());
        for (e, lv) in elems.iter().zip(&live_vec) {
            let v = self.lower_expr_live(e, lv)?;
            self.wasm_push_temp(&v);
            vals.push(v);
        }
        self.wasm_truncate_temps(tmark);
        let arr_val = if elem_kind != 2
            && let Some((arena_reg, _)) = self.active_arena_for(whole)
        {
            self.rt.emit_arena_array_new(
                self.mw,
                &mut self.fw,
                &arena_reg,
                len,
                elem_size,
                elem_kind,
                TAG_LIST,
            )
        } else {
            let len_s = len.to_string();
            let arr = self.emit_array_new_for_layout(
                &len_s, &len_s, elem_ty, elem_size, elem_kind, TAG_LIST, "list",
            );
            LlvmVal::new(LlvmType::Ptr, arr)
        };
        for (idx, val) in vals.into_iter().enumerate() {
            let idx_val = LlvmVal::new(LlvmType::I32, idx.to_string());
            emit_array_element_store(self, &arr_val, &idx_val, val, elem_ty, elem_size, elem_kind);
        }
        Ok(arr_val)
    }

    /// Lowers `BinOp::ListConcat` (`lhs ++ rhs`).
    pub(super) fn lower_list_concat(
        &mut self,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut lhs_live = live_after.clone();
        collect_used_locals(rhs, &self.direct_closures, &mut lhs_live);
        let tmark = self.wasm_temps_mark();
        let (l, rel_l) = self.borrow_expr(lhs, &lhs_live)?;
        if rel_l {
            self.wasm_push_temp(&l);
        }
        let (r, rel_r) = self.borrow_expr(rhs, live_after)?;
        self.wasm_truncate_temps(tmark);
        self.rt.require_array(self.mw);
        let out = self.fw.fresh_reg("lcat");
        if rel_l {
            self.mw.declare_extern(
                "flick_array_concat_owned",
                "declare ptr @flick_array_concat_owned(ptr, ptr nocapture readonly) nounwind willreturn",
            );
            self.fw.emit(&format!(
                "{out} = call ptr @flick_array_concat_owned(ptr {}, ptr {})",
                l.repr, r.repr
            ));
        } else {
            self.fw.emit(&format!(
                "{out} = call ptr @flick_array_concat(ptr {}, ptr {})",
                l.repr, r.repr
            ));
        }
        if rel_r {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
        }
        Ok(LlvmVal::new(LlvmType::Ptr, out))
    }

    /// Lowers `SpecExprKind::Generate { body, .. }` into a growable `flick_array_t`.
    pub(super) fn lower_generate(
        &mut self,
        body: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let Some(fast) = self.try_lower_generate_direct_each(body, whole, live_after)? {
            return Ok(fast);
        }
        let elem_ref = collection_item_type(whole.ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let arr_init = self.emit_array_new_for_layout(
            "0", "8", elem_ty, elem_size, elem_kind, TAG_LIST, "gen.init",
        );
        let slot = self.fw.fresh_reg("gen.slot");
        self.fw.emit_alloca(&slot, "ptr");
        self.fw.emit(&format!("store ptr {arr_init}, ptr {slot}"));
        self.gen_stack.push(GenAccumulator {
            arr_slot: slot.clone(),
            elem_ty,
            elem_kind,
        });
        let body_val = self.lower_expr_live(body, live_after)?;
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
        let _ = self.gen_stack.pop();
        let out = self.fw.fresh_reg("gen.out");
        self.fw.emit(&format!("{out} = load ptr, ptr {slot}"));
        Ok(LlvmVal::new(LlvmType::Ptr, out))
    }

    /// Lowers `SpecExprKind::Yield(val)` inside an enclosing `Generate`.
    pub(super) fn lower_yield(
        &mut self,
        inner: &SpecExpr,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let Some(acc) = self.gen_stack.last().cloned() else {
            return Err(CodegenError::at(
                span,
                "`yield` outside of `Generate` is not supported on native",
            ));
        };
        let val = self.lower_expr_live(inner, live_after)?;
        let coerced = if acc.elem_kind == 1 {
            self.coerce(val, LlvmType::Ptr)
        } else {
            self.coerce(val, acc.elem_ty)
        };
        let tmp = self.fw.fresh_reg("ytmp");
        self.fw.emit_alloca(&tmp, &coerced.ty.ir_name());
        self.fw.emit(&format!(
            "store {} {}, ptr {tmp}",
            coerced.ty.ir_name(),
            coerced.repr
        ));
        let cur = self.fw.fresh_reg("gcur");
        let next = self.fw.fresh_reg("gnxt");
        self.fw
            .emit(&format!("{cur} = load ptr, ptr {}", acc.arr_slot));
        self.fw.emit(&format!(
            "{next} = call ptr @flick_array_push_bytes(ptr {cur}, ptr {tmp})"
        ));
        self.fw
            .emit(&format!("store ptr {next}, ptr {}", acc.arr_slot));
        Ok(LlvmVal::unit())
    }

    /// Lowers `SpecExprKind::Each { stop, source, pat, body }` as a contiguous
    /// `0..len` loop that exits early whenever `stop` evaluates to `true`.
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
        let elem_ref = collection_item_type(source.ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);

        let outer_snapshot: BTreeSet<String> = self.owned.keys().cloned().collect();
        self.loop_outer_owned.push(outer_snapshot);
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
        let lbl_done = self.fw.fresh_label("each.done");
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        let i_reg = self.fw.fresh_reg("eidx");
        self.fw.emit(&format!("{i_reg} = load i32, ptr {idx_slot}"));
        let cmp = self.fw.fresh_reg("ecmp");
        self.fw
            .emit(&format!("{cmp} = icmp ult i32 {i_reg}, {len}"));
        if let Some(stop_expr) = stop {
            let lbl_stop = self.fw.fresh_label("each.stop");
            self.fw.emit_term(&format!(
                "br i1 {cmp}, label %{lbl_stop}, label %{lbl_done}"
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
                "br i1 {cmp}, label %{lbl_body}, label %{lbl_done}"
            ));
        }

        self.fw.start_block(&lbl_body);
        let idx_val = LlvmVal::new(LlvmType::I32, i_reg.clone());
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
        self.bind_irrefutable_pat(pat, elem_val, elem_ref, &body_live, span)?;
        let res_v = self.lower_expr_live(body, &body_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &res_v);
            self.trim_owned(&BTreeSet::new());
            self.reset_loop_arena_opt(loop_arena.as_deref());
            let next_i = self.fw.fresh_reg("enxt");
            self.fw.emit(&format!("{next_i} = add nuw i32 {i_reg}, 1"));
            self.fw.emit(&format!("store i32 {next_i}, ptr {idx_slot}"));
            if let Some(meta) = loop_meta {
                self.fw
                    .emit_term(&format!("br label %{lbl_cond}, !llvm.loop !{meta}"));
            } else {
                self.fw.emit_term(&format!("br label %{lbl_cond}"));
            }
        }
        self.locals = saved_locals;
        self.fw.start_block(&lbl_done);
        self.exit_loop_arena_opt(loop_arena.as_deref());
        self.loop_outer_owned.pop();
        if rel_src {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &src_val);
        }
        self.trim_owned(live_after);
        Ok(LlvmVal::unit())
    }

    pub(super) fn emit_owned_elem_load(
        &mut self,
        oa: &LlvmVal,
        idx: &LlvmVal,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) -> LlvmVal {
        let bak = self.fw.fresh_reg("oag.b");
        let st = self.fw.fresh_reg("oag.st");
        let abs = self.fw.fresh_reg("oag.abs");
        self.fw.emit(&format!(
            "{bak} = call ptr @flick_owned_backing(ptr {})",
            oa.repr
        ));
        self.fw.emit(&format!(
            "{st} = call i32 @flick_owned_start(ptr {})",
            oa.repr
        ));
        self.fw.emit(&format!("{abs} = add i32 {st}, {}", idx.repr));
        emit_array_element_load(
            self,
            &LlvmVal::new(LlvmType::Ptr, bak),
            &LlvmVal::new(LlvmType::I32, abs),
            elem_ty,
            elem_size,
            elem_kind,
        )
    }

    pub(super) fn emit_owned_elem_store(
        &mut self,
        oa: &LlvmVal,
        idx: &LlvmVal,
        val: LlvmVal,
        elem_ty: LlvmType,
        elem_size: u32,
        elem_kind: u32,
    ) {
        let bak = self.fw.fresh_reg("oas.b");
        let st = self.fw.fresh_reg("oas.st");
        let abs = self.fw.fresh_reg("oas.abs");
        self.fw.emit(&format!(
            "{bak} = call ptr @flick_owned_backing(ptr {})",
            oa.repr
        ));
        self.fw.emit(&format!(
            "{st} = call i32 @flick_owned_start(ptr {})",
            oa.repr
        ));
        self.fw.emit(&format!("{abs} = add i32 {st}, {}", idx.repr));
        emit_array_element_store(
            self,
            &LlvmVal::new(LlvmType::Ptr, bak),
            &LlvmVal::new(LlvmType::I32, abs),
            val,
            elem_ty,
            elem_size,
            elem_kind,
        );
    }
}
