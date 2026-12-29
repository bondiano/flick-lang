//! Contiguous `List`, `Generate`/`Each`/`Yield`, and shared array element
//! load/store helpers for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::SpecExpr;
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

/// Emits a typed element load at `index` from a `flick_array_t*` (retaining if `elem_kind == 1`),
/// safely unboxing if a boxed-element (`elem_kind == 1`) polymorphic list arrives at runtime.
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
    let ek = lower.fw.fresh_reg("aek");
    let is_box = lower.fw.fresh_reg("aisb");
    lower.fw.emit(&format!(
        "{ek} = call i32 @flick_array_elem_kind(ptr {})",
        arr.repr
    ));
    lower.fw.emit(&format!("{is_box} = icmp eq i32 {ek}, 1"));
    let l_raw = lower.fw.fresh_label("ael.raw");
    let l_box = lower.fw.fresh_label("ael.box");
    let l_end = lower.fw.fresh_label("ael.end");
    lower
        .fw
        .emit_term(&format!("br i1 {is_box}, label %{l_box}, label %{l_raw}"));

    lower.fw.start_block(&l_raw);
    let data = lower.fw.fresh_reg("adata");
    lower.fw.emit(&format!(
        "{data} = call ptr @flick_array_data(ptr {})",
        arr.repr
    ));
    let raw_out = emit_raw_data_load(lower, &data, idx, elem_ty, elem_size);
    if elem_kind == 2 {
        emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &raw_out);
    }
    let raw_end = lower.fw.current_block.clone();
    lower.fw.emit_term(&format!("br label %{l_end}"));

    lower.fw.start_block(&l_box);
    let bp = lower.fw.fresh_reg("aloadb");
    lower.fw.emit(&format!(
        "{bp} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {})",
        arr.repr, idx.repr
    ));
    let box_out = super::unboxed::emit_unbox_value(
        lower.catalog,
        lower.mw,
        lower.rt,
        &mut lower.fw,
        &LlvmVal::new(LlvmType::Ptr, bp),
        elem_ty,
        true,
    );
    let box_end = lower.fw.current_block.clone();
    lower.fw.emit_term(&format!("br label %{l_end}"));

    lower.fw.start_block(&l_end);
    let res = lower.fw.fresh_reg("ael.v");
    lower.fw.emit(&format!(
        "{res} = phi {} [ {}, %{raw_end} ], [ {}, %{box_end} ]",
        elem_ty.ir_name(),
        raw_out.repr,
        box_out.repr
    ));
    LlvmVal::new(elem_ty, res)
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

/// Active `Generate` accumulator pushed on `FnLower::gen_stack`.
#[derive(Debug, Clone)]
pub(super) enum GenAccumulator {
    Strict {
        arr_slot: String,
        elem_ty: LlvmType,
        elem_kind: u32,
        rem_slot: Option<String>,
        stop_slot: Option<String>,
    },
    Lazy {
        emit_fn: String,
        emit_ctx: String,
        stop_slot: String,
        elem_ty: LlvmType,
    },
}

impl GenAccumulator {
    pub(super) fn stop_slot(&self) -> Option<&str> {
        match self {
            Self::Strict { stop_slot, .. } => stop_slot.as_deref(),
            Self::Lazy { stop_slot, .. } => Some(stop_slot.as_str()),
        }
    }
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
        let mut vals = Vec::with_capacity(elems.len());
        let tmark = self.wasm_temps_mark();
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
        let mut rhs_live = live_after.clone();
        if !rel_l {
            collect_used_locals(lhs, &self.direct_closures, &mut rhs_live);
        }
        let (r, rel_r) = self.borrow_expr(rhs, &rhs_live)?;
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
        if !rel_l {
            self.trim_owned(live_after);
        }
        Ok(LlvmVal::new(LlvmType::Ptr, out))
    }

    /// Lowers `SpecExprKind::Generate { body, strict, limit, .. }` either into a
    /// lazy multi-shot `Seq` (`strict == false`) or a growable `flick_array_t`.
    pub(super) fn lower_generate(
        &mut self,
        body: &SpecExpr,
        strict: bool,
        limit: Option<&SpecExpr>,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if !strict {
            return self.lower_lazy_generate(body, limit, whole, live_after);
        }
        if limit.is_none()
            && let Some(fast) = self.try_lower_generate_direct_each(body, whole, live_after)?
        {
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
        let (rem_slot, stop_slot, skip_lbls) = if let Some(lim_expr) = limit {
            let mut lim_live = live_after.clone();
            collect_used_locals(body, &self.direct_closures, &mut lim_live);
            let raw = self.lower_expr_live(lim_expr, &lim_live)?;
            let lim = self.coerce(raw, LlvmType::I32);
            let rs = self.fw.fresh_reg("gen.rem");
            let ss = self.fw.fresh_reg("gen.stop");
            self.fw.emit_alloca(&rs, "i32");
            self.fw.emit_alloca(&ss, "i1");
            let pos = self.fw.fresh_reg("gen.pos");
            self.fw
                .emit(&format!("{pos} = icmp sgt i32 {}, 0", lim.repr));
            let cl = self.fw.fresh_reg("gen.cl");
            self.fw
                .emit(&format!("{cl} = select i1 {pos}, i32 {}, i32 0", lim.repr));
            let init_stop = self.fw.fresh_reg("gen.ist");
            self.fw.emit(&format!("{init_stop} = xor i1 {pos}, true"));
            self.fw.emit(&format!("store i32 {cl}, ptr {rs}"));
            self.fw.emit(&format!("store i1 {init_stop}, ptr {ss}"));
            let l_run = self.fw.fresh_label("gen.run");
            let l_done = self.fw.fresh_label("gen.done");
            self.fw
                .emit_term(&format!("br i1 {pos}, label %{l_run}, label %{l_done}"));
            self.fw.start_block(&l_run);
            (Some(rs), Some(ss), Some(l_done))
        } else {
            (None, None, None)
        };
        self.gen_stack.push(GenAccumulator::Strict {
            arr_slot: slot.clone(),
            elem_ty,
            elem_kind,
            rem_slot,
            stop_slot,
        });
        let body_val = self.lower_expr_live(body, live_after)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &body_val);
        }
        let _ = self.gen_stack.pop();
        if let Some(l_done) = skip_lbls {
            if !self.fw.terminated {
                self.fw.emit_term(&format!("br label %{l_done}"));
            }
            self.fw.start_block(&l_done);
        }
        let out = self.fw.fresh_reg("gen.out");
        self.fw.emit(&format!("{out} = load ptr, ptr {slot}"));
        Ok(LlvmVal::new(LlvmType::Ptr, out))
    }

    /// Lowers `SpecExprKind::Yield(val)` inside an enclosing strict or lazy `Generate`.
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
        let end_lbl = if let Some(ss) = acc.stop_slot() {
            let st = self.fw.fresh_reg("yst");
            self.fw.emit(&format!("{st} = load i1, ptr {ss}"));
            let l_go = self.fw.fresh_label("y.go");
            let l_end = self.fw.fresh_label("y.end");
            self.fw
                .emit_term(&format!("br i1 {st}, label %{l_end}, label %{l_go}"));
            self.fw.start_block(&l_go);
            Some(l_end)
        } else {
            None
        };
        let val = self.lower_expr_live(inner, live_after)?;
        match acc {
            GenAccumulator::Strict {
                arr_slot,
                elem_ty,
                elem_kind,
                rem_slot,
                stop_slot,
            } => {
                let coerced = if elem_kind == 1 {
                    self.coerce(val, LlvmType::Ptr)
                } else {
                    self.coerce(val, elem_ty)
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
                self.fw.emit(&format!("{cur} = load ptr, ptr {arr_slot}"));
                self.fw.emit(&format!(
                    "{next} = call ptr @flick_array_push_bytes(ptr {cur}, ptr {tmp})"
                ));
                self.fw.emit(&format!("store ptr {next}, ptr {arr_slot}"));
                if let (Some(rs), Some(ss)) = (rem_slot, stop_slot) {
                    let r0 = self.fw.fresh_reg("gr0");
                    let r1 = self.fw.fresh_reg("gr1");
                    let hit = self.fw.fresh_reg("ghit");
                    self.fw.emit(&format!("{r0} = load i32, ptr {rs}"));
                    self.fw.emit(&format!("{r1} = sub i32 {r0}, 1"));
                    self.fw.emit(&format!("store i32 {r1}, ptr {rs}"));
                    self.fw.emit(&format!("{hit} = icmp sle i32 {r1}, 0"));
                    self.fw.emit(&format!("store i1 {hit}, ptr {ss}"));
                }
            }
            GenAccumulator::Lazy {
                emit_fn,
                emit_ctx,
                stop_slot,
                elem_ty,
            } => {
                let coerced = self.coerce(val, elem_ty);
                let (bits, is_ptr) = super::kernel_par_tramp::pack_to_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &coerced,
                );
                let cont = self.fw.fresh_reg("ycont");
                let stop_b = self.fw.fresh_reg("ystop");
                self.fw.emit(&format!(
                    "{cont} = call i32 {emit_fn}(ptr {emit_ctx}, i64 {bits}, i32 {is_ptr})"
                ));
                self.fw.emit(&format!("{stop_b} = icmp eq i32 {cont}, 0"));
                self.fw.emit(&format!("store i1 {stop_b}, ptr {stop_slot}"));
            }
        }
        if let Some(l_end) = end_lbl {
            if !self.fw.terminated {
                self.fw.emit_term(&format!("br label %{l_end}"));
            }
            self.fw.start_block(&l_end);
        }
        Ok(LlvmVal::unit())
    }
}
