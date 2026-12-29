//! Direct inline LLVM lowering for `OwnedArray.Core` slice accessors
//! (`slice_length`, `slice_offset`, `slice_get`, `slice_set`), eliminating
//! cross-CGU calls and redundant slice RC traffic inside parallel loops.

mod match_fuse;

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind, SymbolId};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type, emit_raw_data_store};
use super::expr::{FnLower, format_call_args};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::tail_trampoline::FnSig;
use super::types::LlvmType;
use super::unboxed::{AggKind, emit_construct_unboxed};

impl FnLower<'_> {
    pub(super) fn eval_slice_arg(
        &mut self,
        s_expr: &SpecExpr,
        s_live: &BTreeSet<String>,
        live_after_all: &BTreeSet<String>,
    ) -> Result<(LlvmVal, bool), CodegenError> {
        if let SpecExprKind::Local(name) = &s_expr.kind
            && (self.borrowed_locals.contains(name) || live_after_all.contains(name))
        {
            return self.borrow_expr(s_expr, s_live);
        }
        let val = self.lower_expr_live(s_expr, s_live)?;
        let rel = self.catalog.is_managed(val.ty);
        Ok((val, rel))
    }

    /// Lowers saturated direct calls to `OwnedArray.Core.slice_{length,offset,get,set}`
    /// inline with a cold out-of-bounds fallback to the canonical callee.
    pub(super) fn try_lower_owned_slice_direct_call(
        &mut self,
        target: &SymbolId,
        dicts: &[SpecDict],
        args: &[&SpecExpr],
        whole: &SpecExpr,
        sig: &FnSig,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if !dicts.is_empty() || self.current_item.as_deref() == Some(target.as_str()) {
            return Ok(None);
        }
        let Some(def) = self.specialized.definitions.get(target) else {
            return Ok(None);
        };
        if def.source.0 != "OwnedArray.Core" || args.len() != sig.params.len() {
            return Ok(None);
        }
        match (def.source.1.as_str(), args.len()) {
            ("slice_length", 1) => {
                let (s, rel_s) = self.borrow_expr(args[0], live_after)?;
                self.rt.require_array(self.mw);
                let len = self.emit_owned_len_i32(&s.repr);
                if rel_s {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                }
                Ok(Some(self.coerce(LlvmVal::new(LlvmType::I32, len), sig.ret)))
            }
            ("slice_offset", 1) => {
                let (s, rel_s) = self.borrow_expr(args[0], live_after)?;
                self.rt.require_array(self.mw);
                let off = self.emit_owned_start_i32(&s.repr);
                if rel_s {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
                }
                Ok(Some(self.coerce(LlvmVal::new(LlvmType::I32, off), sig.ret)))
            }
            ("slice_get", 2) if matches!(sig.ret, LlvmType::Agg(_) | LlvmType::Ptr) => self
                .lower_owned_slice_get_fast(target, args[0], args[1], whole, sig, live_after)
                .map(Some),
            ("slice_set", 3) if matches!(sig.ret, LlvmType::Agg(_) | LlvmType::Ptr) => self
                .try_lower_owned_slice_set_fast(target, args[0], args[1], args[2], sig, live_after),
            _ => Ok(None),
        }
    }

    fn lower_owned_slice_get_fast(
        &mut self,
        target: &SymbolId,
        s_expr: &SpecExpr,
        idx_expr: &SpecExpr,
        whole: &SpecExpr,
        sig: &FnSig,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let elem_ref = collection_item_type(s_expr.ty.as_ref())
            .or_else(|| collection_item_type(whole.ty.as_ref()));
        let (et, es, ek) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let mut s_live = live_after.clone();
        collect_used_locals(idx_expr, &self.direct_closures, &mut s_live);
        let (s, rel_s) = self.eval_slice_arg(s_expr, &s_live, live_after)?;
        let tmark = self.wasm_temps_mark();
        if rel_s {
            self.wasm_push_temp(&s);
        }
        let raw_idx = self.lower_expr_live(idx_expr, live_after)?;
        self.wasm_truncate_temps(tmark);
        let idx = self.coerce(raw_idx, LlvmType::I32);

        self.rt.require_array(self.mw);
        let len = self.emit_owned_len_i32(&s.repr);
        let in_bounds = self.fw.fresh_reg("osg.ok");
        self.fw
            .emit(&format!("{in_bounds} = icmp ult i32 {}, {len}", idx.repr));
        let l_fast = self.fw.fresh_label("osg.fast");
        let l_oob = self.fw.fresh_label("osg.oob");
        let l_join = self.fw.fresh_label("osg.join");
        self.fw.emit_term(&format!(
            "br i1 {in_bounds}, label %{l_fast}, label %{l_oob}"
        ));

        self.fw.start_block(&l_fast);
        let loaded = self.emit_owned_elem_load(&s, &idx, et, es, ek);
        if rel_s {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let ok_val = self.emit_result_ok_for_ret(loaded, sig.ret);
        let fast_bb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));

        self.fw.start_block(&l_oob);
        if !rel_s {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let s_arg = self.coerce(s, sig.params[0].1);
        let i_arg = self.coerce(idx, sig.params[1].1);
        let args_str = format_call_args(&[s_arg, i_arg]);
        let oob_res = self.fw.fresh_reg("osg.err");
        self.fw.emit(&format!(
            "{oob_res} = call {} @{}({args_str})",
            sig.ret.ir_name(),
            sig.llvm_name
        ));
        let callee_may_fail = self.fn_may_fail(target);
        self.emit_wasm_err_check(callee_may_fail);
        let oob_bb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));

        self.fw.start_block(&l_join);
        let out = self.fw.fresh_reg("osg.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{fast_bb} ], [ {oob_res}, %{oob_bb} ]",
            sig.ret.ir_name(),
            ok_val.repr
        ));
        Ok(LlvmVal::new(sig.ret, out))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits inline bounds-checked slice_set fast path with boxed-array guard and OOB fallback"
    )]
    fn try_lower_owned_slice_set_fast(
        &mut self,
        target: &SymbolId,
        s_expr: &SpecExpr,
        idx_expr: &SpecExpr,
        val_expr: &SpecExpr,
        sig: &FnSig,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let elem_ref = collection_item_type(s_expr.ty.as_ref()).or(val_expr.ty.as_ref());
        let (et, es, ek) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        if ek == 2 {
            return Ok(None);
        }
        let mut idx_live = live_after.clone();
        collect_used_locals(val_expr, &self.direct_closures, &mut idx_live);
        let mut s_live = idx_live.clone();
        collect_used_locals(idx_expr, &self.direct_closures, &mut s_live);
        let (s, rel_s) = self.eval_slice_arg(s_expr, &s_live, live_after)?;
        let tmark = self.wasm_temps_mark();
        if rel_s {
            self.wasm_push_temp(&s);
        }
        let raw_idx = self.lower_expr_live(idx_expr, &idx_live)?;
        let idx = self.coerce(raw_idx, LlvmType::I32);
        let val = self.lower_expr_live(val_expr, live_after)?;
        self.wasm_truncate_temps(tmark);

        self.rt.require_array(self.mw);
        let len = self.emit_owned_len_i32(&s.repr);
        let in_bounds = self.fw.fresh_reg("oss.ok");
        self.fw
            .emit(&format!("{in_bounds} = icmp ult i32 {}, {len}", idx.repr));
        let l_fast = self.fw.fresh_label("oss.fast");
        let l_oob = self.fw.fresh_label("oss.oob");
        let l_join = self.fw.fresh_label("oss.join");
        self.fw.emit_term(&format!(
            "br i1 {in_bounds}, label %{l_fast}, label %{l_oob}"
        ));

        self.fw.start_block(&l_fast);
        let bak = self.emit_owned_backing_ptr(&s.repr);
        let st = self.emit_owned_start_i32(&s.repr);
        let abs = self.fw.fresh_reg("oss.abs");
        self.fw.emit(&format!("{abs} = add i32 {st}, {}", idx.repr));
        let abs_val = LlvmVal::new(LlvmType::I32, abs);
        if ek == 1 {
            let boxed = self.coerce(val.clone(), LlvmType::Ptr);
            self.fw.emit(&format!(
                "call void @flick_array_store_ptr(ptr {bak}, i32 {}, ptr {})",
                abs_val.repr, boxed.repr
            ));
        } else {
            let arr_ek = self.emit_array_elem_kind(&bak);
            let is_box = self.fw.fresh_reg("oss.isb");
            self.fw.emit(&format!("{is_box} = icmp eq i32 {arr_ek}, 1"));
            let l_raw = self.fw.fresh_label("oss.raw");
            let l_box = self.fw.fresh_label("oss.box");
            let l_sdone = self.fw.fresh_label("oss.sdone");
            self.fw
                .emit_term(&format!("br i1 {is_box}, label %{l_box}, label %{l_raw}"));

            self.fw.start_block(&l_raw);
            let coerced = self.coerce(val.clone(), et);
            let data = self.emit_array_data(&bak);
            emit_raw_data_store(self, &data, &abs_val, &coerced, es);
            self.fw.emit_term(&format!("br label %{l_sdone}"));

            self.fw.start_block(&l_box);
            let boxed = self.coerce(val.clone(), LlvmType::Ptr);
            self.fw.emit(&format!(
                "call void @flick_array_store_ptr(ptr {bak}, i32 {}, ptr {})",
                abs_val.repr, boxed.repr
            ));
            self.fw.emit_term(&format!("br label %{l_sdone}"));

            self.fw.start_block(&l_sdone);
        }
        if rel_s {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let ok_val = self.emit_result_ok_for_ret(LlvmVal::unit(), sig.ret);
        let fast_bb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));

        self.fw.start_block(&l_oob);
        if !rel_s {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &s);
        }
        let s_arg = self.coerce(s, sig.params[0].1);
        let i_arg = self.coerce(idx, sig.params[1].1);
        let v_arg = self.coerce(val, sig.params[2].1);
        let args_str = format_call_args(&[s_arg, i_arg, v_arg]);
        let oob_res = self.fw.fresh_reg("oss.err");
        self.fw.emit(&format!(
            "{oob_res} = call {} @{}({args_str})",
            sig.ret.ir_name(),
            sig.llvm_name
        ));
        let callee_may_fail = self.fn_may_fail(target);
        self.emit_wasm_err_check(callee_may_fail);
        let oob_bb = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{l_join}"));

        self.fw.start_block(&l_join);
        let out = self.fw.fresh_reg("oss.res");
        self.fw.emit(&format!(
            "{out} = phi {} [ {}, %{fast_bb} ], [ {oob_res}, %{oob_bb} ]",
            sig.ret.ir_name(),
            ok_val.repr
        ));
        Ok(Some(LlvmVal::new(sig.ret, out)))
    }

    fn emit_result_ok_for_ret(&mut self, val: LlvmVal, ret_ty: LlvmType) -> LlvmVal {
        let tag = self.result_ctor_tag("Ok").unwrap_or(0);
        if let LlvmType::Agg(agg_id) = ret_ty {
            let layout = self.catalog.get(agg_id).clone();
            return match &layout.kind {
                AggKind::OptionTag { nullary_tag, .. } if tag == *nullary_tag => {
                    emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, tag, &[])
                }
                AggKind::TaggedPacked { ctor_fields } => {
                    let field_ty = ctor_fields
                        .get(&tag)
                        .and_then(|fs| fs.first())
                        .copied()
                        .unwrap_or(val.ty);
                    let coerced = self.coerce(val, field_ty);
                    emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, tag, &[coerced])
                }
                _ => {
                    let field_ty = layout.fields.last().copied().unwrap_or(val.ty);
                    let coerced = self.coerce(val, field_ty);
                    emit_construct_unboxed(self.catalog, &mut self.fw, agg_id, tag, &[coerced])
                }
            };
        }
        let coerced = self.coerce(val, LlvmType::Ptr);
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            tag,
            &[coerced],
        )
    }
}
