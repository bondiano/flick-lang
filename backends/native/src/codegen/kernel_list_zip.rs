//! Single-pass dense LLVM loop lowering for `List.zip`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::SpecExpr;

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::{TAG_ADT, TAG_LIST};
use super::types::LlvmType;
use super::unboxed::emit_construct_unboxed;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass dense List.zip LLVM loop"
    )]
    pub(super) fn lower_list_zip_fast(
        &mut self,
        lhs_expr: &SpecExpr,
        rhs_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut lhs_live = live_after.clone();
        collect_used_locals(rhs_expr, &self.direct_closures, &mut lhs_live);
        let (lhs_arr, drop_lhs) = self.borrow_expr(lhs_expr, &lhs_live)?;
        let mut rhs_live = live_after.clone();
        if !drop_lhs {
            collect_used_locals(lhs_expr, &self.direct_closures, &mut rhs_live);
        }
        let (rhs_arr, drop_rhs) = self.borrow_expr(rhs_expr, &rhs_live)?;
        let left_ref = collection_item_type(lhs_expr.ty.as_ref());
        let right_ref = collection_item_type(rhs_expr.ty.as_ref());
        let left_ty = left_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let right_ty = right_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (left_storage, left_bytes, left_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            left_ref,
            self.rt.profile.pointer_bits,
        );
        let (right_storage, right_bytes, right_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            right_ref,
            self.rt.profile.pointer_bits,
        );
        let out_ref = collection_item_type(whole.ty.as_ref());
        let pair_ty = out_ref.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let (out_storage, out_bytes, out_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            out_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let la = self.fw.fresh_reg("lz.la");
        let lb = self.fw.fresh_reg("lz.lb");
        let cmp = self.fw.fresh_reg("lz.cmp");
        let len = self.fw.fresh_reg("lz.len");
        self.fw.emit(&format!(
            "{la} = call i32 @flick_array_len(ptr {})",
            lhs_arr.repr
        ));
        self.fw.emit(&format!(
            "{lb} = call i32 @flick_array_len(ptr {})",
            rhs_arr.repr
        ));
        self.fw.emit(&format!("{cmp} = icmp slt i32 {la}, {lb}"));
        self.fw
            .emit(&format!("{len} = select i1 {cmp}, i32 {la}, i32 {lb}"));
        let out_arr = self.emit_array_new_for_layout(
            &len,
            &len,
            out_storage,
            out_bytes,
            out_kind,
            TAG_LIST,
            "lz.out",
        );
        let out_val = LlvmVal::new(LlvmType::Ptr, out_arr);
        let i_slot = self.fw.fresh_reg("lz.ip");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {i_slot}"));
        let l_cond = self.fw.fresh_label("lz.c");
        let l_body = self.fw.fresh_label("lz.b");
        let l_done = self.fw.fresh_label("lz.d");
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_cond);
        let i = self.fw.fresh_reg("lz.i");
        let lt = self.fw.fresh_reg("lz.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_done}"));
        self.fw.start_block(&l_body);
        let iv = LlvmVal::new(LlvmType::I32, i.clone());
        let av =
            self.load_elem_unboxed(&lhs_arr, &iv, left_storage, left_ty, left_bytes, left_kind);
        let bv = self.load_elem_unboxed(
            &rhs_arr,
            &iv,
            right_storage,
            right_ty,
            right_bytes,
            right_kind,
        );
        let pair = if let LlvmType::Agg(id) = pair_ty {
            let expected = self.catalog.get(id).fields.clone();
            let c0 = expected
                .first()
                .copied()
                .map_or(av.clone(), |t| self.coerce(av, t));
            let c1 = expected
                .get(1)
                .copied()
                .map_or(bv.clone(), |t| self.coerce(bv, t));
            emit_construct_unboxed(self.catalog, &mut self.fw, id, 0, &[c0, c1])
        } else {
            let pa = self.coerce(av, LlvmType::Ptr);
            let pb = self.coerce(bv, LlvmType::Ptr);
            self.rt
                .emit_heap_aggregate(self.mw, &mut self.fw, self.catalog, TAG_ADT, 0, &[pa, pb])
        };
        self.store_elem_boxed(&out_val, &iv, pair, out_storage, out_bytes, out_kind);
        let ni = self.fw.fresh_reg("lz.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{l_cond}"));
        self.fw.start_block(&l_done);
        if drop_rhs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rhs_arr);
        }
        if drop_lhs {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lhs_arr);
        } else {
            self.trim_owned(live_after);
        }
        Ok(out_val)
    }
}
