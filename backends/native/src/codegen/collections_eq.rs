//! Structural equality lowering for `List` (`flick_array_t*`) values.

use flick_ir::TypeRef;

use super::collections::{collection_elem_layout, emit_array_element_load};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;
use super::unboxed::emit_unboxed_eq;

impl FnLower<'_> {
    /// Emits structural equality on two borrowed `List` (`flick_array_t*`) values.
    #[must_use]
    pub(super) fn emit_list_eq(
        &mut self,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
        elem_ref: Option<&TypeRef>,
        negate: bool,
    ) -> LlvmVal {
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        self.rt.require_array(self.mw);
        let res_slot = self.fw.fresh_reg("leq.res");
        let idx_slot = self.fw.fresh_reg("leq.i");
        self.fw.emit_alloca(&res_slot, "i1");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i1 false, ptr {res_slot}"));

        let ll = self.fw.fresh_reg("leq.ll");
        let rl = self.fw.fresh_reg("leq.rl");
        let same_len = self.fw.fresh_reg("leq.sl");
        let lbl_loop = self.fw.fresh_label("leq.loop");
        let lbl_body = self.fw.fresh_label("leq.body");
        let lbl_true = self.fw.fresh_label("leq.true");
        let lbl_done = self.fw.fresh_label("leq.done");
        self.fw.emit(&format!(
            "{ll} = call i32 @flick_array_len(ptr {})",
            lhs.repr
        ));
        self.fw.emit(&format!(
            "{rl} = call i32 @flick_array_len(ptr {})",
            rhs.repr
        ));
        self.fw
            .emit(&format!("{same_len} = icmp eq i32 {ll}, {rl}"));
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        self.fw.emit_term(&format!(
            "br i1 {same_len}, label %{lbl_loop}, label %{lbl_done}"
        ));

        self.fw.start_block(&lbl_loop);
        let idx = self.fw.fresh_reg("leq.idx");
        let more = self.fw.fresh_reg("leq.more");
        self.fw.emit(&format!("{idx} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{more} = icmp ult i32 {idx}, {ll}"));
        self.fw.emit_term(&format!(
            "br i1 {more}, label %{lbl_body}, label %{lbl_true}"
        ));

        self.fw.start_block(&lbl_body);
        let idx_val = LlvmVal::new(LlvmType::I32, idx.clone());
        let lv = emit_array_element_load(self, lhs, &idx_val, elem_ty, elem_size, elem_kind);
        let rv = emit_array_element_load(self, rhs, &idx_val, elem_ty, elem_size, elem_kind);
        let eq = if lv.ty == LlvmType::Ptr {
            self.emit_ptr_structural_eq(&lv, &rv, elem_ref, false)
        } else {
            emit_unboxed_eq(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &lv,
                &rv,
                false,
            )
        };
        if elem_kind == 1 || self.catalog.is_managed(lv.ty) {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rv);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lv);
        }
        let nxt = self.fw.fresh_reg("leq.nxt");
        self.fw.emit(&format!("{nxt} = add nuw i32 {idx}, 1"));
        self.fw.emit(&format!("store i32 {nxt}, ptr {idx_slot}"));
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_loop}, label %{lbl_done}",
            eq.repr
        ));

        self.fw.start_block(&lbl_true);
        self.fw.emit(&format!("store i1 true, ptr {res_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_done}"));

        self.fw.start_block(&lbl_done);
        let raw = self.fw.fresh_reg("leq.out");
        self.fw.emit(&format!("{raw} = load i1, ptr {res_slot}"));
        if negate {
            let neg = self.fw.fresh_reg("leq.ne");
            self.fw.emit(&format!("{neg} = xor i1 {raw}, true"));
            LlvmVal::new(LlvmType::I1, neg)
        } else {
            LlvmVal::new(LlvmType::I1, raw)
        }
    }
}
