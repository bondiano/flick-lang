//! Contiguous `List` effect loops (`listFoldEffect`, `listEachEffect`, `listMapEffect`).

use flick_backend_support::specialize::SpecExpr;
use flick_ir::TypeRef;

use super::closure::lower_closure_call;
use super::collections::{
    collection_elem_layout, collection_item_type, emit_array_element_load, emit_array_element_store,
};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_LIST;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn lower_list_fold_effect(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_array(self.mw);
        let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
        let acc_ty = ret_ty.map_or(evaled[1].ty, |t| self.catalog.resolve_type(self.program, t));
        let init = self.coerce(evaled[1].clone(), acc_ty);
        let seq = self.coerce(evaled[2].clone(), LlvmType::Ptr);
        let elem_ref = collection_item_type(raw_args[2].ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let acc_slot = self.fw.fresh_reg("sf.acc");
        let idx_slot = self.fw.fresh_reg("sf.i");
        self.fw.emit_alloca(&acc_slot, &acc_ty.ir_name());
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!(
            "store {} {}, ptr {acc_slot}",
            acc_ty.ir_name(),
            init.repr
        ));
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let len = self.fw.fresh_reg("sf.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            seq.repr
        ));
        let l_loop = self.fw.fresh_label("sf.loop");
        let l_body = self.fw.fresh_label("sf.body");
        let l_end = self.fw.fresh_label("sf.end");
        self.fw.emit_term(&format!("br label %{l_loop}"));
        self.fw.start_block(&l_loop);
        let i = self.fw.fresh_reg("sf.idx");
        let more = self.fw.fresh_reg("sf.more");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{more} = icmp ult i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {more}, label %{l_body}, label %{l_end}"));
        let (cb_p0, cb_p1, cb_ret) = self.resolve_cb2_abi(raw_args[0], acc_ty, elem_ty, acc_ty);
        self.fw.start_block(&l_body);
        let cur_acc = self.fw.fresh_reg("sf.cur");
        self.fw.emit(&format!(
            "{cur_acc} = load {}, ptr {acc_slot}",
            acc_ty.ir_name()
        ));
        let elem = emit_array_element_load(
            self,
            &seq,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            elem_ty,
            elem_size,
            elem_kind,
        );
        let arg0 = self.coerce(LlvmVal::new(acc_ty, cur_acc), cb_p0);
        let arg1 = self.coerce(elem, cb_p1);
        let next_acc = lower_closure_call(self, &f, &[arg0, arg1], cb_ret);
        let next_c = self.coerce(next_acc, acc_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {acc_slot}",
            acc_ty.ir_name(),
            next_c.repr
        ));
        let inc = self.fw.fresh_reg("sf.inc");
        self.fw.emit(&format!("{inc} = add nuw i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {inc}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{l_loop}"));
        self.fw.start_block(&l_end);
        let out = self.fw.fresh_reg("sf.out");
        self.fw.emit(&format!(
            "{out} = load {}, ptr {acc_slot}",
            acc_ty.ir_name()
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &seq);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
        LlvmVal::new(acc_ty, out)
    }

    pub(super) fn lower_list_each_effect(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
    ) -> LlvmVal {
        self.rt.require_array(self.mw);
        let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
        let seq = self.coerce(evaled[1].clone(), LlvmType::Ptr);
        let elem_ref = collection_item_type(raw_args[1].ty.as_ref());
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let (cb_p, _) = self.resolve_cb_param_ret(raw_args[0], elem_ty, LlvmType::I32);
        if self.rt.profile.supports_posix_host
            && (!self.iterable_loop_catch.is_empty()
                || super::expr_loop_scan::expr_has_loop_exit(raw_args[0], None, false))
        {
            let catch_target = self.iterable_loop_catch.last().cloned();
            return self.emit_seq_each_with_loop_catch(
                &f,
                &seq,
                elem_ty,
                elem_size,
                elem_kind,
                cb_p,
                catch_target,
            );
        }
        let idx_slot = self.fw.fresh_reg("se.i");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let len = self.fw.fresh_reg("se.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            seq.repr
        ));
        let l_loop = self.fw.fresh_label("se.loop");
        let l_body = self.fw.fresh_label("se.body");
        let l_end = self.fw.fresh_label("se.end");
        self.fw.emit_term(&format!("br label %{l_loop}"));
        self.fw.start_block(&l_loop);
        let i = self.fw.fresh_reg("se.idx");
        let more = self.fw.fresh_reg("se.more");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{more} = icmp ult i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {more}, label %{l_body}, label %{l_end}"));
        self.fw.start_block(&l_body);
        let elem = emit_array_element_load(
            self,
            &seq,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            elem_ty,
            elem_size,
            elem_kind,
        );
        let arg = self.coerce(elem, cb_p);
        let unit_r = lower_closure_call(self, &f, &[arg], LlvmType::I32);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unit_r);
        let inc = self.fw.fresh_reg("se.inc");
        self.fw.emit(&format!("{inc} = add nuw i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {inc}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{l_loop}"));
        self.fw.start_block(&l_end);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &seq);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
        LlvmVal::unit()
    }

    pub(super) fn lower_list_map_effect(
        &mut self,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_array(self.mw);
        let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
        let seq = self.coerce(evaled[1].clone(), LlvmType::Ptr);
        let in_ref = collection_item_type(raw_args[1].ty.as_ref());
        let (in_ty, in_sz, in_kd) = collection_elem_layout(
            self.program,
            self.catalog,
            in_ref,
            self.rt.profile.pointer_bits,
        );
        let out_ref = collection_item_type(ret_ty);
        let (out_ty, out_sz, out_kd) = collection_elem_layout(
            self.program,
            self.catalog,
            out_ref,
            self.rt.profile.pointer_bits,
        );
        let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], in_ty, out_ty);
        let len = self.fw.fresh_reg("sm.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            seq.repr
        ));
        let dst =
            self.emit_array_new_for_layout(&len, &len, out_ty, out_sz, out_kd, TAG_LIST, "sm.dst");
        let dst_v = LlvmVal::new(LlvmType::Ptr, dst);
        let idx_s = self.fw.fresh_reg("sm.i");
        self.fw.emit_alloca(&idx_s, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_s}"));
        let l_c = self.fw.fresh_label("sm.c");
        let l_b = self.fw.fresh_label("sm.b");
        let l_d = self.fw.fresh_label("sm.d");
        self.fw.emit_term(&format!("br label %{l_c}"));
        self.fw.start_block(&l_c);
        let i = self.fw.fresh_reg("sm.idx");
        let more = self.fw.fresh_reg("sm.m");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_s}"));
        self.fw.emit(&format!("{more} = icmp ult i32 {i}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {more}, label %{l_b}, label %{l_d}"));
        self.fw.start_block(&l_b);
        let elem = emit_array_element_load(
            self,
            &seq,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            in_ty,
            in_sz,
            in_kd,
        );
        let arg = self.coerce(elem, cb_p);
        let mapped = lower_closure_call(self, &f, &[arg], cb_r);
        let mapped_c = self.coerce(mapped, out_ty);
        emit_array_element_store(
            self,
            &dst_v,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            mapped_c,
            out_ty,
            out_sz,
            out_kd,
        );
        let nxt = self.fw.fresh_reg("sm.n");
        self.fw.emit(&format!("{nxt} = add nuw i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {nxt}, ptr {idx_s}"));
        self.fw.emit_term(&format!("br label %{l_c}"));
        self.fw.start_block(&l_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &seq);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
        dst_v
    }
}
