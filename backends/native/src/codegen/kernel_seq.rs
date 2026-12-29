//! Contiguous `Seq` (`flick:rt` `seq*`) kernel intrinsics over `flick_array_t*`.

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
use super::types::{LlvmType, split_fun_type};

impl FnLower<'_> {
    /// Lowers `flick:rt` `seq*` foreign bindings over `flick_array_t*` sequences.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Seq fold, append, range, map, filter, take, drop, any, all, find, first"
    )]
    pub(super) fn try_lower_seq_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        ret_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        if fmod != "flick:rt" {
            return None;
        }
        match fname {
            "seqOfList" | "seqToList" if evaled.len() == 1 => Some(evaled[0].clone()),
            "seqAppend" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let l = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("scat");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_array_concat(ptr {}, ptr {})",
                    l.repr, r.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
                Some(LlvmVal::new(LlvmType::Ptr, out))
            }
            "seqFold" | "seqFoldEffect" if evaled.len() == 3 => {
                self.rt.require_array(self.mw);
                let f = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let acc_ty =
                    ret_ty.map_or(evaled[1].ty, |t| self.catalog.resolve_type(self.program, t));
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
                let lbl_loop = self.fw.fresh_label("sf.loop");
                let lbl_body = self.fw.fresh_label("sf.body");
                let lbl_end = self.fw.fresh_label("sf.end");
                self.fw.emit_term(&format!("br label %{lbl_loop}"));

                self.fw.start_block(&lbl_loop);
                let i = self.fw.fresh_reg("sf.idx");
                let more = self.fw.fresh_reg("sf.more");
                self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
                self.fw.emit(&format!("{more} = icmp ult i32 {i}, {len}"));
                self.fw.emit_term(&format!(
                    "br i1 {more}, label %{lbl_body}, label %{lbl_end}"
                ));

                let (cb_p0, cb_p1, cb_ret) =
                    raw_args[0]
                        .ty
                        .as_ref()
                        .map_or((acc_ty, elem_ty, acc_ty), |fty| {
                            let (ps, r) = split_fun_type(fty, 2);
                            let p0 = ps
                                .first()
                                .map_or(acc_ty, |t| self.catalog.resolve_type(self.program, t));
                            let p1 = ps
                                .get(1)
                                .map_or(elem_ty, |t| self.catalog.resolve_type(self.program, t));
                            let rt = self.catalog.resolve_type(self.program, &r);
                            (p0, p1, rt)
                        });
                self.fw.start_block(&lbl_body);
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
                self.fw.emit_term(&format!("br label %{lbl_loop}"));

                self.fw.start_block(&lbl_end);
                let out = self.fw.fresh_reg("sf.out");
                self.fw.emit(&format!(
                    "{out} = load {}, ptr {acc_slot}",
                    acc_ty.ir_name()
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &seq);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
                Some(LlvmVal::new(acc_ty, out))
            }
            "seqFirst" if evaled.len() == 1 => {
                self.rt.require_array(self.mw);
                let seq = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let elem_ref = collection_item_type(raw_args[0].ty.as_ref());
                let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
                    self.program,
                    self.catalog,
                    elem_ref,
                    self.rt.profile.pointer_bits,
                );
                let len = self.fw.fresh_reg("s1.len");
                let ok = self.fw.fresh_reg("s1.ok");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_array_len(ptr {})",
                    seq.repr
                ));
                self.fw.emit(&format!("{ok} = icmp ugt i32 {len}, 0"));
                let out = self.emit_cond_option(&ok, ret_ty, |this| {
                    emit_array_element_load(
                        this,
                        &seq,
                        &LlvmVal::new(LlvmType::I32, "0"),
                        elem_ty,
                        elem_size,
                        elem_kind,
                    )
                });
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &seq);
                Some(out)
            }
            "seqRange" if evaled.len() == 2 => {
                self.rt.require_array(self.mw);
                let start = self.coerce(evaled[0].clone(), LlvmType::I32);
                let end = self.coerce(evaled[1].clone(), LlvmType::I32);
                let diff = self.fw.fresh_reg("sr.diff");
                let neg = self.fw.fresh_reg("sr.neg");
                let n = self.fw.fresh_reg("sr.n");
                self.fw
                    .emit(&format!("{diff} = sub i32 {}, {}", end.repr, start.repr));
                self.fw.emit(&format!("{neg} = icmp slt i32 {diff}, 0"));
                self.fw
                    .emit(&format!("{n} = select i1 {neg}, i32 0, i32 {diff}"));
                let arr = self.fw.fresh_reg("sr.arr");
                self.fw.emit(&format!(
                    "{arr} = call ptr @flick_array_new(i32 {n}, i32 {n}, i32 4, i32 0, i16 {TAG_LIST})"
                ));
                let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
                let idx_slot = self.fw.fresh_reg("sr.i");
                self.fw.emit_alloca(&idx_slot, "i32");
                self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
                let lbl_loop = self.fw.fresh_label("sr.loop");
                let lbl_body = self.fw.fresh_label("sr.body");
                let lbl_end = self.fw.fresh_label("sr.end");
                self.fw.emit_term(&format!("br label %{lbl_loop}"));

                self.fw.start_block(&lbl_loop);
                let i = self.fw.fresh_reg("sr.idx");
                let more = self.fw.fresh_reg("sr.more");
                self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
                self.fw.emit(&format!("{more} = icmp ult i32 {i}, {n}"));
                self.fw.emit_term(&format!(
                    "br i1 {more}, label %{lbl_body}, label %{lbl_end}"
                ));

                self.fw.start_block(&lbl_body);
                let val = self.fw.fresh_reg("sr.v");
                self.fw
                    .emit(&format!("{val} = add i32 {}, {i}", start.repr));
                emit_array_element_store(
                    self,
                    &arr_val,
                    &LlvmVal::new(LlvmType::I32, i.clone()),
                    LlvmVal::new(LlvmType::I32, val),
                    LlvmType::I32,
                    4,
                    0,
                );
                let inc = self.fw.fresh_reg("sr.inc");
                self.fw.emit(&format!("{inc} = add nuw i32 {i}, 1"));
                self.fw.emit(&format!("store i32 {inc}, ptr {idx_slot}"));
                self.fw.emit_term(&format!("br label %{lbl_loop}"));

                self.fw.start_block(&lbl_end);
                Some(arr_val)
            }
            "seqEachEffect" if evaled.len() == 2 => {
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
                let idx_slot = self.fw.fresh_reg("se.i");
                self.fw.emit_alloca(&idx_slot, "i32");
                self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
                let len = self.fw.fresh_reg("se.len");
                self.fw.emit(&format!(
                    "{len} = call i32 @flick_array_len(ptr {})",
                    seq.repr
                ));
                let lbl_loop = self.fw.fresh_label("se.loop");
                let lbl_body = self.fw.fresh_label("se.body");
                let lbl_end = self.fw.fresh_label("se.end");
                self.fw.emit_term(&format!("br label %{lbl_loop}"));

                self.fw.start_block(&lbl_loop);
                let i = self.fw.fresh_reg("se.idx");
                let more = self.fw.fresh_reg("se.more");
                self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
                self.fw.emit(&format!("{more} = icmp ult i32 {i}, {len}"));
                self.fw.emit_term(&format!(
                    "br i1 {more}, label %{lbl_body}, label %{lbl_end}"
                ));

                self.fw.start_block(&lbl_body);
                let elem = emit_array_element_load(
                    self,
                    &seq,
                    &LlvmVal::new(LlvmType::I32, i.clone()),
                    elem_ty,
                    elem_size,
                    elem_kind,
                );
                let unit_r = lower_closure_call(self, &f, &[elem], LlvmType::I32);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unit_r);
                let inc = self.fw.fresh_reg("se.inc");
                self.fw.emit(&format!("{inc} = add nuw i32 {i}, 1"));
                self.fw.emit(&format!("store i32 {inc}, ptr {idx_slot}"));
                self.fw.emit_term(&format!("br label %{lbl_loop}"));

                self.fw.start_block(&lbl_end);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &seq);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &f);
                Some(LlvmVal::unit())
            }
            _ => None,
        }
    }
}
