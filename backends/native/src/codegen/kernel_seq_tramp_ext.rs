//! Option, unfold, and pair LLVM trampoline emitters for lazy `Seq`.

use super::closure_curry::emit_curried_closure_call_in_fw;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::{
    AggKind, emit_construct_unboxed, emit_extract_unboxed_field, emit_test_unboxed_tag,
};

impl FnLower<'_> {
    pub(super) fn emit_seq_opt_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_p: LlvmType,
        cb_r: LlvmType,
        out_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("seq_opt", "<seq:opt>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, false);
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a_raw, cb_p);
        let opt = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            cb_r,
        );
        let l_some = fw.fresh_label("so.some");
        let l_none = fw.fresh_label("so.none");
        let inner = self.emit_seq_branch_option(&mut fw, &opt, &l_some, &l_none);
        let val = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, inner, out_ty);
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &val);
        fw.emit(&format!("store i64 {bits}, ptr %out"));
        fw.emit_term("ret i32 1");
        fw.start_block(&l_none);
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &opt);
        fw.emit_term("ret i32 0");
        self.mw.push_function(&format!(
            "define internal i32 @{name}(ptr %cl, i64 %a, ptr %out) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_seq_branch_option(
        &mut self,
        fw: &mut FuncWriter,
        opt: &LlvmVal,
        l_some: &str,
        l_none: &str,
    ) -> LlvmVal {
        if let LlvmType::Agg(opt_id) = opt.ty {
            let some_tag = match self.catalog.get(opt_id).kind {
                AggKind::OptionTag { payload_tag, .. } => payload_tag,
                _ => 1,
            };
            let is_some = emit_test_unboxed_tag(self.catalog, fw, opt, opt_id, some_tag);
            fw.emit_term(&format!(
                "br i1 {}, label %{l_some}, label %{l_none}",
                is_some.repr
            ));
            fw.start_block(l_some);
            let inner = emit_extract_unboxed_field(self.catalog, fw, opt, opt_id, some_tag, 0);
            if self.catalog.is_managed(inner.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, fw, &inner);
            }
            emit_release_val(self.catalog, self.mw, self.rt, fw, opt);
            inner
        } else {
            let tag = self.rt.emit_load_ctor_tag(fw, opt);
            let is_some = fw.fresh_reg("so.is");
            fw.emit(&format!("{is_some} = icmp ne i32 {}, 0", tag.repr));
            fw.emit_term(&format!(
                "br i1 {is_some}, label %{l_some}, label %{l_none}"
            ));
            fw.start_block(l_some);
            let inner =
                self.rt
                    .emit_load_aggregate_field(fw, self.catalog, opt, &[LlvmType::Ptr], 0);
            emit_retain_val(self.catalog, self.mw, self.rt, fw, &inner);
            emit_release_val(self.catalog, self.mw, self.rt, fw, opt);
            inner
        }
    }

    pub(super) fn emit_seq_unfold_tramp(
        &mut self,
        st_ty: LlvmType,
        cb_p: LlvmType,
        cb_r: LlvmType,
        elem_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("seq_unf", "<seq:unfold>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let st_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%st", st_ty, false);
        let st = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, st_raw, cb_p);
        let opt = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[st],
            cb_r,
        );
        let l_some = fw.fresh_label("su.some");
        let l_none = fw.fresh_label("su.none");
        let pair = self.emit_seq_branch_option(&mut fw, &opt, &l_some, &l_none);
        let (ev, ns) = if let LlvmType::Agg(pid) = pair.ty {
            let e = emit_extract_unboxed_field(self.catalog, &mut fw, &pair, pid, 0, 0);
            let s = emit_extract_unboxed_field(self.catalog, &mut fw, &pair, pid, 0, 1);
            if self.catalog.is_managed(e.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &e);
            }
            if self.catalog.is_managed(s.ty) {
                emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &s);
            }
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &pair);
            (e, s)
        } else {
            let fts = [LlvmType::Ptr, LlvmType::Ptr];
            let e = self
                .rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &pair, &fts, 0);
            let s = self
                .rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &pair, &fts, 1);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &e);
            emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &s);
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &pair);
            (e, s)
        };
        let ev_c = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, ev, elem_ty);
        let ns_c = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, ns, st_ty);
        let (eb, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &ev_c);
        let (sb, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &ns_c);
        fw.emit(&format!("store i64 {eb}, ptr %eout"));
        fw.emit(&format!("store i64 {sb}, ptr %sout"));
        fw.emit_term("ret i32 1");
        fw.start_block(&l_none);
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &opt);
        fw.emit_term("ret i32 0");
        self.mw.push_function(&format!(
            "define internal i32 @{name}(ptr %cl, i64 %st, ptr %eout, ptr %sout) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_seq_pair_tramp(
        &mut self,
        a_ty: LlvmType,
        b_ty: LlvmType,
        pair_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("seq_pair", "<seq:pair>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", a_ty, false);
        let b = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%b", b_ty, false);
        let pair = if let LlvmType::Agg(pid) = pair_ty {
            let fs = self.catalog.get(pid).fields.clone();
            let ca = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a, fs[0]);
            let cb = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b, fs[1]);
            emit_construct_unboxed(self.catalog, &mut fw, pid, 0, &[ca, cb])
        } else {
            let pa = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a, LlvmType::Ptr);
            let pb = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b, LlvmType::Ptr);
            self.rt
                .emit_heap_aggregate(self.mw, &mut fw, self.catalog, TAG_ADT, 0, &[pa, pb])
        };
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &pair);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %unused, i64 %a, i64 %b) {{\n{fw}}}"
        ));
        name
    }
}
