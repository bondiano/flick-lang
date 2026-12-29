//! Extern declarations and C-ABI trampolines for sequential/concurrent `Stream` & `Channel` foreigns.

use flick_ir::{IrType, TypeRef};

use super::closure::emit_curried_closure_call_in_fw;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_effect_tramp::coerce_in_fw;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_ADT;
use super::types::LlvmType;
use super::unboxed::emit_construct_unboxed;

pub(super) fn stream_elem_ref(stream_ty: Option<&TypeRef>) -> Option<&TypeRef> {
    match stream_ty.map(|t| &**t) {
        Some(IrType::Named { args, .. }) => args.last(),
        _ => None,
    }
}

impl FnLower<'_> {
    pub(super) fn require_par_stream_ops_decls(&mut self) {
        self.require_par_queue_decls();
        for (sym, decl) in [
            (
                "flick_par_stream_empty",
                "declare noalias ptr @flick_par_stream_empty() nounwind",
            ),
            (
                "flick_par_stream_never",
                "declare noalias ptr @flick_par_stream_never() nounwind",
            ),
            (
                "flick_par_stream_single",
                "declare noalias ptr @flick_par_stream_single(i64, i32) nounwind",
            ),
            (
                "flick_par_stream_fail",
                "declare noalias ptr @flick_par_stream_fail(i64, i32) nounwind",
            ),
            (
                "flick_par_stream_from_array",
                "declare noalias ptr @flick_par_stream_from_array(ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_from_seq",
                "declare noalias ptr @flick_par_stream_from_seq(ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_rechunk",
                "declare ptr @flick_par_stream_rechunk(ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_drop",
                "declare noalias ptr @flick_par_stream_drop(ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_take",
                "declare noalias ptr @flick_par_stream_take(ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_scan",
                "declare noalias ptr @flick_par_stream_scan(ptr, i64, i32, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_collect",
                "declare noalias ptr @flick_par_stream_collect(ptr, i32, i32, ptr, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_concat",
                "declare noalias ptr @flick_par_stream_concat(ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_zip",
                "declare noalias ptr @flick_par_stream_zip(ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_on_start",
                "declare noalias ptr @flick_par_stream_on_start(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_on_first",
                "declare noalias ptr @flick_par_stream_on_first(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_on_error",
                "declare noalias ptr @flick_par_stream_on_error(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_on_exit",
                "declare noalias ptr @flick_par_stream_on_exit(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_ensuring",
                "declare noalias ptr @flick_par_stream_ensuring(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_catch",
                "declare noalias ptr @flick_par_stream_catch(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_channel_acquire_release",
                "declare noalias ptr @flick_par_channel_acquire_release(ptr, ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_run_collect",
                "declare noalias ptr @flick_par_stream_run_collect(ptr, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_par_stream_run_count",
                "declare i32 @flick_par_stream_run_count(ptr)",
            ),
            (
                "flick_par_stream_run_drain",
                "declare void @flick_par_stream_run_drain(ptr)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    pub(super) fn stream_out_is_ptr(&mut self, stream_ty: Option<&TypeRef>) -> u32 {
        let ty = self.resolve_stream_elem_ty(stream_ty, None, 0);
        u32::from(matches!(ty, LlvmType::Ptr | LlvmType::Agg(_)))
    }

    pub(super) fn resolve_channel_chunk_elem_is_ptr(&mut self, acq_ty: Option<&TypeRef>) -> u32 {
        let Some(IrType::Named { args, .. }) = acq_ty.map(|t| &**t) else {
            return 0;
        };
        let Some(nonempty_ty) = args.last() else {
            return 0;
        };
        let Some(elem) = collection_item_type(Some(nonempty_ty)) else {
            return 0;
        };
        let lt = self.catalog.resolve_type(self.program, elem);
        u32::from(matches!(lt, LlvmType::Ptr | LlvmType::Agg(_)))
    }

    pub(super) fn emit_stream_scan_tramp(
        &mut self,
        state_ty: LlvmType,
        elem_ty: LlvmType,
        cb_s: LlvmType,
        cb_e: LlvmType,
        cb_r: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("st_scan", "<stream:scan>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let s0 = unpack_from_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            "%s",
            state_ty,
            true,
        );
        let e0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%e", elem_ty, true);
        let sc = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, s0, cb_s);
        let ec = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, e0, cb_e);
        let raw = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[sc, ec],
            cb_r,
        );
        let res = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, raw, state_ty);
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &res);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %s, i64 %e) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_stream_pair_tramp(
        &mut self,
        a_ty: LlvmType,
        b_ty: LlvmType,
        pair_ref: Option<&TypeRef>,
    ) -> String {
        let name = self.fresh_tramp_name("st_pair", "<stream:pair>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", a_ty, true);
        let b = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%b", b_ty, true);
        let pair_val = if let Some(pt) = pair_ref
            && let LlvmType::Agg(agg_id) = self.catalog.resolve_type(self.program, pt)
        {
            let exp = self.catalog.get(agg_id).fields.clone();
            let ca = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a, exp[0]);
            let cb = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b, exp[1]);
            emit_construct_unboxed(self.catalog, &mut fw, agg_id, 0, &[ca, cb])
        } else {
            let pa = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a, LlvmType::Ptr);
            let pb = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b, LlvmType::Ptr);
            self.rt
                .emit_heap_aggregate(self.mw, &mut fw, self.catalog, TAG_ADT, 0, &[pa, pb])
        };
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &pair_val);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(i64 %a, i64 %b) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_stream_thunk_void_tramp(&mut self) -> String {
        let name = self.fresh_tramp_name("st_thk", "<stream:thunk>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let raw = fw.fresh_reg("sth.r");
        fw.emit(&format!("{raw} = call ptr {}(ptr %cl)", entry.repr));
        let rv = LlvmVal::new(LlvmType::Ptr, raw);
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &rv);
        fw.emit_term("ret void");
        self.mw
            .push_function(&format!("define internal void @{name}(ptr %cl) {{\n{fw}}}"));
        name
    }

    pub(super) fn emit_stream_uvoid_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_param: LlvmType,
        cb_ret: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("st_uv", "<stream:uvoid>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let a0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, true);
        let ac = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a0, cb_param);
        let r = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[ac],
            cb_ret,
        );
        if self.catalog.is_managed(r.ty) {
            emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &r);
        }
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, i64 %a) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_stream_unary_ptr_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_param: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("st_up", "<stream:uptr>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let a0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, true);
        let ac = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a0, cb_param);
        let r = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[ac],
            LlvmType::Ptr,
        );
        fw.emit_term(&format!("ret ptr {}", r.repr));
        self.mw.push_function(&format!(
            "define internal ptr @{name}(ptr %cl, i64 %a) {{\n{fw}}}"
        ));
        name
    }
}
