//! C99 `flick_seq_*` extern declarations and core LLVM trampoline emitters
//! for lazy multi-shot `Seq` operations.

use flick_ir::{IrType, TypeRef};

use super::closure_curry::emit_curried_closure_call_in_fw;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::kernel_effect_tramp::coerce_in_fw;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::RuntimeEmitter;
use super::types::{AggId, LlvmType};
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};

/// Emits (once per module) drop and retain callbacks for inline managed-aggregate arrays.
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
            "define internal void @{drop_name}(ptr %elem) nounwind {{\n{fw}}}"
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
            "define internal void @{ret_name}(ptr %elem) nounwind {{\n{fw}}}"
        ));
    }
    (drop_name, ret_name)
}

/// Emits (once per module) `@__flick_ebox_<id>(ptr %elem) -> ptr` for inline agg arrays.
pub(super) fn ensure_agg_elem_box(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    agg_id: AggId,
) -> String {
    let box_name = format!("__flick_ebox_{}", agg_id.0);
    if mw.emitted_helpers.insert(box_name.clone()) {
        let ty = LlvmType::Agg(agg_id);
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let val = fw.fresh_reg("eb.v");
        fw.emit(&format!("{val} = load {}, ptr %elem", ty.ir_name()));
        let lv = LlvmVal::new(ty, val);
        if catalog.is_managed(ty) {
            emit_retain_val(catalog, mw, rt, &mut fw, &lv);
        }
        let boxed = emit_box_value(catalog, mw, rt, &mut fw, &lv);
        fw.emit_term(&format!("ret ptr {}", boxed.repr));
        mw.push_function(&format!(
            "define internal ptr @{box_name}(ptr %elem) nounwind {{\n{fw}}}"
        ));
    }
    box_name
}

/// Emits (once per module) `@__flick_seq_uw_<id>(i64 %val, ptr %dst)` unboxing a
/// heap-boxed `Agg` pointer into an inline array slot (consuming the box).
pub(super) fn ensure_agg_elem_unbox_write(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    agg_id: AggId,
) -> String {
    let name = format!("__flick_seq_uw_{}", agg_id.0);
    if mw.emitted_helpers.insert(name.clone()) {
        let ty = LlvmType::Agg(agg_id);
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let p = fw.fresh_reg("uw.p");
        fw.emit(&format!("{p} = inttoptr i64 %val to ptr"));
        let pv = LlvmVal::new(LlvmType::Ptr, p);
        let unb = emit_unbox_value(catalog, mw, rt, &mut fw, &pv, ty, true);
        fw.emit(&format!("store {} {}, ptr %dst", ty.ir_name(), unb.repr));
        fw.emit_term("ret void");
        mw.push_function(&format!(
            "define internal void @{name}(i64 %val, ptr %dst) nounwind {{\n{fw}}}"
        ));
    }
    name
}

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "declares C99 flick_seq_* runtime externs"
    )]
    pub(super) fn require_seq_decls(&mut self) {
        self.rt.require_array(self.mw);
        self.rt.usage.mark_seq();
        for (sym, decl) in [
            (
                "flick_seq_range",
                "declare noalias ptr @flick_seq_range(i32, i32, i32, i32, i32) nounwind",
            ),
            (
                "flick_seq_repeat",
                "declare noalias ptr @flick_seq_repeat(i64, i32) nounwind",
            ),
            (
                "flick_seq_cycle",
                "declare noalias ptr @flick_seq_cycle(ptr) nounwind",
            ),
            (
                "flick_seq_iterate",
                "declare noalias ptr @flick_seq_iterate(i64, i32, ptr, ptr) nounwind",
            ),
            (
                "flick_seq_unfold",
                "declare noalias ptr @flick_seq_unfold(i64, i32, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_seq_append",
                "declare noalias ptr @flick_seq_append(ptr, ptr) nounwind",
            ),
            (
                "flick_seq_map",
                "declare noalias ptr @flick_seq_map(ptr, ptr, ptr, i32, i32) nounwind",
            ),
            (
                "flick_seq_filter",
                "declare noalias ptr @flick_seq_filter(ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_seq_filter_map",
                "declare noalias ptr @flick_seq_filter_map(ptr, ptr, ptr, i32, i32) nounwind",
            ),
            (
                "flick_seq_flat_map",
                "declare noalias ptr @flick_seq_flat_map(ptr, ptr, ptr, i32, i32) nounwind",
            ),
            (
                "flick_seq_take",
                "declare noalias ptr @flick_seq_take(ptr, i32) nounwind",
            ),
            (
                "flick_seq_take_while",
                "declare noalias ptr @flick_seq_take_while(ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_seq_drop",
                "declare noalias ptr @flick_seq_drop(ptr, i32) nounwind",
            ),
            (
                "flick_seq_drop_while",
                "declare noalias ptr @flick_seq_drop_while(ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_seq_zip_with",
                "declare noalias ptr @flick_seq_zip_with(ptr, ptr, ptr, ptr, i32, i32, i32) nounwind",
            ),
            (
                "flick_seq_map2",
                "declare noalias ptr @flick_seq_map2(ptr, ptr, ptr, ptr, i32, i32, i32) nounwind",
            ),
            (
                "flick_seq_enumerate",
                "declare noalias ptr @flick_seq_enumerate(ptr, ptr, i32, i32) nounwind",
            ),
            (
                "flick_seq_scan",
                "declare noalias ptr @flick_seq_scan(ptr, i64, i32, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_seq_chunks",
                "declare noalias ptr @flick_seq_chunks(ptr, i32, i32, i32, ptr, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_seq_windows",
                "declare noalias ptr @flick_seq_windows(ptr, i32, i32, i32, ptr, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_seq_generate",
                "declare noalias ptr @flick_seq_generate(ptr, ptr, i32, i32) nounwind",
            ),
            (
                "flick_seq_to_list",
                "declare noalias ptr @flick_seq_to_list(ptr, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_seq_fold",
                "declare i64 @flick_seq_fold(ptr, i64, i32, ptr, ptr, i32)",
            ),
            (
                "flick_seq_each",
                "declare void @flick_seq_each(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_seq_any",
                "declare i32 @flick_seq_any(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_seq_all",
                "declare i32 @flick_seq_all(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_seq_find",
                "declare i32 @flick_seq_find(ptr, ptr, ptr, i32, ptr)",
            ),
            (
                "flick_seq_first",
                "declare i32 @flick_seq_first(ptr, i32, ptr)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    /// Returns `(drop_ir, ret_ir, box_ir, unbox_write_ir)` pointer operands for
    /// `flick_seq_to_list`, `flick_seq_chunks`, and `flick_seq_windows`.
    pub(super) fn seq_array_hooks(
        &mut self,
        elem_ty: LlvmType,
        elem_kind: u32,
    ) -> (String, String, String, String) {
        if let LlvmType::Agg(agg_id) = elem_ty {
            let (drop_ir, ret_ir) = if elem_kind == 2 {
                let (d, r) = ensure_agg_elem_helpers(self.catalog, self.mw, self.rt, agg_id);
                (format!("@{d}"), format!("@{r}"))
            } else {
                ("null".into(), "null".into())
            };
            let box_fn = ensure_agg_elem_box(self.catalog, self.mw, self.rt, agg_id);
            let uw_fn = ensure_agg_elem_unbox_write(self.catalog, self.mw, self.rt, agg_id);
            (drop_ir, ret_ir, format!("@{box_fn}"), format!("@{uw_fn}"))
        } else {
            ("null".into(), "null".into(), "null".into(), "null".into())
        }
    }

    pub(super) fn emit_seq_u1_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_p: LlvmType,
        cb_r: LlvmType,
        out_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("seq_u1", "<seq:u1>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, false);
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a_raw, cb_p);
        let res_raw = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            cb_r,
        );
        let res = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, res_raw, out_ty);
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &res);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %a) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_seq_pred_tramp(&mut self, in_ty: LlvmType, cb_p: LlvmType) -> String {
        let name = self.fresh_tramp_name("seq_pred", "<seq:pred>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, false);
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a_raw, cb_p);
        let b_raw = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            LlvmType::I1,
        );
        let b = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b_raw, LlvmType::I1);
        let z = fw.fresh_reg("sp.z");
        fw.emit(&format!("{z} = zext i1 {} to i32", b.repr));
        fw.emit_term(&format!("ret i32 {z}"));
        self.mw.push_function(&format!(
            "define internal i32 @{name}(ptr %cl, i64 %a) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_seq_flat_tramp(&mut self, in_ty: LlvmType, cb_p: LlvmType) -> String {
        let name = self.fresh_tramp_name("seq_flat", "<seq:flat>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, false);
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a_raw, cb_p);
        let out = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            LlvmType::Ptr,
        );
        fw.emit_term(&format!("ret ptr {}", out.repr));
        self.mw.push_function(&format!(
            "define internal ptr @{name}(ptr %cl, i64 %a) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_seq_u2_tramp(
        &mut self,
        a_ty: LlvmType,
        b_ty: LlvmType,
        cb_p0: LlvmType,
        cb_p1: LlvmType,
        cb_r: LlvmType,
        out_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("seq_u2", "<seq:u2>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", a_ty, false);
        let b_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%b", b_ty, false);
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a_raw, cb_p0);
        let b = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, b_raw, cb_p1);
        let res_raw = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a, b],
            cb_r,
        );
        let res = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, res_raw, out_ty);
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &res);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %a, i64 %b) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_seq_each_tramp(&mut self, in_ty: LlvmType, cb_p: LlvmType) -> String {
        let name = self.fresh_tramp_name("seq_each", "<seq:each>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a_raw = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%a", in_ty, false);
        let a = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, a_raw, cb_p);
        let r = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, "%cl"),
            &[a],
            LlvmType::I32,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &r);
        fw.emit_term("ret i32 1");
        self.mw.push_function(&format!(
            "define internal i32 @{name}(ptr %cl, i64 %a) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn seq_elem_tag(ty: LlvmType) -> u32 {
        match ty {
            LlvmType::Ptr | LlvmType::Agg(_) => 1,
            LlvmType::I64 | LlvmType::F64 => 8,
            _ => 0,
        }
    }

    pub(super) fn seq_want_ptr(ty: LlvmType) -> u32 {
        u32::from(matches!(ty, LlvmType::Ptr | LlvmType::Agg(_)))
    }

    pub(super) fn seq_item_llvm_ty(&mut self, ty: Option<&TypeRef>) -> LlvmType {
        collection_item_type(ty).map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        })
    }

    pub(super) fn is_seq_type(ty: Option<&TypeRef>) -> bool {
        matches!(
            ty.map(|t| &**t),
            Some(IrType::Named { name, .. }) if name == "Seq"
        )
    }
}
