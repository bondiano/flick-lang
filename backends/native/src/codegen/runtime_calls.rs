//! Lazy C99 runtime declarations and heap aggregate/closure/UTF-16 emitters.
//!
//! Each helper marks the exact `RuntimeUsage` slice it touches so pure scalar
//! and unboxed-aggregate modules emit zero runtime declarations and link zero
//! C99 files.

use std::collections::BTreeMap;

use crate::runtime_assets::RuntimeUsage;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::target::TargetProfile;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

/// C99 `flick_tag_t` discriminants matching `runtime/include/flick_native.h`.
pub const TAG_BOX: u16 = 1;
pub const TAG_UTF16: u16 = 2;
pub const TAG_CLOSURE: u16 = 3;
pub const TAG_ADT: u16 = 4;
pub const TAG_BYTES: u16 = 9;
pub const TAG_ARRAY: u16 = 10;
pub const TAG_LIST: u16 = 11;
pub const TAG_OWNED_ARRAY: u16 = 12;

/// Stateful helper tracking runtime slice usage while declaring C99 externs on demand.
pub struct RuntimeEmitter {
    pub profile: TargetProfile,
    pub usage: RuntimeUsage,
    pub mt_rc: bool,
    next_drop_id: u32,
    drop_helpers: BTreeMap<String, String>,
}

impl RuntimeEmitter {
    #[must_use]
    pub fn new(profile: TargetProfile) -> Self {
        Self {
            profile,
            usage: RuntimeUsage::empty(),
            mt_rc: false,
            next_drop_id: 0,
            drop_helpers: BTreeMap::new(),
        }
    }

    pub fn require_trap(&mut self, mw: &mut ModuleWriter) {
        mw.declare_extern("llvm.trap", "declare void @llvm.trap()");
    }

    pub fn require_rc(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_rc();
        mw.declare_extern(
            "flick_rc_alloc",
            "declare noalias ptr @flick_rc_alloc(i32, i16, ptr) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_rc_retain",
            "declare ptr @flick_rc_retain(ptr) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_rc_release",
            "declare void @flick_rc_release(ptr) nounwind",
        );
        mw.declare_extern(
            "flick_rc_drop_reuse",
            "declare ptr @flick_rc_drop_reuse(ptr) nounwind",
        );
        mw.declare_extern(
            "flick_rc_reuse",
            "declare ptr @flick_rc_reuse(ptr, i32, i16, ptr) nounwind willreturn",
        );
        Self::ensure_rc_fast_helpers(mw, self.mt_rc);
    }

    pub fn require_par_stream(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_par_stream();
        for (sym, decl) in [
            (
                "flick_err_try_call",
                "declare i32 @flick_err_try_call(ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_err_throw",
                "declare void @flick_err_throw(i64, i32) noreturn",
            ),
            (
                "flick_par_exit_is_success",
                "declare i1 @flick_par_exit_is_success(ptr) nounwind willreturn",
            ),
            (
                "flick_par_exit_has_interrupts",
                "declare i1 @flick_par_exit_has_interrupts(ptr) nounwind willreturn",
            ),
            (
                "flick_par_scope_current",
                "declare ptr @flick_par_scope_current() nounwind",
            ),
            (
                "flick_par_scope_swap",
                "declare ptr @flick_par_scope_swap(ptr) nounwind",
            ),
            (
                "flick_par_scope_add_close",
                "declare void @flick_par_scope_add_close(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_scope_run",
                "declare void @flick_par_scope_run(ptr, ptr, ptr)",
            ),
            (
                "flick_par_stream_range",
                "declare noalias ptr @flick_par_stream_range(i32, i32) nounwind",
            ),
            (
                "flick_par_stream_filter",
                "declare noalias ptr @flick_par_stream_filter(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_stream_map_par",
                "declare noalias ptr @flick_par_stream_map_par(ptr, i32, i32, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_run_fold",
                "declare void @flick_par_stream_run_fold(ptr, ptr, ptr, ptr, ptr)",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }

    pub fn require_utf16(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_utf16();
        mw.declare_extern(
            "flick_utf16_from_units",
            "declare noalias ptr @flick_utf16_from_units(ptr nocapture readonly, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_len",
            "declare i32 @flick_utf16_len(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_concat",
            "declare noalias ptr @flick_utf16_concat(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_concat_owned",
            "declare ptr @flick_utf16_concat_owned(ptr, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_eq",
            "declare i1 @flick_utf16_eq(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_cmp",
            "declare i32 @flick_utf16_cmp(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_from_i64",
            "declare noalias ptr @flick_utf16_from_i64(i64) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_from_u64",
            "declare noalias ptr @flick_utf16_from_u64(i64) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_slice_i32",
            "declare noalias ptr @flick_utf16_slice_i32(ptr nocapture readonly, i32, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_unit_at",
            "declare zeroext i16 @flick_utf16_unit_at(ptr nocapture readonly, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_index_of",
            "declare i32 @flick_utf16_index_of(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_utf16_last_index_of",
            "declare i32 @flick_utf16_last_index_of(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
    }

    pub fn require_cps(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_effects();
        mw.declare_extern(
            "flick_cps_frame_alloc",
            "declare ptr @flick_cps_frame_alloc(ptr, i32, i32, ptr)",
        );
        mw.declare_extern(
            "flick_cps_frame_slot_ptr",
            "declare ptr @flick_cps_frame_slot_ptr(ptr, i32)",
        );
        mw.declare_extern(
            "flick_cps_frame_set_suspend",
            "declare void @flick_cps_frame_set_suspend(ptr, i64, i32, i64)",
        );
        mw.declare_extern(
            "flick_cps_frame_effect_id",
            "declare i64 @flick_cps_frame_effect_id(ptr)",
        );
        mw.declare_extern(
            "flick_cps_frame_op_id",
            "declare i32 @flick_cps_frame_op_id(ptr)",
        );
        mw.declare_extern(
            "flick_cps_frame_arg_bits",
            "declare i64 @flick_cps_frame_arg_bits(ptr)",
        );
        mw.declare_extern(
            "flick_cps_frame_push_parent",
            "declare ptr @flick_cps_frame_push_parent(ptr, ptr)",
        );
        mw.declare_extern(
            "flick_cps_frame_drive",
            "declare i32 @flick_cps_frame_drive(ptr, i64, ptr)",
        );
        mw.declare_extern(
            "flick_cps_frame_drop",
            "declare void @flick_cps_frame_drop(ptr)",
        );
    }

    pub fn require_posix(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_posix();
        let sz = self.profile.usize_ir();
        mw.declare_extern(
            "flick_posix_write_stdout",
            &format!("declare i32 @flick_posix_write_stdout(ptr, {sz}) nounwind"),
        );
        mw.declare_extern(
            "flick_posix_println_utf16",
            "declare i32 @flick_posix_println_utf16(ptr nocapture readonly) nounwind",
        );
        mw.declare_extern("flick_posix_exit", "declare void @flick_posix_exit(i32)");
    }

    /// Emits a static `FLICK_FLAG_STATIC` UTF-16 string literal global (zero malloc/free).
    pub fn emit_utf16_literal(
        &mut self,
        mw: &mut ModuleWriter,
        _fw: &mut FuncWriter,
        text: &str,
    ) -> LlvmVal {
        self.require_utf16(mw);
        let global = mw.intern_static_utf16(text, self.profile.header_bytes());
        LlvmVal::new(LlvmType::Ptr, global)
    }

    /// Emits UTF-16 string concatenation (borrows `lhs` and `rhs`, returns owned string).
    pub fn emit_utf16_concat(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
    ) -> LlvmVal {
        self.require_utf16(mw);
        let out = fw.fresh_reg("strcat");
        fw.emit(&format!(
            "{out} = call ptr @flick_utf16_concat(ptr {}, ptr {})",
            lhs.repr, rhs.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    /// Emits UTF-16 string concatenation consuming ownership of `lhs` (in-place
    /// geometric growth when `lhs` is uniquely owned) and borrowing `rhs`.
    pub fn emit_utf16_concat_owned(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
    ) -> LlvmVal {
        self.require_utf16(mw);
        let out = fw.fresh_reg("strcat");
        fw.emit(&format!(
            "{out} = call ptr @flick_utf16_concat_owned(ptr {}, ptr {})",
            lhs.repr, rhs.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    /// Emits UTF-16 string length (borrows `str_val`).
    pub fn emit_utf16_len(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        str_val: &LlvmVal,
    ) -> LlvmVal {
        self.require_utf16(mw);
        let out = fw.fresh_reg("strlen");
        fw.emit(&format!(
            "{out} = call i32 @flick_utf16_len(ptr {})",
            str_val.repr
        ));
        LlvmVal::new(LlvmType::I32, out)
    }

    /// Emits UTF-16 string equality (`==` / `!=`, borrows both inputs).
    pub fn emit_utf16_eq(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
        negate: bool,
    ) -> LlvmVal {
        self.require_utf16(mw);
        let eq = fw.fresh_reg("streq");
        fw.emit(&format!(
            "{eq} = call i1 @flick_utf16_eq(ptr {}, ptr {})",
            lhs.repr, rhs.repr
        ));
        if negate {
            let ne = fw.fresh_reg("strne");
            fw.emit(&format!("{ne} = xor i1 {eq}, true"));
            LlvmVal::new(LlvmType::I1, ne)
        } else {
            LlvmVal::new(LlvmType::I1, eq)
        }
    }

    /// Emits a Perceus heap aggregate layout (`%flick_header`, `i32 ctor_tag`, fields...)
    /// allocated via `flick_rc_alloc` with a type-specialized drop callback.
    pub fn emit_heap_aggregate(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        catalog: &UnboxedCatalog,
        tag_kind: u16,
        ctor_tag: u32,
        fields: &[LlvmVal],
    ) -> LlvmVal {
        self.emit_heap_aggregate_with_reuse(
            mw,
            fw,
            catalog,
            None,
            tag_kind,
            &ctor_tag.to_string(),
            fields,
        )
    }

    /// Emits a Perceus heap aggregate with a dynamic SSA `i32` tag operand.
    pub fn emit_heap_aggregate_dynamic_tag(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        catalog: &UnboxedCatalog,
        tag_kind: u16,
        ctor_tag_repr: &str,
        fields: &[LlvmVal],
    ) -> LlvmVal {
        self.emit_heap_aggregate_with_reuse(mw, fw, catalog, None, tag_kind, ctor_tag_repr, fields)
    }

    /// Emits a Perceus heap aggregate using `flick_rc_reuse` when `reuse_token` is
    /// provided, or `flick_rc_alloc` otherwise.
    #[expect(
        clippy::too_many_arguments,
        reason = "shared allocation/reuse emitter for ADTs, closures, and boxes"
    )]
    pub fn emit_heap_aggregate_with_reuse(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        catalog: &UnboxedCatalog,
        reuse_token: Option<&LlvmVal>,
        tag_kind: u16,
        ctor_tag_repr: &str,
        fields: &[LlvmVal],
    ) -> LlvmVal {
        self.require_rc(mw);
        let field_types: Vec<LlvmType> = fields.iter().map(|f| f.ty).collect();
        let (struct_ty, total_bytes) = self.aggregate_llvm_type(catalog, &field_types);
        let drop_fn = self.emit_drop_helper(mw, catalog, &struct_ty, &field_types);
        let obj = fw.fresh_reg("agg");
        if let Some(tok) = reuse_token {
            fw.emit(&format!(
                "{obj} = call ptr @flick_rc_reuse(ptr {}, i32 {total_bytes}, i16 {tag_kind}, ptr {drop_fn})",
                tok.repr
            ));
        } else {
            fw.emit(&format!(
                "{obj} = call ptr @flick_rc_alloc(i32 {total_bytes}, i16 {tag_kind}, ptr {drop_fn})"
            ));
        }
        let tag_ptr = fw.fresh_reg("tagp");
        fw.emit(&format!(
            "{tag_ptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 1"
        ));
        fw.emit(&format!("store i32 {ctor_tag_repr}, ptr {tag_ptr}"));
        for (idx, field) in fields.iter().enumerate() {
            let fptr = fw.fresh_reg("fldp");
            fw.emit(&format!(
                "{fptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 {}",
                idx + 2
            ));
            fw.emit(&format!(
                "store {} {}, ptr {fptr}",
                field.ty.ir_name(),
                field.repr
            ));
        }
        LlvmVal::new(LlvmType::Ptr, obj)
    }

    /// Loads the `i32` constructor discriminant tag from a heap aggregate.
    pub fn emit_load_ctor_tag(&self, fw: &mut FuncWriter, obj: &LlvmVal) -> LlvmVal {
        let base_ty = "{ %flick_header, i32 }";
        let ptr = fw.fresh_reg("ctagp");
        let tag = fw.fresh_reg("ctag");
        fw.emit(&format!(
            "{ptr} = getelementptr inbounds {base_ty}, ptr {}, i32 0, i32 1",
            obj.repr
        ));
        fw.emit(&format!("{tag} = load i32, ptr {ptr}"));
        LlvmVal::new(LlvmType::I32, tag)
    }

    /// Loads one field at `field_index` from a heap aggregate of known field types.
    pub fn emit_load_aggregate_field(
        &self,
        fw: &mut FuncWriter,
        catalog: &UnboxedCatalog,
        obj: &LlvmVal,
        field_types: &[LlvmType],
        field_index: usize,
    ) -> LlvmVal {
        let (struct_ty, _) = self.aggregate_llvm_type(catalog, field_types);
        let fty = field_types[field_index];
        let ptr = fw.fresh_reg("afldp");
        let val = fw.fresh_reg("afld");
        fw.emit(&format!(
            "{ptr} = getelementptr inbounds {struct_ty}, ptr {}, i32 0, i32 {}",
            obj.repr,
            field_index + 2
        ));
        fw.emit(&format!("{val} = load {}, ptr {ptr}", fty.ir_name()));
        LlvmVal::new(fty, val)
    }

    /// Emits `flick_posix_write_stdout` for a static UTF-8 message slice (native POSIX only).
    pub fn emit_posix_write_bytes(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        bytes: &[u8],
    ) {
        self.require_posix(mw);
        let (global, len) = mw.intern_utf8(bytes);
        let sz = self.profile.usize_ir();
        fw.emit(&format!(
            "call i32 @flick_posix_write_stdout(ptr {global}, {sz} {len})"
        ));
    }

    /// Emits a buffered UTF-16 -> UTF-8 stdout line write via the POSIX host slice.
    pub fn emit_posix_println_utf16(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        str_val: &LlvmVal,
    ) {
        self.require_utf16(mw);
        self.require_posix(mw);
        fw.emit(&format!(
            "call i32 @flick_posix_println_utf16(ptr {})",
            str_val.repr
        ));
    }

    /// Computes the LLVM struct syntax and aligned total byte size for a heap aggregate.
    #[must_use]
    pub fn aggregate_llvm_type(
        &self,
        catalog: &UnboxedCatalog,
        field_types: &[LlvmType],
    ) -> (String, u32) {
        let mut s = String::from("{ %flick_header, i32");
        let mut offset = self.profile.header_bytes() + 4;
        let mut max_align = if self.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        for &ft in field_types {
            let align = catalog.align_of(ft).max(1);
            max_align = max_align.max(align);
            offset = (offset + align - 1) & !(align - 1);
            offset = offset.saturating_add(catalog.byte_size(ft));
            s.push_str(", ");
            s.push_str(&ft.ir_name());
        }
        s.push_str(" }");
        let total = (offset + max_align - 1) & !(max_align - 1);
        (s, total)
    }

    pub(super) fn emit_drop_helper(
        &mut self,
        mw: &mut ModuleWriter,
        catalog: &UnboxedCatalog,
        struct_ty: &str,
        field_types: &[LlvmType],
    ) -> String {
        self.emit_drop_helper_from(mw, catalog, struct_ty, field_types, 0)
    }

    pub(super) fn emit_drop_helper_from(
        &mut self,
        mw: &mut ModuleWriter,
        catalog: &UnboxedCatalog,
        struct_ty: &str,
        field_types: &[LlvmType],
        start_index: usize,
    ) -> String {
        if !field_types
            .iter()
            .skip(start_index)
            .any(|&t| catalog.is_managed(t))
        {
            return "null".into();
        }
        let cache_key = format!("{start_index}:{struct_ty}");
        if let Some(existing) = self.drop_helpers.get(&cache_key) {
            return existing.clone();
        }
        let id = self.next_drop_id;
        self.next_drop_id += 1;
        let name = format!("@__flick_drop_{id}");
        self.drop_helpers.insert(cache_key, name.clone());

        let mut drop_fw = FuncWriter::new();
        drop_fw.start_block("entry");
        for (idx, &ft) in field_types.iter().enumerate().skip(start_index) {
            if catalog.is_managed(ft) {
                let p = drop_fw.fresh_reg("dp");
                let v = drop_fw.fresh_reg("dv");
                drop_fw.emit(&format!(
                    "{p} = getelementptr inbounds {struct_ty}, ptr %obj, i32 0, i32 {}",
                    idx + 2
                ));
                drop_fw.emit(&format!("{v} = load {}, ptr {p}", ft.ir_name()));
                let val = LlvmVal::new(ft, v);
                emit_release_val(catalog, mw, self, &mut drop_fw, &val);
            }
        }
        drop_fw.emit_term("ret void");
        let body = format!(
            "define internal void {name}(ptr %obj) {{\n{}}}",
            drop_fw.buf
        );
        mw.push_function(&body);
        name
    }
}
