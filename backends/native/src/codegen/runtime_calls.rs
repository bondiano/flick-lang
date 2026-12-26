//! Lazy C99 runtime declarations and unboxed aggregate/closure/UTF-16 emitters.
//!
//! Each helper marks the exact `RuntimeUsage` slice it touches so pure scalar
//! modules emit zero runtime declarations and link zero C99 files.

use std::fmt::Write as _;

use crate::runtime_assets::RuntimeUsage;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::target::TargetProfile;
use super::types::LlvmType;

/// C99 `flick_tag_t` discriminants matching `runtime/include/flick_native.h`.
pub const TAG_CLOSURE: u16 = 3;
pub const TAG_ADT: u16 = 4;

/// Stateful helper tracking runtime slice usage while declaring C99 externs on demand.
pub struct RuntimeEmitter {
    pub profile: TargetProfile,
    pub usage: RuntimeUsage,
    next_drop_id: u32,
}

impl RuntimeEmitter {
    #[must_use]
    pub const fn new(profile: TargetProfile) -> Self {
        Self {
            profile,
            usage: RuntimeUsage::empty(),
            next_drop_id: 0,
        }
    }

    pub fn require_trap(&mut self, mw: &mut ModuleWriter) {
        mw.declare_extern("llvm.trap", "declare void @llvm.trap()");
    }

    pub fn require_rc(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_rc();
        mw.declare_extern(
            "flick_rc_alloc",
            "declare ptr @flick_rc_alloc(i32, i16, ptr)",
        );
        mw.declare_extern("flick_rc_retain", "declare ptr @flick_rc_retain(ptr)");
        mw.declare_extern("flick_rc_release", "declare void @flick_rc_release(ptr)");
        mw.declare_extern(
            "flick_rc_drop_reuse",
            "declare ptr @flick_rc_drop_reuse(ptr)",
        );
        mw.declare_extern(
            "flick_rc_reuse",
            "declare ptr @flick_rc_reuse(ptr, i32, i16, ptr)",
        );
    }

    pub fn require_utf16(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_utf16();
        mw.declare_extern(
            "flick_utf16_from_units",
            "declare ptr @flick_utf16_from_units(ptr, i32)",
        );
        mw.declare_extern("flick_utf16_len", "declare i32 @flick_utf16_len(ptr)");
        mw.declare_extern(
            "flick_utf16_concat",
            "declare ptr @flick_utf16_concat(ptr, ptr)",
        );
        mw.declare_extern("flick_utf16_eq", "declare i1 @flick_utf16_eq(ptr, ptr)");
        mw.declare_extern("flick_utf16_cmp", "declare i32 @flick_utf16_cmp(ptr, ptr)");
        mw.declare_extern(
            "flick_utf16_from_i64",
            "declare ptr @flick_utf16_from_i64(i64)",
        );
    }

    pub fn require_posix(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_posix();
        let sz = self.profile.usize_ir();
        mw.declare_extern(
            "flick_posix_write_stdout",
            &format!("declare i32 @flick_posix_write_stdout(ptr, {sz})"),
        );
        mw.declare_extern("flick_posix_exit", "declare void @flick_posix_exit(i32)");
    }

    /// Emits a Perceus RC UTF-16 string literal allocated from an interned global code-unit table.
    pub fn emit_utf16_literal(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        text: &str,
    ) -> LlvmVal {
        self.require_utf16(mw);
        let (global, len) = mw.intern_utf16(text);
        let out = fw.fresh_reg("str");
        fw.emit(&format!(
            "{out} = call ptr @flick_utf16_from_units(ptr {global}, i32 {len})"
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    /// Emits UTF-16 string concatenation.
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

    /// Emits UTF-16 string length (in UTF-16 code units).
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

    /// Emits UTF-16 string equality (`==` / `!=`).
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

    /// Emits an unboxed heap aggregate layout (`%flick_header`, `i32 ctor_tag`, fields...)
    /// allocated via `flick_rc_alloc` with a type-specialized drop callback for pointer fields.
    pub fn emit_heap_aggregate(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        tag_kind: u16,
        ctor_tag: u32,
        fields: &[LlvmVal],
    ) -> LlvmVal {
        self.require_rc(mw);
        let field_types: Vec<LlvmType> = fields.iter().map(|f| f.ty).collect();
        let (struct_ty, total_bytes) = self.aggregate_llvm_type(&field_types);
        let drop_fn = self.emit_drop_helper(mw, &struct_ty, &field_types);
        let obj = fw.fresh_reg("agg");
        fw.emit(&format!(
            "{obj} = call ptr @flick_rc_alloc(i32 {total_bytes}, i16 {tag_kind}, ptr {drop_fn})"
        ));
        let tag_ptr = fw.fresh_reg("tagp");
        fw.emit(&format!(
            "{tag_ptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 1"
        ));
        fw.emit(&format!("store i32 {ctor_tag}, ptr {tag_ptr}"));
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
        obj: &LlvmVal,
        field_types: &[LlvmType],
        field_index: usize,
    ) -> LlvmVal {
        let (struct_ty, _) = self.aggregate_llvm_type(field_types);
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

    /// Emits a small helper printing a UTF-16 string as UTF-8/ASCII plus newline via POSIX stdout.
    pub fn emit_posix_println_utf16(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        str_val: &LlvmVal,
    ) {
        self.require_utf16(mw);
        self.require_posix(mw);
        self.ensure_println_utf16_helper(mw);
        fw.emit(&format!(
            "call void @__flick_println_utf16(ptr {})",
            str_val.repr
        ));
    }

    fn aggregate_llvm_type(&self, field_types: &[LlvmType]) -> (String, u32) {
        let mut s = String::from("{ %flick_header, i32");
        let mut offset = self.profile.header_bytes() + 4;
        for &ft in field_types {
            let align = ft.slot_bytes(self.profile.pointer_bits).max(1);
            offset = (offset + align - 1) & !(align - 1);
            offset += align;
            s.push_str(", ");
            s.push_str(ft.ir_name());
        }
        s.push_str(" }");
        let max_align = if self.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        let total = (offset + max_align - 1) & !(max_align - 1);
        (s, total)
    }

    fn emit_drop_helper(
        &mut self,
        mw: &mut ModuleWriter,
        struct_ty: &str,
        field_types: &[LlvmType],
    ) -> String {
        if !field_types.iter().any(|t| t.is_ptr()) {
            return "null".into();
        }
        let id = self.next_drop_id;
        self.next_drop_id += 1;
        let name = format!("@__flick_drop_{id}");
        let mut body = format!("define internal void {name}(ptr %obj) {{\nentry:\n");
        for (idx, &ft) in field_types.iter().enumerate() {
            if ft.is_ptr() {
                let _ = writeln!(
                    body,
                    "  %p.{idx} = getelementptr inbounds {struct_ty}, ptr %obj, i32 0, i32 {}",
                    idx + 2
                );
                let _ = writeln!(body, "  %v.{idx} = load ptr, ptr %p.{idx}");
                let _ = writeln!(body, "  call void @flick_rc_release(ptr %v.{idx})");
            }
        }
        body.push_str("  ret void\n}");
        mw.push_function(&body);
        name
    }

    fn ensure_println_utf16_helper(&mut self, mw: &mut ModuleWriter) {
        if mw
            .source_map
            .iter()
            .any(|e| e.symbol == "__flick_println_utf16")
        {
            return;
        }
        // Record sentinel so helper is emitted at most once.
        mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: "__flick_println_utf16".into(),
            file: "<runtime>".into(),
            line: 0,
            column: 0,
        });
        let sz = self.profile.usize_ir();
        let (nl_sym, _) = mw.intern_utf8(b"\n");
        let hdr_bytes = self.profile.header_bytes();
        let units_off = hdr_bytes + 8;
        let helper = format!(
            "define internal void @__flick_println_utf16(ptr %s) {{\n\
entry:\n\
  %len = call i32 @flick_utf16_len(ptr %s)\n\
  %i.slot = alloca i32\n\
  %buf = alloca i8\n\
  store i32 0, ptr %i.slot\n\
  br label %loop\n\
loop:\n\
  %i = load i32, ptr %i.slot\n\
  %cond = icmp ult i32 %i, %len\n\
  br i1 %cond, label %body, label %done\n\
body:\n\
  %units.base = getelementptr inbounds i8, ptr %s, {sz} {units_off}\n\
  %u.ptr = getelementptr inbounds i16, ptr %units.base, i32 %i\n\
  %u = load i16, ptr %u.ptr\n\
  %b = trunc i16 %u to i8\n\
  store i8 %b, ptr %buf\n\
  call i32 @flick_posix_write_stdout(ptr %buf, {sz} 1)\n\
  %next = add i32 %i, 1\n\
  store i32 %next, ptr %i.slot\n\
  br label %loop\n\
done:\n\
  call i32 @flick_posix_write_stdout(ptr {nl_sym}, {sz} 1)\n\
  ret void\n\
}}"
        );
        mw.push_function(&helper);
    }
}
