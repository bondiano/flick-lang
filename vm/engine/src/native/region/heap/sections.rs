//! The sections of a region module that are the same for all or only name functions.

use std::collections::BTreeMap;

use wasm_encoder::{
    ConstExpr, EntityType, ExportKind, ExportSection, GlobalSection, GlobalType, ImportSection,
    MemoryType, ValType,
};

use super::super::body::SHARES_MEMORY;
use super::super::layout::{
    GL_BAILOUT_CODE, GL_CACHE_BASE, GL_FUEL, GL_HEAP_BASE, GL_NOTES, GL_UNWIND_LOOP, val_uninit,
};
use super::super::select::RegionPlan;
use super::types::{TY_FIELD_SLOT, TY_NUMBER, TY_NUMBER_OP, TY_TEXT};
use super::{
    IMP_CLOSURE_CODE, IMP_FIELD_SLOT, IMP_GROW, IMP_KEEP, IMP_LOG_FULL, IMP_METHOD, IMP_NUMBER,
    IMP_TEXT,
};

/// The heap commits its own pages, so the module may reach all of them.
pub(super) const HEAP_PAGES: u64 = 1 << 16;

pub(super) fn index(base: u32, at: usize) -> u32 {
    base + u32::try_from(at).expect("indices fit u32")
}

pub(super) const fn memory(maximum: Option<u64>) -> MemoryType {
    MemoryType {
        minimum: 0,
        maximum,
        memory64: false,
        shared: false,
        page_size_log2: None,
    }
}

pub(super) fn imports() -> ImportSection {
    debug_assert_eq!((IMP_FIELD_SLOT, IMP_CLOSURE_CODE), (0, 1));
    debug_assert_eq!((IMP_GROW, IMP_LOG_FULL), (2, 3));
    debug_assert_eq!((IMP_METHOD, IMP_TEXT, IMP_NUMBER, IMP_KEEP), (4, 5, 6, 7));
    let mut imports = ImportSection::new();
    for (name, ty) in [
        ("field_slot", TY_FIELD_SLOT),
        ("closure_code", TY_NUMBER),
        ("grow", TY_NUMBER),
        ("log_full", TY_NUMBER),
        ("method", TY_FIELD_SLOT),
        ("text", TY_TEXT),
        ("number", TY_NUMBER_OP),
        ("keep", TY_NUMBER_OP),
    ] {
        imports.import("flick_vm", name, EntityType::Function(ty));
    }
    if SHARES_MEMORY {
        imports.import("flick_vm", "memory", memory(None));
    }
    imports
}

pub(super) fn exports(
    plan: &RegionPlan,
    global_slot_by_idx: &BTreeMap<usize, u32>,
    entry_base: u32,
    reset: u32,
) -> ExportSection {
    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("__reset_state", ExportKind::Func, reset);
    exports.export("__bailout_code", ExportKind::Global, GL_BAILOUT_CODE);
    exports.export("__unwind_loop", ExportKind::Global, GL_UNWIND_LOOP);
    exports.export("__fuel", ExportKind::Global, GL_FUEL);
    exports.export("__notes", ExportKind::Global, GL_NOTES);
    if SHARES_MEMORY {
        exports.export("__heap_base", ExportKind::Global, GL_HEAP_BASE);
    }
    for (global, slot) in global_slot_by_idx {
        exports.export(&format!("__g_{global}"), ExportKind::Global, *slot);
    }
    for (at, entry) in plan.entries.iter().enumerate() {
        exports.export(
            &format!("entry_{}", entry.code),
            ExportKind::Func,
            index(entry_base, at),
        );
    }
    exports
}

/// The globals every region has, in the order of `layout`, then the globals of
/// the program and the caches.
pub(super) fn globals(program_globals: usize, end: u32) -> GlobalSection {
    let mut section = GlobalSection::new();
    let mut add = |val_type: ValType, value: &ConstExpr| {
        let ty = GlobalType {
            val_type,
            mutable: true,
            shared: false,
        };
        section.global(ty, value);
    };
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_EXECUTION
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_STATE
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_BAILOUT_CODE
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_FUEL
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_HOOK_FLAGS
    add(ValType::I32, &ConstExpr::i32_const(-1)); // GL_UNWIND_LOOP
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_UNWIND_HAS_VAL
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_UNWIND_VAL
    add(ValType::I32, &ConstExpr::i32_const(i32::MAX)); // GL_STACK_BUDGET
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_HEAP_BASE
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_ITEMS
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_HANDLER
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_TARGET
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_ARM
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_FIRST
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_LAST
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_ANSWER
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_ARGUMENT
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_CALL
    for _ in 0..program_globals {
        add(
            ValType::I64,
            &ConstExpr::i64_const(val_uninit().cast_signed()),
        );
    }
    let first_cache = GL_CACHE_BASE as usize + program_globals;
    for _ in first_cache..end as usize {
        // no shape and no code has this key
        add(ValType::I64, &ConstExpr::i64_const(-1));
    }
    section
}
