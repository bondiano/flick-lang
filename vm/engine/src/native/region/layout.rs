//! What every region module has: the globals its code keeps its state in, the
//! codes it answers with, and the parts of the heap layout its emitters name.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::MemArg;

/// The value layout is that of the heap.
pub(crate) use flick_vm_core::flat::layout::{
    self as flat_layout, TAG_BOOL, TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_SHIFT,
    TAG_SMALL_NUM, TAG_STATIC_CLOSURE, TAG_UNIT, UNKNOWN_TABLE_IDX, val_bool, val_initializing,
    val_int, val_small_num, val_uninit, val_unit,
};

pub(crate) const SMALL_INT8: u32 = flat_layout::SMALL_INT8 as u32;
pub(crate) const SMALL_INT16: u32 = flat_layout::SMALL_INT16 as u32;
pub(crate) const SMALL_UINT8: u32 = flat_layout::SMALL_UINT8 as u32;
pub(crate) const SMALL_UINT16: u32 = flat_layout::SMALL_UINT16 as u32;
pub(crate) const SMALL_UINT32: u32 = flat_layout::SMALL_UINT32 as u32;
pub(crate) const SMALL_FLOAT32: u32 = flat_layout::SMALL_FLOAT32 as u32;

pub(crate) const OBJ_I64: u32 = flat_layout::OBJ_I64 as u32;
pub(crate) const OBJ_U64: u32 = flat_layout::OBJ_U64 as u32;
pub(crate) const OBJ_BOXED_F64: u32 = flat_layout::OBJ_BOXED_F64 as u32;
pub(crate) const OBJ_KIND_MASK: u32 = 0xFF;

pub(crate) const BAILOUT_GUARD: i32 = 1;
/// The call raised the error it returned.
pub(crate) const BAILOUT_RAISE: i32 = 2;
/// Each function kept its slots, and the interpreter goes on from there.
pub(crate) const BAILOUT_LEAVE: i32 = 3;
/// Each function up to a handler keeps what it still needs for the continuation.
pub(crate) const BAILOUT_SUSPEND: i32 = 4;

pub(crate) const HOOK_FORCE_TRAP: i32 = 1 << 0;
pub(crate) const HOOK_FORCE_GUARD: i32 = 1 << 1;

/// The execution that closures have to belong to.
pub(crate) const GL_EXECUTION: u32 = 0;
/// The address of the block native code keeps its state in.
pub(crate) const GL_STATE: u32 = 1;
pub(crate) const GL_BAILOUT_CODE: u32 = 2;
pub(crate) const GL_FUEL: u32 = 3;
/// What a test forces at the entry. After that, the `NOTE_` bits.
pub(crate) const GL_HOOK_FLAGS: u32 = 4;
pub(crate) const GL_NOTES: u32 = GL_HOOK_FLAGS;
/// The code evaluated a VM global itself, or needs one that it was not given. That
/// says so by being `val_initializing`.
pub(crate) const NOTE_EVALUATED: i32 = 1 << 0;
/// A variable may have no value, as an error came between giving it away and the
/// next write.
pub(crate) const NOTE_TAKEN: i32 = 1 << 1;
pub(crate) const GL_UNWIND_LOOP: u32 = 5;
pub(crate) const GL_UNWIND_HAS_VAL: u32 = 6;
pub(crate) const GL_UNWIND_VAL: u32 = 7;
pub(crate) const GL_STACK_BUDGET: u32 = 8;
/// Where the heap starts in a memory that has more than the heap.
pub(crate) const GL_HEAP_BASE: u32 = 9;
/// The list that the running generator makes.
pub(crate) const GL_ITEMS: u32 = 10;
/// The address of the innermost handler that native code installed, or 0.
pub(crate) const GL_HANDLER: u32 = 11;
/// The addresses of the handler and of the arm that `heap::resume::find` found.
pub(crate) const GL_TARGET: u32 = 12;
pub(crate) const GL_ARM: u32 = 13;
/// The addresses of the first and the last part of the continuation so far.
pub(crate) const GL_FIRST: u32 = 14;
pub(crate) const GL_LAST: u32 = 15;
/// What runs in the place of the handler, and what it gets instead of a continuation.
pub(crate) const GL_ANSWER: u32 = 16;
pub(crate) const GL_ARGUMENT: u32 = 17;
/// The number of the running call in the upper half.
pub(crate) const GL_CALL: u32 = 18;
/// The globals of the program, then the caches.
pub(crate) const GL_CACHE_BASE: u32 = 19;

pub(crate) const fn mem0(offset: u64, align: u32) -> MemArg {
    MemArg {
        offset,
        align,
        memory_index: 0,
    }
}
