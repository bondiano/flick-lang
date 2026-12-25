//! 64 MiB linear-memory bump arena, watermark compaction, and survivor promotion
//! Wasm helpers for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Function, Instruction, MemArg, ValType};

use super::layout::{ARENA_MAX_PAGES, BAILOUT_ARENA_LIMIT, HOOK_FORCE_ARENA_LIMIT};

pub(crate) const GL_ARENA_PTR: u32 = 0;
/// A module over the heap has no arena; there it is the execution that closures
/// have to belong to.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) const GL_EXECUTION: u32 = GL_ARENA_PTR;
pub(crate) const GL_ARENA_END: u32 = 1;
pub(crate) const GL_BAILOUT_CODE: u32 = 2;
pub(crate) const GL_FUEL: u32 = 3;
pub(crate) const GL_HOOK_FLAGS: u32 = 4;
pub(crate) const GL_UNWIND_LOOP: u32 = 5;
pub(crate) const GL_UNWIND_HAS_VAL: u32 = 6;
pub(crate) const GL_UNWIND_VAL: u32 = 7;
pub(crate) const GL_STACK_BUDGET: u32 = 8;
pub(crate) const GL_CACHE_BASE: u32 = 9;

pub(crate) const FN_ARENA_ALLOC: u32 = 4;
pub(crate) const FN_PROMOTE_VAL: u32 = 5;
pub(crate) const FN_COMPACT_ARRAY: u32 = 6;
pub(crate) const FN_BASE: u32 = 7;

pub(crate) fn mem0(offset: u64, align: u32) -> MemArg {
    MemArg {
        offset,
        align,
        memory_index: 0,
    }
}

/// Emits `$arena_alloc(size: i32) -> i32`: rounds `size` up to 8 bytes and bumps
/// `$arena_ptr`, growing memory up to `ARENA_MAX_PAGES` (64 MiB) or setting
/// `$bailout_code = BAILOUT_ARENA_LIMIT` and returning `0`.
pub(crate) fn build_arena_alloc() -> Function {
    // param 0: size
    // locals: 1: aligned, 2: ptr, 3: next, 4: needed_bytes, 5: needed_pages, 6: cur_pages
    let mut f = Function::new([(6, ValType::I32)]);

    // If hook forces ArenaLimit, bail immediately.
    f.instruction(&Instruction::GlobalGet(GL_HOOK_FLAGS));
    f.instruction(&Instruction::I32Const(HOOK_FORCE_ARENA_LIMIT));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_ARENA_LIMIT));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    // Bail on negative or huge size (>= 64 MiB).
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::I32LeS);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(8));
    f.instruction(&Instruction::LocalSet(1));
    f.instruction(&Instruction::Else);
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I32Const(
        (ARENA_MAX_PAGES * 65_536) as i32 - 8,
    ));
    f.instruction(&Instruction::I32GtU);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_ARENA_LIMIT));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I32Const(7));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::I32Const(-8));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::LocalSet(1));
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    f.instruction(&Instruction::LocalTee(2));
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(3));

    // Check overflow or next > arena_end.
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::I32LtU);
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::GlobalGet(GL_ARENA_END));
    f.instruction(&Instruction::I32GtU);
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::If(BlockType::Empty));

    // Slow path: check max 64 MiB (1024 pages).
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::I32LtU);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_ARENA_LIMIT));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    // Compute needed_pages = ((next - arena_end) + 65535) >> 16
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::GlobalGet(GL_ARENA_END));
    f.instruction(&Instruction::I32Sub);
    f.instruction(&Instruction::I32Const(65_535));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::I32Const(16));
    f.instruction(&Instruction::I32ShrU);
    f.instruction(&Instruction::LocalSet(5));

    f.instruction(&Instruction::MemorySize(0));
    f.instruction(&Instruction::LocalTee(6));
    f.instruction(&Instruction::LocalGet(5));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::I32Const(ARENA_MAX_PAGES as i32));
    f.instruction(&Instruction::I32GtU);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_ARENA_LIMIT));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::LocalGet(5));
    f.instruction(&Instruction::MemoryGrow(0));
    f.instruction(&Instruction::I32Const(-1));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_ARENA_LIMIT));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::MemorySize(0));
    f.instruction(&Instruction::I32Const(16));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::GlobalSet(GL_ARENA_END));
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::GlobalSet(GL_ARENA_PTR));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::End);
    f
}
