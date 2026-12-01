//! Scratch-array compaction Wasm helper (`$compact_array`) for Tier-2 regions.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use wasm_encoder::{BlockType, Function, Instruction, ValType};

use super::arena::{FN_PROMOTE_VAL, GL_ARENA_PTR, GL_BAILOUT_CODE, GL_CACHE_BASE, mem0};
use super::layout::{OBJ_KIND_MASK, OBJ_VAR_CELL, SCRATCH_ARGS_ADDR, TAG_PTR};

const L_MARK: u32 = 0;
const L_TEMP_START: u32 = 1;
const L_COUNT: u32 = 2;
const L_VAR_COUNT: u32 = 3;
const L_I: u32 = 4;
const L_SLOT_ADDR: u32 = 5;
const L_PTR: u32 = 6;
const L_COPIED_LEN: u32 = 7;
const L_J: u32 = 8;
const L_DUP: u32 = 9;
const L_VAL: u32 = 10;

/// Emits `$compact_array(mark: i32, temp_start: i32, count: i32, var_count: i32)`:
/// Promotes pre-mark `OBJ_VAR_CELL` contents (`SCRATCH_ARGS_ADDR[0..var_count]`),
/// promotes all `SCRATCH_ARGS_ADDR[0..count]` `Val64` slots, and promotes
/// `GL_CACHE_BASE + 0..user_global_count` cached lazy globals before copying
/// `[temp_start, $arena_ptr)` down to `mark` and resetting `$arena_ptr`.
pub(crate) fn build_compact_array(user_global_count: usize) -> Function {
    let mut f = Function::new([(6, ValType::I32), (1, ValType::I64)]);

    emit_promote_var_cells(&mut f);
    emit_bailout_return(&mut f);
    emit_promote_scratch_slots(&mut f);
    emit_bailout_return(&mut f);
    emit_promote_cached_globals(&mut f, user_global_count);
    emit_bailout_return(&mut f);

    // copied_len = $arena_ptr - temp_start
    f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    f.instruction(&Instruction::LocalGet(L_TEMP_START));
    f.instruction(&Instruction::I32Sub);
    f.instruction(&Instruction::LocalTee(L_COPIED_LEN));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::I32GtS);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_MARK));
    f.instruction(&Instruction::LocalGet(L_TEMP_START));
    f.instruction(&Instruction::LocalGet(L_COPIED_LEN));
    f.instruction(&Instruction::MemoryCopy {
        src_mem: 0,
        dst_mem: 0,
    });
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::LocalGet(L_MARK));
    f.instruction(&Instruction::LocalGet(L_COPIED_LEN));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::GlobalSet(GL_ARENA_PTR));
    f.instruction(&Instruction::End);
    f
}

fn emit_bailout_return(f: &mut Function) {
    f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);
}

fn emit_promote_var_cells(f: &mut Function) {
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(L_I));
    f.instruction(&Instruction::Block(BlockType::Empty));
    f.instruction(&Instruction::Loop(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::LocalGet(L_VAR_COUNT));
    f.instruction(&Instruction::I32GeU);
    f.instruction(&Instruction::BrIf(1));

    f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR));
    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::I32Const(3));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::I64Load(mem0(0, 3)));
    f.instruction(&Instruction::LocalTee(L_VAL));

    f.instruction(&Instruction::LocalGet(L_VAL));
    f.instruction(&Instruction::I64Const(46));
    f.instruction(&Instruction::I64ShrU);
    f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    f.instruction(&Instruction::I64Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_VAL));
    f.instruction(&Instruction::I32WrapI64);
    f.instruction(&Instruction::LocalTee(L_PTR));
    f.instruction(&Instruction::LocalGet(L_MARK));
    f.instruction(&Instruction::I32LtU);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_PTR));
    f.instruction(&Instruction::I32Load(mem0(0, 2)));
    f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::I32Const(OBJ_VAR_CELL as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));

    emit_dedup_and_promote_var_slot(f);

    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(L_I));
    f.instruction(&Instruction::Br(0));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);
}

fn emit_dedup_and_promote_var_slot(f: &mut Function) {
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(L_DUP));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(L_J));
    f.instruction(&Instruction::Block(BlockType::Empty));
    f.instruction(&Instruction::Loop(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_J));
    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::I32GeU);
    f.instruction(&Instruction::BrIf(1));
    f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR));
    f.instruction(&Instruction::LocalGet(L_J));
    f.instruction(&Instruction::I32Const(3));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::I64Load(mem0(0, 3)));
    f.instruction(&Instruction::LocalGet(L_VAL));
    f.instruction(&Instruction::I64Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::LocalSet(L_DUP));
    f.instruction(&Instruction::Br(2));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::LocalGet(L_J));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(L_J));
    f.instruction(&Instruction::Br(0));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::LocalGet(L_DUP));
    f.instruction(&Instruction::I32Eqz);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_PTR));
    f.instruction(&Instruction::LocalGet(L_PTR));
    f.instruction(&Instruction::I64Load(mem0(8, 3)));
    f.instruction(&Instruction::LocalGet(L_MARK));
    f.instruction(&Instruction::LocalGet(L_TEMP_START));
    f.instruction(&Instruction::Call(FN_PROMOTE_VAL));
    f.instruction(&Instruction::I64Store(mem0(8, 3)));
    f.instruction(&Instruction::End);
}

fn emit_promote_scratch_slots(f: &mut Function) {
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(L_I));
    f.instruction(&Instruction::Block(BlockType::Empty));
    f.instruction(&Instruction::Loop(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::LocalGet(L_COUNT));
    f.instruction(&Instruction::I32GeU);
    f.instruction(&Instruction::BrIf(1));

    f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR));
    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::I32Const(3));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalTee(L_SLOT_ADDR));
    f.instruction(&Instruction::LocalGet(L_SLOT_ADDR));
    f.instruction(&Instruction::I64Load(mem0(0, 3)));
    f.instruction(&Instruction::LocalGet(L_MARK));
    f.instruction(&Instruction::LocalGet(L_TEMP_START));
    f.instruction(&Instruction::Call(FN_PROMOTE_VAL));
    f.instruction(&Instruction::I64Store(mem0(0, 3)));

    f.instruction(&Instruction::LocalGet(L_I));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(L_I));
    f.instruction(&Instruction::Br(0));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);
}

fn emit_promote_cached_globals(f: &mut Function, user_global_count: usize) {
    let global_count = u32::try_from(user_global_count).expect("global count fits u32");
    for idx in 0..global_count {
        let gl = GL_CACHE_BASE + idx;
        f.instruction(&Instruction::GlobalGet(gl));
        f.instruction(&Instruction::LocalGet(L_MARK));
        f.instruction(&Instruction::LocalGet(L_TEMP_START));
        f.instruction(&Instruction::Call(FN_PROMOTE_VAL));
        f.instruction(&Instruction::GlobalSet(gl));
    }
}
