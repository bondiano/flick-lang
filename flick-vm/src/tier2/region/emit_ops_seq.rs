//! Inline linear-memory list iterator (`SeqOpen` / `SeqNext`) Wasm codegen for Tier-2 regions.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use flick_core::ir::memory::ValueRep;
use wasm_encoder::{BlockType, Instruction};

use super::arena::{FN_ARENA_ALLOC, mem0};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::emit_expect_tag_ptr_kind;
use super::emit_ops_data::emit_construct_by_tag_id;
use super::layout::{
    BAILOUT_GUARD, OBJ_KIND_MASK, OBJ_LIST_ITER, OBJ_LIST_SLICE, OBJ_TAGGED, TAG_MASK, TAG_PTR,
    TAG_SHIFT,
};

pub(crate) fn emit_seq_open(em: &mut FnEmitter<'_, '_>, dst: usize, source: usize) {
    let list_tid = i32::try_from(em.ctx.tables.intern_tag("$list")).expect("list tag");
    let s = em.slot(source);
    em.f.instruction(&Instruction::LocalGet(s));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::I32Const(list_tid));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_LIST_SLICE as i32));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.pop_end();

    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(OBJ_LIST_ITER as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Store(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));

    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Or);
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}

pub(crate) fn emit_seq_next(em: &mut FnEmitter<'_, '_>, dst: usize, iterator: usize) {
    emit_fuel_tick(&mut em.f);
    let s = em.slot(iterator);
    em.f.instruction(&Instruction::LocalGet(s));
    emit_expect_tag_ptr_kind(em, OBJ_LIST_ITER);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::I32LtU);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(3));
    em.f.instruction(&Instruction::I32Shl);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    let some_tid = em.ctx.tables.intern_tag("Prelude.Option.Some");
    emit_construct_by_tag_id(em, dst, some_tid, false, &[dst], &[], ValueRep::Cell);
    em.push_else();
    let none_tid = em.ctx.tables.intern_tag("Prelude.Option.None");
    emit_construct_by_tag_id(em, dst, none_tid, false, &[], &[], ValueRep::Cell);
    em.pop_end();
}
