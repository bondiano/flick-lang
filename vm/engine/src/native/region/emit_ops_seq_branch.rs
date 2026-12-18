//! Inline linear-memory `SeqNextBranch` Wasm codegen for native pure regions (`#2112`).

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Instruction};

use super::arena::mem0;
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::emit_expect_tag_ptr_kind;
use super::layout::OBJ_LIST_ITER;

/// Emits a fused list-iterator advance and branch (`SeqNextBranch`):
/// checks fuel and guards `OBJ_LIST_ITER` strictly before advancing the cursor,
/// then advances once in place, optionally writes the element to `dst`, and
/// jumps straight to `some_pc` or `none_pc` with zero arena allocations.
pub(crate) fn emit_seq_next_branch(
    em: &mut FnEmitter<'_, '_>,
    dst: Option<usize>,
    iterator: usize,
    some_pc: usize,
    none_pc: usize,
) {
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
    if let Some(d) = dst {
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::I32Const(3));
        em.f.instruction(&Instruction::I32Shl);
        em.f.instruction(&Instruction::I32Add);
        em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
        let d_local = em.slot(d);
        em.f.instruction(&Instruction::LocalSet(d_local));
    }
    em.jump_to_pc(some_pc);
    em.push_else();
    em.jump_to_pc(none_pc);
    em.pop_end();
}
