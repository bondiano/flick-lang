//! The three ways out of a comparison for native regions.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Instruction};

use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::push_ops;
use super::heap::strings::emit_order;
use super::layout::TAG_INT;

/// Goes on where the order of `s_i32_0` and `s_i32_1` says.
fn emit_three_ways(em: &mut FnEmitter<'_, '_>, lt_pc: usize, eq_pc: usize, gt_pc: usize) {
    let both = [
        Instruction::LocalGet(em.s_i32_0),
        Instruction::LocalGet(em.s_i32_1),
    ];
    push_ops(em, &both);
    em.f.instruction(&Instruction::I32LtS);
    em.push_if(BlockType::Empty);
    em.jump_to_pc(lt_pc);
    em.push_else();
    push_ops(em, &both);
    em.f.instruction(&Instruction::I32GtS);
    em.push_if(BlockType::Empty);
    em.jump_to_pc(gt_pc);
    em.push_else();
    em.jump_to_pc(eq_pc);
    em.pop_end();
    em.pop_end();
}

/// Emits a 3-way fused `CompareOrdBranch`, inline for two `Int`s.
pub(crate) fn emit_compare_ord_branch(
    em: &mut FnEmitter<'_, '_>,
    left: usize,
    right: usize,
    lt_pc: usize,
    eq_pc: usize,
    gt_pc: usize,
) {
    let ls = em.slot(left);
    let rs = em.slot(right);
    let int_prefix = ((0x3FFF << 4) | TAG_INT) as i64;
    push_ops(
        em,
        &[
            Instruction::LocalGet(ls),
            Instruction::LocalTee(em.s_i64_0),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(int_prefix),
            Instruction::I64Eq,
            Instruction::LocalGet(rs),
            Instruction::LocalTee(em.s_i64_1),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(int_prefix),
            Instruction::I64Eq,
            Instruction::I32And,
        ],
    );
    em.push_if(BlockType::Empty);
    emit_fuel_tick(&mut em.f);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i64_0),
            Instruction::I32WrapI64,
            Instruction::LocalSet(em.s_i32_0),
            Instruction::LocalGet(em.s_i64_1),
            Instruction::I32WrapI64,
            Instruction::LocalSet(em.s_i32_1),
        ],
    );
    emit_three_ways(em, lt_pc, eq_pc, gt_pc);
    em.push_else();
    emit_order(em, em.s_i64_0, em.s_i64_1);
    push_ops(
        em,
        &[
            Instruction::LocalSet(em.s_i32_0),
            Instruction::I32Const(0),
            Instruction::LocalSet(em.s_i32_1),
        ],
    );
    emit_fuel_tick(&mut em.f);
    emit_three_ways(em, lt_pc, eq_pc, gt_pc);
    em.pop_end();
}
