//! Native Wasm region codegen for `Instr::SwitchTag` using structured `BrTable`
//! jump tables for dense interned tag ranges and linear chains for sparse tags.

#![cfg(feature = "wasm-region-emit")]

use flick_vm_core::flat::TagId;
use wasm_encoder::{BlockType, Instruction};

use super::arena::mem0;
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::emit_expect_tag_ptr_kind;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::heap;
use super::layout::{BAILOUT_GUARD, OBJ_TAGGED, TAG_NOMINAL};
use crate::opcode::{SwitchTagArm, SwitchTagOp};

const MAX_DENSE_SPAN: u32 = 256;

/// Emits O(1) `BrTable` tag dispatch for `Instr::SwitchTag` inside a native
/// pure Wasm region, preserving exact `TAG_NOMINAL`, `OBJ_TAGGED`, layout, and
/// bailout semantics.
pub(crate) fn emit_switch_tag(em: &mut FnEmitter<'_, '_>, op: &SwitchTagOp) {
    emit_tag(em, op.object);
    let mut resolved: Vec<(u32, &SwitchTagArm)> = Vec::with_capacity(op.arms.len());
    let mut min_rid = u32::MAX;
    let mut max_rid = 0u32;
    for arm in &op.arms {
        let tag_name = &em.ctx.bytecode.tags[arm.tag];
        let rid = if em.ctx.reads_heap() {
            TagId::intern(tag_name).raw()
        } else {
            u32::try_from(em.ctx.tables.intern_tag(tag_name)).expect("region tag fits u32")
        };
        min_rid = min_rid.min(rid);
        max_rid = max_rid.max(rid);
        resolved.push((rid, arm));
    }

    if !resolved.is_empty() && max_rid - min_rid <= MAX_DENSE_SPAN {
        emit_dense_br_table(em, &resolved, min_rid, max_rid, op.default_pc);
    } else {
        emit_sparse_chain(em, &resolved, op.default_pc);
    }
}

/// Extracts `(tag_id -> s_i32_1, ord -> s_i32_2, tot -> s_i32_3)`.
fn emit_tag(em: &mut FnEmitter<'_, '_>, object: usize) {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if em.ctx.reads_heap() {
        heap::emit::emit_tag(em, em.slot(object));
        return;
    }
    let s = em.slot(object);
    em.f.instruction(&Instruction::LocalGet(s));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_NOMINAL) as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Empty);
    // In native regions, `TAG_NOMINAL` packs a 1-field zero-dict `Cell` wrapper.
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(32));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::I32Const(0x3FF));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    emit_expect_tag_ptr_kind(em, OBJ_TAGGED);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    // Guard against malformed `ord > tot` headers.
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32GtU);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.pop_end();
}

fn emit_arm_layout_check_and_jump(em: &mut FnEmitter<'_, '_>, arm: &SwitchTagArm) {
    let exp_ord = i32::try_from(arm.arity).expect("switch arm arity fits i32");
    let exp_tot = i32::try_from(arm.arity + arm.dicts).expect("switch arm tot fits i32");
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(exp_ord));
    em.f.instruction(&Instruction::I32Ne);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Const(exp_tot));
    em.f.instruction(&Instruction::I32Ne);
    em.f.instruction(&Instruction::I32Or);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(arm.target_pc);
}

fn emit_dense_br_table(
    em: &mut FnEmitter<'_, '_>,
    resolved: &[(u32, &SwitchTagArm)],
    min_rid: u32,
    max_rid: u32,
    default_pc: usize,
) {
    let n = u32::try_from(resolved.len()).expect("switch arm count fits u32");
    for _ in 0..=resolved.len() {
        em.push_block(BlockType::Empty);
    }
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    if min_rid != 0 {
        em.f.instruction(&Instruction::I32Const(min_rid as i32));
        em.f.instruction(&Instruction::I32Sub);
    }
    let span = (max_rid - min_rid) as usize + 1;
    let mut table = vec![n; span];
    for (idx, &(rid, _)) in resolved.iter().enumerate() {
        table[(rid - min_rid) as usize] = u32::try_from(idx).expect("arm idx fits u32");
    }
    em.f.instruction(&Instruction::BrTable(table.into(), n));

    for &(_, arm) in resolved {
        em.pop_end();
        emit_arm_layout_check_and_jump(em, arm);
    }
    em.pop_end();
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(default_pc);
}

fn emit_sparse_chain(
    em: &mut FnEmitter<'_, '_>,
    resolved: &[(u32, &SwitchTagArm)],
    default_pc: usize,
) {
    for &(rid, arm) in resolved {
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::I32Const(rid as i32));
        em.f.instruction(&Instruction::I32Eq);
        em.push_if(BlockType::Empty);
        emit_arm_layout_check_and_jump(em, arm);
        em.pop_end();
    }
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(default_pc);
}
