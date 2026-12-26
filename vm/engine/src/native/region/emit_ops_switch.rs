//! Native Wasm region codegen for `Instr::SwitchTag` using structured `BrTable`
//! jump tables for dense interned tag ranges and linear chains for sparse tags.

#![cfg(feature = "wasm-region-emit")]

use flick_vm_core::flat::TagId;
use wasm_encoder::{BlockType, Instruction};

use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::heap;
use super::layout::BAILOUT_GUARD;
use crate::opcode::{SwitchTagArm, SwitchTagOp};

const MAX_DENSE_SPAN: u32 = 256;

/// Emits O(1) `BrTable` tag dispatch for `Instr::SwitchTag` inside a native
/// pure Wasm region. Another layout of the constructor than the arm has bails out.
pub(crate) fn emit_switch_tag(em: &mut FnEmitter<'_, '_>, op: &SwitchTagOp) {
    let object = em.slot(op.object);
    heap::emit::emit_tag(em, object);
    let mut resolved: Vec<(u32, &SwitchTagArm)> = Vec::with_capacity(op.arms.len());
    let mut min_rid = u32::MAX;
    let mut max_rid = 0u32;
    for arm in &op.arms {
        let tag_name = &em.ctx.bytecode.tags[arm.tag];
        let rid = TagId::intern(tag_name).raw();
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
