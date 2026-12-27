//! Call, apply, global and self-tail-call lowering for native regions.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Instruction};

use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::heap;
use super::heap::emit::bail_if;
use super::layout::{
    BAILOUT_GUARD, GL_STACK_BUDGET, NOTE_EVALUATED, UNKNOWN_TABLE_IDX, val_initializing, val_uninit,
};

pub(super) fn emit_stack_enter(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::GlobalGet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Sub);
    em.f.instruction(&Instruction::GlobalSet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::GlobalGet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::I32LtS);
    bail_if(em);
}

pub(super) fn emit_stack_leave(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::GlobalGet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::GlobalSet(GL_STACK_BUDGET));
}

pub(crate) fn emit_direct_call(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    dst: usize,
    target_code: usize,
    args: &[usize],
) {
    emit_fuel_tick(em);
    emit_stack_enter(em);
    for &arg in args {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::LocalGet(s));
    }
    let fn_idx = em.ctx.func_index_by_code[&target_code];
    em.f.instruction(&Instruction::Call(fn_idx));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    emit_stack_leave(em);
    let raises = heap::raise::raises(em, Some(target_code));
    heap::raise::emit_check_raised(em, pc, d, raises, &[]);
    heap::loops::emit_check_unwound(em);
}

pub(crate) fn emit_tail_call(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    target_code: usize,
    args: &[usize],
) {
    emit_fuel_tick(em);
    heap::loops::emit_drops(em, pc);
    for &arg in args {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::LocalGet(s));
    }
    let fn_idx = em.ctx.func_index_by_code[&target_code];
    em.f.instruction(&Instruction::ReturnCall(fn_idx));
}

pub(crate) fn emit_self_tail_call(em: &mut FnEmitter<'_, '_>, pc: usize, args: &[usize]) {
    emit_fuel_tick(em);
    heap::loops::emit_drops(em, pc);
    for &arg in args {
        em.f.instruction(&Instruction::LocalGet(em.slot(arg)));
    }
    let params = em.ctx.bytecode.functions[em.code].params.clone();
    for &slot in params.iter().rev() {
        em.f.instruction(&Instruction::LocalSet(em.slot(slot)));
    }
    if em.blocks_count > 1 {
        em.f.instruction(&Instruction::I32Const(0));
        em.f.instruction(&Instruction::LocalSet(em.pc_local));
    }
    em.f.instruction(&Instruction::Br(em.self_tail_loop_depth));
}

pub(crate) fn emit_apply(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    dst: usize,
    function: usize,
    argument: usize,
    is_tail: bool,
) {
    if let Some(&target_code) = em.ctx.facts.devirtualized_apply.get(&(em.code, pc)) {
        if is_tail && target_code == em.code && em.has_self_tail {
            emit_self_tail_call(em, pc, &[function, argument]);
            return;
        }
        if is_tail {
            emit_tail_call(em, pc, target_code, &[function, argument]);
            return;
        }
        emit_direct_call(em, pc, dst, target_code, &[function, argument]);
        return;
    }

    let d = em.slot(dst);
    let f = em.slot(function);
    let a = em.slot(argument);
    emit_indirect_call(em, d, f, a, is_tail.then_some(pc));
    if !is_tail {
        let raises = heap::raise::raises(em, None);
        heap::raise::emit_check_raised(em, pc, d, raises, &[]);
        heap::loops::emit_check_unwound(em);
    }
}

/// Applies a closure in the middle of an instruction, which goes on only when
/// the call returned.
pub(crate) fn emit_indirect_apply(em: &mut FnEmitter<'_, '_>, dst: u32, closure: u32, arg: u32) {
    emit_indirect_call(em, dst, closure, arg, None);
    heap::loops::emit_check_call(em);
}

/// Applies the closure in a local, in the place of this function when it is the
/// tail call at `tail`. Otherwise whoever emits this looks at how the call ended.
pub(crate) fn emit_indirect_call(
    em: &mut FnEmitter<'_, '_>,
    dst_local: u32,
    fn_local: u32,
    arg_local: u32,
    tail: Option<usize>,
) {
    // dropping a value clobbers the others
    let index = em.s_i32_2;
    emit_fuel_tick(em);
    em.f.instruction(&Instruction::LocalGet(fn_local));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    heap::emit::emit_closure_index(em, em.s_i64_0);
    em.f.instruction(&Instruction::LocalTee(index));
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.f.instruction(&Instruction::I32Eq);
    bail_if(em);

    if let Some(pc) = tail {
        heap::loops::emit_drops(em, pc);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::LocalGet(arg_local));
        em.f.instruction(&Instruction::LocalGet(index));
        em.f.instruction(&Instruction::ReturnCallIndirect {
            type_index: em.ctx.apply_type_idx,
            table_index: 0,
        });
    } else {
        emit_stack_enter(em);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::LocalGet(arg_local));
        em.f.instruction(&Instruction::LocalGet(index));
        em.f.instruction(&Instruction::CallIndirect {
            type_index: em.ctx.apply_type_idx,
            table_index: 0,
        });
        em.f.instruction(&Instruction::LocalSet(dst_local));
        emit_stack_leave(em);
    }
}

pub(crate) fn emit_global_load(em: &mut FnEmitter<'_, '_>, dst: usize, global_idx: usize) {
    let gl_slot = em.ctx.global_slot_by_idx[&global_idx];
    em.f.instruction(&Instruction::GlobalGet(gl_slot));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(val_initializing() as i64));
    em.f.instruction(&Instruction::I64Eq);
    bail_if(em);

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(val_uninit() as i64));
    em.f.instruction(&Instruction::I64Eq);
    let init_code = em.ctx.bytecode.globals[global_idx];
    // the interpreter computes it then, and once
    if em.ctx.heap.cut.contains(init_code) {
        em.push_if(BlockType::Empty);
        em.f.instruction(&Instruction::I64Const(val_initializing() as i64));
        em.f.instruction(&Instruction::GlobalSet(gl_slot));
        heap::emit::emit_note(em, NOTE_EVALUATED);
        em.emit_bail(BAILOUT_GUARD);
        em.pop_end();
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        let d = em.slot(dst);
        em.f.instruction(&Instruction::LocalSet(d));
        return;
    }
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(val_initializing() as i64));
    em.f.instruction(&Instruction::GlobalSet(gl_slot));
    emit_stack_enter(em);
    let init_fn = em.ctx.func_index_by_code[&init_code];
    em.f.instruction(&Instruction::Call(init_fn));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    emit_stack_leave(em);
    heap::loops::emit_check_call(em);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::GlobalSet(gl_slot));
    heap::emit::emit_note(em, NOTE_EVALUATED);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}
