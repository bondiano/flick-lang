//! Loops and the ways out of them.
//!
//! `break` and `continue` leave every function between them and their loop. Each
//! drops what its slots still hold, so nothing but the loop goes on.

use std::collections::BTreeSet;

use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit::emit_fuel_tick;
use super::super::emit_call_ops::{emit_stack_enter, emit_stack_leave};
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::BAILOUT_GUARD;
use super::super::layout::{
    GL_BAILOUT_CODE, GL_UNWIND_HAS_VAL, GL_UNWIND_LOOP, GL_UNWIND_VAL, NOTE_TAKEN,
};
use super::emit::{emit_note, set_slot};
use super::generators::emit_own_items;
use super::loop_entries::emit_pause;
use super::raise::{emit_check_raised, raises};
use super::wide::is_number;
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// The value of `GL_UNWIND_LOOP` while no loop is being left.
pub(super) const NO_LOOP: i32 = -1;

/// The functions of `functions` that can leave a loop they do not run.
pub(super) fn leaving(bytecode: &EnginePrepared, functions: &BTreeSet<usize>) -> BTreeSet<usize> {
    super::super::select::compute_escaped_loop_exits(bytecode, functions)
        .into_iter()
        .filter_map(|(code, exits)| (!exits.is_empty()).then_some(code))
        .collect()
}

/// Emits `instr` if it runs a loop or can leave one.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    match instr {
        Instr::Loop {
            dst,
            id,
            code,
            args,
        } => emit_loop(em, pc, *dst, *id, *code, args),
        Instr::LoopExit { id, value } => {
            push_ops(
                em,
                &[I::I32Const(loop_id(*id)), I::GlobalSet(GL_UNWIND_LOOP)],
            );
            push_ops(
                em,
                &[
                    I::I32Const(i32::from(value.is_some())),
                    I::GlobalSet(GL_UNWIND_HAS_VAL),
                ],
            );
            if let Some(value) = value {
                let value = em.slot(*value);
                push_ops(em, &[I::LocalGet(value), I::GlobalSet(GL_UNWIND_VAL)]);
            }
            emit_leave(em, pc);
        }
        Instr::Call { dst, code, args } if leaves(em, *code) => {
            emit_fuel_tick(em);
            let result = em.slot(*dst);
            emit_stack_enter(em);
            emit_run(em, *code, args, result);
            emit_check_raised(em, pc, result, raises(em, Some(*code)), &[]);
            emit_pass_unwound(em, pc, &[]);
        }
        _ => return false,
    }
    true
}

pub(super) fn loop_id(id: usize) -> i32 {
    i32::try_from(id).expect("loop id fits i32")
}

fn leaves(em: &FnEmitter<'_, '_>, code: usize) -> bool {
    em.ctx.heap.leaving.contains(&code)
}

/// Bails out unless the call before returned. This is for calls in the middle of
/// an instruction, which leave no loop and pass no error on.
pub(in super::super) fn emit_check_call(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&I::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    emit_check_unwound(em);
}

/// Bails out when the call before is leaving a loop. Only direct calls and `try`
/// pass that on, and they look for it themselves.
pub(in super::super) fn emit_check_unwound(em: &mut FnEmitter<'_, '_>) {
    if !em.ctx.heap.leaving.is_empty() {
        emit_unwinding(em);
        em.push_if(BlockType::Empty);
        push_ops(em, &[I::I32Const(NO_LOOP), I::GlobalSet(GL_UNWIND_LOOP)]);
        em.emit_bail(BAILOUT_GUARD);
        em.pop_end();
    }
}

/// Leaves whether a loop is being left.
fn emit_unwinding(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[I::GlobalGet(GL_UNWIND_LOOP), I::I32Const(0), I::I32GeS],
    );
}

/// Returns when the call at `pc` is leaving a loop, which drops the locals `args`
/// as well.
pub(super) fn emit_pass_unwound(em: &mut FnEmitter<'_, '_>, pc: usize, args: &[u32]) {
    if em.ctx.heap.leaving.is_empty() {
        return;
    }
    emit_unwinding(em);
    em.push_if(BlockType::Empty);
    for &arg in args {
        em.drop_value(arg);
    }
    emit_leave(em, pc);
    em.pop_end();
}

/// Drops what the slots still hold after the instruction at `pc`.
pub(in super::super) fn emit_drops(em: &mut FnEmitter<'_, '_>, pc: usize) {
    if em.exits.is_without_value(pc) {
        emit_note(em, NOTE_TAKEN);
    }
    for slot in em.left_over.get(&pc).cloned().unwrap_or_default() {
        if !is_number(em, slot) {
            em.drop_value(em.slot(slot));
        }
    }
}

/// Returns from the function without a value.
fn emit_leave(em: &mut FnEmitter<'_, '_>, pc: usize) {
    emit_drops(em, pc);
    push_ops(em, &[I::I64Const(0), I::Return]);
}

/// Sets the local `result` to what the function `code` returns for the slots
/// `args`, after [`emit_stack_enter`].
pub(super) fn emit_run(em: &mut FnEmitter<'_, '_>, code: usize, args: &[usize], result: u32) {
    for &arg in args {
        em.f.instruction(&I::LocalGet(em.slot(arg)));
    }
    let function = em.ctx.func_index_by_code[&code];
    push_ops(em, &[I::Call(function), I::LocalSet(result)]);
    emit_stack_leave(em);
}

fn emit_loop(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    dst: usize,
    id: usize,
    code: usize,
    args: &[usize],
) {
    let result = em.s_i64_0;
    emit_own_items(em, code, result);
    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    // each turn starts with the arguments of the first, so the loop can be left
    // for one that has the other turns
    em.f.is_clean = true;
    emit_fuel_tick(em);
    emit_stack_enter(em);
    emit_pause(em, args);
    // the next turn gets the same arguments
    for &arg in args {
        em.dup_value(em.slot(arg));
    }
    emit_run(em, code, args, result);
    let kept: Vec<_> = args.iter().map(|&arg| em.slot(arg)).collect();
    emit_check_raised(em, pc, result, raises(em, Some(code)), &kept);
    if leaves(em, code) {
        emit_unwinding(em);
        em.push_if(BlockType::Empty);
        push_ops(
            em,
            &[
                I::GlobalGet(GL_UNWIND_LOOP),
                I::I32Const(loop_id(id)),
                I::I32Ne,
            ],
        );
        em.push_if(BlockType::Empty);
        for &arg in &kept {
            em.drop_value(arg);
        }
        emit_leave(em, pc);
        em.pop_end();
        push_ops(
            em,
            &[
                I::I32Const(NO_LOOP),
                I::GlobalSet(GL_UNWIND_LOOP),
                // `break` has a value and leaves the outer block
                I::GlobalGet(GL_UNWIND_HAS_VAL),
                I::BrIf(2),
                I::Br(1),
            ],
        );
        em.pop_end();
    } else {
        emit_check_unwound(em);
    }
    em.drop_value(result);
    em.f.instruction(&I::Br(0));
    em.pop_end();
    em.pop_end();
    for &arg in args {
        em.drop_value(em.slot(arg));
    }
    em.f.instruction(&I::GlobalGet(GL_UNWIND_VAL));
    set_slot(em, dst);
}
