//! Loops and the ways out of them.
//!
//! `break` and `continue` leave every function between them and their loop. Each
//! drops what its slots still hold, so nothing but the loop goes on.

use std::collections::BTreeSet;

use wasm_encoder::{BlockType, Instruction as I};

use super::super::arena::{GL_BAILOUT_CODE, GL_UNWIND_HAS_VAL, GL_UNWIND_LOOP, GL_UNWIND_VAL};
use super::super::emit::emit_fuel_tick;
use super::super::emit_call_ops::{emit_stack_enter, emit_stack_leave};
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::BAILOUT_GUARD;
use super::emit::set_slot;
use super::linear::held_after;
use super::wide::is_number;
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// The value of `GL_UNWIND_LOOP` while no loop is being left.
const NO_LOOP: i32 = -1;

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
            emit_fuel_tick(&mut em.f);
            emit_run(em, *code, args);
            set_slot(em, *dst);
            emit_unwinding(em);
            em.push_if(BlockType::Empty);
            emit_leave(em, pc);
            em.pop_end();
        }
        _ => return false,
    }
    true
}

fn loop_id(id: usize) -> i32 {
    i32::try_from(id).expect("loop id fits i32")
}

fn leaves(em: &FnEmitter<'_, '_>, code: usize) -> bool {
    (em.ctx.heap.as_ref()).is_some_and(|heap| heap.leaving.contains(&code))
}

/// Returns from the function when the call before it did because of a bailout.
/// A loop is left only through direct calls, which look for that themselves.
pub(in super::super) fn emit_check_call(em: &mut FnEmitter<'_, '_>) {
    emit_return_on_bailout(em);
    if em
        .ctx
        .heap
        .as_ref()
        .is_some_and(|heap| !heap.leaving.is_empty())
    {
        emit_unwinding(em);
        em.push_if(BlockType::Empty);
        push_ops(em, &[I::I32Const(NO_LOOP), I::GlobalSet(GL_UNWIND_LOOP)]);
        em.emit_bail(BAILOUT_GUARD);
        em.pop_end();
    }
}

fn emit_return_on_bailout(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&I::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::I64Const(0), I::Return]);
    em.pop_end();
}

/// Leaves whether a loop is being left.
fn emit_unwinding(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[I::GlobalGet(GL_UNWIND_LOOP), I::I32Const(0), I::I32GeS],
    );
}

/// Drops what the slots still hold after the instruction at `pc`, and returns.
fn emit_leave(em: &mut FnEmitter<'_, '_>, pc: usize) {
    for slot in held_after(&em.ctx.bytecode.functions[em.code], pc) {
        if !is_number(em, slot) {
            em.drop_value(em.slot(slot));
        }
    }
    push_ops(em, &[I::I64Const(0), I::Return]);
}

/// Leaves what the function `code` returns for the slots `args`.
fn emit_run(em: &mut FnEmitter<'_, '_>, code: usize, args: &[usize]) {
    emit_stack_enter(em);
    for &arg in args {
        em.f.instruction(&I::LocalGet(em.slot(arg)));
    }
    let function = em.ctx.func_index_by_code[&code];
    em.f.instruction(&I::Call(function));
    emit_stack_leave(em);
    emit_return_on_bailout(em);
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
    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    emit_fuel_tick(&mut em.f);
    // the next turn gets the same arguments
    for &arg in args {
        em.dup_value(em.slot(arg));
    }
    emit_run(em, code, args);
    em.f.instruction(&I::LocalSet(result));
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
        for &arg in args {
            em.drop_value(em.slot(arg));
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
