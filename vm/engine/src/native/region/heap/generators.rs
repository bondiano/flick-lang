//! Lists that a loop makes item by item.
//!
//! The list is in a global while its generator runs, as the functions between
//! the generator and a `yield` do not pass it on. A generator inside of another
//! keeps the list of that one.

use std::collections::BTreeSet;

use flick_vm_core::flat::FlatVal;
use wasm_encoder::Instruction as I;

use super::super::emit::emit_fuel_tick;
use super::super::emit_call_ops::emit_stack_enter;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::GL_ITEMS;
use super::FN_ADD;
use super::callbacks::{Locals, emit_empty};
use super::emit::set_slot;
use super::loops::{emit_pass_unwound, emit_run};
use super::raise::{emit_check_raised, raises};
use super::strings::emit_return_after_bailout;
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// The functions of `functions` that add items to a list they do not make.
pub(in super::super) fn yielding(
    bytecode: &EnginePrepared,
    functions: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let mut yielding = BTreeSet::new();
    loop {
        let yields = |instr: &Instr| match instr {
            Instr::Yield { .. } => true,
            Instr::Call { code, .. } | Instr::TailCall { code, .. } | Instr::Loop { code, .. } => {
                yielding.contains(code)
            }
            _ => false,
        };
        let more: Vec<_> = functions
            .difference(&yielding)
            .copied()
            .filter(|&code| bytecode.functions[code].instructions.iter().any(yields))
            .collect();
        if more.is_empty() {
            return yielding;
        }
        yielding.extend(more);
    }
}

/// Starts a list for the items of the loop that runs `code` when the machine enters
/// it, which adds them to those it has. `scratch` is a free local.
pub(super) fn emit_own_items(em: &mut FnEmitter<'_, '_>, code: usize, scratch: u32) {
    if em.ctx.heap.loops.contains(&em.code) && em.ctx.heap.yielding.contains(&code) {
        emit_empty(em, scratch);
        push_ops(em, &[I::LocalGet(scratch), I::GlobalSet(GL_ITEMS)]);
    }
}

/// Emits `instr` if it is about the items of a generator.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    match instr {
        Instr::GenerateStrict { dst, code, args } => emit_generate(em, pc, *dst, *code, args),
        Instr::Yield { dst, value } => {
            let value = em.slot(*value);
            push_ops(
                em,
                &[
                    I::GlobalGet(GL_ITEMS),
                    I::LocalGet(value),
                    I::Call(FN_ADD),
                    I::GlobalSet(GL_ITEMS),
                ],
            );
            emit_return_after_bailout(em);
            em.f.instruction(&I::I64Const(FlatVal::UNIT.raw().cast_signed()));
            set_slot(em, *dst);
        }
        _ => return false,
    }
    true
}

fn emit_generate(em: &mut FnEmitter<'_, '_>, pc: usize, dst: usize, code: usize, args: &[usize]) {
    let l = Locals::of(em);
    let (items, outer, result) = (em.slot(dst), l.others, l.result);
    emit_fuel_tick(em);
    emit_stack_enter(em);
    emit_empty(em, l.acc);
    push_ops(
        em,
        &[
            I::GlobalGet(GL_ITEMS),
            I::LocalSet(outer),
            I::LocalGet(l.acc),
            I::GlobalSet(GL_ITEMS),
        ],
    );
    emit_run(em, code, args, result);
    // `dst` has the list even when the generator did not come to its end
    push_ops(
        em,
        &[
            I::GlobalGet(GL_ITEMS),
            I::LocalSet(items),
            I::LocalGet(outer),
            I::GlobalSet(GL_ITEMS),
        ],
    );
    emit_check_raised(em, pc, result, raises(em, Some(code)), &[items]);
    emit_pass_unwound(em, pc, &[items]);
    em.drop_value(result);
}
