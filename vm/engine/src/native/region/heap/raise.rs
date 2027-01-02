//! Typed errors: what raises one, and `try`, which catches it.
//!
//! A function that raises an error returns the error and sets the bailout code to
//! [`BAILOUT_RAISE`]. Each caller up to a `try` drops what its slots still hold
//! and returns the same. The machine raises an error that leaves the region.

use std::collections::BTreeSet;

use flick_core::ir::memory::{DebugIntrinsic, Intrinsic};
use flick_vm_core::flat::{FlatVal, OBJ_TAGGED, TAG_ERR, TAG_OK};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_call_ops::emit_indirect_call;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{BAILOUT_GUARD, BAILOUT_RAISE, GL_BAILOUT_CODE, mem0};
use super::callbacks::Locals;
use super::emit::{AUX, FIRST_SLOT, META, SLOTS, bail_if, emit_expect_object, set_slot};
use super::loops::{emit_drops, emit_pass_unwound};
use crate::opcode::{Instr, Prepared as EnginePrepared};

/// What stands for a selector that takes no error; one that does gives a closure.
const NOT_TAKEN: i64 = FlatVal::UNIT.raw().cast_signed();

/// The functions of `functions` that an error can leave.
pub(super) fn raising(bytecode: &EnginePrepared, functions: &BTreeSet<usize>) -> BTreeSet<usize> {
    let mut raising = BTreeSet::new();
    loop {
        let from_closures = from_closures(bytecode, &raising);
        let raises = |instr: &Instr| match instr {
            Instr::Raise { .. } | Instr::FromResult { .. } => true,
            Instr::Call { code, .. }
            | Instr::TailCall { code, .. }
            | Instr::Loop { code, .. }
            | Instr::GenerateStrict { code, .. } => raising.contains(code),
            Instr::Apply { .. }
            | Instr::TailApply { .. }
            | Instr::Try { .. }
            | Instr::Handle { .. } => from_closures,
            _ => false,
        };
        let more: Vec<_> = functions
            .difference(&raising)
            .copied()
            .filter(|&code| bytecode.functions[code].instructions.iter().any(raises))
            .collect();
        if more.is_empty() {
            return raising;
        }
        raising.extend(more);
    }
}

/// Whether a closure can raise an error when `raising` do.
fn from_closures(bytecode: &EnginePrepared, raising: &BTreeSet<usize>) -> bool {
    (raising.iter()).any(|&code| bytecode.functions[code].params.len() == 2)
}

/// Emits `instr` if it is about errors.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    match *instr {
        Instr::Raise { src } => emit_raise(em, pc, em.slot(src)),
        Instr::FromResult { dst, src } => emit_from_result(em, pc, dst, src),
        Instr::Recovery { dst, selected } => {
            em.f.instruction(&match selected {
                Some(body) => I::LocalGet(em.slot(body)),
                None => I::I64Const(NOT_TAKEN),
            });
            set_slot(em, dst);
        }
        Instr::Try {
            dst,
            body,
            selector,
        } => emit_try(em, pc, dst, body, selector),
        // the interpreter says what is wrong
        Instr::Primitive {
            kind: Intrinsic::Debug(DebugIntrinsic::Todo | DebugIntrinsic::Assert),
            ..
        } => em.emit_bail(BAILOUT_GUARD),
        _ => return false,
    }
    true
}

/// Leaves the function at `pc` with the error in the local `value`.
fn emit_raise(em: &mut FnEmitter<'_, '_>, pc: usize, value: u32) {
    emit_drops(em, pc);
    push_ops(
        em,
        &[
            I::I32Const(BAILOUT_RAISE),
            I::GlobalSet(GL_BAILOUT_CODE),
            I::LocalGet(value),
            I::Return,
        ],
    );
}

fn emit_from_result(em: &mut FnEmitter<'_, '_>, pc: usize, dst: usize, src: usize) {
    let (result, value, tag) = (em.slot(src), em.s_i64_0, em.s_i32_2);
    em.f.instruction(&I::LocalGet(result));
    emit_expect_object(em, OBJ_TAGGED);
    let [ok, err] = [TAG_OK, TAG_ERR].map(|tag| tag.raw().cast_signed());
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::LocalTee(tag),
            I::I32Const(ok),
            I::I32Ne,
            I::LocalGet(tag),
            I::I32Const(err),
            I::I32Ne,
            I::I32And,
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(1),
            I::I32Ne,
            I::I32Or,
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(META, 1)),
            I::I32Const(1),
            I::I32Ne,
            I::I32Or,
        ],
    );
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(value),
        ],
    );
    em.dup_value(value);
    em.drop_value(result);
    push_ops(em, &[I::LocalGet(tag), I::I32Const(err), I::I32Eq]);
    em.push_if(BlockType::Empty);
    emit_raise(em, pc, value);
    em.pop_end();
    em.f.instruction(&I::LocalGet(value));
    set_slot(em, dst);
}

/// Returns when the call at `pc`, which gave the local `result`, was left or
/// raised an error. An error `raises` only from some functions, and then the
/// locals `args` are still there as well.
pub(in super::super) fn emit_check_raised(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    result: u32,
    raises: bool,
    args: &[u32],
) {
    em.f.instruction(&I::GlobalGet(GL_BAILOUT_CODE));
    em.f.hint_unlikely();
    em.push_if(BlockType::Empty);
    if raises {
        emit_is_raised(em);
        em.push_if(BlockType::Empty);
        for &arg in args {
            em.drop_value(arg);
        }
        emit_drops(em, pc);
        push_ops(em, &[I::LocalGet(result), I::Return]);
        em.pop_end();
    }
    match em.way_out_after(pc) {
        Some(label) => {
            em.f.instruction(&I::Br(label));
        }
        None => em.emit_bail(BAILOUT_GUARD),
    }
    em.pop_end();
}

/// Leaves whether the call before raised an error.
fn emit_is_raised(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[
            I::GlobalGet(GL_BAILOUT_CODE),
            I::I32Const(BAILOUT_RAISE),
            I::I32Eq,
        ],
    );
}

/// Whether the function `code` can raise an error, or any closure can.
pub(in super::super) fn raises(em: &FnEmitter<'_, '_>, code: Option<usize>) -> bool {
    let raising = em.ctx.heap.raising;
    match code {
        Some(code) => raising.contains(&code),
        None => from_closures(em.ctx.bytecode, raising),
    }
}

fn emit_try(em: &mut FnEmitter<'_, '_>, pc: usize, dst: usize, body: usize, selector: usize) {
    let l = Locals::of(em);
    let (kept, error, result) = (l.acc, l.item, l.result);
    let unit = [I::I64Const(NOT_TAKEN), I::LocalSet(error)];
    // `dst` can be the slot of an operand
    push_ops(em, &[I::LocalGet(em.slot(selector)), I::LocalSet(kept)]);
    push_ops(em, &unit);
    emit_indirect_call(em, result, em.slot(body), error, None);
    let raises = raises(em, None);
    if raises {
        emit_is_raised(em);
        em.push_if(BlockType::Empty);
        push_ops(
            em,
            &[
                I::I32Const(0),
                I::GlobalSet(GL_BAILOUT_CODE),
                I::LocalGet(result),
                I::LocalSet(error),
            ],
        );
        em.dup_value(error);
        emit_indirect_call(em, result, kept, error, None);
        emit_check_raised(em, pc, result, raises, &[error]);
        push_ops(em, &[I::LocalGet(result), I::I64Const(NOT_TAKEN), I::I64Eq]);
        em.push_if(BlockType::Empty);
        emit_raise(em, pc, error);
        em.pop_end();
        em.drop_value(error);
        push_ops(em, &unit);
        emit_indirect_call(em, result, result, error, None);
        emit_check_raised(em, pc, result, raises, &[]);
        emit_pass_unwound(em, pc, &[]);
        em.push_else();
    }
    emit_check_raised(em, pc, result, false, &[]);
    emit_pass_unwound(em, pc, &[kept]);
    em.drop_value(kept);
    if raises {
        em.pop_end();
    }
    em.f.instruction(&I::LocalGet(result));
    set_slot(em, dst);
}
