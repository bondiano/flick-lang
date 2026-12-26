//! Reads strings by index and takes parts of them.

use flick_core::ir::memory::{Intrinsic, StringIntrinsic};
use flick_vm_core::flat::{FlatVal, OBJ_STRING, TAG_NONE, TAG_SOME};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_i32, push_ops};
use super::super::layout::TAG_INT;
use super::super::layout::mem0;
use super::counts::is_new;
use super::emit::{AUX, bail_if, emit_expect_object, emit_has_tag, emit_two_ways, set_slot};
use super::make::{emit_constructor, push_pointer};
use super::strings::{emit_length, emit_return_after_bailout};
use super::texts::{NEW_TEXT, NOTHING, PARTS, op};
use super::{FN_STRING, IMP_TEXT};
use crate::opcode::{Instr, StringReadKind};

/// What `op` reads at an index; `None` when it does something else.
const fn read_kind(op: StringIntrinsic) -> Option<StringReadKind> {
    Some(match op {
        StringIntrinsic::At => StringReadKind::At,
        StringIntrinsic::CharAt => StringReadKind::CharAt,
        StringIntrinsic::CharCodeAt => StringReadKind::CharCodeAt,
        StringIntrinsic::CodePointAt => StringReadKind::CodePointAt,
        _ => return None,
    })
}

const fn gives_text(kind: StringReadKind) -> bool {
    matches!(kind, StringReadKind::CharAt | StringReadKind::At)
}

/// Whether `instr` reads a string and makes an object with what it finds.
pub(super) fn makes_object(instr: &Instr) -> bool {
    match instr {
        Instr::StringCharCodeAtBranch { dst, kind, .. } => dst.is_some() && gives_text(*kind),
        Instr::Primitive {
            kind: Intrinsic::String(op),
            ..
        } => read_kind(*op).is_some() || PARTS.contains(op),
        _ => false,
    }
}

/// Emits `instr` if it reads a string by index or takes a part of it.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    match *instr {
        Instr::StringCharCodeAtBranch {
            kind,
            dst,
            index,
            string,
            some_pc,
            none_pc,
        } => {
            emit_read(em, kind, dst.is_some(), index, string);
            if let Some(dst) = dst {
                em.push_if(BlockType::Empty);
                emit_item(em, kind, em.slot(dst));
                em.pop_end();
                push_is_there(em);
            }
            emit_two_ways(em, some_pc, none_pc);
        }
        Instr::Primitive {
            dst,
            kind: Intrinsic::StringLength,
            ref args,
        } => emit_length(em, dst, args[0]),
        Instr::Primitive {
            dst,
            kind: Intrinsic::String(op),
            ref args,
        } => {
            if let Some(kind) = read_kind(op) {
                let item = em.s_i64_0;
                emit_read(em, kind, true, args[0], args[1]);
                em.push_if(BlockType::Empty);
                emit_item(em, kind, item);
                emit_constructor(em, TAG_SOME, 1, &[item]);
                push_pointer(em);
                em.f.instruction(&I::LocalSet(item));
                em.push_else();
                let none = FlatVal::nominal(TAG_NONE.raw()).raw().cast_signed();
                push_ops(em, &[I::I64Const(none), I::LocalSet(item)]);
                em.pop_end();
                em.f.instruction(&I::LocalGet(item));
                set_slot(em, dst);
            } else if let Some(at) = PARTS.iter().position(|part| *part == op) {
                let (&string, numbers) = args.split_last().expect("a string");
                let at = i32::try_from(at).expect("a few parts");
                emit_text_call(em, op::PART + at, string, numbers, 0);
                em.f.instruction(&I::LocalGet(em.s_i32_2));
                emit_string(em, em.slot(dst));
            } else {
                return false;
            }
        }
        _ => return false,
    }
    true
}

/// Reads `kind` at the slot `index` of `string`, takes both, and leaves whether
/// there is something. What the import answered stays in `s_i32_2`: what is there
/// only if it `is_used`.
fn emit_read(
    em: &mut FnEmitter<'_, '_>,
    kind: StringReadKind,
    is_used: bool,
    index: usize,
    string: usize,
) {
    let op = match kind {
        _ if !is_used => op::UNIT,
        StringReadKind::CharCodeAt => op::UNIT,
        StringReadKind::CodePointAt => op::POINT,
        StringReadKind::CharAt | StringReadKind::At => op::CHAR,
    };
    let from_end = i64::from(kind == StringReadKind::At);
    emit_text_call(em, op, string, &[index], from_end << 32);
    push_is_there(em);
}

fn push_is_there(em: &mut FnEmitter<'_, '_>) {
    let answer = I::LocalGet(em.s_i32_2);
    push_ops(em, &[answer, I::I32Const(NOTHING), I::I32Ne]);
}

/// Sets the local `item` to the value for the answer in `s_i32_2`.
fn emit_item(em: &mut FnEmitter<'_, '_>, kind: StringReadKind, item: u32) {
    em.f.instruction(&I::LocalGet(em.s_i32_2));
    if gives_text(kind) {
        emit_string(em, item);
    } else {
        emit_box_i32(em);
        em.f.instruction(&I::LocalSet(item));
    }
}

/// Sets the local `to` to a string of the text on the stack.
fn emit_string(em: &mut FnEmitter<'_, '_>, to: u32) {
    push_ops(em, &[I::Call(FN_STRING), I::LocalSet(to)]);
    emit_return_after_bailout(em);
}

/// Sets `s_i32_2` to what the import answers for the text of `string` and
/// `numbers`, one or two, beside the `other` bits. Takes the slots.
fn emit_text_call(
    em: &mut FnEmitter<'_, '_>,
    op: i32,
    string: usize,
    numbers: &[usize],
    other: i64,
) {
    let (string, answer) = (em.slot(string), em.s_i32_2);
    for &number in numbers {
        em.f.instruction(&I::LocalGet(em.slot(number)));
        emit_has_tag(em, TAG_INT);
        em.f.instruction(&I::I32Eqz);
        bail_if(em);
    }
    em.f.instruction(&I::LocalGet(string));
    emit_expect_object(em, OBJ_STRING);
    push_ops(em, &[I::I32Const(op), I::LocalGet(em.s_i32_1)]);
    em.f.instruction(&I::I64Load32U(mem0(AUX, 2)));
    push_ops(em, &[I::I64Const(NEW_TEXT), I::I64Const(0)]);
    is_new(&mut em.f, string);
    push_ops(em, &[I::Select, I::I64Or, I::I64Const(other)]);
    for (at, &number) in numbers.iter().enumerate() {
        push_ops(em, &[I::LocalGet(em.slot(number)), I::I32WrapI64]);
        em.f.instruction(&I::I64ExtendI32U);
        if at > 0 {
            push_ops(em, &[I::I64Const(32), I::I64Shl]);
        }
        em.f.instruction(&I::I64Or);
    }
    push_ops(em, &[I::Call(IMP_TEXT), I::LocalTee(answer)]);
    push_ops(em, &[I::I32Const(-1), I::I32Eq]);
    bail_if(em);
    em.drop_value(string);
}
