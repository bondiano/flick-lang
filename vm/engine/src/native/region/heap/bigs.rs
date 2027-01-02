//! `BigInt`, whose digits are a text the host keeps like that of a string.

use std::borrow::Cow;
use std::cmp::Ordering;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{BigIntIntrinsic, FixedWidthIntrinsic, Intrinsic};
use flick_core::numeric::{Arith, Num};
use flick_vm_core::bigint_norm::{
    bigint_order, bigint_text, is_plain, normalize_bigint, plain_text, plain_work,
};
use flick_vm_core::flat::native_objects::state;
use flick_vm_core::flat::native_strings::NewText;
use flick_vm_core::flat::{FlatHeap, FlatVal, OBJ_BIGINT};
use flick_vm_core::heap::Error;
use flick_vm_stdlib::primitives::bigint_arithmetic;
use wasm_encoder::Instruction as I;

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{GL_STATE, mem0};
use super::builds::emit_charge;
use super::emit::{AUX, emit_expect_object, set_slot};
use super::literals::{emit_literal, number_of};
use super::strings::{emit_ask, emit_return_after_bailout, emit_text_of};
use super::texts::{op, wide_text};
use super::{FN_STRING, IMP_TEXT};
use crate::opcode::Instr;

const OPERATORS: [Arith; 6] = [
    Arith::Add,
    Arith::Sub,
    Arith::Mul,
    Arith::Div,
    Arith::Rem,
    Arith::Pow,
];

/// The work one operation may take, a few milliseconds of it. The interpreter does
/// what takes longer.
const MOST_WORK: usize = 1 << 20;

pub(super) const fn is_covered_op(op: BinOp) -> bool {
    matches!(op, BinOp::Arith(_, Num::BigInt))
}

/// Whether `text` is a number. A file may hold code that no checker read.
pub(super) fn is_number(text: &str) -> bool {
    bigint_text(text).is_ok()
}

/// Whether `instr` makes a `BigInt` or the text of one.
pub(super) fn makes_big(instr: &Instr) -> bool {
    match instr {
        Instr::BigInt { value, .. } => is_number(value),
        Instr::Neg {
            num: Num::BigInt, ..
        } => true,
        Instr::Binary { op, .. } | Instr::Compute { op, .. } => is_covered_op(*op),
        Instr::Primitive { kind, .. } => {
            is_conversion(*kind) || matches!(kind, Intrinsic::BigInt(BigIntIntrinsic::ToString))
        }
        _ => false,
    }
}

const fn is_conversion(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::ToBigInt | Intrinsic::FixedWidth(FixedWidthIntrinsic::ToBigInt)
    )
}

/// Emits `instr` if [`makes_big`] and it is no operator with two operands.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    match instr {
        Instr::BigInt { dst, value } => {
            emit_literal(em, *dst, op::BIG, &literal(value));
        }
        Instr::Neg {
            dst,
            num: Num::BigInt,
            src,
        } => emit_with_one(em, *dst, op::BIG_NEGATE, *src),
        Instr::Primitive {
            dst,
            kind: Intrinsic::BigInt(BigIntIntrinsic::ToString),
            args,
        } => emit_with_one(em, *dst, op::BIG_SHOW, args[0]),
        Instr::Primitive { dst, kind, args } if is_conversion(*kind) => {
            emit_text_of(em, *dst, op::BIG_OF, args[0]);
        }
        _ => return false,
    }
    true
}

fn literal(text: &str) -> String {
    bigint_text(text).expect("a covered literal is a number")
}

/// Leaves what `arith` gives for the numbers in `s_i64_0` and `s_i64_1`.
pub(super) fn emit_arith(em: &mut FnEmitter<'_, '_>, arith: Arith) {
    let at = OPERATORS.iter().position(|&known| known == arith);
    let at = i32::try_from(at.expect("one of the six")).expect("a small number");
    emit_made(em, op::BIG_ARITH + at, &[em.s_i64_0, em.s_i64_1]);
}

fn emit_with_one(em: &mut FnEmitter<'_, '_>, dst: usize, op: i32, src: usize) {
    emit_made(em, op, &[em.slot(src)]);
    set_slot(em, dst);
}

/// Leaves what `op` makes of the numbers in one or two locals, which this takes.
fn emit_made(em: &mut FnEmitter<'_, '_>, op: i32, values: &[u32]) {
    let (answer, made) = (em.s_i32_1, em.s_i64_2);
    em.f.instruction(&I::I32Const(op));
    for &value in values {
        em.f.instruction(&I::LocalGet(value));
        emit_expect_object(em, OBJ_BIGINT);
        push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load32U(mem0(AUX, 2))]);
    }
    if values.len() == 1 {
        em.f.instruction(&I::I64Const(0));
    }
    push_ops(em, &[I::Call(IMP_TEXT), I::LocalSet(answer)]);
    for &value in values {
        em.drop_value(value);
    }
    let work = I::I32Load(mem0(state::WORK as u64 * 8, 2));
    push_ops(em, &[I::GlobalGet(GL_STATE), work, I::LocalSet(em.s_i32_2)]);
    emit_charge(em, em.s_i32_2);
    push_ops(
        em,
        &[I::LocalGet(answer), I::Call(FN_STRING), I::LocalSet(made)],
    );
    emit_return_after_bailout(em);
    em.f.instruction(&I::LocalGet(made));
}

/// Leaves whether the number in the local `value` is the literal `text`.
pub(super) fn emit_is_big(em: &mut FnEmitter<'_, '_>, value: u32, text: &str) {
    let literal = number_of(em, &literal(text));
    em.f.instruction(&I::LocalGet(value));
    emit_expect_object(em, OBJ_BIGINT);
    emit_ask(em, op::IS_BIG, literal);
}

/// Runs the operations of the import `text` that make a number or its text.
pub(super) fn run(heap: &mut FlatHeap, op: i32, first: u32, second: u32) -> Option<NewText> {
    let digits = heap.digits(first)?;
    let work = &mut 0_usize;
    let count = &mut |more: usize| {
        *work += more;
        if *work > MOST_WORK {
            return Err(Error::OutOfFuel);
        }
        Ok(())
    };
    let made = match op {
        op::BIG_SHOW if is_plain(digits) => count(plain_work(digits)).map(|()| digits.to_owned()),
        op::BIG_SHOW => normalize_bigint(digits, count),
        op::BIG_NEGATE => bigint_arithmetic(Arith::Sub, "0", digits, count),
        _ => {
            let arith = OPERATORS.get(usize::try_from(op - op::BIG_ARITH).ok()?)?;
            bigint_arithmetic(*arith, digits, heap.digits(second)?, count)
        }
    };
    heap.set_native_work(*work);
    if op == op::BIG_SHOW {
        heap.new_text(made.ok()?)
    } else {
        heap.new_digits(made.ok()?)
    }
}

/// Whether the number `idx` is the literal `text`.
pub(super) fn is_literal(heap: &FlatHeap, idx: u32, text: &str) -> Option<bool> {
    Some(plain_text(heap.digits(idx)?).ok()? == text)
}

/// The digits of the integer that is the value `number`, or of the one in an object
/// of this `kind`, by its number or the index of its digits.
pub(super) fn digits_of(heap: &FlatHeap, number: i64, kind: i64) -> Option<String> {
    if kind == i64::from(OBJ_BIGINT) {
        #[expect(
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "native code passes an index"
        )]
        let digits = heap.digits(number as u32)?;
        return plain_text(digits).ok().map(Cow::into_owned);
    }
    if kind != 0 {
        return wide_text(number, kind);
    }
    (FlatVal::from_raw(number.cast_unsigned()).as_int()).map(|value| value.to_string())
}

/// The order of two numbers, `None` when these are no numbers.
pub(super) fn order(heap: &FlatHeap, first: u32, second: u32) -> Option<Ordering> {
    let (first, second) = (heap.digits(first)?, heap.digits(second)?);
    Some(bigint_order(
        &plain_text(first).ok()?,
        &plain_text(second).ok()?,
    ))
}
