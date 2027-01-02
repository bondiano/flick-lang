//! 64-bit integers, which are objects of their own. The second word of one is the
//! number, so its kind tells the size of the block.
//!
//! The emitters shared with the arena compute with them. What is here makes the
//! objects and takes them apart.

use flick_core::ir::BinOp;
use flick_core::ir::memory::{FixedWidthIntrinsic, Intrinsic};
use flick_core::numeric::{Arith, Num};
use flick_vm_core::flat::{OBJ_BIGINT, OBJ_I64, OBJ_U64, SCALAR64_WORDS, pack_word0};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::counts::{NEW_POINTER, drop, push};
use super::emit::{AUX, bail_if, emit_expect_object, emit_object_kind, set_slot};
use super::numbers::{NumberOp, emit_call};
use super::objects::{expect_pointer, give_up};
use super::strings::emit_return_after_bailout;
use super::{FN_ALLOC, FN_WIDE};
use crate::opcode::{Immediate, Instr, ValueSource};

const EMPTY: BlockType = BlockType::Empty;

/// Whether there is code for `op`, if it is one on 64-bit integers.
pub(super) const fn is_covered_op(op: BinOp) -> bool {
    matches!(op, BinOp::Arith(_, Num::Int64 | Num::UInt64))
}

/// Whether there is code for the conversion or the operation on bits `op`.
pub(super) const fn is_covered_primitive(op: FixedWidthIntrinsic) -> bool {
    !matches!(op, FixedWidthIntrinsic::ToBigInt)
}

/// Whether `kind` makes the text of a 64-bit integer.
pub(super) const fn is_show(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::FixedWidth(FixedWidthIntrinsic::ShowInt64 | FixedWidthIntrinsic::ShowUInt64)
    )
}

/// Whether `instr` can make a 64-bit integer.
pub(super) const fn makes_wide(instr: &Instr) -> bool {
    match instr {
        Instr::Literal { value, .. } => is_wide(*value),
        Instr::Binary { op, .. } => is_covered_op(*op),
        Instr::Compute {
            op, left, right, ..
        } => is_covered_op(*op) || is_literal(*left) || is_literal(*right),
        Instr::CompareBranch { left, right, .. } => is_literal(*left) || is_literal(*right),
        Instr::IntBit { op, .. } => op.is_int64(),
        Instr::Neg { num, .. } => matches!(num, Num::Int64),
        Instr::Primitive {
            kind: Intrinsic::FixedWidth(op),
            ..
        } => matches!(
            op,
            FixedWidthIntrinsic::ToInt64
                | FixedWidthIntrinsic::ToUInt64
                | FixedWidthIntrinsic::Int64BitAnd
                | FixedWidthIntrinsic::Int64BitOr
                | FixedWidthIntrinsic::Int64BitXor
                | FixedWidthIntrinsic::Int64BitNot
                | FixedWidthIntrinsic::Int64ShiftLeft
                | FixedWidthIntrinsic::Int64ShiftRight
                | FixedWidthIntrinsic::Int64ShiftRightUnsigned
        ),
        _ => false,
    }
}

const fn is_wide(value: Immediate) -> bool {
    matches!(value, Immediate::Int64(_) | Immediate::UInt64(_))
}

const fn is_literal(source: ValueSource) -> bool {
    matches!(source, ValueSource::Immediate(value) if is_wide(value))
}

/// Returns a pointer to a new integer with this number and kind, or a zero
/// after a bailout.
pub(super) fn wide() -> Body {
    let (number, kind, object) = (0, 1, 2);
    let words = i32::try_from(SCALAR64_WORDS).expect("a small block");
    let mut f = Body::new(2, [(1, ValType::I32)]);
    push(
        &mut f,
        &[
            I::I32Const(words),
            I::Call(FN_ALLOC),
            I::LocalTee(object),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::LocalGet(kind),
            I::I64ExtendI32U,
            I::I64Const(pack_word0(0, 0, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(0, 3)),
            I::LocalGet(object),
            I::LocalGet(number),
            I::I64Store(mem0(AUX, 3)),
            I::LocalGet(object),
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Const(NEW_POINTER),
            I::I64Or,
            I::End,
        ],
    );
    f
}

/// Turns the number on the stack into a new integer. Clobbers `s_i64_2`.
pub(in super::super) fn emit_make(em: &mut FnEmitter<'_, '_>, kind: u32) {
    let made = em.s_i64_2;
    let kind = I::I32Const(kind.cast_signed());
    push_ops(em, &[kind, I::Call(FN_WIDE), I::LocalSet(made)]);
    emit_return_after_bailout(em);
    em.f.instruction(&I::LocalGet(made));
}

/// Whether `slot` holds the number of an `Int64` instead of a value.
pub(super) fn is_number(em: &FnEmitter<'_, '_>, slot: usize) -> bool {
    em.ctx.facts.is_unboxed_i64(em.code, slot)
}

/// Copies or moves the number in the slot `src`.
pub(super) fn emit_copy(em: &mut FnEmitter<'_, '_>, dst: usize, src: usize) {
    em.f.instruction(&I::LocalGet(em.slot(src)));
    if !is_number(em, dst) {
        emit_make(em, OBJ_I64.into());
    }
    set_slot(em, dst);
}

/// Leaves what `arith` gives for the integers in `s_i64_0` and `s_i64_1`. Only
/// powers of `Int64` come here, the rest has code shared with the arena.
pub(super) fn emit_arith(em: &mut FnEmitter<'_, '_>, arith: Arith, num: Num) {
    let (left, right) = (em.s_i64_0, em.s_i64_1);
    let kind = if num == Num::Int64 { OBJ_I64 } else { OBJ_U64 };
    for value in [left, right] {
        emit_load(em, value, kind);
        em.drop_value(value);
        em.f.instruction(&I::LocalSet(value));
    }
    let operands = [I::LocalGet(left), I::LocalGet(right)];
    if arith == Arith::Pow {
        emit_call(em, NumberOp::Power(num), left, right);
    } else if matches!(arith, Arith::Div | Arith::Rem) {
        push_ops(em, &[I::LocalGet(right), I::I64Eqz]);
        em.push_if(BlockType::Result(ValType::I64));
        em.f.instruction(&I::I64Const(0));
        em.push_else();
        push_ops(em, &operands);
        em.f.instruction(if arith == Arith::Div {
            &I::I64DivU
        } else {
            &I::I64RemU
        });
        em.pop_end();
    } else {
        push_ops(em, &operands);
        em.f.instruction(match arith {
            Arith::Add => &I::I64Add,
            Arith::Sub => &I::I64Sub,
            _ => &I::I64Mul,
        });
    }
    emit_make(em, kind.into());
}

/// Leaves the number of the integer in the local `value`.
fn emit_load(em: &mut FnEmitter<'_, '_>, value: u32, kind: u8) {
    em.f.instruction(&I::LocalGet(value));
    emit_expect_object(em, kind);
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(AUX, 3))]);
}

/// Leaves the number of the integer in the local `value`, for a `BigInt` the index
/// of its digits, and then the kind of the object.
pub(super) fn emit_wide(em: &mut FnEmitter<'_, '_>, value: u32) {
    em.f.instruction(&I::LocalGet(value));
    emit_object_kind(em);
    em.f.instruction(&I::Drop);
    is_wide_kind(&mut em.f, em.s_i32_2);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_BIGINT)),
            I::I32Eq,
            I::I32Or,
            I::I32Eqz,
        ],
    );
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(AUX, 3)),
            I::LocalGet(em.s_i32_2),
            I::I64ExtendI32U,
        ],
    );
}

/// Leaves whether the integer in the local `value` is this `number`.
pub(super) fn emit_is(em: &mut FnEmitter<'_, '_>, value: u32, kind: u8, number: u64) {
    emit_load(em, value, kind);
    push_ops(em, &[I::I64Const(number.cast_signed()), I::I64Eq]);
}

/// Leaves whether the local `kind` is that of a 64-bit integer.
pub(super) fn is_wide_kind(f: &mut Body, kind: u32) {
    const { assert!(OBJ_I64 + 1 == OBJ_U64) }
    push(
        f,
        &[
            I::LocalGet(kind),
            I::I32Const(i32::from(OBJ_I64)),
            I::I32Sub,
            I::I32Const(2),
            I::I32LtU,
        ],
    );
}

/// Returns the order of `left` and `right`, values in locals, when the first is
/// a 64-bit integer. Clobbers the next locals, four of `i32` and two of `i64`.
pub(super) fn return_order(
    f: &mut Body,
    [left, right]: [u32; 2],
    [first, second, kind, count]: [u32; 4],
    [a, b]: [u32; 2],
    makes: bool,
) {
    expect_pointer(f, left, first, I::I32Const(0));
    push(
        f,
        &[
            I::LocalGet(first),
            I::I32Load8U(mem0(0, 0)),
            I::LocalSet(kind),
        ],
    );
    is_wide_kind(f, kind);
    f.instruction(&I::If(EMPTY));
    expect_pointer(f, right, second, I::I32Const(0));
    push(
        f,
        &[
            I::LocalGet(second),
            I::I32Load8U(mem0(0, 0)),
            I::LocalGet(kind),
            I::I32Ne,
            I::If(EMPTY),
        ],
    );
    give_up(f, I::I32Const(0));
    f.instruction(&I::End);
    for (object, number) in [(first, a), (second, b)] {
        // the sign turned around, signed numbers have the order of unsigned ones
        push(
            f,
            &[
                I::LocalGet(object),
                I::I64Load(mem0(AUX, 3)),
                I::I64Const(i64::MIN),
                I::I64Const(0),
                I::LocalGet(kind),
                I::I32Const(i32::from(OBJ_I64)),
                I::I32Eq,
                I::Select,
                I::I64Xor,
                I::LocalSet(number),
            ],
        );
    }
    if makes {
        drop(f, left, first, count);
        drop(f, right, second, count);
    }
    push(
        f,
        &[
            I::LocalGet(a),
            I::LocalGet(b),
            I::I64GtU,
            I::LocalGet(a),
            I::LocalGet(b),
            I::I64LtU,
            I::I32Sub,
            I::Return,
            I::End,
        ],
    );
}
