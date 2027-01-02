//! Operators and primitives on numbers that are words themselves.
//!
//! The Engine computes the rarer ones, through the import `number`: they need no
//! memory, and native code has no second meaning for them.

use flick_core::ir::BinOp;
use flick_core::ir::memory::{FloatIntrinsic, IntIntrinsic, Intrinsic};
use flick_core::numeric::{Arith, Num, int64_arith, uint64_arith};
use flick_vm_core::Unmetered;
use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_stdlib::primitives::metered_primitive;
use flick_vm_stdlib::{eval_binary, eval_neg};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_float, emit_box_i32, emit_check_both_tag, push_ops};
use super::super::layout::{TAG_BOOL, TAG_INT, TAG_MASK, TAG_PTR, TAG_SHIFT};
use super::IMP_NUMBER;
use super::counts::push;
use super::emit::{bail_if, set_slot};
use super::equality::has_tag;
use super::strings::emit_compare;
use super::{bigs, wide};
use crate::flat_cold_boundary::flat_eval_cold_to_val;
use crate::flat_scalar::eval_scalar_binary;
use crate::opcode::Instr;

/// What the import answers when it has no number.
const NOTHING: FlatVal = FlatVal::INITIALIZING;

/// What the import `number` can compute. The code names one by its place.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum NumberOp {
    Binary(BinOp),
    Negate(Num),
    /// Of 64-bit integers of this type, whose operands and answer are the bits of
    /// the numbers and not values.
    Power(Num),
    /// With this many arguments.
    Primitive(Intrinsic, usize),
}

/// Whether numbers of this type are words.
const fn is_word(num: Num) -> bool {
    !matches!(num, Num::Int64 | Num::UInt64 | Num::BigInt)
}

/// Whether the import computes `op`, which only takes numbers.
pub(super) const fn is_number_op(op: BinOp) -> bool {
    matches!(op, BinOp::Arith(_, num) if is_word(num))
}

/// Whether there is code for `instr`, one on numbers.
pub(super) const fn is_covered(instr: &Instr) -> bool {
    match instr {
        Instr::Neg { num, .. } => is_word(*num) || matches!(num, Num::Int64),
        Instr::Primitive {
            kind: Intrinsic::FixedWidth(op),
            ..
        } => wide::is_covered_primitive(*op),
        Instr::Primitive { kind, .. } => is_number_primitive(*kind),
        _ => false,
    }
}

/// Of the primitives that a region may have.
const fn is_number_primitive(kind: Intrinsic) -> bool {
    match kind {
        Intrinsic::FloatMin
        | Intrinsic::FloatMax
        | Intrinsic::NumberToFloat
        | Intrinsic::IntUnsafeDiv
        | Intrinsic::IntUnsafeRem
        | Intrinsic::Int(_) => true,
        Intrinsic::Float(op) => !matches!(op, FloatIntrinsic::ToString),
        _ => false,
    }
}

/// Emits `instr` if it is one the import computes.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    let (dst, op, args) = match instr {
        Instr::Primitive {
            dst,
            kind: Intrinsic::NumberToFloat,
            args,
        } => {
            emit_to_float(em, *dst, args[0]);
            return true;
        }
        // the others have code of their own
        Instr::Neg { dst, num, src } if !matches!(num, Num::Int | Num::Int64 | Num::Float) => {
            (*dst, NumberOp::Negate(*num), &[*src][..])
        }
        Instr::Primitive { dst, kind, args } if is_number_primitive(*kind) => {
            if let Some(instruction) = instruction(*kind) {
                emit_inline(em, *kind, &instruction, args);
                set_slot(em, *dst);
                return true;
            }
            (*dst, NumberOp::Primitive(*kind, args.len()), &args[..])
        }
        _ => return false,
    };
    let first = em.slot(args[0]);
    let second = args.get(1).map_or(first, |&arg| em.slot(arg));
    emit_number(em, op, first, second);
    set_slot(em, dst);
    true
}

/// The instruction that does what `kind` does, if there is one.
const fn instruction(kind: Intrinsic) -> Option<I<'static>> {
    Some(match kind {
        Intrinsic::Int(IntIntrinsic::BitAnd) => I::I32And,
        Intrinsic::Int(IntIntrinsic::BitOr) => I::I32Or,
        Intrinsic::Int(IntIntrinsic::BitXor) => I::I32Xor,
        Intrinsic::Int(IntIntrinsic::ShiftLeft) => I::I32Shl,
        Intrinsic::Int(IntIntrinsic::ShiftRight) => I::I32ShrS,
        Intrinsic::Int(IntIntrinsic::ShiftRightUnsigned) => I::I32ShrU,
        Intrinsic::Float(FloatIntrinsic::Abs) => I::F64Abs,
        Intrinsic::Float(FloatIntrinsic::Floor) => I::F64Floor,
        Intrinsic::Float(FloatIntrinsic::Ceil) => I::F64Ceil,
        Intrinsic::Float(FloatIntrinsic::Trunc) => I::F64Trunc,
        Intrinsic::Float(FloatIntrinsic::Sqrt) => I::F64Sqrt,
        _ => return None,
    })
}

/// Leaves what `instruction` gives for `args`: one float or two of `Int`.
fn emit_inline(
    em: &mut FnEmitter<'_, '_>,
    kind: Intrinsic,
    instruction: &I<'static>,
    args: &[usize],
) {
    let first = em.slot(args[0]);
    if let Intrinsic::Float(_) = kind {
        let tag = TAG_MASK.cast_signed();
        let is_no_word = [
            I::LocalGet(first),
            I::I64Const(tag),
            I::I64And,
            I::I64Const(tag),
            I::I64Eq,
        ];
        push_ops(em, &is_no_word);
        bail_if(em);
        push_ops(em, &[I::LocalGet(first), I::F64ReinterpretI64]);
        em.f.instruction(instruction);
        emit_box_float(em);
        return;
    }
    let second = em.slot(args[1]);
    let operands = [
        I::LocalGet(first),
        I::LocalSet(em.s_i64_0),
        I::LocalGet(second),
        I::LocalSet(em.s_i64_1),
    ];
    push_ops(em, &operands);
    emit_check_both_tag(em, TAG_INT);
    for operand in [first, second] {
        push_ops(em, &[I::LocalGet(operand), I::I32WrapI64]);
    }
    em.f.instruction(instruction);
    emit_box_i32(em);
}

/// Sets `dst` to the float an `Int` or a float stands for.
fn emit_to_float(em: &mut FnEmitter<'_, '_>, dst: usize, value: usize) {
    let value = em.slot(value);
    let int = ((TAG_MASK >> TAG_SHIFT) | TAG_INT).cast_signed();
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(int),
            I::I64Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I32WrapI64,
            I::F64ConvertI32S,
            I::I64ReinterpretF64,
        ],
    );
    em.push_else();
    let tag = TAG_MASK.cast_signed();
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I64Const(tag),
            I::I64And,
            I::I64Const(tag),
            I::I64Eq,
        ],
    );
    bail_if(em);
    em.f.instruction(&I::LocalGet(value));
    em.pop_end();
    set_slot(em, dst);
}

/// Leaves what `op` gives for `s_i64_0` and `s_i64_1`, unless the code around it
/// knows both kinds of values. `None` when there is no code for `op`.
pub(in super::super) fn emit_operator(em: &mut FnEmitter<'_, '_>, op: BinOp) -> Option<()> {
    let (left, right) = (em.s_i64_0, em.s_i64_1);
    match op {
        BinOp::Arith(arith, num) if wide::is_covered_op(op) => wide::emit_arith(em, arith, num),
        BinOp::Arith(arith, Num::BigInt) => bigs::emit_arith(em, arith),
        BinOp::Arith(..) if is_number_op(op) => {
            emit_number(em, NumberOp::Binary(op), left, right);
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            is_pointer(em, left);
            em.push_if(BlockType::Result(ValType::I64));
            emit_compare(em, op)?;
            em.push_else();
            emit_number(em, NumberOp::Binary(op), left, right);
            em.pop_end();
        }
        _ => emit_compare(em, op)?,
    }
    Some(())
}

/// Leaves whether the local `value` is a pointer.
fn is_pointer(em: &mut FnEmitter<'_, '_>, value: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(value),
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(((TAG_MASK >> TAG_SHIFT) | TAG_PTR).cast_signed()),
            I::I64Eq,
        ],
    );
}

/// Leaves what `op` gives for the numbers in the locals `left` and `right`.
pub(super) fn emit_number(em: &mut FnEmitter<'_, '_>, op: NumberOp, left: u32, right: u32) {
    emit_call(em, op, left, right);
    push_ops(
        em,
        &[
            I::LocalTee(em.s_i64_2),
            I::I64Const(NOTHING.raw().cast_signed()),
            I::I64Eq,
        ],
    );
    bail_if(em);
    em.f.instruction(&I::LocalGet(em.s_i64_2));
}

/// Leaves what the import answers.
pub(super) fn emit_call(em: &mut FnEmitter<'_, '_>, op: NumberOp, left: u32, right: u32) {
    let ops = &mut em.ctx.heap.host.ops;
    let at = ops
        .iter()
        .position(|known| *known == op)
        .unwrap_or_else(|| {
            ops.push(op);
            ops.len() - 1
        });
    let at = i32::try_from(at).expect("operators fit i32");
    push_ops(
        em,
        &[
            I::I32Const(at),
            I::LocalGet(left),
            I::LocalGet(right),
            I::Call(IMP_NUMBER),
        ],
    );
}

/// Runs the import `number`.
pub(super) fn run(heap: &mut FlatHeap, op: NumberOp, left: FlatVal, right: FlatVal) -> FlatVal {
    if let NumberOp::Power(num) = op {
        return FlatVal::from_raw(power(num, left.raw(), right.raw()));
    }
    if left.is_ptr() || right.is_ptr() {
        return NOTHING;
    }
    let result = compute(heap, op, left, right).unwrap_or(NOTHING);
    // an object would come between those the running code makes
    debug_assert!(!result.is_ptr(), "{op:?} made an object");
    result
}

fn power(num: Num, base: u64, exponent: u64) -> u64 {
    if num == Num::Int64 {
        int64_arith(Arith::Pow, base.cast_signed(), exponent.cast_signed()).cast_unsigned()
    } else {
        uint64_arith(Arith::Pow, base, exponent)
    }
}

fn compute(heap: &mut FlatHeap, op: NumberOp, left: FlatVal, right: FlatVal) -> Option<FlatVal> {
    match op {
        NumberOp::Power(_) => None,
        NumberOp::Binary(op) => eval_scalar_binary(heap, op, left, right).or_else(|| {
            flat_eval_cold_to_val(heap, &[left, right], |cold, args| {
                eval_binary(cold, op, &args[0], &args[1], &mut Unmetered)
            })
            .ok()
        }),
        NumberOp::Negate(num) => flat_eval_cold_to_val(heap, &[left], |cold, args| {
            eval_neg(cold, num, &args[0], &mut Unmetered)
        })
        .ok(),
        NumberOp::Primitive(kind, count) => {
            flat_eval_cold_to_val(heap, &[left, right][..count], |cold, args| {
                metered_primitive(cold, kind, args, &mut Unmetered)
            })
            .ok()
        }
    }
}

/// Returns the order of `left` and `right`, values in locals, when both are a
/// `Float` or both are a `Bool`. Clobbers the `i32` local `scratch`.
pub(super) fn return_order(f: &mut Body, left: u32, right: u32, scratch: u32) {
    has_tag(f, left, TAG_PTR);
    push(f, &[I::I32Eqz, I::If(BlockType::Empty)]);
    let mask = TAG_MASK.cast_signed();
    for value in [left, right] {
        push(
            f,
            &[
                I::LocalGet(value),
                I::I64Const(mask),
                I::I64And,
                I::I64Const(mask),
                I::I64Ne,
            ],
        );
    }
    push(f, &[I::I32And, I::If(BlockType::Empty)]);
    // a value that is no number comes after all numbers
    for (first, second, test) in [
        (left, right, I::F64Gt),
        (left, right, I::F64Lt),
        (left, left, I::F64Ne),
        (right, right, I::F64Ne),
    ] {
        for value in [first, second] {
            push(f, &[I::LocalGet(value), I::F64ReinterpretI64]);
        }
        f.instruction(&test);
    }
    // (greater - less) + (left is no number - right is no number)
    push(
        f,
        &[
            I::I32Sub,
            I::LocalSet(scratch),
            I::I32Sub,
            I::LocalGet(scratch),
        ],
    );
    push(f, &[I::I32Add, I::Return, I::End]);
    for value in [left, right] {
        has_tag(f, value, TAG_BOOL);
    }
    push(
        f,
        &[
            I::I32And,
            I::If(BlockType::Empty),
            I::LocalGet(left),
            I::I32WrapI64,
            I::LocalGet(right),
            I::I32WrapI64,
            I::I32Sub,
            I::Return,
            I::End,
            I::End,
        ],
    );
}
