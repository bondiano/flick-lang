//! Strings. The text of one is outside the words of the heap, so the host works
//! with it, while native code keeps and counts the object that tells its index.

use flick_core::ir::BinOp;
use flick_core::ir::memory::{FloatIntrinsic, Intrinsic};
use flick_vm_core::flat::interners::{TAG_ORDERING_EQ, TAG_ORDERING_GT, TAG_ORDERING_LT};
use flick_vm_core::flat::native_strings::TextKind;
use flick_vm_core::flat::{
    FlatVal, HEADER_WORDS, OBJ_BIGINT, OBJ_FLAG_STRING_ASCII, OBJ_STRING, OBJ_UTF16, pack_word0,
    pack_word1,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_bool, emit_box_i32, push_ops};
use super::super::layout::{GL_BAILOUT_CODE, mem0};
use super::super::layout::{TAG_INT, TAG_MASK, TAG_PTR, TAG_SHIFT};
use super::counts::{COUNT, NEW_POINTER, drop, is_new, push};
use super::emit::{AUX, emit_expect_object, emit_expect_text, emit_has_tag, emit_tag, set_slot};
use super::equality::emit_equal;
use super::objects::{expect_pointer, give_up};
use super::texts::op;
use super::wide::{emit_wide, return_order};
use super::{FN_ALLOC, FN_JOIN, FN_ORDER, FN_STRING, IMP_TEXT, numbers};
use crate::opcode::{Instr, ValueSource};

/// The field that stands for the name of the constructor.
pub(super) const NAME_FIELD: &str = "_tag";

/// Whether `instr` makes a string.
pub(super) fn makes_string(instr: &Instr) -> bool {
    if let Instr::Field { field, .. } | Instr::FieldSlot { field, .. } = instr {
        return field == NAME_FIELD;
    }
    matches!(
        instr,
        Instr::String { .. }
            | Instr::HostIntrinsic {
                kind: Intrinsic::Show,
                ..
            }
            | Instr::Primitive {
                kind: Intrinsic::Float(FloatIntrinsic::ToString),
                ..
            }
            | Instr::Binary {
                op: BinOp::Concat,
                ..
            }
            | Instr::Compute {
                op: BinOp::Concat,
                left: ValueSource::Slot(_),
                right: ValueSource::Slot(_),
                ..
            }
    )
}

const EMPTY: BlockType = BlockType::Empty;

/// Leaves whether the object at the local `object` has a text: a string of either
/// kind or a `BigInt`.
fn has_text(f: &mut Body, object: u32) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_STRING)),
            I::I32Sub,
            I::I32Const(i32::from(OBJ_UTF16 - OBJ_STRING)),
            I::I32LeU,
            I::LocalGet(object),
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_BIGINT)),
            I::I32Eq,
            I::I32Or,
        ],
    );
}

/// Gives up unless the local `value` is a string, whose address goes to `object`.
fn expect_string(f: &mut Body, value: u32, object: u32, result: I<'_>) {
    expect_pointer(f, value, object, result.clone());
    has_text(f, object);
    push(f, &[I::I32Eqz, I::If(EMPTY)]);
    give_up(f, result);
    f.instruction(&I::End);
}

/// Returns a pointer to a new string of the text with this answer. Like the
/// other functions here, it returns a zero after a bailout.
pub(super) fn string() -> Body {
    let (answer, object) = (0, 1);
    let mut f = Body::new(1, [(1, ValType::I32)]);
    push(
        &mut f,
        &[I::LocalGet(answer), I::I32Const(-1), I::I32Eq, I::If(EMPTY)],
    );
    give_up(&mut f, I::I64Const(0));
    push(
        &mut f,
        &[
            I::End,
            I::I32Const(HEADER_WORDS as i32),
            I::Call(FN_ALLOC),
            I::LocalTee(object),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::I64Const(pack_word0(OBJ_STRING, 0, 0, 1).cast_signed()),
            I::I64Store(mem0(0, 3)),
        ],
    );
    store_kind(&mut f, object, answer);
    push(
        &mut f,
        &[
            I::LocalGet(answer),
            I::I32Const(TextKind::Digits as i32),
            I::I32And,
            I::I32Const(TextKind::Digits as i32),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(object),
            I::I32Const(i32::from(OBJ_BIGINT)),
            I::I32Store16(mem0(0, 1)),
            I::End,
            I::LocalGet(object),
            I::LocalGet(answer),
            I::I32Const(2),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Const(pack_word1(0, HEADER_WORDS, 0).cast_signed()),
            I::I64Or,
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

/// Sets the kind and the flags of the string at `object`, whose text gave `answer`.
fn store_kind(f: &mut Body, object: u32, answer: u32) {
    const { assert!(OBJ_UTF16 == OBJ_STRING + 1 && TextKind::Utf16 as i32 == 2) };
    push(
        f,
        &[
            I::LocalGet(object),
            I::LocalGet(answer),
            I::I32Const(1),
            I::I32ShrU,
            I::I32Const(1),
            I::I32And,
            I::I32Const(i32::from(OBJ_STRING)),
            I::I32Add,
            I::LocalGet(answer),
            I::I32Const(TextKind::Ascii as i32),
            I::I32And,
            I::I32Const(i32::from(OBJ_FLAG_STRING_ASCII) << 8),
            I::I32Mul,
            I::I32Or,
            I::I32Store16(mem0(0, 1)),
        ],
    );
}

/// The two texts of the strings at `first` and `second`.
pub(super) fn push_texts(f: &mut Body, first: u32, second: u32) {
    push(
        f,
        &[
            I::LocalGet(first),
            I::I64Load32U(mem0(AUX, 2)),
            I::LocalGet(second),
            I::I64Load32U(mem0(AUX, 2)),
        ],
    );
}

/// Takes two strings and returns the first followed by the second. That is the
/// first itself when it is new and nothing else has it, so building a string
/// piece by piece does not copy it each time.
pub(super) fn join() -> Body {
    let (left, right, first, second, answer, count) = (0, 1, 2, 3, 4, 5);
    let mut f = Body::new(2, [(4, ValType::I32)]);
    expect_string(&mut f, left, first, I::I64Const(0));
    expect_string(&mut f, right, second, I::I64Const(0));
    is_new(&mut f, left);
    push(
        &mut f,
        &[
            I::If(BlockType::Result(ValType::I32)),
            I::LocalGet(first),
            I::I32Load(mem0(COUNT, 2)),
            I::Else,
            I::I32Const(0),
            I::End,
            I::I32Const(1),
            I::I32Eq,
            I::If(EMPTY),
            I::I32Const(op::EXTEND),
        ],
    );
    push_texts(&mut f, first, second);
    push(
        &mut f,
        &[
            I::Call(IMP_TEXT),
            I::LocalTee(answer),
            I::I32Const(-1),
            I::I32Eq,
            I::If(EMPTY),
        ],
    );
    give_up(&mut f, I::I64Const(0));
    f.instruction(&I::End);
    store_kind(&mut f, first, answer);
    push(&mut f, &[I::Else, I::I32Const(op::JOIN)]);
    push_texts(&mut f, first, second);
    push(&mut f, &[I::Call(IMP_TEXT), I::LocalSet(answer)]);
    drop(&mut f, left, first, count);
    push(
        &mut f,
        &[
            I::LocalGet(answer),
            I::Call(FN_STRING),
            I::LocalSet(left),
            I::End,
        ],
    );
    drop(&mut f, right, second, count);
    push(&mut f, &[I::LocalGet(left), I::End]);
    f
}

/// Takes two strings, 64-bit integers, `Float`s or `Bool`s and returns their order:
/// -1, 0 or 1. New objects are only there when the module `makes` them.
pub(super) fn order(makes: bool) -> Body {
    let (left, right, first, second, answer, count) = (0, 1, 2, 3, 4, 5);
    let mut f = Body::new(2, [(4, ValType::I32), (2, ValType::I64)]);
    let places = [first, second, answer, count];
    numbers::return_order(&mut f, left, right, first);
    return_order(&mut f, [left, right], places, [6, 7], makes);
    expect_string(&mut f, left, first, I::I32Const(0));
    expect_string(&mut f, right, second, I::I32Const(0));
    f.instruction(&I::I32Const(op::ORDER));
    push_texts(&mut f, first, second);
    push(&mut f, &[I::Call(IMP_TEXT), I::LocalSet(answer)]);
    if makes {
        drop(&mut f, left, first, count);
        drop(&mut f, right, second, count);
    }
    push(&mut f, &[I::LocalGet(answer), I::End]);
    f
}

/// Frees the text of the object at the local `object` if that is a string.
pub(super) fn free_text(f: &mut Body, object: u32) {
    has_text(f, object);
    push(
        f,
        &[
            I::If(EMPTY),
            I::I32Const(op::FREE),
            I::LocalGet(object),
            I::I64Load32U(mem0(AUX, 2)),
            I::I64Const(0),
            I::Call(IMP_TEXT),
            I::Drop,
            I::End,
        ],
    );
}

/// Returns when a function that was called gave up.
pub(super) fn emit_return_after_bailout(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&I::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(EMPTY);
    push_ops(em, &[I::I64Const(0), I::Return]);
    em.pop_end();
}

/// The number the host knows the literal `text` by.
pub(super) fn number_of(em: &mut FnEmitter<'_, '_>, text: &str) -> i64 {
    let literals = &mut em.ctx.heap.host.literals;
    let known = literals.iter().position(|known| known == text);
    let at = known.unwrap_or_else(|| {
        literals.push(text.to_owned());
        literals.len() - 1
    });
    i64::try_from(at).expect("literals fit i64")
}

/// Sets `dst` to a new string, made by `op` of `operand`.
pub(super) fn emit_string(em: &mut FnEmitter<'_, '_>, dst: usize, op: i32, operand: &I<'_>) {
    push_ops(em, &[I::I32Const(op)]);
    em.f.instruction(operand);
    push_ops(em, &[I::I64Const(0), I::Call(IMP_TEXT), I::Call(FN_STRING)]);
    set_slot(em, dst);
    emit_return_after_bailout(em);
}

pub(super) fn emit_literal(em: &mut FnEmitter<'_, '_>, dst: usize, text: &str) {
    let literal = number_of(em, text);
    emit_string(em, dst, op::LITERAL, &I::I64Const(literal));
}

pub(super) fn emit_show(em: &mut FnEmitter<'_, '_>, dst: usize, value: usize) {
    emit_text_of(em, dst, op::SHOW, value);
}

/// Sets `dst` to what `op` makes of an integer or another scalar in the slot
/// `value`.
pub(super) fn emit_text_of(em: &mut FnEmitter<'_, '_>, dst: usize, op: i32, value: usize) {
    let value = em.slot(value);
    let (number, kind, answer) = (em.s_i64_0, em.s_i64_1, em.s_i32_1);
    push_ops(em, &[I::LocalGet(value), I::LocalSet(number)]);
    push_ops(em, &[I::I64Const(0), I::LocalSet(kind)]);
    em.f.instruction(&I::LocalGet(value));
    emit_has_tag(em, TAG_PTR);
    em.push_if(EMPTY);
    emit_wide(em, value);
    push_ops(em, &[I::LocalSet(kind), I::LocalSet(number)]);
    em.pop_end();
    push_ops(
        em,
        &[
            I::I32Const(op),
            I::LocalGet(number),
            I::LocalGet(kind),
            I::Call(IMP_TEXT),
            I::LocalSet(answer),
        ],
    );
    em.drop_value(value);
    push_ops(em, &[I::LocalGet(answer), I::Call(FN_STRING)]);
    set_slot(em, dst);
    emit_return_after_bailout(em);
}

/// `Int.to_string` and `Float.to_string`.
pub(super) fn emit_number(em: &mut FnEmitter<'_, '_>, dst: usize, value: usize) {
    let value = em.slot(value);
    emit_string(em, dst, op::NUMBER, &I::LocalGet(value));
}

/// `left ++ right`.
pub(super) fn emit_join(em: &mut FnEmitter<'_, '_>, dst: usize, left: usize, right: usize) {
    let (left, right) = (em.slot(left), em.slot(right));
    push_ops(
        em,
        &[I::LocalGet(left), I::LocalGet(right), I::Call(FN_JOIN)],
    );
    set_slot(em, dst);
    emit_return_after_bailout(em);
}

/// Leaves the answer of `op` for the string whose address is in `s_i32_1`.
pub(super) fn emit_ask(em: &mut FnEmitter<'_, '_>, op: i32, operand: i64) {
    push_ops(
        em,
        &[
            I::I32Const(op),
            I::LocalGet(em.s_i32_1),
            I::I64Load32U(mem0(AUX, 2)),
            I::I64Const(operand),
            I::Call(IMP_TEXT),
        ],
    );
}

/// Leaves whether the string in the local `value` is the literal `text`.
pub(super) fn emit_is_literal(em: &mut FnEmitter<'_, '_>, value: u32, text: &str) {
    let literal = number_of(em, text);
    em.f.instruction(&I::LocalGet(value));
    emit_expect_object(em, OBJ_STRING);
    emit_ask(em, op::IS_LITERAL, literal);
}

pub(super) fn emit_length(em: &mut FnEmitter<'_, '_>, dst: usize, value: usize) {
    let (value, kept) = (em.slot(value), em.s_i64_0);
    push_ops(em, &[I::LocalGet(value), I::LocalSet(kept)]);
    em.f.instruction(&I::LocalGet(kept));
    emit_expect_text(em);
    emit_ask(em, op::LENGTH, 0);
    emit_box_i32(em);
    set_slot(em, dst);
    em.drop_value(kept);
}

/// Sets `dst` to the name of the constructor in the local `object`.
pub(super) fn emit_name(em: &mut FnEmitter<'_, '_>, dst: usize, object: u32) {
    emit_tag(em, object);
    push_ops(
        em,
        &[
            I::I32Const(op::NAME),
            I::LocalGet(em.s_i32_1),
            I::I64ExtendI32U,
            I::I64Const(0),
            I::Call(IMP_TEXT),
            I::Call(FN_STRING),
        ],
    );
    set_slot(em, dst);
    emit_return_after_bailout(em);
}

/// `String.starts_with` and `String.contains`.
pub(super) fn emit_test(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    kind: Intrinsic,
    part: usize,
    text: usize,
) {
    let (values, answer) = ([em.slot(part), em.slot(text)], em.s_i32_1);
    let is_start = kind == Intrinsic::StringStartsWith;
    let op = if is_start { op::STARTS } else { op::IS_IN };
    em.f.instruction(&I::I32Const(op));
    for value in values {
        em.f.instruction(&I::LocalGet(value));
        emit_expect_object(em, OBJ_STRING);
        push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load32U(mem0(AUX, 2))]);
    }
    push_ops(em, &[I::Call(IMP_TEXT), I::LocalSet(answer)]);
    for value in values {
        em.drop_value(value);
    }
    em.f.instruction(&I::LocalGet(answer));
    emit_box_bool(em);
    set_slot(em, dst);
}

/// Leaves the order of the strings in the locals `left` and `right`.
pub(in super::super) fn emit_order(em: &mut FnEmitter<'_, '_>, left: u32, right: u32) {
    let order = em.s_i32_1;
    push_ops(
        em,
        &[
            I::LocalGet(left),
            I::LocalGet(right),
            I::Call(FN_ORDER),
            I::LocalSet(order),
        ],
    );
    emit_return_after_bailout(em);
    em.f.instruction(&I::LocalGet(order));
}

/// Leaves whether both locals are immediates with `tag`.
fn both_have_tag(em: &mut FnEmitter<'_, '_>, left: u32, right: u32, tag: u64) {
    let tag = ((TAG_MASK >> TAG_SHIFT) | tag).cast_signed();
    for value in [left, right] {
        push_ops(
            em,
            &[
                I::LocalGet(value),
                I::I64Const(i64::from(TAG_SHIFT)),
                I::I64ShrU,
                I::I64Const(tag),
                I::I64Eq,
            ],
        );
    }
    em.f.instruction(&I::I32And);
}

/// The answer of `compare`, for two `Int`s or what [`order`] takes.
pub(super) fn emit_ordering(em: &mut FnEmitter<'_, '_>, dst: usize, left: usize, right: usize) {
    const {
        assert!(TAG_ORDERING_LT.raw() + 1 == TAG_ORDERING_EQ.raw());
        assert!(TAG_ORDERING_EQ.raw() + 1 == TAG_ORDERING_GT.raw());
    }
    let (left, right) = (em.slot(left), em.slot(right));
    let numbers = [
        I::LocalGet(left),
        I::I32WrapI64,
        I::LocalGet(right),
        I::I32WrapI64,
    ];
    let equal = FlatVal::nominal(TAG_ORDERING_EQ.raw());
    both_have_tag(em, left, right, TAG_INT);
    em.push_if(BlockType::Result(ValType::I32));
    push_ops(em, &numbers);
    em.f.instruction(&I::I32GtS);
    push_ops(em, &numbers);
    push_ops(em, &[I::I32LtS, I::I32Sub]);
    em.push_else();
    emit_order(em, left, right);
    em.pop_end();
    push_ops(
        em,
        &[
            I::I64ExtendI32S,
            I::I64Const(equal.raw().cast_signed()),
            I::I64Add,
        ],
    );
    set_slot(em, dst);
}

/// Leaves what the comparison `op` gives for `s_i64_0` and `s_i64_1`: any values
/// in an equality, and objects otherwise. `None` when it is no comparison.
pub(super) fn emit_compare(em: &mut FnEmitter<'_, '_>, op: BinOp) -> Option<()> {
    let (left, right) = (em.s_i64_0, em.s_i64_1);
    let test = match op {
        BinOp::Eq | BinOp::Same => {
            emit_equal(em, left, right);
            emit_box_bool(em);
            return Some(());
        }
        BinOp::NotEq | BinOp::NotSame => {
            emit_equal(em, left, right);
            em.f.instruction(&I::I32Eqz);
            emit_box_bool(em);
            return Some(());
        }
        BinOp::Lt => I::I32LtS,
        BinOp::Le => I::I32LeS,
        BinOp::Gt => I::I32GtS,
        BinOp::Ge => I::I32GeS,
        _ => return None,
    };
    emit_order(em, left, right);
    push_ops(em, &[I::I32Const(0), test]);
    emit_box_bool(em);
    Some(())
}
