//! `==` on values of any type.

use flick_vm_core::flat::{
    FlatVal, OBJ_BIGINT, OBJ_FLAT_LIST, OBJ_LIST, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING,
    OBJ_TAGGED, TAG_LIST, TagId,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{GL_BAILOUT_CODE, GL_STACK_BUDGET, mem0};
use super::super::layout::{
    TAG_BOOL, TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_SHIFT, TAG_SMALL_NUM,
};
use super::counts::{address, charge_items, push};
use super::emit::{AUX, FIRST_SLOT, INLINE_KIND, META, SLOTS};
use super::flat_items::{FIRST_ITEM, has_same_items, is_flat};
use super::objects::give_up;
use super::strings::{emit_return_after_bailout, push_texts};
use super::texts::op;
use super::wide::is_wide_kind;
use super::{FN_EQUAL, IMP_TEXT};

const EMPTY: BlockType = BlockType::Empty;
const NUMBER: BlockType = BlockType::Result(ValType::I32);

/// Records decoded from JSON, whose fields have an order of their own.
const UTF16_RECORD: &str = "$utf16_record";

/// Leaves whether the locals `left` and `right` are equal, and takes both.
pub(super) fn emit_equal(em: &mut FnEmitter<'_, '_>, left: u32, right: u32) {
    let answer = em.s_i32_1;
    push_ops(
        em,
        &[
            I::LocalGet(left),
            I::LocalGet(right),
            I::Call(FN_EQUAL),
            I::LocalSet(answer),
        ],
    );
    emit_return_after_bailout(em);
    em.drop_value(left);
    em.drop_value(right);
    em.f.instruction(&I::LocalGet(answer));
}

/// The locals that describe one of the two objects.
#[derive(Clone, Copy)]
struct Parts {
    value: u32,
    object: u32,
    /// The tag of a constructor or the shape of a record.
    name: u32,
    len: u32,
}

/// Returns whether two values, which the caller keeps, are equal. Gives up on
/// kinds of objects it does not know.
pub(super) fn equal() -> Body {
    let left = Parts {
        value: 0,
        object: 2,
        name: 3,
        len: 4,
    };
    let right = Parts {
        value: 1,
        object: 5,
        name: 6,
        len: 7,
    };
    let (kind, at, next) = (8, 9, 10);
    let mut f = Body::new(2, [(8, ValType::I32), (1, ValType::I64)]);
    f.instruction(&I::Loop(EMPTY));
    push(
        &mut f,
        &[
            I::LocalGet(left.value),
            I::LocalGet(right.value),
            I::I64Eq,
            I::If(EMPTY),
            I::I32Const(1),
            I::Return,
            I::End,
        ],
    );
    return_for_immediates(&mut f, left.value, right.value);
    for parts in [left, right] {
        address(&mut f, parts.value);
        push(
            &mut f,
            &[
                I::LocalTee(parts.object),
                I::I32Load(mem0(0, 2)),
                I::I32Const(INLINE_KIND),
                I::I32And,
                I::LocalSet(parts.name),
            ],
        );
    }
    return_for_texts(&mut f, left, right);
    return_for_wide(&mut f, left, right);
    for parts in [left, right] {
        push(&mut f, &[I::LocalGet(parts.name), I::LocalSet(kind)]);
        find_fields(&mut f, parts, kind);
    }
    return_for_shapes(&mut f, left, right);
    count_words(&mut f, left, right, [kind, at]);
    charge_items(&mut f, left.len);
    push(&mut f, &[I::I32Const(0), I::LocalSet(at)]);
    return_for_fields(&mut f, left, right, at, next);
    push(&mut f, &[I::Br(0), I::End, I::Unreachable, I::End]);
    f
}

/// Returns the answer unless both objects have the same name and as many fields,
/// one at least.
fn return_for_shapes(f: &mut Body, left: Parts, right: Parts) {
    push(
        f,
        &[
            I::LocalGet(left.name),
            I::LocalGet(right.name),
            I::I32Ne,
            I::If(EMPTY),
            // the same fields in another order are equal too
            I::LocalGet(left.name),
            I::LocalGet(right.name),
            I::I32And,
            I::I32Const(i32::MIN),
            I::I32And,
            I::If(EMPTY),
        ],
    );
    give_up(f, I::I32Const(0));
    push(
        f,
        &[
            I::End,
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(left.len),
            I::LocalGet(right.len),
            I::I32Ne,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(left.len),
            I::I32Eqz,
            I::If(EMPTY),
            I::I32Const(1),
            I::Return,
            I::End,
        ],
    );
}

/// Compares the fields of all items when both objects are flat lists. Gives up
/// when the items of only one have an object each, or the others other headers.
/// Clobbers `lists`.
fn count_words(f: &mut Body, left: Parts, right: Parts, lists: [u32; 2]) {
    push(
        f,
        &[
            I::LocalGet(left.name),
            I::I32Const(TAG_LIST.raw().cast_signed()),
            I::I32Eq,
            I::If(EMPTY),
        ],
    );
    for (parts, list) in [left, right].into_iter().zip(lists) {
        address(f, parts.value);
        f.instruction(&I::LocalSet(list));
    }
    let [a, b] = lists;
    push(f, &is_flat(a));
    push(f, &is_flat(b));
    push(f, &[I::I32Or, I::If(EMPTY)]);
    push(f, &is_flat(a));
    push(f, &is_flat(b));
    f.instruction(&I::I32And);
    has_same_items(f, a, b);
    push(f, &[I::I32And, I::I32Eqz, I::If(EMPTY)]);
    give_up(f, I::I32Const(0));
    f.instruction(&I::End);
    for parts in [left, right] {
        push(
            f,
            &[
                I::LocalGet(parts.object),
                I::I32Const((FIRST_ITEM - FIRST_SLOT) as i32),
                I::I32Add,
                I::LocalSet(parts.object),
            ],
        );
    }
    push(
        f,
        &[
            I::LocalGet(left.len),
            I::LocalGet(a),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Mul,
            I::LocalSet(left.len),
            I::End,
            I::End,
        ],
    );
}

/// Returns `false` when two fields but the last ones differ. The last ones take
/// the place of the values, so a long chain needs no stack.
fn return_for_fields(f: &mut Body, left: Parts, right: Parts, at: u32, next: u32) {
    let field = |parts: Parts, offset: u64| {
        [
            I::LocalGet(parts.object),
            I::LocalGet(at),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(offset, 3)),
        ]
    };
    push(
        f,
        &[
            I::Block(EMPTY),
            I::Loop(EMPTY),
            I::LocalGet(at),
            I::I32Const(1),
            I::I32Add,
            I::LocalTee(at),
            I::LocalGet(left.len),
            I::I32Eq,
            I::BrIf(1),
        ],
    );
    push(f, &field(left, FIRST_SLOT - 8));
    f.instruction(&I::LocalTee(next));
    push(f, &field(right, FIRST_SLOT - 8));
    push(
        f,
        &[
            I::I64Eq,
            I::BrIf(0),
            I::GlobalGet(GL_STACK_BUDGET),
            I::I32Const(1),
            I::I32Sub,
            I::GlobalSet(GL_STACK_BUDGET),
            I::GlobalGet(GL_STACK_BUDGET),
            I::I32Const(0),
            I::I32LtS,
            I::If(EMPTY),
        ],
    );
    give_up(f, I::I32Const(0));
    push(f, &[I::End, I::LocalGet(next)]);
    push(f, &field(right, FIRST_SLOT - 8));
    push(
        f,
        &[
            I::Call(FN_EQUAL),
            I::GlobalGet(GL_STACK_BUDGET),
            I::I32Const(1),
            I::I32Add,
            I::GlobalSet(GL_STACK_BUDGET),
            I::GlobalGet(GL_BAILOUT_CODE),
            I::I32Eqz,
            I::I32And,
            I::BrIf(0),
            I::I32Const(0),
            I::Return,
            I::End,
            I::End,
        ],
    );
    push(f, &field(left, FIRST_SLOT - 8));
    push(f, &field(right, FIRST_SLOT - 8));
    push(f, &[I::LocalSet(right.value), I::LocalSet(left.value)]);
}

/// Leaves whether the local `value` has `tag`.
pub(super) fn has_tag(f: &mut Body, value: u32, tag: u64) {
    push(
        f,
        &[
            I::LocalGet(value),
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(((TAG_MASK >> TAG_SHIFT) | tag).cast_signed()),
            I::I64Eq,
        ],
    );
}

/// Returns the answer for two different words unless both are pointers.
fn return_for_immediates(f: &mut Body, left: u32, right: u32) {
    has_tag(f, left, TAG_PTR);
    has_tag(f, right, TAG_PTR);
    push(f, &[I::I32And, I::I32Eqz, I::If(EMPTY)]);
    // numbers of other sizes and pointers beside constants are rare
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
    push(f, &[I::I32And, I::If(EMPTY)]);
    let float = |value| [I::LocalGet(value), I::F64ReinterpretI64];
    push(f, &float(left));
    push(f, &float(right));
    f.instruction(&I::F64Eq);
    for value in [left, right] {
        push(f, &float(value));
        push(f, &float(value));
        f.instruction(&I::F64Ne);
    }
    push(f, &[I::I32And, I::I32Or, I::Return, I::End]);
    for tag in [TAG_INT, TAG_BOOL, TAG_NOMINAL] {
        has_tag(f, left, tag);
        has_tag(f, right, tag);
        push(
            f,
            &[I::I32And, I::If(EMPTY), I::I32Const(0), I::Return, I::End],
        );
    }
    // other sizes: the bits above the number tell which
    has_tag(f, left, TAG_SMALL_NUM);
    push(
        f,
        &[
            I::LocalGet(left),
            I::LocalGet(right),
            I::I64Xor,
            I::I64Const(32),
            I::I64ShrU,
            I::I64Eqz,
            I::I32And,
            I::LocalGet(left),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Const((FlatVal::from_float32(0.0).raw() >> 32).cast_signed()),
            I::I64Ne,
            I::I32And,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
        ],
    );
    // a constructor without fields and one that has some
    for (constant, pointer) in [(left, right), (right, left)] {
        has_tag(f, constant, TAG_NOMINAL);
        has_tag(f, pointer, TAG_PTR);
        push(f, &[I::I32And, I::If(EMPTY)]);
        address(f, pointer);
        push(
            f,
            &[
                I::I32Load(mem0(0, 2)),
                I::I32Const(INLINE_KIND),
                I::I32And,
                I::I32Const(i32::from(OBJ_TAGGED)),
                I::I32Eq,
            ],
        );
        address(f, pointer);
        push(
            f,
            &[
                I::I32Load16U(mem0(SLOTS, 1)),
                I::I32Const(0),
                I::I32Ne,
                I::I32And,
                I::If(EMPTY),
                I::I32Const(0),
                I::Return,
                I::End,
                I::End,
            ],
        );
    }
    give_up(f, I::I32Const(0));
    f.instruction(&I::End);
}

/// Returns the answer for two strings or two of `BigInt`, with the kinds of the
/// objects in `name`.
fn return_for_texts(f: &mut Body, left: Parts, right: Parts) {
    push(
        f,
        &[I::LocalGet(left.name), I::LocalGet(right.name), I::I32Eq],
    );
    for kind in [OBJ_STRING, OBJ_BIGINT] {
        push(
            f,
            &[
                I::LocalGet(left.name),
                I::I32Const(i32::from(kind)),
                I::I32Eq,
            ],
        );
    }
    push(
        f,
        &[I::I32Or, I::I32And, I::If(EMPTY), I::I32Const(op::ORDER)],
    );
    push_texts(f, left.object, right.object);
    push(f, &[I::Call(IMP_TEXT), I::I32Eqz, I::Return, I::End]);
}

fn return_for_wide(f: &mut Body, left: Parts, right: Parts) {
    is_wide_kind(f, left.name);
    push(
        f,
        &[
            I::LocalGet(left.name),
            I::LocalGet(right.name),
            I::I32Eq,
            I::I32And,
            I::If(EMPTY),
            I::LocalGet(left.object),
            I::I64Load(mem0(AUX, 3)),
            I::LocalGet(right.object),
            I::I64Load(mem0(AUX, 3)),
            I::I64Eq,
            I::Return,
            I::End,
        ],
    );
}

/// [`find_fields`] of a slice.
fn find_items(f: &mut Body, parts: Parts) {
    let Parts {
        value,
        object,
        name,
        len,
    } = parts;
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load(mem0(FIRST_SLOT + 8, 2)),
            I::LocalSet(len),
            // the items before the first one
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(3),
            I::I32Shl,
            I::LocalGet(object),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(value),
        ],
    );
    address(f, value);
    push(
        f,
        &[
            I::LocalTee(object),
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Ne,
        ],
    );
    push(f, &is_flat(object));
    push(f, &[I::I32Eqz, I::I32And, I::If(EMPTY)]);
    give_up(f, I::I32Const(0));
    f.instruction(&I::End);
    push(f, &is_flat(object));
    push(
        f,
        &[
            I::If(NUMBER),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::Else,
            I::I32Const(1),
            I::End,
            I::I32Mul,
            I::LocalGet(object),
            I::I32Add,
            I::LocalSet(object),
            I::I32Const(TAG_LIST.raw().cast_signed()),
            I::LocalSet(name),
        ],
    );
}

/// Finds the fields of a constructor, a list or a record of the given `kind`.
/// The first is a header after the address `object`. For a list, `value` points to
/// the object with its items then.
fn find_fields(f: &mut Body, parts: Parts, kind: u32) {
    let Parts {
        object, name, len, ..
    } = parts;
    let is_kind = |wanted| {
        [
            I::LocalGet(kind),
            I::I32Const(i32::from(wanted)),
            I::I32Eq,
            I::If(EMPTY),
        ]
    };
    push(f, &is_kind(OBJ_LIST_SLICE));
    find_items(f, parts);
    f.instruction(&I::Else);
    push(
        f,
        &[
            I::LocalGet(kind),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Eq,
            I::LocalGet(kind),
            I::I32Const(i32::from(OBJ_FLAT_LIST)),
            I::I32Eq,
            I::I32Or,
            I::If(EMPTY),
            I::I32Const(TAG_LIST.raw().cast_signed()),
            I::LocalSet(name),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalSet(len),
            I::Else,
        ],
    );
    push(f, &is_kind(OBJ_TAGGED));
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalTee(name),
            I::I32Const(TagId::intern(UTF16_RECORD).raw().cast_signed()),
            I::I32Eq,
            I::If(EMPTY),
        ],
    );
    give_up(f, I::I32Const(0));
    push(
        f,
        &[
            I::End,
            I::LocalGet(object),
            I::I32Load16U(mem0(META, 1)),
            I::LocalSet(len),
            I::Else,
        ],
    );
    push(f, &is_kind(OBJ_RECORD));
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            // no tag has this bit
            I::I32Const(i32::MIN),
            I::I32Or,
            I::LocalSet(name),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::LocalSet(len),
            I::Else,
        ],
    );
    give_up(f, I::I32Const(0));
    push(f, &[I::End, I::End, I::End, I::End]);
}
