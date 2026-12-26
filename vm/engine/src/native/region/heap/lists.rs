//! Joining lists, adding items to new ones and leaving items out.

use flick_vm_core::flat::native_objects::LISTED_WORDS;
use flick_vm_core::flat::{
    HEADER_WORDS, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_ORDINARY_TAG, OBJ_LIST_SLICE, OBJ_TAGGED,
    TAG_LIST, pack_word0, pack_word1,
};
use wasm_encoder::{BlockType, Function, Instruction as I, ValType};

use super::super::arena::mem0;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::TAG_INT;
use super::counts::{COUNT, NEW_POINTER, address, drop, dup, is_new, push};
use super::emit::{AUX, FIRST_SLOT, META, SLOTS, bail_if, emit_has_tag, emit_view_of, set_slot};
use super::objects::{expect_pointer, give_up};
use super::patterns::emit_rest;
use super::strings::emit_return_after_bailout;
use super::{FN_ALLOC, FN_APPEND, FN_RELEASE};

const EMPTY: BlockType = BlockType::Empty;
/// The words of a block, in the second word of its object.
const CAP: u64 = 12;

/// The largest size of a block that has one of half the distance to the size
/// before it.
const HALVED: i32 = 512;

/// Puts the address of the first item of the list in the local `list` into
/// `first` and their count into `len`. The object with the items goes to
/// `object`. Clobbers `items`.
fn find_items(f: &mut Function, list: u32, object: u32, first: u32, len: u32, items: u32) {
    let is_slice = [
        I::LocalGet(object),
        I::I32Load8U(mem0(0, 0)),
        I::I32Const(i32::from(OBJ_LIST_SLICE)),
        I::I32Eq,
    ];
    expect_pointer(f, list, object, I::I64Const(0));
    push(
        f,
        &[
            I::I32Const(0),
            I::LocalSet(first),
            I::I32Const(-1),
            I::LocalSet(len),
        ],
    );
    push(f, &is_slice);
    push(
        f,
        &[
            I::If(EMPTY),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(3),
            I::I32Shl,
            I::LocalSet(first),
            I::LocalGet(object),
            I::I32Load(mem0(FIRST_SLOT + 8, 2)),
            I::LocalSet(len),
            I::LocalGet(object),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(items),
        ],
    );
    expect_pointer(f, items, object, I::I64Const(0));
    push(
        f,
        &[
            I::End,
            I::LocalGet(object),
            I::I32Load16U(mem0(0, 1)),
            I::I32Const(0xFF | i32::from(OBJ_FLAG_COLD_PAYLOAD) << 8),
            I::I32And,
            I::I32Const(i32::from(OBJ_TAGGED)),
            I::I32Ne,
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(TAG_LIST.raw().cast_signed()),
            I::I32Ne,
            I::I32Or,
            I::If(EMPTY),
        ],
    );
    give_up(f, I::I64Const(0));
    push(
        f,
        &[
            I::End,
            I::LocalGet(len),
            I::I32Const(-1),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::LocalSet(len),
            I::End,
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(first),
            I::I32Add,
            I::LocalSet(first),
        ],
    );
}

/// Copies `len` items from the address `from` to `to`, and leaves both after the
/// last. Clobbers `len`, `item` and `object`.
fn copy_items(f: &mut Function, from: u32, to: u32, len: u32, item: u32, object: u32) {
    push(
        f,
        &[
            I::Block(EMPTY),
            I::Loop(EMPTY),
            I::LocalGet(len),
            I::I32Eqz,
            I::BrIf(1),
            I::LocalGet(to),
            I::LocalGet(from),
            I::I64Load(mem0(0, 3)),
            I::LocalTee(item),
            I::I64Store(mem0(0, 3)),
        ],
    );
    dup(f, item, object);
    for (local, step) in [(from, 8), (to, 8), (len, -1)] {
        push(
            f,
            &[
                I::LocalGet(local),
                I::I32Const(step),
                I::I32Add,
                I::LocalSet(local),
            ],
        );
    }
    push(f, &[I::Br(0), I::End, I::End]);
}

/// Rounds the local `words` up to the size of a block: `FlatHeap::rounded_words`
/// for the sizes that have a list. Clobbers `power`.
fn round_up(f: &mut Function, words: u32, power: u32) {
    push(
        f,
        &[
            I::LocalGet(words),
            I::I32Const(LISTED_WORDS.0 as i32),
            I::I32GtU,
            I::If(EMPTY),
            // the next power of two
            I::I32Const(1),
            I::I32Const(32),
            I::LocalGet(words),
            I::I32Const(1),
            I::I32Sub,
            I::I32Clz,
            I::I32Sub,
            I::I32Shl,
            I::LocalSet(power),
            // or the size halfway to it
            I::LocalGet(power),
            I::I32Const(2),
            I::I32ShrU,
            I::I32Const(3),
            I::I32Mul,
            I::LocalGet(power),
            I::LocalGet(words),
            I::LocalGet(power),
            I::I32Const(2),
            I::I32ShrU,
            I::I32Const(3),
            I::I32Mul,
            I::I32LeU,
            I::LocalGet(power),
            I::I32Const(HALVED),
            I::I32LeU,
            I::I32And,
            I::Select,
            I::LocalSet(words),
            I::End,
        ],
    );
}

/// Makes a list with room for `total` items, which are not there yet. Its
/// address goes to `object`. Rounds up `words`, the size it needs, and clobbers
/// `scratch`.
fn emit_new(f: &mut Function, object: u32, words: u32, total: u32, scratch: u32) {
    round_up(f, words, scratch);
    push(
        f,
        &[
            I::LocalGet(words),
            I::Call(FN_ALLOC),
            I::LocalTee(object),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::LocalGet(total),
            I::I64ExtendI32U,
            I::I64Const(16),
            I::I64Shl,
            I::I64Const(pack_word0(OBJ_TAGGED, OBJ_FLAG_ORDINARY_TAG, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(0, 3)),
            I::LocalGet(object),
            I::LocalGet(words),
            I::LocalGet(total),
            I::I32Const(16),
            I::I32Shl,
            I::I32Or,
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Const(pack_word1(TAG_LIST.raw(), 0, 0).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(AUX, 3)),
        ],
    );
}

/// Takes two lists and returns the items of both. They are added to the first
/// one when it is new and nothing else has it.
pub(super) fn append() -> Function {
    let (left, right) = (0, 1);
    let (object, left_first, left_len, right_first, right_len) = (2, 3, 4, 5, 6);
    let (to, total, words, scratch, count) = (7, 8, 9, 10, 11);
    let item = 12;
    let mut f = Function::new([(10, ValType::I32), (1, ValType::I64)]);
    find_items(&mut f, right, object, right_first, right_len, item);
    find_items(&mut f, left, object, left_first, left_len, item);
    for (len, empty, other) in [(right_len, right, left), (left_len, left, right)] {
        push(&mut f, &[I::LocalGet(len), I::I32Eqz, I::If(EMPTY)]);
        drop(&mut f, empty, scratch, count);
        push(&mut f, &[I::LocalGet(other), I::Return, I::End]);
    }
    push(
        &mut f,
        &[
            I::LocalGet(left_len),
            I::LocalGet(right_len),
            I::I32Add,
            I::LocalTee(total),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );

    // nothing else has the first list
    is_new(&mut f, left);
    f.instruction(&I::If(BlockType::Result(ValType::I32)));
    address(&mut f, left);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Eq,
            I::LocalGet(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Eq,
            I::I32And,
            I::Else,
            I::I32Const(0),
            I::End,
            I::If(EMPTY),
        ],
    );
    make_room(&mut f, object, words, to, scratch);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(left_len),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(to),
        ],
    );
    copy_items(&mut f, right_first, to, right_len, item, scratch);
    set_len(&mut f, object, total);
    drop(&mut f, right, scratch, count);
    push_pointer_to(&mut f, object);
    push(&mut f, &[I::Return, I::End]);

    emit_new(&mut f, object, words, total, scratch);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalSet(to),
        ],
    );
    copy_items(&mut f, left_first, to, left_len, item, scratch);
    copy_items(&mut f, right_first, to, right_len, item, scratch);
    drop(&mut f, left, scratch, count);
    drop(&mut f, right, scratch, count);
    push_pointer_to(&mut f, object);
    f.instruction(&I::End);
    f
}

/// Adds an item to a list that nothing else has, and returns the list.
pub(super) fn add() -> Function {
    let (list, item) = (0, 1);
    let (object, len, words, bigger, scratch) = (2, 3, 4, 5, 6);
    let mut f = Function::new([(5, ValType::I32)]);
    address(&mut f, list);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(1),
            I::I32Add,
            I::LocalTee(len),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    make_room(&mut f, object, words, bigger, scratch);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::LocalGet(len),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalGet(item),
            // the length counts the item already
            I::I64Store(mem0(FIRST_SLOT - 8, 3)),
        ],
    );
    set_len(&mut f, object, len);
    push_pointer_to(&mut f, object);
    f.instruction(&I::End);
    f
}

fn set_len(f: &mut Function, object: u32, len: u32) {
    for at in [SLOTS, META] {
        push(
            f,
            &[
                I::LocalGet(object),
                I::LocalGet(len),
                I::I32Store16(mem0(at, 1)),
            ],
        );
    }
}

/// Leaves a pointer to the new object at the address in the local `object`.
fn push_pointer_to(f: &mut Function, object: u32) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Const(NEW_POINTER),
            I::I64Or,
        ],
    );
}

/// Moves the list at `object`, which nothing else has, to a larger block unless
/// its own has `words` of them. The new one has room for as many items again, so
/// a list that grows is not copied each time. Clobbers the locals after `object`.
fn make_room(f: &mut Function, object: u32, words: u32, bigger: u32, scratch: u32) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load16U(mem0(CAP, 1)),
            I::LocalGet(words),
            I::I32LtU,
            I::If(EMPTY),
            I::LocalGet(words),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Add,
            I::LocalTee(scratch),
            I::LocalGet(words),
            I::LocalGet(scratch),
            I::I32Const(LISTED_WORDS.1 as i32),
            I::I32LeU,
            I::Select,
            I::LocalSet(words),
        ],
    );
    round_up(f, words, scratch);
    push(
        f,
        &[
            I::LocalGet(words),
            I::Call(FN_ALLOC),
            I::LocalTee(bigger),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            // the first word tells the count of items and that of pointers, one
            I::LocalGet(bigger),
            I::LocalGet(object),
            I::I64Load(mem0(0, 3)),
            I::I64Store(mem0(0, 3)),
            I::LocalGet(bigger),
            I::I32Const(TAG_LIST.raw().cast_signed()),
            I::I32Store(mem0(AUX, 2)),
            I::LocalGet(bigger),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            },
            // the items are in the new block now
            I::LocalGet(object),
            I::I32Const(0),
            I::I32Store16(mem0(SLOTS, 1)),
            I::LocalGet(object),
            I::Call(FN_RELEASE),
            I::LocalGet(bigger),
            I::LocalSet(object),
            I::End,
        ],
    );
}

/// `left ++ right`.
pub(super) fn emit_append(em: &mut FnEmitter<'_, '_>, dst: usize, left: usize, right: usize) {
    let (left, right) = (em.slot(left), em.slot(right));
    push_ops(
        em,
        &[I::LocalGet(left), I::LocalGet(right), I::Call(FN_APPEND)],
    );
    set_slot(em, dst);
    emit_return_after_bailout(em);
}

/// `List.drop count list`.
pub(super) fn emit_rest_of(em: &mut FnEmitter<'_, '_>, dst: usize, count: usize, list: usize) {
    let (count, list, items, place) = (em.slot(count), em.slot(list), em.s_i64_0, em.s_i64_1);
    let (first, len) = (em.s_i32_2, em.s_i32_3);
    em.f.instruction(&I::LocalGet(count));
    emit_has_tag(em, TAG_INT);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
    em.f.instruction(&I::LocalGet(list));
    emit_view_of(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_2),
            I::LocalSet(items),
            // at least none of them and at most all
            I::LocalGet(count),
            I::I32WrapI64,
            I::LocalTee(em.s_i32_0),
            I::I32Const(0),
            I::LocalGet(em.s_i32_0),
            I::I32Const(0),
            I::I32GtS,
            I::Select,
            I::LocalTee(em.s_i32_0),
            I::LocalGet(len),
            I::LocalGet(em.s_i32_0),
            I::LocalGet(len),
            I::I32LtU,
            I::Select,
            I::LocalTee(em.s_i32_0),
            I::LocalGet(first),
            I::I32Add,
            I::I64ExtendI32U,
            I::LocalGet(len),
            I::LocalGet(em.s_i32_0),
            I::I32Sub,
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Or,
            I::LocalSet(place),
        ],
    );
    emit_rest(em, items, place);
    em.drop_value(list);
    em.f.instruction(&I::LocalGet(items));
    set_slot(em, dst);
}
