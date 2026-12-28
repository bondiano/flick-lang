//! Joining lists, adding items to new ones and leaving items out.

use flick_vm_core::flat::{
    EXACT_WORDS, HEADER_WORDS, ITEM_HEADER_WORDS, OBJ_LIST, OBJ_LIST_SLICE, pack_word0,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::counts::{COUNT, NEW_POINTER, address, charge_items, drop, dup, is_new, push};
use super::emit::{AUX, FIRST_SLOT, SLOTS, set_slot};
use super::flat_items::{FIRST_ITEM, has_same_items, is_flat};
use super::objects::{expect_pointer, find_cap, give_up};
use super::strings::emit_return_after_bailout;
use super::{
    FN_ADD, FN_ALLOC, FN_APPEND, FN_BOX, FN_FITS, FN_ITEM, FN_RELEASE, FN_SPLIT, FN_START,
};

const EMPTY: BlockType = BlockType::Empty;
/// Puts the address of the object with the items of the list in the local `list`
/// into `object`, the index of the first of them into `first` and their count
/// into `len`. Clobbers `items`.
fn find_items(f: &mut Body, list: u32, object: u32, first: u32, len: u32, items: u32) {
    expect_pointer(f, list, object, I::I64Const(0));
    push(
        f,
        &[
            I::I32Const(0),
            I::LocalSet(first),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalSet(len),
            I::LocalGet(object),
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_LIST_SLICE)),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(len),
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
    f.instruction(&I::End);
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Ne,
        ],
    );
    push(f, &is_flat(object));
    push(f, &[I::I32Eqz, I::I32And, I::If(EMPTY)]);
    give_up(f, I::I64Const(0));
    f.instruction(&I::End);
}

/// The locals that tell where the items of a list are.
#[derive(Clone, Copy)]
struct Items {
    list: u32,
    object: u32,
    first: u32,
    len: u32,
}

/// Puts the words of an item of the list at `object` into `stride`.
fn find_stride(f: &mut Body, object: u32, stride: u32) {
    push(f, &is_flat(object));
    push(
        f,
        &[
            I::If(BlockType::Result(ValType::I32)),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::Else,
            I::I32Const(1),
            I::End,
            I::LocalSet(stride),
        ],
    );
}

/// Leaves the count of words between the header of the list at `object` and its
/// first item.
fn push_words_before(f: &mut Body, object: u32) {
    push(f, &is_flat(object));
    push(f, &[I::I32Const(1), I::I32Shl]);
}

/// Leaves the address of the item `at` of the list at `object`.
fn push_item(f: &mut Body, object: u32, stride: u32, at: u32) {
    push_words_before(f, object);
    push(
        f,
        &[
            I::LocalGet(at),
            I::LocalGet(stride),
            I::I32Mul,
            I::I32Add,
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::I32Const(3),
            I::I32Shl,
            I::LocalGet(object),
            I::I32Add,
        ],
    );
}

/// Copies `len` values from the address `from` to `to`, and leaves both after the
/// last. Clobbers `len`, `item` and `object`.
fn copy_items(f: &mut Body, from: u32, to: u32, len: u32, item: u32, object: u32) {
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

/// Rounds the local `words` up to a size of blocks: `block_size`. Clobbers
/// `power`.
pub(super) fn round_up(f: &mut Body, words: u32, power: u32) {
    let halfway = [
        I::LocalGet(power),
        I::I32Const(2),
        I::I32ShrU,
        I::I32Const(3),
        I::I32Mul,
    ];
    push(
        f,
        &[
            I::LocalGet(words),
            I::I32Const(EXACT_WORDS as i32),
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
        ],
    );
    push(f, &halfway);
    push(f, &[I::LocalGet(power), I::LocalGet(words)]);
    push(f, &halfway);
    push(f, &[I::I32LeU, I::Select, I::LocalSet(words), I::End]);
}

/// Takes a block of the size `words`, whose address goes to `object`, or
/// returns.
fn take_block(f: &mut Body, object: u32, words: u32) {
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
        ],
    );
}

/// Makes a list without items, whose address goes to `object`, or returns.
pub(super) fn emit_new_empty(f: &mut Body, object: u32) {
    push(f, &[I::I32Const(HEADER_WORDS as i32), I::LocalSet(object)]);
    take_block(f, object, object);
    push(
        f,
        &[
            I::LocalGet(object),
            I::I64Const(pack_word0(OBJ_LIST, 0, 0, 1).cast_signed()),
            I::I64Store(mem0(0, 3)),
            I::LocalGet(object),
            I::I32Const(0),
            I::I32Store(mem0(AUX, 2)),
        ],
    );
}

/// Takes two lists and returns the items of both. They are added to the first
/// one when it is new and nothing else has it, or else to a copy of it.
pub(super) fn append() -> Body {
    let (left, right) = (0, 1);
    let [a, b] = [(left, 2), (right, 5)].map(|(list, at)| Items {
        list,
        object: at,
        first: at + 1,
        len: at + 2,
    });
    let (to, from, words, scratch, count, stride) = (8, 9, 10, 11, 12, 13);
    let item = 14;
    let mut f = Body::new(2, [(12, ValType::I32), (1, ValType::I64)]);
    find_items(&mut f, right, b.object, b.first, b.len, item);
    find_items(&mut f, left, a.object, a.first, a.len, item);
    for (empty, other) in [(b, left), (a, right)] {
        push(&mut f, &[I::LocalGet(empty.len), I::I32Eqz, I::If(EMPTY)]);
        drop(&mut f, empty.list, scratch, count);
        push(&mut f, &[I::LocalGet(other), I::Return, I::End]);
    }
    find_stride(&mut f, a.object, stride);
    push_words_before(&mut f, a.object);
    push(
        &mut f,
        &[
            I::LocalGet(a.len),
            I::LocalGet(b.len),
            I::I32Add,
            I::LocalGet(stride),
            I::I32Mul,
            I::I32Add,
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
            I::LocalGet(a.object),
            I::I32Eq,
            I::LocalGet(a.object),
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
    make_room(&mut f, a.object, words, to, [scratch, count]);
    f.instruction(&I::Else);
    copy_list(&mut f, a, stride, [to, from, words, scratch, count], item);
    f.instruction(&I::End);

    has_same_layout(&mut f, a.object, b.object);
    f.instruction(&I::If(EMPTY));
    push_item(&mut f, a.object, stride, a.len);
    f.instruction(&I::LocalSet(to));
    push_item(&mut f, b.object, stride, b.first);
    f.instruction(&I::LocalSet(from));
    push(
        &mut f,
        &[
            I::LocalGet(a.len),
            I::LocalGet(b.len),
            I::I32Add,
            I::LocalSet(a.len),
            I::LocalGet(b.len),
            I::LocalGet(stride),
            I::I32Mul,
            I::LocalSet(count),
        ],
    );
    charge_items(&mut f, count);
    copy_items(&mut f, from, to, count, item, scratch);
    set_len(&mut f, a.object, a.len);
    push_pointer_to(&mut f, a.object);
    push(&mut f, &[I::LocalSet(left), I::Else]);
    charge_items(&mut f, b.len);
    // a larger block has no length yet
    set_len(&mut f, a.object, a.len);
    push_pointer_to(&mut f, a.object);
    push(&mut f, &[I::LocalSet(left)]);
    add_each(&mut f, left, b, [item, scratch]);
    f.instruction(&I::End);
    drop(&mut f, right, scratch, count);
    push(&mut f, &[I::LocalGet(left), I::End]);
    f
}

/// Adds the items at `from` to the list in the local `list`, one after another.
fn add_each(f: &mut Body, list: u32, from: Items, [item, scratch]: [u32; 2]) {
    push(
        f,
        &[
            I::Block(EMPTY),
            I::Loop(EMPTY),
            I::LocalGet(from.len),
            I::I32Eqz,
            I::BrIf(1),
        ],
    );
    push(f, &is_flat(from.object));
    push(
        f,
        &[
            I::If(EMPTY),
            I::LocalGet(from.object),
            I::LocalGet(from.first),
            I::I32Const(0),
            I::Call(FN_ITEM),
            I::LocalTee(item),
            I::I64Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::Else,
            I::LocalGet(from.object),
            I::LocalGet(from.first),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(item),
        ],
    );
    dup(f, item, scratch);
    push(
        f,
        &[
            I::End,
            I::LocalGet(list),
            I::LocalGet(item),
            I::Call(FN_ADD),
            I::LocalTee(list),
            I::I64Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
        ],
    );
    for (local, step) in [(from.first, 1), (from.len, -1)] {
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

/// Leaves whether the lists at `left` and `right` have the same words for the
/// same items.
fn has_same_layout(f: &mut Body, left: u32, right: u32) {
    push(f, &is_flat(left));
    push(f, &is_flat(right));
    push(f, &[I::I32And, I::If(BlockType::Result(ValType::I32))]);
    has_same_items(f, left, right);
    f.instruction(&I::Else);
    push(f, &is_flat(left));
    push(f, &is_flat(right));
    push(f, &[I::I32Or, I::I32Eqz, I::End]);
}

/// Replaces the items `from`, which something else has too, by a copy in a new
/// list with a block of the size `words`, at the address that goes to
/// `from.object`.
fn copy_list(f: &mut Body, from: Items, stride: u32, scratch: [u32; 5], item: u32) {
    let [to, at, words, object, count] = scratch;
    round_up(f, words, object);
    take_block(f, to, words);
    push(
        f,
        &[
            I::LocalGet(to),
            // the kind and the words of an item
            I::LocalGet(from.object),
            I::I64Load32U(mem0(0, 2)),
            I::I64Const(pack_word0(0, 0, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(0, 3)),
        ],
    );
    set_len(f, to, from.len);
    push(f, &is_flat(from.object));
    f.instruction(&I::If(EMPTY));
    for offset in [FIRST_SLOT, FIRST_SLOT + 8] {
        push(
            f,
            &[
                I::LocalGet(to),
                I::LocalGet(from.object),
                I::I64Load(mem0(offset, 3)),
                I::I64Store(mem0(offset, 3)),
            ],
        );
    }
    f.instruction(&I::End);
    push_item(f, from.object, stride, from.first);
    push(
        f,
        &[
            I::LocalSet(at),
            I::LocalGet(from.len),
            I::LocalGet(stride),
            I::I32Mul,
            I::LocalSet(count),
            I::LocalGet(to),
            I::LocalSet(from.object),
            I::I32Const(0),
            I::LocalSet(from.first),
        ],
    );
    charge_items(f, count);
    push_item(f, from.object, stride, from.first);
    f.instruction(&I::LocalSet(to));
    copy_items(f, at, to, count, item, object);
    drop(f, from.list, object, count);
}

/// Adds an item to a list that nothing else has, and returns the list.
pub(super) fn add() -> Body {
    let (list, item) = (0, 1);
    let (object, len, words, bigger, scratch, used) = (2, 3, 4, 5, 6, 7);
    let mut f = Body::new(2, [(6, ValType::I32)]);
    address(&mut f, list);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalTee(len),
            I::I32Eqz,
        ],
    );
    // the first item tells the layout
    push(&mut f, &is_flat(object));
    push(
        &mut f,
        &[
            I::I32Eqz,
            I::I32And,
            I::If(EMPTY),
            I::LocalGet(item),
            I::I32Const(1),
            I::Call(FN_START),
            I::LocalTee(bigger),
            I::If(EMPTY),
            I::LocalGet(object),
            I::Call(FN_RELEASE),
            I::LocalGet(bigger),
            I::LocalSet(object),
            I::End,
            I::End,
        ],
    );
    add_to_flat(&mut f, item, object, len, [words, bigger, scratch, used]);
    push(
        &mut f,
        &[
            I::LocalGet(len),
            I::I32Const(1),
            I::I32Add,
            I::LocalTee(len),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    make_room(&mut f, object, words, bigger, [scratch, used]);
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

/// Returns the list at `object` with the local `item` added when it is flat and
/// the item fits. Otherwise the list is ordinary after this.
fn add_to_flat(f: &mut Body, item: u32, object: u32, len: u32, scratch: [u32; 4]) {
    let [words, bigger, scratch, used] = scratch;
    push(f, &is_flat(object));
    push(
        f,
        &[
            I::If(EMPTY),
            I::LocalGet(item),
            I::LocalGet(object),
            I::Call(FN_FITS),
            I::If(EMPTY),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::LocalGet(len),
            I::I32Const(1),
            I::I32Add,
            I::I32Mul,
            I::I32Const((HEADER_WORDS + ITEM_HEADER_WORDS) as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    make_room(f, object, words, bigger, [scratch, used]);
    push(
        f,
        &[
            I::LocalGet(item),
            I::LocalGet(object),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::LocalGet(len),
            I::I32Mul,
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I32Const(FIRST_ITEM as i32),
            I::I32Add,
            I::Call(FN_SPLIT),
            I::LocalGet(len),
            I::I32Const(1),
            I::I32Add,
            I::LocalSet(len),
        ],
    );
    set_len(f, object, len);
    push_pointer_to(f, object);
    push(
        f,
        &[
            I::Return,
            I::End,
            I::LocalGet(object),
            I::Call(FN_BOX),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::End,
        ],
    );
}

pub(super) fn set_len(f: &mut Body, object: u32, len: u32) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::LocalGet(len),
            I::I32Store(mem0(AUX, 2)),
        ],
    );
}

/// Leaves a pointer to the new object at the address in the local `object`.
pub(super) fn push_pointer_to(f: &mut Body, object: u32) {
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
/// a list that grows is not copied each time. The caller sets its length.
/// Clobbers the locals after `object`.
fn make_room(f: &mut Body, object: u32, words: u32, bigger: u32, [scratch, used]: [u32; 2]) {
    find_cap(f, object, scratch);
    push(
        f,
        &[
            I::LocalGet(scratch),
            I::LocalGet(words),
            I::I32LtU,
            I::If(EMPTY),
        ],
    );
    find_stride(f, object, used);
    push_words_before(f, object);
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalGet(used),
            I::I32Mul,
            I::I32Add,
            I::LocalTee(used),
            I::LocalGet(words),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    round_up(f, words, scratch);
    take_block(f, bigger, words);
    push(
        f,
        &[
            // the first word tells the layout and the count of pointers, one
            I::LocalGet(bigger),
            I::LocalGet(object),
            I::I64Load(mem0(0, 3)),
            I::I64Store(mem0(0, 3)),
            I::LocalGet(bigger),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(used),
            I::I32Const(3),
            I::I32Shl,
            I::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            },
            // the items are in the new block now
            I::LocalGet(object),
            I::I32Const(0),
            I::I32Store(mem0(AUX, 2)),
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
