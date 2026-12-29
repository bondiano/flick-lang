//! Joining lists, adding items to new ones and leaving items out.

use flick_vm_core::flat::{EXACT_WORDS, HEADER_WORDS, OBJ_LIST, OBJ_LIST_SLICE, pack_word0};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::counts::{COUNT, NEW_POINTER, address, charge_items, drop, dup, is_new, push};
use super::emit::{AUX, FIRST_SLOT, set_slot};
use super::objects::{expect_pointer, find_cap, give_up};
use super::strings::emit_return_after_bailout;
use super::{FN_ALLOC, FN_APPEND, FN_RELEASE};

const EMPTY: BlockType = BlockType::Empty;
/// Puts the address of the first item of the list in the local `list` into
/// `first` and their count into `len`. The object with the items goes to
/// `object`. Clobbers `items`.
fn find_items(f: &mut Body, list: u32, object: u32, first: u32, len: u32, items: u32) {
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
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Ne,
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
            I::I32Load(mem0(AUX, 2)),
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
pub(super) fn copy_items(f: &mut Body, from: u32, to: u32, len: u32, item: u32, object: u32) {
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
fn round_up(f: &mut Body, words: u32, power: u32) {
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

/// Makes a list with room for `total` items, which are not there yet. Its
/// address goes to `object`. Rounds up `words`, the size it needs, and clobbers
/// `scratch`.
pub(super) fn emit_new(f: &mut Body, object: u32, words: u32, total: u32, scratch: u32) {
    round_up(f, words, scratch);
    take_block(f, object, words);
    push(
        f,
        &[
            I::LocalGet(object),
            I::I64Const(pack_word0(OBJ_LIST, 0, 0, 1).cast_signed()),
            I::I64Store(mem0(0, 3)),
        ],
    );
    set_len(f, object, total);
}

/// Takes two lists and returns the items of both. They are added to the first
/// one when it is new and nothing else has it.
pub(super) fn append() -> Body {
    let (left, right) = (0, 1);
    let (object, left_first, left_len, right_first, right_len) = (2, 3, 4, 5, 6);
    let (to, total, words, scratch, count) = (7, 8, 9, 10, 11);
    let item = 12;
    let mut f = Body::new(2, [(10, ValType::I32), (1, ValType::I64)]);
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
    charge_items(&mut f, right_len);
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
    charge_items(&mut f, total);
    copy_items(&mut f, left_first, to, left_len, item, scratch);
    copy_items(&mut f, right_first, to, right_len, item, scratch);
    drop(&mut f, left, scratch, count);
    drop(&mut f, right, scratch, count);
    push_pointer_to(&mut f, object);
    f.instruction(&I::End);
    f
}

/// Adds an item to a list that nothing else has, and returns the list.
pub(super) fn add() -> Body {
    let (list, item) = (0, 1);
    let (object, len, words, bigger, scratch) = (2, 3, 4, 5, 6);
    let mut f = Body::new(2, [(5, ValType::I32)]);
    address(&mut f, list);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::I32Load(mem0(AUX, 2)),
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

fn set_len(f: &mut Body, object: u32, len: u32) {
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
fn push_pointer_to(f: &mut Body, object: u32) {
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
fn make_room(f: &mut Body, object: u32, words: u32, bigger: u32, scratch: u32) {
    find_cap(f, object, scratch);
    push(
        f,
        &[
            I::LocalGet(scratch),
            I::LocalGet(words),
            I::I32LtU,
            I::If(EMPTY),
            I::LocalGet(words),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    round_up(f, words, scratch);
    take_block(f, bigger, words);
    push(
        f,
        &[
            // the first word tells the kind and the count of pointers, one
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
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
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
