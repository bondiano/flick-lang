//! Joining and copying lists.

use flick_vm_core::flat::{HEADER_WORDS, pack_word0};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::counts::{COUNT, address, charge_items, drop, dup, is_new, push};
use super::emit::{FIRST_SLOT, set_slot};
use super::flat_items::{has_same_items, is_flat};
use super::lists::{
    Items, copy_items, find_items, find_stride, make_room, push_item, push_pointer_to,
    push_words_before, round_up, set_len, take_block,
};
use super::strings::emit_return_after_bailout;
use super::{FN_ADD, FN_APPEND, FN_ITEM};

const EMPTY: BlockType = BlockType::Empty;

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
    take_block(f, to, words, I::I64Const(0));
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

/// Takes a list and returns one with the same items that nothing else has.
pub(super) fn copied() -> Body {
    let (list, item) = (0, 10);
    let items = Items {
        list,
        object: 1,
        first: 2,
        len: 3,
    };
    let (stride, words, to, at, scratch, count) = (4, 5, 6, 7, 8, 9);
    let mut f = Body::new(1, [(9, ValType::I32), (1, ValType::I64)]);
    find_items(&mut f, list, items.object, items.first, items.len, item);
    find_stride(&mut f, items.object, stride);
    push_words_before(&mut f, items.object);
    push(
        &mut f,
        &[
            I::LocalGet(items.len),
            I::LocalGet(stride),
            I::I32Mul,
            I::I32Add,
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    copy_list(&mut f, items, stride, [to, at, words, scratch, count], item);
    push_pointer_to(&mut f, items.object);
    f.instruction(&I::End);
    f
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
