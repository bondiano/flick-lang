//! Sorting the items of a list that keeps the fields side by side.
//!
//! A sort moves an item many times, and a comparer mostly reads one field of it. So the
//! items stay where they are: what is sorted is an ordinary list of their places, as
//! `item_views::push_item_in_list` makes them. The fields move once, at the end.

use flick_vm_core::flat::{HEADER_WORDS, ITEM_HEADER_WORDS, pack_word0};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::callbacks::{Locals, emit_find, emit_is_own};
use super::counts::{COUNT, address, drop, dup, is_new, push};
use super::emit::{AUX, FIRST_SLOT, SLOTS};
use super::flat_items::{FIRST_ITEM, ITEM_HEADER, each_word, step};
use super::flat_lists::is_one_of;
use super::item_views::Kind;
use super::lists::{emit_new, find_items, push_pointer_to, round_up, set_len, take_block};
use super::strings::emit_return_after_bailout;
use super::{FN_BOX, FN_COPY, FN_RELEASE};

const EMPTY: BlockType = BlockType::Empty;

/// Takes a flat list, which the caller keeps, and returns a new list of the places of
/// its items. They look like no pointers.
pub(super) fn places() -> Body {
    let (list, items, place) = (0, 8, 9);
    let (object, first, len, to, end, words, scratch) = (1, 2, 3, 4, 5, 6, 7);
    let mut f = Body::new(1, [(7, ValType::I32), (2, ValType::I64)]);
    find_items(&mut f, list, object, first, len, items);
    push(
        &mut f,
        &[
            I::LocalGet(len),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    emit_new(&mut f, to, words, len, scratch);
    let header = [
        I::LocalGet(object),
        I::I32Const(FIRST_SLOT as i32),
        I::I32Add,
        I::I32Const(3),
        I::I32ShrU,
        I::I64ExtendI32U,
    ];
    let above = [I::I64Const(32), I::I64Shl];
    push(&mut f, &header);
    push(&mut f, &header);
    push(
        &mut f,
        &[
            I::LocalGet(first),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Mul,
            I::I64ExtendI32U,
            I::I64Add,
        ],
    );
    push(&mut f, &above);
    push(&mut f, &[I::I64Or, I::LocalSet(place)]);
    // the words of the header are no longer needed
    push_pointer_to(&mut f, to);
    push(
        &mut f,
        &[
            I::LocalSet(items),
            I::LocalGet(to),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalTee(to),
            I::LocalGet(len),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
        ],
    );
    each_word(&mut f, to, end, |f| {
        push(
            f,
            &[
                I::LocalGet(to),
                I::LocalGet(place),
                I::I64Store(mem0(0, 3)),
                I::LocalGet(place),
                I::LocalGet(object),
                I::I32Load16U(mem0(SLOTS, 1)),
                I::I64ExtendI32U,
            ],
        );
        push(f, &above);
        push(f, &[I::I64Add, I::LocalSet(place)]);
    });
    push(&mut f, &[I::LocalGet(items), I::End]);
    f
}

/// Takes the list that [`places`] made, in any order, and the list it was made of.
/// Returns a list with the items in that order. The fields move there unless something
/// else has the list too.
pub(super) fn gathered() -> Body {
    let (order, list) = (0, 1);
    let (object, first, len, to, from, end, at) = (2, 3, 4, 5, 6, 7, 8);
    let (words, scratch, is_own, value) = (9, 10, 11, 12);
    let mut f = Body::new(2, [(10, ValType::I32), (1, ValType::I64)]);
    find_items(&mut f, list, object, first, len, value);
    is_only_owner(&mut f, list, object);
    f.instruction(&I::LocalSet(is_own));
    make_like(&mut f, object, len, to, [words, scratch]);
    let result = words;
    push(
        &mut f,
        &[
            I::LocalGet(to),
            I::LocalTee(result),
            I::I32Const(FIRST_ITEM as i32),
            I::I32Add,
            I::LocalSet(to),
        ],
    );
    address(&mut f, order);
    push(
        &mut f,
        &[
            I::LocalTee(at),
            I::LocalGet(len),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
        ],
    );
    // where the items started is not needed any more
    let fields_end = first;
    each_word(&mut f, at, end, |f| {
        push(
            f,
            &[
                I::LocalGet(at),
                I::I64Load(mem0(FIRST_SLOT, 3)),
                I::I64Const(32),
                I::I64ShrU,
                I::I32WrapI64,
                I::I32Const(3),
                I::I32Shl,
                I::LocalTee(from),
                I::LocalGet(object),
                I::I32Load16U(mem0(SLOTS, 1)),
                I::I32Const(3),
                I::I32Shl,
                I::I32Add,
                I::LocalSet(fields_end),
            ],
        );
        each_word(f, from, fields_end, |f| {
            push(
                f,
                &[
                    I::LocalGet(to),
                    I::LocalGet(from),
                    I::I64Load(mem0(FIRST_SLOT, 3)),
                    I::LocalTee(value),
                    I::I64Store(mem0(0, 3)),
                    I::LocalGet(is_own),
                    I::I32Eqz,
                    I::If(EMPTY),
                ],
            );
            dup(f, value, scratch);
            f.instruction(&I::End);
            step(f, to, 8);
        });
    });
    address(&mut f, order);
    push(
        &mut f,
        &[
            I::Call(FN_RELEASE),
            I::LocalGet(is_own),
            I::If(EMPTY),
            // the fields are in the other list now
            I::LocalGet(object),
            I::I32Const(0),
            I::I32Store(mem0(AUX, 2)),
            I::LocalGet(object),
            I::Call(FN_RELEASE),
            I::Else,
        ],
    );
    drop(&mut f, list, object, scratch);
    f.instruction(&I::End);
    push_pointer_to(&mut f, result);
    f.instruction(&I::End);
    f
}

/// Leaves whether `list` is a new list that nothing else has, whose items `object` has.
fn is_only_owner(f: &mut Body, list: u32, object: u32) {
    is_new(f, list);
    f.instruction(&I::If(BlockType::Result(ValType::I32)));
    // a slice has its items somewhere else
    address(f, list);
    push(
        f,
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
        ],
    );
}

/// Sets `to` to the address of a new list for `len` items like those of the flat list
/// at `object`. Their fields are still to be written.
fn make_like(f: &mut Body, object: u32, len: u32, to: u32, [words, scratch]: [u32; 2]) {
    push(
        f,
        &[
            I::LocalGet(len),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Mul,
            I::I32Const((HEADER_WORDS + ITEM_HEADER_WORDS) as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    round_up(f, words, scratch);
    take_block(f, to, words, I::I64Const(0));
    push(
        f,
        &[
            I::LocalGet(to),
            // the kind and the words of an item
            I::LocalGet(object),
            I::I64Load32U(mem0(0, 2)),
            I::I64Const(pack_word0(0, 0, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(0, 3)),
        ],
    );
    set_len(f, to, len);
    for offset in ITEM_HEADER {
        push(
            f,
            &[
                I::LocalGet(to),
                I::LocalGet(object),
                I::I64Load(mem0(offset, 3)),
                I::I64Store(mem0(offset, 3)),
            ],
        );
    }
}

/// Leaves whether the comparer with the place `l.others` can do with items that stay in
/// their list, and changes that to the place of its version for those then.
pub(super) fn emit_stays(em: &mut FnEmitter<'_, '_>, l: &Locals) {
    let heap = &em.ctx.heap;
    let with_version: Vec<u32> = (0..)
        .zip(heap.comparers)
        .filter(|(_, comparer)| (heap.versions).contains_key(&Kind::comparing(comparer.direct)))
        .map(|(at, _)| at)
        .collect();
    let comparers = i64::try_from(heap.comparers.len()).expect("functions fit i64");
    let (which, stays) = (em.s_i32_0, em.s_i32_2);
    push_ops(
        em,
        &[I::LocalGet(l.others), I::I32WrapI64, I::LocalSet(which)],
    );
    is_one_of(&mut em.f, which, &with_version);
    push_ops(
        em,
        &[
            I::LocalTee(stays),
            I::I64ExtendI32U,
            I::I64Const(comparers),
            I::I64Mul,
            I::LocalGet(l.others),
            I::I64Add,
            I::LocalSet(l.others),
            I::LocalGet(stays),
        ],
    );
}

/// Makes objects of the items of the flat `list`, which a comparer takes, and finds
/// them.
pub(super) fn emit_objects(em: &mut FnEmitter<'_, '_>, list: u32, l: &Locals) {
    emit_is_own(em, list, l.object);
    push_ops(em, &[I::I32Eqz]);
    em.push_if(EMPTY);
    push_ops(
        em,
        &[I::LocalGet(list), I::Call(FN_COPY), I::LocalSet(list)],
    );
    emit_return_after_bailout(em);
    em.pop_end();
    address(&mut em.f, list);
    push_ops(em, &[I::Call(FN_BOX), I::Drop]);
    emit_return_after_bailout(em);
    emit_find(em, list, l);
}
