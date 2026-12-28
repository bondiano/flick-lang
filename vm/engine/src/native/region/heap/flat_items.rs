//! The items of lists that keep the fields side by side, as
//! `flick_vm_core::flat::flat_items` describes them. Code that needs an item as a
//! value makes an object of it, whose block mostly is that of the item before.

use flick_vm_core::flat::{
    HEADER_WORDS, ITEM_HEADER_WORDS, OBJ_FLAG_REUSE_ELIGIBLE, OBJ_FLAG_SCRATCH_ARENA, OBJ_FLAT_LIST,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{BAILOUT_GUARD, TAG_MASK, TAG_PTR, TAG_SHIFT, mem0};
use super::counts::{COUNT, address, drop, dup, is_new, push};
use super::emit::{AUX, FIRST_SLOT, META, SLOTS};
use super::lists::push_pointer_to;
use super::objects::find_cap;
use super::strings::emit_return_after_bailout;
use super::{FN_ADD, FN_ALLOC, FN_ITEM, FN_RELEASE};

const EMPTY: BlockType = BlockType::Empty;
const NUMBER: BlockType = BlockType::Result(ValType::I32);

/// The two words of the header that all items share, in a list.
pub(super) const ITEM_HEADER: [u64; 2] = [FIRST_SLOT, FIRST_SLOT + 8];
/// The first field of the first item.
pub(super) const FIRST_ITEM: u64 = FIRST_SLOT + 8 * ITEM_HEADER_WORDS as u64;

/// The flags of an object that a header in a list does not have.
pub(super) const OWN_FLAGS: i32 = ((OBJ_FLAG_SCRATCH_ARENA | OBJ_FLAG_REUSE_ELIGIBLE) as i32) << 8;

/// Leaves whether the list at the address in the local `object` is flat.
pub(super) fn is_flat(object: u32) -> [I<'static>; 4] {
    [
        I::LocalGet(object),
        I::I32Load8U(mem0(0, 0)),
        I::I32Const(i32::from(OBJ_FLAT_LIST)),
        I::I32Eq,
    ]
}

/// Leaves the address of the fields of the item `at` in the flat list at
/// `object`.
pub(super) fn push_place(f: &mut Body, object: u32, at: u32) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_ITEM as i32),
            I::I32Add,
            I::LocalGet(at),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Mul,
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
        ],
    );
}

/// Runs `body` as long as the local `from` is below `end`, 8 bytes further each
/// time.
pub(super) fn each_word(f: &mut Body, from: u32, end: u32, body: impl FnOnce(&mut Body)) {
    push(
        f,
        &[
            I::Block(EMPTY),
            I::Loop(EMPTY),
            I::LocalGet(from),
            I::LocalGet(end),
            I::I32GeU,
            I::BrIf(1),
        ],
    );
    body(f);
    step(f, from, 8);
    push(f, &[I::Br(0), I::End, I::End]);
}

pub(super) fn step(f: &mut Body, local: u32, by: i32) {
    push(
        f,
        &[
            I::LocalGet(local),
            I::I32Const(by),
            I::I32Add,
            I::LocalSet(local),
        ],
    );
}

/// Takes a block for an item of the flat list at `object`, with its header, or
/// returns `without`. Its address goes to `item`.
pub(super) fn take_item_block(f: &mut Body, object: u32, item: u32, without: I<'static>) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            // the header has this size, which needs no rounding
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::Call(FN_ALLOC),
            I::LocalTee(item),
            I::I32Eqz,
            I::If(EMPTY),
            without,
            I::Return,
            I::End,
        ],
    );
}

/// Takes the address of a flat list, the index of an item and whether to take
/// the fields from the list, which copies them otherwise. Returns the item as an
/// object with one owner.
pub(super) fn item() -> Body {
    let (object, at, takes) = (0, 1, 2);
    let (item, from, end, to, scratch, value) = (3, 4, 5, 6, 7, 8);
    let mut f = Body::new(3, [(5, ValType::I32), (1, ValType::I64)]);
    take_item_block(&mut f, object, item, I::I64Const(0));
    for (offset, from) in [0, AUX].into_iter().zip(ITEM_HEADER) {
        push(
            &mut f,
            &[
                I::LocalGet(item),
                I::LocalGet(object),
                I::I64Load(mem0(from, 3)),
                I::I64Store(mem0(offset, 3)),
            ],
        );
    }
    push_place(&mut f, object, at);
    push(
        &mut f,
        &[
            I::LocalTee(from),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
            I::LocalGet(item),
            I::LocalSet(to),
        ],
    );
    each_word(&mut f, from, end, |f| {
        push(
            f,
            &[
                I::LocalGet(to),
                I::LocalGet(from),
                I::I64Load(mem0(0, 3)),
                I::LocalTee(value),
                I::I64Store(mem0(FIRST_SLOT, 3)),
                I::LocalGet(takes),
                I::I32Eqz,
                I::If(EMPTY),
            ],
        );
        dup(f, value, scratch);
        f.instruction(&I::End);
        step(f, to, 8);
    });
    push_pointer_to(&mut f, item);
    f.instruction(&I::End);
    f
}

/// Takes a list that nothing else has, the address of a flat list and the index of
/// an item there. Returns the first list with a copy of that item added.
pub(super) fn pick() -> Body {
    let (list, object, at) = (0, 1, 2);
    let (to, len, cap, from, end, scratch, value) = (3, 4, 5, 6, 7, 8, 9);
    let mut f = Body::new(3, [(6, ValType::I32), (1, ValType::I64)]);
    address(&mut f, list);
    f.instruction(&I::LocalSet(to));
    find_cap(&mut f, to, cap);
    push(&mut f, &is_flat(to));
    f.instruction(&I::If(NUMBER));
    has_same_items(&mut f, to, object);
    push(
        &mut f,
        &[
            I::LocalGet(to),
            I::I32Load(mem0(AUX, 2)),
            I::LocalTee(len),
            I::I32Const(1),
            I::I32Add,
            I::LocalGet(to),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Mul,
            I::I32Const((HEADER_WORDS + ITEM_HEADER_WORDS) as i32),
            I::I32Add,
            I::LocalGet(cap),
            I::I32LeU,
            I::I32And,
            I::Else,
            I::I32Const(0),
            I::End,
            I::If(EMPTY),
        ],
    );
    push_place(&mut f, object, at);
    push(
        &mut f,
        &[
            I::LocalTee(from),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
        ],
    );
    push_place(&mut f, to, len);
    f.instruction(&I::LocalSet(cap));
    let place = cap;
    each_word(&mut f, from, end, |f| {
        push(
            f,
            &[
                I::LocalGet(place),
                I::LocalGet(from),
                I::I64Load(mem0(0, 3)),
                I::LocalTee(value),
                I::I64Store(mem0(0, 3)),
            ],
        );
        dup(f, value, scratch);
        step(f, place, 8);
    });
    push(
        &mut f,
        &[
            I::LocalGet(to),
            I::LocalGet(len),
            I::I32Const(1),
            I::I32Add,
            I::I32Store(mem0(AUX, 2)),
            I::LocalGet(list),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::LocalGet(at),
            I::I32Const(0),
            I::Call(FN_ITEM),
            I::LocalTee(value),
            I::I64Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::LocalGet(list),
            I::LocalGet(value),
            I::Call(FN_ADD),
            I::End,
        ],
    );
    f
}

/// Returns `false` unless the local `item` points to an object, whose address
/// goes to `object`.
pub(super) fn return_for_no_object(f: &mut Body, item: u32, object: u32) {
    push(
        f,
        &[
            I::LocalGet(item),
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(((TAG_MASK >> TAG_SHIFT) | TAG_PTR).cast_signed()),
            I::I64Ne,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
        ],
    );
    address(f, item);
    f.instruction(&I::LocalSet(object));
}

/// Takes a value, which the caller keeps, and the address of a flat list.
/// Returns whether the value has the header of its items.
pub(super) fn fits() -> Body {
    let (item, list, object) = (0, 1, 2);
    let mut f = Body::new(2, [(1, ValType::I32)]);
    return_for_no_object(&mut f, item, object);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Load(mem0(0, 2)),
            I::I32Const(!OWN_FLAGS),
            I::I32And,
            I::LocalGet(list),
            I::I32Load(mem0(ITEM_HEADER[0], 2)),
            I::I32Eq,
            // the tag or the shape
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalGet(list),
            I::I32Load(mem0(ITEM_HEADER[1], 2)),
            I::I32Eq,
            I::I32And,
            I::LocalGet(object),
            I::I32Load16U(mem0(META, 1)),
            I::LocalGet(list),
            I::I32Load16U(mem0(ITEM_HEADER[1] + META - AUX, 1)),
            I::I32Eq,
            I::I32And,
            I::End,
        ],
    );
    f
}

/// Leaves whether the items of the flat lists at `left` and `right` have the same
/// header.
pub(super) fn has_same_items(f: &mut Body, left: u32, right: u32) {
    for offset in ITEM_HEADER {
        push(
            f,
            &[
                I::LocalGet(left),
                I::I64Load(mem0(offset, 3)),
                I::LocalGet(right),
                I::I64Load(mem0(offset, 3)),
                I::I64Eq,
            ],
        );
    }
    f.instruction(&I::I32And);
}

/// Takes a value that fits a flat list, and the address of the fields of an item
/// that has none. Moves the fields there, or copies them when something else has
/// the value too.
pub(super) fn split() -> Body {
    let (item, to) = (0, 1);
    let (object, from, end, is_own, scratch, value) = (2, 3, 4, 5, 6, 7);
    let mut f = Body::new(2, [(5, ValType::I32), (1, ValType::I64)]);
    address(&mut f, item);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::LocalTee(from),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
        ],
    );
    is_new(&mut f, item);
    push(
        &mut f,
        &[
            I::If(NUMBER),
            I::LocalGet(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Eq,
            I::Else,
            I::I32Const(0),
            I::End,
            I::LocalSet(is_own),
        ],
    );
    each_word(&mut f, from, end, |f| {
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
    push(
        &mut f,
        &[
            I::LocalGet(is_own),
            I::If(EMPTY),
            // the fields are in the list now
            I::LocalGet(object),
            I::I32Const(0),
            I::I32Store16(mem0(SLOTS, 1)),
            I::LocalGet(object),
            I::Call(FN_RELEASE),
            I::Else,
        ],
    );
    drop(&mut f, item, object, scratch);
    push(&mut f, &[I::End, I::End]);
    f
}

/// Sets the local `to` to the item `s_i32_2` of the list at `s_i32_1`, with a
/// count for the reader. In code that makes no objects a flat list is a bailout.
pub(super) fn emit_read_item(em: &mut FnEmitter<'_, '_>, to: u32) {
    let (object, at) = (em.s_i32_1, em.s_i32_2);
    emit_read_item_at(em, object, &[I::LocalGet(at)], to, None);
}

/// Like [`emit_read_item`] for the item `at` of the list at the local `object`. The
/// list loses the item when the local `takes` is not 0.
pub(super) fn emit_read_item_at(
    em: &mut FnEmitter<'_, '_>,
    object: u32,
    at: &[I<'_>],
    to: u32,
    takes: Option<u32>,
) {
    let is_clean = em.f.is_clean;
    push_ops(em, &is_flat(object));
    em.push_if(EMPTY);
    if em.makes_objects() {
        em.f.instruction(&I::LocalGet(object));
        push_ops(em, at);
        em.f.instruction(&takes.map_or(I::I32Const(0), I::LocalGet));
        push_ops(em, &[I::Call(FN_ITEM), I::LocalSet(to)]);
        emit_return_after_bailout(em);
    } else {
        em.emit_bail(BAILOUT_GUARD);
    }
    em.push_else();
    em.f.is_clean = is_clean;
    em.f.instruction(&I::LocalGet(object));
    push_ops(em, at);
    push_ops(
        em,
        &[
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(to),
        ],
    );
    if let Some(takes) = takes {
        push_ops(em, &[I::LocalGet(takes), I::I32Eqz]);
        em.push_if(EMPTY);
    }
    em.dup_value(to);
    if takes.is_some() {
        em.pop_end();
    }
    em.pop_end();
    if em.makes_objects() {
        em.f.is_clean = false;
    }
}
