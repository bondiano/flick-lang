//! Making lists that keep the fields of their items side by side, and turning
//! them back into ordinary ones.

use flick_vm_core::flat::{
    FlatVal, HEADER_WORDS, ITEM_HEADER_WORDS, MAX_ITEM_FIELDS, OBJ_CELL, OBJ_FLAG_ORDINARY_TAG,
    OBJ_FLAG_REORDERED_RECORD, OBJ_FLAT_LIST, OBJ_LIST, OBJ_RECORD, OBJ_TAGGED, TAG_TUPLE,
    pack_word0,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::layout::{TAG_MASK, TAG_PTR, TAG_SHIFT, mem0};
use super::counts::{address, drop, push};
use super::emit::{AUX, FIRST_SLOT, SLOTS};
use super::flat_items::{
    FIRST_ITEM, ITEM_HEADER, OWN_FLAGS, each_word, push_place, return_for_no_object, step,
    take_item_block,
};
use super::lists::{push_pointer_to, round_up, set_len};
use super::{FN_ADD, FN_ALLOC, FN_BOX, FN_FITS, FN_RELEASE, FN_SIZED, FN_SPLIT, FN_START};

const EMPTY: BlockType = BlockType::Empty;
const NUMBER: BlockType = BlockType::Result(ValType::I32);

/// The flags that say something about the fields.
const KEPT_FLAGS: i32 = ((OBJ_FLAG_ORDINARY_TAG | OBJ_FLAG_REORDERED_RECORD) as i32) << 8;

/// Leaves whether the local `number` is one of `numbers`, which are in order.
pub(super) fn is_one_of(f: &mut Body, number: u32, numbers: &[u32]) {
    let constant = |number: u32| I::I32Const(number.cast_signed());
    if let [only] = numbers {
        return push(f, &[I::LocalGet(number), constant(*only), I::I32Eq]);
    }
    let Some((below, from)) = numbers.split_at_checked(numbers.len() / 2) else {
        return;
    };
    let Some(&middle) = from.first() else {
        f.instruction(&I::I32Const(0));
        return;
    };
    push(
        f,
        &[
            I::LocalGet(number),
            constant(middle),
            I::I32LtU,
            I::If(NUMBER),
        ],
    );
    is_one_of(f, number, below);
    f.instruction(&I::Else);
    is_one_of(f, number, from);
    f.instruction(&I::End);
}

/// Returns `false` if one of the `fields` of `object` is a `Ref`.
fn return_for_ref(f: &mut Body, item: [u32; 2], [from, end]: [u32; 2], value: u32) {
    let [object, fields] = item;
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalTee(from),
            I::LocalGet(fields),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
        ],
    );
    each_word(f, from, end, |f| {
        push(
            f,
            &[
                I::LocalGet(from),
                I::I64Load(mem0(0, 3)),
                I::LocalTee(value),
                I::I64Const(i64::from(TAG_SHIFT)),
                I::I64ShrU,
                I::I64Const(((TAG_MASK >> TAG_SHIFT) | TAG_PTR).cast_signed()),
                I::I64Eq,
                I::If(EMPTY),
            ],
        );
        address(f, value);
        push(
            f,
            &[
                I::I32Load8U(mem0(0, 0)),
                I::I32Const(i32::from(OBJ_CELL)),
                I::I32Eq,
                I::If(EMPTY),
                I::I32Const(0),
                I::Return,
                I::End,
                I::End,
            ],
        );
    });
}

/// Takes a value, which the caller keeps, and a count of items. Returns the
/// address of a new list without items, which has room for as many like that one,
/// or 0 when a list that starts with it is not flat. `sole` are the constructors
/// that are the only one of their type; without them no list is flat.
pub(super) fn start(sole: Option<&[u32]>) -> Body {
    let (item, room) = (0, 1);
    let (object, word, fields, kind, tag, list, value) = (2, 3, 4, 5, 6, 7, 8);
    let mut f = Body::new(2, [(6, ValType::I32), (1, ValType::I64)]);
    let Some(sole) = sole else {
        push(&mut f, &[I::I32Const(0), I::End]);
        return f;
    };
    return_for_no_object(&mut f, item, object);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalSet(tag),
            I::LocalGet(object),
            I::I32Load(mem0(0, 2)),
            I::LocalTee(word),
            I::I32Const(16),
            I::I32ShrU,
            I::LocalSet(fields),
            // the kind with the flags that no item has
            I::LocalGet(word),
            I::I32Const(0xffff & !(OWN_FLAGS | KEPT_FLAGS)),
            I::I32And,
            I::LocalTee(kind),
            I::I32Const(i32::from(OBJ_RECORD)),
            I::I32Eq,
            I::LocalGet(kind),
            I::I32Const(i32::from(OBJ_TAGGED)),
            I::I32Eq,
            I::If(NUMBER),
            I::LocalGet(tag),
            I::I32Const(TAG_TUPLE.raw().cast_signed()),
            I::I32Eq,
            I::If(NUMBER),
            I::I32Const(1),
            I::Else,
        ],
    );
    is_one_of(&mut f, tag, sole);
    push(
        &mut f,
        &[
            I::End,
            I::Else,
            I::I32Const(0),
            I::End,
            I::I32Or,
            I::LocalGet(fields),
            I::I32Const(1),
            I::I32Sub,
            I::I32Const(i32::from(MAX_ITEM_FIELDS)),
            I::I32LtU,
            I::I32And,
            I::I32Eqz,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
        ],
    );
    let (from, end) = (tag, kind);
    return_for_ref(&mut f, [object, fields], [from, end], value);
    push(
        &mut f,
        &[
            I::LocalGet(room),
            I::LocalGet(fields),
            I::I32Mul,
            I::I32Const((HEADER_WORDS + ITEM_HEADER_WORDS) as i32),
            I::I32Add,
            I::LocalSet(room),
        ],
    );
    round_up(&mut f, room, list);
    push(
        &mut f,
        &[
            I::LocalGet(room),
            I::Call(FN_ALLOC),
            I::LocalTee(list),
            I::I32Eqz,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
        ],
    );
    write_headers(&mut f, list, object, word, fields);
    push(&mut f, &[I::LocalGet(list), I::End]);
    f
}

/// Makes the block at `list` a flat list without items for ones like the object
/// at `object`, which starts with `word` and has `fields`.
fn write_headers(f: &mut Body, list: u32, object: u32, word: u32, fields: u32) {
    push(
        f,
        &[
            I::LocalGet(list),
            I::LocalGet(fields),
            I::I32Const(16),
            I::I32Shl,
            I::I64ExtendI32U,
            I::I64Const(pack_word0(OBJ_FLAT_LIST, 0, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(0, 3)),
            I::LocalGet(list),
            I::I32Const(0),
            I::I32Store(mem0(AUX, 2)),
            I::LocalGet(list),
            I::LocalGet(word),
            I::I32Const(!OWN_FLAGS),
            I::I32And,
            I::I64ExtendI32U,
            I::I64Const(pack_word0(0, 0, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(ITEM_HEADER[0], 3)),
            I::LocalGet(list),
            I::LocalGet(object),
            I::I64Load(mem0(AUX, 3)),
            // the size of the block is that of an object without room for more; that
            // of `object` can be larger, so each of its bits has to go
            I::I64Const(!(0xffff << 32)),
            I::I64And,
            I::LocalGet(fields),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Or,
            I::I64Store(mem0(ITEM_HEADER[1], 3)),
        ],
    );
}

/// Makes an object of each item of the flat list at the address it takes, which
/// nothing else has. The list stays where it is. Returns 0 after a bailout.
pub(super) fn boxed() -> Body {
    let (object, item, from, to, left, bytes) = (0, 1, 2, 3, 4, 5);
    let headers = [6, 7];
    let mut f = Body::new(1, [(5, ValType::I32), (2, ValType::I64)]);
    // the first item takes the place of the header
    for (local, offset) in headers.into_iter().zip(ITEM_HEADER) {
        push(
            &mut f,
            &[
                I::LocalGet(object),
                I::I64Load(mem0(offset, 3)),
                I::LocalSet(local),
            ],
        );
    }
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_ITEM as i32),
            I::I32Add,
            I::LocalSet(from),
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalSet(to),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalSet(left),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::LocalSet(bytes),
            I::Block(EMPTY),
            I::Loop(EMPTY),
            I::LocalGet(left),
            I::I32Eqz,
            I::BrIf(1),
        ],
    );
    take_item_block(&mut f, object, item, I::I32Const(0));
    for (local, offset) in headers.into_iter().zip([0, AUX]) {
        push(
            &mut f,
            &[
                I::LocalGet(item),
                I::LocalGet(local),
                I::I64Store(mem0(offset, 3)),
            ],
        );
    }
    push(
        &mut f,
        &[
            I::LocalGet(item),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalGet(from),
            I::LocalGet(bytes),
            I::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            },
            // this word is before those of the items still to move
            I::LocalGet(to),
        ],
    );
    push_pointer_to(&mut f, item);
    f.instruction(&I::I64Store(mem0(0, 3)));
    push(
        &mut f,
        &[
            I::LocalGet(from),
            I::LocalGet(bytes),
            I::I32Add,
            I::LocalSet(from),
        ],
    );
    step(&mut f, to, 8);
    step(&mut f, left, -1);
    push(
        &mut f,
        &[
            I::Br(0),
            I::End,
            I::End,
            I::LocalGet(object),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Store(mem0(0, 2)),
            I::I32Const(1),
            I::End,
        ],
    );
    f
}

/// Takes a flat list that nothing else has, the index of an item without its
/// fields and a value. Returns a list with that value there: another one when it
/// is the first and does not fit, as the others will not fit either then.
pub(super) fn put() -> Body {
    let (list, at, item) = (0, 1, 2);
    let (object, from, end) = (3, 4, 5);
    let mut f = Body::new(3, [(3, ValType::I32)]);
    address(&mut f, list);
    push(
        &mut f,
        &[
            I::LocalSet(object),
            I::LocalGet(item),
            I::LocalGet(object),
            I::Call(FN_FITS),
            I::If(EMPTY),
            I::LocalGet(item),
        ],
    );
    push_place(&mut f, object, at);
    push(
        &mut f,
        &[I::Call(FN_SPLIT), I::LocalGet(list), I::Return, I::End],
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
    each_word(&mut f, from, end, |f| {
        push(
            f,
            &[
                I::LocalGet(from),
                I::I64Const(FlatVal::UNIT.raw().cast_signed()),
                I::I64Store(mem0(0, 3)),
            ],
        );
    });
    push(&mut f, &[I::LocalGet(at), I::I32Eqz, I::If(EMPTY)]);
    push(
        &mut f,
        &[
            I::LocalGet(item),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::Call(FN_SIZED),
            I::LocalTee(object),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
        ],
    );
    push_pointer_to(&mut f, object);
    push(
        &mut f,
        &[
            I::LocalGet(item),
            I::Call(FN_ADD),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::Call(FN_BOX),
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(0),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::LocalGet(at),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalGet(item),
            I::I64Store(mem0(FIRST_SLOT, 3)),
            I::LocalGet(list),
            I::End,
        ],
    );
    f
}

/// Takes a flat list that nothing else has, the index of an item and a value that
/// fits there. Puts the value in the place of the item and returns the list.
pub(super) fn set() -> Body {
    let (list, at, item) = (0, 1, 2);
    let (object, from, end, scratch, value) = (3, 4, 5, 6, 7);
    let mut f = Body::new(3, [(4, ValType::I32), (1, ValType::I64)]);
    address(&mut f, list);
    f.instruction(&I::LocalSet(object));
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
    let before = scratch;
    each_word(&mut f, from, end, |f| {
        push(
            f,
            &[
                I::LocalGet(from),
                I::I64Load(mem0(0, 3)),
                I::LocalSet(value),
            ],
        );
        drop(f, value, object, before);
    });
    address(&mut f, list);
    f.instruction(&I::LocalSet(object));
    f.instruction(&I::LocalGet(item));
    push_place(&mut f, object, at);
    push(&mut f, &[I::Call(FN_SPLIT), I::LocalGet(list), I::End]);
    f
}

/// Takes a new list with items that nothing else has and returns one with the
/// layout for them.
pub(super) fn flattened() -> Body {
    let (list, object, flat, len, at) = (0, 1, 2, 3, 4);
    let mut f = Body::new(1, [(4, ValType::I32)]);
    let first = |at: u32| {
        [
            I::LocalGet(object),
            I::LocalGet(at),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
        ]
    };
    let each = |f: &mut Body, body: &dyn Fn(&mut Body)| {
        push(
            f,
            &[
                I::I32Const(0),
                I::LocalSet(at),
                I::Block(EMPTY),
                I::Loop(EMPTY),
                I::LocalGet(at),
                I::LocalGet(len),
                I::I32Eq,
                I::BrIf(1),
            ],
        );
        body(f);
        step(f, at, 1);
        push(f, &[I::Br(0), I::End, I::End]);
    };
    address(&mut f, list);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalGet(object),
            I::I32Load(mem0(AUX, 2)),
            I::LocalTee(len),
            I::Call(FN_START),
            I::LocalTee(flat),
            I::I32Eqz,
            I::If(EMPTY),
            I::LocalGet(list),
            I::Return,
            I::End,
        ],
    );
    each(&mut f, &|f| {
        push(f, &first(at));
        push(
            f,
            &[
                I::LocalGet(flat),
                I::Call(FN_FITS),
                I::I32Eqz,
                I::If(EMPTY),
                I::LocalGet(flat),
                I::Call(FN_RELEASE),
                I::LocalGet(list),
                I::Return,
                I::End,
            ],
        );
    });
    each(&mut f, &|f| {
        push(f, &first(at));
        push_place(f, flat, at);
        f.instruction(&I::Call(FN_SPLIT));
    });
    set_len(&mut f, flat, len);
    // the items are in the other list now
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Const(0),
            I::I32Store(mem0(AUX, 2)),
            I::LocalGet(object),
            I::Call(FN_RELEASE),
        ],
    );
    push_pointer_to(&mut f, flat);
    f.instruction(&I::End);
    f
}
