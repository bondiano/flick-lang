//! Where the items of lists are, and adding items to new lists.

use flick_vm_core::flat::{
    EXACT_WORDS, HEADER_WORDS, ITEM_HEADER_WORDS, OBJ_LIST, OBJ_LIST_SLICE, pack_word0,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::layout::mem0;
use super::counts::{NEW_POINTER, address, dup, push};
use super::emit::{AUX, FIRST_SLOT, SLOTS};
use super::flat_items::{FIRST_ITEM, is_flat};
use super::objects::{expect_pointer, find_cap, give_up};
use super::{FN_ALLOC, FN_BOX, FN_FITS, FN_RELEASE, FN_SPLIT, FN_START};

const EMPTY: BlockType = BlockType::Empty;

/// Puts the address of the object with the items of the list in the local `list`
/// into `object`, the index of the first of them into `first` and their count
/// into `len`. Clobbers `items`.
pub(super) fn find_items(f: &mut Body, list: u32, object: u32, first: u32, len: u32, items: u32) {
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
pub(super) struct Items {
    pub(super) list: u32,
    pub(super) object: u32,
    pub(super) first: u32,
    pub(super) len: u32,
}

/// Puts the words of an item of the list at `object` into `stride`.
pub(super) fn find_stride(f: &mut Body, object: u32, stride: u32) {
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
pub(super) fn push_words_before(f: &mut Body, object: u32) {
    push(f, &is_flat(object));
    push(f, &[I::I32Const(1), I::I32Shl]);
}

/// Leaves the address of the item `at` of the list at `object`.
pub(super) fn push_item(f: &mut Body, object: u32, stride: u32, at: u32) {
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
/// returns `without`.
pub(super) fn take_block(f: &mut Body, object: u32, words: u32, without: I<'static>) {
    push(
        f,
        &[
            I::LocalGet(words),
            I::Call(FN_ALLOC),
            I::LocalTee(object),
            I::I32Eqz,
            I::If(EMPTY),
            without,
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
    take_block(f, object, words, I::I64Const(0));
    write_header(f, object, I::LocalGet(total));
}

/// Takes a value, which the caller keeps, and a count of items. Returns the address
/// of a new list without items, which has room for as many like that one.
pub(super) fn sized() -> Body {
    let (item, room) = (0, 1);
    let (object, words, scratch) = (2, 3, 4);
    let mut f = Body::new(2, [(3, ValType::I32)]);
    push(
        &mut f,
        &[
            I::LocalGet(item),
            I::LocalGet(room),
            I::Call(FN_START),
            I::LocalTee(object),
            I::If(EMPTY),
            I::LocalGet(object),
            I::Return,
            I::End,
            I::LocalGet(room),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    round_up(&mut f, words, scratch);
    take_block(&mut f, object, words, I::I32Const(0));
    write_header(&mut f, object, I::I32Const(0));
    push(&mut f, &[I::LocalGet(object), I::End]);
    f
}

fn write_header(f: &mut Body, object: u32, len: I<'static>) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I64Const(pack_word0(OBJ_LIST, 0, 0, 1).cast_signed()),
            I::I64Store(mem0(0, 3)),
            I::LocalGet(object),
            len,
            I::I32Store(mem0(AUX, 2)),
        ],
    );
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
pub(super) fn make_room(
    f: &mut Body,
    object: u32,
    words: u32,
    bigger: u32,
    [scratch, used]: [u32; 2],
) {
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
    take_block(f, bigger, words, I::I64Const(0));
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
