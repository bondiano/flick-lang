//! The functions that manage the blocks of new objects.

use flick_vm_core::flat::native_objects::{LISTED_WORDS, state};
use flick_vm_core::flat::{
    FlatVal, OBJ_CLOSURE, OBJ_RECORD, OBJ_REUSE_TOKEN, SCALAR64_WORDS, pack_word0,
};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};

use super::super::arena::{GL_BAILOUT_CODE, mem0};
use super::super::layout::{BAILOUT_GUARD, TAG_MASK, TAG_PTR, TAG_SHIFT};
use super::counts::{COUNT, address, drop, dup, is_new, push};
use super::strings::free_text;
use super::wide::is_wide_kind;
use super::{FN_ALLOC, FN_EMPTY, FN_RELEASE, GL_STATE, IMP_GROW, IMP_LOG_FULL};

/// The count of slots, in the first word.
const SLOTS: u64 = 2;
/// The next block of a free one, in the second word.
const NEXT: u64 = 8;
/// The words of the block, in the second word.
const CAP: u64 = 12;
const FIRST_SLOT: u64 = 16;

const EMPTY: BlockType = BlockType::Empty;

/// A word of the state block.
fn of_state(word: usize) -> MemArg {
    mem0(word as u64 * 8, 2)
}

/// Puts the state block plus 8 bytes for each list before that of blocks of
/// `cap` words into the local `lists`: `list_of`. Clobbers `log`.
fn find_lists(f: &mut Function, cap: u32, lists: u32, log: u32) {
    push(
        f,
        &[
            I::LocalGet(cap),
            I::I32Const(2),
            I::I32Sub,
            I::LocalSet(lists),
            I::LocalGet(cap),
            I::I32Const(LISTED_WORDS.0 as i32),
            I::I32GtU,
            I::If(EMPTY),
            I::I32Const(31),
            I::LocalGet(cap),
            I::I32Clz,
            I::I32Sub,
            I::LocalTee(log),
            I::I32Const(1),
            I::I32Shl,
            I::LocalGet(cap),
            I::LocalGet(log),
            I::I32Const(1),
            I::I32Sub,
            I::I32ShrU,
            I::I32Const(1),
            I::I32And,
            I::I32Add,
            I::I32Const(6),
            I::I32Add,
            I::LocalSet(lists),
            I::End,
            I::GlobalGet(GL_STATE),
            I::LocalGet(lists),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(lists),
        ],
    );
}

/// Bails out of a function that returns `result` then.
pub(super) fn give_up(f: &mut Function, result: I<'_>) {
    push(
        f,
        &[
            I::I32Const(BAILOUT_GUARD),
            I::GlobalSet(GL_BAILOUT_CODE),
            result,
            I::Return,
        ],
    );
}

/// Bails out of a function that returns `result` then unless the local `value`
/// points to an object, whose address goes to `object`.
pub(super) fn expect_pointer(f: &mut Function, value: u32, object: u32, result: I<'_>) {
    push(
        f,
        &[
            I::LocalGet(value),
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(((TAG_MASK >> TAG_SHIFT) | TAG_PTR).cast_signed()),
            I::I64Ne,
            I::If(EMPTY),
        ],
    );
    give_up(f, result);
    f.instruction(&I::End);
    address(f, value);
    f.instruction(&I::LocalSet(object));
}

/// Counts the size of a block of `cap` words, which goes into `bytes`, or gives
/// up when it is more than what is left.
fn take_bytes(f: &mut Function, state: u32, cap: u32, bytes: u32) {
    push(
        f,
        &[
            I::LocalGet(state),
            I::I32Load(of_state(state::LEFT)),
            I::LocalGet(cap),
            I::I32Const(3),
            I::I32Shl,
            I::LocalTee(bytes),
            I::I32LtU,
            I::If(EMPTY),
        ],
    );
    give_up(f, I::I32Const(0));
    push(
        f,
        &[
            I::End,
            I::LocalGet(state),
            I::LocalGet(state),
            I::I32Load(of_state(state::LEFT)),
            I::LocalGet(bytes),
            I::I32Sub,
            I::I32Store(of_state(state::LEFT)),
        ],
    );
}

/// Takes a block of `cap` words, a size the heap has, and returns its address.
/// Its second word tells that size. Returns 0 after a bailout.
pub(super) fn alloc() -> Function {
    let (cap, state, lists, block, end, bytes) = (0, 1, 2, 3, 4, 5);
    let mut f = Function::new([(5, ValType::I32)]);
    // no list holds the blocks above, so they would never be used again
    push(
        &mut f,
        &[
            I::LocalGet(cap),
            I::I32Const(LISTED_WORDS.1 as i32),
            I::I32GtU,
            I::If(EMPTY),
        ],
    );
    give_up(&mut f, I::I32Const(0));
    f.instruction(&I::End);
    find_lists(&mut f, cap, lists, block);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_STATE),
            I::LocalSet(state),
            I::LocalGet(lists),
            I::I32Load(of_state(state::OWN_FREE)),
            I::LocalTee(block),
            I::If(EMPTY),
        ],
    );
    take_first(&mut f, lists, block, state::OWN_FREE);
    push(&mut f, &[I::End]);
    take_bytes(&mut f, state, cap, bytes);
    push(
        &mut f,
        &[
            I::LocalGet(lists),
            I::I32Load(of_state(state::HEAP_FREE)),
            I::LocalTee(block),
            I::If(EMPTY),
            I::LocalGet(state),
            I::I32Load(of_state(state::LOG_NEXT)),
            I::LocalTee(end),
            I::LocalGet(state),
            I::I32Load(of_state(state::LOG_END)),
            I::I32GeU,
            I::If(EMPTY),
            I::LocalGet(end),
            I::Call(IMP_LOG_FULL),
            I::LocalSet(end),
            I::End,
            I::LocalGet(end),
            I::LocalGet(block),
            I::I32Store(mem0(0, 2)),
            I::LocalGet(state),
            I::LocalGet(end),
            I::I32Const(8),
            I::I32Add,
            I::I32Store(of_state(state::LOG_NEXT)),
        ],
    );
    take_first(&mut f, lists, block, state::HEAP_FREE);
    push(
        &mut f,
        &[
            I::End,
            I::LocalGet(state),
            I::I32Load(of_state(state::TAIL)),
            I::LocalTee(block),
            I::LocalGet(bytes),
            I::I32Add,
            I::LocalTee(end),
            I::LocalGet(state),
            I::I32Load(of_state(state::LIMIT)),
            I::I32GtU,
            I::If(EMPTY),
            I::LocalGet(cap),
            I::Call(IMP_GROW),
            I::I32Eqz,
            I::If(EMPTY),
        ],
    );
    give_up(&mut f, I::I32Const(0));
    push(
        &mut f,
        &[
            I::End,
            I::End,
            I::LocalGet(state),
            I::LocalGet(end),
            I::I32Store(of_state(state::TAIL)),
            I::LocalGet(block),
            I::LocalGet(cap),
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Store(mem0(NEXT, 3)),
            I::LocalGet(block),
            I::End,
        ],
    );
    f
}

/// Returns the address of `block`, the first of its list, which loses it.
fn take_first(f: &mut Function, lists: u32, block: u32, first: usize) {
    push(
        f,
        &[
            I::LocalGet(lists),
            I::LocalGet(block),
            I::I32Const(3),
            I::I32Shl,
            I::LocalTee(block),
            I::I32Load(mem0(NEXT, 2)),
            I::I32Store(of_state(first)),
            I::LocalGet(block),
            I::Return,
        ],
    );
}

/// Puts the addresses of the first slot of `object` and of its end into locals
/// and runs `body` with each slot, in a block and a loop of its own.
fn each_slot(f: &mut Function, object: u32, slot: u32, end: u32, body: impl FnOnce(&mut Function)) {
    push(
        f,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalTee(slot),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(end),
            I::Block(EMPTY),
            I::Loop(EMPTY),
            I::LocalGet(slot),
            I::LocalGet(end),
            I::I32GeU,
            I::BrIf(1),
        ],
    );
    body(f);
    push(
        f,
        &[
            I::LocalGet(slot),
            I::I32Const(8),
            I::I32Add,
            I::LocalSet(slot),
            I::Br(0),
            I::End,
            I::End,
        ],
    );
}

/// Frees the object at `dead`, whose last pointer is gone, and all that only it
/// kept. Those that wait are linked through their counts.
pub(super) fn release() -> Function {
    let (dead, object, slot, end, child, count, lists, value) = (0, 1, 2, 3, 4, 5, 6, 7);
    let mut f = Function::new([(6, ValType::I32), (1, ValType::I64)]);
    push(
        &mut f,
        &[
            I::LocalGet(dead),
            I::I32Const(0),
            I::I32Store(mem0(COUNT, 2)),
            I::Loop(EMPTY),
            I::LocalGet(dead),
            I::LocalTee(object),
            I::I32Load(mem0(COUNT, 2)),
            I::LocalSet(dead),
        ],
    );
    each_slot(&mut f, object, slot, end, |f| {
        push(
            f,
            &[
                I::LocalGet(slot),
                I::I64Load(mem0(0, 3)),
                I::LocalSet(value),
            ],
        );
        is_new(f, value);
        f.instruction(&I::If(EMPTY));
        address(f, value);
        push(
            f,
            &[
                I::LocalTee(child),
                I::LocalGet(child),
                I::I32Load(mem0(COUNT, 2)),
                I::I32Const(1),
                I::I32Sub,
                I::LocalTee(count),
                I::LocalGet(dead),
                I::LocalGet(count),
                I::Select,
                I::I32Store(mem0(COUNT, 2)),
                I::LocalGet(dead),
                I::LocalGet(child),
                I::LocalGet(count),
                I::Select,
                I::LocalSet(dead),
                I::End,
            ],
        );
    });
    free_text(&mut f, object);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I32Load8U(mem0(0, 0)),
            I::LocalSet(count),
            I::I32Const(SCALAR64_WORDS as i32),
            I::LocalGet(object),
            I::I32Load16U(mem0(CAP, 1)),
        ],
    );
    is_wide_kind(&mut f, count);
    push(
        &mut f,
        &[
            I::Select,
            I::LocalSet(count),
            I::LocalGet(object),
            I::I64Const(0),
            I::I64Store(mem0(0, 3)),
        ],
    );
    find_lists(&mut f, count, lists, child);
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::LocalGet(lists),
            I::I64Load32U(of_state(state::OWN_FREE)),
            I::LocalGet(count),
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Or,
            I::I64Store(mem0(NEXT, 3)),
            I::LocalGet(lists),
            I::LocalGet(object),
            I::I32Const(3),
            I::I32ShrU,
            I::I32Store(of_state(state::OWN_FREE)),
            I::LocalGet(dead),
            I::BrIf(0),
            I::End,
            I::End,
        ],
    );
    f
}

/// Drops the constructor or record `value` and returns its block as a token if
/// that was the last pointer to a new object, or the token for no block.
pub(super) fn empty() -> Function {
    let (value, object, slot, end, child, count, held) = (0, 1, 2, 3, 4, 5, 6);
    let mut f = Function::new([(5, ValType::I32), (1, ValType::I64)]);
    is_new(&mut f, value);
    push(
        &mut f,
        &[
            I::I32Eqz,
            I::If(EMPTY),
            I::I64Const(FlatVal::REUSE_NULL.raw().cast_signed()),
            I::Return,
            I::End,
        ],
    );
    address(&mut f, value);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Ne,
            I::LocalGet(object),
            I::I32Load8U(mem0(0, 0)),
            I::I32Const(i32::from(OBJ_CLOSURE)),
            I::I32Eq,
            I::I32Or,
            I::If(EMPTY),
        ],
    );
    drop(&mut f, value, object, count);
    push(
        &mut f,
        &[
            I::I64Const(FlatVal::REUSE_NULL.raw().cast_signed()),
            I::Return,
            I::End,
        ],
    );
    each_slot(&mut f, object, slot, end, |f| {
        push(
            f,
            &[I::LocalGet(slot), I::I64Load(mem0(0, 3)), I::LocalSet(held)],
        );
        drop(f, held, child, count);
    });
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I64Const(pack_word0(OBJ_REUSE_TOKEN, 0, 0, 1).cast_signed()),
            I::I64Store(mem0(0, 3)),
            I::LocalGet(value),
            I::End,
        ],
    );
    f
}

/// Returns the address of a block of at least `cap` words, that of `token` if
/// it can. The block knows its size. Returns 0 after a bailout.
pub(super) fn reuse() -> Function {
    let (token, cap, object) = (0, 1, 2);
    let mut f = Function::new([(1, ValType::I32)]);
    push(
        &mut f,
        &[I::LocalGet(token), I::Call(FN_EMPTY), I::LocalSet(token)],
    );
    is_new(&mut f, token);
    f.instruction(&I::If(EMPTY));
    address(&mut f, token);
    push(
        &mut f,
        &[
            I::LocalTee(object),
            I::I32Load16U(mem0(CAP, 1)),
            I::LocalGet(cap),
            I::I32GeU,
            I::If(EMPTY),
            I::LocalGet(object),
            I::Return,
            I::End,
            I::LocalGet(object),
            I::Call(FN_RELEASE),
            I::End,
            I::LocalGet(cap),
            I::Call(FN_ALLOC),
            I::End,
        ],
    );
    f
}

/// Returns the address of the record `value`, or of a copy when it is not a new
/// one with no other pointer to it. Returns 0 after a bailout.
pub(super) fn unique() -> Function {
    let (value, object, slot, end, copy, count, held) = (0, 1, 2, 3, 4, 5, 6);
    let mut f = Function::new([(5, ValType::I32), (1, ValType::I64)]);
    address(&mut f, value);
    f.instruction(&I::LocalSet(object));
    is_new(&mut f, value);
    push(
        &mut f,
        &[
            I::If(EMPTY),
            I::LocalGet(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Eq,
            I::If(EMPTY),
            I::LocalGet(object),
            I::Return,
            I::End,
            I::End,
            I::LocalGet(object),
            I::I32Load16U(mem0(CAP, 1)),
            I::Call(FN_ALLOC),
            I::LocalTee(copy),
            I::I32Eqz,
            I::If(EMPTY),
            I::I32Const(0),
            I::Return,
            I::End,
            I::LocalGet(copy),
            I::LocalGet(object),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I64ExtendI32U,
            I::I64Const(16),
            I::I64Shl,
            I::I64Const(pack_word0(OBJ_RECORD, 0, 0, 1).cast_signed()),
            I::I64Or,
            I::I64Store(mem0(0, 3)),
            I::LocalGet(copy),
            I::LocalGet(object),
            I::I64Load(mem0(NEXT, 3)),
            I::I64Store(mem0(NEXT, 3)),
        ],
    );
    each_slot(&mut f, object, slot, end, |f| {
        push(
            f,
            &[
                // the slot of the copy is as far from its start
                I::LocalGet(slot),
                I::LocalGet(object),
                I::I32Sub,
                I::LocalGet(copy),
                I::I32Add,
                I::LocalGet(slot),
                I::I64Load(mem0(0, 3)),
                I::LocalTee(held),
                I::I64Store(mem0(0, 3)),
            ],
        );
        dup(f, held, count);
    });
    drop(&mut f, value, object, count);
    push(&mut f, &[I::LocalGet(copy), I::End]);
    f
}
