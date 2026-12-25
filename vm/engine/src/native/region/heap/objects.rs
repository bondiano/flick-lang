//! The functions that manage the blocks of new objects.

use flick_vm_core::flat::native_objects::{NATIVE_FREE_CLASSES, state};
use flick_vm_core::flat::{FlatVal, OBJ_CLOSURE, OBJ_RECORD, OBJ_REUSE_TOKEN, pack_word0};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};

use super::super::arena::{GL_BAILOUT_CODE, mem0};
use super::super::layout::BAILOUT_GUARD;
use super::counts::{COUNT, address, drop, dup, is_new, push};
use super::{FN_ALLOC, FN_EMPTY, FN_RELEASE, GL_STATE, IMP_GROW};

/// The count of slots, in the first word.
const SLOTS: u64 = 2;
/// The next block of a free one, in the second word.
const NEXT: u64 = 8;
/// The words of the block, in the second word.
const CAP: u64 = 12;
const FIRST_SLOT: u64 = 16;

const LARGEST_LISTED: i32 = NATIVE_FREE_CLASSES as i32 + 1;

const EMPTY: BlockType = BlockType::Empty;

/// A word of the state block.
fn of_state(word: usize) -> MemArg {
    mem0(word as u64 * 8, 2)
}

/// The list for blocks of a size, from the state block plus 8 times the size.
fn of_size(first: usize) -> MemArg {
    of_state(first - 2)
}

/// Takes a block of `cap` words, a size the heap has, and returns its address.
/// Its second word tells that size. Returns 0 after a bailout.
pub(super) fn alloc() -> Function {
    let (cap, state, lists, block, end) = (0, 1, 2, 3, 4);
    let mut f = Function::new([(4, ValType::I32)]);
    push(
        &mut f,
        &[
            I::GlobalGet(GL_STATE),
            I::LocalSet(state),
            I::LocalGet(cap),
            I::I32Const(LARGEST_LISTED),
            I::I32LeU,
            I::If(EMPTY),
            I::LocalGet(state),
            I::LocalGet(cap),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalTee(lists),
            I::I32Load(of_size(state::OWN_FREE)),
            I::LocalTee(block),
            I::If(EMPTY),
        ],
    );
    take_first(&mut f, lists, block, state::OWN_FREE);
    push(
        &mut f,
        &[
            I::End,
            I::LocalGet(state),
            I::I32Load(of_state(state::LOG_NEXT)),
            I::LocalTee(end),
            I::LocalGet(state),
            I::I32Load(of_state(state::LOG_END)),
            I::I32LtU,
            I::If(EMPTY),
            I::LocalGet(lists),
            I::I32Load(of_size(state::HEAP_FREE)),
            I::LocalTee(block),
            I::If(EMPTY),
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
            I::End,
            I::End,
            I::LocalGet(state),
            I::I32Load(of_state(state::TAIL)),
            I::LocalTee(block),
            I::LocalGet(cap),
            I::I32Const(3),
            I::I32Shl,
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
            I::I32Const(BAILOUT_GUARD),
            I::GlobalSet(GL_BAILOUT_CODE),
            I::I32Const(0),
            I::Return,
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
            I::I32Store(of_size(first)),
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
    let (dead, object, slot, end, child, count, cap, value) = (0, 1, 2, 3, 4, 5, 6, 7);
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
    push(
        &mut f,
        &[
            I::LocalGet(object),
            I::I64Const(0),
            I::I64Store(mem0(0, 3)),
            I::LocalGet(object),
            I::I32Load16U(mem0(CAP, 1)),
            I::LocalTee(cap),
            I::I32Const(LARGEST_LISTED),
            I::I32LeU,
            I::If(EMPTY),
            I::GlobalGet(GL_STATE),
            I::LocalGet(cap),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(cap),
            I::LocalGet(object),
            I::LocalGet(cap),
            I::I32Load(of_size(state::OWN_FREE)),
            I::I32Store(mem0(NEXT, 2)),
            I::LocalGet(cap),
            I::LocalGet(object),
            I::I32Const(3),
            I::I32ShrU,
            I::I32Store(of_size(state::OWN_FREE)),
            I::End,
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
