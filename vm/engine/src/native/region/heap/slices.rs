//! Slices of lists, which are objects over the same items.

use flick_vm_core::flat::{LIST_SLICE_WORDS, OBJ_LIST_SLICE, TAG_LIST, pack_word0, pack_word1};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::mem0;
use super::FN_ALLOC;
use super::emit::{AUX, FIRST_SLOT};
use super::make::{emit_constructor, keep_block, push_pointer};

/// Turns the pointer to the items of a list in the local `items` into the list
/// of those at `place`: the first of them in the low half, their count above.
pub(super) fn emit_rest(em: &mut FnEmitter<'_, '_>, items: u32, place: u32) {
    push_ops(
        em,
        &[I::LocalGet(place), I::I64Const(32), I::I64ShrU, I::I64Eqz],
    );
    em.push_if(BlockType::Empty);
    emit_constructor(em, TAG_LIST, 0, &[]);
    em.push_else();
    emit_slice(em, items, place);
    em.pop_end();
    push_pointer(em);
    em.f.instruction(&I::LocalSet(items));
}

/// Makes a slice of the items at `place`, whose address goes to `s_i32_1`.
pub(super) fn emit_slice(em: &mut FnEmitter<'_, '_>, items: u32, place: u32) {
    let cap = u16::try_from(LIST_SLICE_WORDS).expect("a small block");
    em.dup_value(items);
    push_ops(em, &[I::I32Const(i32::from(cap)), I::Call(FN_ALLOC)]);
    keep_block(em);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(pack_word0(OBJ_LIST_SLICE, 0, 1, 1).cast_signed()),
        I::I64Store(mem0(0, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(place),
        I::I64Const(i64::from(u32::MAX)),
        I::I64And,
        I::I64Const(pack_word1(0, cap, 0).cast_signed()),
        I::I64Or,
        I::I64Store(mem0(AUX, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(items),
        I::I64Store(mem0(FIRST_SLOT, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(place),
        I::I64Const(32),
        I::I64ShrU,
        I::I64Store(mem0(FIRST_SLOT + 8, 3)),
    ]);
}
