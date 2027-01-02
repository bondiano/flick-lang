//! Counts of new objects. A pointer to an older object is copied and dropped
//! without a trace.

use flick_vm_core::flat::FlatVal;
use flick_vm_core::flat::native_objects::NEW_OBJECT_GEN;
use wasm_encoder::{BlockType, Instruction as I};

use super::super::body::Body;
use super::super::emit_calls::FnEmitter;
use super::super::layout::{GL_FUEL, mem0};
use super::FN_RELEASE;

/// The count of an object, the high half of its first word.
pub(super) const COUNT: u64 = 4;

/// A pointer to a new object, without the index of its first word.
pub(super) const NEW_POINTER: i64 = FlatVal::ptr(0, NEW_OBJECT_GEN).raw().cast_signed();

pub(super) fn push(f: &mut Body, ops: &[I<'_>]) {
    for op in ops {
        f.instruction(op);
    }
}

/// Takes fuel for `len` items that are gone through at once, which take about as
/// long as an eighth as many turns of a loop. The next check finds out when that
/// was too much.
pub(super) fn charge_items(f: &mut Body, len: u32) {
    push(
        f,
        &[
            I::GlobalGet(GL_FUEL),
            I::LocalGet(len),
            I::I32Const(3),
            I::I32ShrU,
            I::I64ExtendI32U,
            I::I64Sub,
            I::GlobalSet(GL_FUEL),
        ],
    );
}

/// Leaves whether the local `value` points to a new object.
pub(super) fn is_new(f: &mut Body, value: u32) {
    push(
        f,
        &[
            I::LocalGet(value),
            I::I64Const(32),
            I::I64ShrU,
            I::I64Const(NEW_POINTER.cast_unsigned().unbounded_shr(32).cast_signed()),
            I::I64Eq,
        ],
    );
}

/// Leaves the address of the object the local `value` points to.
pub(super) fn address(f: &mut Body, value: u32) {
    push(
        f,
        &[I::LocalGet(value), I::I32WrapI64, I::I32Const(3), I::I32Shl],
    );
}

/// Counts one more pointer like the local `value`. Clobbers `object`.
pub(super) fn dup(f: &mut Body, value: u32, object: u32) {
    is_new(f, value);
    f.instruction(&I::If(BlockType::Empty));
    address(f, value);
    push(
        f,
        &[
            I::LocalTee(object),
            I::LocalGet(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Add,
            I::I32Store(mem0(COUNT, 2)),
            I::End,
        ],
    );
}

/// Counts one pointer like the local `value` less, and frees an object without
/// others. Clobbers `object` and `count`.
pub(super) fn drop(f: &mut Body, value: u32, object: u32, count: u32) {
    is_new(f, value);
    f.instruction(&I::If(BlockType::Empty));
    address(f, value);
    push(
        f,
        &[
            I::LocalTee(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Sub,
            I::LocalTee(count),
            I::If(BlockType::Empty),
            I::LocalGet(object),
            I::LocalGet(count),
            I::I32Store(mem0(COUNT, 2)),
            I::Else,
            I::LocalGet(object),
            I::Call(FN_RELEASE),
            I::End,
            I::End,
        ],
    );
}

impl FnEmitter<'_, '_> {
    /// Emits the only stores a module over the heap may have, those of `ops`.
    pub(super) fn heap_store(&mut self, ops: &[I<'_>]) {
        push(&mut self.f, ops);
        self.note_stores(1);
    }

    pub(super) fn note_stores(&mut self, count: usize) {
        self.ctx.heap.stores += count;
    }

    /// Whether this function can meet new objects.
    pub(super) fn counts(&self) -> bool {
        self.ctx.heap.counting.contains(&self.code)
    }

    /// Whether every call that runs this function can make objects.
    pub(super) fn makes_objects(&self) -> bool {
        self.ctx.heap.making.contains(&self.code)
    }

    /// Counts one more pointer like the one in the local `value`. Clobbers
    /// `s_i32_0`.
    pub(super) fn dup_value(&mut self, value: u32) {
        if self.counts() {
            dup(&mut self.f, value, self.s_i32_0);
            self.note_stores(1);
        }
    }

    /// Drops the pointer in the local `value`. Clobbers `s_i32_0` and `s_i32_3`.
    pub(in super::super) fn drop_value(&mut self, value: u32) {
        if self.counts() {
            drop(&mut self.f, value, self.s_i32_0, self.s_i32_3);
            self.note_stores(1);
        }
    }
}
