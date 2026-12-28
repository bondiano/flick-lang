//! Code that reads the objects of the VM heap, laid out as
//! `flick_vm_core::flat::layout` describes them.

use flick_core::ir::memory::{Intrinsic, ListIntrinsic};
use flick_vm_core::flat::{
    FieldId, FlatVal, OBJ_AGGREGATE, OBJ_CLOSURE, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAT_LIST, OBJ_LIST,
    OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_UTF16, TAG_TUPLE,
};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::emit_call_ops::emit_global_load;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_bool, emit_box_i32, push_ops};
use super::super::layout::{
    BAILOUT_GUARD, GL_EXECUTION, GL_NOTES, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_SHIFT,
    TAG_STATIC_CLOSURE, mem0,
};
use super::dictionaries::emit_method;
use super::flat_items::emit_read_item;
use super::generators;
use super::patterns::emit_match;
use super::strings::{self, emit_ordering};
use super::{
    IMP_CLOSURE_CODE, IMP_FIELD_SLOT, bigs, cells, item_views, loops, make, numbers, raise, reads,
    wide,
};
use crate::opcode::Instr;

/// The count of slots in a header, the high half of its first four bytes.
pub(super) const SLOTS: u64 = 2;
/// A tag, shape, code or offset, by the kind of the object.
pub(super) const AUX: u64 = 8;
/// The ordinary fields of a constructor or the execution of a closure.
pub(super) const META: u64 = 14;
pub(super) const FIRST_SLOT: u64 = 16;

/// The bits of a header that tell its kind and whether the object is outside
/// the words of the heap.
pub(super) const INLINE_KIND: i32 = 0xFF | (OBJ_FLAG_COLD_PAYLOAD as i32) << 8;

/// Emits `instr` if its code differs over the heap.
pub(in super::super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    if item_views::emit_instr(em, instr) {
        return true;
    }
    match instr {
        Instr::Dup { dst, src } | Instr::Move { dst, src } if wide::is_number(em, *src) => {
            wide::emit_copy(em, *dst, *src);
        }
        Instr::Dup { dst, src } => {
            let value = em.slot(*src);
            em.f.instruction(&I::LocalGet(value));
            set_copy(em, *dst);
        }
        Instr::Drop { src } if wide::is_number(em, *src) => {}
        Instr::Drop { src } => {
            let value = em.slot(*src);
            em.drop_value(value);
        }
        Instr::Global { dst, global } => {
            emit_global_load(em, *dst, *global);
            let value = em.slot(*dst);
            em.dup_value(value);
        }
        Instr::Project { dst, object, field } => emit_project(em, *dst, *object, *field),
        Instr::ProjectOwned { dst, object, field } => {
            let kept = keep_value(em, *object);
            emit_project(em, *dst, *object, *field);
            em.drop_value(kept);
        }
        Instr::Field {
            dst, object, field, ..
        }
        | Instr::FieldSlot {
            dst, object, field, ..
        } => emit_field(em, *dst, *object, field),
        Instr::MatchFlag {
            dst,
            object,
            pattern,
        } => {
            emit_match(em, *object, pattern);
            emit_box_bool(em);
            set_slot(em, *dst);
        }
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } => {
            emit_match(em, *object, pattern);
            emit_two_ways(em, *then_pc, *else_pc);
        }
        Instr::Primitive {
            dst,
            kind: Intrinsic::List(ListIntrinsic::Length),
            args,
        } => {
            let kept = keep_value(em, args[0]);
            emit_length(em, kept);
            em.f.instruction(&I::LocalGet(em.s_i32_3));
            emit_box_i32(em);
            set_slot(em, *dst);
            em.drop_value(kept);
        }
        Instr::Primitive {
            dst,
            kind: Intrinsic::PrimitiveCompare,
            args,
        } => emit_ordering(em, *dst, args[0], args[1]),
        Instr::Primitive {
            dst,
            kind: Intrinsic::List(ListIntrinsic::Get),
            args,
        } => make::emit_list_get(em, *dst, args[0], args[1]),
        Instr::ListGetBranch {
            dst,
            index,
            list,
            some_pc,
            none_pc,
        } => make::emit_list_find(em, *dst, (*index, *list), (*some_pc, *none_pc)),
        Instr::Method {
            dst,
            dictionary,
            field,
        } => emit_method(em, *dst, *dictionary, *field),
        _ => {
            return loops::emit_instr(em, pc, instr)
                || generators::emit_instr(em, pc, instr)
                || raise::emit_instr(em, pc, instr)
                || cells::emit_instr(em, pc, instr)
                || make::emit_instr(em, instr)
                || bigs::emit_instr(em, instr)
                || numbers::emit_instr(em, instr)
                || reads::emit_instr(em, instr);
        }
    }
    true
}

/// Goes to `then_pc` when the condition on the stack holds.
pub(super) fn emit_two_ways(em: &mut FnEmitter<'_, '_>, then_pc: usize, else_pc: usize) {
    em.push_if(BlockType::Empty);
    em.go_to(then_pc);
    em.push_else();
    em.go_to(else_pc);
    em.pop_end();
}

/// Copies `slot`, which `dst` can take the place of, into a local.
fn keep_value(em: &mut FnEmitter<'_, '_>, slot: usize) -> u32 {
    let kept = em.s_i64_0;
    let value = em.slot(slot);
    push_ops(em, &[I::LocalGet(value), I::LocalSet(kept)]);
    kept
}

/// Sets `slot` to one more pointer like the value on the stack.
pub(super) fn set_copy(em: &mut FnEmitter<'_, '_>, slot: usize) {
    set_slot(em, slot);
    let value = em.slot(slot);
    em.dup_value(value);
}

pub(super) fn set_slot(em: &mut FnEmitter<'_, '_>, slot: usize) {
    let local = em.slot(slot);
    em.f.instruction(&I::LocalSet(local));
}

pub(super) fn emit_constant(em: &mut FnEmitter<'_, '_>, dst: usize, value: FlatVal) {
    em.f.instruction(&I::I64Const(value.raw().cast_signed()));
    set_slot(em, dst);
}

/// Bails out when the condition on the stack holds.
pub(in super::super) fn bail_if(em: &mut FnEmitter<'_, '_>) {
    if let Some(label) = em.way_out() {
        em.f.instruction(&I::BrIf(label));
        return;
    }
    em.f.hint_unlikely();
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
}

/// Leaves whether the value on the stack has `tag`.
pub(super) fn emit_has_tag(em: &mut FnEmitter<'_, '_>, tag: u64) {
    let prefix = ((TAG_MASK >> TAG_SHIFT) | tag).cast_signed();
    push_ops(
        em,
        &[
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(prefix),
            I::I64Eq,
        ],
    );
}

/// Turns the value on the stack into the address of its object, kept in
/// `s_i32_1`, and leaves the kind of the object, kept in `s_i32_2`. Bails out
/// when the value points to no object.
pub(super) fn emit_object_kind(em: &mut FnEmitter<'_, '_>) {
    let value = em.s_i64_2;
    push_ops(em, &[I::LocalTee(value)]);
    emit_has_tag(em, TAG_PTR);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
    em.f.instruction(&I::LocalGet(value));
    em.emit_object_address();
    push_ops(
        em,
        &[
            I::LocalTee(em.s_i32_1),
            I::I32Load(mem0(0, 2)),
            I::I32Const(INLINE_KIND),
            I::I32And,
            I::LocalTee(em.s_i32_2),
        ],
    );
}

/// Like [`emit_object_kind`], but leaves nothing and bails out for other kinds.
pub(super) fn emit_expect_object(em: &mut FnEmitter<'_, '_>, kind: u8) {
    emit_object_kind(em);
    push_ops(em, &[I::I32Const(i32::from(kind)), I::I32Ne]);
    bail_if(em);
}

/// Like [`emit_expect_object`] for both kinds of strings.
pub(super) fn emit_expect_text(em: &mut FnEmitter<'_, '_>) {
    emit_object_kind(em);
    push_ops(
        em,
        &[
            I::I32Const(i32::from(OBJ_STRING)),
            I::I32Sub,
            I::I32Const(i32::from(OBJ_UTF16 - OBJ_STRING)),
            I::I32GtU,
        ],
    );
    bail_if(em);
}

/// Leaves whether the kind in `s_i32_2` is that of no constructor.
pub(super) fn emit_no_constructor(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_TAGGED)),
            I::I32Ne,
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_AGGREGATE)),
            I::I32Ne,
            I::I32And,
        ],
    );
}

/// Notes something about the call for the VM.
pub(in super::super) fn emit_note(em: &mut FnEmitter<'_, '_>, note: i32) {
    let ops = [
        I::GlobalGet(GL_NOTES),
        I::I32Const(note),
        I::I32Or,
        I::GlobalSet(GL_NOTES),
    ];
    push_ops(em, &ops);
}

fn emit_project(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, field: usize) {
    let field = u64::try_from(field).expect("field fits u64");
    let index = i32::try_from(field).expect("field fits i32");
    let object = em.slot(object);
    em.f.instruction(&I::LocalGet(object));
    emit_object_kind(em);
    push_ops(
        em,
        &[
            I::I32Const(i32::from(OBJ_LIST_SLICE)),
            I::I32Eq,
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Eq,
            I::I32Or,
        ],
    );
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_FLAT_LIST)),
            I::I32Eq,
            I::I32Or,
        ],
    );
    let is_clean = em.f.is_clean;
    em.push_if(BlockType::Empty);
    em.f.instruction(&I::LocalGet(object));
    emit_view_of(em);
    push_ops(
        em,
        &[I::I32Const(index), I::LocalGet(em.s_i32_3), I::I32GeU],
    );
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(index),
            I::I32Add,
            I::LocalSet(em.s_i32_2),
        ],
    );
    emit_read_item(em, em.slot(dst));
    em.push_else();
    em.f.is_clean = is_clean;
    emit_no_constructor(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_CLOSURE)),
            I::I32Ne,
            I::I32And,
            I::I32Const(index),
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32GeU,
            I::I32Or,
        ],
    );
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT + 8 * field, 3)),
        ],
    );
    set_copy(em, dst);
    em.pop_end();
}

fn emit_field(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, field: &str) {
    let object = em.slot(object);
    if field == strings::NAME_FIELD {
        return strings::emit_name(em, dst, object);
    }
    emit_field_of(em, object, field);
    set_copy(em, dst);
}

/// Leaves `field` of the record in the local `object`. Clobbers `s_i64_2` and all
/// but the first of the `i32` scratch locals.
pub(in super::super) fn emit_field_of(em: &mut FnEmitter<'_, '_>, object: u32, field: &str) {
    em.f.instruction(&I::LocalGet(object));
    emit_expect_object(em, OBJ_RECORD);
    emit_field_index(em, FieldId::intern(field));
    push_field(em, em.s_i32_1);
    em.f.instruction(&I::I64Load(mem0(FIRST_SLOT, 3)));
}

/// Leaves the address in the local `record` with the offset of the field that
/// [`emit_field_index`] found.
pub(super) fn push_field(em: &mut FnEmitter<'_, '_>, record: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(record),
            I::LocalGet(em.s_i32_2),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
        ],
    );
}

/// Sets `s_i32_2` to the index of `field` in records with the header at `s_i32_1`.
/// Clobbers `s_i32_3`.
pub(super) fn emit_field_index(em: &mut FnEmitter<'_, '_>, field: FieldId) {
    let field = field.raw().cast_signed();
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I32Load(mem0(AUX, 2))]);
    emit_cached(em, |em| {
        push_ops(em, &[I::I32Const(field), I::Call(IMP_FIELD_SLOT)]);
    });
    push_ops(em, &[I::LocalTee(em.s_i32_2), I::I32Const(-1), I::I32Eq]);
    bail_if(em);
}

/// Replaces the key on the stack with what `lookup` answers for it. Each place
/// remembers its last answer, and an answer never changes: a shape keeps its
/// fields, and a module belongs to one image. Clobbers `s_i32_2` and `s_i32_3`.
pub(super) fn emit_cached(em: &mut FnEmitter<'_, '_>, lookup: impl FnOnce(&mut FnEmitter<'_, '_>)) {
    let heap = &mut em.ctx.heap;
    let cache = heap.next_cache;
    heap.next_cache += 1;
    push_ops(
        em,
        &[
            I::LocalSet(em.s_i32_2),
            I::GlobalGet(cache),
            I::I64Const(32),
            I::I64ShrU,
            I::I32WrapI64,
            I::LocalGet(em.s_i32_2),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I32));
    push_ops(em, &[I::GlobalGet(cache), I::I32WrapI64]);
    em.push_else();
    em.f.instruction(&I::LocalGet(em.s_i32_2));
    lookup(em);
    push_ops(
        em,
        &[
            I::LocalSet(em.s_i32_3),
            I::LocalGet(em.s_i32_2),
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::LocalGet(em.s_i32_3),
            I::I64ExtendI32U,
            I::I64Or,
            I::GlobalSet(cache),
            I::LocalGet(em.s_i32_3),
        ],
    );
    em.pop_end();
}

/// Reads the constructor in the local `object`: `s_i32_1` is its tag, `s_i32_2`
/// the count of its ordinary fields and `s_i32_3` that of all its fields.
pub(in super::super) fn emit_tag(em: &mut FnEmitter<'_, '_>, object: u32) {
    em.f.instruction(&I::LocalGet(object));
    emit_has_tag(em, TAG_NOMINAL);
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::I32WrapI64,
            I::LocalSet(em.s_i32_1),
            I::I32Const(0),
            I::LocalSet(em.s_i32_2),
            I::I32Const(0),
            I::LocalSet(em.s_i32_3),
        ],
    );
    em.push_else();
    em.f.instruction(&I::LocalGet(object));
    emit_object_kind(em);
    em.f.instruction(&I::Drop);
    emit_no_constructor(em);
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(META, 1)),
            I::LocalSet(em.s_i32_2),
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::LocalSet(em.s_i32_3),
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::LocalSet(em.s_i32_1),
        ],
    );
    em.pop_end();
}

/// Leaves whether the kind in `s_i32_2` is not that of a list with its own items.
fn emit_no_list(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_LIST)),
            I::I32Ne,
            I::LocalGet(em.s_i32_2),
            I::I32Const(i32::from(OBJ_FLAT_LIST)),
            I::I32Ne,
            I::I32And,
        ],
    );
}

/// Reads the list on the stack: `s_i64_2` points to the object with its items,
/// whose address is `s_i32_1`, `s_i32_2` is the index of the first of them and
/// `s_i32_3` their count.
pub(super) fn emit_view_of(em: &mut FnEmitter<'_, '_>) {
    emit_object_kind(em);
    push_ops(em, &[I::I32Const(i32::from(OBJ_LIST_SLICE)), I::I32Eq]);
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            // the index of the first item waits on the stack
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(FIRST_SLOT + 8, 2)),
            I::LocalSet(em.s_i32_3),
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT, 3)),
        ],
    );
    emit_object_kind(em);
    em.f.instruction(&I::Drop);
    emit_no_list(em);
    bail_if(em);
    em.f.instruction(&I::LocalSet(em.s_i32_2));
    em.push_else();
    emit_no_list(em);
    bail_if(em);
    push_ops(
        em,
        &[
            I::I32Const(0),
            I::LocalSet(em.s_i32_2),
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::LocalSet(em.s_i32_3),
        ],
    );
    em.pop_end();
}

/// Puts the length of the list in the local `list` into `s_i32_3`. A tuple has
/// a length too.
fn emit_length(em: &mut FnEmitter<'_, '_>, list: u32) {
    em.f.instruction(&I::LocalGet(list));
    emit_object_kind(em);
    push_ops(em, &[I::I32Const(i32::from(OBJ_TAGGED)), I::I32Eq]);
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(TAG_TUPLE.raw().cast_signed()),
            I::I32Ne,
        ],
    );
    bail_if(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::LocalSet(em.s_i32_3),
        ],
    );
    em.push_else();
    em.f.instruction(&I::LocalGet(list));
    emit_view_of(em);
    em.pop_end();
}

/// Leaves the place of the closure `function` in the table, which is its code.
pub(in super::super) fn emit_closure_index(em: &mut FnEmitter<'_, '_>, function: u32) {
    em.f.instruction(&I::LocalGet(function));
    emit_has_tag(em, TAG_STATIC_CLOSURE);
    em.push_if(BlockType::Result(ValType::I32));
    push_ops(em, &[I::LocalGet(function), I::I32WrapI64]);
    em.push_else();
    em.f.instruction(&I::LocalGet(function));
    emit_expect_object(em, OBJ_CLOSURE);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(META, 1)),
            I::GlobalGet(GL_EXECUTION),
            I::I32Ne,
        ],
    );
    bail_if(em);
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I32Load(mem0(AUX, 2))]);
    emit_cached(em, |em| {
        em.f.instruction(&I::Call(IMP_CLOSURE_CODE));
    });
    em.pop_end();
}
