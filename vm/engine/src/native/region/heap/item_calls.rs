//! Applying a closure to the items of a list where they are, which `item_views`
//! has versions of functions for.

use flick_core::ir::memory::ListCallbackIntrinsic as Op;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit::emit_fuel_tick;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::UNKNOWN_TABLE_IDX;
use super::callbacks::{
    Locals, emit_add_result, emit_empty, emit_item, emit_put_flat, emit_step, if_answered, is_map,
};
use super::counts::{address, push};
use super::emit::{bail_if, emit_closure_index};
use super::flat_items::{emit_read_item_at, is_flat};
use super::flat_lists::is_one_of;
use super::item_views::{ITEM_POINTER, push_header, push_item_in_list};
use super::loops::emit_check_call;
use super::strings::emit_return_after_bailout;
use super::{FN_COPY, FN_PICK, FN_VERSION};

const NUMBER: BlockType = BlockType::Result(ValType::I32);

/// The closure needs an object for the item.
pub(super) const OBJECT: i32 = 0;
/// The closure has a version that only reads the item.
const READS: i32 = 1;
/// The closure has a version that changes the item where it is.
const CHANGES: i32 = 2;
/// The closure is not known yet.
const UNKNOWN: i32 = 3;

/// The code of no closure, not even of one whose code is not known.
const NO_CLOSURE: i32 = -2;

/// Takes the code of a closure and returns which version it has.
pub(super) fn version(reading: &[u32], changing: &[u32]) -> Body {
    let code = 0;
    let mut f = Body::new(1, []);
    is_one_of(&mut f, code, reading);
    push(&mut f, &[I::If(NUMBER), I::I32Const(READS), I::Else]);
    is_one_of(&mut f, code, changing);
    push(&mut f, &[I::I32Const(1), I::I32Shl, I::End, I::End]);
    f
}

/// How `op` gives an item in a list to a function with a version that `changes` it
/// or does not.
pub(super) const fn mode(op: Op, changes: bool) -> i32 {
    match (is_map(op), changes) {
        (true, true) => CHANGES,
        (false, true) => OBJECT,
        (_, false) => READS,
    }
}

/// Whether each item has a closure of its own, which the one that `op` is given
/// returns.
pub(super) const fn has_own_closures(op: Op) -> bool {
    matches!(op, Op::Fold | Op::MapIndexed)
}

/// Sets `l.mode` for the first item of a list, whose items `l.object` has.
pub(super) fn emit_first_mode(
    em: &mut FnEmitter<'_, '_>,
    op: Op,
    l: &Locals,
    closure: u32,
    list: u32,
) {
    if let Some(known) = &l.known {
        push_ops(em, &is_flat(l.object));
        let mode = if l.is_object_needed() || !is_map(op) {
            known.mode
        } else {
            UNKNOWN
        };
        push_ops(em, &[I::I32Const(mode), I::I32Mul, I::LocalTee(l.mode)]);
        em.push_if(BlockType::Empty);
        if mode == UNKNOWN {
            emit_new_mode(em, op, l, list, &[I::I32Const(known.mode)]);
        }
        em.pop_end();
        return;
    }
    push_ops(em, &[I::I32Const(NO_CLOSURE), I::LocalSet(l.version)]);
    if op == Op::FoldRight {
        // it gives the closure the item first, which keeps it
        push_ops(em, &[I::I32Const(OBJECT), I::LocalSet(l.mode)]);
    } else {
        push_ops(em, &is_flat(l.object));
        push_ops(em, &[I::I32Const(UNKNOWN), I::I32Mul, I::LocalSet(l.mode)]);
    }
    if !has_own_closures(op) {
        emit_mode(em, op, l, closure, list);
    }
}

/// Sets `l.version` to the code of `closure`, which the next item goes to, and
/// `l.mode` to how it gets that.
pub(super) fn emit_mode(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals, closure: u32, list: u32) {
    let code = em.s_i32_2;
    emit_closure_index(em, closure);
    push_ops(em, &[I::LocalTee(code), I::LocalGet(l.version), I::I32Ne]);
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(code),
            I::LocalTee(l.version),
            I::I32Const(UNKNOWN_TABLE_IDX.cast_signed()),
            I::I32Eq,
        ],
    );
    bail_if(em);
    em.f.instruction(&I::LocalGet(l.mode));
    em.push_if(BlockType::Empty);
    let version = [I::LocalGet(l.version), I::Call(FN_VERSION)];
    emit_new_mode(em, op, l, list, &version);
    em.pop_end();
    em.pop_end();
}

/// Sets `l.mode` when the list was flat so far and the closure is another one, for
/// which `version` leaves how that gets an item.
fn emit_new_mode(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals, list: u32, version: &[I<'_>]) {
    push_ops(em, version);
    if !is_map(op) {
        push_ops(em, &[I::I32Const(READS), I::I32Eq, I::LocalSet(l.mode)]);
        return;
    }
    push_ops(
        em,
        &[
            I::I32Const(OBJECT),
            // the first item decides where the results go
            I::LocalGet(l.mode),
            I::I32Const(UNKNOWN),
            I::I32Eq,
            I::Select,
            I::LocalTee(l.mode),
            I::I32Const(READS),
            I::I32Eq,
            I::LocalGet(l.second),
            I::I32And,
        ],
    );
    em.push_if(BlockType::Empty);
    // the results are other objects, so the list can stay as it is
    emit_empty(em, l.acc);
    push_ops(em, &[I::I32Const(0), I::LocalSet(l.second)]);
    em.pop_end();
    push_ops(
        em,
        &[
            I::LocalGet(l.mode),
            I::I32Const(CHANGES),
            I::I32Eq,
            I::LocalGet(l.second),
            I::I32Eqz,
            I::I32And,
        ],
    );
    em.push_if(BlockType::Empty);
    em.drop_value(l.acc);
    push_ops(
        em,
        &[I::LocalGet(list), I::Call(FN_COPY), I::LocalTee(list)],
    );
    push_ops(em, &[I::LocalSet(l.acc)]);
    emit_return_after_bailout(em);
    address(&mut em.f, list);
    push_ops(
        em,
        &[
            I::LocalSet(l.object),
            I::I32Const(0),
            I::LocalSet(l.first),
            I::I32Const(1),
            I::LocalSet(l.second),
        ],
    );
    em.pop_end();
}

/// Sets `l.item` to the item at `l.at` as the closure gets it.
pub(super) fn emit_next_item(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    let can_stay = !l.is_object_needed();
    if can_stay {
        em.f.instruction(&I::LocalGet(l.mode));
        em.push_if(BlockType::Empty);
        let at = [I::LocalGet(l.first), I::LocalGet(l.at), I::I32Add];
        push_item_in_list(em, l.object, &at);
        em.f.instruction(&I::LocalSet(l.item));
        em.push_else();
    }
    emit_item(em, l, is_map(op).then_some(l.second));
    if keeps_item(op) {
        em.dup_value(l.item);
    }
    if can_stay {
        em.pop_end();
    }
}

/// Applies `closure`, which has the code `l.version`, to the item at `l.at` for
/// `l.result`.
pub(super) fn emit_call(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals, closure: u32) {
    emit_next_item(em, op, l);
    emit_fuel_tick(em);
    let functions = i32::try_from(em.ctx.bytecode.functions.len()).expect("functions fit i32");
    push_ops(
        em,
        &[
            I::LocalGet(closure),
            I::LocalGet(l.item),
            I::LocalGet(l.version),
            I::I32Const(functions),
            I::I32Const(0),
            I::LocalGet(l.mode),
            I::Select,
            I::I32Add,
            I::CallIndirect {
                type_index: em.ctx.apply_type_idx,
                table_index: 0,
            },
            I::LocalSet(l.result),
        ],
    );
    emit_check_call(em);
}

/// Whether the step of `op` still uses the item.
const fn keeps_item(op: Op) -> bool {
    matches!(op, Op::Filter | Op::Partition | Op::Find)
}

/// Emits the step of `op` for the answer `l.result`.
pub(super) fn emit_any_step(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    if (is_map(op) || keeps_item(op)) && !l.is_object_needed() {
        em.f.instruction(&I::LocalGet(l.mode));
        em.push_if(BlockType::Empty);
        emit_step_in_list(em, op, l);
        em.push_else();
        emit_step(em, op, l);
        em.pop_end();
    } else {
        emit_step(em, op, l);
    }
}

/// What `op` does with `l.result`, the answer for an item that is still in its
/// list.
fn emit_step_in_list(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    match op {
        Op::Map | Op::MapIndexed => {
            push_ops(em, &[I::LocalGet(l.mode), I::I32Const(READS), I::I32Eq]);
            em.push_if(BlockType::Empty);
            emit_add_result(em, l);
            em.push_else();
            push_header(em, l.object);
            push_ops(
                em,
                &[
                    I::I64Const(ITEM_POINTER),
                    I::I64Or,
                    I::LocalGet(l.result),
                    I::I64Ne,
                ],
            );
            em.push_if(BlockType::Empty);
            emit_other_result(em, l);
            em.pop_end();
            em.pop_end();
        }
        Op::Filter => {
            if_answered(em, l, true);
            emit_pick(em, l, l.acc);
            em.pop_end();
        }
        Op::Partition => {
            if_answered(em, l, true);
            emit_pick(em, l, l.acc);
            em.push_else();
            emit_pick(em, l, l.others);
            em.pop_end();
        }
        Op::Find => {
            if_answered(em, l, true);
            emit_item(em, l, None);
            em.push_else();
            // the step drops the item, which this is no pointer to
            push_ops(em, &[I::I64Const(0), I::LocalSet(l.item)]);
            em.pop_end();
            emit_step(em, op, l);
        }
        _ => emit_step(em, op, l),
    }
}

/// Puts `l.result`, another object than the item, in the place of the item.
fn emit_other_result(em: &mut FnEmitter<'_, '_>, l: &Locals) {
    let at = [I::LocalGet(l.first), I::LocalGet(l.at), I::I32Add];
    emit_read_item_at(em, l.object, &at, l.item, Some(l.second));
    em.drop_value(l.item);
    emit_put_flat(em, l);
    push_ops(em, &is_flat(l.object));
    push_ops(
        em,
        &[
            I::LocalGet(l.second),
            I::I32And,
            I::I32Const(1),
            I::I32Shl,
            I::LocalSet(l.mode),
        ],
    );
}

/// Adds a copy of the item at `l.at` to the new list in the local `list`.
fn emit_pick(em: &mut FnEmitter<'_, '_>, l: &Locals, list: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(list),
            I::LocalGet(l.object),
            I::LocalGet(l.first),
            I::LocalGet(l.at),
            I::I32Add,
            I::Call(FN_PICK),
            I::LocalSet(list),
        ],
    );
    emit_return_after_bailout(em);
}
