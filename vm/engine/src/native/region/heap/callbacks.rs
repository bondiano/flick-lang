//! List functions that apply a closure to each item.

use flick_core::ir::memory::ListCallbackIntrinsic as Op;
use flick_vm_core::flat::{FlatVal, OBJ_TAGGED, TAG_LIST, TAG_NONE, TAG_SOME, TAG_TUPLE};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::emit_call_ops::{emit_indirect_apply, emit_stack_enter, emit_stack_leave};
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_i32, push_ops};
use super::super::layout::{mem0, val_unit};
use super::callees::{self, Known};
use super::counts::{COUNT, address, is_new};
use super::emit::{AUX, FIRST_SLOT, bail_if, emit_expect_object, emit_view_of, set_slot};
use super::flat_items::{emit_read_item_at, is_flat};
use super::item_calls::{
    OBJECT, emit_any_step, emit_call, emit_first_mode, emit_mode, has_own_closures,
};
use super::make::{emit_constructor, push_pointer};
use super::strings::emit_return_after_bailout;
use super::{FN_ADD, FN_APPEND, FN_PUT, FN_SIZED, FN_START};

/// The locals of a list function. Its arguments stay in their slots.
#[derive(Clone, Copy)]
pub(super) struct Locals {
    /// What a fold has so far, or the list that is made.
    pub(super) acc: u32,
    /// The other list that is made.
    pub(super) others: u32,
    pub(super) item: u32,
    pub(super) result: u32,
    /// The address of the object with the items.
    pub(super) object: u32,
    /// The index of the first item there.
    pub(super) first: u32,
    pub(super) len: u32,
    pub(super) at: u32,
    /// `object` of another list, or whether a map changes its list in place.
    pub(super) second: u32,
    /// `first` of the other list.
    pub(super) second_first: u32,
    /// How the closure gets the item, and the code of the closure.
    pub(super) mode: u32,
    pub(super) version: u32,
    /// The depth of the block that an answer found early leaves.
    found: u32,
    /// What the closure runs, when the code tells.
    pub(super) known: Option<Known>,
}

impl Locals {
    /// Whether no item can stay in its list.
    pub(super) fn is_object_needed(&self) -> bool {
        self.known.is_some_and(|known| known.mode == OBJECT)
    }

    pub(super) fn of(em: &FnEmitter<'_, '_>) -> Self {
        let [
            others,
            acc,
            item,
            result,
            object,
            first,
            len,
            at,
            second,
            second_first,
            mode,
            version,
        ] = em
            .cb_locals
            .expect("a function with a list function has them");
        Self {
            acc,
            others,
            item,
            result,
            object,
            first,
            len,
            at,
            second,
            second_first,
            mode,
            version,
            found: 0,
            known: None,
        }
    }
}

pub(super) fn emit(em: &mut FnEmitter<'_, '_>, dst: usize, op: Op, args: &[usize]) {
    let closure = em.slot(args[0]);
    let list = em.slot(*args.last().expect("a list"));
    let l = Locals {
        known: callees::known(em, op, args[0]),
        ..Locals::of(em)
    };
    emit_find(em, list, &l);
    if is_map(op) {
        emit_is_own(em, list, l.object);
        push_ops(em, &[I::LocalTee(l.second)]);
        em.push_if(BlockType::Empty);
        push_ops(em, &[I::LocalGet(list), I::LocalSet(l.acc)]);
        em.push_else();
        emit_empty(em, l.acc);
        em.pop_end();
    }
    emit_first_mode(em, op, &l, closure, list);
    emit_start(em, op, &l, args);

    emit_stack_enter(em);
    // an answer found early leaves the block
    em.push_block(BlockType::Empty);
    let l = Locals {
        found: em.dispatch_depth,
        ..l
    };
    emit_times(em, &l, op == Op::FoldRight, |em| {
        emit_turn(em, op, &l, closure, list);
    });
    emit_end(em, op, &l);
    em.pop_end();
    emit_stack_leave(em);
    em.drop_value(closure);
    if is_map(op) {
        push_ops(em, &[I::LocalGet(l.second), I::I32Eqz]);
        em.push_if(BlockType::Empty);
    }
    em.drop_value(list);
    if is_map(op) {
        em.pop_end();
    }
    em.f.instruction(&I::LocalGet(l.result));
    set_slot(em, dst);
}

/// Applies the closure to the item at `l.at`, where the list has it if the closure
/// can do with that.
fn emit_turn(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals, closure: u32, list: u32) {
    if let Some(known) = &l.known {
        callees::emit_call(em, op, l, closure, known);
        emit_any_step(em, op, l);
        return;
    }
    let mut applied = closure;
    if has_own_closures(op) {
        let first = if op == Op::Fold {
            l.acc
        } else {
            em.f.instruction(&I::LocalGet(l.at));
            emit_box_i32(em);
            em.f.instruction(&I::LocalSet(l.result));
            l.result
        };
        em.dup_value(closure);
        emit_indirect_apply(em, l.result, closure, first);
        applied = l.result;
        emit_mode(em, op, l, applied, list);
    } else {
        em.dup_value(closure);
    }
    emit_call(em, op, l, applied);
    if op == Op::FoldRight {
        emit_indirect_apply(em, l.result, l.result, l.acc);
    }
    emit_any_step(em, op, l);
}

pub(super) const fn is_map(op: Op) -> bool {
    matches!(op, Op::Map | Op::MapIndexed)
}

/// Leaves whether the code can change the local `list`, whose items `object`
/// has: it is a new list, not a part of one, and nothing else has it.
pub(super) fn emit_is_own(em: &mut FnEmitter<'_, '_>, list: u32, object: u32) {
    is_new(&mut em.f, list);
    em.push_if(BlockType::Result(ValType::I32));
    // a slice has its items somewhere else
    address(&mut em.f, list);
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::I32Eq,
            I::LocalGet(object),
            I::I32Load(mem0(COUNT, 2)),
            I::I32Const(1),
            I::I32Eq,
            I::I32And,
        ],
    );
    em.push_else();
    em.f.instruction(&I::I32Const(0));
    em.pop_end();
}

/// Stores the local `item` at `at` of the list at `object`, which is not flat.
pub(super) fn emit_put(em: &mut FnEmitter<'_, '_>, object: u32, at: u32, item: u32) {
    em.heap_store(&[
        I::LocalGet(object),
        I::LocalGet(at),
        I::I32Const(3),
        I::I32Shl,
        I::I32Add,
        I::LocalGet(item),
        I::I64Store(mem0(FIRST_SLOT, 3)),
    ]);
}

/// Sets `l.object`, `l.first` and `l.len` to where the items of the local `list`
/// are and their count.
pub(super) fn emit_find(em: &mut FnEmitter<'_, '_>, list: u32, l: &Locals) {
    em.f.instruction(&I::LocalGet(list));
    emit_view_of(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::LocalSet(l.object),
            I::LocalGet(em.s_i32_2),
            I::LocalSet(l.first),
            I::LocalGet(em.s_i32_3),
            I::LocalSet(l.len),
        ],
    );
}

/// Runs `body` with `l.at` at every index below `l.len`, in a block and a loop
/// of its own.
pub(super) fn emit_times(
    em: &mut FnEmitter<'_, '_>,
    l: &Locals,
    is_backward: bool,
    body: impl FnOnce(&mut FnEmitter<'_, '_>),
) {
    let (start, end) = if is_backward {
        (I::LocalGet(l.len), I::I32Const(0))
    } else {
        (I::I32Const(0), I::LocalGet(l.len))
    };
    let step = [
        I::LocalGet(l.at),
        I::I32Const(if is_backward { -1 } else { 1 }),
        I::I32Add,
        I::LocalSet(l.at),
    ];
    push_ops(em, &[start, I::LocalSet(l.at)]);
    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    push_ops(em, &[I::LocalGet(l.at), end, I::I32Eq, I::BrIf(1)]);
    if is_backward {
        push_ops(em, &step);
    }
    body(em);
    if !is_backward {
        push_ops(em, &step);
    }
    em.f.instruction(&I::Br(0));
    em.pop_end();
    em.pop_end();
}

/// Sets `l.item` to the item at `l.at`, which the code owns then. The list loses
/// it when the local `takes` is not 0.
pub(super) fn emit_item(em: &mut FnEmitter<'_, '_>, l: &Locals, takes: Option<u32>) {
    let at = [I::LocalGet(l.first), I::LocalGet(l.at), I::I32Add];
    emit_read_item_at(em, l.object, &at, l.item, takes);
}

/// Sets the local `list` to a new list, which a closure or a step fills.
pub(super) fn emit_empty(em: &mut FnEmitter<'_, '_>, list: u32) {
    emit_constructor(em, TAG_LIST, 0, &[]);
    push_pointer(em);
    em.f.instruction(&I::LocalSet(list));
}

fn emit_start(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals, args: &[usize]) {
    let lists: &[u32] = match op {
        Op::Fold | Op::FoldRight => {
            let seed = em.slot(args[1]);
            push_ops(em, &[I::LocalGet(seed), I::LocalSet(l.acc)]);
            &[]
        }
        Op::Filter | Op::FilterMap | Op::FlatMap => &[l.acc],
        Op::Partition => &[l.acc, l.others],
        Op::Map | Op::MapIndexed | Op::Find | Op::FindIndex | Op::Any | Op::All => &[],
    };
    for &list in lists {
        emit_empty(em, list);
    }
}

/// Goes on in the block of an `if` when the closure answered `expected`.
pub(super) fn if_answered(em: &mut FnEmitter<'_, '_>, l: &Locals, expected: bool) {
    push_ops(
        em,
        &[
            I::LocalGet(l.result),
            I::I64Const(FlatVal::from_bool(expected).raw().cast_signed()),
            I::I64Eq,
        ],
    );
    em.push_if(BlockType::Empty);
}

/// Adds the local `item`, which this takes, to the new list in the local `list`.
pub(super) fn emit_add(em: &mut FnEmitter<'_, '_>, list: u32, item: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(list),
            I::LocalGet(item),
            I::Call(FN_ADD),
            I::LocalSet(list),
        ],
    );
    emit_return_after_bailout(em);
}

/// Adds the items of the local `items`, a list this takes, to the one in the
/// local `list`.
pub(super) fn emit_add_all(em: &mut FnEmitter<'_, '_>, list: u32, items: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(list),
            I::LocalGet(items),
            I::Call(FN_APPEND),
            I::LocalSet(list),
        ],
    );
    emit_return_after_bailout(em);
}

/// Puts `l.result` in the place of the item at `l.at` in the flat list `l.acc`,
/// which nothing else has. The other items go to a new list when the first does
/// not fit there any more.
pub(super) fn emit_put_flat(em: &mut FnEmitter<'_, '_>, l: &Locals) {
    push_ops(
        em,
        &[
            I::LocalGet(l.acc),
            I::LocalGet(l.at),
            I::LocalGet(l.result),
            I::Call(FN_PUT),
            I::LocalSet(l.result),
        ],
    );
    emit_return_after_bailout(em);
    push_ops(
        em,
        &[
            I::LocalGet(l.result),
            I::LocalGet(l.acc),
            I::I64Eq,
            I::LocalSet(l.second),
            I::LocalGet(l.result),
            I::LocalSet(l.acc),
        ],
    );
}

/// Goes on with a flat list when the first of the results starts one, as the
/// list `l.acc` that would keep them is not flat.
fn emit_start_flat(em: &mut FnEmitter<'_, '_>, l: &Locals) {
    push_ops(em, &[I::LocalGet(l.at), I::I32Eqz]);
    em.push_if(BlockType::Empty);
    emit_first_of(em, l, FN_START);
    em.f.instruction(&I::LocalGet(em.s_i32_1));
    em.push_if(BlockType::Empty);
    push_pointer(em);
    push_ops(
        em,
        &[
            I::LocalSet(l.acc),
            I::I32Const(0),
            I::LocalSet(l.second),
            // the closure took the first item, and the old list is still to be dropped
            I::I64Const(val_unit().cast_signed()),
            I::LocalSet(l.others),
        ],
    );
    emit_put(em, l.object, l.at, l.others);
    em.pop_end();
    em.pop_end();
}

/// Sets `s_i32_1` to the address of the list that `start` makes for as many results
/// as there are items, when `l.result` is the first.
fn emit_first_of(em: &mut FnEmitter<'_, '_>, l: &Locals, start: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(l.result),
            I::LocalGet(l.len),
            I::Call(start),
            I::LocalSet(em.s_i32_1),
        ],
    );
    emit_return_after_bailout(em);
}

/// Adds `l.result` to the new list `l.acc`. The first result brings one with room
/// for all.
pub(super) fn emit_add_result(em: &mut FnEmitter<'_, '_>, l: &Locals) {
    push_ops(em, &[I::LocalGet(l.at), I::I32Eqz]);
    em.push_if(BlockType::Empty);
    em.drop_value(l.acc);
    emit_first_of(em, l, FN_SIZED);
    push_pointer(em);
    em.f.instruction(&I::LocalSet(l.acc));
    em.pop_end();
    emit_add(em, l.acc, l.result);
}

pub(super) fn emit_step(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    match op {
        Op::Fold | Op::FoldRight => {
            push_ops(em, &[I::LocalGet(l.result), I::LocalSet(l.acc)]);
        }
        Op::Map | Op::MapIndexed => {
            em.f.instruction(&I::LocalGet(l.second));
            em.push_if(BlockType::Empty);
            push_ops(em, &is_flat(l.object));
            em.push_if(BlockType::Empty);
            emit_put_flat(em, l);
            em.push_else();
            emit_start_flat(em, l);
            em.f.instruction(&I::LocalGet(l.second));
            em.push_if(BlockType::Empty);
            emit_put(em, l.object, l.at, l.result);
            em.push_else();
            emit_add(em, l.acc, l.result);
            em.pop_end();
            em.pop_end();
            em.push_else();
            emit_add_result(em, l);
            em.pop_end();
        }
        Op::FlatMap => emit_add_all(em, l.acc, l.result),
        Op::Filter => {
            if_answered(em, l, true);
            emit_add(em, l.acc, l.item);
            em.push_else();
            em.drop_value(l.item);
            em.pop_end();
        }
        Op::Partition => {
            if_answered(em, l, true);
            emit_add(em, l.acc, l.item);
            em.push_else();
            emit_add(em, l.others, l.item);
            em.pop_end();
        }
        Op::FilterMap => {
            let none = FlatVal::nominal(TAG_NONE.raw()).raw().cast_signed();
            push_ops(em, &[I::LocalGet(l.result), I::I64Const(none), I::I64Ne]);
            em.push_if(BlockType::Empty);
            em.f.instruction(&I::LocalGet(l.result));
            emit_expect_object(em, OBJ_TAGGED);
            push_ops(
                em,
                &[
                    I::LocalGet(em.s_i32_1),
                    I::I32Load(mem0(AUX, 2)),
                    I::I32Const(TAG_SOME.raw().cast_signed()),
                    I::I32Ne,
                ],
            );
            bail_if(em);
            push_ops(
                em,
                &[
                    I::LocalGet(em.s_i32_1),
                    I::I64Load(mem0(FIRST_SLOT, 3)),
                    I::LocalSet(l.item),
                ],
            );
            em.dup_value(l.item);
            em.drop_value(l.result);
            emit_add(em, l.acc, l.item);
            em.pop_end();
        }
        Op::Find | Op::FindIndex => {
            if_answered(em, l, true);
            if op == Op::FindIndex {
                em.f.instruction(&I::LocalGet(l.at));
                emit_box_i32(em);
                em.f.instruction(&I::LocalSet(l.item));
            }
            emit_constructor(em, TAG_SOME, 1, &[l.item]);
            push_pointer(em);
            em.f.instruction(&I::LocalSet(l.result));
            em.f.instruction(&I::Br(em.dispatch_depth - l.found));
            em.pop_end();
            if op == Op::Find {
                em.drop_value(l.item);
            }
        }
        // the answer that ends the search is the result
        Op::Any | Op::All => {
            if_answered(em, l, op == Op::Any);
            em.f.instruction(&I::Br(em.dispatch_depth - l.found));
            em.pop_end();
        }
    }
}

fn set_constant(em: &mut FnEmitter<'_, '_>, local: u32, value: FlatVal) {
    push_ops(
        em,
        &[I::I64Const(value.raw().cast_signed()), I::LocalSet(local)],
    );
}

/// The result when every item was visited.
fn emit_end(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    match op {
        Op::Find | Op::FindIndex => {
            set_constant(em, l.result, FlatVal::nominal(TAG_NONE.raw()));
        }
        Op::Any | Op::All => {
            set_constant(em, l.result, FlatVal::from_bool(op == Op::All));
        }
        Op::Partition => {
            emit_constructor(em, TAG_TUPLE, 2, &[l.acc, l.others]);
            push_pointer(em);
            em.f.instruction(&I::LocalSet(l.result));
        }
        _ => push_ops(em, &[I::LocalGet(l.acc), I::LocalSet(l.result)]),
    }
}
