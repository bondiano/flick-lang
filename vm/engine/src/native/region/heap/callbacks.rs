//! List functions that apply a closure to each item.

use flick_core::ir::memory::ListCallbackIntrinsic as Op;
use flick_vm_core::flat::{FlatVal, OBJ_TAGGED, TAG_LIST, TAG_NONE, TAG_SOME, TAG_TUPLE};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::arena::mem0;
use super::super::emit_call_ops::emit_indirect_apply;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_i32, push_ops};
use super::emit::{AUX, FIRST_SLOT, bail_if, emit_expect_object, emit_view_of, set_slot};
use super::make::{emit_constructor, push_pointer};
use super::strings::emit_return_after_bailout;
use super::{FN_ADD, FN_APPEND};

/// The locals of a call. The closure and the list stay in their slots.
#[derive(Clone, Copy)]
struct Locals {
    closure: u32,
    /// What a fold has so far, or the list that is made.
    acc: u32,
    /// The items `List.partition` refuses.
    others: u32,
    item: u32,
    result: u32,
    /// The address of the first item.
    first: u32,
    len: u32,
    at: u32,
}

pub(super) fn emit(em: &mut FnEmitter<'_, '_>, dst: usize, op: Op, args: &[usize]) {
    let list = em.slot(*args.last().expect("a list"));
    let [others, acc, item, result, first, len, at, _] =
        em.cb_locals.expect("a function with a callback has them");
    let l = Locals {
        closure: em.slot(args[0]),
        acc,
        others,
        item,
        result,
        first,
        len,
        at,
    };
    let is_backward = op == Op::FoldRight;

    em.f.instruction(&I::LocalGet(list));
    emit_view_of(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::LocalGet(em.s_i32_2),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalSet(l.first),
            I::LocalGet(em.s_i32_3),
            I::LocalSet(l.len),
            if is_backward {
                I::LocalGet(l.len)
            } else {
                I::I32Const(0)
            },
            I::LocalSet(l.at),
        ],
    );
    emit_start(em, op, &l, args);

    // an answer found early leaves the outer block
    em.push_block(BlockType::Empty);
    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    push_ops(
        em,
        &[
            I::LocalGet(l.at),
            if is_backward {
                I::I32Const(0)
            } else {
                I::LocalGet(l.len)
            },
            I::I32Eq,
            I::BrIf(1),
        ],
    );
    let step = [
        I::LocalGet(l.at),
        I::I32Const(if is_backward { -1 } else { 1 }),
        I::I32Add,
        I::LocalSet(l.at),
    ];
    if is_backward {
        push_ops(em, &step);
    }
    push_ops(
        em,
        &[
            I::LocalGet(l.first),
            I::LocalGet(l.at),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(l.item),
        ],
    );
    emit_apply(em, op, &l);
    emit_step(em, op, &l);
    if !is_backward {
        push_ops(em, &step);
    }
    em.f.instruction(&I::Br(0));
    em.pop_end();
    em.pop_end();
    emit_end(em, op, &l);
    em.pop_end();
    em.drop_value(l.closure);
    em.drop_value(list);
    em.f.instruction(&I::LocalGet(l.result));
    set_slot(em, dst);
}

fn emit_start(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals, args: &[usize]) {
    let lists: &[u32] = match op {
        Op::Fold | Op::FoldRight => {
            let seed = em.slot(args[1]);
            push_ops(em, &[I::LocalGet(seed), I::LocalSet(l.acc)]);
            &[]
        }
        Op::MapIndexed | Op::Filter | Op::FilterMap | Op::FlatMap => &[l.acc],
        Op::Partition => &[l.acc, l.others],
        Op::Find | Op::FindIndex | Op::Any | Op::All => &[],
    };
    for &list in lists {
        emit_constructor(em, TAG_LIST, 0, &[]);
        push_pointer(em);
        em.f.instruction(&I::LocalSet(list));
    }
}

/// Applies the closure to the item, which the list keeps, for `l.result`.
fn emit_apply(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    em.dup_value(l.closure);
    match op {
        Op::MapIndexed => {
            em.f.instruction(&I::LocalGet(l.at));
            emit_box_i32(em);
            em.f.instruction(&I::LocalSet(l.result));
            emit_indirect_apply(em, l.result, l.closure, l.result, false);
            em.dup_value(l.item);
            emit_indirect_apply(em, l.result, l.result, l.item, false);
        }
        Op::Fold => {
            emit_indirect_apply(em, l.result, l.closure, l.acc, false);
            em.dup_value(l.item);
            emit_indirect_apply(em, l.result, l.result, l.item, false);
        }
        Op::FoldRight => {
            em.dup_value(l.item);
            emit_indirect_apply(em, l.result, l.closure, l.item, false);
            emit_indirect_apply(em, l.result, l.result, l.acc, false);
        }
        _ => {
            em.dup_value(l.item);
            emit_indirect_apply(em, l.result, l.closure, l.item, false);
        }
    }
}

/// Goes on in the block of an `if` when the closure answered `expected`.
fn if_answered(em: &mut FnEmitter<'_, '_>, l: &Locals, expected: bool) {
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
fn emit_add(em: &mut FnEmitter<'_, '_>, list: u32, item: u32) {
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

fn emit_step(em: &mut FnEmitter<'_, '_>, op: Op, l: &Locals) {
    // from inside of an `if` in the loop
    let found = I::Br(3);
    match op {
        Op::Fold | Op::FoldRight => {
            push_ops(em, &[I::LocalGet(l.result), I::LocalSet(l.acc)]);
        }
        Op::MapIndexed => emit_add(em, l.acc, l.result),
        Op::FlatMap => {
            push_ops(
                em,
                &[
                    I::LocalGet(l.acc),
                    I::LocalGet(l.result),
                    I::Call(FN_APPEND),
                    I::LocalSet(l.acc),
                ],
            );
            emit_return_after_bailout(em);
        }
        Op::Filter => {
            if_answered(em, l, true);
            em.dup_value(l.item);
            emit_add(em, l.acc, l.item);
            em.pop_end();
        }
        Op::Partition => {
            em.dup_value(l.item);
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
            if op == Op::Find {
                em.dup_value(l.item);
            } else {
                em.f.instruction(&I::LocalGet(l.at));
                emit_box_i32(em);
                em.f.instruction(&I::LocalSet(l.item));
            }
            emit_constructor(em, TAG_SOME, 1, &[l.item]);
            push_pointer(em);
            push_ops(em, &[I::LocalSet(l.result), found]);
            em.pop_end();
        }
        // the answer that ends the search is the result
        Op::Any | Op::All => {
            if_answered(em, l, op == Op::Any);
            em.f.instruction(&found);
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
