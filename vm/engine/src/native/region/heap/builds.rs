//! List functions that make a list without a closure.

use flick_core::ir::memory::{Intrinsic, ListIntrinsic as Op};
use flick_vm_core::flat::{OBJ_TAGGED, TAG_TUPLE};
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_i32, push_ops};
use super::super::layout::TAG_INT;
use super::super::layout::{GL_FUEL, mem0};
use super::callbacks::{
    Locals, emit_add, emit_add_all, emit_empty, emit_find, emit_is_own, emit_item, emit_put,
    emit_times,
};
use super::emit::{
    AUX, FIRST_SLOT, SLOTS, bail_if, emit_expect_object, emit_has_tag, emit_view_of, set_slot,
};
use super::flat_items::{emit_read_item_at, is_flat};
use super::make::{emit_constructor, push_pointer};
use super::slices::emit_rest;
use super::{FN_FITS, FN_SET};

/// Whether there is code for `kind` here.
pub(super) const fn is_covered(kind: Intrinsic) -> bool {
    matches!(
        kind,
        Intrinsic::ListRange
            | Intrinsic::List(
                Op::Take
                    | Op::Drop
                    | Op::TakeRight
                    | Op::DropRight
                    | Op::Slice
                    | Op::Reverse
                    | Op::Repeat
                    | Op::Set
                    | Op::Concat
                    | Op::Zip
                    | Op::Unzip
            )
    )
}

pub(super) fn emit(em: &mut FnEmitter<'_, '_>, dst: usize, kind: Intrinsic, args: &[usize]) {
    let args: Vec<_> = args.iter().map(|&arg| em.slot(arg)).collect();
    match kind {
        Intrinsic::List(op @ (Op::Take | Op::Drop | Op::TakeRight | Op::DropRight | Op::Slice)) => {
            emit_part(em, op, &args);
        }
        Intrinsic::List(Op::Set) => emit_set(em, &args),
        _ => emit_items(em, kind, &args),
    }
    set_slot(em, dst);
}

/// Bails out unless the local `value` is an `Int`.
fn expect_int(em: &mut FnEmitter<'_, '_>, value: u32) {
    em.f.instruction(&I::LocalGet(value));
    emit_has_tag(em, TAG_INT);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
}

/// Replaces the two numbers on the stack by the one `is_better` than the other.
/// Clobbers `s_i32_0` and `s_i32_1`.
fn emit_choose(em: &mut FnEmitter<'_, '_>, is_better: I<'_>) {
    let (a, b) = (em.s_i32_0, em.s_i32_1);
    push_ops(em, &[I::LocalSet(b), I::LocalTee(a), I::LocalGet(b)]);
    push_ops(em, &[I::LocalGet(a), I::LocalGet(b), is_better, I::Select]);
}

/// Leaves the place in a list of `s_i32_3` items that the number `count` tells.
fn emit_bound(em: &mut FnEmitter<'_, '_>, op: Op, count: u32) {
    let len = em.s_i32_3;
    let count = [I::LocalGet(count), I::I32WrapI64];
    if op == Op::Slice {
        // a negative number counts from the end
        em.f.instruction(&I::LocalGet(len));
        push_ops(em, &count);
        em.f.instruction(&I::I32Add);
        push_ops(em, &count);
        push_ops(em, &count);
        push_ops(em, &[I::I32Const(0), I::I32LtS, I::Select]);
    } else {
        push_ops(em, &count);
    }
    em.f.instruction(&I::I32Const(0));
    emit_choose(em, I::I32GtS);
    em.f.instruction(&I::LocalGet(len));
    emit_choose(em, I::I32LtS);
    if matches!(op, Op::TakeRight | Op::DropRight) {
        let from_end = em.s_i32_0;
        push_ops(em, &[I::LocalSet(from_end), I::LocalGet(len)]);
        push_ops(em, &[I::LocalGet(from_end), I::I32Sub]);
    }
}

/// Leaves the part of a list that `op` keeps: a slice of the same items.
fn emit_part(em: &mut FnEmitter<'_, '_>, op: Op, args: &[u32]) {
    let (&list, counts) = args.split_last().expect("a list");
    let (items, place) = (em.s_i64_0, em.s_i64_1);
    for &count in counts {
        expect_int(em, count);
    }
    em.f.instruction(&I::LocalGet(list));
    emit_view_of(em);
    push_ops(em, &[I::LocalGet(em.s_i64_2), I::LocalSet(items)]);

    // where the part starts, and where it ends
    if matches!(op, Op::Take | Op::DropRight) {
        em.f.instruction(&I::I32Const(0));
    } else {
        emit_bound(em, op, counts[0]);
    }
    push_ops(em, &[I::I64ExtendI32U, I::LocalSet(place)]);
    if matches!(op, Op::Drop | Op::TakeRight) {
        em.f.instruction(&I::LocalGet(em.s_i32_3));
    } else {
        emit_bound(em, op, counts[counts.len() - 1]);
    }
    push_ops(em, &[I::LocalGet(place), I::I32WrapI64, I::I32Sub]);
    em.f.instruction(&I::I32Const(0));
    emit_choose(em, I::I32GtS);
    push_ops(
        em,
        &[
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::LocalGet(place),
            I::LocalGet(em.s_i32_2),
            I::I64ExtendI32U,
            I::I64Add,
            I::I64Or,
            I::LocalSet(place),
        ],
    );
    emit_rest(em, items, place);
    em.drop_value(list);
    em.f.instruction(&I::LocalGet(items));
}

/// Takes fuel for `count` steps.
pub(super) fn emit_charge(em: &mut FnEmitter<'_, '_>, count: u32) {
    let count = [I::GlobalGet(GL_FUEL), I::LocalGet(count), I::I64ExtendI32U];
    push_ops(em, &count);
    em.f.instruction(&I::I64LtS);
    bail_if(em);
    push_ops(em, &count);
    push_ops(em, &[I::I64Sub, I::GlobalSet(GL_FUEL)]);
}

/// Leaves a list with another item, which is the same one when nothing else has
/// it.
fn emit_set(em: &mut FnEmitter<'_, '_>, args: &[u32]) {
    let kind = Intrinsic::List(Op::Set);
    let l = Locals::of(em);
    let &[index, item, list] = args else {
        unreachable!("`List.set` takes three arguments");
    };
    emit_count(em, kind, args, &l);
    emit_is_own(em, list, l.object);
    // an item that does not fit needs another list
    push_ops(em, &is_flat(l.object));
    em.push_if(BlockType::Result(ValType::I32));
    push_ops(em, &[I::LocalGet(item), I::LocalGet(l.object)]);
    em.f.instruction(&I::Call(FN_FITS));
    em.push_else();
    em.f.instruction(&I::I32Const(1));
    em.pop_end();
    em.f.instruction(&I::I32And);
    let is_clean = em.f.is_clean;
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(em, &[I::LocalGet(index), I::I32WrapI64, I::LocalTee(l.at)]);
    push_ops(em, &[I::LocalGet(l.len), I::I32LtU]);
    em.push_if(BlockType::Empty);
    push_ops(em, &is_flat(l.object));
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::LocalGet(list), I::LocalGet(l.at)]);
    push_ops(em, &[I::LocalGet(item), I::Call(FN_SET), I::Drop]);
    em.push_else();
    push_ops(em, &[I::LocalGet(l.object), I::LocalGet(l.at)]);
    push_ops(em, &[I::I32Const(3), I::I32Shl, I::I32Add]);
    push_ops(em, &[I::I64Load(mem0(FIRST_SLOT, 3)), I::LocalSet(l.item)]);
    emit_put(em, l.object, l.at, item);
    em.drop_value(l.item);
    em.pop_end();
    em.push_else();
    em.drop_value(item);
    em.pop_end();
    em.f.instruction(&I::LocalGet(list));
    em.push_else();
    em.f.is_clean = is_clean;
    emit_items(em, kind, args);
    em.pop_end();
    em.f.is_clean = false;
}

/// Leaves a list that is made item by item.
fn emit_items(em: &mut FnEmitter<'_, '_>, kind: Intrinsic, args: &[u32]) {
    let l = Locals::of(em);
    emit_count(em, kind, args, &l);
    emit_charge(em, l.len);
    emit_empty(em, l.acc);
    if kind == Intrinsic::List(Op::Unzip) {
        emit_empty(em, l.others);
    }
    let is_backward = kind == Intrinsic::List(Op::Reverse);
    emit_times(em, &l, is_backward, |em| emit_one(em, kind, args, &l));
    if kind == Intrinsic::List(Op::Unzip) {
        emit_constructor(em, TAG_TUPLE, 2, &[l.acc, l.others]);
        push_pointer(em);
        em.f.instruction(&I::LocalSet(l.acc));
    }
    // the others are numbers
    let taken = match kind {
        Intrinsic::ListRange => &[],
        Intrinsic::List(Op::Set | Op::Repeat) => &args[1..],
        _ => args,
    };
    for &arg in taken {
        em.drop_value(arg);
    }
    em.f.instruction(&I::LocalGet(l.acc));
}

/// Sets `l.len` to the count of steps, and `l.first` when they follow a list.
fn emit_count(em: &mut FnEmitter<'_, '_>, kind: Intrinsic, args: &[u32], l: &Locals) {
    match kind {
        Intrinsic::ListRange => {
            expect_int(em, args[0]);
            expect_int(em, args[1]);
            let count = em.s_i64_0;
            for arg in [args[1], args[0]] {
                push_ops(em, &[I::LocalGet(arg), I::I32WrapI64, I::I64ExtendI32S]);
            }
            push_ops(
                em,
                &[
                    I::I64Sub,
                    I::LocalTee(count),
                    I::I64Const(0),
                    I::LocalGet(count),
                    I::I64Const(0),
                    I::I64GtS,
                    I::Select,
                    I::I32WrapI64,
                    I::LocalSet(l.len),
                ],
            );
        }
        Intrinsic::List(Op::Repeat) => {
            expect_int(em, args[0]);
            push_ops(em, &[I::LocalGet(args[0]), I::I32WrapI64, I::I32Const(0)]);
            emit_choose(em, I::I32GtS);
            em.f.instruction(&I::LocalSet(l.len));
        }
        Intrinsic::List(Op::Zip) => {
            let other = l.at;
            emit_find(em, args[1], l);
            push_ops(em, &[I::LocalGet(l.object), I::LocalSet(l.second)]);
            push_ops(em, &[I::LocalGet(l.first), I::LocalSet(l.second_first)]);
            push_ops(em, &[I::LocalGet(l.len), I::LocalSet(other)]);
            emit_find(em, args[0], l);
            push_ops(em, &[I::LocalGet(l.len), I::LocalGet(other)]);
            emit_choose(em, I::I32LtU);
            em.f.instruction(&I::LocalSet(l.len));
        }
        Intrinsic::List(Op::Set) => {
            expect_int(em, args[0]);
            emit_find(em, args[2], l);
        }
        _ => emit_find(em, args[0], l),
    }
}

/// One step: adds what belongs there to the list or lists.
fn emit_one(em: &mut FnEmitter<'_, '_>, kind: Intrinsic, args: &[u32], l: &Locals) {
    if !matches!(kind, Intrinsic::ListRange | Intrinsic::List(Op::Repeat)) {
        emit_item(em, l, None);
    }
    match kind {
        Intrinsic::ListRange => {
            push_ops(em, &[I::LocalGet(args[0]), I::I32WrapI64]);
            push_ops(em, &[I::LocalGet(l.at), I::I32Add]);
            emit_box_i32(em);
            em.f.instruction(&I::LocalSet(l.item));
        }
        Intrinsic::List(Op::Repeat) => {
            push_ops(em, &[I::LocalGet(args[1]), I::LocalSet(l.item)]);
            em.dup_value(l.item);
        }
        Intrinsic::List(Op::Set) => {
            push_ops(em, &[I::LocalGet(l.at), I::LocalGet(args[0])]);
            push_ops(em, &[I::I32WrapI64, I::I32Eq]);
            em.push_if(BlockType::Empty);
            em.drop_value(l.item);
            push_ops(em, &[I::LocalGet(args[1]), I::LocalSet(l.item)]);
            em.dup_value(l.item);
            em.pop_end();
        }
        Intrinsic::List(Op::Zip) => {
            let at = [I::LocalGet(l.second_first), I::LocalGet(l.at), I::I32Add];
            emit_read_item_at(em, l.second, &at, l.result, None);
            emit_constructor(em, TAG_TUPLE, 2, &[l.item, l.result]);
            push_pointer(em);
            em.f.instruction(&I::LocalSet(l.item));
            return emit_add(em, l.acc, l.item);
        }
        Intrinsic::List(Op::Unzip) => {
            emit_expect_pair(em, l.item);
            let fields = [(FIRST_SLOT, em.s_i64_0), (FIRST_SLOT + 8, l.result)];
            for (at, to) in fields {
                push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(at, 3))]);
                em.f.instruction(&I::LocalSet(to));
                em.dup_value(to);
            }
            em.drop_value(l.item);
            emit_add(em, l.others, l.result);
            return emit_add(em, l.acc, em.s_i64_0);
        }
        _ => {}
    }
    if kind == Intrinsic::List(Op::Concat) {
        emit_add_all(em, l.acc, l.item);
    } else {
        emit_add(em, l.acc, l.item);
    }
}

/// Bails out unless the local `value` is a pair, whose address goes to
/// `s_i32_1`.
fn emit_expect_pair(em: &mut FnEmitter<'_, '_>, value: u32) {
    em.f.instruction(&I::LocalGet(value));
    emit_expect_object(em, OBJ_TAGGED);
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I32Load(mem0(AUX, 2))]);
    push_ops(em, &[I::I32Const(TAG_TUPLE.raw().cast_signed()), I::I32Ne]);
    push_ops(
        em,
        &[I::LocalGet(em.s_i32_1), I::I32Load16U(mem0(SLOTS, 1))],
    );
    push_ops(em, &[I::I32Const(2), I::I32Ne, I::I32Or]);
    bail_if(em);
}
