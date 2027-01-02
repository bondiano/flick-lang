//! Sorting a list with a function that compares two items.
//!
//! The comparisons and their order are those of `flick_vm_stdlib`: runs of
//! [`SORT_RUN`] items by insertion, then merges of runs, each time twice as long.
//! What a function sees that does not order the items is the same then, too.
//!
//! The function is called with both items at once. Closures that have no code for
//! that leave the sort to the interpreter. A module has one function that sorts,
//! whatever the number of places that do.

use std::collections::{BTreeMap, BTreeSet};

use flick_vm_core::flat::{FlatVal, HEADER_WORDS, TAG_ORDERING_LT};
use flick_vm_stdlib::SORT_RUN;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::body::Body;
use super::super::emit::{EmitContext, emit_fuel_tick};
use super::super::emit_call_ops::{emit_stack_enter, emit_stack_leave};
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{BAILOUT_GUARD, mem0};
use super::callbacks::{Locals, emit_find, emit_is_own};
use super::counts::charge_items;
use super::emit::{AUX, FIRST_SLOT, bail_if, emit_closure_index, set_slot};
use super::exits::Exits;
use super::flat_items::is_flat;
use super::found_items::Found;
use super::lists::{copy_items, emit_new};
use super::loops::emit_check_call;
use super::make::push_pointer;
use super::sorted_items::{emit_objects, emit_stays};
use super::strings::emit_return_after_bailout;
use super::{FN_FLATTEN, FN_GATHER, FN_PLACES, FN_RELEASE};
use crate::opcode::{Instr, Prepared as EnginePrepared};

const EMPTY: BlockType = BlockType::Empty;
const ITEM: i32 = 8;
const RUN: i32 = SORT_RUN as i32 * ITEM;

/// One of `functions` that sorts a list, if any does.
pub(in super::super) fn sorting(
    bytecode: &EnginePrepared,
    functions: &BTreeSet<usize>,
) -> Option<usize> {
    let sorts = |instr: &Instr| matches!(instr, Instr::ListSortBy { .. });
    (functions.iter().copied())
        .find(|&code| bytecode.functions[code].instructions.iter().any(sorts))
}

/// The locals of a sort. The addresses are those of items.
struct Sort {
    closure: u32,
    /// The place of the code of the closure among the comparers.
    which: u32,
    left: u32,
    right: u32,
    result: u32,
    /// The first of the items as they are ordered so far, and of the items that a
    /// pass writes.
    from: u32,
    to: u32,
    /// The bytes of all items, and the address after them.
    size: u32,
    last: u32,
    /// The bytes of the runs that are in order.
    width: u32,
    /// The ends of the two runs that are merged, and the next item of each.
    middle: u32,
    end: u32,
    first: u32,
    second: u32,
    /// Where the next item goes.
    next: u32,
}

/// Sets `dst` to the items of `list` in the order of the closure `cmp`.
pub(super) fn emit(em: &mut FnEmitter<'_, '_>, dst: usize, cmp: usize, list: usize) {
    if em.ctx.heap.comparers.is_empty() {
        em.emit_bail(BAILOUT_GUARD);
        return;
    }
    let (closure, list) = (em.slot(cmp), em.slot(list));
    let l = Locals::of(em);
    emit_which(em, closure, l.others);
    emit_find(em, list, &l);
    push_ops(em, &[I::LocalGet(l.len), I::I32Const(1), I::I32GtU]);
    em.push_if(EMPTY);
    emit_stack_enter(em);
    charge_items(&mut em.f, l.len);
    let (sort, was_flat, stays) = (em.ctx.heap.sort, l.mode, l.version);
    push_ops(em, &is_flat(l.object));
    push_ops(em, &[I::LocalTee(was_flat)]);
    em.push_if(EMPTY);
    emit_stays(em, &l);
    push_ops(em, &[I::LocalTee(stays)]);
    em.push_if(EMPTY);
    push_ops(
        em,
        &[
            I::LocalGet(list),
            I::LocalTee(l.acc),
            I::Call(FN_PLACES),
            I::LocalSet(list),
        ],
    );
    emit_return_after_bailout(em);
    emit_find(em, list, &l);
    em.push_else();
    emit_objects(em, list, &l);
    em.pop_end();
    em.pop_end();
    push_ops(
        em,
        &[
            I::LocalGet(closure),
            I::LocalGet(list),
            I::LocalGet(l.others),
            I::LocalGet(l.object),
            I::LocalGet(l.first),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::LocalGet(l.len),
            I::Call(sort),
            I::LocalSet(list),
        ],
    );
    emit_check_call(em);
    push_ops(em, &[I::LocalGet(was_flat)]);
    em.push_if(EMPTY);
    push_ops(em, &[I::LocalGet(stays)]);
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[I::LocalGet(list), I::LocalGet(l.acc), I::Call(FN_GATHER)],
    );
    em.push_else();
    push_ops(em, &[I::LocalGet(list), I::Call(FN_FLATTEN)]);
    em.pop_end();
    em.f.instruction(&I::LocalSet(list));
    emit_return_after_bailout(em);
    em.pop_end();
    emit_stack_leave(em);
    em.pop_end();
    em.drop_value(closure);
    em.f.instruction(&I::LocalGet(list));
    set_slot(em, dst);
}

/// The function that sorts: it takes a closure, which it leaves, a list, which it
/// drops, the place of the closure's code in `comparers`, and the address and the
/// count of the items. It counts objects like `code`, which calls it.
pub(super) fn sort(ctx: &mut EmitContext<'_>, code: usize) -> Body {
    debug_assert!(ctx.heap.counting.contains(&code), "a sort makes a list");
    let (wide, narrow, float) = (5, 5 + 6, 5 + 6 + 13);
    let f = Body::new(
        5,
        [(6, ValType::I64), (13, ValType::I32), (2, ValType::F64)],
    );
    let exits = Exits::of(&ctx.bytecode.functions[code], BTreeSet::new());
    let mut em = FnEmitter {
        ctx,
        code,
        f,
        slots_base: 0,
        s_i64_0: wide,
        s_i64_1: wide + 1,
        s_i64_2: wide + 2,
        s_i32_0: narrow,
        s_i32_1: narrow + 1,
        s_i32_2: narrow + 2,
        s_i32_3: narrow + 3,
        s_f64_0: float,
        s_f64_1: float + 1,
        pattern_locals: 0,
        cb_locals: None,
        view: Vec::new(),
        found: Found::default(),
        without_lists: BTreeSet::new(),
        lent: None,
        pc_local: narrow,
        blocks_count: 0,
        left_over: BTreeMap::new(),
        exits,
        bb_of_pc: BTreeMap::new(),
        dispatch_depth: 0,
        has_self_tail: false,
        self_tail_loop_depth: 0,
    };
    let (list, len) = (1, 4);
    let own = |at: u32| narrow + 4 + at;
    let s = Sort {
        closure: 0,
        which: 2,
        left: wide + 3,
        right: wide + 4,
        result: wide + 5,
        from: 3,
        to: own(0),
        size: own(1),
        last: own(2),
        width: own(3),
        middle: own(4),
        end: own(5),
        first: own(6),
        second: own(7),
        next: own(8),
    };
    emit_own(&mut em, list, &s, len);
    emit_runs(&mut em, &s);
    push_ops(
        &mut em,
        &[I::LocalGet(s.size), I::LocalGet(s.width), I::I32GtU],
    );
    em.push_if(EMPTY);
    emit_passes(&mut em, &s);
    em.pop_end();
    let object = em.s_i32_1;
    push_ops(
        &mut em,
        &[
            I::LocalGet(s.from),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Sub,
            I::LocalSet(object),
        ],
    );
    push_pointer(&mut em);
    em.f.instruction(&I::End);
    em.f
}

/// Sets `to` to the place of the comparer for the closure, or leaves the sort to the
/// interpreter.
fn emit_which(em: &mut FnEmitter<'_, '_>, closure: u32, to: u32) {
    let (code, which) = (em.s_i32_2, em.s_i32_0);
    emit_closure_index(em, closure);
    push_ops(
        em,
        &[I::LocalSet(code), I::I32Const(-1), I::LocalSet(which)],
    );
    let codes: Vec<_> = (em.ctx.heap.comparers.iter())
        .map(|comparer| i32::try_from(comparer.closure).expect("codes fit i32"))
        .collect();
    for (at, closure) in (0..).zip(codes) {
        push_ops(
            em,
            &[
                I::I32Const(at),
                I::LocalGet(which),
                I::LocalGet(code),
                I::I32Const(closure),
                I::I32Eq,
                I::Select,
                I::LocalSet(which),
            ],
        );
    }
    push_ops(em, &[I::LocalGet(which), I::I32Const(0), I::I32LtS]);
    bail_if(em);
    push_ops(em, &[I::LocalGet(which), I::I64ExtendI32U, I::LocalSet(to)]);
}

/// Sets `s.from` to the items of a list that nothing else has: those of the local
/// `list`, which this takes, or copies of its `len` items.
fn emit_own(em: &mut FnEmitter<'_, '_>, list: u32, s: &Sort, len: u32) {
    let (object, left) = (em.s_i32_1, em.s_i32_2);
    push_ops(
        em,
        &[
            I::LocalGet(len),
            I::I32Const(3),
            I::I32Shl,
            I::LocalSet(s.size),
        ],
    );
    emit_is_own(em, list, s.from);
    em.push_if(EMPTY);
    push_ops(em, &[I::LocalGet(s.from), I::LocalSet(object)]);
    em.push_else();
    emit_room(em, len);
    push_ops(
        em,
        &[
            I::LocalGet(s.from),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalSet(s.from),
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalSet(s.to),
            I::LocalGet(len),
            I::LocalSet(left),
        ],
    );
    copy_items(&mut em.f, s.from, s.to, left, s.left, em.s_i32_3);
    em.note_stores(2);
    em.drop_value(list);
    em.pop_end();
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalTee(s.from),
            I::LocalGet(s.size),
            I::I32Add,
            I::LocalSet(s.last),
        ],
    );
}

/// Makes a list of `len` items, which are not there yet, at `s_i32_1`.
fn emit_room(em: &mut FnEmitter<'_, '_>, len: u32) {
    let (object, words, scratch) = (em.s_i32_1, em.s_i32_2, em.s_i32_3);
    push_ops(
        em,
        &[
            I::LocalGet(len),
            I::I32Const(HEADER_WORDS as i32),
            I::I32Add,
            I::LocalSet(words),
        ],
    );
    emit_new(&mut em.f, object, words, len, scratch);
    em.note_stores(2);
}

/// Goes on with the block of an `if` when the local `s.left` comes before
/// `s.right`, both of which the list keeps.
fn if_less(em: &mut FnEmitter<'_, '_>, s: &Sort) {
    emit_fuel_tick(em);
    em.dup_value(s.left);
    em.dup_value(s.right);
    let compare = em.ctx.heap.compare;
    push_ops(
        em,
        &[
            I::LocalGet(s.closure),
            I::LocalGet(s.left),
            I::LocalGet(s.right),
            I::LocalGet(s.which),
            I::Call(compare),
            I::LocalSet(s.result),
        ],
    );
    emit_check_call(em);
    let less = FlatVal::nominal(TAG_ORDERING_LT.raw()).raw().cast_signed();
    push_ops(em, &[I::LocalGet(s.result), I::I64Const(less), I::I64Eq]);
    em.push_if(EMPTY);
}

/// Sets the local `to` to the item `before` bytes before the address `at`.
fn load(em: &mut FnEmitter<'_, '_>, at: u32, before: i32, to: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(at),
            I::I32Const(before),
            I::I32Sub,
            I::I64Load(mem0(0, 3)),
            I::LocalSet(to),
        ],
    );
}

fn store(em: &mut FnEmitter<'_, '_>, at: u32, item: u32) {
    em.heap_store(&[I::LocalGet(at), I::LocalGet(item), I::I64Store(mem0(0, 3))]);
}

fn step(em: &mut FnEmitter<'_, '_>, at: u32, bytes: i32) {
    push_ops(
        em,
        &[
            I::LocalGet(at),
            I::I32Const(bytes),
            I::I32Add,
            I::LocalSet(at),
        ],
    );
}

/// Sets `to` to the address after the run of `width` bytes that starts at `from`.
fn end_of_run(em: &mut FnEmitter<'_, '_>, s: &Sort, from: u32, width: &I<'_>, to: u32) {
    push_ops(
        em,
        &[
            I::LocalGet(from),
            width.clone(),
            I::I32Add,
            I::LocalGet(s.last),
            // an address after the last one may not fit
            I::LocalGet(s.last),
            I::LocalGet(from),
            I::I32Sub,
            width.clone(),
            I::I32GtU,
            I::Select,
            I::LocalSet(to),
        ],
    );
}

/// A loop that ends once `a` is not below `b`.
fn while_below(
    em: &mut FnEmitter<'_, '_>,
    a: u32,
    b: u32,
    body: impl FnOnce(&mut FnEmitter<'_, '_>),
) {
    em.push_block(EMPTY);
    em.push_loop(EMPTY);
    push_ops(em, &[I::LocalGet(a), I::LocalGet(b), I::I32GeU, I::BrIf(1)]);
    body(em);
    em.f.instruction(&I::Br(0));
    em.pop_end();
    em.pop_end();
}

/// Orders the short runs in place, and sets `s.width` to their size.
fn emit_runs(em: &mut FnEmitter<'_, '_>, s: &Sort) {
    let start = s.middle;
    push_ops(em, &[I::LocalGet(s.from), I::LocalSet(start)]);
    while_below(em, start, s.last, |em| {
        end_of_run(em, s, start, &I::I32Const(RUN), s.end);
        push_ops(em, &[I::LocalGet(start), I::LocalSet(s.next)]);
        step(em, s.next, ITEM);
        while_below(em, s.next, s.end, |em| {
            load(em, s.next, 0, s.left);
            load(em, s.next, ITEM, s.right);
            if_less(em, s);
            emit_insert(em, s, start);
            em.pop_end();
            step(em, s.next, ITEM);
        });
        push_ops(em, &[I::LocalGet(s.end), I::LocalSet(start)]);
    });
    push_ops(em, &[I::I32Const(RUN), I::LocalSet(s.width)]);
}

/// Moves the item `s.left` at `s.next` to its place among those from `start` on,
/// the last of which comes after it.
fn emit_insert(em: &mut FnEmitter<'_, '_>, s: &Sort, start: u32) {
    let (low, high, middle) = (s.first, s.second, s.to);
    push_ops(
        em,
        &[
            I::LocalGet(start),
            I::LocalSet(low),
            I::LocalGet(s.next),
            I::I32Const(ITEM),
            I::I32Sub,
            I::LocalSet(high),
        ],
    );
    while_below(em, low, high, |em| {
        push_ops(
            em,
            &[
                I::LocalGet(low),
                I::LocalGet(high),
                I::LocalGet(low),
                I::I32Sub,
                I::I32Const(4),
                I::I32ShrU,
                I::I32Const(3),
                I::I32Shl,
                I::I32Add,
                I::LocalSet(middle),
            ],
        );
        load(em, middle, 0, s.right);
        if_less(em, s);
        push_ops(em, &[I::LocalGet(middle), I::LocalSet(high)]);
        em.push_else();
        push_ops(em, &[I::LocalGet(middle), I::LocalSet(low)]);
        step(em, low, ITEM);
        em.pop_end();
    });
    // the others move up by one
    push_ops(em, &[I::LocalGet(s.next), I::LocalSet(high)]);
    while_below(em, low, high, |em| {
        load(em, high, ITEM, s.right);
        store(em, high, s.right);
        step(em, high, -ITEM);
    });
    store(em, low, s.left);
}

/// Merges the runs of `s.width` until there is one, whose items `s.from` has then.
fn emit_passes(em: &mut FnEmitter<'_, '_>, s: &Sort) {
    let (object, len) = (em.s_i32_1, s.next);
    push_ops(
        em,
        &[
            I::LocalGet(s.size),
            I::I32Const(3),
            I::I32ShrU,
            I::LocalSet(len),
        ],
    );
    emit_room(em, len);
    push_ops(
        em,
        &[
            I::LocalGet(object),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Add,
            I::LocalSet(s.to),
        ],
    );
    while_below(em, s.width, s.size, |em| {
        push_ops(
            em,
            &[
                I::LocalGet(s.to),
                I::LocalSet(s.next),
                I::LocalGet(s.from),
                I::LocalTee(s.first),
                I::LocalGet(s.size),
                I::I32Add,
                I::LocalSet(s.last),
            ],
        );
        while_below(em, s.first, s.last, |em| emit_merge(em, s));
        push_ops(
            em,
            &[
                I::LocalGet(s.from),
                I::LocalGet(s.to),
                I::LocalSet(s.from),
                I::LocalSet(s.to),
                I::LocalGet(s.width),
                I::I32Const(1),
                I::I32Shl,
                I::LocalSet(s.width),
            ],
        );
    });
    // the items are in the other list now
    push_ops(
        em,
        &[
            I::LocalGet(s.to),
            I::I32Const(FIRST_SLOT as i32),
            I::I32Sub,
            I::LocalSet(object),
        ],
    );
    em.heap_store(&[
        I::LocalGet(object),
        I::I32Const(0),
        I::I32Store(mem0(AUX, 2)),
    ]);
    push_ops(em, &[I::LocalGet(object), I::Call(FN_RELEASE)]);
}

/// Merges the run at `s.first` with the one after it, and goes on after both.
fn emit_merge(em: &mut FnEmitter<'_, '_>, s: &Sort) {
    end_of_run(em, s, s.first, &I::LocalGet(s.width), s.middle);
    end_of_run(em, s, s.middle, &I::LocalGet(s.width), s.end);
    push_ops(
        em,
        &[
            I::LocalGet(s.middle),
            I::LocalTee(s.second),
            I::LocalGet(s.end),
            I::I32LtU,
        ],
    );
    em.push_if(EMPTY);
    load(em, s.middle, 0, s.left);
    load(em, s.middle, ITEM, s.right);
    // otherwise the runs are in order as they are
    if_less(em, s);
    em.push_loop(EMPTY);
    load(em, s.second, 0, s.left);
    load(em, s.first, 0, s.right);
    if_less(em, s);
    store(em, s.next, s.left);
    step(em, s.second, ITEM);
    em.push_else();
    store(em, s.next, s.right);
    step(em, s.first, ITEM);
    em.pop_end();
    step(em, s.next, ITEM);
    push_ops(
        em,
        &[
            I::LocalGet(s.first),
            I::LocalGet(s.middle),
            I::I32LtU,
            I::LocalGet(s.second),
            I::LocalGet(s.end),
            I::I32LtU,
            I::I32And,
            I::BrIf(0),
        ],
    );
    em.pop_end();
    em.pop_end();
    em.pop_end();
    copy_rest(em, s, s.first, s.middle);
    copy_rest(em, s, s.second, s.end);
    push_ops(em, &[I::LocalGet(s.end), I::LocalSet(s.first)]);
}

/// Copies the items from the address `from` up to `end`.
fn copy_rest(em: &mut FnEmitter<'_, '_>, s: &Sort, from: u32, end: u32) {
    let bytes = [I::LocalGet(end), I::LocalGet(from), I::I32Sub];
    let mut copy = vec![I::LocalGet(s.next), I::LocalGet(from)];
    copy.extend(bytes.clone());
    copy.push(I::MemoryCopy {
        src_mem: 0,
        dst_mem: 0,
    });
    em.heap_store(&copy);
    push_ops(em, &[I::LocalGet(s.next)]);
    push_ops(em, &bytes);
    push_ops(em, &[I::I32Add, I::LocalSet(s.next)]);
}
