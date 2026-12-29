//! Mutable variables, `Ref` and the iterators of loops.
//!
//! Variables and `Ref` have the same cells. No function can capture a variable,
//! so its cell is in no cycle and its count frees it. A `Ref` in a cycle stays
//! until the machine looks for such cells. An iterator is a cell with the index
//! of the next item.

use std::collections::BTreeSet;
use std::iter;

use flick_vm_core::flat::native_cells::TAKEN;
use flick_vm_core::flat::native_objects::state;
use flick_vm_core::flat::{
    CELL_BEFORE, CELL_NEXT, CELL_WORDS, FlatVal, HEADER_WORDS, ITER_END, ITER_ITEMS, ITER_WORDS,
    OBJ_CELL, OBJ_LIST_ITER, OBJ_TAGGED, OBJ_VAR_CELL, TAG_NONE, TAG_SOME, TAG_TUPLE, block_size,
    pack_word0, pack_word1,
};
use wasm_encoder::{BlockType, Instruction as I, MemArg};

use super::super::body::Body;
use super::super::emit_call_ops::emit_indirect_apply;
use super::super::emit_calls::{self, FnEmitter};
use super::super::emit_ops_arith::{emit_box_bool, push_ops};
use super::super::layout::{GL_EXECUTION, GL_STATE, mem0};
use super::callbacks::Locals;
use super::counts::{is_new, push};
use super::emit::{
    AUX, FIRST_SLOT, SLOTS, bail_if, emit_constant, emit_expect_object, emit_two_ways,
    emit_view_of, set_slot,
};
use super::make::{emit_block, emit_constructor, push_pointer, set_pointer};
use super::{FN_LOG_CELL, patterns};
use crate::opcode::{CompiledFunction, Instr, ValueSource};
use crate::opt_slots::{instr_reads_slot, instr_writes_slot};

/// The slots [`split`] needs.
const SPARE_SLOTS: usize = 2;

/// The extra locals `function` needs for the values of its cells.
pub(in super::super) fn locals(function: &CompiledFunction) -> usize {
    let uses_cells = (function.instructions.iter()).any(|instr| split(instr, 0).is_some());
    if uses_cells { SPARE_SLOTS } else { 0 }
}

/// An instruction on the values of cells, as one on slots.
pub(super) struct Split {
    /// The cells to read first, each into its slot.
    pub(super) reads: Vec<(usize, usize)>,
    pub(super) instr: Instr,
    /// The cell that takes the result, which is in the first spare slot.
    pub(super) updated: Option<usize>,
}

/// Splits `instr` when it reads cells itself. The slots from `spare` on are free.
pub(super) fn split(instr: &Instr, spare: usize) -> Option<Split> {
    let mut reads = Vec::new();
    let mut updated = None;
    let mut slot = |source: ValueSource, at: usize| match source {
        ValueSource::Cell(var) => {
            reads.push((at, var));
            ValueSource::Slot(at)
        }
        other => other,
    };
    let instr = match *instr {
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => Instr::Compute {
            dst,
            op,
            left: slot(left, spare),
            right: slot(right, spare + 1),
        },
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } => Instr::CompareBranch {
            op,
            left: slot(left, spare),
            right: slot(right, spare + 1),
            then_pc,
            else_pc,
        },
        Instr::IntBit {
            dst,
            op,
            left,
            right,
        } => Instr::IntBit {
            dst,
            op,
            left: slot(left, spare),
            right: right.map(|right| slot(right, spare + 1)),
        },
        Instr::UpdateCell { var, op, right } => {
            updated = Some(var);
            // the updated cell goes last: it can be the right one as well
            let right = slot(right, spare + 1);
            Instr::Compute {
                dst: spare,
                op,
                left: slot(ValueSource::Cell(var), spare),
                right,
            }
        }
        _ => return None,
    };
    (!reads.is_empty()).then_some(Split {
        reads,
        instr,
        updated,
    })
}

/// Emits `instr` if it is about cells or iterators.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    match *instr {
        Instr::VarMake { dst, src } => emit_make(em, OBJ_VAR_CELL, dst, src),
        Instr::RefMake { dst, src } => emit_make(em, OBJ_CELL, dst, src),
        Instr::VarGet { dst, var } => emit_get(em, OBJ_VAR_CELL, dst, var),
        Instr::RefGet { dst, cell } => emit_get(em, OBJ_CELL, dst, cell),
        Instr::ReadCell { dst, var } => {
            let function = &em.ctx.bytecode.functions[em.code];
            let gives = replaced_at(function, em.exits.stops(), pc, var).is_some();
            emit_read(em, OBJ_VAR_CELL, em.slot(dst), em.slot(var), gives);
        }
        Instr::VarSet { dst, var, value } => {
            emit_write(em, OBJ_VAR_CELL, em.slot(var), em.slot(value));
            emit_constant(em, dst, FlatVal::UNIT);
        }
        Instr::RefSet { dst, cell, value } => {
            emit_write(em, OBJ_CELL, em.slot(cell), em.slot(value));
            emit_constant(em, dst, FlatVal::UNIT);
        }
        Instr::WriteCell { var, value } => {
            emit_write(em, OBJ_VAR_CELL, em.slot(var), em.slot(value));
        }
        Instr::RefModify { dst, cell, func } => emit_modify(em, dst, cell, func),
        Instr::RefSame { dst, left, right } => {
            let (left, right, same) = (em.slot(left), em.slot(right), em.s_i64_0);
            emit_cell(em, OBJ_CELL, left);
            emit_cell(em, OBJ_CELL, right);
            push_ops(em, &[I::LocalGet(left), I::LocalGet(right), I::I64Eq]);
            emit_box_bool(em);
            em.f.instruction(&I::LocalSet(same));
            em.drop_value(left);
            em.drop_value(right);
            em.f.instruction(&I::LocalGet(same));
            set_slot(em, dst);
        }
        Instr::SeqOpen { dst, source } => emit_open(em, dst, source),
        Instr::SeqNext { dst, iterator } => {
            let (kept, item) = (em.slot(iterator), em.s_i64_0);
            emit_has_next(em, kept);
            em.push_if(BlockType::Empty);
            emit_next(em, item, kept);
            em.dup_value(item);
            emit_constructor(em, TAG_SOME, 1, &[item]);
            push_pointer(em);
            em.f.instruction(&I::LocalSet(item));
            em.push_else();
            let none = FlatVal::nominal(TAG_NONE.raw()).raw().cast_signed();
            push_ops(em, &[I::I64Const(none), I::LocalSet(item)]);
            em.pop_end();
            em.drop_value(kept);
            em.f.instruction(&I::LocalGet(item));
            set_slot(em, dst);
        }
        // only a list has an iterator here
        Instr::SeqNextBranch {
            dst,
            iterator,
            some_pc,
            none_pc,
            ..
        } => {
            let (kept, item, more) = (em.slot(iterator), em.s_i64_0, em.s_i64_1);
            emit_has_next(em, kept);
            push_ops(em, &[I::I64ExtendI32U, I::LocalTee(more), I::I32WrapI64]);
            em.push_if(BlockType::Empty);
            emit_next(em, item, kept);
            if dst.is_some() {
                em.dup_value(item);
            }
            em.pop_end();
            em.drop_value(kept);
            push_ops(em, &[I::LocalGet(more), I::I32WrapI64]);
            if let Some(dst) = dst {
                em.push_if(BlockType::Empty);
                em.f.instruction(&I::LocalGet(item));
                set_slot(em, dst);
                em.pop_end();
                push_ops(em, &[I::LocalGet(more), I::I32WrapI64]);
            }
            emit_two_ways(em, some_pc, none_pc);
        }
        _ => return emit_split(em, pc, instr),
    }
    true
}

fn emit_split(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    if split(instr, 0).is_none() {
        return false;
    }
    let patterns = patterns::locals(&em.ctx.bytecode.functions[em.code]);
    let spare = (em.pattern_locals - em.slots_base) as usize + patterns;
    let split = split(instr, spare).expect("an instruction with cells");
    for (slot, var) in split.reads {
        let gives = slot == spare && split.updated == Some(var);
        emit_read(em, OBJ_VAR_CELL, em.slot(slot), em.slot(var), gives);
    }
    emit_calls::emit_plain(em, pc, split.instr);
    if let Some(var) = split.updated {
        emit_write(em, OBJ_VAR_CELL, em.slot(var), em.slot(spare));
    }
    true
}

/// The places where a cell can be without its value, from the one after a read
/// that gives it away to the write. The interpreter cannot go on there. The function can
/// be suspended at `stops`.
pub(in super::super) fn without_value(
    function: &CompiledFunction,
    stops: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for (pc, instr) in function.instructions.iter().enumerate() {
        if let Instr::ReadCell { var, .. } = *instr
            && let Some(write) = replaced_at(function, stops, pc, var)
        {
            found.extend(pc + 1..=write);
        }
    }
    found
}

/// Where the value of the cell in `var` is replaced, if nothing can look at the
/// cell between its read at `pc` and that write: the function does not end or stop at
/// one of `stops` before. The cell then gives its value away, so that whatever comes
/// next can change it in place. Should another slot have the same cell, a read of it
/// finds [`TAKEN`] and bails out, and so does a call that an error leaves before the
/// write.
fn replaced_at(
    function: &CompiledFunction,
    stops: &BTreeSet<usize>,
    pc: usize,
    var: usize,
) -> Option<usize> {
    for (at, instr) in function.instructions.iter().enumerate().skip(pc + 1) {
        match instr {
            Instr::WriteCell { var: written, .. } | Instr::VarSet { var: written, .. }
                if *written == var =>
            {
                return Some(at);
            }
            Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::TailCall { .. }
            | Instr::TailApply { .. }
            | Instr::MatchFail
            | Instr::LoopExit { .. } => return None,
            _ => {}
        }
        let mut goes = false;
        instr.for_each_pc_target(|_| goes = true);
        let stops = goes || stops.contains(&at);
        if stops || instr_reads_slot(instr, var) || instr_writes_slot(instr, var) {
            return None;
        }
    }
    None
}

/// Sets the slot `dst` to a new cell with the value of the slot `src`.
fn emit_make(em: &mut FnEmitter<'_, '_>, kind: u8, dst: usize, src: usize) {
    emit_cell_header(em, kind, CELL_WORDS, 1);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(em.slot(src)),
        I::I64Store(mem0(FIRST_SLOT, 3)),
    ]);
    set_pointer(em, dst);
}

/// Makes a cell of `words` that no older cell was written before, whose address
/// goes to `s_i32_1`.
fn emit_cell_header(em: &mut FnEmitter<'_, '_>, kind: u8, words: usize, slots: usize) {
    emit_block(em, words - HEADER_WORDS);
    let slots = u16::try_from(slots).expect("the slots of a cell");
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(pack_word0(kind, 0, slots, 1).cast_signed()),
        I::I64Store(mem0(0, 3)),
    ]);
    let cap = block_size(words);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::GlobalGet(GL_EXECUTION),
        I::I64ExtendI32U,
        I::I64Const(pack_word1(0, cap, 0).cast_signed()),
        I::I64Or,
        I::I64Store(mem0(AUX, 3)),
    ]);
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::I64Const(0),
        I::I64Store(word(CELL_NEXT)),
    ]);
}

fn word(at: usize) -> MemArg {
    mem0(at as u64 * 8, 3)
}

fn word32(at: usize) -> MemArg {
    mem0(at as u64 * 8, 2)
}

/// Sets the slot `dst` to the value of the cell in the slot `cell`, which this
/// takes.
fn emit_get(em: &mut FnEmitter<'_, '_>, kind: u8, dst: usize, cell: usize) {
    let (cell, value) = (em.slot(cell), em.s_i64_0);
    emit_read(em, kind, value, cell, false);
    em.drop_value(cell);
    em.f.instruction(&I::LocalGet(value));
    set_slot(em, dst);
}

/// Finds the cell in the local `cell`, whose address goes to `s_i32_1`.
fn emit_cell(em: &mut FnEmitter<'_, '_>, kind: u8, cell: u32) {
    em.f.instruction(&I::LocalGet(cell));
    emit_expect_object(em, kind);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::GlobalGet(GL_EXECUTION),
            I::I32Ne,
        ],
    );
    bail_if(em);
}

/// Sets the local `to` to the value of the cell in the local `cell`, which keeps
/// it unless it `gives` the value away.
fn emit_read(em: &mut FnEmitter<'_, '_>, kind: u8, to: u32, cell: u32, gives: bool) {
    emit_cell(em, kind, cell);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalTee(to),
            I::I64Const(TAKEN.raw().cast_signed()),
            I::I64Eq,
        ],
    );
    bail_if(em);
    if gives {
        // an older cell with a new object was written before, so this is undone
        is_new(&mut em.f, to);
        em.push_if(BlockType::Empty);
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::I64Const(TAKEN.raw().cast_signed()),
            I::I64Store(mem0(FIRST_SLOT, 3)),
        ]);
        em.pop_end();
    } else {
        em.dup_value(to);
    }
}

/// Leaves whether the cell in the local `cell`, whose address is `s_i32_1`, is
/// older than the call and was not written yet.
fn emit_unlogged(em: &mut FnEmitter<'_, '_>, cell: u32) {
    is_new(&mut em.f, cell);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(word32(CELL_NEXT)),
            I::I32Or,
            I::I32Eqz,
        ],
    );
}

/// Puts the local `value` into the cell in the local `cell`, and takes both.
fn emit_write(em: &mut FnEmitter<'_, '_>, kind: u8, cell: u32, value: u32) {
    let old = em.s_i64_1;
    emit_cell(em, kind, cell);
    emit_unlogged(em, cell);
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::Call(FN_LOG_CELL)]);
    em.pop_end();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(old),
        ],
    );
    em.heap_store(&[
        I::LocalGet(em.s_i32_1),
        I::LocalGet(value),
        I::I64Store(mem0(FIRST_SLOT, 3)),
    ]);
    em.drop_value(old);
    em.drop_value(cell);
}

/// Notes the first write to the older cell at an address.
pub(super) fn log() -> Body {
    let cell = 0;
    let mut f = Body::new(1, []);
    push(
        &mut f,
        &[
            I::LocalGet(cell),
            I::LocalGet(cell),
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::I64Store(word(CELL_BEFORE)),
            I::LocalGet(cell),
            I::GlobalGet(GL_STATE),
            I::I64Load(word(state::WRITTEN)),
            I::I64Store(word(CELL_NEXT)),
            I::GlobalGet(GL_STATE),
            I::LocalGet(cell),
            I::I64ExtendI32U,
            I::I64Store(word(state::WRITTEN)),
            I::End,
        ],
    );
    f
}

/// Applies the closure in the slot `func` to the value of the cell. It answers
/// with the result and the next value of the cell.
fn emit_modify(em: &mut FnEmitter<'_, '_>, dst: usize, cell: usize, func: usize) {
    let l = Locals::of(em);
    let (cell, func, value) = (em.slot(cell), em.slot(func), l.item);
    emit_read(em, OBJ_CELL, value, cell, false);
    emit_indirect_apply(em, l.result, func, value);
    em.f.instruction(&I::LocalGet(l.result));
    emit_expect_object(em, OBJ_TAGGED);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(TAG_TUPLE.raw().cast_signed()),
            I::I32Ne,
            I::LocalGet(em.s_i32_1),
            I::I32Load16U(mem0(SLOTS, 1)),
            I::I32Const(2),
            I::I32Ne,
            I::I32Or,
        ],
    );
    bail_if(em);
    for (at, part) in [(0, l.acc), (1, value)] {
        push_ops(
            em,
            &[
                I::LocalGet(em.s_i32_1),
                I::I64Load(mem0(FIRST_SLOT + 8 * at, 3)),
                I::LocalSet(part),
            ],
        );
        em.dup_value(part);
    }
    em.drop_value(l.result);
    emit_write(em, OBJ_CELL, cell, value);
    em.f.instruction(&I::LocalGet(l.acc));
    set_slot(em, dst);
}

/// Sets the slot `dst` to an iterator of the list in the slot `source`.
fn emit_open(em: &mut FnEmitter<'_, '_>, dst: usize, source: usize) {
    let (source, items, place) = (em.slot(source), em.s_i64_0, em.s_i64_1);
    em.f.instruction(&I::LocalGet(source));
    emit_view_of(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_2),
            I::LocalSet(items),
            // the index of the first item, and above it the one after the last
            I::LocalGet(em.s_i32_2),
            I::I64ExtendI32U,
            I::LocalGet(em.s_i32_2),
            I::LocalGet(em.s_i32_3),
            I::I32Add,
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Or,
            I::LocalSet(place),
        ],
    );
    em.dup_value(items);
    em.drop_value(source);
    emit_cell_header(em, OBJ_LIST_ITER, ITER_WORDS, ITER_WORDS - HEADER_WORDS);
    let index = FlatVal::from_int(0).raw().cast_signed();
    let next = [
        I::LocalGet(place),
        I::I64Const(i64::from(u32::MAX)),
        I::I64And,
        I::I64Const(index),
        I::I64Or,
    ];
    let end = [
        I::LocalGet(place),
        I::I64Const(32),
        I::I64ShrU,
        I::I64Const(index),
        I::I64Or,
    ];
    let fields: [(usize, &[I<'_>]); 4] = [
        (HEADER_WORDS, &next),
        (CELL_BEFORE, &[I::I64Const(0)]),
        (ITER_ITEMS, &[I::LocalGet(items)]),
        (ITER_END, &end),
    ];
    for (at, value) in fields {
        let store = I::I64Store(word(at));
        let ops: Vec<_> = (iter::once(I::LocalGet(em.s_i32_1)))
            .chain(value.iter().cloned())
            .chain([store])
            .collect();
        em.heap_store(&ops);
    }
    set_pointer(em, dst);
}

/// Leaves whether the iterator in the local `iterator` has an item left. Its
/// address goes to `s_i32_1`.
fn emit_has_next(em: &mut FnEmitter<'_, '_>, iterator: u32) {
    emit_cell(em, OBJ_LIST_ITER, iterator);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(word32(HEADER_WORDS)),
            I::LocalGet(em.s_i32_1),
            I::I32Load(word32(ITER_END)),
            I::I32LtU,
        ],
    );
}

/// Sets the local `item` to the next item, which the list keeps, and moves on the
/// iterator in the local `iterator`, whose address is `s_i32_1`.
fn emit_next(em: &mut FnEmitter<'_, '_>, item: u32, iterator: u32) {
    let at = em.s_i32_1;
    emit_unlogged(em, iterator);
    em.push_if(BlockType::Empty);
    push_ops(em, &[I::LocalGet(at), I::Call(FN_LOG_CELL)]);
    em.pop_end();
    push_ops(em, &[I::LocalGet(at), I::I64Load(word(ITER_ITEMS))]);
    em.emit_object_address();
    push_ops(
        em,
        &[
            I::LocalGet(at),
            I::I32Load(word32(HEADER_WORDS)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(item),
        ],
    );
    em.heap_store(&[
        I::LocalGet(at),
        I::LocalGet(at),
        I::I32Load(word32(HEADER_WORDS)),
        I::I32Const(1),
        I::I32Add,
        I::I32Store(word32(HEADER_WORDS)),
    ]);
}
