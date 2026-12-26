//! Mutable variables and the iterators of loops.
//!
//! No function can capture a variable, so cells are in no cycle and their counts
//! free them. An iterator is a slice of its own whose start moves.

use flick_vm_core::flat::{FlatVal, OBJ_LIST_SLICE, OBJ_VAR_CELL, TAG_NONE, TAG_SOME};
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_calls::{self, FnEmitter};
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{GL_EXECUTION, mem0};
use super::counts::is_new;
use super::emit::{
    AUX, FIRST_SLOT, bail_if, emit_constant, emit_expect_object, emit_two_ways, emit_view_of,
    set_slot,
};
use super::make::{emit_constructor, emit_object, push_pointer, set_pointer};
use super::patterns;
use super::slices::emit_slice;
use crate::opcode::{CompiledFunction, Instr, ValueSource};
use crate::opt_slots::{instr_reads_slot, instr_writes_slot};

/// What a cell holds between giving its value away and getting the next one.
const TAKEN: FlatVal = FlatVal::INITIALIZING;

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
        Instr::VarMake { dst, src } => {
            let value = em.slot(src);
            emit_object(em, OBJ_VAR_CELL, 0, 0, 0, &[value]);
            em.heap_store(&[
                I::LocalGet(em.s_i32_1),
                I::GlobalGet(GL_EXECUTION),
                I::I32Store(mem0(AUX, 2)),
            ]);
            set_pointer(em, dst);
        }
        Instr::VarGet { dst, var } => {
            emit_read(em, em.s_i64_0, var, false);
            em.drop_value(em.slot(var));
            em.f.instruction(&I::LocalGet(em.s_i64_0));
            set_slot(em, dst);
        }
        Instr::ReadCell { dst, var } => {
            let gives = is_replaced(&em.ctx.bytecode.functions[em.code], pc, var);
            emit_read(em, em.slot(dst), var, gives);
        }
        Instr::VarSet { dst, var, value } => {
            emit_write(em, var, value);
            emit_constant(em, dst, FlatVal::UNIT);
        }
        Instr::WriteCell { var, value } => emit_write(em, var, value),
        Instr::SeqOpen { dst, source } => emit_open(em, dst, source),
        Instr::SeqNext { dst, iterator } => {
            let (kept, item) = (em.slot(iterator), em.s_i64_0);
            emit_has_next(em, kept);
            em.push_if(BlockType::Empty);
            emit_next(em, item);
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
            let (kept, item, more) = (em.slot(iterator), em.s_i64_0, em.s_i32_2);
            emit_has_next(em, kept);
            em.f.instruction(&I::LocalTee(more));
            em.push_if(BlockType::Empty);
            emit_next(em, item);
            em.pop_end();
            em.drop_value(kept);
            em.f.instruction(&I::LocalGet(more));
            if let Some(dst) = dst {
                em.push_if(BlockType::Empty);
                em.dup_value(item);
                em.f.instruction(&I::LocalGet(item));
                set_slot(em, dst);
                em.pop_end();
                em.f.instruction(&I::LocalGet(more));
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
        emit_read(em, em.slot(slot), var, gives);
    }
    emit_calls::emit_plain(em, pc, split.instr);
    if let Some(var) = split.updated {
        emit_write(em, var, spare);
    }
    true
}

/// Whether nothing can look at the cell in `var` between its read at `pc` and
/// the write that replaces the value. The cell then gives its value away, so
/// that whatever comes next can change it in place. Should another slot have
/// the same cell, a read of it finds [`TAKEN`] and bails out.
fn is_replaced(function: &CompiledFunction, pc: usize, var: usize) -> bool {
    for instr in &function.instructions[pc + 1..] {
        match instr {
            Instr::WriteCell { var: written, .. } | Instr::VarSet { var: written, .. }
                if *written == var =>
            {
                return true;
            }
            Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::TailCall { .. }
            | Instr::TailApply { .. }
            | Instr::MatchFail
            | Instr::LoopExit { .. } => return false,
            _ => {}
        }
        let mut goes = false;
        instr.for_each_pc_target(|_| goes = true);
        if goes || instr_reads_slot(instr, var) || instr_writes_slot(instr, var) {
            return false;
        }
    }
    false
}

/// Finds the cell in the slot `var`, whose address goes to `s_i32_1`.
fn emit_cell(em: &mut FnEmitter<'_, '_>, var: usize) {
    em.f.instruction(&I::LocalGet(em.slot(var)));
    emit_expect_object(em, OBJ_VAR_CELL);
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

/// Bails out unless the slot `var` has an object of this call.
fn expect_new(em: &mut FnEmitter<'_, '_>, value: u32) {
    is_new(&mut em.f, value);
    em.f.instruction(&I::I32Eqz);
    bail_if(em);
}

/// Sets the local `to` to the value of the cell in `var`, which keeps it unless
/// it `gives` the value away.
fn emit_read(em: &mut FnEmitter<'_, '_>, to: u32, var: usize, gives: bool) {
    if gives {
        expect_new(em, em.slot(var));
    }
    emit_cell(em, var);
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
        em.heap_store(&[
            I::LocalGet(em.s_i32_1),
            I::I64Const(TAKEN.raw().cast_signed()),
            I::I64Store(mem0(FIRST_SLOT, 3)),
        ]);
    } else {
        em.dup_value(to);
    }
}

/// Puts the value of the slot `value` into the cell in `var`, and takes both.
fn emit_write(em: &mut FnEmitter<'_, '_>, var: usize, value: usize) {
    let (cell, value, old) = (em.slot(var), em.slot(value), em.s_i64_1);
    // a bailout could not undo a write to an older cell
    expect_new(em, cell);
    emit_cell(em, var);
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

fn emit_open(em: &mut FnEmitter<'_, '_>, dst: usize, source: usize) {
    let (source, items, place) = (em.slot(source), em.s_i64_0, em.s_i64_1);
    em.f.instruction(&I::LocalGet(source));
    emit_view_of(em);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_2),
            I::LocalSet(items),
            I::LocalGet(em.s_i32_2),
            I::I64ExtendI32U,
            I::LocalGet(em.s_i32_3),
            I::I64ExtendI32U,
            I::I64Const(32),
            I::I64Shl,
            I::I64Or,
            I::LocalSet(place),
        ],
    );
    emit_slice(em, items, place);
    push_pointer(em);
    em.f.instruction(&I::LocalSet(items));
    em.drop_value(source);
    em.f.instruction(&I::LocalGet(items));
    set_slot(em, dst);
}

/// Leaves whether the iterator in the local `iterator` has an item left. Its
/// address goes to `s_i32_1`.
fn emit_has_next(em: &mut FnEmitter<'_, '_>, iterator: u32) {
    expect_new(em, iterator);
    em.f.instruction(&I::LocalGet(iterator));
    emit_expect_object(em, OBJ_LIST_SLICE);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Load(mem0(FIRST_SLOT + 8, 2)),
            I::I32Const(0),
            I::I32Ne,
        ],
    );
}

/// Sets the local `item` to the next item, which the list keeps, and moves on.
fn emit_next(em: &mut FnEmitter<'_, '_>, item: u32) {
    let iterator = em.s_i32_1;
    push_ops(
        em,
        &[I::LocalGet(iterator), I::I64Load(mem0(FIRST_SLOT, 3))],
    );
    em.emit_object_address();
    push_ops(
        em,
        &[
            I::LocalGet(iterator),
            I::I32Load(mem0(AUX, 2)),
            I::I32Const(3),
            I::I32Shl,
            I::I32Add,
            I::I64Load(mem0(FIRST_SLOT, 3)),
            I::LocalSet(item),
        ],
    );
    for (at, step) in [(AUX, 1), (FIRST_SLOT + 8, -1)] {
        em.heap_store(&[
            I::LocalGet(iterator),
            I::LocalGet(iterator),
            I::I32Load(mem0(at, 2)),
            I::I32Const(step),
            I::I32Add,
            I::I32Store(mem0(at, 2)),
        ]);
    }
}
