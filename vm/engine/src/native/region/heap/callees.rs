//! What a list function applies, where the code tells.
//!
//! A closure that the same function makes has a known code, which needs no search
//! for each item. A closure of two arguments mostly has code that takes both at
//! once, so that no item needs a closure of its own.

use flick_core::ir::memory::ListCallbackIntrinsic as Op;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::super::emit::emit_fuel_tick;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::{emit_box_i32, push_ops};
use super::super::layout::mem0;
use super::callbacks::Locals;
use super::counts::address;
use super::emit::{FIRST_SLOT, set_copy};
use super::item_calls::{OBJECT, emit_next_item, mode};
use super::item_views::Kind;
use super::loops::emit_check_call;
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};
use crate::opt_scalar_pass::match_static_global_closure;

/// The code that a list function runs for each item.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Callee {
    pub(super) code: usize,
    captures: usize,
    /// Whether it takes the captures and both arguments, not the closure and one.
    takes_both: bool,
}

/// The functions of a [`Callee`].
#[derive(Clone, Copy)]
pub(super) struct Known {
    function: u32,
    callee: Callee,
    /// Whether it drops the closure, which is an object.
    is_counted: bool,
    /// How it gets an item of a flat list.
    pub(super) mode: i32,
    /// The version for an item that stays in its list.
    version: u32,
}

/// What `op` runs with the closure in `slot` of `function`.
pub(super) fn callee(
    bytecode: &EnginePrepared,
    function: &CompiledFunction,
    op: Op,
    slot: usize,
) -> Option<Callee> {
    let (code, captures) = closure_in(bytecode, function, slot, MOST_COPIES)?;
    if op.callback_arity() == 1 {
        return Some(Callee {
            code,
            captures,
            takes_both: false,
        });
    }
    let &direct = bytecode.binary_closures.get(&(code, captures))?;
    (bytecode.functions[direct].params.len() == captures + 2).then_some(Callee {
        code: direct,
        captures,
        takes_both: true,
    })
}

impl Callee {
    /// Whether the caller can keep the closure, of which `function`, the code, only
    /// reads the captures then. That needs no counting for each item.
    pub(super) fn can_lend(&self, function: &CompiledFunction) -> bool {
        let closure = function.params[0];
        let only_reads = |instr: &Instr| {
            let (mut reads, mut writes) = (0, 0);
            instr.for_each_read_slot(|slot| reads += usize::from(slot == closure));
            instr.for_each_write_slot(|slot| writes += usize::from(slot == closure));
            let is_read = matches!(
                instr,
                Instr::Project { .. } | Instr::ProjectOwned { .. } | Instr::Drop { .. }
            );
            writes == 0 && (reads == 0 || is_read)
        };
        !self.takes_both && self.captures > 0 && function.instructions.iter().all(only_reads)
    }
}

/// Emits `instr` if it uses the closure that the caller keeps.
pub(super) fn emit_lent(em: &mut FnEmitter<'_, '_>, instr: &Instr) -> bool {
    match instr {
        Instr::Drop { src } if em.lent == Some(*src) => {}
        Instr::Project { dst, object, field } | Instr::ProjectOwned { dst, object, field }
            if em.lent == Some(*object) =>
        {
            let closure = em.slot(*object);
            address(&mut em.f, closure);
            em.f.instruction(&capture(*field));
            set_copy(em, *dst);
        }
        _ => return false,
    }
    true
}

/// Reads a captured value of the closure at the address on the stack.
fn capture(at: usize) -> I<'static> {
    I::I64Load(mem0(FIRST_SLOT + 8 * at as u64, 3))
}

/// How often a closure can be copied from slot to slot and still be known.
const MOST_COPIES: usize = 4;

/// The code and the number of captures of the closure in `slot`, when all that sets
/// the slot agrees on them, after at most `copies`.
fn closure_in(
    bytecode: &EnginePrepared,
    function: &CompiledFunction,
    slot: usize,
    copies: usize,
) -> Option<(usize, usize)> {
    if function.params.contains(&slot) {
        return None;
    }
    let mut found = None;
    for instr in &function.instructions {
        let mut sets = false;
        instr.for_each_write_slot(|written| sets |= written == slot);
        if !sets {
            continue;
        }
        let closure = match instr {
            // native code goes on after it
            Instr::LoadPool { .. } => continue,
            Instr::ClosureSpec(op) if op.hit_pc != 0 => continue,
            Instr::ClosureSpec(op) => (op.base_code, op.captures.len()),
            Instr::Closure { code, captures, .. } => (*code, captures.len()),
            Instr::Dup { src, .. } | Instr::Move { src, .. } => {
                closure_in(bytecode, function, *src, copies.checked_sub(1)?)?
            }
            Instr::Global { global, .. } => (match_static_global_closure(bytecode, *global)?.1, 0),
            _ => return None,
        };
        if *found.get_or_insert(closure) != closure {
            return None;
        }
    }
    found
}

/// What `op` runs with the closure in `slot`, when that is compiled.
pub(super) fn known(em: &FnEmitter<'_, '_>, op: Op, slot: usize) -> Option<Known> {
    let bytecode = em.ctx.bytecode;
    let callee = callee(bytecode, &bytecode.functions[em.code], op, slot)?;
    let heap = &em.ctx.heap;
    if heap.cut.at_start.contains(&callee.code) {
        return None;
    }
    let closure = callee.can_lend(&bytecode.functions[callee.code]);
    let version = |item| {
        heap.versions.get(&Kind {
            code: callee.code,
            item,
            closure,
        })
    };
    let &itself = em.ctx.func_index_by_code.get(&callee.code)?;
    // the versions for an item take it last
    let in_list = version(true).filter(|_| op != Op::FoldRight);
    Some(Known {
        callee,
        is_counted: !closure && !callee.takes_both && callee.captures > 0,
        function: version(false).map_or(itself, |version| version.function),
        mode: in_list.map_or(OBJECT, |version| mode(op, version.changes)),
        version: in_list.map_or(itself, |version| version.function),
    })
}

/// Applies `known`, the code of the local `closure`, to the item at `l.at` for
/// `l.result`.
pub(super) fn emit_call(
    em: &mut FnEmitter<'_, '_>,
    op: Op,
    l: &Locals,
    closure: u32,
    known: &Known,
) {
    emit_next_item(em, op, l);
    emit_fuel_tick(em);
    if op == Op::MapIndexed {
        em.f.instruction(&I::LocalGet(l.at));
        emit_box_i32(em);
        em.f.instruction(&I::LocalSet(l.result));
    }
    let (object, value) = (em.s_i32_1, em.s_i64_0);
    let captures = if known.callee.takes_both {
        known.callee.captures
    } else {
        0
    };
    if captures > 0 {
        address(&mut em.f, closure);
        em.f.instruction(&I::LocalSet(object));
    } else if known.is_counted {
        em.dup_value(closure);
    }
    for at in 0..captures {
        push_ops(em, &[I::LocalGet(object), capture(at)]);
        em.f.instruction(&I::LocalSet(value));
        em.dup_value(value);
    }
    let arguments = match op {
        Op::Fold => [l.acc, l.item],
        Op::FoldRight => [l.item, l.acc],
        Op::MapIndexed => [l.result, l.item],
        _ => [closure, l.item],
    };
    let given: Vec<_> = (0..captures)
        .flat_map(|at| [I::LocalGet(object), capture(at)])
        .chain(arguments.map(I::LocalGet))
        .collect();
    if known.mode != OBJECT {
        em.f.instruction(&I::LocalGet(l.mode));
        em.push_if(BlockType::Result(ValType::I64));
        push_ops(em, &given);
        em.f.instruction(&I::Call(known.version));
        em.push_else();
    }
    push_ops(em, &given);
    em.f.instruction(&I::Call(known.function));
    if known.mode != OBJECT {
        em.pop_end();
    }
    em.f.instruction(&I::LocalSet(l.result));
    emit_check_call(em);
}
