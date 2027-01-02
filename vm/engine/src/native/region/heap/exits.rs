//! The ways out of a call in the middle of it.
//!
//! Where native code cannot go on, each function from there up to the entry
//! keeps what its slots hold and returns. The machine makes a frame of each and
//! goes on at the same place, so nothing runs twice. An instruction that already
//! changed something has no such place, nor has a call from the middle of one.
//! The whole call is forgotten then, and the interpreter starts it again.

use std::collections::{BTreeMap, BTreeSet};
use std::{mem, slice};

use wasm_encoder::Instruction as I;

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{BAILOUT_LEAVE, GL_BAILOUT_CODE};
use super::IMP_KEEP;
use super::cells::without_value;
use super::direct::origin;
use super::linear::{Held, held_before};
use super::operations::performed;
use super::suspend::{Stop, emit_stop};
use super::wide::is_number;
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};

/// The most slots a function can hold where it is left. Each way out has code
/// for all of them, so without a limit the code grows with their square.
pub(super) const MOST_HELD: usize = 64;

/// Where a function can be left.
#[derive(Debug)]
pub(crate) struct Place {
    pub(super) code: usize,
    /// Where the interpreter goes on.
    pub(super) pc: usize,
    pub(super) waits: Waits,
    /// The slots that hold something, and whether that is the number of an
    /// `Int64`. The arguments of a loop, or the list of a generator, come after
    /// the others.
    pub(super) slots: Vec<(usize, bool)>,
}

/// What a function that is left waits for.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) enum Waits {
    Nothing,
    /// It is no function but a part of a continuation.
    Part,
    Call {
        dst: usize,
    },
    Loop {
        dst: usize,
        id: usize,
        code: usize,
        args: usize,
    },
    Items {
        dst: usize,
    },
}

/// The start of each function of a closure, by its code, for the closures that lead
/// to no code here. The others have a place that nothing uses. The last place is that of
/// each part of a continuation.
pub(super) fn first_places(bytecode: &EnginePrepared) -> Vec<Place> {
    let part = Place {
        code: 0,
        pc: 0,
        waits: Waits::Part,
        slots: vec![(0, false)],
    };
    (bytecode.functions.iter().enumerate())
        .map(|(code, function)| Place {
            code,
            pc: 0,
            waits: Waits::Nothing,
            slots: match *function.params.as_slice() {
                [closure, argument] => vec![(closure, false), (argument, false)],
                _ => Vec::new(),
            },
        })
        .chain([part])
        .collect()
}

/// The ways out of the function that is emitted.
pub(in super::super) struct Exits {
    /// The instruction the interpreter would go on with.
    pub(in super::super) pc: usize,
    before: BTreeMap<usize, Held>,
    without_value: BTreeSet<usize>,
    /// By twice the place in the bytecode, and one more for a call that is
    /// running.
    numbers: BTreeMap<usize, usize>,
    places: Vec<Stop>,
    /// Where the function can be suspended.
    stops: BTreeSet<usize>,
}

impl Exits {
    pub(in super::super) fn of(function: &CompiledFunction, stops: BTreeSet<usize>) -> Self {
        Self {
            pc: 0,
            before: held_before(function, MOST_HELD),
            without_value: without_value(function, &stops),
            numbers: BTreeMap::new(),
            places: Vec::new(),
            stops,
        }
    }

    pub(super) const fn stops(&self) -> &BTreeSet<usize> {
        &self.stops
    }

    /// Whether a variable can be without its value at `pc`.
    pub(super) fn is_without_value(&self, pc: usize) -> bool {
        self.without_value.contains(&pc)
    }
}

impl FnEmitter<'_, '_> {
    /// The label that leaves the function before the current instruction; `None`
    /// once that changed something.
    pub(in super::super) fn way_out(&mut self) -> Option<u32> {
        if !self.f.is_clean {
            return None;
        }
        let pc = self.exits.pc;
        self.label(pc, pc, Waits::Nothing)
    }

    /// The label that leaves the function when the call at `pc` was left; `None`
    /// when that is only a part of an instruction.
    pub(super) fn way_out_after(&mut self, pc: usize) -> Option<u32> {
        let waits = match self.ctx.bytecode.functions[self.code].instructions[pc] {
            Instr::Call { dst, .. }
            | Instr::Apply { dst, .. }
            | Instr::Handle { dst, .. }
            | Instr::Perform { dst, .. }
            | Instr::PerformScalar { dst, .. }
            | Instr::PerformUnitMemo { dst, .. } => Waits::Call { dst },
            Instr::Loop {
                dst,
                id,
                code,
                ref args,
            } => Waits::Loop {
                dst,
                id,
                code,
                args: args.len(),
            },
            Instr::GenerateStrict { dst, .. } => Waits::Items { dst },
            _ => return None,
        };
        self.label(pc, pc + 1, waits)
    }

    fn label(&mut self, pc: usize, next: usize, waits: Waits) -> Option<u32> {
        // the interpreter has no version for what stays with the caller
        if !self.view.is_empty()
            || self.lent.is_some()
            || self.found.is_in_use(next)
            || self.exits.is_without_value(next)
        {
            return None;
        }
        let key = 2 * pc + usize::from(waits != Waits::Nothing);
        if let Some(&exit) = self.exits.numbers.get(&key) {
            return Some(self.f.exit_label(exit));
        }
        let place = self.place(pc, next, waits)?;
        let heap = &mut self.ctx.heap;
        let at = origin(heap.origins, self.code, pc);
        let instr = &self.ctx.bytecode.functions[self.code].instructions[pc];
        self.exits.places.push(Stop {
            place: heap.places.len(),
            rest: heap.rests.after(place.code, at),
            is_first: performed(instr).is_some(),
            turns: match *instr {
                Instr::Loop { id, .. } => Some(id),
                _ => None,
            },
        });
        heap.places.push(place);
        let exit = self.f.add_exit();
        self.exits.numbers.insert(key, exit);
        Some(self.f.exit_label(exit))
    }

    fn place(&self, pc: usize, next: usize, waits: Waits) -> Option<Place> {
        let instructions = &self.ctx.bytecode.functions[self.code].instructions;
        let nothing = Held::new();
        let (held, args): (_, &[usize]) = match &instructions[pc] {
            _ if waits == Waits::Nothing => (self.exits.before.get(&pc)?, &[]),
            Instr::Loop { args, .. } => (self.left_over.get(&pc).unwrap_or(&nothing), args),
            Instr::GenerateStrict { dst, .. } => (
                self.left_over.get(&pc).unwrap_or(&nothing),
                slice::from_ref(dst),
            ),
            _ => (self.left_over.get(&pc).unwrap_or(&nothing), &[]),
        };
        if held.len() + args.len() > MOST_HELD {
            return None;
        }
        // a jump can stand for the way around calls that are not taken here
        let next = match instructions[next] {
            Instr::Jump { target } => target,
            _ => next,
        };
        let mut slots = Vec::with_capacity(held.len() + args.len());
        for &slot in held.iter().chain(args) {
            slots.push((slot, is_number(self, slot)));
        }
        Some(Place {
            code: self.ctx.heap.rests.base(self.code),
            pc: origin(self.ctx.heap.origins, self.code, next),
            waits,
            slots,
        })
    }
}

/// Emits the code after the body, where the labels lead.
pub(in super::super) fn emit_exits(em: &mut FnEmitter<'_, '_>) {
    for stop in mem::take(&mut em.exits.places) {
        em.f.close_exit();
        let place = &em.ctx.heap.places[stop.place];
        let (slots, waits) = (place.slots.clone(), place.waits);
        let number = i32::try_from(stop.place).expect("places fit i32");
        if waits != Waits::Nothing && !em.ctx.heap.handlers.is_empty() {
            emit_stop(em, stop, &slots);
            if stop.is_first {
                push_ops(em, &[I::I64Const(0), I::Return]);
                continue;
            }
        }
        // a call that was left, or forgotten, said so itself
        if waits == Waits::Nothing {
            let ops = [I::I32Const(BAILOUT_LEAVE), I::GlobalSet(GL_BAILOUT_CODE)];
            push_ops(em, &ops);
        }
        let last = slots.len().saturating_sub(1) / 2;
        for pair in 0..=last {
            em.f.instruction(&I::I32Const(number));
            for at in [2 * pair, 2 * pair + 1] {
                em.f.instruction(&match slots.get(at) {
                    Some(&(slot, _)) => I::LocalGet(em.slot(slot)),
                    None => I::I64Const(0),
                });
            }
            // the last one takes the place of the function, so that one without
            // other calls needs no frame
            if pair == last {
                em.f.instruction(&I::ReturnCall(IMP_KEEP));
            } else {
                push_ops(em, &[I::Call(IMP_KEEP), I::Drop]);
            }
        }
    }
}
