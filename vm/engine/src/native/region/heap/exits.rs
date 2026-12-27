//! The ways out of a call in the middle of it.
//!
//! Where native code cannot go on, each function from there up to the entry
//! keeps what its slots hold and returns. The machine makes a frame of each and
//! goes on at the same place, so nothing runs twice. An instruction that already
//! changed something has no such place, nor has a call from the middle of one.
//! The whole call is forgotten then, and the interpreter starts it again.

use std::collections::{BTreeMap, BTreeSet};
use std::{mem, slice};

use flick_vm_core::Error;
use flick_vm_core::flat::native_objects::Kept;
use flick_vm_core::flat::{
    FlatHeap, FlatVal, OBJ_LIST_ITER, OBJ_REUSE_TOKEN, OBJ_VAR_CELL, word0_kind,
};
use wasm_encoder::Instruction as I;

use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{BAILOUT_LEAVE, GL_BAILOUT_CODE};
use super::IMP_KEEP;
use super::cells::without_value;
use super::linear::{Held, held_before};
use super::wide::is_number;
use crate::flat_list::take_items;
use crate::machine_state::{ColdEnd, End, LoopState};
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};

/// The most slots a function can hold where it is left. Each way out has code
/// for all of them, so without a limit the code grows with their square.
pub(super) const MOST_HELD: usize = 64;

/// Where a function can be left.
#[derive(Debug)]
pub(crate) struct Place {
    code: usize,
    /// Where the interpreter goes on.
    pc: usize,
    waits: Waits,
    /// The slots that hold something, and whether that is the number of an
    /// `Int64`. The arguments of a loop, or the list of a generator, come after
    /// the others.
    slots: Vec<(usize, bool)>,
}

impl Place {
    /// The function that starts here, if one does.
    pub(super) fn start_of(&self) -> Option<usize> {
        (self.pc == 0).then_some(self.code)
    }

    /// The start of the function `code`, of which nothing is known.
    const fn start(code: usize) -> Self {
        Self {
            code,
            pc: 0,
            waits: Waits::Nothing,
            slots: Vec::new(),
        }
    }
}

/// What a function that is left waits for.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Waits {
    Nothing,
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
/// to no code here. The others have a place that nothing uses.
pub(super) fn closure_places(bytecode: &EnginePrepared) -> Vec<Place> {
    (bytecode.functions.iter().enumerate())
        .map(|(code, function)| Place {
            slots: match *function.params.as_slice() {
                [closure, argument] => vec![(closure, false), (argument, false)],
                _ => Vec::new(),
            },
            ..Place::start(code)
        })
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
    /// Their numbers among all places.
    places: Vec<usize>,
}

impl Exits {
    pub(in super::super) fn of(function: &CompiledFunction) -> Self {
        Self {
            pc: 0,
            before: held_before(function, MOST_HELD),
            without_value: without_value(function),
            numbers: BTreeMap::new(),
            places: Vec::new(),
        }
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
            Instr::Call { dst, .. } | Instr::Apply { dst, .. } => Waits::Call { dst },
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
        if self.exits.is_without_value(next) {
            return None;
        }
        let key = 2 * pc + usize::from(waits != Waits::Nothing);
        if let Some(&exit) = self.exits.numbers.get(&key) {
            return Some(self.f.exit_label(exit));
        }
        let place = self.place(pc, next, waits)?;
        let heap = &mut self.ctx.heap;
        let at = self.ctx.bytecode.functions.len() + heap.numbering.exit(self.code, key);
        for code in heap.places.len()..=at {
            heap.places.push(Place::start(code));
        }
        heap.places[at] = place;
        self.exits.places.push(at);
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
        let origins = self.ctx.heap.origins.get(&self.code);
        let mut slots = Vec::with_capacity(held.len() + args.len());
        for &slot in held.iter().chain(args) {
            slots.push((slot, is_number(self, slot)));
        }
        Some(Place {
            code: self.code,
            pc: origins.map_or(next, |origins| origins[next]),
            waits,
            slots,
        })
    }
}

/// Emits the code after the body, where the labels lead.
pub(in super::super) fn emit_exits(em: &mut FnEmitter<'_, '_>) {
    for at in mem::take(&mut em.exits.places) {
        em.f.close_exit();
        let place = &em.ctx.heap.places[at];
        let (slots, waits) = (place.slots.clone(), place.waits);
        let number = i32::try_from(at).expect("places fit i32");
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

/// A function that the interpreter goes on with.
pub(crate) struct LeftFrame {
    pub(crate) code: usize,
    pub(crate) pc: usize,
    pub(crate) slots: Vec<(usize, FlatVal)>,
    /// The variables and the iterators it made.
    pub(crate) vars: Vec<FlatVal>,
    pub(crate) iterators: Vec<FlatVal>,
    /// What gets the result of the next frame.
    pub(crate) next: Option<End>,
}

/// The functions that were left, the outermost first, with what they kept.
pub(super) struct Left<'a> {
    functions: Vec<(&'a Place, Vec<u64>)>,
}

impl<'a> Left<'a> {
    pub(super) fn new(places: &'a [Place], kept: Vec<Kept>) -> Self {
        let mut functions: Vec<(&Place, Vec<u64>)> = Vec::new();
        for (place, pair) in kept {
            let is_next =
                (functions.last()).is_none_or(|(place, values)| values.len() == place.slots.len());
            if is_next {
                functions.push((&places[place as usize], Vec::new()));
            }
            let (place, values) = functions.last_mut().expect("the function");
            for value in pair {
                // there are two even for an odd slot or none
                if values.len() < place.slots.len() {
                    values.push(value);
                }
            }
        }
        functions.reverse();
        Self { functions }
    }

    /// The values they kept that the heap can count.
    pub(super) fn values(&self) -> Vec<FlatVal> {
        let mut found = Vec::new();
        for (place, values) in &self.functions {
            for (&(_, is_number), &value) in place.slots.iter().zip(values) {
                let value = FlatVal::from_raw(value);
                if !is_number && !value.is_reuse_null() {
                    found.push(value);
                }
            }
        }
        found
    }

    /// Makes the frames. `owned` are the [`Self::values`], which the heap counts
    /// now, each with whether the call made its object. The functions from
    /// `first_loop` on only run a loop, for which the machine has a frame.
    pub(super) fn into_frames(
        self,
        heap: &mut FlatHeap,
        owned: impl IntoIterator<Item = (FlatVal, bool)>,
        first_loop: usize,
    ) -> Result<Vec<LeftFrame>, Error> {
        let mut owned = owned.into_iter();
        let mut known = BTreeSet::new();
        let mut frames = Vec::with_capacity(self.functions.len());
        for (place, values) in self.functions {
            let mut frame = LeftFrame {
                code: place.code,
                pc: place.pc,
                slots: Vec::with_capacity(values.len()),
                vars: Vec::new(),
                iterators: Vec::new(),
                next: None,
            };
            for (&(slot, is_number), bits) in place.slots.iter().zip(values) {
                let value = if is_number {
                    heap.from_int64(bits.cast_signed())
                } else if FlatVal::from_raw(bits).is_reuse_null() {
                    FlatVal::REUSE_NULL
                } else {
                    let (value, is_new) = owned.next().expect("each value");
                    frame.take(heap, value, is_new, &mut known)?
                };
                frame.slots.push((slot, value));
            }
            if place.code >= first_loop {
                for (_, value) in frame.slots {
                    heap.drop_val(value)?;
                }
                continue;
            }
            frame.next = match place.waits {
                Waits::Nothing => None,
                Waits::Call { dst } => Some(End::Store(dst)),
                Waits::Loop {
                    dst,
                    id,
                    code,
                    args,
                } => {
                    let args = frame.slots.split_off(frame.slots.len() - args);
                    let args = args.into_iter().map(|(_, value)| value).collect();
                    let state = LoopState {
                        id,
                        code,
                        args,
                        dst,
                    };
                    Some(End::cold(ColdEnd::Loop(state)))
                }
                Waits::Items { dst } => {
                    let (_, list) = frame.slots.pop().expect("the list");
                    Some(End::cold(ColdEnd::GenerateStrict {
                        items: take_items(heap, list)?,
                        remaining: None,
                        dst,
                    }))
                }
            };
            frames.push(frame);
        }
        Ok(frames)
    }
}

impl LeftFrame {
    /// What the interpreter has in place of `value`. The first frame with a
    /// variable that the call made has to close it.
    fn take(
        &mut self,
        heap: &mut FlatHeap,
        value: FlatVal,
        is_new: bool,
        known: &mut BTreeSet<usize>,
    ) -> Result<FlatVal, Error> {
        let Some(object) = value.ptr_word_idx().filter(|_| is_new) else {
            return Ok(value);
        };
        let resources = match word0_kind(heap.word0(object)) {
            // it does not tell what it was, and the interpreter asks for that
            OBJ_REUSE_TOKEN => {
                heap.drop_val(value)?;
                return Ok(FlatVal::REUSE_NULL);
            }
            OBJ_VAR_CELL => &mut self.vars,
            OBJ_LIST_ITER => &mut self.iterators,
            _ => return Ok(value),
        };
        if known.insert(object as usize) {
            resources.push(heap.dup(value)?);
        }
        Ok(value)
    }
}
