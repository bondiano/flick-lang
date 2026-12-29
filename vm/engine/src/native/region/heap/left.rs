//! What the interpreter goes on with after native code was left.

use std::collections::BTreeSet;

use flick_core::types::OpClass;
use flick_vm_core::Error;
use flick_vm_core::flat::native_objects::Kept;
use flick_vm_core::flat::{
    FlatHeap, FlatVal, OBJ_LIST_ITER, OBJ_REUSE_TOKEN, OBJ_VAR_CELL, word0_kind,
};

use super::exits::{Place, Waits};
use super::resume::{FIXED_SLOTS, HANDLER, PART, unpack_arm};
use crate::flat_list::take_items;
use crate::machine_state::{ColdEnd, End, LoopState};

/// How many continuations a function can hold inside of each other. What takes them apart
/// calls itself for each.
const MOST_NESTED: usize = 64;

/// A part of the stack, from the outermost one on.
pub(crate) enum LeftPart {
    Frame(LeftFrame),
    /// The frame after this one runs in the body of a handler.
    Handler(LeftHandler),
}

/// A function that the interpreter goes on with.
pub(crate) struct LeftFrame {
    pub(crate) code: usize,
    pub(crate) pc: usize,
    pub(crate) slots: Vec<(usize, FlatVal)>,
    /// The slot that holds a continuation, and its parts.
    pub(crate) continuation: Option<(usize, Vec<LeftPart>)>,
    /// The variables and the iterators it made.
    pub(crate) vars: Vec<FlatVal>,
    pub(crate) iterators: Vec<FlatVal>,
    /// What gets the result of the next frame.
    pub(crate) next: Option<End>,
}

pub(crate) struct LeftHandler {
    /// Each operation, its class, the count of its arguments and the closure of its arm.
    pub(crate) arms: Vec<(usize, OpClass, usize, FlatVal)>,
    pub(crate) ret: Option<FlatVal>,
}

/// The functions and handlers that were left, the outermost first, with what they kept.
pub(super) struct Left<'a> {
    parts: Vec<Part<'a>>,
}

enum Part<'a> {
    Function(&'a Place, Vec<Value<'a>>),
    /// Its arms and what gets the result of its body.
    Handler(Vec<(u64, FlatVal)>, Option<FlatVal>),
}

enum Value<'a> {
    /// The number of an `Int64`.
    Number(i64),
    /// Nothing to take the place of.
    NoToken,
    Of(FlatVal),
    Continuation(Vec<Part<'a>>),
}

impl<'a> Left<'a> {
    /// Takes the parts of continuations in `kept` out of the heap, which has not taken
    /// over the objects of the call yet. `None` when too many are inside of each other.
    pub(super) fn new(places: &'a [Place], kept: Vec<Kept>, heap: &mut FlatHeap) -> Option<Self> {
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
        let mut parts = Vec::with_capacity(functions.len());
        for (place, values) in functions.into_iter().rev() {
            if place.waits == Waits::Part {
                parts.extend(continuation(places, FlatVal::from_raw(values[0]), heap, 0)?);
            } else {
                parts.push(function(places, place, &values, heap, 0)?);
            }
        }
        Some(Self { parts })
    }

    /// The values they kept that the heap can count.
    pub(super) fn values(&self) -> Vec<FlatVal> {
        let mut found = Vec::new();
        add_values(&self.parts, &mut found);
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
    ) -> Result<Vec<LeftPart>, Error> {
        let mut maker = Maker {
            heap,
            owned: owned.into_iter(),
            known: BTreeSet::new(),
            first_loop,
        };
        maker.parts(self.parts)
    }
}

/// The parts of the continuation that starts with `first`, the outermost first. It is
/// inside of `depth` others.
fn continuation<'a>(
    places: &'a [Place],
    first: FlatVal,
    heap: &mut FlatHeap,
    depth: usize,
) -> Option<Vec<Part<'a>>> {
    let mut parts = Vec::new();
    let mut next = first;
    while let Some(slots) = heap.take_new_closure(next, PART) {
        if depth == MOST_NESTED {
            return None;
        }
        let (fixed, others) = slots.split_at(FIXED_SLOTS);
        let &[after, kind, _, ret] = fixed else {
            unreachable!("a part has these slots");
        };
        next = FlatVal::from_raw(after);
        parts.push(if kind & u64::from(HANDLER) != 0 {
            let (arms, _) = others.as_chunks();
            Part::Handler(
                (arms
                    .iter()
                    .map(|&[about, arm]| (about, FlatVal::from_raw(arm))))
                .collect(),
                (ret != 0).then_some(FlatVal::from_raw(ret)),
            )
        } else {
            function(places, &places[(kind >> 32) as usize], others, heap, depth)?
        });
    }
    parts.reverse();
    Some(parts)
}

fn function<'a>(
    places: &'a [Place],
    place: &'a Place,
    values: &[u64],
    heap: &mut FlatHeap,
    depth: usize,
) -> Option<Part<'a>> {
    let values = (place.slots.iter().zip(values)).map(|(&(_, is_number), &bits)| {
        let value = FlatVal::from_raw(bits);
        if is_number {
            return Some(Value::Number(bits.cast_signed()));
        }
        if value.is_reuse_null() {
            return Some(Value::NoToken);
        }
        let parts = continuation(places, value, heap, depth + 1)?;
        Some(if parts.is_empty() {
            Value::Of(value)
        } else {
            Value::Continuation(parts)
        })
    });
    Some(Part::Function(place, values.collect::<Option<_>>()?))
}

fn add_values(parts: &[Part<'_>], found: &mut Vec<FlatVal>) {
    for part in parts {
        match part {
            Part::Function(_, values) => {
                for value in values {
                    match value {
                        Value::Number(_) | Value::NoToken => {}
                        Value::Of(value) => found.push(*value),
                        Value::Continuation(parts) => add_values(parts, found),
                    }
                }
            }
            Part::Handler(arms, ret) => {
                found.extend(arms.iter().map(|&(_, closure)| closure));
                found.extend(*ret);
            }
        }
    }
}

/// Makes frames of what was left.
struct Maker<'h, Owned> {
    heap: &'h mut FlatHeap,
    owned: Owned,
    /// The variables and iterators that have a frame.
    known: BTreeSet<usize>,
    first_loop: usize,
}

impl<Owned: Iterator<Item = (FlatVal, bool)>> Maker<'_, Owned> {
    fn owned(&mut self) -> (FlatVal, bool) {
        self.owned.next().expect("each value")
    }

    fn parts(&mut self, parts: Vec<Part<'_>>) -> Result<Vec<LeftPart>, Error> {
        let mut made = Vec::with_capacity(parts.len());
        for part in parts {
            match part {
                Part::Function(place, values) => {
                    made.extend(self.frame(place, values)?.map(LeftPart::Frame));
                }
                Part::Handler(arms, ret) => {
                    let arms = (arms.into_iter())
                        .map(|(about, _)| {
                            let (op, class, arity) = unpack_arm(about);
                            (op, class, arity, self.owned().0)
                        })
                        .collect();
                    let ret = ret.map(|_| self.owned().0);
                    made.push(LeftPart::Handler(LeftHandler { arms, ret }));
                }
            }
        }
        Ok(made)
    }

    fn frame(&mut self, place: &Place, values: Vec<Value<'_>>) -> Result<Option<LeftFrame>, Error> {
        let mut frame = LeftFrame {
            code: place.code,
            pc: place.pc,
            slots: Vec::with_capacity(values.len()),
            continuation: None,
            vars: Vec::new(),
            iterators: Vec::new(),
            next: None,
        };
        for (&(slot, _), value) in place.slots.iter().zip(values) {
            let value = match value {
                Value::Number(number) => self.heap.from_int64(number),
                Value::NoToken => FlatVal::REUSE_NULL,
                Value::Of(_) => {
                    let (value, is_new) = self.owned();
                    self.take(&mut frame, value, is_new)?
                }
                Value::Continuation(parts) => {
                    frame.continuation = Some((slot, self.parts(parts)?));
                    continue;
                }
            };
            frame.slots.push((slot, value));
        }
        if place.code >= self.first_loop {
            for (_, value) in frame.slots {
                self.heap.drop_val(value)?;
            }
            return Ok(None);
        }
        frame.next = match place.waits {
            Waits::Nothing | Waits::Part => None,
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
                    items: take_items(self.heap, list)?,
                    remaining: None,
                    dst,
                }))
            }
        };
        Ok(Some(frame))
    }

    /// What the interpreter has in place of `value`. The first frame with a
    /// variable that the call made has to close it.
    fn take(
        &mut self,
        frame: &mut LeftFrame,
        value: FlatVal,
        is_new: bool,
    ) -> Result<FlatVal, Error> {
        let Some(object) = value.ptr_word_idx().filter(|_| is_new) else {
            return Ok(value);
        };
        let resources = match word0_kind(self.heap.word0(object)) {
            // it does not tell what it was, and the interpreter asks for that
            OBJ_REUSE_TOKEN => {
                self.heap.drop_val(value)?;
                return Ok(FlatVal::REUSE_NULL);
            }
            OBJ_VAR_CELL => &mut frame.vars,
            OBJ_LIST_ITER => &mut frame.iterators,
            _ => return Ok(value),
        };
        if self.known.insert(object as usize) {
            resources.push(self.heap.dup(value)?);
        }
        Ok(value)
    }
}
