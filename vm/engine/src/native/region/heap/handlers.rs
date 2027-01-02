//! The handlers that native code installs itself.
//!
//! A `handle` has native code when it is known what each of its arms does. An arm
//! that comes back runs where the operation is performed. Any other one runs in the
//! place of the handler: the functions in between suspend, as `suspend` describes, and
//! what they kept is the continuation. Only native code knows how to go on with that,
//! so an arm has to call it, drop it or do nothing with it.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::types::OpClass;

use super::super::select::compute_escaped_loop_exits;
use super::direct::{Origins, origin};
use super::operations::{MOST_STEPS, performed, runs_to_its_end};
use crate::opcode::{
    CompiledFunction, CompiledHandlerOp, Instr, PoolNodeKind, Prepared as EnginePrepared,
};

/// The most arguments of an operation, and the most functions of a program with
/// handlers. Both are in one word of a handler.
const MOST_ARGUMENTS: usize = 1 << 6;
const MOST_FUNCTIONS: usize = 1 << 24;

/// A function and the place of an instruction in it, before anything was changed.
pub(super) type At = (usize, usize);

/// What answers an operation of a handler.
#[derive(Clone)]
pub(super) struct Arm {
    pub(super) op: usize,
    pub(super) class: OpClass,
    pub(super) record: bool,
    pub(super) arity: usize,
    /// The slot with its closure.
    pub(super) slot: usize,
    /// What runs in the place of the handler: the function that gets the continuation,
    /// or the last argument when there is none.
    pub(super) last: Option<usize>,
    /// The slots of that function that have the continuation.
    continuation: BTreeSet<usize>,
}

/// A `handle` with native code. The closures it gets are made next to it.
#[derive(Clone)]
pub(super) struct Site {
    /// The functions of the closures.
    pub(super) body: usize,
    pub(super) ret: Option<usize>,
    pub(super) arms: Vec<Arm>,
}

impl Site {
    /// The functions that run instead of the body.
    pub(super) fn after(&self) -> impl Iterator<Item = usize> {
        (self.arms.iter().filter_map(|arm| arm.last)).chain(self.ret)
    }

    /// The operations that suspend the body.
    pub(super) fn suspending(&self) -> impl Iterator<Item = usize> {
        let arms = self.arms.iter().filter(|arm| arm.class != OpClass::Tail);
        arms.map(|arm| arm.op)
    }
}

/// These handlers by place.
#[derive(Clone, Default)]
pub(crate) struct Handlers {
    pub(super) sites: BTreeMap<At, Site>,
    /// The slots with a continuation, by the function that gets it.
    continuations: BTreeMap<usize, BTreeSet<usize>>,
}

impl Handlers {
    pub(super) fn of(
        bytecode: &EnginePrepared,
        origins: &Origins,
        covers: impl Fn(&EnginePrepared, &Instr) -> bool,
    ) -> Self {
        let handles = |function: &CompiledFunction| {
            (function.instructions.iter()).any(|instr| matches!(instr, Instr::Handle { .. }))
        };
        if bytecode.functions.len() > MOST_FUNCTIONS || !bytecode.functions.iter().any(handles) {
            return Self::default();
        }
        let mut sites = BTreeMap::new();
        let functions = (0..bytecode.functions.len()).collect();
        let exits = compute_escaped_loop_exits(bytecode, &functions);
        for (code, function) in bytecode.functions.iter().enumerate() {
            for (pc, instr) in function.instructions.iter().enumerate() {
                let Some(site) = site(bytecode, &covers, function, instr) else {
                    continue;
                };
                let runs = site.after().chain([site.body]);
                if runs.into_iter().all(|code| exits[&code].is_empty()) {
                    sites.insert((code, origin(origins, code, pc)), site);
                }
            }
        }
        Self::new(sites)
    }

    fn new(sites: BTreeMap<At, Site>) -> Self {
        let arms = sites.values().flat_map(|site| &site.arms);
        let continuations = arms
            .filter(|arm| arm.class == OpClass::Control)
            .filter_map(|arm| Some((arm.last?, arm.continuation.clone())))
            .collect();
        Self {
            sites,
            continuations,
        }
    }

    /// These but for the ones at the places `uncovered`.
    pub(super) fn without(mut self, uncovered: &BTreeSet<At>) -> Self {
        self.sites.retain(|at, _| !uncovered.contains(at));
        Self::new(self.sites)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }

    /// Whether there is native code for `instr`, which was at `at` of `origins`.
    pub(super) fn covers(&self, origins: &Origins, (code, pc): At, instr: &Instr) -> bool {
        match instr {
            Instr::Handle { .. } => self.sites.contains_key(&(code, origin(origins, code, pc))),
            _ => performed(instr).is_some_and(|(_, op, _)| self.answers(op).next().is_some()),
        }
    }

    /// How the handlers answer `op`; nothing when none does.
    pub(super) fn answers(&self, op: usize) -> impl Iterator<Item = OpClass> {
        let arms = self.sites.values().flat_map(|site| &site.arms);
        arms.filter(move |arm| arm.op == op).map(|arm| arm.class)
    }

    /// Whether `instr` installs one of these or can perform an operation of one.
    pub(super) fn runs(&self, instr: &Instr) -> bool {
        matches!(instr, Instr::Handle { .. })
            || performed(instr).is_some_and(|(_, op, _)| self.answers(op).next().is_some())
    }

    /// Whether an answer to `op` suspends the functions up to the handler.
    pub(super) fn suspend_for(&self, op: usize) -> bool {
        self.answers(op).any(|class| class != OpClass::Tail)
    }

    /// Whether `slot` of the function `code` can have a continuation.
    pub(super) fn is_continuation(&self, code: usize, slot: usize) -> bool {
        (self.continuations.get(&code)).is_some_and(|slots| slots.contains(&slot))
    }

    /// Whether `instr` of the function `code` calls a continuation.
    pub(super) fn resumes(&self, code: usize, instr: &Instr) -> bool {
        match instr {
            Instr::Apply { function, .. } | Instr::TailApply { function, .. } => {
                self.is_continuation(code, *function)
            }
            _ => false,
        }
    }
}

fn site(
    bytecode: &EnginePrepared,
    covers: impl Fn(&EnginePrepared, &Instr) -> bool,
    function: &CompiledFunction,
    instr: &Instr,
) -> Option<Site> {
    let Instr::Handle {
        body,
        operations,
        ret,
        errors: None,
        ..
    } = instr
    else {
        return None;
    };
    let body = made_in(function, *body)?;
    let ret = match ret {
        Some(ret) => Some(made_in(function, *ret)?),
        None => None,
    };
    let arms = (operations.iter())
        .map(|op| arm(bytecode, &covers, function, op))
        .collect::<Option<_>>()?;
    Some(Site { body, ret, arms })
}

fn arm(
    bytecode: &EnginePrepared,
    covers: impl Fn(&EnginePrepared, &Instr) -> bool,
    function: &CompiledFunction,
    op: &CompiledHandlerOp,
) -> Option<Arm> {
    if op.dicts != 0 || op.arity == 0 || op.arity >= MOST_ARGUMENTS {
        return None;
    }
    let first = made_in(function, op.function)?;
    // the function that gets the argument after `count` others
    let nth =
        |count: usize| (0..count).try_fold(first, |code, _| returned_by(&bytecode.functions[code]));
    let mut continuation = BTreeSet::new();
    let last = match op.class {
        OpClass::Tail => {
            runs_to_its_end(bytecode, covers, first, op.arity)?;
            None
        }
        OpClass::Abort => {
            if op.arity > 1 {
                runs_to_its_end(bytecode, covers, first, op.arity - 1)?;
            }
            Some(nth(op.arity - 1)?)
        }
        OpClass::Control => {
            runs_to_its_end(bytecode, covers, first, op.arity)?;
            let last = nth(op.arity)?;
            continuation = continuation_slots(&bytecode.functions[last])?;
            Some(last)
        }
    };
    Some(Arm {
        op: op.op_id,
        class: op.class,
        record: op.record,
        arity: op.arity,
        slot: op.function,
        last,
        continuation,
    })
}

/// The function of the closure that `function` makes for `slot`.
pub(super) fn made_in(function: &CompiledFunction, slot: usize) -> Option<usize> {
    let mut slot = slot;
    for _ in 0..MOST_STEPS {
        let mut from = None;
        let mut writes = usize::from(function.params.contains(&slot));
        for instr in &function.instructions {
            instr.for_each_write_slot(|dst| {
                if dst == slot {
                    writes += 1;
                    from = Some(instr);
                }
            });
        }
        // the code before a copy of the closure makes one here as well
        slot = match from {
            Some(Instr::Move { src, .. } | Instr::Dup { src, .. }) if writes == 1 => *src,
            _ => return made_at(function, slot),
        };
    }
    None
}

/// The function of the closures that `function` puts into `slot`, if it puts nothing
/// else there.
fn made_at(function: &CompiledFunction, slot: usize) -> Option<usize> {
    if function.params.contains(&slot) {
        return None;
    }
    let mut found = BTreeSet::new();
    let mut is_made = true;
    for instr in &function.instructions {
        match instr {
            Instr::Closure { dst, code, .. } if *dst == slot => {
                found.insert(*code);
            }
            Instr::ClosureSpec(op) if op.dst == slot => {
                found.insert(op.base_code);
            }
            _ => instr.for_each_write_slot(|dst| is_made &= dst != slot),
        }
    }
    found.pop_first().filter(|_| is_made && found.is_empty())
}

/// The function of the closure that `function` makes and always returns.
fn returned_by(function: &CompiledFunction) -> Option<usize> {
    let mut found = BTreeSet::new();
    for instr in &function.instructions {
        match instr {
            Instr::Return { value } => {
                found.insert(made_in(function, *value)?);
            }
            Instr::ReturnUnit | Instr::TailCall { .. } | Instr::TailApply { .. } => return None,
            _ => {}
        }
    }
    found.pop_first().filter(|_| found.is_empty())
}

/// The slot with the closure that `instr` calls.
pub(super) fn called_slot(instr: &Instr) -> Option<usize> {
    match instr {
        Instr::Apply { function, .. } | Instr::TailApply { function, .. } => Some(*function),
        Instr::RefModify { func, .. } => Some(*func),
        Instr::ListSortBy { cmp, .. } => Some(*cmp),
        Instr::ListCb { args, .. } => args.first().copied(),
        _ => None,
    }
}

/// The functions of the closures that are called where it is not known which one it is.
/// The function that makes one of the others calls it itself or gives it to a `handle`.
/// Only closures count that a run from `roots` can make.
pub(super) fn unknown_closures(bytecode: &EnginePrepared, roots: &[usize]) -> BTreeSet<usize> {
    let pool = bytecode.dict_pool.iter();
    let mut unknown: BTreeSet<_> = pool
        .filter_map(|entry| match entry.kind {
            PoolNodeKind::Closure { code, .. } => Some(code),
            _ => None,
        })
        .collect();
    let mut work: Vec<_> = roots.iter().chain(&unknown).copied().collect();
    let mut found: BTreeSet<_> = work.iter().copied().collect();
    while let Some(code) = work.pop() {
        let function = &bytecode.functions[code];
        for instr in &function.instructions {
            let mut add = |code| {
                if found.insert(code) {
                    work.push(code);
                }
            };
            instr.for_each_code_ref(&mut add);
            let (slot, codes) = match instr {
                Instr::Global { global, .. } => {
                    add(bytecode.globals[*global]);
                    continue;
                }
                Instr::Closure { dst, code, .. } => (*dst, vec![*code]),
                Instr::ClosureSpec(op) => (op.dst, vec![op.base_code, op.spec_code]),
                _ => continue,
            };
            if made_in(function, slot).is_none() || !is_only_called(function, slot) {
                unknown.extend(codes);
            }
        }
    }
    unknown
}

fn is_only_called(function: &CompiledFunction, slot: usize) -> bool {
    let slots = copies(function, slot);
    function.instructions.iter().all(|instr| {
        let mut reads = 0;
        instr.for_each_read_slot(|slot| reads += usize::from(slots.contains(&slot)));
        match instr {
            Instr::Move { .. } | Instr::Dup { .. } | Instr::Drop { .. } | Instr::Handle { .. } => {
                true
            }
            _ => reads == usize::from(called_slot(instr).is_some_and(|slot| slots.contains(&slot))),
        }
    })
}

/// `slot` and those that `function` copies it to.
fn copies(function: &CompiledFunction, slot: usize) -> BTreeSet<usize> {
    let mut slots = BTreeSet::from([slot]);
    loop {
        let before = slots.len();
        for instr in &function.instructions {
            if let Instr::Move { dst, src } | Instr::Dup { dst, src } = instr
                && slots.contains(src)
            {
                slots.insert(*dst);
            }
        }
        if slots.len() == before {
            return slots;
        }
    }
}

/// The slots of `function` that have the continuation it gets, when it only calls and
/// drops it.
fn continuation_slots(function: &CompiledFunction) -> Option<BTreeSet<usize>> {
    let [_, continuation] = *function.params.as_slice() else {
        return None;
    };
    let slots = copies(function, continuation);
    let is_known = function.instructions.iter().all(|instr| {
        let (mut reads, mut writes) = (0, 0);
        instr.for_each_read_slot(|slot| reads += usize::from(slots.contains(&slot)));
        instr.for_each_write_slot(|slot| writes += usize::from(slots.contains(&slot)));
        match instr {
            Instr::Move { .. } => reads == writes,
            Instr::Drop { .. } => true,
            Instr::Apply { function, .. } | Instr::TailApply { function, .. } => {
                writes == 0 && reads == usize::from(slots.contains(function))
            }
            _ => reads == 0 && writes == 0,
        }
    });
    is_known.then_some(slots)
}
