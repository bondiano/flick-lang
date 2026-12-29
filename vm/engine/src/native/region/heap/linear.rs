//! Which functions take every value they hold at most once.

use std::collections::{BTreeMap, BTreeSet};

use super::cells::split;
use crate::opcode::{CompiledFunction, Instr, ValueSource};
use crate::opt_short_body::step_linear_op;
use crate::opt_slots::collect_branch_targets;

pub(in super::super) type Held = BTreeSet<usize>;

/// Whether each path through `function` takes what its slots hold at most once,
/// as native code runs it. Counting what the instructions copy and drop, and
/// dropping what is [`left_over`], then accounts for every pointer.
pub(super) fn is_linear(function: &CompiledFunction) -> bool {
    walk(function, |_, _, _| {})
}

/// The places of the instructions that some path through `function` comes to.
pub(super) fn reached(function: &CompiledFunction) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    walk(function, |pc, _, _| {
        found.insert(pc);
    });
    found
}

/// The slots that hold something before an instruction, by its place, unless
/// there are more than `most`.
pub(in super::super) fn held_before(
    function: &CompiledFunction,
    most: usize,
) -> BTreeMap<usize, Held> {
    let mut found = BTreeMap::new();
    walk(function, |pc, when, held| {
        if when == When::Before && held.len() <= most {
            found.insert(pc, held.clone());
        }
    });
    found
}

/// The slots that still hold something where an instruction, which has taken its
/// operands, can leave the function, by the place of the instruction.
pub(in super::super) fn left_over(function: &CompiledFunction) -> BTreeMap<usize, Held> {
    let mut found = BTreeMap::new();
    walk(function, |pc, when, held| {
        if when == When::Before {
            return;
        }
        let mut held = held.clone();
        match &function.instructions[pc] {
            Instr::Call { dst, .. }
            | Instr::Loop { dst, .. }
            | Instr::GenerateStrict { dst, .. }
            | Instr::Apply { dst, .. }
            | Instr::Try { dst, .. }
            | Instr::Handle { dst, .. }
            | Instr::Perform { dst, .. }
            | Instr::PerformScalar { dst, .. }
            | Instr::PerformUnitMemo { dst, .. }
            | Instr::FromResult { dst, .. } => {
                held.remove(dst);
            }
            Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::TailCall { .. }
            | Instr::TailApply { .. }
            | Instr::LoopExit { .. }
            | Instr::Raise { .. } => {}
            _ => return,
        }
        if !held.is_empty() {
            found.insert(pc, held);
        }
    });
    found
}

#[derive(Clone, Copy, PartialEq)]
enum When {
    Before,
    After,
}

/// Follows each path through a function and tells `visit` what is held around an
/// instruction. `false` when a value is taken twice.
fn walk(function: &CompiledFunction, mut visit: impl FnMut(usize, When, &Held)) -> bool {
    let instructions = &function.instructions;
    let starts = collect_branch_targets(instructions);
    let entry: Held = function.params.iter().copied().collect();
    // `from` would add a sort of such pairs to the browser VM
    let mut seen = BTreeMap::new();
    seen.insert(0, entry.clone());
    let mut work = vec![(0, entry)];
    while let Some((start, mut held)) = work.pop() {
        for (pc, instr) in instructions.iter().enumerate().skip(start) {
            if pc > start && starts.contains(&pc) {
                // the block at `pc` goes on from here
                if !join(&mut seen, &mut work, pc, held) {
                    return false;
                }
                break;
            }
            visit(pc, When::Before, &held);
            let next = step(instr, function.slots, &mut held);
            visit(pc, When::After, &held);
            match next {
                Next::Wrong => return false,
                Next::Falls => {}
                Next::Ends => break,
                Next::Goes(next) => {
                    if !(next.into_iter()).all(|(pc, held)| join(&mut seen, &mut work, pc, held)) {
                        return false;
                    }
                    break;
                }
            }
        }
    }
    true
}

/// Notes that the block at `pc` can start with `held`; `false` when another path
/// comes there with something else.
fn join(
    seen: &mut BTreeMap<usize, Held>,
    work: &mut Vec<(usize, Held)>,
    pc: usize,
    held: Held,
) -> bool {
    if let Some(known) = seen.get(&pc) {
        return *known == held;
    }
    seen.insert(pc, held.clone());
    work.push((pc, held));
    true
}

enum Next {
    Falls,
    Ends,
    Goes(Vec<(usize, Held)>),
    Wrong,
}

fn step(instr: &Instr, slots: usize, held: &mut Held) -> Next {
    let Some(split) = split(instr, slots) else {
        return step_slots(instr, slots, held);
    };
    if !(split.reads.iter()).all(|(slot, var)| held.contains(var) && held.insert(*slot)) {
        return Next::Wrong;
    }
    let next = step_slots(&split.instr, slots + split.reads.len() + 1, held);
    if (split.updated).is_some_and(|var| !(held.remove(&slots) && held.remove(&var))) {
        return Next::Wrong;
    }
    next
}

#[expect(clippy::too_many_lines, reason = "one arm for each way to use slots")]
fn step_slots(instr: &Instr, slots: usize, held: &mut Held) -> Next {
    let mut take = |taken: &[usize]| taken.iter().all(|slot| held.remove(slot));
    let fits = match instr {
        Instr::Jump { .. } | Instr::GuardInlined { .. } => true,
        Instr::Branch { condition, .. } => take(&[*condition]),
        Instr::CompareBranch { left, right, .. } => {
            [left, right].into_iter().all(|source| match source {
                ValueSource::Slot(slot) => take(&[*slot]),
                ValueSource::Immediate(_) => true,
                ValueSource::Cell(_) => false,
            })
        }
        Instr::CompareOrdBranch { left, right, .. } => take(&[*left, *right]),
        Instr::MatchBranch { object, .. } => held.contains(object),
        Instr::SwitchTag(op) => held.contains(&op.object),
        Instr::ListGetBranch {
            dst,
            index,
            list,
            some_pc,
            none_pc,
        }
        | Instr::StringCharCodeAtBranch {
            dst,
            index,
            string: list,
            some_pc,
            none_pc,
            ..
        } => {
            if !take(&[*index, *list]) {
                return Next::Wrong;
            }
            let none = held.clone();
            if dst.is_some_and(|dst| !held.insert(dst)) {
                return Next::Wrong;
            }
            return Next::Goes(vec![(*some_pc, held.clone()), (*none_pc, none)]);
        }
        Instr::Return { value: src } | Instr::Raise { src } => return ends(take(&[*src])),
        Instr::ReturnUnit | Instr::MatchFail => return Next::Ends,
        Instr::TailCall { args, .. } => return ends(take(args)),
        Instr::TailApply {
            function, argument, ..
        } => return ends(take(&[*function, *argument])),
        Instr::LoopExit { value, .. } => return ends(value.is_none_or(|value| take(&[value]))),
        // native code always takes the way after these
        Instr::LoadPool { .. } | Instr::UnpackOwned { .. } => return Next::Falls,
        Instr::ClosureSpec(op) if op.hit_pc != 0 => return Next::Falls,
        Instr::Global { dst, .. } => return falls(held.insert(*dst)),
        Instr::ListCb { dst, args, .. }
        | Instr::Loop { dst, args, .. }
        | Instr::GenerateStrict { dst, args, .. } => {
            return falls(take(args) && held.insert(*dst));
        }
        Instr::ListSortBy { dst, cmp, list } => {
            return falls(take(&[*cmp, *list]) && held.insert(*dst));
        }
        Instr::Perform {
            dst, dicts, args, ..
        } => return falls(take(dicts) && take(args) && held.insert(*dst)),
        Instr::PerformScalar { dst, arg, .. } | Instr::PerformUnitMemo { dst, unit: arg, .. } => {
            return falls(take(&[*arg]) && held.insert(*dst));
        }
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { dst, args, .. } => return falls(take(args) && held.insert(*dst)),
        Instr::ReadCell { dst, var } => return falls(held.contains(var) && held.insert(*dst)),
        Instr::WriteCell { var, value } => return falls(take(&[*var, *value])),
        Instr::VarSet {
            dst,
            var: left,
            value: right,
        }
        | Instr::RefSet {
            dst,
            cell: left,
            value: right,
        }
        | Instr::RefModify {
            dst,
            cell: left,
            func: right,
        }
        | Instr::RefSame { dst, left, right } => {
            return falls(take(&[*left, *right]) && held.insert(*dst));
        }
        Instr::SeqNextBranch {
            dst,
            iterator,
            some_pc,
            none_pc,
            ..
        } => {
            if !take(&[*iterator]) {
                return Next::Wrong;
            }
            let none = held.clone();
            if dst.is_some_and(|dst| !held.insert(dst)) {
                return Next::Wrong;
            }
            // native code never takes the third way
            return Next::Goes(vec![(*some_pc, held.clone()), (*none_pc, none)]);
        }
        Instr::Try {
            dst,
            body,
            selector,
        } => return falls(take(&[*body, *selector]) && held.insert(*dst)),
        Instr::Handle {
            dst,
            body,
            operations,
            ret,
            errors: None,
        } => {
            let arms = operations.iter().map(|op| op.function);
            let mut taken = arms.chain([*body]).chain(*ret);
            return falls(taken.all(|slot| take(&[slot])) && held.insert(*dst));
        }
        Instr::Recovery { dst, selected } => {
            return falls(selected.is_none_or(|body| take(&[body])) && held.insert(*dst));
        }
        Instr::HostIntrinsic { dst, src, .. }
        | Instr::FromResult { dst, src }
        | Instr::VarMake { dst, src }
        | Instr::VarGet { dst, var: src }
        | Instr::RefMake { dst, src }
        | Instr::RefGet { dst, cell: src }
        | Instr::SeqOpen { dst, source: src }
        | Instr::SeqNext { dst, iterator: src }
        | Instr::Yield { dst, value: src } => {
            return falls(take(&[*src]) && held.insert(*dst));
        }
        _ => return falls(step_linear_op(instr, slots, held)),
    };
    if !fits {
        return Next::Wrong;
    }
    let mut next = Vec::new();
    instr.for_each_pc_target(|pc| next.push((pc, held.clone())));
    Next::Goes(next)
}

const fn ends(fits: bool) -> Next {
    if fits { Next::Ends } else { Next::Wrong }
}

const fn falls(fits: bool) -> Next {
    if fits { Next::Falls } else { Next::Wrong }
}
