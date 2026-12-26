//! Which functions consume every value they hold exactly once.

use std::collections::{BTreeMap, BTreeSet};

use crate::opcode::{CompiledFunction, Instr, ValueSource};
use crate::opt_short_body::step_linear_op;
use crate::opt_slots::collect_branch_targets;

type Held = BTreeSet<usize>;

/// Whether each path through `function` takes what its slots hold exactly once,
/// as native code runs it. Counting what the instructions copy and drop then
/// accounts for every pointer, and nothing is left to release at a return.
pub(super) fn is_linear(function: &CompiledFunction) -> bool {
    let instructions = &function.instructions;
    let starts = collect_branch_targets(instructions);
    let entry: Held = function.params.iter().copied().collect();
    let mut seen = BTreeMap::from([(0, entry.clone())]);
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
            match step(instr, function.slots, &mut held) {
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
        Instr::Return { value } => return ends(take(&[*value]) && held.is_empty()),
        Instr::ReturnUnit => return ends(held.is_empty()),
        Instr::TailCall { args, .. } => return ends(take(args) && held.is_empty()),
        Instr::TailApply {
            function, argument, ..
        } => return ends(take(&[*function, *argument]) && held.is_empty()),
        Instr::MatchFail => return Next::Ends,
        // native code always takes the way after these
        Instr::LoadPool { .. } | Instr::UnpackOwned { .. } => return Next::Falls,
        Instr::ClosureSpec(op) if op.hit_pc != 0 => return Next::Falls,
        Instr::Global { dst, .. } => return falls(held.insert(*dst)),
        Instr::ListCb { dst, args, .. } => {
            return falls(take(args) && held.insert(*dst));
        }
        Instr::HostIntrinsic { dst, src, .. } => {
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
