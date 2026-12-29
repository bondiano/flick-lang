//! Operations of effects that native code runs the arm of.
//!
//! The arm of a plain operation gives its result back to where the operation was
//! performed, so running it is a call of its closure. The machine says before each
//! call of native code which closure that is, and it stays the same during the call:
//! the handlers that native code installs itself are looked at first.

use std::collections::{BTreeMap, BTreeSet};
use std::slice;

use flick_core::types::OpClass;
use wasm_encoder::{BlockType, Instruction as I};

use super::super::emit_call_ops::emit_indirect_apply;
use super::super::emit_calls::FnEmitter;
use super::super::emit_ops_arith::push_ops;
use super::super::layout::{BAILOUT_GUARD, GL_FUEL, NOTE_EVALUATED, val_initializing, val_uninit};
use super::callbacks::Locals;
use super::emit::{bail_if, emit_note, set_slot};
use super::linear::is_linear;
use super::suspend::{emit_find, emit_suspend};
use crate::opcode::{CompiledFunction, Instr, Prepared as EnginePrepared};

/// The fuel an arm gets at least. It cannot be left in the middle, so one that ran
/// out would have the interpreter repeat the whole call.
const ARM_FUEL: i64 = 500;

/// How far to look for where a closure comes from.
pub(super) const MOST_STEPS: usize = 12;

/// The most calls to look at in an arm.
const MOST_RUNS: usize = 64;

/// An operation with an arm that native code can run to its end.
#[derive(Default)]
struct Operation {
    /// The functions of its arms.
    arms: BTreeSet<usize>,
    /// Those and all that they can run.
    runs: BTreeSet<usize>,
}

/// These operations by number.
#[derive(Default)]
pub(crate) struct Operations(BTreeMap<usize, Operation>);

impl Operations {
    pub(super) fn of(
        bytecode: &EnginePrepared,
        covers: impl Fn(&EnginePrepared, &Instr) -> bool,
    ) -> Self {
        let mut operations = Self::default();
        for function in &bytecode.functions {
            for instr in &function.instructions {
                let Instr::Handle {
                    operations: installed,
                    ..
                } = instr
                else {
                    continue;
                };
                let plain = (installed.iter())
                    .filter(|op| op.class == OpClass::Tail && op.dicts == 0 && op.arity > 0);
                for op in plain {
                    for arm in closures_in(function, op.function) {
                        if let Some(runs) = runs_to_its_end(bytecode, &covers, arm, op.arity) {
                            let operation = operations.0.entry(op.op_id).or_default();
                            operation.arms.insert(arm);
                            operation.runs.extend(runs);
                        }
                    }
                }
            }
        }
        operations
    }

    /// Whether native code can run an arm for `instr`.
    pub(super) fn covers(&self, instr: &Instr) -> bool {
        performed(instr).is_some_and(|(_, op, args)| !args.is_empty() && self.0.contains_key(&op))
    }

    /// The functions that performing `op` can run.
    pub(super) fn runs(&self, op: usize) -> impl Iterator<Item = usize> {
        (self.0.get(&op).into_iter()).flat_map(|operation| operation.runs.iter().copied())
    }

    /// The functions of the arms for each operation.
    pub(super) fn arms(&self) -> BTreeMap<usize, BTreeSet<usize>> {
        (self.0.iter())
            .map(|(&op, operation)| (op, operation.arms.clone()))
            .collect()
    }
}

/// Where the result of `instr` goes, which operation it performs and the arguments,
/// if it performs one without dictionaries.
pub(in super::super) fn performed(instr: &Instr) -> Option<(usize, usize, &[usize])> {
    match instr {
        Instr::Perform {
            dst,
            op_id,
            dicts,
            args,
        } if dicts.is_empty() => Some((*dst, *op_id, args)),
        Instr::PerformScalar { dst, op_id, arg }
        | Instr::PerformUnitMemo {
            dst,
            op_id,
            unit: arg,
        } => Some((*dst, *op_id, slice::from_ref(arg))),
        _ => None,
    }
}

/// The global of a region that has the arm for `op`, after those of the program.
pub(in super::super) const fn arm_global(bytecode: &EnginePrepared, op: usize) -> usize {
    bytecode.globals.len() + op
}

/// The functions of the closures that `function` puts into `slot`.
fn closures_in(function: &CompiledFunction, slot: usize) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for instr in &function.instructions {
        let dst = match instr {
            Instr::Closure { dst, .. } => *dst,
            Instr::ClosureSpec(op) => op.dst,
            _ => continue,
        };
        if dst == slot {
            instr.for_each_code_ref(|code| {
                found.insert(code);
            });
        }
    }
    found
}

/// The functions that the arm `code` of an operation with `arity` arguments can run;
/// `None` when native code could have to leave it, or when it could perform an
/// operation: another handler answers that than the one that does outside of the arm.
pub(super) fn runs_to_its_end(
    bytecode: &EnginePrepared,
    covers: impl Fn(&EnginePrepared, &Instr) -> bool,
    code: usize,
    arity: usize,
) -> Option<BTreeSet<usize>> {
    let arm = Run::of_closure(code, None);
    let mut work = vec![arm.clone()];
    let mut part = arm;
    for _ in 1..arity {
        part = Run::of_closure(part.gives(bytecode, MOST_STEPS)?, None);
        work.push(part.clone());
    }
    let mut found: BTreeSet<_> = work.iter().cloned().collect();
    while let Some(run) = work.pop() {
        let function = &bytecode.functions[run.code];
        if function.reserve.is_some() || !is_linear(function) || found.len() > MOST_RUNS {
            return None;
        }
        for instr in &function.instructions {
            if !covers(bytecode, instr) || can_run_anything(instr) {
                return None;
            }
            let closure = |slot| run.closure_in(bytecode, slot, MOST_STEPS);
            let next = match instr {
                Instr::Global { global, .. } => Run::of(bytecode.globals[*global], Vec::new()),
                Instr::Call { code, args, .. } | Instr::TailCall { code, args, .. } => {
                    Run::of(*code, args.iter().map(|&arg| closure(arg)).collect())
                }
                Instr::Apply {
                    function, argument, ..
                }
                | Instr::TailApply {
                    function, argument, ..
                } => Run::of_closure(closure(*function)?, closure(*argument)),
                Instr::RefModify { func, .. } => Run::of_closure(closure(*func)?, None),
                _ => continue,
            };
            if found.insert(next.clone()) {
                work.push(next);
            }
        }
    }
    Some(found.into_iter().map(|run| run.code).collect())
}

/// A call of a function in an arm.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Run {
    code: usize,
    /// The functions of the arguments that are known closures.
    closures: Vec<Option<usize>>,
}

impl Run {
    const fn of(code: usize, closures: Vec<Option<usize>>) -> Self {
        Self { code, closures }
    }

    fn of_closure(code: usize, argument: Option<usize>) -> Self {
        Self::of(code, vec![Some(code), argument])
    }

    /// The function of the closure that `slot` always has, when `steps` are enough to
    /// find that out.
    fn closure_in(&self, bytecode: &EnginePrepared, slot: usize, steps: usize) -> Option<usize> {
        let steps = steps.checked_sub(1)?;
        let function = &bytecode.functions[self.code];
        let from = |slot| self.closure_in(bytecode, slot, steps);
        let mut closures = BTreeSet::new();
        if let Some(at) = function.params.iter().position(|&param| param == slot) {
            closures.insert(self.closures.get(at).copied().flatten()?);
        }
        for instr in &function.instructions {
            let mut is_written = false;
            instr.for_each_write_slot(|dst| is_written |= dst == slot);
            if !is_written {
                continue;
            }
            closures.insert(match instr {
                Instr::Closure { code, .. } => *code,
                Instr::ClosureSpec(op) => op.base_code,
                Instr::Dup { src, .. } | Instr::Move { src, .. } => from(*src)?,
                Instr::Global { global, .. } => {
                    Self::of(bytecode.globals[*global], Vec::new()).gives(bytecode, steps)?
                }
                Instr::Call { code, args, .. } => {
                    let args = args.iter().map(|&arg| from(arg)).collect();
                    Self::of(*code, args).gives(bytecode, steps)?
                }
                Instr::Apply {
                    function, argument, ..
                } => Self::of_closure(from(*function)?, from(*argument)).gives(bytecode, steps)?,
                _ => return None,
            });
        }
        closures.pop_first().filter(|_| closures.is_empty())
    }

    /// The function of the closure that the call always returns.
    fn gives(&self, bytecode: &EnginePrepared, steps: usize) -> Option<usize> {
        let mut closures = BTreeSet::new();
        for instr in &bytecode.functions[self.code].instructions {
            match instr {
                Instr::Return { value } => {
                    closures.insert(self.closure_in(bytecode, *value, steps)?);
                }
                Instr::ReturnUnit | Instr::TailCall { .. } | Instr::TailApply { .. } => {
                    return None;
                }
                _ => {}
            }
        }
        closures.pop_first().filter(|_| closures.is_empty())
    }
}

/// Whether `instr` can run a closure from elsewhere, raise an error or take so long
/// that it has to pause.
const fn can_run_anything(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::ListCb { .. }
            | Instr::ListSortBy { .. }
            | Instr::Method { .. }
            | Instr::Try { .. }
            | Instr::Raise { .. }
            | Instr::FromResult { .. }
            | Instr::Loop { .. }
            | Instr::LoopExit { .. }
            | Instr::GenerateStrict { .. }
            | Instr::Yield { .. }
    )
}

/// Emits `instr` if it performs an operation.
pub(super) fn emit_instr(em: &mut FnEmitter<'_, '_>, pc: usize, instr: &Instr) -> bool {
    let Some((dst, op, args)) = performed(instr) else {
        return false;
    };
    let l = Locals::of(em);
    let (arm, class) = (l.result, l.first);
    push_ops(
        em,
        &[I::GlobalGet(GL_FUEL), I::I64Const(ARM_FUEL), I::I64LtS],
    );
    bail_if(em);
    let answers: Vec<_> = em.ctx.heap.handlers.answers(op).collect();
    if answers.is_empty() {
        emit_known(em, op, arm);
    } else {
        emit_find(em, op, (arm, class), |em| emit_known(em, op, arm));
    }
    let (&last, others) = args.split_last().expect("an argument");
    for &arg in others {
        emit_indirect_apply(em, arm, arm, em.slot(arg));
    }
    if answers.contains(&OpClass::Abort) {
        emit_suspend(em, pc, OpClass::Abort, (arm, class), Some(last));
    }
    emit_indirect_apply(em, arm, arm, em.slot(last));
    if answers.contains(&OpClass::Control) {
        emit_suspend(em, pc, OpClass::Control, (arm, class), None);
    }
    em.f.instruction(&I::LocalGet(arm));
    set_slot(em, dst);
    true
}

/// Puts the arm that the machine found for `op` into the local `arm`.
fn emit_known(em: &mut FnEmitter<'_, '_>, op: usize, arm: u32) {
    let known = em.ctx.global_slot_by_idx[&arm_global(em.ctx.bytecode, op)];
    push_ops(
        em,
        &[
            I::GlobalGet(known),
            I::LocalTee(arm),
            I::I64Const(val_uninit().cast_signed()),
            I::I64Eq,
        ],
    );
    em.f.hint_unlikely();
    em.push_if(BlockType::Empty);
    // the machine looks for the arm before the next call
    push_ops(
        em,
        &[
            I::I64Const(val_initializing().cast_signed()),
            I::GlobalSet(known),
        ],
    );
    emit_note(em, NOTE_EVALUATED);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
}
