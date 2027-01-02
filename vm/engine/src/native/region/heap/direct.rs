//! Calls and closures without the checks of their guards.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::opcode::{
    CompiledFunction, DirectCallOp, Instr, PoolNodeKind, Prepared as EnginePrepared,
};
use crate::opt_pc::compact_reachable;
use crate::opt_scalar_pass::match_static_global_closure;

/// Where each instruction of a changed function was before, by its code.
pub(super) type Origins = BTreeMap<usize, Vec<usize>>;

/// Where the instruction at `pc` of the function `code` was before.
pub(super) fn origin(origins: &Origins, code: usize, pc: usize) -> usize {
    origins.get(&code).map_or(pc, |origins| origins[pc])
}

/// `bytecode` with every direct call taken, or the calls it falls back to when
/// the guards may not hold or the function returns several values at once. A call
/// under `try` always takes those. The closures without captures that the pool has
/// are taken as well.
pub(super) fn take_direct_calls(bytecode: &Arc<EnginePrepared>) -> (Arc<EnginePrepared>, Origins) {
    let mut taken = Arc::clone(bytecode);
    let mut origins = Origins::new();
    let constants = (bytecode.dict_pool.iter())
        .flat_map(|entry| entry.guard_globals.iter().copied())
        .collect();
    for (code, function) in bytecode.functions.iter().enumerate() {
        let calls: Vec<_> = (function.instructions.iter().enumerate())
            .filter_map(|(pc, instr)| {
                let instrs = direct(bytecode, &constants, pc, instr)
                    .or_else(|| pooled(bytecode, function, pc, instr))?;
                Some((pc, instrs))
            })
            .collect();
        if calls.is_empty() {
            continue;
        }
        let function = &mut Arc::make_mut(&mut taken).functions[code];
        let mut end = 0;
        for (pc, instrs) in calls {
            // this one is on the way that the one before does not take
            if pc < end {
                continue;
            }
            end = pc + instrs.len();
            for (at, instr) in (pc..).zip(instrs) {
                function.instructions[at] = instr;
            }
        }
        origins.insert(code, compact_reachable(function));
    }
    (taken, origins)
}

/// What replaces `instr` at `pc` and the fallback after it.
fn direct(
    bytecode: &EnginePrepared,
    constants: &BTreeSet<(usize, usize)>,
    pc: usize,
    instr: &Instr,
) -> Option<Vec<Instr>> {
    match instr {
        Instr::CallDirect(op) if holds(bytecode, constants, op) && op.hit_pc > pc + 1 => {
            let call = list_function(bytecode, op).unwrap_or_else(|| Instr::Call {
                dst: op.dsts[0],
                code: op.code,
                args: op.args.clone(),
            });
            Some(vec![call, Instr::Jump { target: op.hit_pc }])
        }
        Instr::TailCallDirect(op) if holds(bytecode, constants, op) => {
            let value = op.dsts[0];
            let has_fallback = op.hit_pc > pc + 1;
            if has_fallback && let Some(call) = list_function(bytecode, op) {
                return Some(vec![call, Instr::Return { value }]);
            }
            let call = Instr::TailCall {
                dst: value,
                code: op.code,
                args: op.args.clone(),
            };
            // never reached, but it ends the block, so that the fallback goes away
            let after = has_fallback.then_some(Instr::MatchFail);
            Some([call].into_iter().chain(after).collect())
        }
        // the body is here already, and nothing but a debugger refuses it
        Instr::CallDirect(_)
        | Instr::TailCallDirect(_)
        | Instr::TryCall(_)
        | Instr::GuardInlined { callee: None, .. } => Some(vec![Instr::Jump { target: pc + 1 }]),
        _ => None,
    }
}

/// What replaces the `instr` of `function` at `pc` that gets a closure from the pool or
/// asks for its code.
fn pooled(
    bytecode: &EnginePrepared,
    function: &CompiledFunction,
    pc: usize,
    instr: &Instr,
) -> Option<Vec<Instr>> {
    match *instr {
        Instr::LoadPool { dst, hit_pc, .. } => {
            let code = pooled_closure(bytecode, pc, instr)?;
            let closure = Instr::Closure {
                dst,
                code,
                captures: Vec::new(),
            };
            Some(vec![closure, Instr::Jump { target: hit_pc }])
        }
        Instr::GuardInlined {
            callee: Some((slot, code)),
            ..
        } => {
            // the way without the pool, which is not taken, sets the slot too
            let mut skipped = 0;
            let mut is_known = false;
            for (at, instr) in function.instructions.iter().enumerate() {
                let mut sets = false;
                instr.for_each_write_slot(|written| sets |= written == slot);
                if !sets || at < skipped {
                    continue;
                }
                let Instr::LoadPool { hit_pc, .. } = *instr else {
                    return None;
                };
                if pooled_closure(bytecode, at, instr) != Some(code) {
                    return None;
                }
                skipped = hit_pc;
                is_known = true;
            }
            is_known.then(|| vec![Instr::Jump { target: pc + 1 }])
        }
        _ => None,
    }
}

/// The code of the closure without captures that `instr` at `pc` gets from the pool.
/// The guards hold, as [`holds`] tells for those of calls.
fn pooled_closure(bytecode: &EnginePrepared, pc: usize, instr: &Instr) -> Option<usize> {
    let Instr::LoadPool {
        pool_id, hit_pc, ..
    } = *instr
    else {
        return None;
    };
    let entry = &bytecode.dict_pool[pool_id];
    let holds = |&(global, init): &(usize, usize)| bytecode.globals.get(global) == Some(&init);
    match &entry.kind {
        PoolNodeKind::Closure { code, captures }
            if captures.is_empty() && hit_pc > pc + 1 && entry.guard_globals.iter().all(holds) =>
        {
            Some(*code)
        }
        _ => None,
    }
}

/// The list function that is all `op` calls. In its place the closure it gets is
/// known more often.
fn list_function(bytecode: &EnginePrepared, op: &DirectCallOp) -> Option<Instr> {
    let function = &bytecode.functions[op.code];
    match function.instructions.as_slice() {
        [
            Instr::ListCb {
                dst,
                op: list,
                args,
            },
            Instr::Return { value },
        ] if dst == value => {
            let given =
                |slot| Some(op.args[function.params.iter().position(|param| param == slot)?]);
            Some(Instr::ListCb {
                dst: op.dsts[0],
                op: *list,
                args: args.iter().map(given).collect::<Option<_>>()?,
            })
        }
        _ => None,
    }
}

/// Whether the guards of `op` always hold. The interpreter also checks that no
/// guarded global is being computed. But making a closure calls nothing, and the
/// pool holds no value of a global that needs itself. Those are `constants`,
/// each with its initializer.
fn holds(
    bytecode: &EnginePrepared,
    constants: &BTreeSet<(usize, usize)>,
    op: &DirectCallOp,
) -> bool {
    op.dsts.len() == 1
        && op.guard_globals.iter().all(|&(global, init)| {
            bytecode.globals.get(global) == Some(&init)
                && (constants.contains(&(global, init))
                    || match_static_global_closure(bytecode, global).is_some())
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean_cert_tests::image;
    use crate::opcode::{FunctionDebug, PoolEntry, PoolVal};

    const CODE: usize = 1;

    /// The code of a function that applies the closure of `CODE` from the pool, whose
    /// way without the pool makes one of `other`.
    fn taken(captures: Vec<PoolVal>, other: usize, guards: Vec<(usize, usize)>) -> Vec<Instr> {
        let closure = Instr::Closure {
            dst: 1,
            code: other,
            captures: Vec::new(),
        };
        let function = CompiledFunction {
            params: vec![0],
            slots: 3,
            instructions: vec![
                Instr::LoadPool {
                    dst: 1,
                    pool_id: 0,
                    hit_pc: 2,
                },
                closure,
                Instr::GuardInlined {
                    callee: Some((1, CODE)),
                    miss_pc: 5,
                },
                Instr::Drop { src: 1 },
                Instr::Return { value: 0 },
                Instr::Apply {
                    dst: 2,
                    function: 1,
                    argument: 0,
                },
                Instr::Return { value: 2 },
            ],
            spans: Vec::new(),
            reserve: None,
            block_len: Box::default(),
            debug: FunctionDebug::default(),
        };
        let bytecode = EnginePrepared {
            functions: vec![function].into(),
            dict_pool: vec![PoolEntry {
                kind: PoolNodeKind::Closure {
                    code: CODE,
                    captures,
                },
                guard_globals: guards,
            }],
            ..image()
        };
        let (taken, _) = take_direct_calls(&Arc::new(bytecode));
        taken.functions[0].instructions.clone()
    }

    #[test]
    fn a_closure_from_the_pool_is_known() {
        let instructions = taken(Vec::new(), CODE, vec![(0, 0)]);
        assert!(
            (instructions.iter()).all(|instr| !matches!(
                instr,
                Instr::LoadPool { .. } | Instr::GuardInlined { .. } | Instr::Apply { .. }
            )),
            "{instructions:?}"
        );
    }

    #[test]
    fn a_closure_that_may_be_another_is_asked() {
        let asks = |instructions: &[Instr]| {
            (instructions.iter()).any(|instr| matches!(instr, Instr::Apply { .. }))
        };
        // the global has another initializer
        assert!(asks(&taken(Vec::new(), CODE, vec![(0, 7)])));
        assert!(asks(&taken(vec![PoolVal::Node(0)], CODE, Vec::new())));
    }
}
