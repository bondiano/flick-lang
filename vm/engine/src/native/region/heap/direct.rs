//! Calls without the checks of their guards.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::opcode::{DirectCallOp, Instr, Prepared as EnginePrepared};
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
/// under `try` always takes those.
pub(super) fn take_direct_calls(bytecode: &Arc<EnginePrepared>) -> (Arc<EnginePrepared>, Origins) {
    let mut taken = Arc::clone(bytecode);
    let mut origins = Origins::new();
    let constants = (bytecode.dict_pool.iter())
        .flat_map(|entry| entry.guard_globals.iter().copied())
        .collect();
    for (code, function) in bytecode.functions.iter().enumerate() {
        let calls: Vec<_> = (function.instructions.iter().enumerate())
            .filter_map(|(pc, instr)| Some((pc, direct(bytecode, &constants, pc, instr)?)))
            .collect();
        if calls.is_empty() {
            continue;
        }
        let function = &mut Arc::make_mut(&mut taken).functions[code];
        for (pc, instrs) in calls {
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
