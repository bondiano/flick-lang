//! Calls without the closures of their curried form.

use std::borrow::Cow;

use crate::opcode::{DirectCallOp, Instr, Prepared as EnginePrepared};
use crate::opt_pc::compact_reachable;
use crate::opt_scalar_pass::match_static_global_closure;

/// `bytecode` with every direct call taken. The curried calls it falls back to
/// build closures, and a region over the heap cannot.
pub(super) fn take_direct_calls(bytecode: &EnginePrepared) -> Cow<'_, EnginePrepared> {
    let mut taken = Cow::Borrowed(bytecode);
    for (code, function) in bytecode.functions.iter().enumerate() {
        let calls: Vec<_> = (function.instructions.iter().enumerate())
            .filter_map(|(pc, instr)| Some((pc, direct(bytecode, pc, instr)?)))
            .collect();
        if calls.is_empty() {
            continue;
        }
        let function = &mut taken.to_mut().functions[code];
        for (pc, instrs) in calls {
            for (at, instr) in (pc..).zip(instrs) {
                function.instructions[at] = instr;
            }
        }
        compact_reachable(function);
    }
    taken
}

/// What replaces `instr` at `pc` and the fallback after it.
fn direct(bytecode: &EnginePrepared, pc: usize, instr: &Instr) -> Option<Vec<Instr>> {
    match instr {
        Instr::CallDirect(op) if holds(bytecode, op) && op.hit_pc > pc + 1 => Some(vec![
            Instr::Call {
                dst: op.dsts[0],
                code: op.code,
                args: op.args.clone(),
            },
            Instr::Jump { target: op.hit_pc },
        ]),
        Instr::TailCallDirect(op) if holds(bytecode, op) => Some(vec![Instr::TailCall {
            dst: op.dsts[0],
            code: op.code,
            args: op.args.clone(),
        }]),
        // the body is here already, and nothing but a debugger refuses it
        Instr::GuardInlined { callee: None, .. } => Some(vec![Instr::Jump { target: pc + 1 }]),
        _ => None,
    }
}

/// Whether the guards of `op` always hold. The interpreter also checks that no
/// guarded global is being computed, but making a closure calls nothing.
fn holds(bytecode: &EnginePrepared, op: &DirectCallOp) -> bool {
    op.dsts.len() == 1
        && op.guard_globals.iter().all(|&(global, init)| {
            match_static_global_closure(bytecode, global).is_some_and(|(code, _)| code == init)
        })
}
