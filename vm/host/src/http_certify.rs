//! Which HTTP callbacks a worker VM may run: every function reachable from
//! the callback's code, its captures and the globals it reads performs only
//! operations a worker can do on its own private heap. Shared mutable state
//! (`Ref`s, lazy values, arenas), host services, console and clock access,
//! fibers and effects served by the owner's context keep a callback on the
//! owner VM. New instructions stay off the workers until listed in
//! [`super::opcode_meta::INSTR_META`].

use std::mem;

use flick_core::ir::memory::{AsyncIntrinsic, HostServiceIntrinsic, Intrinsic};

use flick_vm_engine::opcode::{Instr, PoolNodeKind, PoolVal, Prepared};
use flick_vm_engine::opcode_meta::WorkerSafety;

/// The request-local service the router provides on whichever VM runs the
/// request.
const ROUTE_SERVICE: &str = "Http.Router.RouteContext";

/// Checks the functions reachable from `roots`, function indices of
/// `image`; the first operation a worker cannot run otherwise.
pub(super) fn certify(
    image: &Prepared,
    roots: impl IntoIterator<Item = usize>,
) -> Result<(), &'static str> {
    let mut seen = vec![false; image.functions.len()];
    let mut pending: Vec<usize> = roots.into_iter().collect();
    while let Some(code) = pending.pop() {
        if mem::replace(&mut seen[code], true) {
            continue;
        }
        for instruction in &image.functions[code].instructions {
            match instruction.meta().worker {
                WorkerSafety::Local => {}
                WorkerSafety::WalkTargets => {
                    instruction.for_each_code_ref(|target| pending.push(target));
                    // A worker initializes the globals it reads itself, so their
                    // initializers must be worker-safe too.
                    instruction.for_each_global_ref(|global| pending.push(image.globals[global]));
                    if let Instr::LoadPool { pool_id, .. } = instruction {
                        push_pool_codes(image, *pool_id, &mut pending);
                    }
                }
                WorkerSafety::Conditional => certify_conditional(image, instruction)?,
                WorkerSafety::Denied(reason) => return Err(reason),
            }
        }
    }
    Ok(())
}

fn push_val_code(v: &PoolVal, pending: &mut Vec<usize>, stack: &mut Vec<usize>) {
    match v {
        PoolVal::StaticClosure(code) => pending.push(*code),
        PoolVal::Node(child) => stack.push(*child),
        PoolVal::Immediate(_) | PoolVal::String(_) => {}
    }
}

fn push_pool_codes(image: &Prepared, root_id: usize, pending: &mut Vec<usize>) {
    let mut stack = vec![root_id];
    while let Some(id) = stack.pop() {
        let entry = &image.dict_pool[id];
        for &(g_idx, _) in &entry.guard_globals {
            pending.push(image.globals[g_idx]);
        }
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                pending.push(*code);
                for c in captures {
                    push_val_code(c, pending, &mut stack);
                }
            }
            PoolNodeKind::Dictionary { entries } => {
                for (_, _, v) in entries {
                    push_val_code(v, pending, &mut stack);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } => {
                for v in fields.iter().chain(dicts.iter()) {
                    push_val_code(v, pending, &mut stack);
                }
            }
            PoolNodeKind::Record { fields } => {
                for (_, v) in fields {
                    push_val_code(v, pending, &mut stack);
                }
            }
        }
    }
}

/// Payload-dependent exceptions for [`WorkerSafety::Conditional`] instructions;
/// all other payloads and any unaudited instruction default-deny.
fn certify_conditional(image: &Prepared, instruction: &Instr) -> Result<(), &'static str> {
    match instruction {
        Instr::Primitive {
            kind: Intrinsic::Queue(_),
            ..
        } => Err("a `Queue`"),
        Instr::Primitive { .. }
        | Instr::HostService {
            op: HostServiceIntrinsic::HttpRouteMatch,
            ..
        }
        | Instr::HostIntrinsic {
            kind: Intrinsic::Show,
            ..
        }
        | Instr::AsyncOp {
            op:
                AsyncIntrinsic::FailureInspect
                | AsyncIntrinsic::EffectCatchCause
                | AsyncIntrinsic::EffectOrDie
                | AsyncIntrinsic::EffectInterruptible
                | AsyncIntrinsic::EffectUninterruptibleMask
                | AsyncIntrinsic::EffectInterruptibleMask
                | AsyncIntrinsic::EffectEnsuring
                | AsyncIntrinsic::EffectOnExitPrimitive,
            ..
        } => Ok(()),
        Instr::Perform { op_id, .. }
        | Instr::PerformScalar { op_id, .. }
        | Instr::PerformUnitMemo { op_id, .. }
            if image.operations[*op_id].effect == ROUTE_SERVICE =>
        {
            Ok(())
        }
        Instr::HostService { .. } => Err("a host service"),
        Instr::HostIntrinsic { .. } => Err("console, clock, random or environment access"),
        Instr::AsyncOp { .. } => Err("an operation that waits on timers, fibers or deferreds"),
        Instr::Perform { .. } | Instr::PerformScalar { .. } | Instr::PerformUnitMemo { .. } => {
            Err("an effect operation of the owner's context")
        }
        _ => Err("an operation not audited for workers"),
    }
}

#[test]
fn graphics_window_and_input_never_run_on_http_workers() {
    use flick_core::ir::Lit;
    use flick_core::ir::memory::{
        Block, Exit, Function, Global, Instruction, Name, Operation, Program,
    };
    use flick_vm_engine::prepare;

    for host in [
        HostServiceIntrinsic::GraphicsOpen,
        HostServiceIntrinsic::WindowAcquire,
        HostServiceIntrinsic::InputPoll,
    ] {
        let entry = Name::new("Handler", "run");
        let mut program = Program::default();
        program.globals.push(Global {
            name: entry.clone(),
            initializer: 0,
        });
        program.functions.insert(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::Unit),
                        },
                        Instruction::Let {
                            binding: 1,
                            value: Operation::Intrinsic {
                                kind: Intrinsic::HostService(host),
                                args: vec![0],
                            },
                        },
                    ],
                    exit: Exit::Return(1),
                },
            },
        );
        let image = prepare(&program, &entry).expect("handler");
        assert_eq!(certify(&image, [image.entry]), Err("a host service"));
    }
}
