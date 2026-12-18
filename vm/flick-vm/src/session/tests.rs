//! Unit tests for [`VmSession`]: persistent heap/globals, monotonic `CodeId`
//! remapping, external interruption with scope finalization, and background jobs.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use flick_core::ir::memory::{
    Block, CodeId, Exit, Function, Global, Instruction, Intrinsic, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};

use super::{EvalOutcome, VmSession};
use crate::reference::HostMode;

fn int_program(module: &str, name: &str, value: i32) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Int(value)),
                }],
                exit: Exit::Return(0),
            },
        },
    );
    Program {
        functions,
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

fn finalizer_fn(message: &str) -> Function {
    Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                Instruction::Drop(1),
                Instruction::Let {
                    binding: 2,
                    value: Operation::Literal(Lit::String(message.to_owned())),
                },
                Instruction::Let {
                    binding: 3,
                    value: Operation::Intrinsic {
                        kind: Intrinsic::PrintLine,
                        args: vec![2],
                    },
                },
            ],
            exit: Exit::Return(3),
        },
    }
}

fn spin_loop_fn() -> Function {
    Function {
        params: vec![],
        body: Block {
            instructions: vec![Instruction::Let {
                binding: 0,
                value: Operation::Literal(Lit::Unit),
            }],
            exit: Exit::Return(0),
        },
    }
}

fn looping_task_with_finalizer_program(module: &str, name: &str, message: &str) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Task {
                        code: 1,
                        captures: vec![],
                    },
                }],
                exit: Exit::Return(0),
            },
        },
    );
    functions.insert(
        1,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    Instruction::Let {
                        binding: 2,
                        value: Operation::Closure {
                            code: 2,
                            captures: vec![],
                        },
                    },
                    Instruction::Let {
                        binding: 3,
                        value: Operation::Intrinsic {
                            kind: Intrinsic::ScopeRun,
                            args: vec![2],
                        },
                    },
                ],
                exit: Exit::Return(3),
            },
        },
    );
    functions.insert(
        2,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    Instruction::Let {
                        binding: 2,
                        value: Operation::Task {
                            code: 3,
                            captures: vec![],
                        },
                    },
                    Instruction::Let {
                        binding: 3,
                        value: Operation::Intrinsic {
                            kind: Intrinsic::ScopeAddFinalizer,
                            args: vec![2],
                        },
                    },
                    Instruction::Drop(3),
                    Instruction::Let {
                        binding: 4,
                        value: Operation::Loop {
                            id: "spin".to_owned(),
                            code: 4,
                            args: vec![],
                        },
                    },
                ],
                exit: Exit::Return(4),
            },
        },
    );
    functions.insert(3, finalizer_fn(message));
    functions.insert(4, spin_loop_fn());
    Program {
        functions,
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

#[test]
fn persistent_globals_are_not_reevaluated_and_shutdown_is_leak_free() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let p1 = int_program("Repl.P1", "n", 41);
    let decl = session.eval_declarations(&p1, "Repl.P1", &[Name::new("Repl.P1", "n")], None, None);
    assert_eq!(
        decl,
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );

    // Second phrase references Repl.P1.n with its own CodeId 0 (remapped cleanly).
    let mut funcs = BTreeMap::new();
    funcs.insert(
        0 as CodeId,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    Instruction::Let {
                        binding: 0,
                        value: Operation::Global(Name::new("Repl.P1", "n")),
                    },
                    Instruction::Let {
                        binding: 1,
                        value: Operation::Literal(Lit::Int(1)),
                    },
                    Instruction::Let {
                        binding: 2,
                        value: Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 0,
                            right: 1,
                        },
                    },
                ],
                exit: Exit::Return(2),
            },
        },
    );
    let p2 = Program {
        functions: funcs,
        globals: vec![Global {
            name: Name::new("Repl.P2", "it"),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let out = session.eval_phrase(&p2, &Name::new("Repl.P2", "it"), None, false, None);
    assert_eq!(
        out,
        EvalOutcome::Value {
            rendered: "42".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn external_interrupt_runs_scope_finalizer_once_and_preserves_earlier_bindings() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let p1 = int_program("Repl.P1", "n", 41);
    let _ = session.eval_declarations(&p1, "Repl.P1", &[Name::new("Repl.P1", "n")], None, None);

    let loop_prog = looping_task_with_finalizer_program("Repl.P2", "it", "finalizer ran");
    let flag = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&flag);
    let waiter = thread::spawn(move || {
        thread::sleep(Duration::from_millis(30));
        trigger.store(true, Ordering::Release);
    });
    let interrupted = session.eval_phrase(
        &loop_prog,
        &Name::new("Repl.P2", "it"),
        None,
        true,
        Some(flag),
    );
    waiter.join().expect("trigger thread");
    assert_eq!(
        interrupted,
        EvalOutcome::Interrupted {
            stdout: "finalizer ran\n".to_owned(),
        }
    );

    // Earlier binding Repl.P1.n is still alive and usable after interruption.
    let p3 = int_program("Repl.P3", "it", 99);
    let after = session.eval_phrase(&p3, &Name::new("Repl.P3", "it"), None, false, None);
    assert_eq!(
        after,
        EvalOutcome::Value {
            rendered: "99".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
#[test]
fn background_job_lists_as_running_and_kill_runs_finalizer_without_leaks() {
    use std::sync::mpsc;

    use super::JobStatus;

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let bg_prog = looping_task_with_finalizer_program("Repl.P1", "__repl_bg", "bg cleaned");
    let (ready, yielded) = mpsc::channel();
    session.jobs.on_first_yield = Some(ready);
    let id = session
        .spawn_bg(
            &bg_prog,
            &Name::new("Repl.P1", "__repl_bg"),
            None,
            "spin".to_owned(),
        )
        .expect("spawn bg job");
    assert_eq!(id, 1);

    let jobs = session.list_jobs();
    assert_eq!(jobs.len(), 1);
    assert_eq!(jobs[0].id, 1);
    assert_eq!(jobs[0].status, JobStatus::Running);

    // Running is published before the worker starts. The first 512-instruction
    // slice reaches the spin loop after registering the scope finalizer.
    yielded
        .recv_timeout(Duration::from_secs(10))
        .expect("background job reached the spin loop");
    let killed = session.kill_job(1).expect("kill job 1");
    assert_eq!(killed.status, JobStatus::Killed);
    assert_eq!(killed.stdout, "bg cleaned\n");
    assert_eq!(killed.leak_error, None);
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn extract_value_truncates_huge_list_detects_ref_cycle_and_bounds_depth() {
    use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};

    use super::extract_value;
    use crate::reference::{Data, Heap, Value};

    let mut heap = Heap::new();
    let ctx = TypePrintContext::default();
    let limits = PrintLimits::default();

    // 10,000-element list extracts only `max_list_items` (100) and reports 9900 truncated.
    let elems: Vec<Value> = (0..10_000).map(Value::Int).collect();
    let big_list = heap.construct("$list", elems).expect("list");
    let view = extract_value(&heap, &big_list, None, &ctx, &limits).expect("extract big list");
    match view {
        PrintableValue::List { items, truncated } => {
            assert_eq!(items.len(), limits.max_list_items);
            assert_eq!(truncated, 10_000 - limits.max_list_items);
            assert_eq!(items[0], PrintableValue::Number("0".into()));
            assert_eq!(items[99], PrintableValue::Number("99".into()));
        }
        other => panic!("expected truncated list, got {other:?}"),
    }
    heap.drop_value(big_list).expect("drop big list");

    // Cyclic Ref: cell -> Some(cell) extracts as Ref(Some(Cycle)) without hanging.
    let cell_root = heap.allocate(Data::Cell {
        execution: 0,
        contents: None,
    });
    let cell_id = cell_root.object_id().expect("cell object id");
    let handle = Heap::cell_handle(cell_id, 0);
    let some_self = heap
        .construct("Prelude.Some", vec![Heap::cell_handle(cell_id, 0)])
        .expect("Some cell");
    let Data::Cell { contents, .. } = &mut heap.object_mut(cell_id).expect("cell").data else {
        panic!("expected cell data");
    };
    *contents = Some(some_self);

    let cycle_view = extract_value(&heap, &handle, None, &ctx, &limits).expect("extract cycle");
    assert_eq!(
        cycle_view,
        PrintableValue::Ref(Box::new(PrintableValue::Constructor {
            name: "Some".into(),
            fields: vec![PrintableValue::Cycle],
        }))
    );

    // Depth limit substitutes `…` cleanly.
    let shallow_limits = PrintLimits {
        max_depth: 2,
        ..PrintLimits::default()
    };
    let mut nested = Value::Int(1);
    for _ in 0..5 {
        nested = heap.construct("Prelude.Some", vec![nested]).expect("wrap");
    }
    let shallow =
        extract_value(&heap, &nested, None, &ctx, &shallow_limits).expect("extract shallow");
    assert_eq!(
        shallow,
        PrintableValue::Constructor {
            name: "Some".into(),
            fields: vec![PrintableValue::Constructor {
                name: "Some".into(),
                fields: vec![PrintableValue::Ellipsis],
            }],
        }
    );
    heap.drop_value(nested).expect("drop nested");

    // Detach cyclic cell before dropping heap to verify leak-free teardown.
    if let Data::Cell { contents, .. } = &mut heap.object_mut(cell_id).expect("cell").data
        && let Some(inner) = contents.take()
    {
        heap.drop_value(inner).expect("drop cycle contents");
    }
    heap.drop_value(cell_root).expect("drop cell root");
    heap.finish().expect("leak-free heap");
}

#[test]
fn array_evidence_follows_session_and_image_code_remaps() {
    use super::program::SessionProgram;
    use crate::image::{VmImage, build_static_image};
    use flick_core::build;
    use flick_core::opt::perceus;

    let entry = Name::new("Local.Array", "make");
    let source = perceus::lower_with_declarations(
        build::builtin_modules(),
        build::builtin_declarations().iter().map(AsRef::as_ref),
        &entry,
    )
    .expect("lower Local.Array.make");
    assert!(!source.op_evidence.is_empty());
    let mut session = SessionProgram::new();
    let remap = session.load_with_owners(&source, None);
    let modules = source
        .globals
        .iter()
        .map(|g| g.name.module.clone())
        .collect();
    let (slice, image_ids, _) = session.extract_slice(&modules, &BTreeSet::new());
    let image = build_static_image(slice, vec![], Some(entry), None).expect("cold image");
    let bytes = image.encode().expect("encode");
    let decoded = VmImage::decode(&bytes).expect("decode");
    let program = decoded.program();
    assert!(program.debug.is_empty());
    assert_eq!(program.op_evidence.len(), source.op_evidence.len());
    for (&(code, index), evidence) in &source.op_evidence {
        let live = remap[&code];
        assert_ne!(code, live);
        let site = (image_ids[&live], index);
        assert_eq!(program.op_evidence.get(&site), Some(evidence));
        assert_eq!(program.op_spans[&site], source.op_spans[&(code, index)]);
    }
}
