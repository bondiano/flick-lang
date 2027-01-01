//! Unit tests for [`ReplHost`]: preserved config across reset and atomic
//! image load, cooperative stepping and interruption, debugger stops and
//! stdout draining, measurement active-eval guards, and global remapping.

use std::collections::BTreeMap;
use std::sync::atomic::AtomicBool;

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, DebugFunction, DebugFunctionKind, Exit, Function, Global, Instruction, Intrinsic, Name,
    Operation, Program,
};
use flick_core::repl::debug_command::{BreakTarget, DebugCommand, Resume};
use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};

use super::{
    DebugCommandReply, MeasureRequest, ReplHost, ReplHostConfig, ReplHostStep, StartExpression,
    remap_program_globals, resolve_qualified_break_target,
};
use crate::reference::HostMode;
use crate::runtime::{Distribution, Runtime};
use crate::sandbox::{Capability, CapabilitySet, ResourceLimits, SandboxConfig};
use crate::session::{EvalOutcome, ExecutionTier};

fn int_global_program(module: &str, name: &str, value: i32) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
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
        ..Program::default()
    }
}

fn read_global_program(module: &str, entry_name: &str, target: Name) -> Program {
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Global(target),
                }],
                exit: Exit::Return(0),
            },
        },
    );
    Program {
        functions,
        globals: vec![Global {
            name: Name::new(module, entry_name),
            initializer: 0,
        }],
        ..Program::default()
    }
}

fn print_line_instrs(text: &str, text_reg: u32, res_reg: u32) -> [Instruction; 3] {
    [
        Instruction::Let {
            binding: text_reg,
            value: Operation::Literal(Lit::String(text.to_owned())),
        },
        Instruction::Let {
            binding: res_reg,
            value: Operation::Intrinsic {
                kind: Intrinsic::PrintLine,
                args: vec![text_reg],
            },
        },
        Instruction::Drop(res_reg),
    ]
}

fn printing_callee_program() -> Program {
    let mut functions = BTreeMap::new();
    let mut say_instrs = print_line_instrs("hi", 0, 1).to_vec();
    say_instrs.push(Instruction::Let {
        binding: 2,
        value: Operation::Literal(Lit::Int(7)),
    });
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: say_instrs,
                exit: Exit::Return(2),
            },
        },
    );
    let mut it_instrs = print_line_instrs("before", 0, 1).to_vec();
    it_instrs.push(Instruction::Let {
        binding: 2,
        value: Operation::Call {
            code: 0,
            args: Vec::new(),
        },
    });
    it_instrs.extend(print_line_instrs("after", 3, 4));
    functions.insert(
        1,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: it_instrs,
                exit: Exit::Return(2),
            },
        },
    );
    let mut program = Program {
        functions,
        globals: vec![
            Global {
                name: Name::new("Mod", "say"),
                initializer: 0,
            },
            Global {
                name: Name::new("Repl.P2", "it"),
                initializer: 1,
            },
        ],
        ..Program::default()
    };
    program.debug.functions.insert(
        0,
        DebugFunction {
            name: Name::new("Mod", "say"),
            kind: DebugFunctionKind::Entry,
            span: None,
            result: Some("Prelude.Int".to_owned()),
        },
    );
    program.debug.functions.insert(
        1,
        DebugFunction {
            name: Name::new("Repl.P2", "it"),
            kind: DebugFunctionKind::Entry,
            span: None,
            result: Some("Prelude.Int".to_owned()),
        },
    );
    program
}

#[test]
fn reset_and_load_repl_image_preserve_full_host_config() {
    let caps = CapabilitySet::pure()
        .allow(Capability::Clock)
        .allow(Capability::Random);
    let mut limits = ResourceLimits::unlimited();
    limits.fuel = Some(50_000);
    limits.heap_bytes = Some(1_048_576);
    limits.wall_time_ms = Some(250);
    limits.max_stack_depth = Some(256);
    let config = ReplHostConfig {
        host_mode: HostMode::Deterministic,
        sandbox: SandboxConfig::untrusted()
            .with_capabilities(caps)
            .with_limits(limits),
        program_args: vec!["--flag".to_owned(), "value".to_owned()],
        tier: ExecutionTier::Engine,
        force_region_guard_fail: true,
    };
    let mut host = ReplHost::with_config(config);

    let runtime = Runtime::select(Distribution::Client).unwrap_or_else(|_| Runtime::compiled());
    host.session_mut().set_runtime(runtime);

    // Commit one global and save a REPL image.
    let p1 = int_global_program("Repl.P1", "answer", 42);
    let decl = host.eval_declarations(
        &p1,
        "Repl.P1",
        &[Name::new("Repl.P1", "answer")],
        None,
        None,
    );
    assert!(matches!(decl, EvalOutcome::Declaration { .. }), "{decl:?}");
    let mut meta_cbor = Vec::new();
    ciborium::into_writer(&"meta-v1", &mut meta_cbor).expect("encode cbor");
    let saved = host
        .save_repl_image(Vec::new(), |_| Ok(Some(meta_cbor.clone())))
        .expect("save repl image");
    assert_eq!(host.last_save_summary().module_count, 1);

    // Reset preserves every configured option on the fresh VmSession.
    host.reset();
    assert_eq!(host.session().runtime(), runtime);
    assert_eq!(host.session().host_mode, HostMode::Deterministic);
    assert_eq!(host.session().tier(), ExecutionTier::Engine);
    assert_eq!(host.session().capabilities(), caps);
    assert_eq!(host.session().limits().fuel, Some(50_000));
    assert_eq!(host.session().limits().heap_bytes, Some(1_048_576));
    assert_eq!(host.session().limits().wall_time_ms, Some(250));
    assert_eq!(host.session().limits().max_stack_depth, Some(256));
    assert_eq!(host.session().program_args, vec!["--flag", "value"]);
    assert!(host.session().force_region_guard_fail());

    // Arm a breakpoint before loading an image so we verify it is dropped on load.
    let brk = host.debug_command(DebugCommand::Break(BreakTarget::Error), |_, t| {
        resolve_qualified_break_target(t)
    });
    assert!(matches!(brk, DebugCommandReply::Output(_)), "{brk:?}");

    // Atomic rollback: failing validate_meta leaves existing session and breakpoints intact.
    let err = host
        .load_repl_image_with(&saved.bytes, |_| Err::<(), String>("bad meta".to_owned()))
        .expect_err("meta failure must abort load");
    assert_eq!(err, "bad meta");
    assert!(host.debugging(), "breakpoint must survive failed load");

    // Successful load preserves every config option AND drops old breakpoints.
    let loaded = host.load_repl_image(&saved.bytes).expect("load repl image");
    assert_eq!(loaded.repl_meta.as_deref(), Some(meta_cbor.as_slice()));
    assert_eq!(loaded.dropped_breakpoints, 1);
    assert!(!host.debugging());
    assert_eq!(host.session().runtime(), runtime);
    assert_eq!(host.session().host_mode, HostMode::Deterministic);
    assert_eq!(host.session().tier(), ExecutionTier::Engine);
    assert_eq!(host.session().capabilities(), caps);
    assert_eq!(host.session().limits().fuel, Some(50_000));
    assert_eq!(host.session().program_args, vec!["--flag", "value"]);
    assert!(host.session().force_region_guard_fail());

    // Restored global is readable from the loaded session.
    let read_prog = read_global_program("Repl.P2", "it", Name::new("Repl.P1", "answer"));
    host.start_expression(StartExpression {
        program: &read_prog,
        entry: &Name::new("Repl.P2", "it"),
        show_entry: None,
        value_type: None,
        type_ctx: TypePrintContext::default(),
        limits: PrintLimits::default(),
        root: None,
        await_task: false,
    })
    .expect("start read");
    let step = host.step_phrase(10_000);
    assert_eq!(
        step,
        ReplHostStep::Value {
            value: PrintableValue::Number("42".to_owned()),
            stdout: String::new(),
        }
    );
    host.shutdown().expect("zero leaked slots");
}

#[test]
fn debug_stop_drains_incremental_stdout_and_blocks_measurement_while_active() {
    let mut host = ReplHost::new();
    let program = printing_callee_program();
    // Load the program first so `Mod.say` is known when setting the breakpoint.
    let init = host.eval_declarations(&program, "Mod", &[], None, None);
    assert!(matches!(init, EvalOutcome::Declaration { .. }), "{init:?}");

    let brk = host.debug_command(
        DebugCommand::Break(BreakTarget::Function("Mod.say".to_owned())),
        |_, t| resolve_qualified_break_target(t),
    );
    assert_eq!(
        brk,
        DebugCommandReply::Output("breakpoint 1 at Mod.say".to_owned())
    );
    assert!(host.debugging());

    // Step with no active phrase reports NoActivePhrase.
    assert_eq!(host.step_phrase(100), ReplHostStep::NoActivePhrase);

    host.start_expression(StartExpression {
        program: &program,
        entry: &Name::new("Repl.P2", "it"),
        show_entry: None,
        value_type: None,
        type_ctx: TypePrintContext::default(),
        limits: PrintLimits::default(),
        root: None,
        await_task: false,
    })
    .expect("start expression");

    let stop = host.run_active_until_stop(1_000, &AtomicBool::new(false));
    let ReplHostStep::Stopped(stop) = stop else {
        panic!("expected breakpoint stop, got {stop:?}");
    };
    assert_eq!(stop.stdout, "before\n");
    assert!(stop.report.contains("stopped at breakpoint 1 in Mod.say"));
    assert_eq!(host.debug_location(), Some("Mod.say"));
    assert!(host.is_paused());

    // Measurement is refused while an active phrase is suspended.
    let probe = int_global_program("Repl.P3", "it", 1);
    let err = host
        .measure_alloc(
            &MeasureRequest {
                program: &probe,
                entry: &Name::new("Repl.P3", "it"),
                value_type: None,
                type_ctx: &TypePrintContext::default(),
                limits: &PrintLimits::default(),
                root: None,
                await_task: false,
            },
            None,
        )
        .expect_err("measure while active must fail");
    assert!(err.contains("cannot measure"), "{err}");

    // Resume to completion: already-shown `"before\n"` is drained so only `"hi\nafter\n"` remains.
    let resumed = host.debug_command(DebugCommand::Resume(Resume::Continue), |_, t| {
        resolve_qualified_break_target(t)
    });
    assert_eq!(resumed, DebugCommandReply::Resume);

    let done = host.run_active_until_stop(1_000, &AtomicBool::new(false));
    assert_eq!(
        done,
        ReplHostStep::Value {
            value: PrintableValue::Number("7".to_owned()),
            stdout: "hi\nafter\n".to_owned(),
        }
    );
    assert!(!host.is_paused());
    assert_eq!(host.debug_location(), None);
    host.shutdown().expect("zero leaked slots");
}

#[test]
fn interrupt_flag_abandons_active_phrase_cleanly() {
    let mut host = ReplHost::new();
    let program = int_global_program("Repl.P1", "it", 99);
    host.start_expression(StartExpression {
        program: &program,
        entry: &Name::new("Repl.P1", "it"),
        show_entry: None,
        value_type: None,
        type_ctx: TypePrintContext::default(),
        limits: PrintLimits::default(),
        root: None,
        await_task: false,
    })
    .expect("start");
    let flag = AtomicBool::new(true);
    let outcome = host.run_active_until_stop(1_000, &flag);
    assert!(
        matches!(
            outcome,
            ReplHostStep::Outcome(EvalOutcome::Interrupted { .. })
        ),
        "{outcome:?}"
    );
    assert!(!host.has_active_eval());
    host.shutdown().expect("zero leaked slots");
}

#[test]
fn remap_program_globals_rewrites_globals_and_nested_branch_references() {
    let from = Name::new("Scratch", "x");
    let to = Name::new("Repl.P1", "x");
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Bool(true)),
                }],
                exit: Exit::Branch {
                    condition: 0,
                    then_: Box::new(Block {
                        instructions: vec![Instruction::Let {
                            binding: 1,
                            value: Operation::Global(from.clone()),
                        }],
                        exit: Exit::Return(1),
                    }),
                    else_: Box::new(Block {
                        instructions: vec![Instruction::Let {
                            binding: 2,
                            value: Operation::Global(from.clone()),
                        }],
                        exit: Exit::Return(2),
                    }),
                },
            },
        },
    );
    let mut program = Program {
        functions,
        globals: vec![Global {
            name: from.clone(),
            initializer: 0,
        }],
        ..Program::default()
    };

    let entry = DebugFunction {
        name: from.clone(),
        kind: DebugFunctionKind::Entry,
        span: None,
        result: None,
    };
    program.debug.functions.insert(0, entry);

    remap_program_globals(&mut program, &BTreeMap::from([(from, to.clone())]));
    assert_eq!(program.globals[0].name, to);
    assert_eq!(program.debug.functions[&0].name, to);
    let Exit::Branch { then_, else_, .. } = &program.functions[&0].body.exit else {
        panic!("expected branch");
    };
    assert!(matches!(
        &then_.instructions[0],
        Instruction::Let { value: Operation::Global(name), .. } if name == &to
    ));
    assert!(matches!(
        &else_.instructions[0],
        Instruction::Let { value: Operation::Global(name), .. } if name == &to
    ));
}
