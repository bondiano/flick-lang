//! Regressions for running in-language effect handlers and unboxed
//! `RegVal::StaticClosure` code pinning across live VM hot swaps (#990).

#[path = "hot_swap_support/mod.rs"]
mod support;

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Intrinsic, Name,
    Operation, Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_core::types::OpClass;

use flick_vm::reference::HostMode;
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
};
use support::{add_const_program, int_global_program};

fn fn_def(params: Vec<u32>, instructions: Vec<Instruction>, ret: u32) -> Function {
    Function {
        params,
        body: Block {
            instructions,
            exit: Exit::Return(ret),
        },
    }
}

fn let_op(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn add_int(left: u32, right: u32) -> Operation {
    Operation::Binary {
        op: BinOp::Arith(Arith::Add, Num::Int),
        left,
        right,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "inline IR setup for two-version running handler test"
)]
fn running_handle_render_program(v1_delta: i32) -> Program {
    let functions = BTreeMap::from([
        (
            0,
            fn_def(
                vec![],
                vec![let_op(
                    0,
                    Operation::Closure {
                        code: 1,
                        captures: vec![],
                    },
                )],
                0,
            ),
        ),
        (
            1,
            fn_def(
                vec![0, 1],
                vec![
                    Instruction::Drop(0),
                    let_op(2, Operation::Literal(Lit::Int(1))),
                    let_op(3, add_int(1, 2)),
                    let_op(4, Operation::Literal(Lit::Int(v1_delta - 1))),
                    let_op(5, add_int(3, 4)),
                ],
                5,
            ),
        ),
        (
            2,
            fn_def(
                vec![0, 1],
                vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    let_op(2, Operation::Literal(Lit::Int(10))),
                    let_op(
                        3,
                        Operation::Perform {
                            effect: "UiEff".to_owned(),
                            op: "draw".to_owned(),
                            dicts: vec![],
                            args: vec![2],
                        },
                    ),
                    let_op(4, Operation::Literal(Lit::Int(10))),
                    let_op(
                        5,
                        Operation::Perform {
                            effect: "UiEff".to_owned(),
                            op: "draw".to_owned(),
                            dicts: vec![],
                            args: vec![4],
                        },
                    ),
                    let_op(
                        6,
                        Operation::Construct {
                            tag: "$tuple".to_owned(),
                            fields: vec![3, 5],
                            rep: ValueRep::Cell,
                            layout: None,
                        },
                    ),
                ],
                6,
            ),
        ),
        (
            3,
            fn_def(
                vec![0, 1],
                vec![
                    Instruction::Drop(0),
                    let_op(2, Operation::Global(Name::new("Ui", "render"))),
                    let_op(
                        3,
                        Operation::Apply {
                            function: 2,
                            argument: 1,
                        },
                    ),
                ],
                3,
            ),
        ),
        (
            4,
            fn_def(
                vec![],
                vec![
                    let_op(
                        0,
                        Operation::Closure {
                            code: 2,
                            captures: vec![],
                        },
                    ),
                    let_op(
                        1,
                        Operation::Closure {
                            code: 3,
                            captures: vec![],
                        },
                    ),
                    let_op(
                        2,
                        Operation::Handle {
                            body: 0,
                            effects: vec![HandlerEffect {
                                record: false,
                                effect: "UiEff".to_owned(),
                                operations: vec![HandlerOperation {
                                    name: "draw".to_owned(),
                                    class: OpClass::Tail,
                                    dicts: 0,
                                    arity: 1,
                                    function: 1,
                                }],
                            }],
                            ret: None,
                            errors: None,
                        },
                    ),
                ],
                2,
            ),
        ),
    ]);
    Program {
        functions,
        globals: vec![
            Global {
                name: Name::new("Ui", "render"),
                initializer: 0,
            },
            Global {
                name: Name::new("App", "run_handler"),
                initializer: 4,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

fn run_active_handler_swap_scenario(tier: ExecutionTier) {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(tier);
    let prog = running_handle_render_program(5);
    assert_eq!(
        session.eval_declarations(&prog, "Ui", &[Name::new("Ui", "render")], None, None),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );
    let task = session
        .start_step_existing(&Name::new("App", "run_handler"), tier)
        .expect("start running handler");
    let pause_steps = match tier {
        ExecutionTier::Reference => 13,
        ExecutionTier::Engine | ExecutionTier::EngineNative => 11,
    };
    assert!(matches!(
        session
            .step_eval(task, pause_steps)
            .expect("pause in render"),
        StepEvalOutcome::Running { .. }
    ));

    let report = session
        .swap_definitions(SwapDefinitionsRequest::new(
            add_const_program("Ui", "render", 100),
            vec![SwapBinding {
                name: Name::new("Ui", "render"),
                new_scheme: None,
            }],
        ))
        .expect("swap render mid-handler");
    assert!(report.bytecode_verified);
    assert_eq!(
        session.finish_step_eval(task).expect("finish handler"),
        EvalOutcome::Value {
            rendered: "(15, 110)".to_owned(),
            stdout: String::new(),
        },
        "running handler failed two-version check on {tier:?}"
    );
    assert_eq!(session.shutdown(), Ok(()), "zero leaks on {tier:?}");
}

#[test]
fn running_in_language_handler_picks_up_swapped_render_while_suspended_frame_finishes_old() {
    run_active_handler_swap_scenario(ExecutionTier::Reference);
    run_active_handler_swap_scenario(ExecutionTier::Engine);
    run_active_handler_swap_scenario(ExecutionTier::EngineNative);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "inline IR setup for unboxed StaticClosure pinning regression"
)]
fn engine_pinned_static_closure_survives_hot_swap_and_escapes_to_heap() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);

    let base = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(
                    vec![],
                    vec![let_op(
                        0,
                        Operation::Closure {
                            code: 1,
                            captures: vec![],
                        },
                    )],
                    0,
                ),
            ),
            (
                1,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_op(2, Operation::Literal(Lit::Int(5))),
                        let_op(3, add_int(1, 2)),
                    ],
                    3,
                ),
            ),
            (
                2,
                fn_def(
                    vec![],
                    vec![
                        let_op(
                            0,
                            Operation::Closure {
                                code: 1,
                                captures: vec![],
                            },
                        ),
                        let_op(1, Operation::Literal(Lit::Int(1))),
                        let_op(2, Operation::Literal(Lit::Int(2))),
                        let_op(3, add_int(1, 2)),
                        Instruction::Drop(3),
                        let_op(
                            4,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefMake,
                                args: vec![0],
                            },
                        ),
                        let_op(
                            5,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefGet,
                                args: vec![4],
                            },
                        ),
                        let_op(6, Operation::Literal(Lit::Int(10))),
                        let_op(
                            7,
                            Operation::Apply {
                                function: 5,
                                argument: 6,
                            },
                        ),
                    ],
                    7,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("Ui", "f"),
                initializer: 0,
            },
            Global {
                name: Name::new("App", "hold"),
                initializer: 2,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let _ = session.eval_declarations(&base, "Ui", &[Name::new("Ui", "f")], None, None);

    let task = session
        .start_step_existing(&Name::new("App", "hold"), ExecutionTier::Engine)
        .expect("start App.hold");
    assert!(matches!(
        session
            .step_eval(task, 2)
            .expect("pause holding StaticClosure"),
        StepEvalOutcome::Running { .. }
    ));

    session
        .swap_definitions(SwapDefinitionsRequest::new(
            add_const_program("Ui", "f", 100),
            vec![SwapBinding {
                name: Name::new("Ui", "f"),
                new_scheme: None,
            }],
        ))
        .expect("swap Ui.f");
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            int_global_program("App", "hold", 999),
            vec![SwapBinding {
                name: Name::new("App", "hold"),
                new_scheme: None,
            }],
        ))
        .expect("swap App.hold");

    assert_eq!(
        session.finish_step_eval(task).expect("finish App.hold"),
        EvalOutcome::Value {
            rendered: "15".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
