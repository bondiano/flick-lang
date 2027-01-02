//! Algebraic effect (resume & abort), typed-error, and fuel-prefix unwinding
//! tests for `Intrinsic::ListCallback` across Reference and Engine VMs (#1844).

#![cfg(not(target_arch = "wasm32"))]

#[path = "list_ops_support/effects_unwind.rs"]
mod effects_unwind;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Intrinsic,
    ListCallbackIntrinsic, Name, Operation, Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_core::types::OpClass;
use flick_vm::engine;
use flick_vm::reference::{Heap, ProgramOutcome, execute_program_outcome};
use flick_vm::session::render_value;

fn let_op(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn curried_wrapper(inner_code: u32) -> Function {
    Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                let_op(
                    2,
                    Operation::Closure {
                        code: inner_code,
                        captures: vec![1],
                    },
                ),
            ],
            exit: Exit::Return(2),
        },
    }
}

fn tick_handle_op(body: u32, handler_op: u32) -> Operation {
    Operation::Handle {
        body,
        effects: vec![HandlerEffect {
            record: false,
            effect: "Test".into(),
            operations: vec![HandlerOperation {
                name: "tick".into(),
                class: OpClass::Control,
                dicts: 0,
                arity: 1,
                function: handler_op,
            }],
        }],
        ret: None,
        errors: None,
    }
}

fn insert_tick_handlers(program: &mut Program) {
    insert_resuming_handler(program);
    insert_aborting_handler(program);
}

fn insert_resuming_handler(program: &mut Program) {
    // Code 4/8: resuming handler `(_payload) -> (_k) -> k(payload)` (echoes payload!)
    program.functions.insert(
        4,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    let_op(
                        2,
                        Operation::Closure {
                            code: 8,
                            captures: vec![1],
                        },
                    ),
                ],
                exit: Exit::Return(2),
            },
        },
    );
    program.functions.insert(
        8,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    let_op(
                        2,
                        Operation::Project {
                            object: 0,
                            field: 0,
                            rep: ValueRep::Cell,
                        },
                    ),
                    Instruction::Drop(0),
                    let_op(
                        3,
                        Operation::Apply {
                            function: 1,
                            argument: 2,
                        },
                    ),
                ],
                exit: Exit::Return(3),
            },
        },
    );
}

fn insert_aborting_handler(program: &mut Program) {
    // Code 5/9: aborting when payload == 3 -> drops k, returns 300; else resumes payload
    program.functions.insert(
        5,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    let_op(
                        2,
                        Operation::Closure {
                            code: 9,
                            captures: vec![1],
                        },
                    ),
                ],
                exit: Exit::Return(2),
            },
        },
    );
    program.functions.insert(
        9,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    let_op(
                        2,
                        Operation::Project {
                            object: 0,
                            field: 0,
                            rep: ValueRep::Cell,
                        },
                    ),
                    Instruction::Drop(0),
                    Instruction::Dup(2),
                    let_op(3, Operation::Literal(Lit::Int(3))),
                    let_op(
                        4,
                        Operation::Binary {
                            op: BinOp::Eq,
                            left: 2,
                            right: 3,
                        },
                    ),
                ],
                exit: Exit::Branch {
                    condition: 4,
                    then_: Box::new(Block {
                        instructions: vec![
                            Instruction::Drop(1),
                            Instruction::Drop(2),
                            let_op(5, Operation::Literal(Lit::Int(300))),
                        ],
                        exit: Exit::Return(5),
                    }),
                    else_: Box::new(Block {
                        instructions: vec![let_op(
                            5,
                            Operation::Apply {
                                function: 1,
                                argument: 2,
                            },
                        )],
                        exit: Exit::Return(5),
                    }),
                },
            },
        },
    );
}

fn insert_tick_callback(program: &mut Program, op: ListCallbackIntrinsic) {
    if op.callback_arity() == 2 {
        // Code 1: ([a], b) -> let v = perform Test.tick(b) in a + v (for FoldRight, a is elem)
        let mut instrs = vec![
            let_op(
                2,
                Operation::Project {
                    object: 0,
                    field: 0,
                    rep: ValueRep::Cell,
                },
            ),
            Instruction::Drop(0),
        ];
        if op == ListCallbackIntrinsic::FoldRight {
            instrs.push(let_op(
                3,
                Operation::Perform {
                    effect: "Test".into(),
                    op: "tick".into(),
                    dicts: vec![],
                    args: vec![2],
                },
            ));
            instrs.push(let_op(
                4,
                Operation::Binary {
                    op: BinOp::Arith(Arith::Add, Num::Int),
                    left: 3,
                    right: 1,
                },
            ));
        } else {
            instrs.push(let_op(
                3,
                Operation::Perform {
                    effect: "Test".into(),
                    op: "tick".into(),
                    dicts: vec![],
                    args: vec![1],
                },
            ));
            instrs.push(let_op(
                4,
                Operation::Binary {
                    op: BinOp::Arith(Arith::Add, Num::Int),
                    left: 2,
                    right: 3,
                },
            ));
        }
        program.functions.insert(
            1,
            Function {
                params: vec![0, 1],
                body: Block {
                    instructions: instrs,
                    exit: Exit::Return(4),
                },
            },
        );
        program.functions.insert(2, curried_wrapper(1));
    } else {
        // Code 2: unary (_cap, x) -> perform Test.tick(x) >= 2
        program.functions.insert(
            2,
            Function {
                params: vec![0, 1],
                body: Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        let_op(
                            2,
                            Operation::Perform {
                                effect: "Test".into(),
                                op: "tick".into(),
                                dicts: vec![],
                                args: vec![1],
                            },
                        ),
                        let_op(3, Operation::Literal(Lit::Int(2))),
                        let_op(
                            4,
                            Operation::Binary {
                                op: BinOp::Ge,
                                left: 2,
                                right: 3,
                            },
                        ),
                    ],
                    exit: Exit::Return(4),
                },
            },
        );
    }
}

fn tick_effect_program(
    op: ListCallbackIntrinsic,
    ints: &[i32],
    seed: Option<i32>,
    abort: bool,
) -> (Program, Name) {
    let mut program = Program::default();
    insert_tick_handlers(&mut program);
    insert_tick_callback(&mut program, op);

    // Code 3: body(cap, _) -> ListCallback(op)
    let mut instrs = vec![
        Instruction::Drop(0),
        Instruction::Drop(1),
        let_op(
            2,
            Operation::Closure {
                code: 2,
                captures: vec![],
            },
        ),
    ];
    let mut fields = Vec::new();
    for (idx, &n) in ints.iter().enumerate() {
        let reg = 3 + u32::try_from(idx).expect("small");
        instrs.push(let_op(reg, Operation::Literal(Lit::Int(n))));
        fields.push(reg);
    }
    let list_reg = 3 + u32::try_from(ints.len()).expect("small");
    instrs.push(let_op(
        list_reg,
        Operation::Construct {
            tag: "$list".into(),
            fields,
            rep: ValueRep::Cell,
            layout: None,
        },
    ));
    let mut cb_args = vec![2];
    let mut next_reg = list_reg + 1;
    if let Some(s) = seed {
        let seed_reg = next_reg;
        next_reg += 1;
        instrs.push(let_op(seed_reg, Operation::Literal(Lit::Int(s))));
        cb_args.push(seed_reg);
    }
    cb_args.push(list_reg);
    let out_reg = next_reg;
    instrs.push(let_op(
        out_reg,
        Operation::Intrinsic {
            kind: Intrinsic::ListCallback(op),
            args: cb_args,
        },
    ));
    program.functions.insert(
        3,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: instrs,
                exit: Exit::Return(out_reg),
            },
        },
    );

    let handler_code = if abort { 5 } else { 4 };
    program.functions.insert(
        0,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    let_op(
                        0,
                        Operation::Closure {
                            code: 3,
                            captures: vec![],
                        },
                    ),
                    let_op(
                        1,
                        Operation::Closure {
                            code: handler_code,
                            captures: vec![],
                        },
                    ),
                    let_op(2, tick_handle_op(0, 1)),
                ],
                exit: Exit::Return(2),
            },
        },
    );
    let entry = Name::new("Test", "main");
    program.globals.push(Global {
        name: entry.clone(),
        initializer: 0,
    });
    (program, entry)
}

#[test]
fn callbacks_performing_resumable_effect_and_abort_match_with_zero_leaks() {
    let cases: &[(ListCallbackIntrinsic, Option<i32>, bool, &str)] = &[
        (ListCallbackIntrinsic::Filter, None, false, "[2, 3, 4]"),
        (ListCallbackIntrinsic::Find, None, false, "Some 2"),
        (ListCallbackIntrinsic::FindIndex, None, false, "Some 1"),
        (ListCallbackIntrinsic::Any, None, false, "true"),
        (ListCallbackIntrinsic::All, None, false, "false"),
        (
            ListCallbackIntrinsic::Partition,
            None,
            false,
            "([2, 3, 4], [1])",
        ),
        (
            ListCallbackIntrinsic::Map,
            None,
            false,
            "[false, true, true, true]",
        ),
        (
            ListCallbackIntrinsic::MapIndexed,
            None,
            false,
            "[1, 3, 5, 7]",
        ),
        (ListCallbackIntrinsic::Fold, Some(10), false, "20"),
        (ListCallbackIntrinsic::FoldRight, Some(10), false, "20"),
        // Abort (non-resumed continuation) unwinds state cleanly with zero leaks!
        (ListCallbackIntrinsic::Filter, None, true, "300"),
        (ListCallbackIntrinsic::Partition, None, true, "300"),
        (ListCallbackIntrinsic::Fold, Some(10), true, "300"),
        (ListCallbackIntrinsic::FoldRight, Some(10), true, "300"),
        (ListCallbackIntrinsic::Map, None, true, "300"),
        (ListCallbackIntrinsic::MapIndexed, None, true, "300"),
    ];

    for &(op, seed, abort, expected) in cases {
        let (program, entry) = tick_effect_program(op, &[1, 2, 3, 4], seed, abort);
        let mut h_ref = Heap::new();
        let rep_ref = execute_program_outcome(&mut h_ref, &program, &entry, Vec::new(), 1_000_000);
        let ProgramOutcome::Returned(val_ref) = &rep_ref.outcome else {
            panic!(
                "ref failed for {op:?} (abort={abort}): {:?}",
                rep_ref.outcome
            );
        };
        assert_eq!(render_value(&h_ref, val_ref).expect("render"), expected);
        rep_ref.outcome.release(&mut h_ref).expect("release");
        assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

        let mut h_eng = Heap::new();
        let rep_eng =
            engine::execute_program_outcome(&mut h_eng, &program, &entry, Vec::new(), 1_000_000)
                .expect("eng run");
        let ProgramOutcome::Returned(val_eng) = &rep_eng.outcome else {
            panic!(
                "eng failed for {op:?} (abort={abort}): {:?}",
                rep_eng.outcome
            );
        };
        assert_eq!(render_value(&h_eng, val_eng).expect("render"), expected);
        rep_eng.outcome.release(&mut h_eng).expect("release");
        assert_eq!(h_eng.finish().expect("eng zero leaks").live_objects, 0);
    }
}

#[test]
fn typed_error_and_fuel_prefixes_inside_list_callbacks_unwind_cleanly() {
    effects_unwind::run();
}
