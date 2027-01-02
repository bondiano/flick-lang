//! Algebraic effect (resume & abort) and typed-error unwinding tests inside
//! `Intrinsic::ListSortBy` comparators across Reference and Engine VMs (#1837).

#![cfg(not(target_arch = "wasm32"))]

use flick_core::ir::memory::{
    Block, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Intrinsic, Name,
    Operation, Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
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

fn sort_thunk(cmp_code: u32, ints: &[i32]) -> Function {
    let mut instructions = vec![
        Instruction::Drop(0),
        Instruction::Drop(1),
        let_op(
            2,
            Operation::Closure {
                code: cmp_code,
                captures: vec![],
            },
        ),
    ];
    let mut fields = Vec::with_capacity(ints.len());
    for (idx, &n) in ints.iter().enumerate() {
        let reg = 3 + u32::try_from(idx).expect("small literal index");
        instructions.push(let_op(reg, Operation::Literal(Lit::Int(n))));
        fields.push(reg);
    }
    let list_reg = 3 + u32::try_from(ints.len()).expect("small list index");
    let out_reg = list_reg + 1;
    instructions.push(let_op(
        list_reg,
        Operation::Construct {
            tag: "$list".into(),
            fields,
            rep: ValueRep::Cell,
            layout: None,
        },
    ));
    instructions.push(let_op(
        out_reg,
        Operation::Intrinsic {
            kind: Intrinsic::ListSortBy,
            args: vec![2, list_reg],
        },
    ));
    Function {
        params: vec![0, 1],
        body: Block {
            instructions,
            exit: Exit::Return(out_reg),
        },
    }
}

fn insert_tick_cmp_fn(program: &mut Program) {
    // Code 1: comparator inner closure (self=[a], b) = perform Test.tick(()); if a < b then LT else GT
    program.functions.insert(
        1,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    let_op(
                        7,
                        Operation::Project {
                            object: 0,
                            field: 0,
                            rep: ValueRep::Cell,
                        },
                    ),
                    Instruction::Drop(0),
                    let_op(2, Operation::Literal(Lit::Unit)),
                    let_op(
                        3,
                        Operation::Perform {
                            effect: "Test".into(),
                            op: "tick".into(),
                            dicts: vec![],
                            args: vec![2],
                        },
                    ),
                    Instruction::Drop(3),
                    let_op(
                        4,
                        Operation::Binary {
                            op: BinOp::Lt,
                            left: 7,
                            right: 1,
                        },
                    ),
                ],
                exit: Exit::Branch {
                    condition: 4,
                    then_: Box::new(Block {
                        instructions: vec![let_op(
                            5,
                            Operation::Construct {
                                tag: "Prelude.Ordering.LT".into(),
                                fields: vec![],
                                rep: ValueRep::Cell,
                                layout: None,
                            },
                        )],
                        exit: Exit::Return(5),
                    }),
                    else_: Box::new(Block {
                        instructions: vec![let_op(
                            6,
                            Operation::Construct {
                                tag: "Prelude.Ordering.GT".into(),
                                fields: vec![],
                                rep: ValueRep::Cell,
                                layout: None,
                            },
                        )],
                        exit: Exit::Return(6),
                    }),
                },
            },
        },
    );
    program.functions.insert(7, curried_wrapper(1));
    program.functions.insert(2, sort_thunk(7, &[3, 1, 2]));
}

fn insert_tick_effect_handlers(program: &mut Program) {
    insert_tick_cmp_fn(program);
    // Code 4/8: resuming handler `(_payload) -> (_k) -> k(())`
    program.functions.insert(
        4,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    let_op(
                        2,
                        Operation::Closure {
                            code: 8,
                            captures: vec![],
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
                    Instruction::Drop(0),
                    let_op(2, Operation::Literal(Lit::Unit)),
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
    // Code 5/9: aborting handler `(_payload) -> (_k) -> [99]`
    program.functions.insert(
        5,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    let_op(
                        2,
                        Operation::Closure {
                            code: 9,
                            captures: vec![],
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
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    let_op(2, Operation::Literal(Lit::Int(99))),
                    let_op(
                        3,
                        Operation::Construct {
                            tag: "$list".into(),
                            fields: vec![2],
                            rep: ValueRep::Cell,
                            layout: None,
                        },
                    ),
                ],
                exit: Exit::Return(3),
            },
        },
    );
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

fn run_tiers_and_check_zero_leaks(program: &Program, entry: &Name) -> String {
    let mut h_ref = Heap::new();
    let r_ref = execute_program_outcome(&mut h_ref, program, entry, Vec::new(), 1_000_000);
    let ProgramOutcome::Returned(v_ref) = &r_ref.outcome else {
        panic!("reference failed: {:?}", r_ref.outcome);
    };
    let s_ref = render_value(&h_ref, v_ref).expect("show ref");
    r_ref.outcome.release(&mut h_ref).expect("release ref");
    assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

    let mut h_eng = Heap::new();
    let r_eng = engine::execute_program_outcome(&mut h_eng, program, entry, Vec::new(), 1_000_000)
        .expect("engine execute");
    let ProgramOutcome::Returned(v_eng) = &r_eng.outcome else {
        panic!("engine failed: {:?}", r_eng.outcome);
    };
    let s_eng = render_value(&h_eng, v_eng).expect("show eng");
    r_eng.outcome.release(&mut h_eng).expect("release eng");
    assert_eq!(h_eng.finish().expect("eng zero leaks").live_objects, 0);
    assert_eq!(s_ref, s_eng);
    s_eng
}

#[test]
fn comparator_performing_resumable_effect_and_abort_matches_across_tiers() {
    let mut program = Program::default();
    insert_tick_effect_handlers(&mut program);

    // Code 0: main = (handled_resumed, handled_aborted)
    program.functions.insert(
        0,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    let_op(
                        0,
                        Operation::Closure {
                            code: 2,
                            captures: vec![],
                        },
                    ),
                    let_op(
                        10,
                        Operation::Closure {
                            code: 4,
                            captures: vec![],
                        },
                    ),
                    let_op(1, tick_handle_op(0, 10)),
                    let_op(
                        2,
                        Operation::Closure {
                            code: 2,
                            captures: vec![],
                        },
                    ),
                    let_op(
                        11,
                        Operation::Closure {
                            code: 5,
                            captures: vec![],
                        },
                    ),
                    let_op(3, tick_handle_op(2, 11)),
                    let_op(
                        4,
                        Operation::Construct {
                            tag: "$tuple".into(),
                            fields: vec![1, 3],
                            rep: ValueRep::Cell,
                            layout: None,
                        },
                    ),
                ],
                exit: Exit::Return(4),
            },
        },
    );

    let entry = Name::new("Test", "main");
    program.globals.push(Global {
        name: entry.clone(),
        initializer: 0,
    });
    assert_eq!(
        run_tiers_and_check_zero_leaks(&program, &entry),
        "([1, 2, 3], [99])"
    );
}

fn insert_try_recovery_fns(program: &mut Program) {
    // Code 4: recovery handler `(self=[err], _unit) -> err`
    program.functions.insert(
        4,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(1),
                    let_op(
                        2,
                        Operation::Project {
                            object: 0,
                            field: 0,
                            rep: ValueRep::Cell,
                        },
                    ),
                    Instruction::Drop(0),
                ],
                exit: Exit::Return(2),
            },
        },
    );
    // Code 5: recovery selector `(self, err) -> RecoveryResult(Some(Closure(4, [err])))`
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
                            code: 4,
                            captures: vec![1],
                        },
                    ),
                    let_op(3, Operation::RecoveryResult { selected: Some(2) }),
                ],
                exit: Exit::Return(3),
            },
        },
    );
    // Code 0: try(body, selector)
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
                            code: 5,
                            captures: vec![],
                        },
                    ),
                    let_op(
                        2,
                        Operation::Intrinsic {
                            kind: Intrinsic::Try,
                            args: vec![0, 1],
                        },
                    ),
                ],
                exit: Exit::Return(2),
            },
        },
    );
}

#[test]
fn typed_error_raised_inside_comparator_caught_by_try_with_zero_leaks() {
    let mut program = Program::default();
    // Code 1: (self=[a], b) -> raise Boom("boom")
    program.functions.insert(
        1,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    let_op(2, Operation::Literal(Lit::String("boom".into()))),
                    let_op(
                        3,
                        Operation::Construct {
                            tag: "Test.Err.Boom".into(),
                            fields: vec![2],
                            rep: ValueRep::Cell,
                            layout: None,
                        },
                    ),
                    let_op(
                        4,
                        Operation::Intrinsic {
                            kind: Intrinsic::Raise,
                            args: vec![3],
                        },
                    ),
                ],
                exit: Exit::Return(4),
            },
        },
    );
    program.functions.insert(2, curried_wrapper(1));
    program.functions.insert(3, sort_thunk(2, &[2, 1]));
    insert_try_recovery_fns(&mut program);

    let entry = Name::new("Test", "main");
    program.globals.push(Global {
        name: entry.clone(),
        initializer: 0,
    });
    let rendered = run_tiers_and_check_zero_leaks(&program, &entry);
    assert!(
        rendered.contains("boom"),
        "expected caught payload: {rendered}"
    );
}
