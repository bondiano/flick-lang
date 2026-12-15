use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Intrinsic, ListCallbackIntrinsic, Name, Operation,
    Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine;
use flick_vm::reference::{Error, Heap, HostMode, ProgramOutcome, execute_program_outcome};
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

fn insert_callback_and_body(program: &mut Program) {
    // Code 1: ([acc], x) -> if x == 3 then Raise(99) else acc + x
    program.functions.insert(
        1,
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
                    Instruction::Dup(1),
                    let_op(3, Operation::Literal(Lit::Int(3))),
                    let_op(
                        4,
                        Operation::Binary {
                            op: BinOp::Eq,
                            left: 1,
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
                            let_op(5, Operation::Literal(Lit::Int(99))),
                            let_op(
                                6,
                                Operation::Intrinsic {
                                    kind: Intrinsic::Raise,
                                    args: vec![5],
                                },
                            ),
                        ],
                        exit: Exit::Return(6),
                    }),
                    else_: Box::new(Block {
                        instructions: vec![let_op(
                            5,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 2,
                                right: 1,
                            },
                        )],
                        exit: Exit::Return(5),
                    }),
                },
            },
        },
    );
    program.functions.insert(2, curried_wrapper(1));
    // Code 3: body(cap, _) -> fold (code 2) 10 [1, 2, 3, 4]
    program.functions.insert(
        3,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    Instruction::Drop(0),
                    Instruction::Drop(1),
                    let_op(
                        2,
                        Operation::Closure {
                            code: 2,
                            captures: vec![],
                        },
                    ),
                    let_op(3, Operation::Literal(Lit::Int(10))),
                    let_op(4, Operation::Literal(Lit::Int(1))),
                    let_op(5, Operation::Literal(Lit::Int(2))),
                    let_op(6, Operation::Literal(Lit::Int(3))),
                    let_op(7, Operation::Literal(Lit::Int(4))),
                    let_op(
                        8,
                        Operation::Construct {
                            tag: "$list".into(),
                            fields: vec![4, 5, 6, 7],
                            rep: ValueRep::Cell,
                            layout: None,
                        },
                    ),
                    let_op(
                        9,
                        Operation::Intrinsic {
                            kind: Intrinsic::ListCallback(ListCallbackIntrinsic::Fold),
                            args: vec![2, 3, 8],
                        },
                    ),
                ],
                exit: Exit::Return(9),
            },
        },
    );
}

fn insert_try_wrapper(program: &mut Program, entry: &Name) {
    // Code 4: Try recovery `(self=[err], _unit) -> err + 1000`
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
                    let_op(3, Operation::Literal(Lit::Int(1000))),
                    let_op(
                        4,
                        Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 2,
                            right: 3,
                        },
                    ),
                ],
                exit: Exit::Return(4),
            },
        },
    );
    // Code 5: Try selector `(_cap, err) -> Some(Closure(code 4, [err]))`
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
    // Code 0: main -> Try(body=3, selector=5)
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
    program.globals.push(Global {
        name: entry.clone(),
        initializer: 0,
    });
}

pub fn run() {
    let mut program = Program::default();
    let entry = Name::new("Test", "main");
    insert_callback_and_body(&mut program);
    insert_try_wrapper(&mut program, &entry);

    for prefix in [0u64, 5, 15, 30, 60, 1_000_000] {
        let mut h_ref = Heap::new();
        let rep_ref = execute_program_outcome(&mut h_ref, &program, &entry, Vec::new(), prefix);
        assert!(matches!(
            rep_ref.outcome,
            ProgramOutcome::Returned(_) | ProgramOutcome::Fault(Error::OutOfFuel)
        ));
        if prefix == 1_000_000 {
            let ProgramOutcome::Returned(v) = &rep_ref.outcome else {
                unreachable!()
            };
            assert_eq!(render_value(&h_ref, v).expect("render"), "1099");
        }
        rep_ref.outcome.release(&mut h_ref).expect("release");
        assert_eq!(h_ref.finish().expect("ref zero leaks").live_objects, 0);

        let prepared = engine::prepare(&program, &entry).expect("prepare");
        let mut h_eng = Heap::new();
        let rep_eng = engine::execute_prepared_outcome(
            &mut h_eng,
            &prepared,
            Vec::new(),
            prefix,
            HostMode::Deterministic,
        );
        assert!(matches!(
            rep_eng.outcome,
            ProgramOutcome::Returned(_) | ProgramOutcome::Fault(Error::OutOfFuel)
        ));
        if prefix == 1_000_000 {
            let ProgramOutcome::Returned(v) = &rep_eng.outcome else {
                unreachable!()
            };
            assert_eq!(render_value(&h_eng, v).expect("render"), "1099");
        }
        rep_eng.outcome.release(&mut h_eng).expect("release");
        assert_eq!(h_eng.finish().expect("eng zero leaks").live_objects, 0);
    }
}
