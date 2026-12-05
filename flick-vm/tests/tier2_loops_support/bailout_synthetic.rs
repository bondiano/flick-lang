//! Additional synthetic memory-IR loop builders for Tier-2 bailout edge cases.

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Intrinsic, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};

#[allow(clippy::too_many_lines)]
pub fn build_synthetic_non_int_param_program() -> (Program, Name) {
    let entry = Name::new("Synth", "non_int_param");
    let bind = |binding, value| Instruction::Let { binding, value };
    let int = |binding, value| bind(binding, Operation::Literal(Lit::Int(value)));
    let loop_id = "non_int_param_loop".to_owned();

    let helper = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Dup(0),
                bind(2, Operation::VarGet(0)),
                int(3, 0),
                bind(
                    4,
                    Operation::Binary {
                        op: BinOp::Gt,
                        left: 2,
                        right: 3,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 4,
                then_: Box::new(Block {
                    instructions: vec![
                        Instruction::Dup(0),
                        bind(5, Operation::VarGet(0)),
                        bind(
                            6,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Sub, Num::Int),
                                left: 5,
                                right: 1,
                            },
                        ),
                        bind(7, Operation::VarSet { var: 0, value: 6 }),
                        Instruction::Drop(7),
                        bind(8, Operation::Literal(Lit::Unit)),
                    ],
                    exit: Exit::Return(8),
                }),
                else_: Box::new(Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        bind(5, Operation::Literal(Lit::Unit)),
                        bind(
                            6,
                            Operation::LoopExit {
                                id: loop_id.clone(),
                                value: Some(5),
                            },
                        ),
                    ],
                    exit: Exit::Return(6),
                }),
            },
        },
    };

    let main_fn = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                int(0, 0),
                bind(1, Operation::VarMake(0)),
                bind(2, Operation::Literal(Lit::Bool(true))),
                Instruction::Dup(1),
                bind(
                    3,
                    Operation::Loop {
                        id: loop_id,
                        code: 1,
                        args: vec![1, 2],
                    },
                ),
                Instruction::Drop(3),
                bind(4, Operation::VarGet(1)),
            ],
            exit: Exit::Return(4),
        },
    };

    let program = Program {
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        functions: BTreeMap::from([(0, main_fn), (1, helper)]),
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    (program, entry)
}

#[allow(clippy::too_many_lines)]
pub fn build_synthetic_ref_non_int_cell_program(init_a: Lit, init_b: Lit) -> (Program, Name) {
    let entry = Name::new("Synth", "ref_non_int_cell");
    let bind = |binding, value| Instruction::Let { binding, value };
    let int = |binding, value| bind(binding, Operation::Literal(Lit::Int(value)));
    let loop_id = "ref_non_int_cell_loop".to_owned();

    let helper = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Dup(0),
                bind(
                    2,
                    Operation::Intrinsic {
                        kind: Intrinsic::RefGet,
                        args: vec![0],
                    },
                ),
                int(3, 0),
                bind(
                    4,
                    Operation::Binary {
                        op: BinOp::Gt,
                        left: 2,
                        right: 3,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 4,
                then_: Box::new(Block {
                    instructions: vec![
                        Instruction::Dup(0),
                        bind(
                            5,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefGet,
                                args: vec![0],
                            },
                        ),
                        int(6, 1),
                        bind(
                            7,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Sub, Num::Int),
                                left: 5,
                                right: 6,
                            },
                        ),
                        bind(
                            8,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefSet,
                                args: vec![0, 7],
                            },
                        ),
                        Instruction::Drop(8),
                        Instruction::Dup(1),
                        bind(
                            9,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefGet,
                                args: vec![1],
                            },
                        ),
                        int(10, 1),
                        bind(
                            11,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 9,
                                right: 10,
                            },
                        ),
                        bind(
                            12,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefSet,
                                args: vec![1, 11],
                            },
                        ),
                    ],
                    exit: Exit::Return(12),
                }),
                else_: Box::new(Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        bind(5, Operation::Literal(Lit::Unit)),
                        bind(
                            6,
                            Operation::LoopExit {
                                id: loop_id.clone(),
                                value: Some(5),
                            },
                        ),
                    ],
                    exit: Exit::Return(6),
                }),
            },
        },
    };

    let main_fn = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                bind(0, Operation::Literal(init_a)),
                bind(
                    1,
                    Operation::Intrinsic {
                        kind: Intrinsic::RefMake,
                        args: vec![0],
                    },
                ),
                bind(2, Operation::Literal(init_b)),
                bind(
                    3,
                    Operation::Intrinsic {
                        kind: Intrinsic::RefMake,
                        args: vec![2],
                    },
                ),
                Instruction::Dup(1),
                Instruction::Dup(3),
                bind(
                    4,
                    Operation::Loop {
                        id: loop_id,
                        code: 1,
                        args: vec![1, 3],
                    },
                ),
                Instruction::Drop(4),
                Instruction::Drop(1),
                bind(
                    5,
                    Operation::Intrinsic {
                        kind: Intrinsic::RefGet,
                        args: vec![3],
                    },
                ),
            ],
            exit: Exit::Return(5),
        },
    };

    let program = Program {
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        functions: BTreeMap::from([(0, main_fn), (1, helper)]),
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    (program, entry)
}

#[allow(clippy::too_many_lines)]
pub fn build_synthetic_invalid_cell_program() -> (Program, Name) {
    let entry = Name::new("Synth", "invalid_cell");
    let bind = |binding, value| Instruction::Let { binding, value };
    let int = |binding, value| bind(binding, Operation::Literal(Lit::Int(value)));
    let loop_id = "invalid_cell_loop".to_owned();

    let helper = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Dup(0),
                bind(2, Operation::VarGet(0)),
                int(3, 0),
                bind(
                    4,
                    Operation::Binary {
                        op: BinOp::Gt,
                        left: 2,
                        right: 3,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 4,
                then_: Box::new(Block {
                    instructions: vec![
                        Instruction::Dup(0),
                        bind(5, Operation::VarGet(0)),
                        int(6, 1),
                        bind(
                            7,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Sub, Num::Int),
                                left: 5,
                                right: 6,
                            },
                        ),
                        bind(8, Operation::VarSet { var: 0, value: 7 }),
                        Instruction::Drop(8),
                        Instruction::Dup(1),
                        bind(9, Operation::VarGet(1)),
                        int(10, 1),
                        bind(
                            11,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 9,
                                right: 10,
                            },
                        ),
                        bind(12, Operation::VarSet { var: 1, value: 11 }),
                        Instruction::Drop(12),
                        bind(13, Operation::Literal(Lit::Unit)),
                    ],
                    exit: Exit::Return(13),
                }),
                else_: Box::new(Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        bind(5, Operation::Literal(Lit::Unit)),
                        bind(
                            6,
                            Operation::LoopExit {
                                id: loop_id.clone(),
                                value: Some(5),
                            },
                        ),
                    ],
                    exit: Exit::Return(6),
                }),
            },
        },
    };

    let main_fn = Function {
        params: vec![],
        body: Block {
            instructions: vec![
                int(0, 0),
                bind(1, Operation::VarMake(0)),
                bind(2, Operation::Literal(Lit::String("not-a-cell".into()))),
                Instruction::Dup(1),
                bind(
                    3,
                    Operation::Loop {
                        id: loop_id,
                        code: 1,
                        args: vec![1, 2],
                    },
                ),
                Instruction::Drop(3),
                bind(4, Operation::VarGet(1)),
            ],
            exit: Exit::Return(4),
        },
    };

    let program = Program {
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        functions: BTreeMap::from([(0, main_fn), (1, helper)]),
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    (program, entry)
}
