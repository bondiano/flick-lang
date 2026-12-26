//! Shared memory-IR program builders for `warm_image_tiers` integration tests.

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, CodeId, Exit, Function, Global, HostPrimitive, Instruction, Intrinsic, Name, Operation,
    Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_core::types::{Elem, Row, Type};

pub fn let_(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

pub fn fn_body(params: Vec<u32>, instructions: Vec<Instruction>, ret: u32) -> Function {
    Function {
        params,
        body: Block {
            instructions,
            exit: Exit::Return(ret),
        },
    }
}

pub fn fn_lit(lit: Lit) -> Function {
    fn_body(vec![], vec![let_(0, Operation::Literal(lit))], 0)
}

pub fn fn_closure(code: CodeId) -> Function {
    fn_body(
        vec![],
        vec![let_(
            0,
            Operation::Closure {
                code,
                captures: vec![],
            },
        )],
        0,
    )
}

pub fn build_program(fns: Vec<(CodeId, Function)>, globals: Vec<(&str, &str, CodeId)>) -> Program {
    Program {
        functions: BTreeMap::from_iter(fns),
        globals: globals
            .into_iter()
            .map(|(m, n, initializer)| Global {
                name: Name::new(m, n),
                initializer,
            })
            .collect(),
        ..Program::default()
    }
}

pub fn int_ty() -> Type {
    Type::con("Prelude", "Int")
}

pub fn record_ty(fields: &[(&str, Type)]) -> Type {
    Type::Record(Row {
        entries: fields
            .iter()
            .map(|(label, ty)| (Elem::Named((*label).to_owned()), ty.clone()))
            .collect(),
        tail: None,
        ..Row::default()
    })
}

pub fn pure_fun(param: Type, result: Type) -> Type {
    Type::pure_fun(param, result)
}

pub fn ref_counter_program() -> Program {
    let bump_fn = fn_body(
        vec![],
        vec![
            let_(0, Operation::Global(Name::new("App", "counter"))),
            Instruction::Dup(0),
            let_(
                1,
                Operation::Intrinsic {
                    kind: Intrinsic::RefGet,
                    args: vec![0],
                },
            ),
            let_(2, Operation::Literal(Lit::Int(1))),
            let_(
                3,
                Operation::Binary {
                    op: BinOp::Arith(Arith::Add, Num::Int),
                    left: 1,
                    right: 2,
                },
            ),
            Instruction::Dup(3),
            let_(
                4,
                Operation::Intrinsic {
                    kind: Intrinsic::RefSet,
                    args: vec![0, 3],
                },
            ),
            Instruction::Drop(4),
        ],
        3,
    );
    let main_fn = fn_body(
        vec![],
        vec![
            let_(0, Operation::Global(Name::new("App", "counter"))),
            Instruction::Dup(0),
            let_(
                1,
                Operation::Intrinsic {
                    kind: Intrinsic::RefGet,
                    args: vec![0],
                },
            ),
            let_(2, Operation::Global(Name::new("App", "bonus"))),
            let_(
                3,
                Operation::Binary {
                    op: BinOp::Arith(Arith::Add, Num::Int),
                    left: 1,
                    right: 2,
                },
            ),
            Instruction::Dup(3),
            let_(
                4,
                Operation::Intrinsic {
                    kind: Intrinsic::RefSet,
                    args: vec![0, 3],
                },
            ),
            Instruction::Drop(4),
        ],
        3,
    );
    build_program(
        vec![
            (
                0,
                fn_body(
                    vec![],
                    vec![
                        let_(0, Operation::Literal(Lit::Int(0))),
                        let_(
                            1,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefMake,
                                args: vec![0],
                            },
                        ),
                    ],
                    1,
                ),
            ),
            (1, fn_lit(Lit::String("unused-warm-string".to_owned()))),
            (2, fn_lit(Lit::Int(10))),
            (3, bump_fn),
            (4, main_fn),
        ],
        vec![
            ("App", "counter", 0),
            ("App", "unused_box", 1),
            ("App", "bonus", 2),
            ("App", "bump", 3),
            ("App", "main", 4),
        ],
    )
}

pub fn migrated_record_base_program() -> Program {
    build_program(
        vec![
            (
                0,
                fn_body(
                    vec![],
                    vec![
                        let_(0, Operation::Literal(Lit::Int(7))),
                        let_(
                            1,
                            Operation::Record {
                                fields: vec![("visits".to_owned(), 0)],
                                rep: ValueRep::Cell,
                            },
                        ),
                        let_(
                            2,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefMake,
                                args: vec![1],
                            },
                        ),
                    ],
                    2,
                ),
            ),
            (1, fn_lit(Lit::Int(1))),
            (
                2,
                fn_body(
                    vec![],
                    vec![
                        let_(0, Operation::Global(Name::new("App", "state"))),
                        let_(
                            1,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefGet,
                                args: vec![0],
                            },
                        ),
                        let_(
                            2,
                            Operation::Field {
                                object: 1,
                                field: "visits".to_owned(),
                            },
                        ),
                        Instruction::Drop(1),
                        let_(3, Operation::Global(Name::new("App", "config"))),
                        let_(
                            4,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 2,
                                right: 3,
                            },
                        ),
                    ],
                    4,
                ),
            ),
        ],
        vec![
            ("App", "state", 0),
            ("App", "config", 1),
            ("App", "main", 2),
        ],
    )
}

pub fn migrate_state_record_program() -> Program {
    build_program(
        vec![
            (0, fn_closure(1)),
            (
                1,
                fn_body(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_(
                            2,
                            Operation::Field {
                                object: 1,
                                field: "visits".to_owned(),
                            },
                        ),
                        Instruction::Drop(1),
                        let_(3, Operation::Literal(Lit::Int(100))),
                        let_(
                            4,
                            Operation::Record {
                                fields: vec![("visits".to_owned(), 2), ("bonus".to_owned(), 3)],
                                rep: ValueRep::Cell,
                            },
                        ),
                    ],
                    4,
                ),
            ),
        ],
        vec![("Mig", "state_v2", 0)],
    )
}

pub fn migrate_config_program() -> Program {
    build_program(
        vec![
            (0, fn_closure(1)),
            (
                1,
                fn_body(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_(2, Operation::Literal(Lit::Int(41))),
                        let_(
                            3,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 1,
                                right: 2,
                            },
                        ),
                    ],
                    3,
                ),
            ),
        ],
        vec![("Mig", "config_v2", 0)],
    )
}

pub fn swapped_migrated_main_program() -> Program {
    build_program(
        vec![(
            0,
            fn_body(
                vec![],
                vec![
                    let_(0, Operation::Global(Name::new("App", "state"))),
                    let_(
                        1,
                        Operation::Intrinsic {
                            kind: Intrinsic::RefGet,
                            args: vec![0],
                        },
                    ),
                    let_(
                        2,
                        Operation::Field {
                            object: 1,
                            field: "visits".to_owned(),
                        },
                    ),
                    let_(
                        3,
                        Operation::Field {
                            object: 1,
                            field: "bonus".to_owned(),
                        },
                    ),
                    Instruction::Drop(1),
                    let_(
                        4,
                        Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 2,
                            right: 3,
                        },
                    ),
                    let_(5, Operation::Global(Name::new("App", "config"))),
                    let_(
                        6,
                        Operation::Binary {
                            op: BinOp::Arith(Arith::Add, Num::Int),
                            left: 4,
                            right: 5,
                        },
                    ),
                ],
                6,
            ),
        )],
        vec![("App", "main", 0)],
    )
}

/// `main` calls a closure that calls itself without an end.
pub fn endless_program() -> Program {
    let apply = Operation::Apply {
        function: 0,
        argument: 1,
    };
    let spin = Operation::Closure {
        code: 1,
        captures: vec![],
    };
    let main = vec![
        let_(0, spin),
        let_(1, Operation::Literal(Lit::Int(0))),
        let_(2, apply.clone()),
    ];
    build_program(
        vec![
            (0, fn_body(vec![], main, 2)),
            (1, fn_body(vec![0, 1], vec![let_(2, apply)], 2)),
        ],
        vec![("App", "main", 0)],
    )
}

pub fn closure_capture_program() -> Program {
    build_program(
        vec![
            (0, fn_closure(1)),
            (
                1,
                fn_body(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_(
                            2,
                            Operation::Closure {
                                code: 2,
                                captures: vec![1],
                            },
                        ),
                    ],
                    2,
                ),
            ),
            (
                2,
                fn_body(
                    vec![0, 1],
                    vec![
                        let_(
                            2,
                            Operation::Project {
                                object: 0,
                                field: 0,
                                rep: ValueRep::Cell,
                            },
                        ),
                        Instruction::Drop(0),
                        let_(
                            3,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 2,
                                right: 1,
                            },
                        ),
                    ],
                    3,
                ),
            ),
            (
                3,
                fn_body(
                    vec![],
                    vec![
                        let_(0, Operation::Global(Name::new("App", "make_adder"))),
                        let_(1, Operation::Literal(Lit::Int(30))),
                        let_(
                            2,
                            Operation::Apply {
                                function: 0,
                                argument: 1,
                            },
                        ),
                    ],
                    2,
                ),
            ),
            (
                4,
                fn_body(
                    vec![],
                    vec![
                        let_(0, Operation::Global(Name::new("App", "adder"))),
                        let_(1, Operation::Literal(Lit::Int(12))),
                        let_(
                            2,
                            Operation::Apply {
                                function: 0,
                                argument: 1,
                            },
                        ),
                    ],
                    2,
                ),
            ),
        ],
        vec![
            ("App", "make_adder", 0),
            ("App", "adder", 3),
            ("App", "main", 4),
        ],
    )
}

pub fn env_cap_program() -> Program {
    build_program(
        vec![(
            0,
            fn_body(
                vec![],
                vec![
                    let_(0, Operation::Literal(Lit::String("HOME".to_owned()))),
                    let_(
                        1,
                        Operation::Intrinsic {
                            kind: Intrinsic::Host(HostPrimitive::Env),
                            args: vec![0],
                        },
                    ),
                ],
                1,
            ),
        )],
        vec![("Cap", "main", 0)],
    )
}
