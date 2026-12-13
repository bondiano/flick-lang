//! Unit tests for atomic mixed-edit staging (swapped + added initializers)
//! on [`super::VmSession`].

use std::collections::BTreeMap;
use std::slice;

use flick_core::iface::Interface;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Intrinsic, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_core::types::Type;

use super::{
    AddedBinding, EvalOutcome, HotSwapError, SwapBinding, SwapDefinitionsRequest, VmSession,
};
use crate::reference::HostMode;

fn int_program(module: &str, name: &str, value: i32) -> Program {
    Program {
        functions: BTreeMap::from([(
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
        )]),
        globals: vec![Global {
            name: Name::new(module, name),
            initializer: 0,
        }],
        ..Default::default()
    }
}

fn read_global_program(phrase_mod: &str, global: Name) -> Program {
    Program {
        functions: BTreeMap::from([(
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![Instruction::Let {
                        binding: 0,
                        value: Operation::Global(global),
                    }],
                    exit: Exit::Return(0),
                },
            },
        )]),
        globals: vec![Global {
            name: Name::new(phrase_mod, "it"),
            initializer: 0,
        }],
        ..Default::default()
    }
}

fn failing_mixed_program(base_name: &Name, cell_name: &Name, boom_name: &Name) -> Program {
    Program {
        functions: BTreeMap::from([
            (
                0,
                Function {
                    params: vec![],
                    body: Block {
                        instructions: vec![Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::Int(99)),
                        }],
                        exit: Exit::Return(0),
                    },
                },
            ),
            (
                1,
                Function {
                    params: vec![],
                    body: Block {
                        instructions: vec![
                            Instruction::Let {
                                binding: 0,
                                value: Operation::Literal(Lit::Int(7)),
                            },
                            Instruction::Let {
                                binding: 1,
                                value: Operation::Intrinsic {
                                    kind: Intrinsic::RefMake,
                                    args: vec![0],
                                },
                            },
                        ],
                        exit: Exit::Return(1),
                    },
                },
            ),
            (
                2,
                Function {
                    params: vec![],
                    body: Block {
                        instructions: vec![
                            Instruction::Let {
                                binding: 0,
                                value: Operation::Literal(Lit::Int(1)),
                            },
                            Instruction::Let {
                                binding: 1,
                                value: Operation::Literal(Lit::Int(0)),
                            },
                            Instruction::Let {
                                binding: 2,
                                value: Operation::Intrinsic {
                                    kind: Intrinsic::IntUnsafeDiv,
                                    args: vec![0, 1],
                                },
                            },
                        ],
                        exit: Exit::Return(2),
                    },
                },
            ),
        ]),
        globals: vec![
            Global {
                name: base_name.clone(),
                initializer: 0,
            },
            Global {
                name: cell_name.clone(),
                initializer: 1,
            },
            Global {
                name: boom_name.clone(),
                initializer: 2,
            },
        ],
        ..Default::default()
    }
}

fn repaired_mixed_program(base_name: &Name, derived_name: &Name) -> Program {
    Program {
        functions: BTreeMap::from([
            (
                0,
                Function {
                    params: vec![],
                    body: Block {
                        instructions: vec![Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::Int(99)),
                        }],
                        exit: Exit::Return(0),
                    },
                },
            ),
            (
                1,
                Function {
                    params: vec![],
                    body: Block {
                        instructions: vec![
                            Instruction::Let {
                                binding: 0,
                                value: Operation::Global(base_name.clone()),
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
            ),
        ]),
        globals: vec![
            Global {
                name: base_name.clone(),
                initializer: 0,
            },
            Global {
                name: derived_name.clone(),
                initializer: 1,
            },
        ],
        ..Default::default()
    }
}

#[test]
fn mixed_swap_and_failing_added_initializer_rolls_back_atomically_without_leaks() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let int_ty = Type::con("Prelude", "Int");
    let base_name = Name::new("App.Calc", "base");
    let initial = int_program("App.Calc", "base", 10);
    assert!(matches!(
        session.eval_declarations(
            &initial,
            "App.Calc",
            slice::from_ref(&base_name),
            None,
            None
        ),
        EvalOutcome::Declaration { .. }
    ));

    let cell_name = Name::new("App.Calc", "cell");
    let boom_name = Name::new("App.Calc", "boom");
    let req = SwapDefinitionsRequest::new(
        failing_mixed_program(&base_name, &cell_name, &boom_name),
        vec![SwapBinding {
            name: base_name.clone(),
            new_scheme: Some(int_ty.clone()),
        }],
    )
    .with_added_bindings(vec![
        AddedBinding {
            name: cell_name.clone(),
            scheme: Some(int_ty.clone()),
        },
        AddedBinding {
            name: boom_name.clone(),
            scheme: Some(int_ty.clone()),
        },
    ])
    .with_interfaces(vec![Interface {
        module: "App.Calc".to_owned(),
        ..Default::default()
    }]);

    let err = session
        .swap_definitions(req)
        .expect_err("failing added initializer must abort transaction");
    assert!(
        matches!(err, HotSwapError::InitializationFailed { ref target, .. } if target == &boom_name),
        "expected InitializationFailed for App.Calc.boom, got {err:?}"
    );
    assert!(session.has_global(&base_name));
    assert!(!session.has_global(&cell_name));
    assert!(!session.has_global(&boom_name));
    assert!(session.binding_scheme(&cell_name).is_none());
    assert!(session.binding_scheme(&boom_name).is_none());
    assert!(!session.modules.contains_key("App.Calc"));

    let read_base = read_global_program("Repl.P1", base_name.clone());
    assert_eq!(
        session.eval_phrase(&read_base, &Name::new("Repl.P1", "it"), None, false, None),
        EvalOutcome::Value {
            rendered: "10".to_owned(),
            stdout: String::new(),
        }
    );

    let derived_name = Name::new("App.Calc", "derived");
    let ok_req = SwapDefinitionsRequest::new(
        repaired_mixed_program(&base_name, &derived_name),
        vec![SwapBinding {
            name: base_name,
            new_scheme: Some(int_ty.clone()),
        }],
    )
    .with_added_bindings(vec![AddedBinding {
        name: derived_name.clone(),
        scheme: Some(int_ty),
    }]);
    let report = session
        .swap_definitions(ok_req)
        .expect("repaired mixed swap must commit");
    assert_eq!(report.swapped_bindings, vec![Name::new("App.Calc", "base")]);
    assert_eq!(report.added_bindings, vec![derived_name.clone()]);

    let read_derived = read_global_program("Repl.P2", derived_name);
    assert_eq!(
        session.eval_phrase(
            &read_derived,
            &Name::new("Repl.P2", "it"),
            None,
            false,
            None
        ),
        EvalOutcome::Value {
            rendered: "100".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
