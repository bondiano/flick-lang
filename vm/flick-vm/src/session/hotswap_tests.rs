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

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
fn listener_program() -> Program {
    use flick_core::ir::memory::HostServiceIntrinsic;
    let mut lib = int_program("Lib", "close", 1);
    let body = &mut lib.functions.get_mut(&0).expect("initializer").body;
    body.instructions.push(Instruction::Let {
        binding: 1,
        value: Operation::Intrinsic {
            kind: Intrinsic::HostService(HostServiceIntrinsic::HttpClose),
            args: vec![0],
        },
    });
    body.exit = Exit::Return(1);
    lib
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
#[test]
fn client_rejects_linked_listener_on_both_tiers_and_swap_before_mutation() {
    use crate::runtime::{Distribution, Runtime};
    use crate::session::ExecutionTier;

    let mut session = VmSession::new();
    session.set_runtime(Runtime::select(Distribution::Client).expect("client"));
    let entry = Name::new("App", "answer");
    let helper = Name::new("Lib", "close");
    session.load_program(&listener_program());
    session.load_program(&int_program("App", "answer", 42));
    for tier in [ExecutionTier::Reference, ExecutionTier::Engine] {
        let phrase = Name::new("Repl.P1", "it");
        let denied = session.eval_phrase_on_tier(
            tier,
            &read_global_program("Repl.P1", helper.clone()),
            &phrase,
        );
        assert!(
            matches!(denied, EvalOutcome::Fault { ref message, ref stdout } if message.contains("client") && stdout.is_empty()),
            "{denied:?}"
        );
        assert!(!session.has_global(&phrase));
    }
    let mut swap = read_global_program("App", helper);
    swap.globals[0].name = entry.clone();
    let err = session
        .swap_definitions_ir(SwapDefinitionsRequest::new(
            swap,
            vec![SwapBinding {
                name: entry.clone(),
                new_scheme: None,
            }],
        ))
        .expect_err("must reject linked listener");
    assert!(err.to_string().contains("client"), "{err}");
    assert_eq!(
        session.eval_existing_on_tier(ExecutionTier::Reference, &entry),
        EvalOutcome::Value {
            rendered: "42".to_owned(),
            stdout: String::new()
        }
    );
    session.shutdown().expect("balanced");
}

#[test]
fn loaded_suite_reports_engine_preparation_error() {
    use crate::reference::Error;
    use crate::session::ExecutionTier;
    let mut session = VmSession::new();
    for tier in [ExecutionTier::Engine, ExecutionTier::EngineNative] {
        session.set_tier(tier);
        let err = session
            .run_loaded_test_suite(&Name::new("App", "tests"), 0, 100, &[])
            .expect_err("missing suite");
        assert!(
            matches!(err, Error::VerificationFailed(ref message) if message.contains("unknown entry App.tests")),
            "{err:?}"
        );
    }
}

#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
#[test]
fn loaded_suite_checks_net_on_linked_root_before_execution() {
    use crate::reference::Error;
    use crate::sandbox::{Capability, CapabilitySet};
    use crate::session::ExecutionTier;

    let mut session = VmSession::new();
    session.set_capabilities(CapabilitySet::all().deny(Capability::Net));
    let entry = Name::new("App", "tests");
    session.load_program(&listener_program());
    session.load_program(&int_program("App", "tests", 42));
    session.root_layer_name = Some(Name::new("Lib", "close"));
    for tier in [
        ExecutionTier::Reference,
        ExecutionTier::Engine,
        ExecutionTier::EngineNative,
    ] {
        session.set_tier(tier);
        assert!(matches!(
            session.run_loaded_test_suite(&entry, 0, 100, &[]),
            Err(Error::CapabilityDenied {
                capability: Capability::Net,
                ..
            })
        ));
    }
}
