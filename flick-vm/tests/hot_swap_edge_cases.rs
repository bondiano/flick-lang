//! Edge-case regressions for live VM hot swap and typed state migrations (#990):
//! - mid-initialization hot swap on the Engine preserving the new global with zero leaks;
//! - two-version `Ref` state migration with a suspended Engine reader;
//! - direct value state cells (`is_ref: false`), duplicate-cell batch rejection,
//!   and transitive purity enforcement across session globals;
//! - multi-target atomic incompatibility refusal and duplicate target rejection.

#[path = "hot_swap_support/mod.rs"]
mod support;

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Intrinsic, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};

use flick_vm::reference::HostMode;
use flick_vm::session::{
    EvalOutcome, ExecutionTier, HotSwapError, MigrationBatchRequest, StateCellSpec, StateMigration,
    StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
};
use support::{
    add_const_program, bool_ty, int_global_program, int_ty, migrate_int_to_pair_program, pair_ty,
    pure_fun, unary_closure_program,
};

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

#[test]
fn mid_initialization_swap_on_engine_preserves_new_global_with_zero_leaks() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);

    let init = Program {
        functions: BTreeMap::from([(
            0,
            fn_def(
                vec![],
                vec![
                    let_op(0, Operation::Literal(Lit::Int(1))),
                    let_op(1, Operation::Literal(Lit::Int(2))),
                    let_op(2, add_int(0, 1)),
                    Instruction::Drop(2),
                    let_op(3, Operation::Literal(Lit::String("old-v1".to_owned()))),
                ],
                3,
            ),
        )]),
        globals: vec![Global {
            name: Name::new("App", "slow"),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    assert_eq!(
        session.eval_declarations(&init, "App", &[], None, None),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );

    let task = session
        .start_step_existing(&Name::new("App", "slow"), ExecutionTier::Engine)
        .expect("start App.slow");
    assert!(matches!(
        session
            .step_eval(task, 1)
            .expect("pause inside initializer"),
        StepEvalOutcome::Running { .. }
    ));

    let v2 = Program {
        functions: BTreeMap::from([(
            0,
            fn_def(
                vec![],
                vec![let_op(
                    0,
                    Operation::Literal(Lit::String("new-v2".to_owned())),
                )],
                0,
            ),
        )]),
        globals: vec![Global {
            name: Name::new("App", "slow"),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            v2,
            vec![SwapBinding {
                name: Name::new("App", "slow"),
                new_scheme: None,
            }],
        ))
        .expect("eager swap while old initializer is suspended");

    assert_eq!(
        session
            .finish_step_eval(task)
            .expect("finish old initializer"),
        EvalOutcome::Value {
            rendered: "\"old-v1\"".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(
        session.eval_existing_on_tier(ExecutionTier::Engine, &Name::new("App", "slow")),
        EvalOutcome::Value {
            rendered: "\"new-v2\"".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn two_version_ref_migration_preserves_suspended_engine_reader() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);

    let prog = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(
                    vec![],
                    vec![
                        let_op(0, Operation::Literal(Lit::Int(41))),
                        let_op(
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
            (
                1,
                fn_def(
                    vec![],
                    vec![
                        let_op(0, Operation::Global(Name::new("App", "counter"))),
                        let_op(1, Operation::Literal(Lit::Int(1))),
                        let_op(2, Operation::Literal(Lit::Int(2))),
                        let_op(3, add_int(1, 2)),
                        Instruction::Drop(3),
                        let_op(
                            4,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefGet,
                                args: vec![0],
                            },
                        ),
                    ],
                    4,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("App", "counter"),
                initializer: 0,
            },
            Global {
                name: Name::new("App", "old_reader"),
                initializer: 1,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let _ = session.eval_declarations(&prog, "App", &[Name::new("App", "counter")], None, None);
    session
        .declare_state_cell(StateCellSpec {
            name: Name::new("App", "counter"),
            ty: int_ty(),
            is_ref: true,
        })
        .expect("declare counter");

    let task = session
        .start_step_existing(&Name::new("App", "old_reader"), ExecutionTier::Engine)
        .expect("start Engine old_reader");
    assert!(matches!(
        session.step_eval(task, 2).expect("pause after loading Ref"),
        StepEvalOutcome::Running { .. }
    ));

    session
        .migrate_state_cells(&MigrationBatchRequest::with_fuel(
            vec![StateMigration {
                cell: Name::new("App", "counter"),
                old_ty: int_ty(),
                new_ty: pair_ty(int_ty(), bool_ty()),
                migrate_scheme: Some(pure_fun(int_ty(), pair_ty(int_ty(), bool_ty()))),
                migrate_entry: Name::new("Mig", "int_to_pair"),
                migrate_program: migrate_int_to_pair_program(),
            }],
            500,
        ))
        .expect("migrate counter Int -> (Int, Bool)");

    assert_eq!(
        session.read_state_cell(&Name::new("App", "counter")),
        Ok(EvalOutcome::Value {
            rendered: "(42, true)".to_owned(),
            stdout: String::new(),
        })
    );
    assert_eq!(
        session.finish_step_eval(task),
        Ok(EvalOutcome::Value {
            rendered: "41".to_owned(),
            stdout: String::new(),
        })
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
#[allow(clippy::too_many_lines)]
fn direct_value_state_cell_duplicate_batch_and_transitive_impure_migration_checks() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let base = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(vec![], vec![let_op(0, Operation::Literal(Lit::Int(41)))], 0),
            ),
            (
                1,
                fn_def(
                    vec![],
                    vec![
                        let_op(0, Operation::Literal(Lit::Int(0))),
                        let_op(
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
            (
                2,
                fn_def(
                    vec![],
                    vec![let_op(
                        0,
                        Operation::Closure {
                            code: 3,
                            captures: vec![],
                        },
                    )],
                    0,
                ),
            ),
            (
                3,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Dup(1),
                        let_op(2, Operation::Global(Name::new("App", "secret_ref"))),
                        let_op(
                            3,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefSet,
                                args: vec![2, 1],
                            },
                        ),
                        Instruction::Drop(3),
                    ],
                    1,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("App", "val_state"),
                initializer: 0,
            },
            Global {
                name: Name::new("App", "secret_ref"),
                initializer: 1,
            },
            Global {
                name: Name::new("App", "impure_helper"),
                initializer: 2,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let _ = session.eval_declarations(
        &base,
        "App",
        &[
            Name::new("App", "val_state"),
            Name::new("App", "secret_ref"),
            Name::new("App", "impure_helper"),
        ],
        None,
        None,
    );
    session
        .declare_state_cell(StateCellSpec {
            name: Name::new("App", "val_state"),
            ty: int_ty(),
            is_ref: false,
        })
        .expect("declare direct value state cell");

    let dup_err = session
        .migrate_state_cells(&MigrationBatchRequest::with_fuel(
            vec![
                StateMigration {
                    cell: Name::new("App", "val_state"),
                    old_ty: int_ty(),
                    new_ty: int_ty(),
                    migrate_scheme: Some(pure_fun(int_ty(), int_ty())),
                    migrate_entry: Name::new("Mig", "a"),
                    migrate_program: add_const_program("Mig", "a", 1),
                },
                StateMigration {
                    cell: Name::new("App", "val_state"),
                    old_ty: int_ty(),
                    new_ty: int_ty(),
                    migrate_scheme: Some(pure_fun(int_ty(), int_ty())),
                    migrate_entry: Name::new("Mig", "b"),
                    migrate_program: add_const_program("Mig", "b", 2),
                },
            ],
            500,
        ))
        .expect_err("duplicate cell in batch must be rejected");
    assert!(matches!(dup_err, HotSwapError::MigrationFailed { .. }));

    let impure_mig = unary_closure_program(
        "Mig",
        "sneaky",
        Block {
            instructions: vec![
                Instruction::Drop(0),
                let_op(2, Operation::Global(Name::new("App", "impure_helper"))),
                let_op(
                    3,
                    Operation::Apply {
                        function: 2,
                        argument: 1,
                    },
                ),
            ],
            exit: Exit::Return(3),
        },
    );
    let impure_err = session
        .migrate_state_cells(&MigrationBatchRequest::with_fuel(
            vec![StateMigration {
                cell: Name::new("App", "val_state"),
                old_ty: int_ty(),
                new_ty: int_ty(),
                migrate_scheme: Some(pure_fun(int_ty(), int_ty())),
                migrate_entry: Name::new("Mig", "sneaky"),
                migrate_program: impure_mig,
            }],
            500,
        ))
        .expect_err("transitively impure migration must be rejected");
    assert!(matches!(impure_err, HotSwapError::MigrationFailed { .. }));

    let report = session
        .migrate_state_cells(&MigrationBatchRequest::with_fuel(
            vec![StateMigration {
                cell: Name::new("App", "val_state"),
                old_ty: int_ty(),
                new_ty: pair_ty(int_ty(), bool_ty()),
                migrate_scheme: Some(pure_fun(int_ty(), pair_ty(int_ty(), bool_ty()))),
                migrate_entry: Name::new("Mig", "int_to_pair"),
                migrate_program: migrate_int_to_pair_program(),
            }],
            500,
        ))
        .expect("direct value migration commits");
    assert_eq!(report.migrated_cells.len(), 1);
    assert_eq!(report.migrated_cells[0].old_cell_id, None);
    assert_eq!(report.migrated_cells[0].new_cell_id, None);
    assert_eq!(
        session.read_state_cell(&Name::new("App", "val_state")),
        Ok(EvalOutcome::Value {
            rendered: "(42, true)".to_owned(),
            stdout: String::new(),
        })
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "inline IR setup for multi-target atomic refusal test"
)]
fn multi_target_atomic_refusal_and_duplicate_target_rejection() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    let base = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(vec![], vec![let_op(0, Operation::Literal(Lit::Int(1)))], 0),
            ),
            (
                1,
                fn_def(vec![], vec![let_op(0, Operation::Literal(Lit::Int(2)))], 0),
            ),
            (
                2,
                fn_def(
                    vec![],
                    vec![let_op(0, Operation::Global(Name::new("M", "b")))],
                    0,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("M", "a"),
                initializer: 0,
            },
            Global {
                name: Name::new("M", "b"),
                initializer: 1,
            },
            Global {
                name: Name::new("N", "dep"),
                initializer: 2,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let _ = session.eval_declarations(
        &base,
        "M",
        &[Name::new("M", "a"), Name::new("M", "b")],
        None,
        None,
    );
    session.register_binding_scheme(Name::new("M", "a"), int_ty());
    session.register_binding_scheme(Name::new("M", "b"), int_ty());

    let incoming = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(vec![], vec![let_op(0, Operation::Literal(Lit::Int(10)))], 0),
            ),
            (
                1,
                fn_def(
                    vec![],
                    vec![let_op(0, Operation::Literal(Lit::Bool(true)))],
                    0,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("M", "a"),
                initializer: 0,
            },
            Global {
                name: Name::new("M", "b"),
                initializer: 1,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };

    // Target 1 (`M.a`) is compatible, Target 2 (`M.b`: Int -> Bool) is incompatible:
    // ENTIRE swap must be refused atomically (`M.a` remains 1) and list `N.dep`.
    let err = session
        .swap_definitions(SwapDefinitionsRequest::new(
            incoming,
            vec![
                SwapBinding {
                    name: Name::new("M", "a"),
                    new_scheme: Some(int_ty()),
                },
                SwapBinding {
                    name: Name::new("M", "b"),
                    new_scheme: Some(bool_ty()),
                },
            ],
        ))
        .expect_err("second incompatible target must refuse entire batch");
    match err {
        HotSwapError::Incompatible {
            target, dependents, ..
        } => {
            assert_eq!(target, Name::new("M", "b"));
            assert_eq!(dependents, vec![Name::new("N", "dep")]);
        }
        other => panic!("expected Incompatible, got {other:?}"),
    }
    assert_eq!(
        session.eval_existing_on_tier(ExecutionTier::Reference, &Name::new("M", "a")),
        EvalOutcome::Value {
            rendered: "1".to_owned(),
            stdout: String::new(),
        }
    );

    // Duplicate target in a single swap request must be rejected cleanly.
    let dup_err = session
        .swap_definitions(SwapDefinitionsRequest::new(
            int_global_program("M", "a", 50),
            vec![
                SwapBinding {
                    name: Name::new("M", "a"),
                    new_scheme: Some(int_ty()),
                },
                SwapBinding {
                    name: Name::new("M", "a"),
                    new_scheme: Some(int_ty()),
                },
            ],
        ))
        .expect_err("duplicate swap target must be rejected");
    assert!(matches!(dup_err, HotSwapError::InvalidIr(_)));
    assert_eq!(session.shutdown(), Ok(()));
}
