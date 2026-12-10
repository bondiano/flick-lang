//! Regressions for live VM hot-swap cache/pool invalidation (#990):
//! - swapping a dictionary global with a new helper global & extended dictionary
//!   field pool invalidates Engine caches and matches Reference;
//! - stale Engine cached `Prepared` detects new live heap closure `CodeId`s and
//!   re-prepares cleanly.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use flick_core::ir::memory::{
    Block, DictionaryEntry, Exit, Function, Global, Instruction, Intrinsic, Name, Operation,
    Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};

use flick_vm::reference::HostMode;
use flick_vm::session::{
    EvalOutcome, ExecutionTier, RegionInvalidator, SwapBinding, SwapDefinitionsRequest, VmSession,
};

struct RecordingInvalidator {
    calls: Arc<Mutex<Vec<Vec<Name>>>>,
}

impl RegionInvalidator for RecordingInvalidator {
    fn invalidate(&mut self, bindings: &[Name]) {
        self.calls
            .lock()
            .expect("invalidator log lock")
            .push(bindings.to_vec());
    }
}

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
#[allow(clippy::too_many_lines)]
fn swap_with_new_helper_global_and_dictionary_pool_invalidates_engine_and_matches_reference() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    let log = Arc::new(Mutex::new(Vec::new()));
    session.register_region_invalidator(Box::new(RecordingInvalidator {
        calls: Arc::clone(&log),
    }));

    let init_prog = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(vec![], vec![let_op(0, Operation::Literal(Lit::Int(10)))], 0),
            ),
            (
                1,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_op(2, Operation::Global(Name::new("Config", "factor"))),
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
                        let_op(
                            1,
                            Operation::Dictionary {
                                entries: vec![("calc".to_owned(), DictionaryEntry::Value(0))],
                            },
                        ),
                    ],
                    1,
                ),
            ),
            (
                3,
                fn_def(
                    vec![],
                    vec![let_op(
                        0,
                        Operation::Closure {
                            code: 4,
                            captures: vec![],
                        },
                    )],
                    0,
                ),
            ),
            (
                4,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_op(2, Operation::Global(Name::new("Dict", "ops"))),
                        let_op(
                            3,
                            Operation::Method {
                                dictionary: 2,
                                field: "calc".to_owned(),
                            },
                        ),
                        Instruction::Drop(2),
                        let_op(
                            4,
                            Operation::Apply {
                                function: 3,
                                argument: 1,
                            },
                        ),
                    ],
                    4,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("Config", "factor"),
                initializer: 0,
            },
            Global {
                name: Name::new("Dict", "ops"),
                initializer: 2,
            },
            Global {
                name: Name::new("App", "run_fn"),
                initializer: 3,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    assert_eq!(
        session.eval_declarations(
            &init_prog,
            "Config",
            &[
                Name::new("Config", "factor"),
                Name::new("Dict", "ops"),
                Name::new("App", "run_fn"),
            ],
            None,
            None,
        ),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );

    let call_probe = |mod_name: &str| Program {
        functions: BTreeMap::from([(
            0,
            fn_def(
                vec![],
                vec![
                    let_op(0, Operation::Global(Name::new("App", "run_fn"))),
                    let_op(1, Operation::Literal(Lit::Int(7))),
                    let_op(
                        2,
                        Operation::Apply {
                            function: 0,
                            argument: 1,
                        },
                    ),
                ],
                2,
            ),
        )]),
        globals: vec![Global {
            name: Name::new(mod_name, "it"),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };

    assert_eq!(
        session.eval_phrase_on_tier(
            ExecutionTier::Engine,
            &call_probe("P1"),
            &Name::new("P1", "it")
        ),
        EvalOutcome::Value {
            rendered: "17".to_owned(),
            stdout: String::new(),
        }
    );

    // Swap `Dict.ops` with a replacement that introduces BOTH a new helper global
    // `Dict.bonus` AND a new dictionary field `"extra"` in the dictionary pool.
    let repl_prog = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(
                    vec![],
                    vec![let_op(0, Operation::Literal(Lit::Int(200)))],
                    0,
                ),
            ),
            (
                1,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_op(2, Operation::Global(Name::new("Dict", "bonus"))),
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
                        let_op(
                            2,
                            Operation::Dictionary {
                                entries: vec![
                                    ("calc".to_owned(), DictionaryEntry::Value(0)),
                                    ("extra".to_owned(), DictionaryEntry::Value(1)),
                                ],
                            },
                        ),
                    ],
                    2,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("Dict", "bonus"),
                initializer: 0,
            },
            Global {
                name: Name::new("Dict", "ops"),
                initializer: 2,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };

    let report = session
        .swap_definitions(SwapDefinitionsRequest::new(
            repl_prog,
            vec![SwapBinding {
                name: Name::new("Dict", "ops"),
                new_scheme: None,
            }],
        ))
        .expect("swap Dict.ops with new helper global and dictionary field");
    assert!(report.bytecode_verified);
    assert!(
        report
            .invalidated_bindings
            .contains(&Name::new("Dict", "ops"))
    );
    assert!(
        report
            .invalidated_bindings
            .contains(&Name::new("App", "run_fn"))
    );
    assert_eq!(session.engine_cache_len(), 0);
    assert_eq!(log.lock().expect("log lock").len(), 1);

    let p2 = call_probe("P2");
    let t1 = session.eval_phrase_on_tier(ExecutionTier::Engine, &p2, &Name::new("P2", "it"));
    let t0 = session.eval_existing_on_tier(ExecutionTier::Reference, &Name::new("P2", "it"));
    assert_eq!(t1, t0);
    assert_eq!(
        t1,
        EvalOutcome::Value {
            rendered: "207".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "inline IR setup for Ref-stored closure cache regression"
)]
fn engine_cached_entry_reprepares_when_ref_receives_new_closure_code() {
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);

    let base = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::String("first-fail".to_owned()))),
                        let_op(
                            3,
                            Operation::Intrinsic {
                                kind: Intrinsic::Raise,
                                args: vec![2],
                            },
                        ),
                    ],
                    3,
                ),
            ),
            (
                1,
                fn_def(
                    vec![],
                    vec![
                        let_op(
                            0,
                            Operation::Closure {
                                code: 0,
                                captures: vec![],
                            },
                        ),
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
                    vec![
                        let_op(0, Operation::Global(Name::new("App", "slot"))),
                        let_op(
                            1,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefGet,
                                args: vec![0],
                            },
                        ),
                        let_op(2, Operation::Literal(Lit::Int(7))),
                        let_op(
                            3,
                            Operation::Apply {
                                function: 1,
                                argument: 2,
                            },
                        ),
                    ],
                    3,
                ),
            ),
        ]),
        globals: vec![
            Global {
                name: Name::new("App", "slot"),
                initializer: 1,
            },
            Global {
                name: Name::new("App", "invoke"),
                initializer: 2,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let _ = session.eval_declarations(&base, "App", &[Name::new("App", "slot")], None, None);

    assert_eq!(
        session.eval_existing_on_tier(ExecutionTier::Engine, &Name::new("App", "invoke")),
        EvalOutcome::TypedError {
            rendered: "\"first-fail\"".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.engine_cache_len(), 1);

    let set_prog = Program {
        functions: BTreeMap::from([
            (
                0,
                fn_def(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_op(2, Operation::Literal(Lit::Int(90))),
                        let_op(3, add_int(1, 2)),
                    ],
                    3,
                ),
            ),
            (
                1,
                fn_def(
                    vec![],
                    vec![
                        let_op(0, Operation::Global(Name::new("App", "slot"))),
                        let_op(
                            1,
                            Operation::Closure {
                                code: 0,
                                captures: vec![],
                            },
                        ),
                        let_op(
                            2,
                            Operation::Intrinsic {
                                kind: Intrinsic::RefSet,
                                args: vec![0, 1],
                            },
                        ),
                    ],
                    2,
                ),
            ),
        ]),
        globals: vec![Global {
            name: Name::new("Set", "go"),
            initializer: 1,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    assert_eq!(
        session.eval_phrase_on_tier(ExecutionTier::Reference, &set_prog, &Name::new("Set", "go")),
        EvalOutcome::Value {
            rendered: "()".to_owned(),
            stdout: String::new(),
        }
    );

    let t1 = session.eval_existing_on_tier(ExecutionTier::Engine, &Name::new("App", "invoke"));
    let t0 = session.eval_existing_on_tier(ExecutionTier::Reference, &Name::new("App", "invoke"));
    assert_eq!(t1, t0);
    assert_eq!(
        t1,
        EvalOutcome::Value {
            rendered: "97".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
