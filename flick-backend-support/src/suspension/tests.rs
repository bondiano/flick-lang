//! Unit tests for `#2529` suspension analysis and `#2530` switchable closed
//! pure scalar tail-resume elimination (positive paths, recursion, and incremental parity).

use std::collections::BTreeMap;

use flick_ir::memory::{
    Block, CodeId, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Local,
    Name, Operation, Program, SuspensionClass, TargetMemoryProfile, TypedMemoryProgram, ValueRep,
    validate_typed_memory_program,
};
use flick_ir::{Arith, BinOp, Lit, Num, OpClass};

use super::{
    IncrementalCache, SuspensionConfig, TailResumeConfig, analyze, analyze_incremental,
    rewrite_tail_resumes,
};

pub(super) fn let_op(binding: Local, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

pub(super) fn fn_ret(params: Vec<Local>, instructions: Vec<Instruction>, ret: Local) -> Function {
    Function {
        params,
        body: Block {
            instructions,
            exit: Exit::Return(ret),
        },
    }
}

pub(super) fn mk_typed(
    functions: Vec<(CodeId, Function)>,
    globals: Vec<Global>,
) -> TypedMemoryProgram {
    let mut map = BTreeMap::new();
    for (id, f) in functions {
        map.insert(id, f);
    }
    let program = Program {
        functions: map,
        globals,
        ..Program::default()
    };
    let typed = TypedMemoryProgram::new(program, TargetMemoryProfile::target_64());
    validate_typed_memory_program(&typed).expect("test fixture Memory IR must be valid");
    typed
}

pub(super) fn handle_single_op(
    body: Local,
    effect: &str,
    op_name: &str,
    class: OpClass,
    function: Local,
    ret: Option<Local>,
    errors: Option<Local>,
) -> Operation {
    Operation::Handle {
        body,
        effects: vec![HandlerEffect {
            record: false,
            effect: effect.into(),
            operations: vec![HandlerOperation {
                name: op_name.into(),
                class,
                dicts: 0,
                arity: 1,
                function,
            }],
        }],
        ret,
        errors,
    }
}

/// Builds a canonical `#2530` `Handle` around a `Loop` calling `Probe.Policy.adjust`.
#[allow(clippy::too_many_lines)]
pub(super) fn build_probe_control_program(
    arm_inner: Function,
    via_wrapper: bool,
) -> TypedMemoryProgram {
    let init = fn_ret(
        vec![],
        vec![
            let_op(0, Operation::Literal(Lit::Int(10))),
            let_op(1, Operation::Literal(Lit::Int(0))),
            let_op(
                2,
                Operation::Call {
                    code: 1,
                    args: vec![0, 1],
                },
            ),
        ],
        2,
    );
    let score = fn_ret(
        vec![0, 1],
        vec![
            let_op(
                2,
                Operation::Closure {
                    code: 2,
                    captures: vec![0, 1],
                },
            ),
            let_op(
                3,
                Operation::Closure {
                    code: 4,
                    captures: vec![],
                },
            ),
            let_op(
                4,
                handle_single_op(2, "Probe.Policy", "adjust", OpClass::Control, 3, None, None),
            ),
        ],
        4,
    );
    let handle_body = fn_ret(
        vec![0, 1],
        vec![
            Instruction::Drop(1),
            let_op(
                2,
                Operation::Project {
                    object: 0,
                    field: 0,
                    rep: ValueRep::Cell,
                },
            ),
            let_op(
                3,
                Operation::Project {
                    object: 0,
                    field: 1,
                    rep: ValueRep::Cell,
                },
            ),
            Instruction::Drop(0),
            let_op(
                4,
                Operation::Loop {
                    id: "L0".into(),
                    code: 3,
                    args: vec![2, 3],
                },
            ),
        ],
        4,
    );
    let loop_step = if via_wrapper {
        fn_ret(
            vec![0, 1],
            vec![
                Instruction::Drop(0),
                let_op(
                    2,
                    Operation::Closure {
                        code: 6,
                        captures: vec![],
                    },
                ),
                let_op(
                    3,
                    Operation::Apply {
                        function: 2,
                        argument: 1,
                    },
                ),
                let_op(
                    4,
                    Operation::LoopExit {
                        id: "L0".into(),
                        value: Some(3),
                    },
                ),
            ],
            4,
        )
    } else {
        fn_ret(
            vec![0, 1],
            vec![
                Instruction::Drop(0),
                let_op(
                    2,
                    Operation::Perform {
                        effect: "Probe.Policy".into(),
                        op: "adjust".into(),
                        dicts: vec![],
                        args: vec![1],
                    },
                ),
                let_op(
                    3,
                    Operation::LoopExit {
                        id: "L0".into(),
                        value: Some(2),
                    },
                ),
            ],
            3,
        )
    };
    let arm_outer = fn_ret(
        vec![0, 1],
        vec![
            Instruction::Drop(0),
            let_op(
                2,
                Operation::Closure {
                    code: 5,
                    captures: vec![1],
                },
            ),
        ],
        2,
    );
    let mut fns = vec![
        (0, init),
        (1, score),
        (2, handle_body),
        (3, loop_step),
        (4, arm_outer),
        (5, arm_inner),
    ];
    if via_wrapper {
        fns.push((
            6,
            fn_ret(
                vec![0, 1],
                vec![
                    Instruction::Drop(0),
                    let_op(
                        2,
                        Operation::Perform {
                            effect: "Probe.Policy".into(),
                            op: "adjust".into(),
                            dicts: vec![],
                            args: vec![1],
                        },
                    ),
                ],
                2,
            ),
        ));
    }
    mk_typed(
        fns,
        vec![Global {
            name: Name::new("Probe", "main"),
            initializer: 0,
        }],
    )
}

pub(super) fn pure_probe_arm_inner() -> Function {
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
                let_op(3, Operation::Literal(Lit::Int(16384))),
                Instruction::Dup(2),
                let_op(
                    4,
                    Operation::Binary {
                        op: BinOp::Lt,
                        left: 2,
                        right: 3,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 4,
                then_: Box::new(Block {
                    instructions: vec![
                        let_op(5, Operation::Literal(Lit::Int(23))),
                        let_op(
                            6,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 2,
                                right: 5,
                            },
                        ),
                        let_op(
                            7,
                            Operation::Apply {
                                function: 1,
                                argument: 6,
                            },
                        ),
                    ],
                    exit: Exit::Return(7),
                }),
                else_: Box::new(Block {
                    instructions: vec![
                        let_op(8, Operation::Literal(Lit::Int(7))),
                        let_op(
                            9,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Sub, Num::Int),
                                left: 2,
                                right: 8,
                            },
                        ),
                        let_op(
                            10,
                            Operation::Apply {
                                function: 1,
                                argument: 9,
                            },
                        ),
                    ],
                    exit: Exit::Return(10),
                }),
            },
        },
    }
}

#[test]
fn pure_loop_stays_direct_and_mutual_recursion_propagates() {
    let mut typed = mk_typed(
        vec![
            (
                0,
                fn_ret(
                    vec![],
                    vec![
                        let_op(0, Operation::Literal(Lit::Int(5))),
                        let_op(
                            1,
                            Operation::Call {
                                code: 1,
                                args: vec![0],
                            },
                        ),
                        let_op(
                            2,
                            Operation::Call {
                                code: 2,
                                args: vec![1],
                            },
                        ),
                    ],
                    2,
                ),
            ),
            (
                1,
                fn_ret(
                    vec![0],
                    vec![
                        let_op(1, Operation::Literal(Lit::Int(1))),
                        let_op(
                            2,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 0,
                                right: 1,
                            },
                        ),
                    ],
                    2,
                ),
            ),
            (
                2,
                fn_ret(
                    vec![0],
                    vec![let_op(
                        1,
                        Operation::Call {
                            code: 3,
                            args: vec![0],
                        },
                    )],
                    1,
                ),
            ),
            (
                3,
                Function {
                    params: vec![0],
                    body: Block {
                        instructions: vec![let_op(1, Operation::Literal(Lit::Bool(true)))],
                        exit: Exit::Branch {
                            condition: 1,
                            then_: Box::new(Block {
                                instructions: vec![let_op(
                                    2,
                                    Operation::Call {
                                        code: 2,
                                        args: vec![0],
                                    },
                                )],
                                exit: Exit::Return(2),
                            }),
                            else_: Box::new(Block {
                                instructions: vec![let_op(3, Operation::Await(0))],
                                exit: Exit::Return(3),
                            }),
                        },
                    },
                },
            ),
        ],
        vec![Global {
            name: Name::new("Test", "main"),
            initializer: 0,
        }],
    );

    let report = analyze(&mut typed, &SuspensionConfig::default());
    validate_typed_memory_program(&typed).expect("annotated program validates");
    assert!(!report.summaries[&1].may_suspend);
    assert!(report.summaries[&2].may_suspend);
    assert!(report.summaries[&3].may_suspend);
    assert_eq!(report.decisions[&(0, 1)].class, SuspensionClass::Direct);
    assert_eq!(report.decisions[&(0, 2)].class, SuspensionClass::MaySuspend);
    assert_eq!(report.decisions[&(2, 0)].class, SuspensionClass::MaySuspend);
}

#[test]
fn closed_pure_scalar_tail_resume_rewrites_direct_and_wrapper_and_is_switchable() {
    for via_wrapper in [false, true] {
        let mut disabled = build_probe_control_program(pure_probe_arm_inner(), via_wrapper);
        let (rep_off, metrics_off) = rewrite_tail_resumes(
            &mut disabled,
            &TailResumeConfig {
                enabled: false,
                analysis: SuspensionConfig::default(),
            },
        );
        validate_typed_memory_program(&disabled).expect("disabled IR validates");
        assert_eq!(metrics_off.rewritten_performs, 0);
        assert_eq!(metrics_off.eliminated_handles, 0);
        assert_eq!(rep_off.tail_resume_candidates.len(), 1);
        let site_idx = rep_off.tail_resume_candidates[0].site_index;
        assert!(matches!(
            disabled.suspension_sites[&(3, site_idx)].class,
            SuspensionClass::ClosedTailResume { .. }
        ));

        let mut enabled = build_probe_control_program(pure_probe_arm_inner(), via_wrapper);
        let (rep_on, metrics_on) = rewrite_tail_resumes(&mut enabled, &TailResumeConfig::default());
        validate_typed_memory_program(&enabled).expect("rewritten IR validates");
        assert_eq!(metrics_on.rewritten_performs, 1);
        assert_eq!(metrics_on.synthesized_helpers, 1);
        assert_eq!(metrics_on.eliminated_handles, 1);
        for instr in &enabled.program.functions[&3].body.instructions {
            if let Instruction::Let { value, .. } = instr {
                assert!(!matches!(
                    value,
                    Operation::Perform { .. } | Operation::Closure { .. }
                ));
            }
        }
        assert!(!rep_on.summaries[&1].may_suspend);
        assert!(!rep_on.summaries[&3].may_suspend);
    }
}

fn make_toggle_chain(leaf_suspends: bool) -> TypedMemoryProgram {
    let leaf = if leaf_suspends {
        fn_ret(vec![0], vec![let_op(1, Operation::Await(0))], 1)
    } else {
        fn_ret(
            vec![0],
            vec![
                let_op(1, Operation::Literal(Lit::Int(1))),
                let_op(
                    2,
                    Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 0,
                        right: 1,
                    },
                ),
            ],
            2,
        )
    };
    mk_typed(
        vec![
            (
                0,
                fn_ret(
                    vec![],
                    vec![
                        let_op(0, Operation::Literal(Lit::Int(10))),
                        let_op(
                            1,
                            Operation::Call {
                                code: 1,
                                args: vec![0],
                            },
                        ),
                    ],
                    1,
                ),
            ),
            (
                1,
                fn_ret(
                    vec![0],
                    vec![let_op(
                        1,
                        Operation::Call {
                            code: 2,
                            args: vec![0],
                        },
                    )],
                    1,
                ),
            ),
            (2, leaf),
        ],
        vec![Global {
            name: Name::new("Inc", "main"),
            initializer: 0,
        }],
    )
}

#[test]
fn incremental_invalidation_matches_cold_when_transitive_callee_toggles() {
    let cfg = SuspensionConfig::default();
    let mut cache = IncrementalCache::default();

    let (mut p1_inc, mut p1_cold) = (make_toggle_chain(false), make_toggle_chain(false));
    let r1_inc = analyze_incremental(&mut p1_inc, &mut cache, &cfg);
    let r1_cold = analyze(&mut p1_cold, &cfg);
    assert_eq!(r1_inc.decisions, r1_cold.decisions);
    assert_eq!(p1_inc.suspension_sites, p1_cold.suspension_sites);
    assert_eq!(r1_inc.decisions[&(0, 1)].class, SuspensionClass::Direct);

    let (mut p2_inc, mut p2_cold) = (make_toggle_chain(true), make_toggle_chain(true));
    let r2_inc = analyze_incremental(&mut p2_inc, &mut cache, &cfg);
    let r2_cold = analyze(&mut p2_cold, &cfg);
    assert_eq!(r2_inc.decisions, r2_cold.decisions);
    assert_eq!(p2_inc.suspension_sites, p2_cold.suspension_sites);
    assert!(r2_inc.invalidated_codes.contains(&2));
    assert!(r2_inc.invalidated_codes.contains(&1));
    assert!(r2_inc.invalidated_codes.contains(&0));
    assert_eq!(r2_inc.decisions[&(0, 1)].class, SuspensionClass::MaySuspend);

    let (mut p3_inc, mut p3_cold) = (make_toggle_chain(false), make_toggle_chain(false));
    let r3_inc = analyze_incremental(&mut p3_inc, &mut cache, &cfg);
    let r3_cold = analyze(&mut p3_cold, &cfg);
    assert_eq!(r3_inc.decisions, r3_cold.decisions);
    assert_eq!(p3_inc.suspension_sites, p3_cold.suspension_sites);
    assert_eq!(r3_inc.decisions[&(0, 1)].class, SuspensionClass::Direct);
}

#[test]
fn diamond_call_graph_worklist_deduplicates_without_exponential_blowup() {
    // 24-level diamond DAG: each node calls the next node twice, reaching a
    // leaf with `Await`. Without worklist deduplication this queues O(2^24) pops.
    const DEPTH: u32 = 25;
    let mut fns = vec![(
        0,
        fn_ret(
            vec![],
            vec![
                let_op(0, Operation::Literal(Lit::Unit)),
                let_op(
                    1,
                    Operation::Call {
                        code: 1,
                        args: vec![0],
                    },
                ),
            ],
            1,
        ),
    )];
    for i in 1..DEPTH {
        let next = i + 1;
        fns.push((
            i,
            fn_ret(
                vec![0],
                vec![
                    Instruction::Dup(0),
                    let_op(
                        1,
                        Operation::Call {
                            code: next,
                            args: vec![0],
                        },
                    ),
                    Instruction::Drop(1),
                    let_op(
                        2,
                        Operation::Call {
                            code: next,
                            args: vec![0],
                        },
                    ),
                ],
                2,
            ),
        ));
    }
    fns.push((
        DEPTH,
        fn_ret(vec![0], vec![let_op(1, Operation::Await(0))], 1),
    ));
    let mut typed = mk_typed(
        fns,
        vec![Global {
            name: Name::new("Diamond", "main"),
            initializer: 0,
        }],
    );
    let report = analyze(&mut typed, &SuspensionConfig::default());
    assert!(report.summaries[&0].may_suspend);
    assert!(report.summaries[&DEPTH].may_suspend);
}
