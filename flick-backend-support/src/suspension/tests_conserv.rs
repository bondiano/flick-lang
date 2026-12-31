//! Conservative rejection tests for `#2529` and `#2530`: missing resume,
//! work after resume, duplicated resume, effectful resume argument, forwarding,
//! cleanup scopes, unknown higher-order calls, host callbacks, shadowed
//! operations, multi-handler ambiguity, return/error clauses, and budgets.

use flick_ir::memory::{
    Global, HostPrimitive, Instruction, Intrinsic, Name, Operation, SuspensionClass, ValueRep,
    validate_typed_memory_program,
};
use flick_ir::{Arith, BinOp, Lit, Num, OpClass};

use super::tests::{
    build_probe_control_program, fn_ret, handle_single_op, let_op, mk_typed, pure_probe_arm_inner,
};
use super::{DecisionReason, SuspensionConfig, TailResumeConfig, analyze, rewrite_tail_resumes};

#[test]
fn missing_resume_and_work_after_resume_prevent_substitution() {
    let missing_resume = fn_ret(
        vec![0, 1],
        vec![
            Instruction::Drop(0),
            Instruction::Drop(1),
            let_op(2, Operation::Literal(Lit::Int(42))),
        ],
        2,
    );
    let mut p_miss = build_probe_control_program(missing_resume, false);
    let (r_miss, m_miss) = rewrite_tail_resumes(&mut p_miss, &TailResumeConfig::default());
    assert_eq!(m_miss.rewritten_performs, 0);
    assert_eq!(
        r_miss.decisions[&(3, 1)].reason,
        DecisionReason::ArmMissingResume
    );

    let work_after = fn_ret(
        vec![0, 1],
        vec![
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
            let_op(4, Operation::Literal(Lit::Int(1))),
            let_op(
                5,
                Operation::Binary {
                    op: BinOp::Arith(Arith::Add, Num::Int),
                    left: 3,
                    right: 4,
                },
            ),
        ],
        5,
    );
    let mut p_after = build_probe_control_program(work_after, false);
    let (r_after, m_after) = rewrite_tail_resumes(&mut p_after, &TailResumeConfig::default());
    assert_eq!(m_after.rewritten_performs, 0);
    assert_eq!(
        r_after.decisions[&(3, 1)].reason,
        DecisionReason::ArmWorkAfterResume
    );
}

#[test]
fn duplicated_resume_and_effectful_argument_prevent_substitution() {
    let dup_resume = fn_ret(
        vec![0, 1],
        vec![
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
            Instruction::Drop(1),
            let_op(
                3,
                Operation::Apply {
                    function: 1,
                    argument: 2,
                },
            ),
        ],
        3,
    );
    let mut p_dup = build_probe_control_program(dup_resume, false);
    let (r_dup, m_dup) = rewrite_tail_resumes(&mut p_dup, &TailResumeConfig::default());
    assert_eq!(m_dup.rewritten_performs, 0);
    assert_eq!(
        r_dup.decisions[&(3, 1)].reason,
        DecisionReason::ArmMultipleOrEscapingResume
    );

    let effectful_arg = fn_ret(
        vec![0, 1],
        vec![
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
                Operation::Perform {
                    effect: "Other".into(),
                    op: "log".into(),
                    dicts: vec![],
                    args: vec![2],
                },
            ),
            let_op(
                4,
                Operation::Apply {
                    function: 1,
                    argument: 3,
                },
            ),
        ],
        4,
    );
    let mut p_eff = build_probe_control_program(effectful_arg, false);
    let (r_eff, m_eff) = rewrite_tail_resumes(&mut p_eff, &TailResumeConfig::default());
    assert_eq!(m_eff.rewritten_performs, 0);
    assert_eq!(
        r_eff.decisions[&(3, 1)].reason,
        DecisionReason::ArmEffectfulOrNonScalar
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn forwarding_cleanup_unknown_ho_and_host_callback_stay_conservative() {
    let mut typed = mk_typed(
        vec![
            (
                0,
                fn_ret(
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
                            Operation::Closure {
                                code: 2,
                                captures: vec![],
                            },
                        ),
                        let_op(
                            2,
                            handle_single_op(0, "E", "handled", OpClass::Tail, 1, None, None),
                        ),
                    ],
                    2,
                ),
            ),
            (
                1,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::Int(1))),
                        let_op(
                            3,
                            Operation::Perform {
                                effect: "E".into(),
                                op: "forwarded".into(),
                                dicts: vec![],
                                args: vec![2],
                            },
                        ),
                        let_op(
                            4,
                            Operation::Intrinsic {
                                kind: Intrinsic::ScopeAddFinalizer,
                                args: vec![3],
                            },
                        ),
                        let_op(
                            5,
                            Operation::Perform {
                                effect: "E".into(),
                                op: "handled".into(),
                                dicts: vec![],
                                args: vec![4],
                            },
                        ),
                        let_op(6, Operation::Literal(Lit::Unit)),
                        let_op(
                            7,
                            Operation::Apply {
                                function: 5,
                                argument: 6,
                            },
                        ),
                        let_op(
                            8,
                            Operation::Intrinsic {
                                kind: Intrinsic::Host(HostPrimitive::CurrentTimeMillis),
                                args: vec![7],
                            },
                        ),
                    ],
                    8,
                ),
            ),
            (2, fn_ret(vec![0, 1], vec![Instruction::Drop(0)], 1)),
        ],
        vec![Global {
            name: Name::new("Conserv", "main"),
            initializer: 0,
        }],
    );

    let report = analyze(&mut typed, &SuspensionConfig::default());
    validate_typed_memory_program(&typed).expect("conservative annotations validate");
    assert_eq!(
        report.decisions[&(1, 3)].reason,
        DecisionReason::ForwardedOperation {
            effect: "E".into(),
            op: "forwarded".into(),
        }
    );
    assert_eq!(
        report.decisions[&(1, 5)].reason,
        DecisionReason::CleanupBoundaryPresent
    );
    assert_eq!(report.decisions[&(1, 7)].class, SuspensionClass::Unknown);
    assert_eq!(
        report.decisions[&(1, 7)].reason,
        DecisionReason::UnknownHigherOrderApply
    );
    assert_eq!(report.decisions[&(1, 8)].class, SuspensionClass::Unknown);
    assert_eq!(
        report.decisions[&(1, 8)].reason,
        DecisionReason::UnknownHostCallback
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn shadowed_operation_prevents_outer_substitution() {
    let mut shadowed = mk_typed(
        vec![
            (
                0,
                fn_ret(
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
                            Operation::Closure {
                                code: 2,
                                captures: vec![],
                            },
                        ),
                        let_op(
                            2,
                            handle_single_op(0, "E", "op", OpClass::Tail, 1, None, None),
                        ),
                    ],
                    2,
                ),
            ),
            (
                1,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(
                            2,
                            Operation::Closure {
                                code: 3,
                                captures: vec![],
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
                            handle_single_op(2, "E", "op", OpClass::Control, 3, None, None),
                        ),
                    ],
                    4,
                ),
            ),
            (2, fn_ret(vec![0, 1], vec![Instruction::Drop(0)], 1)),
            (
                3,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::Int(7))),
                        let_op(
                            3,
                            Operation::Perform {
                                effect: "E".into(),
                                op: "op".into(),
                                dicts: vec![],
                                args: vec![2],
                            },
                        ),
                    ],
                    3,
                ),
            ),
            (
                4,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::Int(0))),
                    ],
                    2,
                ),
            ),
        ],
        vec![Global {
            name: Name::new("Shadow", "main"),
            initializer: 0,
        }],
    );

    let (rep, metrics) = rewrite_tail_resumes(&mut shadowed, &TailResumeConfig::default());
    validate_typed_memory_program(&shadowed).expect("shadowed IR validates");
    assert_eq!(metrics.rewritten_performs, 0);
    assert_eq!(
        rep.decisions[&(3, 3)].reason,
        DecisionReason::ShadowedOperation {
            effect: "E".into(),
            op: "op".into(),
        }
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn multi_handler_ambiguity_and_specialization_budget_limit_stay_conservative() {
    let mut multi = mk_typed(
        vec![
            (
                0,
                fn_ret(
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
                            Operation::Closure {
                                code: 3,
                                captures: vec![],
                            },
                        ),
                        let_op(
                            2,
                            handle_single_op(0, "E", "op", OpClass::Tail, 1, None, None),
                        ),
                        Instruction::Drop(2),
                        let_op(
                            3,
                            Operation::Closure {
                                code: 2,
                                captures: vec![],
                            },
                        ),
                        let_op(
                            4,
                            Operation::Closure {
                                code: 4,
                                captures: vec![],
                            },
                        ),
                        let_op(
                            5,
                            handle_single_op(3, "E", "op", OpClass::Tail, 4, None, None),
                        ),
                    ],
                    5,
                ),
            ),
            (
                1,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::Int(1))),
                        let_op(
                            3,
                            Operation::Call {
                                code: 5,
                                args: vec![2],
                            },
                        ),
                    ],
                    3,
                ),
            ),
            (
                2,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        let_op(2, Operation::Literal(Lit::Int(2))),
                        let_op(
                            3,
                            Operation::Call {
                                code: 5,
                                args: vec![2],
                            },
                        ),
                    ],
                    3,
                ),
            ),
            (3, fn_ret(vec![0, 1], vec![Instruction::Drop(0)], 1)),
            (
                4,
                fn_ret(
                    vec![0, 1],
                    vec![
                        Instruction::Drop(0),
                        let_op(2, Operation::Literal(Lit::Int(1))),
                        let_op(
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
            (
                5,
                fn_ret(
                    vec![0],
                    vec![let_op(
                        1,
                        Operation::Perform {
                            effect: "E".into(),
                            op: "op".into(),
                            dicts: vec![],
                            args: vec![0],
                        },
                    )],
                    1,
                ),
            ),
        ],
        vec![Global {
            name: Name::new("Multi", "main"),
            initializer: 0,
        }],
    );

    let (rep, metrics) = rewrite_tail_resumes(&mut multi, &TailResumeConfig::default());
    validate_typed_memory_program(&multi).expect("multi-handler IR validates");
    assert_eq!(metrics.rewritten_performs, 0);
    assert_eq!(
        rep.decisions[&(5, 0)].reason,
        DecisionReason::AmbiguousOrMissingHandler {
            effect: "E".into(),
            op: "op".into(),
        }
    );

    // Budget limit `max_specialization_sites = 0` keeps everything conservative.
    let mut capped = build_probe_control_program(pure_probe_arm_inner(), false);
    let (_, cap_metrics) = rewrite_tail_resumes(
        &mut capped,
        &TailResumeConfig {
            enabled: true,
            analysis: SuspensionConfig {
                max_specialization_sites: 0,
                ..SuspensionConfig::default()
            },
        },
    );
    assert_eq!(cap_metrics.rewritten_performs, 0);
}

/// The `return` clause of a handler runs outside it, in the function that
/// installs it.
#[test]
fn a_clause_that_performs_suspends_the_function_of_its_handler() {
    let closure = |binding, code| {
        let captures = vec![];
        let_op(binding, Operation::Closure { code, captures })
    };
    let handler = handle_single_op(1, "Port", "pick", OpClass::Control, 2, Some(3), None);
    let outer = fn_ret(
        vec![0],
        vec![
            Instruction::Drop(0),
            closure(1, 2),
            closure(2, 3),
            closure(3, 4),
            let_op(4, handler),
        ],
        4,
    );
    let last = |params: Vec<u32>| fn_ret(params, vec![Instruction::Drop(0)], 1);
    let asks = Operation::Perform {
        effect: "Ask".into(),
        op: "ask".into(),
        dicts: vec![],
        args: vec![1],
    };
    let clause = fn_ret(vec![0, 1], vec![Instruction::Drop(0), let_op(2, asks)], 2);
    let functions = vec![
        (1, outer),
        (2, last(vec![0, 1])),
        (3, last(vec![0, 1])),
        (4, clause),
    ];
    let mut typed = mk_typed(functions, vec![]);
    let report = analyze(&mut typed, &SuspensionConfig::default());
    assert!(report.summaries[&1].may_suspend);
    let asked = ("Ask".to_owned(), "ask".to_owned());
    assert!(report.summaries[&1].unhandled_effects.contains(&asked));
}
