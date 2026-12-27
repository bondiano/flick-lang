//! Regression tests for native pure regions:
//! - Pre-existing `OBJ_VAR_CELL` & lazy global promotion in `emit_self_tail_call`;
//! - `Int.unsafe_div _ 0` inside `Scope.run` (tail and non-tail) LIFO unwind.

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, CodeId, Exit, Function, Global, Instruction, Intrinsic, Name, Operation, Program,
    ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::engine::{self, PrepareOpts};
use flick_vm::reference::{self, DefectCode, Heap, HostMode, ProgramOutcome, Reason, Value};

use super::native_regions_support::{
    run_engine_rendered, run_native_prepared_rendered, run_reference_rendered,
};

fn bind(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn add_op(b: u32, l: u32, r: u32) -> Instruction {
    bind(
        b,
        Operation::Binary {
            op: BinOp::Arith(Arith::Add, Num::Int),
            left: l,
            right: r,
        },
    )
}

fn rec_xy(b: u32, bx: u32, by: u32) -> Instruction {
    bind(
        b,
        Operation::Record {
            fields: vec![("x".into(), bx), ("y".into(), by)],
            rep: ValueRep::Cell,
        },
    )
}

fn build_self_tail_i0_branch(g_name: &Name) -> Block {
    let int = |b, v| bind(b, Operation::Literal(Lit::Int(v)));
    Block {
        instructions: vec![
            bind(7, Operation::Global(g_name.clone())),
            bind(
                8,
                Operation::Field {
                    object: 7,
                    field: "x".into(),
                },
            ),
            Instruction::Drop(7),
            add_op(9, 2, 8),
            int(10, 4100),
            int(11, 4101),
            rec_xy(12, 10, 11),
            Instruction::Dup(3),
            bind(13, Operation::VarSet { var: 3, value: 12 }),
            Instruction::Drop(13),
            int(14, 1),
            add_op(15, 0, 14),
            bind(
                16,
                Operation::Call {
                    code: 2,
                    args: vec![15, 1, 9, 3],
                },
            ),
        ],
        exit: Exit::Return(16),
    }
}

fn build_self_tail_i1_branch() -> Block {
    let int = |b, v| bind(b, Operation::Literal(Lit::Int(v)));
    Block {
        instructions: vec![
            int(9, 999),
            int(10, 889),
            rec_xy(11, 9, 10),
            bind(
                12,
                Operation::Field {
                    object: 11,
                    field: "x".into(),
                },
            ),
            bind(
                13,
                Operation::Field {
                    object: 11,
                    field: "y".into(),
                },
            ),
            Instruction::Drop(11),
            add_op(14, 12, 13),
            add_op(15, 2, 14),
            int(16, 1),
            add_op(17, 0, 16),
            bind(
                18,
                Operation::Call {
                    code: 2,
                    args: vec![17, 1, 15, 3],
                },
            ),
        ],
        exit: Exit::Return(18),
    }
}

fn build_self_tail_rest_branch(g_name: &Name) -> Block {
    let int = |b, v| bind(b, Operation::Literal(Lit::Int(v)));
    Block {
        instructions: vec![
            bind(9, Operation::Global(g_name.clone())),
            bind(
                10,
                Operation::Field {
                    object: 9,
                    field: "x".into(),
                },
            ),
            Instruction::Drop(9),
            Instruction::Dup(3),
            bind(11, Operation::VarGet(3)),
            bind(
                12,
                Operation::Field {
                    object: 11,
                    field: "x".into(),
                },
            ),
            Instruction::Drop(11),
            add_op(13, 10, 12),
            add_op(14, 2, 13),
            int(15, 1),
            add_op(16, 0, 15),
            bind(
                17,
                Operation::Call {
                    code: 2,
                    args: vec![16, 1, 14, 3],
                },
            ),
        ],
        exit: Exit::Return(17),
    }
}

fn build_self_tail_worker(g_name: &Name) -> Function {
    let int = |b, v| bind(b, Operation::Literal(Lit::Int(v)));
    Function {
        params: vec![0, 1, 2, 3],
        body: Block {
            instructions: vec![
                Instruction::Dup(0),
                Instruction::Dup(1),
                bind(
                    4,
                    Operation::Binary {
                        op: BinOp::Lt,
                        left: 0,
                        right: 1,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 4,
                then_: Box::new(Block {
                    instructions: vec![
                        Instruction::Dup(0),
                        int(5, 0),
                        bind(
                            6,
                            Operation::Binary {
                                op: BinOp::Eq,
                                left: 0,
                                right: 5,
                            },
                        ),
                    ],
                    exit: Exit::Branch {
                        condition: 6,
                        then_: Box::new(build_self_tail_i0_branch(g_name)),
                        else_: Box::new(Block {
                            instructions: vec![
                                Instruction::Dup(0),
                                int(7, 1),
                                bind(
                                    8,
                                    Operation::Binary {
                                        op: BinOp::Eq,
                                        left: 0,
                                        right: 7,
                                    },
                                ),
                            ],
                            exit: Exit::Branch {
                                condition: 8,
                                then_: Box::new(build_self_tail_i1_branch()),
                                else_: Box::new(build_self_tail_rest_branch(g_name)),
                            },
                        }),
                    },
                }),
                else_: Box::new(Block {
                    instructions: vec![
                        Instruction::Drop(0),
                        Instruction::Drop(1),
                        Instruction::Drop(3),
                    ],
                    exit: Exit::Return(2),
                }),
            },
        },
    }
}

fn build_self_tail_lazy_global_and_var_cell_program() -> (Program, Name) {
    let g_name = Name::new("TailCell", "g_tail");
    let entry = Name::new("TailCell", "main");
    let int = |b, v| bind(b, Operation::Literal(Lit::Int(v)));

    // fn 0: g_tail initializer -> { x = 3100, y = 3101 }
    let fn0 = Function {
        params: vec![],
        body: Block {
            instructions: vec![int(0, 3100), int(1, 3101), rec_xy(2, 0, 1)],
            exit: Exit::Return(2),
        },
    };

    // fn 1(self, n): creates pre-existing OBJ_VAR_CELL (`cell < mark_local`) and calls fn 2(0, n, 0, cell)
    let fn1 = Function {
        params: vec![99, 0],
        body: Block {
            instructions: vec![
                Instruction::Drop(99),
                int(1, 1),
                int(2, 2),
                rec_xy(3, 1, 2),
                bind(4, Operation::VarMake(3)),
                int(5, 0),
                int(6, 0),
                bind(
                    7,
                    Operation::Call {
                        code: 2,
                        args: vec![5, 0, 6, 4],
                    },
                ),
            ],
            exit: Exit::Return(7),
        },
    };

    let fn2 = build_self_tail_worker(&g_name);

    // fn 3(): returns closure wrapping fn 1(self, n)
    let fn3 = Function {
        params: vec![],
        body: Block {
            instructions: vec![bind(
                0,
                Operation::Closure {
                    code: 1,
                    captures: vec![],
                },
            )],
            exit: Exit::Return(0),
        },
    };

    let program = Program {
        functions: BTreeMap::from([(0, fn0), (1, fn1), (2, fn2), (3, fn3)]),
        globals: vec![
            Global {
                name: g_name,
                initializer: 0,
            },
            Global {
                name: entry.clone(),
                initializer: 3,
            },
        ],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    (program, entry)
}

#[test]
fn self_tail_lazy_global_and_preexisting_var_cell_match_reference() {
    let (program, entry) = build_self_tail_lazy_global_and_var_cell_program();
    let prepared = native::prepare(&program, &entry).expect("prepare self-tail program");
    assert!(
        prepared.engine().stats().fused_tail_calls >= 1,
        "expected self-tail call to fuse into Instr::TailCall, got {:?}",
        prepared.engine().stats()
    );
    let (t0, _) = run_reference_rendered(&program, &entry, vec![Value::Int(5)], 500_000);
    let (t1, _) = run_engine_rendered(&program, &entry, vec![Value::Int(5)], 500_000);
    let (t2, _, counters) = run_native_prepared_rendered(
        &prepared,
        vec![Value::Int(5)],
        500_000,
        RegionBailoutHook::None,
    );
    assert_eq!(t0, "26588");
    assert_eq!(t1, t0);
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert!(
            counters.region_calls >= 1,
            "expected region_calls >= 1, got {counters:?}"
        );
        assert_eq!(
            counters.region_bailouts, 0,
            "expected 0 bailouts on self-tail lazy global + var cell, got {counters:?}"
        );
    }
}

fn make_print_finalizer(msg: &str) -> Function {
    Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                Instruction::Drop(1),
                bind(2, Operation::Literal(Lit::String(msg.into()))),
                bind(
                    3,
                    Operation::Intrinsic {
                        kind: Intrinsic::PrintLine,
                        args: vec![2],
                    },
                ),
            ],
            exit: Exit::Return(3),
        },
    }
}

fn build_scope_body(pure_div: CodeId, fin_1: CodeId, fin_2: CodeId, tail_call: bool) -> Function {
    let mut body_instrs = vec![
        Instruction::Drop(0),
        Instruction::Drop(1),
        bind(
            2,
            Operation::Task {
                code: fin_1,
                captures: vec![],
            },
        ),
        bind(
            3,
            Operation::Intrinsic {
                kind: Intrinsic::ScopeAddFinalizer,
                args: vec![2],
            },
        ),
        Instruction::Drop(3),
        bind(
            4,
            Operation::Task {
                code: fin_2,
                captures: vec![],
            },
        ),
        bind(
            5,
            Operation::Intrinsic {
                kind: Intrinsic::ScopeAddFinalizer,
                args: vec![4],
            },
        ),
        Instruction::Drop(5),
        bind(6, Operation::Literal(Lit::Int(10))),
        bind(7, Operation::Literal(Lit::Int(0))),
        bind(
            8,
            Operation::Call {
                code: pure_div,
                args: vec![6, 7],
            },
        ),
    ];
    let body_ret = if tail_call {
        8
    } else {
        body_instrs.push(bind(9, Operation::Literal(Lit::Int(1))));
        body_instrs.push(add_op(10, 8, 9));
        10
    };
    Function {
        params: vec![0, 1],
        body: Block {
            instructions: body_instrs,
            exit: Exit::Return(body_ret),
        },
    }
}

fn build_scope_unsafe_div_zero_program(tail_call_into_pure: bool) -> (Program, Name) {
    const PURE_DIV: CodeId = 1;
    const ENTRY: CodeId = 100;
    const SCOPE_BODY: CodeId = 101;
    const FIN_1: CodeId = 102;
    const FIN_2: CodeId = 103;

    let mut functions = BTreeMap::new();
    functions.insert(
        PURE_DIV,
        Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    bind(2, Operation::Literal(Lit::String("tmp".into()))),
                    bind(
                        3,
                        Operation::Record {
                            fields: vec![("n".into(), 0), ("pad".into(), 2)],
                            rep: ValueRep::Cell,
                        },
                    ),
                    bind(
                        4,
                        Operation::Field {
                            object: 3,
                            field: "n".into(),
                        },
                    ),
                    Instruction::Drop(3),
                    bind(
                        5,
                        Operation::Intrinsic {
                            kind: Intrinsic::IntUnsafeDiv,
                            args: vec![4, 1],
                        },
                    ),
                ],
                exit: Exit::Return(5),
            },
        },
    );
    functions.insert(FIN_1, make_print_finalizer("fin-1"));
    functions.insert(FIN_2, make_print_finalizer("fin-2"));
    functions.insert(
        SCOPE_BODY,
        build_scope_body(PURE_DIV, FIN_1, FIN_2, tail_call_into_pure),
    );
    functions.insert(
        ENTRY,
        Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    bind(
                        0,
                        Operation::Closure {
                            code: SCOPE_BODY,
                            captures: vec![],
                        },
                    ),
                    bind(
                        1,
                        Operation::Intrinsic {
                            kind: Intrinsic::ScopeRun,
                            args: vec![0],
                        },
                    ),
                ],
                exit: Exit::Return(1),
            },
        },
    );

    let entry = Name::new("ScopeDiv", "main");
    (
        Program {
            functions,
            globals: vec![Global {
                name: entry.clone(),
                initializer: ENTRY,
            }],
            op_spans: BTreeMap::new(),
            ..Default::default()
        },
        entry,
    )
}

fn assert_div_zero_cause(heap: &mut Heap, outcome: ProgramOutcome) {
    let ProgramOutcome::Failed(cause) = outcome else {
        panic!("expected Failed defect, got {outcome:?}");
    };
    let reasons: Vec<_> = heap.cause_reasons(&cause).expect("reasons").collect();
    let [Reason::Die(payload)] = reasons.as_slice() else {
        panic!("expected single Die reason, got {reasons:?}");
    };
    assert_eq!(
        heap.defect(payload).expect("defect").code(),
        &DefectCode::IntDivisionByZero { remainder: false }
    );
    heap.drop_cause(cause).expect("drop cause");
}

#[test]
fn unsafe_div_zero_inside_scope_bails_to_engine_runs_lifo_finalizers_with_zero_leaks() {
    for tail_call_into_pure in [false, true] {
        let (program, entry) = build_scope_unsafe_div_zero_program(tail_call_into_pure);
        // the division stays a function of its own, which can be a region
        let opts = PrepareOpts {
            nameless_helpers: false,
            ..PrepareOpts::all()
        };
        let prepared = engine::prepare_with_opts(&program, &entry, None, opts)
            .and_then(native::compile_prepared)
            .expect("prepare scope div zero");

        // Reference
        let mut h0 = Heap::new();
        let rep0 = reference::execute_program_outcome(&mut h0, &program, &entry, vec![], 100_000);
        assert_div_zero_cause(&mut h0, rep0.outcome);
        h0.finish().expect("t0 zero leaks");
        assert_eq!(rep0.stdout, "fin-2\nfin-1\n");

        // The Engine
        let mut h1 = Heap::new();
        let rep1 = engine::execute_program_outcome(&mut h1, &program, &entry, vec![], 100_000)
            .expect("t1 execute");
        assert_div_zero_cause(&mut h1, rep1.outcome);
        h1.finish().expect("t1 zero leaks");
        assert_eq!(rep1.stdout, "fin-2\nfin-1\n");

        // Native code
        let mut h2 = Heap::new();
        let native_res = native::execute_prepared_with_region_hook(
            &mut h2,
            &prepared,
            vec![],
            100_000,
            HostMode::Deterministic,
            RegionBailoutHook::None,
        );
        assert_div_zero_cause(&mut h2, native_res.report.outcome);
        h2.finish().expect("t2 zero leaks");
        assert_eq!(native_res.report.stdout, "fin-2\nfin-1\n");
        if native::is_native_regions_enabled() {
            assert!(
                native_res.counters.region_calls >= 1,
                "expected region_calls >= 1, got {:?}",
                native_res.counters
            );
            assert!(
                native_res
                    .counters
                    .region_bailouts_of(RegionBailoutKind::Guard)
                    >= 1,
                "expected Guard bailout for IntUnsafeDiv by 0, got {:?}",
                native_res.counters
            );
        }
    }
}
