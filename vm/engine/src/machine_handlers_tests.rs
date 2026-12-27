//! Unit tests for Engine handler lookup epoch caching and invalidation.

use std::collections::BTreeMap;
use std::mem::size_of;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, HandlerEffect, HandlerOperation, Instruction, Name, Operation,
    Program, ValueRep,
};
use flick_core::ir::{BinOp, Lit, Pat, Rep};
use flick_core::numeric::{Arith, Num};
use flick_core::opt::perceus;
use flick_core::types::Constructor;
use flick_core::types::OpClass;

use crate as engine;
use crate::flat_cold_boundary::{export_outcome_preserving_error, new_flat_heap_like};
use crate::machine::Machine;
use crate::opcode::Prepared;
use flick_vm_core::flat::FlatVal;
use flick_vm_core::{ExecutionReport, Heap, ProgramOutcome, Value, next_execution_id};
use flick_vm_stdlib::HostMode;

fn execute_prepared_cache_stats(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
) -> (ExecutionReport, u64, u64, u64) {
    let mut flat = new_flat_heap_like(heap);
    let (k_outcome, hits, misses, epoch, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            next_execution_id(),
            Vec::new(),
            fuel,
            HostMode::Deterministic,
            Vec::new(),
            false,
        );
        let result = machine.start_entry().and_then(|()| machine.run());
        let outcome = machine.finish(result);
        (
            outcome,
            machine.handler_cache_hits,
            machine.handler_cache_misses,
            machine.handler_epoch,
            machine.stdout,
            machine.stderr,
        )
    };
    let outcome = export_outcome_preserving_error(&mut flat, heap, k_outcome);
    if let Ok(stats) = flat.finish() {
        heap.merge_external_stats(&stats, flat.peak_live_bytes());
    }
    let report = ExecutionReport {
        outcome,
        stdout,
        stderr,
    };
    (report, hits, misses, epoch)
}

fn let_op(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn const_handler(val: i32) -> Function {
    perceus::insert(&Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![let_op(2, Operation::Literal(Lit::Int(val)))],
            exit: Exit::Return(2),
        },
    })
    .expect("valid handler fn")
}

fn ask_effect(function: u32) -> Vec<HandlerEffect> {
    vec![HandlerEffect {
        effect: "Ask".into(),
        operations: vec![HandlerOperation {
            name: "ask".into(),
            class: OpClass::Tail,
            dicts: 0,
            arity: 1,
            function,
        }],
    }]
}

#[test]
#[allow(clippy::too_many_lines)]
fn handler_lookup_cache_hits_and_invalidates_on_epoch_change() {
    let entry = Name::new("Cache", "main");
    let inner_body = perceus::insert(&Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                let_op(2, Operation::Literal(Lit::Unit)),
                let_op(
                    3,
                    Operation::Perform {
                        effect: "Ask".into(),
                        op: "ask".into(),
                        dicts: vec![],
                        args: vec![2],
                    },
                ),
            ],
            exit: Exit::Return(3),
        },
    })
    .expect("inner body");
    let outer_body = perceus::insert(&Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                let_op(2, Operation::Literal(Lit::Unit)),
                let_op(
                    3,
                    Operation::Perform {
                        effect: "Ask".into(),
                        op: "ask".into(),
                        dicts: vec![],
                        args: vec![2],
                    },
                ),
                let_op(4, Operation::Literal(Lit::Unit)),
                let_op(
                    5,
                    Operation::Perform {
                        effect: "Ask".into(),
                        op: "ask".into(),
                        dicts: vec![],
                        args: vec![4],
                    },
                ),
                let_op(6, Operation::Literal(Lit::Unit)),
                let_op(
                    7,
                    Operation::Perform {
                        effect: "Ask".into(),
                        op: "ask".into(),
                        dicts: vec![],
                        args: vec![6],
                    },
                ),
                let_op(
                    8,
                    Operation::Closure {
                        code: 3,
                        captures: vec![],
                    },
                ),
                let_op(
                    9,
                    Operation::Closure {
                        code: 4,
                        captures: vec![],
                    },
                ),
                let_op(
                    10,
                    Operation::Handle {
                        body: 8,
                        effects: ask_effect(9),
                        ret: None,
                        errors: None,
                    },
                ),
                let_op(11, Operation::Literal(Lit::Unit)),
                let_op(
                    12,
                    Operation::Perform {
                        effect: "Ask".into(),
                        op: "ask".into(),
                        dicts: vec![],
                        args: vec![11],
                    },
                ),
                let_op(
                    13,
                    Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 3,
                        right: 5,
                    },
                ),
                let_op(
                    14,
                    Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 13,
                        right: 7,
                    },
                ),
                let_op(
                    15,
                    Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 14,
                        right: 10,
                    },
                ),
                let_op(
                    16,
                    Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 15,
                        right: 12,
                    },
                ),
            ],
            exit: Exit::Return(16),
        },
    })
    .expect("outer body");
    let main_fn = perceus::insert(&Function {
        params: vec![],
        body: Block {
            instructions: vec![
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
                    Operation::Handle {
                        body: 0,
                        effects: ask_effect(1),
                        ret: None,
                        errors: None,
                    },
                ),
            ],
            exit: Exit::Return(2),
        },
    })
    .expect("main fn");
    let program = Program {
        functions: BTreeMap::from([
            (0, main_fn),
            (1, outer_body),
            (2, const_handler(10)),
            (3, inner_body),
            (4, const_handler(1)),
        ]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let cache_opts = engine::PrepareOpts {
        shared_tail_resume: false,
        ..engine::PrepareOpts::all()
    };
    let prepared = engine::prepare_with_opts(&program, &entry, None, cache_opts).expect("prepare");
    let mut heap = Heap::new();
    let (report, hits, misses, epoch) = execute_prepared_cache_stats(&mut heap, &prepared, 10_000);
    // 10 + 10 + 10 + 1 + 10 = 41
    assert!(matches!(
        report.outcome,
        ProgramOutcome::Returned(Value::Int(41))
    ));
    // First outer Ask.ask misses; 2nd and 3rd outer Ask.ask hit the epoch cache.
    // Inner handler install bumps epoch -> miss for inner Ask.ask;
    // Inner handler exit bumps epoch -> miss for final outer Ask.ask.
    assert_eq!(
        hits, 2,
        "expected 2 cache hits on repeated tail performs, got hits={hits} misses={misses}"
    );
    assert_eq!(
        misses, 3,
        "expected 3 cache misses across outer/inner/outer epochs, got hits={hits} misses={misses}"
    );
    assert!(epoch > 0, "expected epoch advances, got {epoch}");
    report.outcome.release(&mut heap).expect("release");
    heap.finish().expect("zero leaks");

    // With shared #2529/#2530 suspension pass enabled (default `prepare`), all 5 pure scalar
    // tail performs are eliminated statically with identical result (41) and 0 runtime lookups.
    let prepared_opt = engine::prepare(&program, &entry).expect("prepare opt");
    let mut heap_opt = Heap::new();
    let (report_opt, hits_opt, misses_opt, _epoch_opt) =
        execute_prepared_cache_stats(&mut heap_opt, &prepared_opt, 10_000);
    assert!(matches!(
        report_opt.outcome,
        ProgramOutcome::Returned(Value::Int(41))
    ));
    assert_eq!(hits_opt, 0);
    assert_eq!(misses_opt, 0);
    report_opt.outcome.release(&mut heap_opt).expect("release");
    heap_opt.finish().expect("zero leaks");
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end Construct/Match/Record/Field/FieldSlot zero-string-alloc IR test"
)]
fn engine_construct_match_record_field_fieldslot_zero_string_allocs() {
    assert!(size_of::<FlatVal>() <= 16);
    assert_eq!(size_of::<FlatVal>(), 8);

    let entry = Name::new("FlatZeroAlloc", "main");
    let worker_fn = perceus::insert(&Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                let_op(
                    2,
                    Operation::Record {
                        fields: vec![("x".into(), 0), ("y".into(), 1)],
                        rep: ValueRep::Cell,
                    },
                ),
                let_op(
                    3,
                    Operation::Field {
                        object: 2,
                        field: "x".into(),
                    },
                ),
                let_op(
                    4,
                    Operation::FieldSlot {
                        object: 2,
                        field: "y".into(),
                        slot: 1,
                    },
                ),
                let_op(
                    5,
                    Operation::Construct {
                        tag: "FlatZeroAlloc.Pair.Pair".into(),
                        fields: vec![3, 4],
                        rep: ValueRep::Cell,
                        layout: None,
                    },
                ),
                let_op(
                    6,
                    Operation::Match {
                        object: 5,
                        pattern: Box::new(Pat::Con(
                            Constructor {
                                module: "FlatZeroAlloc".into(),
                                ty: "Pair".into(),
                                name: "Pair".into(),
                                arity: 2,
                                rep: Rep::Tagged,
                                dicts: 0,
                                fields: vec![],
                                type_args: vec![],
                            },
                            vec![Pat::Wild, Pat::Wild],
                        )),
                        rep: ValueRep::Cell,
                    },
                ),
                let_op(
                    7,
                    Operation::Project {
                        object: 5,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                ),
                let_op(
                    8,
                    Operation::Project {
                        object: 5,
                        field: 1,
                        rep: ValueRep::Cell,
                    },
                ),
                let_op(
                    9,
                    Operation::Project {
                        object: 6,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                ),
                let_op(
                    10,
                    Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 7,
                        right: 8,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 9,
                then_: Box::new(Block {
                    instructions: vec![],
                    exit: Exit::Return(10),
                }),
                else_: Box::new(Block {
                    instructions: vec![let_op(11, Operation::Literal(Lit::Int(-1)))],
                    exit: Exit::Return(11),
                }),
            },
        },
    })
    .expect("valid worker fn");

    let loop_fn = perceus::insert(&Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                let_op(2, Operation::Literal(Lit::Int(0))),
                let_op(
                    3,
                    Operation::Binary {
                        op: BinOp::Eq,
                        left: 0,
                        right: 2,
                    },
                ),
            ],
            exit: Exit::Branch {
                condition: 3,
                then_: Box::new(Block {
                    instructions: vec![],
                    exit: Exit::Return(1),
                }),
                else_: Box::new(Block {
                    instructions: vec![
                        let_op(4, Operation::Literal(Lit::Int(1))),
                        let_op(
                            5,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Sub, Num::Int),
                                left: 0,
                                right: 4,
                            },
                        ),
                        let_op(6, Operation::Literal(Lit::Int(2))),
                        let_op(
                            7,
                            Operation::Call {
                                code: 1,
                                args: vec![4, 6],
                            },
                        ),
                        let_op(
                            8,
                            Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 1,
                                right: 7,
                            },
                        ),
                        let_op(
                            9,
                            Operation::Call {
                                code: 2,
                                args: vec![5, 8],
                            },
                        ),
                    ],
                    exit: Exit::Return(9),
                }),
            },
        },
    })
    .expect("valid loop fn");

    let main_fn = perceus::insert(&Function {
        params: vec![],
        body: Block {
            instructions: vec![
                let_op(0, Operation::Literal(Lit::Int(50))),
                let_op(1, Operation::Literal(Lit::Int(0))),
                let_op(
                    2,
                    Operation::Call {
                        code: 2,
                        args: vec![0, 1],
                    },
                ),
            ],
            exit: Exit::Return(2),
        },
    })
    .expect("valid main fn");

    let program = Program {
        functions: BTreeMap::from([(0, main_fn), (1, worker_fn), (2, loop_fn)]),
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let prepared = engine::prepare(&program, &entry).expect("prepare");
    let mut heap = Heap::new();
    let mut flat = new_flat_heap_like(&heap);
    let mut machine = Machine::new(
        &mut flat,
        &prepared,
        next_execution_id(),
        Vec::new(),
        100_000,
        HostMode::Deterministic,
        Vec::new(),
        false,
    );
    let result = machine.start_entry().and_then(|()| machine.run());
    let k_outcome = machine.finish(result);
    assert_eq!(
        flat.flat_stats().string_allocations,
        0,
        "Construct, Match, Record, Field, and FieldSlot must perform zero string allocations on FlatHeap"
    );
    let outcome = export_outcome_preserving_error(&mut flat, &mut heap, k_outcome);
    assert!(matches!(outcome, ProgramOutcome::Returned(Value::Int(150))));
    flat.finish().expect("zero flat leaks");
    outcome.release(&mut heap).expect("release");
    heap.finish().expect("zero cold leaks");
}
