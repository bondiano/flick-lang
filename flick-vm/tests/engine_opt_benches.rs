//! Deterministic A/B counter benchmarks and runtime guard fallback tests for
//! `#981` Engine bytecode preparation optimizations.

mod engine_opt_support;

use std::collections::BTreeMap;
use std::slice;

use flick_core::ir::memory::{
    Block, DictionaryEntry, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine::{self, PrepareOpts};
use flick_vm::reference::{Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
};

use engine_opt_support::{
    lower_mtl_with_bench, lower_standalone, prepare_ab, run_engine_guard_fail, run_engine_measured,
    run_reference_rendered,
};

const MTL_PLAN_BENCH_SRC: &str = r#"
module App.OptBench exposing (run_plan_batch)

import App.Plan as Plan

run_plan_batch : Int -> Int
let run_plan_batch rounds =
  let cfg = { budget = 60.0; overhead = 0.0 }
  let items = ["docs", "tests", "lint"]
  let mut i = 0
  let mut ok_count = 0
  while i < rounds do
    match Plan.plan cfg items with
    | (Some _, _) ->
      ok_count = ok_count + 1
    | (None, _) -> ()
    i = i + 1
  ok_count
"#;

#[test]
fn commit1_closed_dict_pool_lowers_mtl_plan_counters_and_matches_reference() {
    let entry = Name::new("App.OptBench", "run_plan_batch");
    let program = lower_mtl_with_bench(Some(("OptBench.fl", MTL_PLAN_BENCH_SRC)), &[&entry]);

    let rounds = 40;
    let expected = run_reference_rendered(&program, &entry, vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(expected, "40");

    let opts_before = PrepareOpts::fused_only();
    let opts_after = PrepareOpts {
        closed_dict_pool: true,
        ..opts_before
    };
    let (prep_before, prep_after) = prepare_ab(&program, &entry, opts_before, opts_after);

    assert_eq!(prep_before.stats().dict_pool, 0);
    assert!(
        prep_after.stats().dict_pool > 0 && prep_after.stats().load_pool > 0,
        "expected closed dictionary pool entries on examples/mtl, got {:?}",
        prep_after.stats()
    );

    let (out_before, heap_before, vm_before) =
        run_engine_measured(&prep_before, |_| vec![Value::Int(rounds)], 50_000_000);
    let (out_after, heap_after, vm_after) =
        run_engine_measured(&prep_after, |_| vec![Value::Int(rounds)], 50_000_000);

    assert_eq!(out_before, expected);
    assert_eq!(out_after, expected);
    assert_eq!(vm_after.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 1 - ClosedDictPool on App.Plan.plan x{rounds}]\n  \
         before: allocs={} drops={} dispatches={} frames={}\n  \
         after:  allocs={} drops={} dispatches={} frames={}",
        heap_before.allocations,
        heap_before.drops,
        vm_before.dispatches,
        vm_before.frames,
        heap_after.allocations,
        heap_after.drops,
        vm_after.dispatches,
        vm_after.frames,
    );

    assert!(
        heap_after.allocations < heap_before.allocations,
        "expected fewer allocations: after={} vs before={}",
        heap_after.allocations,
        heap_before.allocations
    );
    assert!(
        heap_after.drops < heap_before.drops,
        "expected fewer drops: after={} vs before={}",
        heap_after.drops,
        heap_before.drops
    );
    assert!(
        vm_after.dispatches < vm_before.dispatches,
        "expected fewer dispatches: after={} vs before={}",
        vm_after.dispatches,
        vm_before.dispatches
    );
    assert!(
        vm_after.frames < vm_before.frames,
        "expected fewer frames: after={} vs before={}",
        vm_after.frames,
        vm_before.frames
    );

    // Forced guard fallback: every `LoadPool` guard misses, falling through to
    // original Engine instructions with exact output and zero heap leaks.
    let (out_fallback, _, vm_fallback) =
        run_engine_guard_fail(&prep_after, |_| vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(out_fallback, expected);
    assert!(
        vm_fallback.guard_fallbacks > 0,
        "expected forced guard fallbacks to fire"
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "inline IR setup for natural hot-swap guard fallback"
)]
fn commit1_closed_dict_natural_hotswap_guard_fallback() {
    // Natural hot-swap fallback on a paused Engine task (`force_guard_fail == false`):
    // `App.use_dict` pools `Dict.inst` into `dict_pool` with `guard_globals = [(0, fn#0)]`.
    // Pausing `App.use_dict` before `LoadPool` and swapping `Dict.inst` to `{ val = 99 }`
    // updates `image.globals[0]`, so `LoadPool` naturally misses `guard_globals`,
    // falls through to `Global("Dict.inst")`, and returns `"99"` instead of stale `"10"`.
    let dict_global = Name::new("Dict", "inst");
    let use_global = Name::new("App", "use_dict");
    let make_dict_fn = |val: i32| Function {
        params: Vec::new(),
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Int(val)),
                },
                Instruction::Let {
                    binding: 1,
                    value: Operation::Dictionary {
                        entries: vec![("val".to_owned(), DictionaryEntry::Value(0))],
                    },
                },
            ],
            exit: Exit::Return(1),
        },
    };
    let use_fn = Function {
        params: Vec::new(),
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 0,
                    value: Operation::Literal(Lit::Int(1)),
                },
                Instruction::Let {
                    binding: 1,
                    value: Operation::Literal(Lit::Int(2)),
                },
                Instruction::Let {
                    binding: 2,
                    value: Operation::Binary {
                        op: BinOp::Arith(Arith::Add, Num::Int),
                        left: 0,
                        right: 1,
                    },
                },
                Instruction::Drop(2),
                Instruction::Let {
                    binding: 3,
                    value: Operation::Global(dict_global.clone()),
                },
                Instruction::Let {
                    binding: 4,
                    value: Operation::Method {
                        dictionary: 3,
                        field: "val".to_owned(),
                    },
                },
                Instruction::Drop(3),
            ],
            exit: Exit::Return(4),
        },
    };
    let base_prog = Program {
        functions: BTreeMap::from([(0, make_dict_fn(10)), (1, use_fn)]),
        globals: vec![
            Global {
                name: dict_global.clone(),
                initializer: 0,
            },
            Global {
                name: use_global.clone(),
                initializer: 1,
            },
        ],
        ..Program::default()
    };
    assert!(
        engine::prepare(&base_prog, &use_global)
            .expect("prepare base_prog")
            .stats()
            .load_pool
            > 0,
        "expected App.use_dict to emit LoadPool for closed Dict.inst"
    );
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    let _ = session.eval_declarations(
        &base_prog,
        "Dict",
        slice::from_ref(&dict_global),
        None,
        None,
    );
    let task = session
        .start_step_existing(&use_global, ExecutionTier::Engine)
        .expect("start App.use_dict");
    assert!(matches!(
        session.step_eval(task, 1).expect("pause before LoadPool"),
        StepEvalOutcome::Running { .. }
    ));
    let swapped_prog = Program {
        functions: BTreeMap::from([(20, make_dict_fn(99))]),
        globals: vec![Global {
            name: dict_global.clone(),
            initializer: 20,
        }],
        ..Program::default()
    };
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            swapped_prog,
            vec![SwapBinding {
                name: dict_global,
                new_scheme: None,
            }],
        ))
        .expect("hot-swap Dict.inst");
    assert_eq!(
        session.finish_step_eval(task).expect("finish App.use_dict"),
        EvalOutcome::Value {
            rendered: "99".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn commit1_closed_dict_forced_and_duplicate_field_fallbacks() {
    // 1. Forced guard fallback on a pooled class dictionary (`force_guard_fail == true`).
    let swap_src_v1 = r#"
module HotDict exposing (TagShow(..), run)
class TagShow a =
  tag_label : a -> String
instance TagShow Int =
  let tag_label _ = "v1"
run : Int -> String
let run x = tag_label x
"#;
    let entry_run = Name::new("HotDict", "run");
    let prog_v1 = lower_standalone(swap_src_v1, &[&entry_run]);
    let prep_v1 = engine::prepare(&prog_v1, &entry_run).expect("prepare HotDict v1");
    assert!(prep_v1.stats().dict_pool > 0);
    let (rendered_v1, _, m_v1) = run_engine_measured(&prep_v1, |_| vec![Value::Int(7)], 100_000);
    assert_eq!(rendered_v1, "\"v1\"");
    assert_eq!(m_v1.guard_fallbacks, 0);
    let (rendered_fb, _, m_fb) = run_engine_guard_fail(&prep_v1, |_| vec![Value::Int(7)], 100_000);
    assert_eq!(rendered_fb, "\"v1\"");
    assert!(m_fb.guard_fallbacks > 0);

    // 2. Duplicate dictionary field in memory IR must NOT be pooled at prep time
    //    and must raise `Error::DuplicateField` cleanly with zero heap leaks.
    let mut functions = BTreeMap::new();
    functions.insert(
        0,
        Function {
            params: Vec::new(),
            body: Block {
                instructions: vec![
                    Instruction::Let {
                        binding: 0,
                        value: Operation::Literal(Lit::Int(1)),
                    },
                    Instruction::Let {
                        binding: 1,
                        value: Operation::Literal(Lit::Int(2)),
                    },
                    Instruction::Let {
                        binding: 2,
                        value: Operation::Dictionary {
                            entries: vec![
                                ("dup".to_owned(), DictionaryEntry::Value(0)),
                                ("dup".to_owned(), DictionaryEntry::Value(1)),
                            ],
                        },
                    },
                ],
                exit: Exit::Return(2),
            },
        },
    );
    let entry = Name::new("DupDict", "main");
    let program = Program {
        functions,
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        ..Program::default()
    };
    let prepared = engine::prepare(&program, &entry).expect("prepare duplicate dict");
    assert_eq!(
        prepared.stats().dict_pool,
        0,
        "duplicate-field dictionary must not be pooled"
    );
    let mut heap = Heap::new();
    let report = engine::execute_prepared_outcome(
        &mut heap,
        &prepared,
        Vec::new(),
        10_000,
        HostMode::Deterministic,
    );
    assert!(
        matches!(
            report.outcome,
            ProgramOutcome::Fault(Error::DuplicateField(ref f)) if f == "dup"
        ),
        "expected DuplicateField(\"dup\"), got {:?}",
        report.outcome
    );
    heap.finish()
        .expect("zero leaks after DuplicateField fault");
}
