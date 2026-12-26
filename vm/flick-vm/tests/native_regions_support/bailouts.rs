//! Forced and natural bailout coverage for every [`RegionBailoutKind`] variant,
//! verifying that the Engine gives the same result and `heap.finish()` finds no leaks.

use std::collections::BTreeMap;
use std::slice;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

use super::heap_objects::Case;
use super::native_regions_support::{
    lower_source, run_native_prepared_rendered, run_reference_rendered,
};

const BAILOUT_SRC: &str = r"
module Regions.Bailouts exposing (compute)

type Box = Box Int

compute : Int -> Int -> Int
let compute a b =
  let x = Box a
  let y = Box b
  match (x, y) with
  | (Box u, Box v) -> u * 3 + v + 7
";

fn build_synthetic_guard_mismatch_program() -> (Program, Name) {
    // Function 1 expects an Int for Arithmetic, receives String when executed -> Guard bailout.
    let entry = Name::new("Synth", "guard_bail");
    let functions = BTreeMap::from([
        (
            0,
            Function {
                params: vec![],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 0,
                            value: Operation::Literal(Lit::String("not-an-int".into())),
                        },
                        Instruction::Let {
                            binding: 1,
                            value: Operation::Literal(Lit::Int(1)),
                        },
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Call {
                                code: 1,
                                args: vec![0, 1],
                            },
                        },
                    ],
                    exit: Exit::Return(2),
                },
            },
        ),
        (
            1,
            Function {
                params: vec![0, 1],
                body: Block {
                    instructions: vec![
                        Instruction::Let {
                            binding: 2,
                            value: Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 0,
                                right: 1,
                            },
                        },
                        Instruction::Let {
                            binding: 3,
                            value: Operation::Literal(Lit::Int(10)),
                        },
                        Instruction::Let {
                            binding: 4,
                            value: Operation::Binary {
                                op: BinOp::Arith(Arith::Add, Num::Int),
                                left: 2,
                                right: 3,
                            },
                        },
                    ],
                    exit: Exit::Return(4),
                },
            },
        ),
    ]);
    (
        Program {
            functions,
            globals: vec![Global {
                name: entry.clone(),
                initializer: 0,
            }],
            op_spans: BTreeMap::new(),
            ..Default::default()
        },
        entry,
    )
}

#[test]
fn forced_and_natural_bailouts_cover_all_region_bailout_kinds_with_zero_leaks() {
    let entry = Name::new("Regions.Bailouts", "compute");
    let program = lower_source(BAILOUT_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare compute");
    let make_args = || vec![Value::Int(11), Value::Int(5)];
    let (expected, _) = run_reference_rendered(&program, &entry, make_args(), 100_000);
    assert_eq!(expected, "45");

    // Verify every `RegionBailoutKind` via `ForceBeforeCall` plus real `ForceWasmTrap`
    // and `ForceWasmGuard` hooks, asserting unmodified replay and zero leaks.
    for kind in RegionBailoutKind::ALL {
        let (out, stdout, counters) = run_native_prepared_rendered(
            &prepared,
            make_args(),
            100_000,
            RegionBailoutHook::ForceBeforeCall(kind),
        );
        assert_eq!(
            out, expected,
            "replay mismatch on ForceBeforeCall({kind:?})"
        );
        assert!(stdout.is_empty());
        if native::is_native_regions_enabled() {
            assert_eq!(counters.region_calls, 0);
            assert!(
                counters.region_bailouts >= 1,
                "expected bailout count >= 1 on {kind:?}, got {counters:?}"
            );
            assert!(
                counters.region_bailouts_of(kind) >= 1,
                "expected bailout kind {kind:?} recorded, got {counters:?}"
            );
        }
    }

    for (hook, expected_kind) in [
        (RegionBailoutHook::ForceWasmTrap, RegionBailoutKind::Trap),
        (RegionBailoutHook::ForceWasmGuard, RegionBailoutKind::Guard),
    ] {
        let (out, stdout, counters) =
            run_native_prepared_rendered(&prepared, make_args(), 100_000, hook);
        assert_eq!(out, expected, "replay mismatch on {hook:?}");
        assert!(stdout.is_empty());
        if native::is_native_regions_enabled() {
            assert!(counters.region_calls >= 1);
            assert!(counters.region_bailouts >= 1);
            assert!(counters.region_bailouts_of(expected_kind) >= 1);
        }
    }
}

#[test]
fn the_engine_goes_on_from_a_natural_guard_and_a_generic_value_passes_through() {
    // 1. Natural runtime type Guard inside Wasm -> the Engine goes on from there and fails identically to Reference.
    let (guard_prog, guard_entry) = build_synthetic_guard_mismatch_program();
    let (t0_out, _) = run_reference_rendered(&guard_prog, &guard_entry, vec![], 100_000);
    let prepared = native::prepare(&guard_prog, &guard_entry).expect("prepare guard_bail");
    let (t2_out, _, counters) =
        run_native_prepared_rendered(&prepared, vec![], 100_000, RegionBailoutHook::None);
    assert_eq!(t2_out, t0_out);
    if native::is_native_regions_enabled() {
        assert!(counters.region_bailouts_of(RegionBailoutKind::Left) >= 1);
    }

    // 2. A region passes on a value of any type.
    let src = r"
module Regions.Unrep exposing (pair_with_computed)
import Int
pair_with_computed : a -> Int -> (a, String)
let pair_with_computed x n =
  let step = Int.to_string (n * 3 + 1)
  (x, step)
";
    let entry = Name::new("Regions.Unrep", "pair_with_computed");
    let prog = lower_source(src, slice::from_ref(&entry));
    let prep = native::prepare(&prog, &entry).expect("prepare pair_with_computed");
    let mut heap = Heap::new();
    let res = native::execute_prepared_with_region_hook(
        &mut heap,
        &prep,
        vec![Value::Int64(123_456), Value::Int(10)],
        100_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let ProgramOutcome::Returned(val) = res.report.outcome else {
        let desc = format!("{:?}", res.report.outcome);
        let _ = res.report.outcome.release(&mut heap);
        panic!("expected a tuple, got {desc}");
    };
    assert_eq!(
        render_value(&heap, &val).expect("render tuple"),
        "(123456, \"31\")"
    );
    heap.drop_value(val).expect("drop tuple");
    heap.finish().expect("zero leaks");
    if native::is_native_regions_enabled() {
        assert!(
            prep.compiled_regions() >= 1,
            "expected pair_with_computed to compile as a pure region"
        );
        assert!(res.counters.region_completed >= 1, "{:?}", res.counters);
        assert_eq!(res.counters.region_bailouts, 0, "{:?}", res.counters);
    }
}

#[test]
fn a_call_that_is_left_does_not_start_again() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let src = r#"
module Regions.Left exposing (counted)
import Host
count : Int -> Int -> Int
let rec count n acc = if n <= 0 then acc else count (n - 1) ((acc * 3 + n) % 1009)
counted : Int ->{IO} Int
let counted n =
  Host.raw_stdout_line "run"
  count n 0
"#;
    let program = lower_source(src, &[Name::new("Regions.Left", "counted")]);
    let case = Case::new(&program, "Regions.Left", "counted", 100_000);
    let run = |hook| case.run(&mut Heap::new(), hook);
    let whole = run(RegionBailoutHook::None);
    // the interpreter makes one turn, and the next call goes on from there
    let parts = run(RegionBailoutHook::LimitFuel(30_000));
    assert!(parts.region_bailouts_of(RegionBailoutKind::Left) >= 3);
    assert_eq!(parts.region_bailouts_of(RegionBailoutKind::Guard), 0);
    assert_eq!(parts.region_calls, parts.region_bailouts + 1);
    let more = parts.instructions_dispatched - whole.instructions_dispatched;
    assert!(more <= 40 * parts.region_bailouts, "{more} instructions");
}
