//! Forced and natural bailout coverage for every [`RegionBailoutKind`] variant,
//! verifying that the Engine gives the same result and `heap.finish()` finds no leaks.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::slice;
use std::thread;

use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Name, Operation, Program,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

use super::heap_objects::Case;
use super::native_regions_support::{
    lower_source, lower_source_with_std, run_native_prepared_rendered, run_reference_rendered,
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

/// The interpreter gives the closure of a global other code than native code
/// would, which fits only its own captures.
#[test]
fn a_global_closure_of_the_interpreter_keeps_its_code() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let src = r#"
module Regions.Given exposing (given)
import Host
go : Int -> Int
let go =
  let step = fun n -> (n * 2 + 1) % 1009
  fun x -> step x + step (x + 1)
use : Int -> Int -> Int
let rec use n acc = if n <= 0 then acc else use (n - 1) ((acc + go n) % 1000003)
given : Int ->{IO} (Int, Int)
let given n =
  let first = go n
  Host.raw_stdout_line "run"
  (first, use n 0)
"#;
    let program = lower_source(src, &[Name::new("Regions.Given", "given")]);
    let case = Case::new(&program, "Regions.Given", "given", 100);
    // with little fuel the interpreter is the one that makes the closure
    for fuel in 1..=60 {
        case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
    }
}

/// Each way out stores what is held there, so a function that holds much has
/// none.
#[test]
fn code_does_not_grow_with_the_square_of_what_is_held() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let size = |lets: usize| {
        let mut src = String::from(
            "module Regions.Held exposing (held)\nimport Host\n\
             sum : Int -> Int\nlet sum x0 =\n",
        );
        for at in 1..=lets {
            let _ = writeln!(src, "  let x{at} = (x{} * 3 + {at}) % 1009", at - 1);
        }
        let all: Vec<_> = (0..=lets).map(|at| format!("x{at}")).collect();
        let _ = writeln!(src, "  {}", all.join(" + "));
        src.push_str(
            "held : Int ->{IO} Int\nlet held n =\n  Host.raw_stdout_line \"run\"\n  sum n\n",
        );
        let entry = Name::new("Regions.Held", "held");
        // so many lets need more stack than a test has
        let compile = move || {
            let program = lower_source(&src, slice::from_ref(&entry));
            let prepared = native::prepare(&program, &entry).expect("prepare");
            prepared.region_wasm_bytes().len()
        };
        let thread = thread::Builder::new().stack_size(256 << 20).spawn(compile);
        thread.expect("a thread").join().expect("the size")
    };
    let (few, many) = (size(50), size(200));
    assert!(many < 6 * few, "{few} bytes, then {many}");
}

/// The code of a task starts before the timer that ends it.
#[test]
fn a_timeout_ends_a_task_in_native_code() {
    let src = r#"
module Regions.Endless exposing (ended)
import Host
ended : Int ->{IO} (Option Int)
let ended _n =
  Host.raw_stdout_line "run"
  timeout_option 5 (task {
    let mut at = { x = 3; y = 1 }
    while at.x >= 0 do
      at = { ...at; x = (at.x * 3 + at.y) % 1009 }
    at.x
  })
"#;
    let (value, _, _) = run_with_live_clock(src, &Name::new("Regions.Endless", "ended"));
    assert_eq!(value, "None");
}

/// Tasks that wait for their turn do not send the running one to the interpreter.
#[test]
fn a_task_is_native_beside_others() {
    let src = r"
module Regions.Beside exposing (sums)
import List
work : Int -> Int -> Int
let rec work n acc = if n <= 0 then acc else work (n - 1) ((acc * 3 + n) % 1009)
sums : Int ->{IO} Int
let sums n =
  List.sum (parallel_all 4 (List.map (fun k -> task { work 20000 (k + n) }) (List.range 1 20)))
";
    let (value, _, counters) = run_with_live_clock(src, &Name::new("Regions.Beside", "sums"));
    let work = |start| {
        (1..=20_000)
            .rev()
            .fold(start, |acc, n| (acc * 3 + n) % 1009)
    };
    let expected: i64 = (1..20).map(|k| work(k + 1)).sum();
    assert_eq!(value, expected.to_string());
    if native::is_native_regions_enabled() {
        assert!(counters.region_calls >= 19, "{counters:?}");
        assert!(counters.instructions_dispatched < 500_000, "{counters:?}");
    }
}

/// An interruption waits until a child had a chance to register its cleanup,
/// however much its native code does before.
#[test]
fn a_child_registers_its_cleanup_after_native_code() {
    let src = r#"
module Regions.Cleanup exposing (cleaned)
import Fiber
import Host
import List
prepared : Int -> Int
let prepared n = List.length (List.reverse (List.range n 30000)) + n % 7
child : Int ->{IO, Async} Unit
let child n = scope {
  let got = prepared n
  defer { Host.raw_stdout_line "cleaned" }
  Host.raw_stdout_line (show got)
}
cleaned : Int ->{IO, Async} Int
let cleaned n =
  scope s {
    let fiber = Fiber.spawn s (fun _ -> ()) (task { child n })
    Fiber.interrupt fiber
  }
  n
"#;
    let (_, stdout, _) = run_with_live_clock(src, &Name::new("Regions.Cleanup", "cleaned"));
    assert_eq!(stdout, "30000\ncleaned\n");
}

fn run_with_live_clock(src: &str, entry: &Name) -> (String, String, ExecutionCounters) {
    let program = lower_source_with_std(src, slice::from_ref(entry));
    let prepared = native::prepare(&program, entry).expect("prepare");
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &prepared,
        vec![Value::Int(1)],
        200_000_000,
        HostMode::LiveOs,
        RegionBailoutHook::None,
    );
    let ProgramOutcome::Returned(value) = run.report.outcome else {
        panic!("{:?}", run.report.outcome);
    };
    let rendered = render_value(&heap, &value).expect("render");
    heap.drop_value(value).expect("drop");
    heap.finish().expect("no leaks");
    (rendered, run.report.stdout, run.counters)
}
