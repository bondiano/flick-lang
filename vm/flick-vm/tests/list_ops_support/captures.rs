//! An escaped list must reach the callback even under release list fusion.

use std::path::PathBuf;
use std::slice;
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{DebugInfo, ListCallbackIntrinsic, Name, Program};
use flick_core::project;
use flick_core::repl::memory_lower::lower_compilation_for_vm_run;
use flick_core::source::SourceMap;
use flick_vm::engine::{
    self, EngineMetrics, Prepared,
    opcode::Instr,
    stepper::{EngineStepResult, SuspendedEngine},
};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Value};

use super::MemHost;

const FUEL: u64 = 100_000_000;
const SOURCE: &str = r"
module Capture exposing (lookup, plain, broken, two, changed)

import Int
import List
import Option

lookup : Int -> Int
let lookup n =
  let table = List.range 0 1024
  let indices = List.set 0 0 (List.range 0 n)
  List.fold_left (fun acc i -> acc + Option.with_default 0 (List.at (i % 1024) table)) 0 indices

plain : Int -> Int
let plain n =
  let indices = List.set 0 0 (List.range 0 n)
  List.fold_left (fun acc i -> acc + (i % 1024)) 0 indices

broken : Int -> Int
let broken n =
  let table = List.range 0 1024
  let indices = List.set 0 0 (List.range 0 n)
  List.fold_left (fun acc i ->
    let x = Option.with_default 0 (List.at i table)
    if i == 17 then Int.unsafe_div x (i - 17) else acc + x) 0 indices

changed : Int -> Int
let changed n =
  let table = List.range 0 64
  let indices = List.set 0 0 (List.range 0 n)
  List.fold_left (fun acc i ->
    let edited = List.set i 99 table
    acc + Option.with_default 0 (List.at ((i + 63) % 64) edited)) 0 indices

two : Int -> Int
let two n =
  let a = List.range 0 n
  let b = List.range 1 (n + 1)
  let indices = List.set 0 0 (List.range 0 n)
  List.fold_left (fun acc i ->
    acc + Option.with_default 0 (List.at i a) + Option.with_default 0 (List.at i b)) 0 indices
";

fn prepare(name: &str) -> (Program, Name, Prepared) {
    let entry = Name::new("Capture", name);
    let (diags, comp) = project::compile(
        &MemHost(SOURCE),
        &mut SourceMap::default(),
        None,
        &[PathBuf::from("/ListOpsNative.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "{diags:?}"
    );
    let program = lower_compilation_for_vm_run(&comp, slice::from_ref(&entry), true, false)
        .expect("lower fold")
        .program;
    let prep = engine::prepare(&program, &entry).expect("prepare fold");
    assert!(
        prep.functions
            .iter()
            .flat_map(|f| &f.instructions)
            .any(|i| matches!(
                i,
                Instr::ListCb {
                    op: ListCallbackIntrinsic::Fold,
                    ..
                }
            )),
        "range fusion removed the callback"
    );
    if name == "lookup" {
        assert!(prep.binary_closures.iter().any(|(&(_, captures), &code)| {
            let f = &prep.functions[code];
            captures == 1
                && f.instructions
                    .iter()
                    .any(|i| matches!(i, Instr::ListGetBranch { list, .. } if *list == f.params[0]))
        }));
    }
    (program, entry, prep)
}

fn check(mut heap: Heap, outcome: ProgramOutcome, expected: i32) {
    assert!(
        matches!(outcome, ProgramOutcome::Returned(Value::Int(v)) if v == expected),
        "expected {expected}, got {outcome:?}"
    );
    outcome.release(&mut heap).expect("release return value");
    heap.finish().expect("no leaked values");
}

fn measured(prep: &Prepared, n: i32, expected: i32) -> EngineMetrics {
    let mut heap = Heap::new();
    let (report, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prep,
        vec![Value::Int(n)],
        FUEL,
        HostMode::Deterministic,
    );
    check(heap, report.outcome, expected);
    metrics
}

fn run(prep: &Prepared, n: i32, expected: i32) -> (u128, usize, usize) {
    let mut heap = Heap::new();
    let args = vec![Value::Int(n)];
    let start = Instant::now();
    let report =
        engine::execute_prepared_outcome(&mut heap, prep, args, FUEL, HostMode::Deterministic);
    let ns = start.elapsed().as_nanos();
    let stats = heap.stats();
    check(heap, report.outcome, expected);
    (ns, stats.dups, stats.drops)
}

#[test]
fn fold_moves_the_table_between_reads() {
    let (program, entry, prep) = prepare("lookup");
    let mut heap = Heap::new();
    let reference = reference::execute_program_outcome(
        &mut heap,
        &program,
        &entry,
        vec![Value::Int(2048)],
        FUEL,
    );
    check(heap, reference.outcome, 1_047_552);
    let (_, short_dups, short_drops) = run(&prep, 16, 120);
    let (_, long_dups, long_drops) = run(&prep, 2048, 1_047_552);
    assert_eq!((long_dups, long_drops), (short_dups, short_drops));
    let short = measured(&prep, 16, 120);
    let long = measured(&prep, 2048, 1_047_552);
    assert!(long.dispatches > short.dispatches + 2032);
    // The accumulator, index and table items are immediate integers. Extra
    // iterations should not need another reference to the captured list.
    assert_eq!(long.heap_dups, short.heap_dups);
    assert_eq!(long.heap_drops, short.heap_drops);
}

#[test]
fn fold_does_not_substitute_an_edited_list_or_one_of_two_captures() {
    // At i > 0 the previous edit must have disappeared. Reading the
    // previous iteration's list would return 99 instead of i - 1.
    let (_, _, changed) = prepare("changed");
    run(&changed, 64, 2016);
    measured(&changed, 64, 2016);
    let (_, _, two) = prepare("two");
    run(&two, 64, 4096);
    measured(&two, 64, 4096);
}

#[test]
fn fold_releases_the_table_on_error_and_cancellation() {
    let (_, _, broken) = prepare("broken");
    let mut heap = Heap::new();
    let report = engine::execute_prepared_outcome(
        &mut heap,
        &broken,
        vec![Value::Int(64)],
        FUEL,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Failed(cause) = &report.outcome else {
        panic!("expected division by zero, got {:?}", report.outcome);
    };
    assert!(matches!(
        heap.cause_error(cause).expect("read the failure"),
        Error::IntDivisionByZero { remainder: false }
    ));
    report.outcome.release(&mut heap).expect("release failure");
    heap.finish().expect("no leak on failure");

    let (_, entry, prep) = prepare("lookup");
    let mut heap = Heap::new();
    let mut state = reference::SessionPersistentState::default();
    let mut run = SuspendedEngine::start(
        &mut heap,
        prep.clone(),
        reference::next_execution_id(),
        &mut state,
        &entry,
        vec![Value::Int(64)],
        FUEL,
        HostMode::Deterministic,
    )
    .expect("start the stepper");
    // Stop immediately after the second lookup, while the callback still owns its state.
    let debug = DebugInfo::default();
    let mut reads = 0;
    for _ in 0..400 {
        let snapshot = run.debug_snapshot(&heap, &debug, 0, true);
        let next = snapshot.frames.first().map(|f| f.next_pc);
        if snapshot
            .instructions
            .iter()
            .any(|(pc, instr)| Some(*pc) == next && instr.contains("list_get_branch"))
        {
            reads += 1;
        }
        assert!(matches!(
            run.step_n(&mut heap, &mut state, 1),
            EngineStepResult::Running { .. }
        ));
        if reads == 2 {
            break;
        }
    }
    assert_eq!(reads, 2);
    let used = FUEL
        - run
            .debug_snapshot(&heap, &debug, 0, true)
            .fuel
            .expect("metered execution");
    run.abort(&mut heap).expect("abort fold");
    reference::shutdown_persistent_state(&mut heap, &mut state).expect("release session");
    heap.finish().expect("no leak on abort");

    for fuel in (used - 1)..=(used + 10) {
        let mut heap = Heap::new();
        let report = engine::execute_prepared_outcome(
            &mut heap,
            &prep,
            vec![Value::Int(64)],
            fuel,
            HostMode::Deterministic,
        );
        assert!(
            matches!(report.outcome, ProgramOutcome::Fault(Error::OutOfFuel)),
            "fuel={fuel}: {:?}",
            report.outcome
        );
        report
            .outcome
            .release(&mut heap)
            .expect("release fuel fault");
        heap.finish().expect("no leak on fuel exhaustion");
    }
}

#[test]
#[ignore = "release benchmark for interpreted callbacks"]
fn measure_fold_captures() {
    for name in ["lookup", "plain"] {
        let (program, entry, prep) = prepare(name);
        for n in [1024, 16_384, 65_536] {
            let expected = (0..n).map(|i| i % 1024).sum::<i32>();
            let mut heap = Heap::new();
            let report = reference::execute_program_outcome(
                &mut heap,
                &program,
                &entry,
                vec![Value::Int(n)],
                FUEL,
            );
            check(heap, report.outcome, expected);
            let metrics = measured(&prep, n, expected);
            for _ in 0..5 {
                run(&prep, n, expected);
            }
            let mut times = [0; 21];
            for time in &mut times {
                let (ns, dups, drops) = run(&prep, n, expected);
                assert_eq!(
                    u64::try_from(dups).expect("dup count fits u64"),
                    metrics.heap_dups
                );
                assert_eq!(
                    u64::try_from(drops).expect("drop count fits u64"),
                    metrics.heap_drops
                );
                *time = ns;
            }
            times.sort_unstable();
            eprintln!(
                "{name} n={n} sum={expected} dups={} drops={} median_ns={}",
                metrics.heap_dups, metrics.heap_drops, times[10]
            );
        }
    }
}
