//! The numbers of executions, which one test takes from a whole process.

#[allow(dead_code)]
mod debugger_support;

use flick_vm::engine::native::is_native_regions_enabled;
use flick_vm::reference::next_execution_id;
use flick_vm::session::{EvalOutcome, ExecutionTier, StepEvalOutcome, VmSession};

use debugger_support::{compile, session, start};

const SRC: &str = "module Main exposing (plain, cells, closures)

import Ref

count : Int -> Int -> Int
let rec count sum i = if i == 0 then sum else count (sum + i) (i - 1)

plain : Unit -> Int
let plain () = count 0 1000

fill : Ref Int -> Int ->{IO} Unit
let rec fill cell i =
  if i > 0 then
    Ref.set cell (Ref.get cell + i)
    fill cell (i - 1)

cells : Unit ->{IO} Int
let cells () =
  let cell = Ref.make 0
  fill cell 1000
  Ref.get cell

apply : (Int -> Int) -> Int -> Int
let apply f x = f x

add : Int -> Int -> Int
let rec add sum i = if i == 0 then sum else add (apply (+ i) sum) (i - 1)

closures : Unit -> Int
let closures () = add 0 1000
";

/// Runs `entry` in steps, and says how many calls native code finished.
fn run(session: &mut VmSession, entry: &str) -> u64 {
    let task = start(session, entry, ExecutionTier::EngineNative);
    loop {
        match session.step_eval(task, 10).expect("a step") {
            StepEvalOutcome::Running { .. } => {}
            StepEvalOutcome::Finished(EvalOutcome::Value { rendered, .. }) => {
                assert_eq!(rendered, "500500", "{entry}");
                let counters = session.last_native_counters().expect("native counters");
                return counters.region_completed;
            }
            StepEvalOutcome::Finished(other) => panic!("{entry}: {other:?}"),
        }
    }
}

#[test]
fn a_process_with_many_executions_keeps_its_native_code() {
    let compiled = compile(SRC);
    let mut early = session(&compiled, ExecutionTier::EngineNative);

    let before = next_execution_id();
    let task = start(&mut early, "plain", ExecutionTier::Engine);
    for _ in 0..100 {
        let outcome = early.step_eval(task, 10).expect("a step");
        assert!(matches!(outcome, StepEvalOutcome::Running { .. }));
    }
    assert!(
        next_execution_id() - before < 10,
        "a step is no execution of its own"
    );
    early.cancel_step_eval(task).expect("the end of the task");
    let expected = ["plain", "cells", "closures"].map(|entry| run(&mut early, entry) > 0);

    while next_execution_id() < 1 << 16 {}
    let mut late = session(&compiled, ExecutionTier::EngineNative);
    let found = ["plain", "cells", "closures"].map(|entry| run(&mut late, entry) > 0);
    if is_native_regions_enabled() {
        assert_eq!(expected, [true; 3]);
        // closures of so late an execution take two blocks
        assert_eq!(found[..2], [true; 2]);
    }
    assert_eq!(early.shutdown(), Ok(()));
    assert_eq!(late.shutdown(), Ok(()));
}
