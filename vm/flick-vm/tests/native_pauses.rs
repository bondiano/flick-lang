//! Tasks that pause in the middle of native code: a definition the code calls is
//! swapped, or a debugger is attached.

#[allow(dead_code)]
mod debugger_support;

use std::thread;
use std::time::Duration;

use flick_core::ir::memory::Name;
use flick_vm::debug::{StepMode, StopReason};
use flick_vm::engine::native::{RegionBailoutKind, is_native_regions_enabled};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, StepTaskId, SwapBinding, SwapDefinitionsRequest,
    VmSession,
};

use debugger_support::{
    Compiled, advance, compile, finished, line_breakpoint, locals, session, start, stop,
};

const TIER: ExecutionTier = ExecutionTier::EngineNative;

/// More than native code does in one step.
const TURNS: i32 = 5_000_000;

const SRC: &str = "module Main exposing (weight, total, run)

weight : Int -> Int
let weight i = if i < 0 then 0 else 1

total : Int -> Int -> Int
let rec total sum i =
  if i == 5000000 then sum
  else total (sum + weight i) (i + 1)

run : Unit -> Int
let run () = total 0 0
";

/// `run`, stopped somewhere in `total`.
fn paused() -> (Compiled, VmSession, StepTaskId) {
    let compiled = compile(SRC);
    let mut session = session(&compiled, TIER);
    let task = start(&mut session, "run", TIER);
    let outcome = session.step_eval(task, 2_000).expect("a step");
    assert!(
        matches!(outcome, StepEvalOutcome::Running { .. }),
        "{outcome:?}"
    );
    (compiled, session, task)
}

#[test]
fn a_task_goes_on_in_new_native_code_after_a_swap() {
    if !is_native_regions_enabled() {
        return;
    }
    let (_, mut session, task) = paused();
    let new = compile(&SRC.replace("else 1", "else 2"));
    let binding = SwapBinding {
        name: Name::new("Main", "weight"),
        new_scheme: None,
    };
    let request = SwapDefinitionsRequest::new(new.program, vec![binding]);
    session.swap_definitions(request).expect("the swap");
    // so small steps that the compiler is ready long before the end
    let sum = loop {
        match session.step_eval(task, 1_000).expect("a step") {
            StepEvalOutcome::Running { .. } => thread::sleep(Duration::from_millis(1)),
            StepEvalOutcome::Finished(EvalOutcome::Value { rendered, .. }) => break rendered,
            StepEvalOutcome::Finished(other) => panic!("{other:?}"),
        }
    };
    let sum: i32 = sum.parse().expect("a number");
    assert!(
        (TURNS + 1..2 * TURNS).contains(&sum),
        "{sum} has turns of both"
    );
    let counters = session.last_native_counters().expect("native counters");
    // each step ends in native code, the one before the swap too
    let left = counters
        .region_bailouts_by_kind
        .get(&RegionBailoutKind::Left);
    assert!(left.is_some_and(|&count| count > 1), "{counters:?}");

    let task = start(&mut session, "run", TIER);
    let after = finished(advance(&mut session, task, StepMode::Continue));
    assert_eq!(after, (2 * TURNS).to_string());
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn a_breakpoint_set_during_a_pause_stops_in_the_same_loop() {
    if !is_native_regions_enabled() {
        return;
    }
    let (compiled, mut session, task) = paused();
    let id = line_breakpoint(&mut session, &compiled, 9);
    let (reason, snapshot) = stop(&mut session, task, StepMode::Continue);
    assert_eq!(reason, StopReason::Breakpoint(id));
    let seen = locals(&snapshot);
    let number = |name: &str| -> i32 {
        let start = format!("{name} = ");
        let found = seen.iter().find_map(|local| local.strip_prefix(&start));
        let number = found.and_then(|text| text.split(' ').next()?.parse().ok());
        number.unwrap_or_else(|| panic!("{name} in {seen:?}"))
    };
    assert!((1..TURNS).contains(&number("i")), "{seen:?}");
    assert_eq!(number("sum"), number("i"));

    // the call in this line would run natively without the debugger
    let (reason, snapshot) = stop(&mut session, task, StepMode::Into);
    assert_eq!(reason, StopReason::Step);
    assert_eq!(snapshot.frames[0].function, "Main.weight");

    assert!(session.remove_breakpoint(id));
    let value = finished(advance(&mut session, task, StepMode::Continue));
    assert_eq!(value, TURNS.to_string());
    assert_eq!(session.shutdown(), Ok(()));
}
