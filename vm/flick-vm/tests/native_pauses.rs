//! Tasks that pause in the middle of native code: a definition the code calls is
//! swapped, or a debugger is attached.

mod debugger_support;

use std::thread;
use std::time::Duration;

use flick_core::ir::memory::Name;
use flick_vm::debug::{StepMode, StopReason};
use flick_vm::engine::native::is_native_regions_enabled;
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, StepTaskId, SwapBinding, SwapDefinitionsRequest,
    VmSession,
};

use debugger_support::{
    Compiled, advance, compile, finished, line_breakpoint, locals, session, start, stop,
};

const TIERS: [ExecutionTier; 2] = [ExecutionTier::Engine, ExecutionTier::EngineNative];

/// More than native code does at a time while a task is stepped.
const TURNS: i32 = 600_000;

const SRC: &str = "module Main exposing (weight, total, run)

weight : Int -> Int
let weight i = if i < 0 then 0 else 1

total : Int -> Int -> Int
let rec total sum i =
  if i == 600000 then sum
  else total (sum + weight i) (i + 1)

run : Unit -> Int
let run () = total 0 0
";

/// `run`, stopped somewhere in `total`.
fn paused(tier: ExecutionTier) -> (Compiled, VmSession, StepTaskId) {
    let compiled = compile(SRC);
    let mut session = session(&compiled, tier);
    let task = start(&mut session, "run", tier);
    let outcome = session.step_eval(task, 2_000).expect("a step");
    assert!(
        matches!(outcome, StepEvalOutcome::Running { .. }),
        "{outcome:?}"
    );
    (compiled, session, task)
}

/// Goes on in steps so small that the compiler is ready long before the end.
fn finish_slowly(session: &mut VmSession, task: StepTaskId) -> String {
    loop {
        match session.step_eval(task, 2_000).expect("a step") {
            StepEvalOutcome::Running { .. } => thread::sleep(Duration::from_millis(1)),
            StepEvalOutcome::Finished(EvalOutcome::Value { rendered, .. }) => return rendered,
            StepEvalOutcome::Finished(other) => panic!("{other:?}"),
        }
    }
}

#[test]
fn a_task_goes_on_in_new_native_code_after_a_swap() {
    for tier in TIERS {
        let is_native = tier == ExecutionTier::EngineNative && is_native_regions_enabled();
        let (_, mut session, task) = paused(tier);
        let new = compile(&SRC.replace("else 1", "else 2"));
        let binding = SwapBinding {
            name: Name::new("Main", "weight"),
            new_scheme: None,
        };
        let request = SwapDefinitionsRequest::new(new.program, vec![binding]);
        session.swap_definitions(request).expect("the swap");
        let sum = if is_native {
            finish_slowly(&mut session, task)
        } else {
            finished(advance(&mut session, task, StepMode::Continue))
        };
        let sum: i32 = sum.parse().expect("a number");
        assert!(
            (TURNS + 1..2 * TURNS).contains(&sum),
            "{tier:?}: {sum} has turns of both"
        );
        if is_native {
            let counters = session.last_native_counters().expect("native counters");
            // one of them was before the swap
            assert!(counters.region_calls > 1, "{counters:?}");
        }

        let task = start(&mut session, "run", tier);
        let after = finished(advance(&mut session, task, StepMode::Continue));
        assert_eq!(after, (2 * TURNS).to_string(), "{tier:?}");
        assert_eq!(session.shutdown(), Ok(()), "{tier:?}");
    }
}

#[test]
fn a_breakpoint_set_during_a_pause_stops_in_the_same_loop() {
    for tier in TIERS {
        let (compiled, mut session, task) = paused(tier);
        let id = line_breakpoint(&mut session, &compiled, 9);
        let (reason, snapshot) = stop(&mut session, task, StepMode::Continue);
        assert_eq!(reason, StopReason::Breakpoint(id));
        let seen = locals(&snapshot);
        let turn = |name: &str| -> i32 {
            let start = format!("{name} = ");
            let found = seen.iter().find_map(|local| local.strip_prefix(&start));
            let (number, _) = found
                .unwrap_or_else(|| panic!("{seen:?}"))
                .split_once(' ')
                .expect("a type");
            number.parse().expect("a number")
        };
        assert!((1..TURNS).contains(&turn("i")), "{tier:?}: {seen:?}");
        assert_eq!(turn("sum"), turn("i"), "{tier:?}");

        // the call in this line would run natively without the debugger
        let (reason, snapshot) = stop(&mut session, task, StepMode::Into);
        assert_eq!(reason, StopReason::Step);
        assert_eq!(snapshot.frames[0].function, "Main.weight", "{tier:?}");

        // native code goes on from here
        assert!(session.remove_breakpoint(id));
        let value = finished(advance(&mut session, task, StepMode::Continue));
        assert_eq!(value, TURNS.to_string(), "{tier:?}");
        assert_eq!(session.shutdown(), Ok(()), "{tier:?}");
    }
}
