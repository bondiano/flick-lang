//! Breakpoints of `machine` blocks, compiled by the plugin that generates
//! their code: a block whose functions it renames has no code to stop in.

use flick_core::ir::memory::Name;
use flick_vm::debug::{
    BreakpointSpec, Decision, InputKind, MachineState, MachineStep, StepMode, StopReason,
};
use flick_vm::reference::HostMode;
use flick_vm::session::{DebugOutcome, ExecutionTier, VmSession};

use super::debugger_support::{Compiled, TIERS, advance, compile, finished, session, start, stop};

/// Nested states with work on entering them, a condition, a refusal with a
/// reason, a re-entry, and an internal event the states around take.
const DESK: &str = r#"module Main exposing (run)

import List
import Machine exposing (plugin machine)

machine Desk {
  data { bytes : Int }
  limits { queue = 2; microsteps = 3 }
  initial Open { bytes = 0 }
  terminal Closed
  event Close | Save | Refresh | Add Int
  internal Saved Int
  command Flush | Keep Int
  reason Busy

  state Open {
    initial Clean
    state Clean
    state Dirty {
      entry emit Flush
    }
    on Clean + Add n when n > 0 -> Dirty { bytes = data.bytes + n }
    on Dirty + Refresh -> reenter Dirty
    on Dirty + Close -> reject Busy
  }
  on Open + Save -> stay raise Saved data.bytes
  on Open + Saved n -> reenter Open emit Keep n
  on Open + Close -> Closed
  otherwise reject
}

told : Command -> String
let told command = match command with
  | Flush -> "flush "
  | Keep n -> "keep " ++ show n ++ " "

/// The state after the event, and every command so far.
after : Event -> (State, String) -> (State, String)
let after event (state, so_far) = match step state event with
  | Machine.Accepted next commands ->
    (next, List.fold_left (fun all command -> all ++ told command) so_far commands)
  | Machine.Rejected _ -> (state, so_far)

run : Unit -> String
let run () =
  let first = (initial, "") |> after (Add 0) |> after (Add 3) |> after Refresh |> after Close
  let (state, commands) = first |> after Save |> after Close |> after Save
  commands ++ show (observe state).bytes
"#;

/// One line for each stop of `run`, the same on both tiers.
const DESK_STEPS: [&str; 16] = [
    "event Add 0 in Open Clean { bytes = 0 }",
    "refused GuardFailed line 22",
    "event Add 3 in Open Clean { bytes = 0 }",
    "Open Dirty { bytes = 3 } [Flush] [] line 22",
    "event Refresh in Open Dirty { bytes = 3 }",
    "Open Dirty { bytes = 3 } [Flush] [] line 23",
    "event Close in Open Dirty { bytes = 3 }",
    "refused Denied Busy line 24",
    "event Save in Open Dirty { bytes = 3 }",
    "Open Dirty { bytes = 3 } [] [Saved 3] line 26",
    "internal Saved 3 in Open Dirty { bytes = 3 }",
    "Open Clean { bytes = 3 } [Keep 3] [] line 27",
    "event Close in Open Clean { bytes = 3 }",
    "Closed { bytes = 3 } [] [] line 28",
    "event Save in Closed { bytes = 3 }",
    "refused Terminal no rule",
];

/// Flat states without data or completions: `step` itself decides.
const DOOR: &str = "module Main exposing (run)

import Machine exposing (plugin machine)

machine Door {
  initial Shut
  state Shut | Ajar
  event Push | Pull
  reason Stuck
  on Shut + Push -> Ajar
  on Shut + Pull -> reject Stuck
  on Ajar + Pull -> Shut
  otherwise reject
}

after : Event -> State -> State
let after event state = match step state event with
  | Machine.Accepted next _ -> next
  | Machine.Rejected _ -> state

run : Unit -> Bool
let run () =
  let state = initial |> after Pull |> after Push |> after Push |> after Pull
  observe state == observe initial
";

const DOOR_STEPS: [&str; 8] = [
    "event Pull in Shut nothing",
    "refused Denied Stuck line 11",
    "event Push in Shut nothing",
    "Ajar nothing [] [] line 10",
    "event Push in Ajar nothing",
    "refused Unhandled no rule",
    "event Pull in Ajar nothing",
    "Shut nothing [] [] line 12",
];

/// A command that answers with a completion.
const UPLOAD: &str = "module Main exposing (run)

import Machine exposing (plugin machine)

machine Upload {
  data { bytes : Int }
  initial Writing { bytes = 0 }
  state Writing | Publishing
  terminal Published
  event Append Int | Publish
  command Audit | Commit Int
  completion Commit =
    | Confirmed
    | Refused
  reason Pending
  on Writing + Append n
    when n > 0 -> stay { bytes = data.bytes + n }
  on Writing + Publish -> Publishing emit Audit emit Commit data.bytes
  on Publishing + Confirmed -> Published
  on Publishing + Refused -> Writing
  otherwise reject
}

kept : State -> Machine.Decision State Command Reason -> State
let kept state decision = match decision with
  | Machine.Accepted next _ -> next
  | Machine.Rejected _ -> state

run : Unit -> Int
let run () =
  let state = kept initial (step initial (Append 0))
  let state = kept state (step state (Append 3))
  let state = kept state (step state Publish)
  let state = kept state (complete state Refused)
  (observe state).bytes
";

/// One line per stop.
fn told(compiled: &Compiled, step: &MachineStep) -> String {
    assert_eq!(step.machine, Name::new("Main", "State$machine"));
    let state = |state: &MachineState| {
        let data = state.data.as_deref().unwrap_or("nothing");
        format!("{} {data}", state.phase)
    };
    let line = step.rule.map_or_else(
        || "no rule".to_owned(),
        |rule| format!("line {}", compiled.line(rule)),
    );
    match &step.decision {
        None => {
            let kind = match step.kind {
                InputKind::Event => "event",
                InputKind::Completion => "completion",
                InputKind::Internal => "internal",
            };
            assert_eq!(step.rule, None, "no rule has run");
            let from = step.state.as_ref().map(state);
            format!("{kind} {} in {}", step.input, from.unwrap_or_default())
        }
        Some(Decision::Accepted {
            state: next,
            commands,
            raised,
        }) => {
            let (commands, raised) = (commands.join(", "), raised.join(", "));
            format!("{} [{commands}] [{raised}] {line}", state(next))
        }
        Some(Decision::Refused { reason }) => format!("refused {reason} {line}"),
    }
}

fn break_at(session: &mut VmSession, refused: bool) -> Result<u32, String> {
    let module = "Main".to_owned();
    let spec = BreakpointSpec::Machine { module, refused };
    session.add_breakpoint(spec).map(|breakpoint| breakpoint.id)
}

/// Every stop of `run` with the breakpoints of `session`, and its outcome.
fn stops(
    session: &mut VmSession,
    compiled: &Compiled,
    tier: ExecutionTier,
) -> (Vec<String>, DebugOutcome) {
    let task = start(session, "run", tier);
    let mut told_at = Vec::new();
    loop {
        match advance(session, task, StepMode::Continue) {
            DebugOutcome::Stopped(StopReason::Machine { step, .. }) => {
                told_at.push(told(compiled, &step));
            }
            outcome => return (told_at, outcome),
        }
    }
}

#[test]
fn each_step_of_a_chart_stops_before_and_after_its_decision() {
    let compiled = compile(DESK);
    for tier in [
        ExecutionTier::Reference,
        ExecutionTier::Engine,
        ExecutionTier::EngineNative,
    ] {
        let mut session = session(&compiled, tier);
        let (none, plain) = stops(&mut session, &compiled, tier);
        assert_eq!(none, [""; 0]);
        assert_eq!(
            finished(plain.clone()),
            "\"flush flush keep 3 3\"",
            "{tier:?}"
        );

        let id = break_at(&mut session, false).expect("a machine");
        let (seen, outcome) = stops(&mut session, &compiled, tier);
        assert_eq!(seen, DESK_STEPS, "{tier:?}");
        assert_eq!(outcome, plain, "stops change neither result nor output");

        assert!(session.remove_breakpoint(id));
        break_at(&mut session, true).expect("a machine");
        let (seen, outcome) = stops(&mut session, &compiled, tier);
        let refusals = DESK_STEPS.iter().filter(|step| step.starts_with("refused"));
        assert!(seen.iter().eq(refusals), "{tier:?}: {seen:?}");
        assert_eq!(outcome, plain);
    }
}

#[test]
fn a_flat_block_stops_in_the_function_that_decides() {
    let upload = [
        "event Append 0 in Writing { bytes = 0 }",
        "refused GuardFailed line 16",
        "event Append 3 in Writing { bytes = 0 }",
        "Writing { bytes = 3 } [] [] line 16",
        "event Publish in Writing { bytes = 3 }",
        "Publishing { bytes = 3 } [Audit, Commit 3] [] line 18",
        "completion Refused in Publishing { bytes = 3 }",
        "Writing { bytes = 3 } [] [] line 20",
    ];
    for (source, steps, value) in [(DOOR, &DOOR_STEPS[..], "true"), (UPLOAD, &upload[..], "3")] {
        let compiled = compile(source);
        for tier in TIERS {
            let mut session = session(&compiled, tier);
            break_at(&mut session, false).expect("a machine");
            let (seen, outcome) = stops(&mut session, &compiled, tier);
            assert_eq!(seen, steps, "{tier:?}");
            assert_eq!(finished(outcome), value, "{tier:?}");
        }
    }
}

#[test]
fn next_and_finish_lead_to_the_decision_and_step_into_the_rules() {
    let compiled = compile(DOOR);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        let id = break_at(&mut session, false).expect("a machine");
        let task = start(&mut session, "run", tier);
        let at = |session: &mut VmSession, mode| {
            let (reason, snapshot) = stop(session, task, mode);
            if let StopReason::Machine { step, .. } = reason {
                return told(&compiled, &step);
            }
            let frame = &snapshot.frames[0];
            format!("{} {}", frame.function, compiled.frame_line(frame))
        };
        assert_eq!(at(&mut session, StepMode::Continue), DOOR_STEPS[0]);
        assert_eq!(at(&mut session, StepMode::Over), DOOR_STEPS[1]);
        assert_eq!(
            at(&mut session, StepMode::Over),
            "Main.after 17",
            "from the decision a step goes on in the code that asked"
        );
        assert_eq!(at(&mut session, StepMode::Continue), DOOR_STEPS[2]);
        assert_eq!(at(&mut session, StepMode::Into), "Main.step 10");
        assert_eq!(at(&mut session, StepMode::Out), DOOR_STEPS[3]);
        assert_eq!(at(&mut session, StepMode::Continue), DOOR_STEPS[4]);
        assert!(session.remove_breakpoint(id));
        assert_eq!(at(&mut session, StepMode::Out), "Main.after 17");
    }
}

#[test]
fn a_machine_without_code_to_stop_in_is_refused() {
    let own_step = "module Main exposing (step)

step : Int -> Int -> Int
let step state input = state + input
";
    let decides = Err("no code in `Main` decides the steps of a machine".to_owned());
    let mut plain = session(&compile(own_step), ExecutionTier::Reference);
    assert_eq!(break_at(&mut plain, false), decides);

    let mut compiled = compile(DOOR);
    let image = session(&compiled, ExecutionTier::Reference)
        .save_image(None)
        .expect("an image");
    let mut nameless = VmSession::with_host_mode(HostMode::Deterministic);
    nameless.load_image(&image).expect("load the image");
    assert_eq!(
        break_at(&mut nameless, false),
        Err("the code of `Main` has no debug names".to_owned())
    );

    for function in compiled.program.debug.functions.values_mut() {
        function.result = None;
    }
    let mut untyped = session(&compiled, ExecutionTier::Reference);
    assert!(
        break_at(&mut untyped, false).is_ok(),
        "as from the browser's compiler"
    );

    (compiled.program.debug.functions).retain(|_, f| f.name.name != "step");
    let mut removed = session(&compiled, ExecutionTier::Reference);
    assert_eq!(break_at(&mut removed, false), decides);
}
