//! Breakpoints of `machine` blocks, compiled by the plugin that generates
//! their code: a block whose functions it renames has no code to stop in.

use flick_core::ir::memory::Name;
use flick_vm::debug::{
    BreakpointSpec, Decision, InputKind, MachineState, MachineStep, StepMode, StopReason,
};
use flick_vm::reference::HostMode;
use flick_vm::session::{DebugOutcome, ExecutionTier, VmSession};

use super::debugger_support::{
    Compiled, TIERS, advance, compile, finished, locals, session, start, stop,
};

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

/// A condition that raises a defect, and one that asks the machine again.
const NESTED: &str = "module Main exposing (run)

import Effect
import Machine exposing (plugin machine)

machine Fn {
  data { n : Int }
  initial On { n = 0 }
  state On
  event Add Int | Deep Int
  on On + Add k when checked k -> stay { n = data.n + k }
  on On + Deep k when nested k -> stay { n = k }
  otherwise reject
}

checked : Int -> Bool
let checked k = if k == 0 then todo else k > 1

nested : Int -> Bool
let nested k = kept (step initial (if k == 0 then Add 2 else Deep (k - 1))) > 0

kept : Machine.Decision State Command Reason -> Int
let kept = fun
  | Machine.Accepted next _ -> (observe next).n
  | Machine.Rejected _ -> 7

caught : Int -> Int
let caught k = Effect.catch_defect (fun _ -> -1) (task { kept (step initial (Add k)) })

run : Unit -> (Int, Int)
let run () = (caught 0, kept (step initial (Deep 1)))
";

/// Steps that take longer than the turn of a fiber.
const FIBERS: &str = "module Main exposing (run)

import Effect
import Machine exposing (plugin machine)

machine Fn {
  data { n : Int }
  initial On { n = 0 }
  state On
  event Add Int
  on On + Add k when spin (k * 1000) -> stay { n = data.n + k }
  otherwise reject
}

spin : Int -> Bool
let rec spin n = if n <= 0 then true else spin (n - 1)

kept : Machine.Decision State Command Reason -> Int
let kept = fun
  | Machine.Accepted next _ -> (observe next).n
  | Machine.Rejected _ -> 7

asked : Int -> Int
let asked k =
  let decision = step initial (Add k)
  kept decision

run : Unit ->{Async} List Int
let run () = Effect.for_each Effect.Unbounded asked [9, 1, 5]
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
        Some(Decision::Unreadable) => "unreadable".to_owned(),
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
fn a_step_in_a_step_and_one_a_defect_ends_keep_their_stops_apart() {
    let steps = [
        "event Add 0 in On { n = 0 }",
        "event Deep 1 in On { n = 0 }",
        "event Deep 0 in On { n = 0 }",
        "event Add 2 in On { n = 0 }",
        "On { n = 2 } [] [] line 11",
        "On { n = 0 } [] [] line 12",
        "refused GuardFailed line 12",
    ];
    let compiled = compile(NESTED);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        break_at(&mut session, false).expect("a machine");
        let (seen, outcome) = stops(&mut session, &compiled, tier);
        assert_eq!(seen, steps, "{tier:?}");
        assert_eq!(finished(outcome), "(-1, 7)", "{tier:?}");
    }
}

#[test]
fn steps_of_several_fibers_keep_their_decisions_and_their_stepping() {
    let compiled = compile(FIBERS);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        let id = break_at(&mut session, false).expect("a machine");
        let (mut seen, outcome) = stops(&mut session, &compiled, tier);
        assert_eq!(finished(outcome), "[9, 1, 5]", "{tier:?}");
        assert!(
            seen[1].starts_with("event"),
            "the fibers take turns: {seen:?}"
        );
        seen.sort();
        let decided = [1, 5, 9].map(|n| format!("On {{ n = {n} }} [] [] line 11"));
        let asked = [1, 5, 9].map(|n| format!("event Add {n} in On {{ n = 0 }}"));
        assert_eq!(seen, [decided, asked].concat(), "{tier:?}");

        let task = start(&mut session, "run", tier);
        let (_, first) = stop(&mut session, task, StepMode::Continue);
        assert!(session.remove_breakpoint(id));
        assert_eq!(first.frames[1].function, "Main.asked");
        let (_, next) = stop(&mut session, task, StepMode::Over);
        assert_eq!(next.frames[0].function, "Main.asked", "{tier:?}");
        let locals = locals(&next).concat();
        assert!(
            locals.contains("decision = Accepted (State$Make On { n = 9 })"),
            "{tier:?}: the fiber it began in: {locals}"
        );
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
fn a_step_from_the_decision_of_a_chart_passes_the_machine_package() {
    let compiled = compile(DESK);
    for tier in TIERS {
        for (mode, line, deleted) in [
            (StepMode::Over, 41, false),
            (StepMode::Into, 41, false),
            (StepMode::Out, 39, false),
            (StepMode::Over, 41, true),
        ] {
            let mut session = session(&compiled, tier);
            let id = break_at(&mut session, false).expect("a machine");
            let task = start(&mut session, "run", tier);
            for step in &DESK_STEPS[..10] {
                let (reason, _) = stop(&mut session, task, StepMode::Continue);
                let StopReason::Machine { step: at, .. } = reason else {
                    panic!("{reason:?}");
                };
                assert_eq!(told(&compiled, &at), *step);
            }
            let (reason, _) = stop(&mut session, task, mode);
            let StopReason::Machine { step, .. } = reason else {
                panic!("the internal event it raised is next: {reason:?}");
            };
            assert_eq!(told(&compiled, &step), DESK_STEPS[10]);
            stop(&mut session, task, StepMode::Over);
            if deleted {
                assert!(session.remove_breakpoint(id));
            }
            let (reason, snapshot) = stop(&mut session, task, mode);
            assert_eq!(reason, StopReason::Step);
            let frame = &snapshot.frames[0];
            assert_eq!(
                (frame.function.as_str(), compiled.frame_line(frame)),
                ("Main.after", line),
                "{tier:?} {mode:?}"
            );
        }
    }
}

#[test]
fn a_step_into_from_a_decision_enters_what_the_machine_package_calls() {
    let compiled = compile(
        "module Main exposing (run)

import Machine exposing (plugin machine)

machine Count {
  initial On
  state On
  event Tick Int
  command Beep Int
  on On + Tick k -> stay emit Beep k
  otherwise reject
}

change : Command -> Int
let change = fun
  | Beep k ->
    let twice = k * 2
    twice + 1

run : Unit -> Int
let run () =
  let other = Machine.map_command change model
  let got = Machine.step other initial (Tick 3)
  match got with
  | Machine.Accepted _ [n] -> n
  | _ -> 0
",
    );
    for tier in TIERS {
        for (mode, at) in [
            (StepMode::Into, ("Main.change", 17)),
            (StepMode::Over, ("Main.run", 24)),
        ] {
            let mut session = session(&compiled, tier);
            break_at(&mut session, false).expect("a machine");
            let task = start(&mut session, "run", tier);
            stop(&mut session, task, StepMode::Continue);
            stop(&mut session, task, StepMode::Over);
            let mut frame = stop(&mut session, task, mode).1.frames.remove(0);
            // The package maps the commands with a function of `List`.
            while frame.function.starts_with("List.") {
                frame = stop(&mut session, task, mode).1.frames.remove(0);
            }
            let stopped = (frame.function.as_str(), compiled.frame_line(&frame));
            assert_eq!(stopped, at, "{tier:?} {mode:?}");
        }
    }
}

#[test]
fn a_machine_without_code_to_stop_in_is_refused() {
    let own_step = "module Main exposing (step)

import Machine exposing (Decision(..), Refusal(..))

step : Int -> Int -> Decision Int Int Int
let step state input = if input > 0 then Accepted (state + input) [] else Rejected (Denied input)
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
    for local in compiled.program.debug.locals.values_mut() {
        local.ty = None;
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
