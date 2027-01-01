//! The VM debugger core on every tier: line and function breakpoints,
//! stepping through handlers, typed frames, break-on-failure before
//! finalizers, native regions bailing out under a breakpoint, the steps of
//! `machine` blocks, and the control of a program over the attach protocol.

#[cfg(feature = "native-host")]
#[path = "debugger/attach_client.rs"]
mod attach_client;
#[cfg(feature = "native-host")]
#[path = "debugger/attach_peers.rs"]
mod attach_peers;
#[cfg(feature = "native-host")]
#[path = "debugger/attached.rs"]
mod attached;
mod debugger_support;
#[path = "debugger/fibers.rs"]
mod fibers;
#[path = "debugger/machines.rs"]
mod machines;

use flick_core::ir::memory::Name;
use flick_vm::debug::{BreakpointSpec, DebugValue, StepMode, StopReason};
use flick_vm::engine::native::is_native_regions_enabled;
use flick_vm::reference::HostMode;
use flick_vm::session::{DebugOutcome, EvalOutcome, ExecutionTier, StepOutcome, VmSession};

use debugger_support::{
    TIERS, advance, compile, finished, line_breakpoint, locals, session, start, stop,
};

const FACT: &str = "module Main exposing (run)

fact : Int -> Int
let fact n =
  if n <= 1 then 1
  else n * fact (n - 1)

run : Unit -> Int
let run () = fact 3
";

#[test]
fn a_line_breakpoint_in_a_recursive_function_stops_at_each_call() {
    let compiled = compile(FACT);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        let id = line_breakpoint(&mut session, &compiled, 5);
        let task = start(&mut session, "run", tier);
        for n in [3, 2, 1] {
            let (reason, snapshot) = stop(&mut session, task, StepMode::Continue);
            assert_eq!(reason, StopReason::Breakpoint(id), "{tier:?}");
            let fact: Vec<_> = (snapshot.frames.iter())
                .filter(|frame| frame.function == "Main.fact" && !frame.helper)
                .collect();
            assert_eq!(fact.len(), 4 - n, "{tier:?}: one frame per call");
            assert_eq!(locals(&snapshot), [format!("n = {n} : Int")], "{tier:?}");
            assert_eq!(compiled.frame_line(fact[0]), 5, "{tier:?}");
            for (caller, m) in fact[1..].iter().zip((n + 1)..) {
                assert_eq!(compiled.frame_line(caller), 6, "{tier:?}: the call");
                let n = &caller.locals[0];
                assert_eq!(n.describe(), format!("n = {m} : Int"), "{tier:?}");
            }
        }
        assert_eq!(
            finished(advance(&mut session, task, StepMode::Continue)),
            "6"
        );
    }
}

#[test]
fn a_function_breakpoint_stops_on_entry_and_out_returns_to_the_caller() {
    let compiled = compile(FACT);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        let fact = BreakpointSpec::Function(Name::new("Main", "fact"));
        let id = session.add_breakpoint(fact).expect("a function").id;
        let task = start(&mut session, "run", tier);
        let (reason, snapshot) = stop(&mut session, task, StepMode::Continue);
        assert_eq!(reason, StopReason::Breakpoint(id));
        assert_eq!(locals(&snapshot), ["n = 3 : Int"], "{tier:?}");
        assert!(session.remove_breakpoint(id));
        let (reason, snapshot) = stop(&mut session, task, StepMode::Into);
        assert_eq!(
            (reason, compiled.frame_line(&snapshot.frames[0])),
            (StopReason::Step, 5)
        );
        let (_, snapshot) = stop(&mut session, task, StepMode::Over);
        assert_eq!(compiled.frame_line(&snapshot.frames[0]), 6, "{tier:?}");
        let (_, snapshot) = stop(&mut session, task, StepMode::Into);
        assert_eq!(
            locals(&snapshot),
            ["n = 2 : Int"],
            "{tier:?}: into the call"
        );
        let (_, snapshot) = stop(&mut session, task, StepMode::Out);
        assert_eq!(
            locals(&snapshot),
            ["n = 3 : Int"],
            "{tier:?}: back in the caller"
        );
        assert_eq!(compiled.frame_line(&snapshot.frames[0]), 6, "{tier:?}");
        assert_eq!(
            finished(advance(&mut session, task, StepMode::Continue)),
            "6"
        );
    }
}

const EMIT: &str = "module Main exposing (run)

effect Emit a =
  control emit : a ->{} Unit

collect : (Unit ->{Emit Int} Unit) ->{} List Int
let collect body =
  try body () with
  | Emit.emit x ->
    let rest = resume ()
    [x] ++ rest
  | return () -> []

produce : Unit ->{Emit Int} Unit
let produce () =
  Emit.emit 1
  Emit.emit 2

run : Unit ->{} List Int
let run () = collect produce
";

#[test]
fn stepping_over_a_perform_stops_in_the_handler_arm_and_then_after_resume() {
    let compiled = compile(EMIT);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        line_breakpoint(&mut session, &compiled, 16);
        let task = start(&mut session, "run", tier);
        let (_, snapshot) = stop(&mut session, task, StepMode::Continue);
        assert_eq!(compiled.frame_line(&snapshot.frames[0]), 16);
        let handlers: Vec<_> = snapshot.frames.iter().flat_map(|f| &f.handlers).collect();
        assert!(
            handlers.iter().any(|h| h.operations == ["Main.Emit.emit"]),
            "{tier:?}: the body runs under the handler: {handlers:?}"
        );
        session.remove_breakpoint(session.breakpoints()[0].id);
        let (reason, arm) = stop(&mut session, task, StepMode::Over);
        assert_eq!(reason, StopReason::Step);
        assert_eq!(compiled.frame_line(&arm.frames[0]), 10, "{tier:?}: the arm");
        assert!(locals(&arm).contains(&"x = 1 : Int".to_owned()), "{tier:?}");
        assert_eq!(
            arm.continuations.len(),
            1,
            "{tier:?}: the captured rest of the body"
        );
        let continuation = &arm.continuations[0];
        assert_eq!(
            continuation.operation.as_deref(),
            Some("Main.Emit.emit"),
            "{tier:?}"
        );
        assert_eq!(
            compiled.line(continuation.perform.expect("a perform span")),
            16,
            "{tier:?}"
        );
        let (_, after) = stop(&mut session, task, StepMode::Over);
        assert_eq!(
            compiled.frame_line(&after.frames[0]),
            11,
            "{tier:?}: after resume"
        );
        let after = locals(&after);
        assert!(
            after.contains(&"x = 1 : Int".to_owned()),
            "{tier:?}: {after:?}"
        );
        assert!(
            after.contains(&"rest = [2] : List Int".to_owned()),
            "{tier:?}: {after:?}"
        );
        assert_eq!(
            finished(advance(&mut session, task, StepMode::Continue)),
            "[1, 2]"
        );
    }
}

const SCOPED: &str = r#"module Main exposing (run)

import Ref

type error Oops = Oops Int

risky : Ref (List String) -> Int ->{State; Oops} Int
let risky log n = scope {
  Scope.add_finalizer (task { Ref.set log (Ref.get log ++ ["finalized"]) })
  if n > 0 then Fail.fail (Oops n) else n
}

run : Unit ->{State} List String
let run () =
  let log = Ref.make []
  let n =
    try risky log 7 with
    | Oops n -> n
  Ref.get log ++ [show n]
"#;

#[test]
fn break_on_failure_stops_in_the_raising_frame_before_finalizers() {
    let compiled = compile(SCOPED);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        session.set_break_on_failure(true);
        let task = start(&mut session, "run", tier);
        let (reason, snapshot) = stop(&mut session, task, StepMode::Continue);
        assert_eq!(reason, StopReason::Failure { defect: false }, "{tier:?}");
        // Tail calls left the frame of `Fail.fail`'s primitive on top.
        assert_eq!(
            snapshot.frames[0].function, "Prelude.from_result",
            "{tier:?}"
        );
        let run = (snapshot.frames.iter())
            .find(|frame| frame.function == "Main.run")
            .expect("the caller");
        let log: Vec<_> = run.locals.iter().map(DebugValue::describe).collect();
        assert_eq!(
            log,
            ["log = ref [] : Ref (List String)"],
            "{tier:?}: not finalized yet"
        );
        let outcome = advance(&mut session, task, StepMode::Continue);
        assert_eq!(finished(outcome), r#"["finalized", "7"]"#, "{tier:?}: once");
    }
}

#[test]
fn without_breakpoints_a_debugged_call_runs_to_its_value() {
    let compiled = compile(FACT);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        let task = start(&mut session, "run", tier);
        assert_eq!(
            finished(advance(&mut session, task, StepMode::Continue)),
            "6"
        );
    }
}

#[test]
fn a_breakpoint_on_a_line_without_code_moves_to_the_next_line_with_code() {
    let compiled = compile(FACT);
    let mut session = session(&compiled, ExecutionTier::Engine);
    let line = BreakpointSpec::Line {
        module: "Main".to_owned(),
        file: compiled.file,
        line: 7,
    };
    let breakpoint = session.add_breakpoint(line).expect("a later line");
    assert_eq!(breakpoint.line, Some(9));
    let missing = BreakpointSpec::Function(Name::new("Main", "missing"));
    assert!(session.add_breakpoint(missing).is_err());
}

const REGION: &str = "module Main exposing (run)

sum_to : Int -> Int -> Int
let sum_to acc n =
  if n <= 0 then acc
  else sum_to (acc + n) (n - 1)

run : Unit -> Int
let run () = sum_to 0 100 + sum_to 0 10
";

#[test]
fn a_breakpoint_in_a_native_region_stops_and_the_result_is_unchanged() {
    let compiled = compile(REGION);
    let tier = ExecutionTier::EngineNative;
    let mut session = session(&compiled, tier);
    let task = start(&mut session, "run", tier);
    let plain = finished(advance(&mut session, task, StepMode::Continue));
    assert_eq!(plain, "5105");
    let native = session
        .last_native_counters()
        .expect("native counters")
        .clone();
    if !is_native_regions_enabled() {
        return;
    }
    assert!(native.region_calls > 0, "sum_to runs natively: {native:?}");

    let id = line_breakpoint(&mut session, &compiled, 6);
    let task = start(&mut session, "run", tier);
    let (reason, snapshot) = stop(&mut session, task, StepMode::Continue);
    assert_eq!(reason, StopReason::Breakpoint(id));
    assert_eq!(snapshot.frames[0].function, "Main.sum_to");
    assert_eq!(locals(&snapshot), ["acc = 0 : Int", "n = 100 : Int"]);
    let (_, snapshot) = stop(&mut session, task, StepMode::Continue);
    assert_eq!(locals(&snapshot), ["acc = 100 : Int", "n = 99 : Int"]);
    assert!(session.remove_breakpoint(id));
    let outcome = advance(&mut session, task, StepMode::Continue);
    assert_eq!(finished(outcome), plain, "the result is unchanged");
    let after = session.last_native_counters().expect("native counters");
    assert!(
        after.region_calls > 0,
        "the next call runs natively again: {after:?}"
    );
}

#[test]
fn a_finished_debugged_call_has_no_stop() {
    let compiled = compile(FACT);
    let mut session = session(&compiled, ExecutionTier::Reference);
    line_breakpoint(&mut session, &compiled, 5);
    let task = start(&mut session, "run", ExecutionTier::Reference);
    session.remove_breakpoint(session.breakpoints()[0].id);
    assert!(matches!(
        advance(&mut session, task, StepMode::Continue),
        DebugOutcome::Finished(_)
    ));
    assert!(session.debug_snapshot(task, 0).is_err());
}

#[test]
fn the_active_cooperative_evaluation_stops_and_continues() {
    let src = format!("{FACT}\nsix : Int\nlet six = fact 3\n");
    let compiled = compile(&src);
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_source_lines(compiled.file, compiled.line_starts.clone());
    let six = Name::new("Main", "six");
    session
        .start_eval(&compiled.program, &six, None, false)
        .expect("start the evaluation");
    line_breakpoint(&mut session, &compiled, 6);
    assert!(session.debug_active_eval(StepMode::Continue));
    let mut stops = Vec::new();
    let value = loop {
        match session.step(64) {
            StepOutcome::Yielded { .. } => {}
            StepOutcome::Completed(EvalOutcome::Value { rendered, .. }) => break rendered,
            other => panic!("{other:?}"),
        }
        if let Some(stop) = session.active_stop() {
            assert!(matches!(stop, StopReason::Breakpoint(_)));
            let snapshot = session
                .active_debug_snapshot(0)
                .expect("a paused evaluation");
            stops.extend(locals(&snapshot));
            assert!(session.debug_active_eval(StepMode::Continue));
        }
    };
    assert_eq!(stops, ["n = 3 : Int", "n = 2 : Int"]);
    assert_eq!(value, "6");
}

const LOOP: &str = "module Main exposing (run)

count : Int -> Int
let count n =
  let mut i = 0
  while i < n do
    i = i + 1
  i

run : Unit -> Int
let run () = count 3
";

#[test]
fn a_line_breakpoint_in_a_loop_body_stops_on_every_turn() {
    let compiled = compile(LOOP);
    for tier in TIERS {
        let mut session = session(&compiled, tier);
        line_breakpoint(&mut session, &compiled, 7);
        let task = start(&mut session, "run", tier);
        let mut turns = 0;
        let value = loop {
            match advance(&mut session, task, StepMode::Continue) {
                DebugOutcome::Stopped(_) => turns += 1,
                outcome => break finished(outcome),
            }
        };
        assert_eq!((turns, value.as_str()), (3, "3"), "{tier:?}");
    }
}
