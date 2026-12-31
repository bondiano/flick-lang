//! Steps of an evaluation that runs several fibers: a step belongs to the
//! fiber where it began, until that fiber ends.

use flick_core::ir::memory::Name;
use flick_vm::debug::{BreakpointSpec, StepMode};

use super::debugger_support::{TIERS, compile, locals, session, start, stop};

/// What waits, computes for longer than the turn of a fiber, and starts the
/// others.
const COMMON: &str = "module Main exposing (run)

import Duration
import Effect
import List

type error Big = Big

pause : Float ->{Async} Unit
let pause millis = match Duration.millis millis with
  | Ok d -> Effect.sleep d
  | Err _ -> ()

spin : Int -> Int
let rec spin n = if n <= 0 then 1 else spin (n - 1)

slow : Int ->{Async} Int
let slow k =
  let a = k + 1
  pause 900.0
  a + 1

caught : Int -> Int
let caught n =
  try (if spin (n * 1000) > 0 then Fail.fail Big else 1) with
  | Big -> spin (n * 1000)

job : Int ->{Async} Int
let job k =
  let a = k + 1
  let b = caught k
  a + b
";

/// Stops at the entry of `function` and then after each of `modes`, told as
/// `function line: values` for the top frame.
fn walk(run: &str, function: &str, modes: &[StepMode]) -> [Vec<String>; 2] {
    let compiled = compile(&format!("{COMMON}\n{run}"));
    TIERS.map(|tier| {
        let mut session = session(&compiled, tier);
        let entry = BreakpointSpec::Function(Name::new("Main", function));
        let id = session.add_breakpoint(entry).expect("a function").id;
        let task = start(&mut session, "run", tier);
        stop(&mut session, task, StepMode::Continue);
        assert!(session.remove_breakpoint(id));
        (modes.iter())
            .map(|&mode| {
                let (_, at) = stop(&mut session, task, mode);
                let line = compiled.frame_line(&at.frames[0]);
                let values = locals(&at).join(", ");
                format!("{} {line}: {values}", at.frames[0].function)
            })
            .collect()
    })
}

#[test]
fn a_step_of_an_interrupted_fiber_goes_on_in_the_one_that_runs() {
    let race = "run : Unit ->{Async} Int
let run () =
  let got = Effect.race_all [task { slow 1 }, task { pause 5.0; 3 }]
  got + 1
";
    let timeout = "run : Unit ->{Async} Int
let run () =
  let got = match Duration.millis 5.0 with
    | Ok d -> Effect.timeout_or_else d (task { 3 }) (task { slow 1 })
    | Err _ -> 1
  got + 1
";
    for run in [race, timeout] {
        for stops in walk(run, "slow", &[StepMode::Over; 3]) {
            assert!(stops[1].starts_with("Main.slow 20"), "{stops:?}");
            assert!(stops[2].starts_with("Main.run 37"), "{stops:?}");
        }
    }
}

#[test]
fn a_step_over_a_call_that_catches_its_error_stays_in_its_fiber() {
    let run = "run : Unit ->{Async} List Int
let run () = Effect.for_each Effect.Unbounded job [9, 1, 5]
";
    for stops in walk(run, "job", &[StepMode::Over; 3]) {
        assert!(
            stops[2].starts_with("Main.job 32: a = 10 : Int"),
            "{stops:?}"
        );
    }
}

#[test]
fn a_step_from_the_end_of_a_fiber_goes_on_in_the_one_that_waits_for_it() {
    // Deeper in calls than the fiber that ends.
    let run = "deep : Int ->{Async} Int
let rec deep n =
  if n > 0 then 1 + deep (n - 1)
  else
    let got = Effect.for_each Effect.Unbounded job [1]
    List.length got

run : Unit ->{Async} Int
let run () = deep 3
";
    let to_the_end = [StepMode::Over; 4];
    let out = [StepMode::Over, StepMode::Out];
    for modes in [&to_the_end[..], &out[..]] {
        for stops in walk(run, "job", modes) {
            let last = stops.last().expect("a stop");
            assert_eq!(last, "Main.deep 39: got = [3] : List Int");
        }
    }
}

#[test]
fn a_step_out_tells_only_what_its_own_function_returned() {
    let run = "failing : Int ->{; Big} Int
let failing n = if spin n > 0 then Fail.fail Big else n

caught_inside : Int -> Int
let caught_inside n =
  let got = try failing n with
    | Big -> spin 100
  got + 40

double : Int -> Int
let double n = spin 3 + n * 2 - 1

taken : Int -> Int
let taken n =
  let got = try failing n with
    | Big -> spin 100
  got + 104

run : Unit ->{Async} Int
let run () =
  let got = Effect.race_all [task { slow 1 }, task { pause 5.0; 3 }]
  let other = taken got
  let twice = double got + caught_inside got
  other + twice
";
    let compiled = compile(&format!("{COMMON}\n{run}"));
    let returned = |function, tier| {
        let mut session = session(&compiled, tier);
        let entry = BreakpointSpec::Function(Name::new("Main", function));
        let id = session.add_breakpoint(entry).expect("a function").id;
        let task = start(&mut session, "run", tier);
        stop(&mut session, task, StepMode::Continue);
        assert!(session.remove_breakpoint(id));
        stop(&mut session, task, StepMode::Out).1.returned
    };
    for tier in TIERS {
        let of =
            ["slow", "failing", "double", "caught_inside"].map(|function| returned(function, tier));
        let of = of.each_ref().map(Option::as_deref);
        let expected = [None, None, Some("6"), Some("41")];
        assert_eq!(of, expected, "{tier:?}");
    }
}
