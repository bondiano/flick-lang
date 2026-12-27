//! The loops of functions without native code run in regions of their own.

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;
use flick_vm::stdlib::with_host_interrupt;

use super::heap_objects::{is_in_place_and_leaves, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Loops";

const SRC: &str = r#"
module Regions.Loops exposing (chosen, counted, listed, left, nested, failed, long, mixed, endless, ordered, interrupted)

import Std.Base exposing (into)
import BigInt
import Fail
import Host
import Int
import List
import Ref
import String

type error Odd = Odd Int

counted : Int ->{IO} (Int, List Int)
let counted n =
  Host.raw_stdout_line "run"
  let mut total = 0
  let mut items = []
  let mut at = 0
  while at < n * 10 do
    at += 1
    if at % 3 == 0 then continue
    total += at
    if at % 7 == 0 then items ++= [total]
  (total, items)

listed : Int ->{IO} (String, Int)
let listed n =
  let mut text = ""
  Host.raw_stdout_line "run"
  for item <- List.range 1 (n * 2) do
    if item == n + 4 then break
    text ++= Int.to_string item
  (text, String.length text)

left : Int ->{IO} (Int, Int)
let left n =
  Host.raw_stdout_line "run"
  let mut steps = 0
  let mut found = 0
  while true do
    steps += 1
    if steps * steps > n * 40 then
      found = steps * 2
      break
  (steps, found)

applied : Bool -> (Int -> Int)^{} -> Int ->{IO} Int
let applied doubles other n =
  Host.raw_stdout_line "run"
  let mut sum = 0
  for item <- List.range 1 n do
    let apply = if doubles then (fun y -> y * 2 + 1) else other
    sum += apply item + apply (item + 1)
  sum

chosen : Int ->{IO} (Int, Int)
let chosen n =
  (applied true (100 -) n, applied false (100 -) n)

// the loop outside prints, the one inside is native
nested : Int ->{IO, State} (List Int, Int)
let nested n =
  let cell = Ref.make 0
  let mut sums = []
  for round <- [1, 2, 3] do
    Host.raw_stdout_line "round"
    let mut sum = 0
    for item <- List.range 1 n do
      for other <- [item, round] do
        if other % 5 == 4 then break
        sum += other
        Ref.set cell (Ref.get cell + sum)
    sums ++= [sum]
  (sums, Ref.get cell)

failed : Int ->{IO} (Int, Int)
let failed n =
  let mut turns = 0
  let caught = try
      Host.raw_stdout_line "run"
      while true do
        turns += 1
        if turns * 3 > n * 7 then Fail.fail (Odd turns)
      0
    with
    | Odd at -> at
  (turns, caught)

// enough turns for the loop to go back to the machine many times
long : Int ->{IO} (Int, List Int)
let long n =
  Host.raw_stdout_line "run"
  let mut at = 0
  let mut sum = 0
  let mut kept = []
  while at < n * 100000 do
    at += 1
    sum = (sum + at * 7) % 1000003
    if at % 50000 == 0 then kept ++= [sum]
  (sum, kept)

digits : Int -> Int
let digits n = String.length (BigInt.to_string (BigInt.gcd 0n (into n * 1000003n)))

// each third turn has no native code
mixed : Int ->{IO} (Int, List Int)
let mixed n =
  Host.raw_stdout_line "run"
  let mut at = 0
  let mut seen = []
  let pick = fun k -> if k % 3 == 0 then digits else (+ 1)
  while at < n * 3 do
    at += 1
    seen ++= [(pick at) at]
  (at, seen)

endless : Int ->{IO} Int
let endless n =
  Host.raw_stdout_line "run"
  let mut last = [n]
  while List.length last > 0 do
    last = [List.length last + n]
  List.length last

// each turn reads all of two long texts
ordered : Int ->{IO} Int
let ordered n =
  Host.raw_stdout_line "run"
  let one = String.repeat 1000000 "a"
  let other = String.repeat 1000000 "a" ++ "b"
  let mut less = 0
  let mut at = 0
  while at < n do
    at += 1
    if one < other then less += 1
  less

// the child is interrupted before it runs, so it does not get to the second line
interrupted : Int ->{IO, Async, Alloc} Int
let interrupted n =
  scope owner {
    let child = Fiber.spawn owner (fun _ -> ()) (task {
      Host.raw_stdout_line "run"
      let mut last = [n]
      let mut turns = 0
      while turns < 3000000 do
        last = [List.length last + n]
        turns += 1
      Host.raw_stdout_line (Int.to_string (List.length last))
    })
    Fiber.interrupt child
  }
  n
"#;

fn program(functions: &[&str]) -> Program {
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    lower_source(SRC, &entries)
}

#[test]
fn loops_are_entered_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = ["chosen", "counted", "listed", "left", "nested", "failed"];
    let program = program(&functions);
    for function in functions {
        for n in [3, 8, 15] {
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            // once in each round, to print
            let leaves = if function == "nested" { 3 } else { 0 };
            assert!(
                is_in_place_and_leaves(&counters, leaves),
                "{function} {n}: {counters:?}"
            );
        }
    }
}

#[test]
fn a_bailout_undoes_only_some_turns() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program(&["mixed"]);
    let counters = run_program(&program, MODULE, &mut Heap::new(), "mixed", 5);
    assert!(counters.region_bailouts > 0, "{counters:?}");
}

/// Runs `function` natively with this much fuel.
fn run(function: &str, n: i32, fuel: u64) -> (String, u64) {
    let program = program(&[function]);
    let entry = Name::new(MODULE, function);
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &prepared,
        vec![Value::Int(n)],
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let rendered = match run.report.outcome {
        ProgramOutcome::Returned(value) => {
            let rendered = render_value(&heap, &value).expect("render");
            heap.drop_value(value).expect("drop");
            heap.finish().expect("no leaks");
            rendered
        }
        other => format!("{other:?}"),
    };
    (rendered, run.counters.region_completed)
}

#[test]
fn a_long_loop_goes_back_to_the_machine() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let mut sum = 0;
    let mut kept = Vec::new();
    for at in 1..=1_000_000_i64 {
        sum = (sum + at * 7) % 1_000_003;
        if at % 50_000 == 0 {
            kept.push(sum);
        }
    }
    let expected = format!("({sum},{kept:?})").replace(' ', "");
    let (rendered, completed) = run("long", 10, u64::MAX);
    let rendered: String = rendered.split_whitespace().collect();
    assert_eq!(rendered, expected);
    assert!(completed > 1, "{completed}");
}

#[test]
fn a_loop_without_an_end_runs_out_of_fuel() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let (outcome, completed) = run("endless", 3, 20_000_000);
    assert!(outcome.contains("OutOfFuel"), "{outcome}");
    assert!(completed > 1, "{completed}");
}

#[test]
fn a_host_interruption_ends_a_loop() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let raised = Arc::new(AtomicBool::new(true));
    // fuel for some seconds, should the loop not notice
    let (outcome, completed) = with_host_interrupt(raised, || run("endless", 3, 1_000_000_000));
    assert!(outcome.starts_with("Failed"), "{outcome}");
    assert!(completed > 0, "{completed}");
}

#[test]
fn a_child_is_interrupted_in_its_first_loop() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program(&["interrupted"]);
    run_program(&program, MODULE, &mut Heap::new(), "interrupted", 3);
}

#[test]
fn a_loop_that_reads_long_texts_pauses_more_often() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let (less, completed) = run("ordered", 500, u64::MAX);
    assert_eq!(less, "500");
    assert!(completed > 10, "{completed}");
}
