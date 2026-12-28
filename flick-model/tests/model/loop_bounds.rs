//! Executable reference-model tests for loop invariants, overflow-safe midpoint
//! arithmetic, immutable snapshots, `continue` back-edges, and proven list
//! reads (`docs/formal/refinements.md` §10, `#2762`).

use flick_model::eval::Outcome;
use flick_model::run;

fn run_ok(source: &str) -> String {
    let modules = run::compile_source(source).expect("compiles cleanly");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert!(errors.is_empty(), "model type errors: {errors:#?}");
    let main = run::main_of(&modules).expect("exports main");
    let ran = run::run_main(&program, &main, 200_000);
    assert!(
        matches!(ran.outcome, Outcome::Value(_)),
        "unexpected outcome: {:?}, stdout: {:?}",
        ran.outcome,
        ran.stdout
    );
    ran.stdout
}

#[test]
fn binary_search_loop_executes_both_updates_and_edge_cases_in_model() {
    let source = r"module App.LoopBoundsModel exposing (main)

import Host
import List
import Platform

binary_search : Int -> List Int -> Option Int
let binary_search target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    if middle >= 0 && middle < List.length values then {
      let value = List.get_proven middle values
      if value == target then break (Some middle)
      if value < target then low = middle + 1 else high = middle
    } else
      break None
  }

main : Unit ->{Host.Console} Unit
let main () =
  let xs = [-1, 0, 3, 5, 9, 12]
  Platform.stdout_line (show (binary_search 9 xs))
  Platform.stdout_line (show (binary_search 2 xs))
  Platform.stdout_line (show (binary_search (-1) xs))
  Platform.stdout_line (show (binary_search 12 xs))
  Platform.stdout_line (show (binary_search 7 [7]))
  Platform.stdout_line (show (binary_search 8 [7]))
  Platform.stdout_line (show (binary_search 1 []))
";
    let stdout = run_ok(source);
    assert_eq!(stdout, "Some 4\nNone\nSome 0\nSome 5\nSome 0\nNone\nNone\n");
}

#[test]
fn binary_search_target_proven_without_extra_guard_runs_in_model() {
    let source = r"module App.LoopBoundsTargetModel exposing (main)

import Host
import List
import Platform

binary_search : Int -> List Int -> Option Int
let binary_search target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = List.get_proven middle values
    if value == target then break (Some middle)
    if value < target then low = middle + 1 else high = middle
  }

main : Unit ->{Host.Console} Unit
let main () =
  let xs = [-1, 0, 3, 5, 9, 12]
  Platform.stdout_line (show (binary_search 9 xs))
  Platform.stdout_line (show (binary_search 2 xs))
  Platform.stdout_line (show (binary_search (-1) xs))
  Platform.stdout_line (show (binary_search 12 xs))
  Platform.stdout_line (show (binary_search 7 [7]))
  Platform.stdout_line (show (binary_search 8 [7]))
  Platform.stdout_line (show (binary_search 1 []))
";
    let stdout = run_ok(source);
    assert_eq!(stdout, "Some 4\nNone\nSome 0\nSome 5\nSome 0\nNone\nNone\n");
}

#[test]
fn safe_midpoint_does_not_wrap_near_int_max_unlike_sum_midpoint() {
    let source = r"module App.MidpointModel exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let low = 2147483646
  let high = 2147483647
  let safe_mid = low + (high - low) / 2
  let next = safe_mid + 1
  let wrapped_mid = (low + high) / 2
  Platform.stdout_line (show safe_mid)
  Platform.stdout_line (show next)
  Platform.stdout_line (show wrapped_mid)
";
    let stdout = run_ok(source);
    assert_eq!(stdout, "2147483646\n2147483647\n-1\n");
}

#[test]
fn snapshot_and_continue_back_edge_preserve_proven_reads_in_model() {
    let source = r"module App.SnapshotContinueModel exposing (main)

import Host
import List
import Platform

sum_odd_indices : List Int -> Int
let sum_odd_indices xs =
  let mut i = 0
  let mut acc = 0
  while i < List.length xs do {
    if i >= 0 && i < List.length xs then {
      let snap = i
      i = i + 1
      if snap % 2 == 0 then continue
      acc = acc + List.get_proven snap xs
    } else
      break
  }
  acc

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (sum_odd_indices [10, 20, 30, 40, 50]))
  Platform.stdout_line (show (sum_odd_indices []))
";
    let stdout = run_ok(source);
    assert_eq!(stdout, "60\n0\n");
}

#[test]
fn broken_back_edge_with_continue_is_rejected_before_model_execution() {
    let source = r"module App.BrokenContinueModel exposing (main)

import Host
import List
import Platform

bad : List Int -> Option Int
let bad values =
  let mut low = 0
  let high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = List.get_proven middle values
    if value == 0 then break (Some middle)
    low = -1
    continue
  }

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (bad [1, 2, 3]))
";
    let Err(err) = run::compile_source(source) else {
        panic!("broken back-edge must fail typechecking");
    };
    assert!(
        err.contains("FLICK-T142"),
        "expected FLICK-T142 for broken loop invariant, got: {err}"
    );
}
