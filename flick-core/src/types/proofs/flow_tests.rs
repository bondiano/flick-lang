//! Unit tests for path-sensitive refinement flow, break/continue fallthrough,
//! mutable SSA snapshots, and automatic loop-invariant inference (#2759–#2763).

use crate::diagnostics::{Severity, codes};
use crate::source::SourceMap;

fn errors(source: &str) -> Vec<(String, String)> {
    let mut sources = SourceMap::default();
    let file = sources.add("flow_test.fl", source);
    crate::check(&sources, file)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

#[test]
fn reversed_literal_guard_before_break_proves_read() {
    let source = "\
module App.FlowTest exposing (..)
import List

read_rev : Int -> List Int -> Option Int
let read_rev i values =
  loop {
    if 0 > i then break None
    if List.length values <= i then break None
    break (Some (List.get_proven i values))
  }
";
    assert_eq!(errors(source), Vec::<(String, String)>::new());
}

#[test]
fn match_with_all_other_arms_breaking_carries_surviving_arm() {
    let source = "\
module App.FlowTest exposing (..)
import List

read_match : Bool -> Int -> List Int -> Option Int
let read_match ok i values =
  loop {
    match ok with
    | false -> break None
    | true ->
      if i < 0 then break None
    if i >= List.length values then break None
    break (Some (List.get_proven i values))
  }
";
    assert_eq!(errors(source), Vec::<(String, String)>::new());
}

#[test]
fn non_strict_guard_does_not_prove_strict_inequality() {
    let source = "\
module App.FlowTest exposing (..)
import List

bad : Int -> List Int -> Option Int
let bad low values =
  let high = List.length values
  loop {
    if low < 0 then break None
    if low > high then break None
    break (Some (List.get_proven low values))
  }
";
    let errs = errors(source);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, codes::T142.to_string());
    assert!(errs[0].1.contains("`low < List.length values`"), "{errs:?}");
}

#[test]
fn shadowed_mut_does_not_overwrite_outer_snapshot() {
    let source = "\
module App.FlowTest exposing (..)
import List

shadow : Int -> Int -> List Int -> Int
let shadow a b xs =
  let mut i = a
  i = i + 1
  if i >= 0 && i < List.length xs then {
    let outer = i
    let _ =
      let mut i = b
      i = i - 1
      i
    List.get_proven outer xs
  } else
    0
";
    assert_eq!(errors(source), Vec::<(String, String)>::new());
}

#[test]
fn aborted_rhs_assignment_does_not_write_on_fallthrough_path() {
    let source = "\
module App.FlowTest exposing (..)
import List

aborted_write : Bool -> Int -> List Int -> Option Int
let aborted_write flag start xs =
  let mut i = start
  i = i + 1
  loop {
    if i < 0 || i >= List.length xs then break None
    if flag then i = break None
    let snap = i
    break (Some (List.get_proven snap xs))
  }
";
    assert_eq!(errors(source), Vec::<(String, String)>::new());
}

#[test]
fn closure_inside_loop_does_not_inherit_loop_invariant() {
    let source = "\
module App.FlowTest exposing (..)
import List

bad_closure : Int -> List Int -> (Unit -> Int)
let bad_closure j xs =
  let mut i = 0
  loop {
    if i >= List.length xs then break (fun () -> 0)
    let f = fun () -> List.get_proven j xs
    i = i + 1
    break f
  }
";
    let errs = errors(source);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(errs[0].0, codes::T142.to_string());
}
