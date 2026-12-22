//! Reference-model, counted-VM, and bounded property tests for `OwnedArray`
//! consuming split, checked rejoin, zero-copy backing reuse, and deep
//! disjointness (`#1305`).

use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::Path as ModelPath;
use flick_vm::reference::{Heap, ProgramOutcome};

const OWNED_ARRAY_LAWS_SOURCE: &str = r#"module App.OwnedArrayModel exposing (main)

import Host
import List
import OwnedArray
import Platform

expected_list : Int -> Int -> Int -> List Int
let expected_list n cut idx =
  let rec go i acc =
    if i >= n then
      List.reverse acc
    else
      let v =
        if i < cut then i * 10 + 1
        else i * 10 + 2
      go (i + 1) ([v] ++ acc)
  go idx []

fill_delta : OwnedArray.Slice s Int -> Int -> Int ->{State} Bool
let rec fill_delta s i delta =
  let len = OwnedArray.slice_length s
  if i >= len then
    true
  else
    match OwnedArray.slice_update s i (+ delta) with
    | Ok () -> fill_delta s (i + 1) delta
    | Err _ -> false

check_split_case : Int -> Int ->{State} Bool
let check_split_case n cut =
  let arr = OwnedArray.initialize n (* 10)
  let (bid0, arr) = OwnedArray.backing_id arr
  match OwnedArray.split_at cut arr with
  | Err (_, orig) ->
    ignore orig
    false
  | Ok (left, right) ->
    let ((ls, le), left) = OwnedArray.range left
    let ((rs, re), right) = OwnedArray.range right
    let (lbid, left) = OwnedArray.backing_id left
    let (rbid, right) = OwnedArray.backing_id right
    let nonoverlap = ls == 0 && le == cut && rs == cut && re == n && le == rs
    let same_back = OwnedArray.same_backing bid0 lbid && OwnedArray.same_backing bid0 rbid
    let (ok_l, left) = OwnedArray.borrow left (fill_delta _ 0 1)
    let (ok_r, right) = OwnedArray.borrow right (fill_delta _ 0 2)
    match OwnedArray.join left right with
    | Err (_, l, r) ->
      ignore l
      ignore r
      false
    | Ok whole ->
      let (jbid, whole) = OwnedArray.backing_id whole
      let ((ws, we), whole) = OwnedArray.range whole
      let got = OwnedArray.into_list whole
      nonoverlap
        && same_back
        && OwnedArray.same_backing bid0 jbid
        && ws == 0
        && we == n
        && ok_l
        && ok_r
        && got == expected_list n cut 0

check_all_cuts : Int -> Int ->{State} Bool
let rec check_all_cuts n cut =
  if cut > n then
    true
  else
    check_split_case n cut && check_all_cuts n (cut + 1)

check_all_lengths : Int -> Int ->{State} Bool
let rec check_all_lengths n max_n =
  if n > max_n then
    true
  else
    check_all_cuts n 0 && check_all_lengths (n + 1) max_n

check_errors_and_nested : Unit ->{State} Bool
let check_errors_and_nested () =
  let arr = OwnedArray.from_list [10, 20, 30, 40, 50]
  let (bid0, arr) = OwnedArray.backing_id arr
  let (oob_split_ok, arr) =
    match OwnedArray.split_at (-1) arr with
    | Err (OwnedArray.SplitOutOfBounds { index = -1; length = 5 }, back) -> (true, back)
    | Err (_, back) -> (false, back)
    | Ok (l, r) ->
      ignore l
      ignore r
      (false, OwnedArray.from_list [])
  let (oob_high_ok, arr) =
    match OwnedArray.split_at 6 arr with
    | Err (OwnedArray.SplitOutOfBounds { index = 6; length = 5 }, back) -> (true, back)
    | Err (_, back) -> (false, back)
    | Ok (l, r) ->
      ignore l
      ignore r
      (false, OwnedArray.from_list [])
  match OwnedArray.split_at 2 arr with
  | Err (_, orig) ->
    ignore orig
    false
  | Ok (p1, rest) ->
    match OwnedArray.split_at 2 rest with
    | Err (_, orig) ->
      ignore p1
      ignore orig
      false
    | Ok (p2, p3) ->
      let other = OwnedArray.from_list [99]
      let (unrelated_ok, p1, other) =
        match OwnedArray.join p1 other with
        | Err (OwnedArray.UnrelatedBacking, a, b) -> (true, a, b)
        | Err (_, a, b) -> (false, a, b)
        | Ok j -> (false, j, OwnedArray.from_list [])
      ignore other
      let (reordered_ok, p2, p1) =
        match OwnedArray.join p2 p1 with
        | Err (OwnedArray.Reordered, a, b) -> (true, a, b)
        | Err (_, a, b) -> (false, a, b)
        | Ok j -> (false, j, OwnedArray.from_list [])
      let (nonadj_ok, p1, p3) =
        match OwnedArray.join p1 p3 with
        | Err (OwnedArray.NonAdjacent, a, b) -> (true, a, b)
        | Err (_, a, b) -> (false, a, b)
        | Ok j -> (false, j, OwnedArray.from_list [])
      match OwnedArray.join p1 p2 with
      | Err (_, a, b) ->
        ignore a
        ignore b
        ignore p3
        false
      | Ok p12 ->
        match OwnedArray.join p12 p3 with
        | Err (_, a, b) ->
          ignore a
          ignore b
          false
        | Ok whole ->
          let (bid1, whole) = OwnedArray.backing_id whole
          oob_split_ok
            && oob_high_ok
            && unrelated_ok
            && reordered_ok
            && nonadj_ok
            && OwnedArray.same_backing bid0 bid1
            && OwnedArray.into_list whole == [10, 20, 30, 40, 50]

main : Unit ->{State, Host.Console} Unit
let main () =
  let laws_ok = check_all_lengths 0 8
  let errs_ok = check_errors_and_nested ()
  Platform.stdout_line ("laws=" ++ show laws_ok ++ " errs=" ++ show errs_ok)
"#;

const EXPECTED_STDOUT: &str = "laws=true errs=true\n";

#[test]
fn owned_array_split_join_laws_pass_in_model_and_counted_vm_1305() {
    let modules =
        run::compile_source(OWNED_ARRAY_LAWS_SOURCE).expect("owned array source compiles");
    let program = run::program(&modules);
    let main = ModelPath::new("App.OwnedArrayModel", "main");

    let model_ran = run::run_main(&program, &main, 20_000_000);
    assert!(
        matches!(model_ran.outcome, Outcome::Value(_)),
        "model failed: {:?}",
        model_ran.outcome
    );
    assert_eq!(model_ran.stdout, EXPECTED_STDOUT);

    let mut heap = Heap::new();
    let report = run::run_main_counted_outcome(&mut heap, &modules, &main, 20_000_000, false)
        .expect("counted VM lowers");
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "counted VM failed: {:?}",
        report.outcome
    );
    assert_eq!(report.stdout, EXPECTED_STDOUT);
    if let ProgramOutcome::Returned(value) = report.outcome {
        heap.drop_value(value).expect("drop return value");
    }
    heap.finish().expect("zero leaked heap slots");
}
