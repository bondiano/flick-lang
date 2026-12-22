//! End-to-end tests for `OwnedArray` consuming split, checked rejoin,
//! zero-copy backing reuse, exclusive `Owned` elements, and bounds/provenance
//! error recovery (`#1305`) across JS, Go, and VM.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Host
import List
import OwnedArray
import Platform

type alias Counter = { id : Int; mut count : Int }

make_counter : Int ->{Alloc} Owned Counter
let make_counter id = { id = id; count = 0 }

bump_and_read : Owned Counter ->{State} Int
let bump_and_read c =
  c.count = c.count + 1
  c.id * 10 + c.count

expect_join_err :
  OwnedArray.JoinError ->
  OwnedArray.OwnedArray Int ->
  OwnedArray.OwnedArray Int ->{Alloc}
  (Bool, OwnedArray.OwnedArray Int, OwnedArray.OwnedArray Int)
let expect_join_err expected a b =
  match OwnedArray.join a b with
  | Err (err, x, y) -> (err == expected, x, y)
  | Ok j -> (false, j, OwnedArray.from_list [])

join_three :
  OwnedArray.OwnedArray Int ->
  OwnedArray.OwnedArray Int ->
  OwnedArray.OwnedArray Int ->
  Option (OwnedArray.OwnedArray Int)
let join_three a b c =
  match OwnedArray.join a b with
  | Err (_, x, y) ->
    ignore x
    ignore y
    ignore c
    None
  | Ok ab ->
    match OwnedArray.join ab c with
    | Err (_, x, y) ->
      ignore x
      ignore y
      None
    | Ok whole -> Some whole

check_edges_and_reuse : Unit ->{State} Bool
let check_edges_and_reuse () =
  let arr = OwnedArray.from_list [1, 2, 3, 4]
  let (bid0, arr) = OwnedArray.backing_id arr
  match OwnedArray.split_at 0 arr with
  | Err (_, orig) ->
    ignore orig
    false
  | Ok (empty_l, full_r) ->
    let (empty_oob, empty_l) =
      match OwnedArray.set 0 99 empty_l with
      | Err (OwnedArray.IndexOutOfBounds { index = 0; length = 0 }, back) -> (true, back)
      | Err (_, back) -> (false, back)
      | Ok back -> (false, back)
    match OwnedArray.split_at 4 full_r with
    | Err (_, orig) ->
      ignore empty_l
      ignore orig
      false
    | Ok (body, empty_r) ->
      let (body_ok, body) =
        OwnedArray.borrow body (fun s ->
          let a = OwnedArray.slice_set s 0 10
          let b = OwnedArray.slice_set s 3 40
          let c = OwnedArray.slice_set s 4 50
          a == Ok ()
            && b == Ok ()
            && c == Err (OwnedArray.IndexOutOfBounds { index = 4; length = 4 })
        )
      match join_three empty_l body empty_r with
      | None -> false
      | Some whole ->
        let (bid1, whole) = OwnedArray.backing_id whole
        empty_oob
          && body_ok
          && OwnedArray.same_backing bid0 bid1
          && OwnedArray.into_list whole == [10, 2, 3, 40]

check_provenance_errors : Unit ->{State} Bool
let check_provenance_errors () =
  let arr = OwnedArray.from_list [1, 2, 3]
  match OwnedArray.split_at 1 arr with
  | Err (_, orig) ->
    ignore orig
    false
  | Ok (left, rest) ->
    match OwnedArray.split_at 1 rest with
    | Err (_, orig) ->
      ignore left
      ignore orig
      false
    | Ok (mid, right) ->
      let foreign_arr = OwnedArray.from_list [9]
      let (u_ok, left, foreign_arr) = expect_join_err OwnedArray.UnrelatedBacking left foreign_arr
      ignore foreign_arr
      let (r_ok, mid, left) = expect_join_err OwnedArray.Reordered mid left
      let (g_ok, left, right) = expect_join_err OwnedArray.NonAdjacent left right
      match join_three left mid right with
      | None -> false
      | Some whole -> u_ok && r_ok && g_ok && OwnedArray.into_list whole == [1, 2, 3]

sum_counters : List (Owned Counter) -> Int ->{State} Int
let rec sum_counters xs acc =
  match xs with
  | [] -> acc
  | [c, ...rest] -> sum_counters rest (acc + bump_and_read c)

check_owned_elements : Unit ->{State} Bool
let check_owned_elements () =
  let arr = OwnedArray.initialize_owned 2 make_counter
  match OwnedArray.split_at 1 arr with
  | Err (_, orig) ->
    ignore orig
    false
  | Ok (left, right) ->
    let left =
      match OwnedArray.swap 0 (make_counter 5) left with
      | Ok (old, l) ->
        ignore old
        l
      | Err (_, back, l) ->
        ignore back
        l
    let right =
      match OwnedArray.swap 0 (make_counter 7) right with
      | Ok (old, r) ->
        ignore old
        r
      | Err (_, back, r) ->
        ignore back
        r
    match OwnedArray.join left right with
    | Err (_, a, b) ->
      ignore a
      ignore b
      false
    | Ok whole -> sum_counters (OwnedArray.into_list whole) 0 == 122

main : Unit ->{State, Host.Console} Unit
let main () =
  let edges = check_edges_and_reuse ()
  let prov = check_provenance_errors ()
  let owned = check_owned_elements ()
  Platform.stdout_line
    ("edges=" ++ show edges ++ " prov=" ++ show prov ++ " owned=" ++ show owned)
"#;

const EXPECTED_STDOUT: &str = "edges=true prov=true owned=true\n";

#[test]
fn owned_array_checks_cleanly_1305() {
    let root = project(
        "owned_array_1305_check",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let out = flick_in(&root, &["check"]);
    assert!(
        out.status.success(),
        "check failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn owned_array_runs_on_js_1305() {
    let root = project(
        "owned_array_1305_js",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let build = flick_in(&root, &["build", "--target", "js"]);
    assert!(
        build.status.success(),
        "JS build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new("node")
        .arg(root.join("dist/flick-main.js"))
        .current_dir(&root)
        .output()
        .expect("node executes");
    assert!(
        run.status.success(),
        "node failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs Go build and execution via official component; run `just e2e-tests`"]
fn owned_array_runs_on_go_1305() {
    let root = project(
        "owned_array_1305_go",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "go", "--offline"]);
    assert!(
        run.status.success(),
        "Go run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn owned_array_runs_on_vm_1305() {
    let root = project(
        "owned_array_1305_vm",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "vm", "--offline"]);
    assert!(
        run.status.success(),
        "VM run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}
