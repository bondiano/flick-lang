//! End-to-end tests for deterministic `Parallel.tabulate`, `Parallel.map`, and
//! `Parallel.filter` (`#1307`) across `flick/js`, `flick/go` (real multi-goroutine
//! workers verified with the Go race detector), and `flick/vm`:
//! - Differential equivalence against `tabulate_reference`, `map_reference`, and
//!   `filter_reference` across `Sequential`, `Workers 1`, `Workers 2`,
//!   `Workers 4`, and `Workers 8` on empty, singleton, negative, odd, uneven,
//!   repeated-key, and pseudo-random inputs.
//! - Shared read-only immutable lookup tables (`List`, `HashMap`) read safely
//!   across parallel workers.
//! - Skewed pure work (earlier chunks do much heavier work so later chunks finish
//!   first on parallel goroutines) and explicit reversed completion barriers prove
//!   completion order never changes output index order.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Deferred
import EqHash
import HashMap
import Host
import List
import Option
import OwnedArray
import Parallel
import Platform

spin_hash : Int -> Int -> Int
let spin_hash rounds acc =
  if rounds <= 0 then
    acc
  else
    spin_hash (rounds - 1) ((acc * 31 + 17) % 1000003)

lcg_list : Int -> Int -> List Int -> List Int
let lcg_list count seed acc =
  if count <= 0 then
    List.reverse acc
  else
    let next = (seed * 1103515245 + 12345) % 2147483647
    let val = (next / 65536) % 23 - 11
    lcg_list (count - 1) next ([val] ++ acc)

check_tabulate_case : Int -> Int ->{State, Async} Bool
let check_tabulate_case n chunk_size =
  let weights = [3, 5, 7, 11]
  f : (Int -> Int)^{}
  let f i =
    // Earlier indices do heavier pure work so later chunks finish first on Go.
    let rounds = if i < 6 then 400 else 2
    let w = Option.with_default 1 (List.at (i % List.length weights) weights)
    spin_hash rounds (i * w + 1)
  let expected = Parallel.tabulate_reference n f
  Parallel.tabulate (Parallel.sequential chunk_size) n f == expected
    && Parallel.tabulate (Parallel.workers 1 chunk_size) n f == expected
    && Parallel.tabulate (Parallel.workers 2 chunk_size) n f == expected
    && Parallel.tabulate (Parallel.workers 4 chunk_size) n f == expected
    && Parallel.tabulate (Parallel.workers 8 chunk_size) n f == expected

check_map_filter_case : List Int -> Int ->{State, Async} Bool
let check_map_filter_case xs chunk_size =
  let bonuses = HashMap.from_list EqHash.canonical [(0, 100), (1, 200), (2, 300), (3, 400)]
  mapper : (Int -> (Int, Int))^{}
  let mapper x =
    let bucket = (x % 4 + 4) % 4
    let bonus = Option.with_default 0 (HashMap.lookup bucket bonuses)
    (x, x * 3 + bonus)
  pred : (Int -> Bool)^{}
  let pred x = x % 2 == 0 || x > 5
  let exp_map = Parallel.map_reference mapper xs
  let exp_flt = Parallel.filter_reference pred xs
  Parallel.map (Parallel.sequential chunk_size) mapper xs == exp_map
    && Parallel.map (Parallel.workers 1 chunk_size) mapper xs == exp_map
    && Parallel.map (Parallel.workers 2 chunk_size) mapper xs == exp_map
    && Parallel.map (Parallel.workers 4 chunk_size) mapper xs == exp_map
    && Parallel.map (Parallel.workers 8 chunk_size) mapper xs == exp_map
    && Parallel.filter (Parallel.sequential chunk_size) pred xs == exp_flt
    && Parallel.filter (Parallel.workers 1 chunk_size) pred xs == exp_flt
    && Parallel.filter (Parallel.workers 2 chunk_size) pred xs == exp_flt
    && Parallel.filter (Parallel.workers 4 chunk_size) pred xs == exp_flt
    && Parallel.filter (Parallel.workers 8 chunk_size) pred xs == exp_flt

check_tabulate_all : Unit ->{State, Async} Bool
let check_tabulate_all () =
  check_tabulate_case (-3) 2
    && check_tabulate_case 0 3
    && check_tabulate_case 1 3
    && check_tabulate_case 7 2
    && check_tabulate_case 19 4
    && check_tabulate_case 37 5

check_map_filter_all : Unit ->{State, Async} Bool
let check_map_filter_all () =
  let repeats = [5, 5, 2, 2, 5, 0, -2, 2, 9, 9, 5]
  let rand1 = lcg_list 25 42 []
  let rand2 = lcg_list 41 1337 []
  check_map_filter_case [] 3
    && check_map_filter_case [7] 3
    && check_map_filter_case repeats 2
    && check_map_filter_case repeats 3
    && check_map_filter_case rand1 4
    && check_map_filter_case rand2 5

// Explicitly forces chunk 2 to finish before chunk 1, and chunk 1 before chunk 0,
// confirming index order is independent of completion order.
check_reversed_completion_order : Unit ->{State, Async} Bool
let check_reversed_completion_order () =
  let xs = [10, 20, 30, 40, 50, 60]
  let arr = OwnedArray.from_list xs
  let d2 = Deferred.make ()
  let d1 = Deferred.make ()
  let outcome =
    OwnedArray.try_parallel_chunks
      (Parallel.workers 3 2)
      arr
      (fun (idx, s) ->
        if idx == 2 then
          let out = List.map (+ 1) (OwnedArray.slice_to_list s)
          let _ = Deferred.succeed () d2
          Ok out
        else if idx == 1 then
          Deferred.await_ d2
          let out = List.map (+ 1) (OwnedArray.slice_to_list s)
          let _ = Deferred.succeed () d1
          Ok out
        else
          Deferred.await_ d1
          Ok (List.map (+ 1) (OwnedArray.slice_to_list s))
      )
  match outcome with
  | Ok (chunks, back) ->
    ignore back
    List.concat chunks == Parallel.map_reference (+ 1) xs
  | Err (_, back) ->
    ignore back
    false

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let tab = check_tabulate_all ()
  let mf = check_map_filter_all ()
  let rev = check_reversed_completion_order ()
  Platform.stdout_line ("tab=" ++ show tab ++ " mf=" ++ show mf ++ " rev=" ++ show rev)
"#;

const EXPECTED_STDOUT: &str = "tab=true mf=true rev=true\n";

#[test]
fn parallel_map_checks_cleanly_1307() {
    let root = project(
        "parallel_map_1307_check",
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
fn parallel_map_runs_on_js_1307() {
    let root = project(
        "parallel_map_1307_js",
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
#[ignore = "runs Go build and real parallel goroutine execution (with -race) via official component; run `just e2e-tests`"]
fn parallel_map_runs_on_go_with_race_1307() {
    let root = project(
        "parallel_map_1307_go",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    common::assert_go_race_stdout(&root, EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn parallel_map_runs_on_vm_1307() {
    let root = project(
        "parallel_map_1307_vm",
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

#[test]
#[ignore = "runs Native LLVM execution at W=1 and W=4; run `just e2e-tests`"]
fn parallel_map_runs_on_native_2569() {
    let manifest = APP.replace(
        "[tools]\n",
        "[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    );
    let root = project(
        "parallel_map_2569_native",
        &[
            ("flick.toml", manifest.as_str()),
            ("src/App/Main.fl", MAIN_FL),
        ],
    );
    if !common::has_llvm_native_tools() {
        let ir = flick_in(
            &root,
            &[
                "build",
                "--target",
                "native",
                "--ir-only",
                "--out-dir",
                "dist",
            ],
        );
        assert!(
            ir.status.success(),
            "native --ir-only build failed:\n{}",
            String::from_utf8_lossy(&ir.stderr)
        );
        return;
    }
    let build = flick_in(&root, &["build", "--target", "native", "--out-dir", "dist"]);
    assert!(
        build.status.success(),
        "native build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    for workers in ["1", "4"] {
        let run = Command::new(root.join("dist/flick-main"))
            .env("FLICK_MAX_WORKERS", workers)
            .current_dir(&root)
            .output()
            .expect("native binary executes");
        assert!(
            run.status.success(),
            "native W={workers} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
    }
}
