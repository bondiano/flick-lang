//! End-to-end tests for deterministic stable `Parallel.sort` and
//! `Parallel.sort_by` (`#1309`) across `flick/js`, `flick/go` (real
//! multi-goroutine execution verified with the Go race detector), and `flick/vm`:
//! - Differential equivalence against `List.sort`, `List.sort_by`,
//!   `Parallel.sort_reference`, and `Parallel.sort_by_reference` across
//!   `Sequential`, `Workers 1`, `Workers 2`, `Workers 4`, and `Workers 8` on
//!   empty, singleton, sorted, reverse-sorted, all-equal, duplicate-heavy,
//!   odd, uneven, and LCG pseudo-random inputs.
//! - Tagged-tie stability regression: `[{ key; orig; tag }, ...]` with heavy
//!   duplicate keys proves equal keys strictly preserve original index order
//!   across every worker count and chunk size.
//! - Read-only immutable priority lookup (`HashMap`) captured by comparator.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import EqHash
import HashMap
import Host
import List
import Option
import Parallel
import Platform

type alias Tagged = { key : Int; orig : Int; tag : String }

lcg_ints : Int -> Int -> List Int -> List Int
let lcg_ints count seed acc =
  if count <= 0 then
    List.reverse acc
  else
    let next = (seed * 1103515245 + 12345) % 2147483647
    let val = (next / 65536) % 19 - 9
    lcg_ints (count - 1) next ([val] ++ acc)

make_tagged : List Int -> Int -> List Tagged -> List Tagged
let make_tagged keys idx acc =
  match keys with
  | [] -> List.reverse acc
  | [k, ...rest] ->
    let item : Tagged = { key = k; orig = idx; tag = "e" ++ show idx }
    make_tagged rest (idx + 1) ([item] ++ acc)

is_stably_sorted : List Tagged -> Bool
let is_stably_sorted xs =
  match xs with
  | [] -> true
  | [_] -> true
  | [a, b, ...rest] ->
    let ok = a.key < b.key || (a.key == b.key && a.orig < b.orig)
    ok && is_stably_sorted ([b] ++ rest)

check_sort_ints_case : List Int -> Int ->{State, Async} Bool
let check_sort_ints_case xs chunk_size =
  let exp = List.sort xs
  let ref_val = Parallel.sort_reference xs
  ref_val == exp
    && Parallel.sort (Parallel.sequential chunk_size) xs == exp
    && Parallel.sort (Parallel.workers 1 chunk_size) xs == exp
    && Parallel.sort (Parallel.workers 2 chunk_size) xs == exp
    && Parallel.sort (Parallel.workers 4 chunk_size) xs == exp
    && Parallel.sort (Parallel.workers 8 chunk_size) xs == exp

check_sort_ints_all : Unit ->{State, Async} Bool
let check_sort_ints_all () =
  let sorted = [1, 2, 3, 4, 5, 6, 7, 8, 9]
  let rev = [9, 8, 7, 6, 5, 4, 3, 2, 1]
  let eqs = [5, 5, 5, 5, 5, 5, 5]
  let dups = [3, 1, 2, 1, 3, 2, 0, -1, 3, 1, 0, 2, -1]
  let r1 = lcg_ints 29 42 []
  let r2 = lcg_ints 47 9001 []
  check_sort_ints_case [] 3
    && check_sort_ints_case [7] 3
    && check_sort_ints_case [2, 1] 1
    && check_sort_ints_case sorted 3
    && check_sort_ints_case rev 3
    && check_sort_ints_case eqs 2
    && check_sort_ints_case dups 2
    && check_sort_ints_case dups 4
    && check_sort_ints_case r1 4
    && check_sort_ints_case r2 5

check_stability_case : List Int -> Int ->{State, Async} Bool
let check_stability_case keys chunk_size =
  let items = make_tagged keys 0 []
  cmp : (Tagged -> Tagged -> Ordering)^{}
  let cmp a b = compare a.key b.key
  let exp = List.sort_by cmp items
  let ref_val = Parallel.sort_by_reference cmp items
  let r_seq = Parallel.sort_by (Parallel.sequential chunk_size) cmp items
  let r_w1 = Parallel.sort_by (Parallel.workers 1 chunk_size) cmp items
  let r_w2 = Parallel.sort_by (Parallel.workers 2 chunk_size) cmp items
  let r_w4 = Parallel.sort_by (Parallel.workers 4 chunk_size) cmp items
  let r_w8 = Parallel.sort_by (Parallel.workers 8 chunk_size) cmp items
  ref_val == exp
    && is_stably_sorted exp
    && r_seq == exp
    && r_w1 == exp
    && r_w2 == exp
    && r_w4 == exp
    && r_w8 == exp

check_stability_all : Unit ->{State, Async} Bool
let check_stability_all () =
  let heavy_ties = [2, 0, 2, 1, 0, 2, 1, 0, 1, 2, 0, 1, 2, 0, 0, 1, 2]
  let all_same = [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
  let rand_keys = lcg_ints 35 777 []
  check_stability_case [] 2
    && check_stability_case [3] 2
    && check_stability_case all_same 3
    && check_stability_case heavy_ties 1
    && check_stability_case heavy_ties 2
    && check_stability_case heavy_ties 3
    && check_stability_case heavy_ties 5
    && check_stability_case rand_keys 4

check_priority_lookup : Unit ->{State, Async} Bool
let check_priority_lookup () =
  let prio = HashMap.from_list EqHash.canonical [("urgent", 0), ("high", 1), ("normal", 2), ("low", 3)]
  let items = [
    ("low", 0),
    ("normal", 1),
    ("urgent", 2),
    ("high", 3),
    ("normal", 4),
    ("urgent", 5),
    ("low", 6),
    ("high", 7),
  ]
  cmp : ((String, Int) -> (String, Int) -> Ordering)^{}
  let cmp (k1, _) (k2, _) =
    compare (Option.with_default 99 (HashMap.lookup k1 prio)) (Option.with_default 99 (HashMap.lookup k2 prio))
  let exp = List.sort_by cmp items
  Parallel.sort_by (Parallel.sequential 2) cmp items == exp
    && Parallel.sort_by (Parallel.workers 2 2) cmp items == exp
    && Parallel.sort_by (Parallel.workers 4 3) cmp items == exp
    && exp == [
      ("urgent", 2),
      ("urgent", 5),
      ("high", 3),
      ("high", 7),
      ("normal", 1),
      ("normal", 4),
      ("low", 0),
      ("low", 6),
    ]

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let ints = check_sort_ints_all ()
  let stab = check_stability_all ()
  let prio = check_priority_lookup ()
  Platform.stdout_line ("ints=" ++ show ints ++ " stab=" ++ show stab ++ " prio=" ++ show prio)
"#;

const EXPECTED_STDOUT: &str = "ints=true stab=true prio=true\n";

#[test]
fn parallel_sort_checks_cleanly_1309() {
    let root = project(
        "parallel_sort_1309_check",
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
fn parallel_sort_runs_on_js_1309() {
    let root = project(
        "parallel_sort_1309_js",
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
fn parallel_sort_runs_on_go_with_race_1309() {
    let root = project(
        "parallel_sort_1309_go",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    common::assert_go_race_stdout(&root, EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn parallel_sort_runs_on_vm_1309() {
    let root = project(
        "parallel_sort_1309_vm",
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
fn parallel_sort_runs_on_native_2569() {
    let manifest = APP.replace(
        "[tools]\n",
        "[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    );
    let root = project(
        "parallel_sort_2569_native",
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
