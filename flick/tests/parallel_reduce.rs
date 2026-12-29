//! End-to-end tests for deterministic fixed-grouping `Parallel.reduce`,
//! `Parallel.scan_inclusive`, and `Parallel.scan_exclusive` (`#1308`) across
//! `flick/js`, `flick/go` (real multi-goroutine workers verified under
//! the Go race detector), and `flick/vm`:
//! - IEEE-754 Binary64 floating-point golden vectors (`[1e16, -1e16, 1.0]`,
//!   `[0.0, 1e16, -1e16, 1.0]`, `[1.0, 1e16, -1e16, 1.0]`) proving exact
//!   bit-identical results independent of worker count (`Sequential`,
//!   `Workers 1/2/3/4/8`) and matching `reduce_reference`, while depending
//!   deterministically on logical `chunk_size`.
//! - Non-associative string parenthesization proving identical tree grouping
//!   across empty, singleton, odd, even, and uneven partitions for `reduce`,
//!   `scan_inclusive`, and `scan_exclusive`.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Host
import Parallel
import Platform

paren : (String -> String -> String)^{}
let paren a b = "(" ++ a ++ "+" ++ b ++ ")"

check_float_reduce_case : List Float -> Int -> Float ->{State, Async} Bool
let check_float_reduce_case xs chunk_size expected =
  let ref_val = Parallel.reduce_reference (Parallel.sequential chunk_size) 0.0 (+) xs
  ref_val == expected
    && Parallel.reduce (Parallel.sequential chunk_size) 0.0 (+) xs == expected
    && Parallel.reduce (Parallel.workers 1 chunk_size) 0.0 (+) xs == expected
    && Parallel.reduce (Parallel.workers 2 chunk_size) 0.0 (+) xs == expected
    && Parallel.reduce (Parallel.workers 3 chunk_size) 0.0 (+) xs == expected
    && Parallel.reduce (Parallel.workers 4 chunk_size) 0.0 (+) xs == expected
    && Parallel.reduce (Parallel.workers 8 chunk_size) 0.0 (+) xs == expected

check_float_goldens : Unit ->{State, Async} Bool
let check_float_goldens () =
  let big = 10000000000000000.0
  let neg = -10000000000000000.0
  check_float_reduce_case [] 2 0.0
    && check_float_reduce_case [42.5] 2 42.5
    && check_float_reduce_case [big, neg, 1.0] 2 1.0
    && check_float_reduce_case [0.0, big, neg, 1.0] 2 0.0
    && check_float_reduce_case [0.0, big, neg, 1.0] 4 1.0
    && check_float_reduce_case [1.0, big, neg, 1.0] 2 0.0

check_tree_case : List String -> Int ->{State, Async} Bool
let check_tree_case xs chunk_size =
  let exp_red = Parallel.reduce_reference (Parallel.sequential chunk_size) "Z" paren xs
  let exp_inc = Parallel.scan_inclusive_reference (Parallel.sequential chunk_size) paren xs
  let exp_exc = Parallel.scan_exclusive_reference (Parallel.sequential chunk_size) "Z" paren xs
  Parallel.reduce (Parallel.sequential chunk_size) "Z" paren xs == exp_red
    && Parallel.reduce (Parallel.workers 1 chunk_size) "Z" paren xs == exp_red
    && Parallel.reduce (Parallel.workers 2 chunk_size) "Z" paren xs == exp_red
    && Parallel.reduce (Parallel.workers 3 chunk_size) "Z" paren xs == exp_red
    && Parallel.reduce (Parallel.workers 4 chunk_size) "Z" paren xs == exp_red
    && Parallel.reduce (Parallel.workers 8 chunk_size) "Z" paren xs == exp_red
    && Parallel.scan_inclusive (Parallel.sequential chunk_size) paren xs == exp_inc
    && Parallel.scan_inclusive (Parallel.workers 1 chunk_size) paren xs == exp_inc
    && Parallel.scan_inclusive (Parallel.workers 2 chunk_size) paren xs == exp_inc
    && Parallel.scan_inclusive (Parallel.workers 3 chunk_size) paren xs == exp_inc
    && Parallel.scan_inclusive (Parallel.workers 4 chunk_size) paren xs == exp_inc
    && Parallel.scan_inclusive (Parallel.workers 8 chunk_size) paren xs == exp_inc
    && Parallel.scan_exclusive (Parallel.sequential chunk_size) "Z" paren xs == exp_exc
    && Parallel.scan_exclusive (Parallel.workers 1 chunk_size) "Z" paren xs == exp_exc
    && Parallel.scan_exclusive (Parallel.workers 2 chunk_size) "Z" paren xs == exp_exc
    && Parallel.scan_exclusive (Parallel.workers 3 chunk_size) "Z" paren xs == exp_exc
    && Parallel.scan_exclusive (Parallel.workers 4 chunk_size) "Z" paren xs == exp_exc
    && Parallel.scan_exclusive (Parallel.workers 8 chunk_size) "Z" paren xs == exp_exc

check_tree_goldens : Unit ->{State, Async} Bool
let check_tree_goldens () =
  let five = ["a", "b", "c", "d", "e"]
  let seven = ["a", "b", "c", "d", "e", "f", "g"]
  let red5 = Parallel.reduce (Parallel.workers 4 2) "Z" paren five
  let exact5 = red5 == "(((a+b)+(c+d))+e)"
  exact5
    && check_tree_case [] 2
    && check_tree_case ["x"] 2
    && check_tree_case ["a", "b"] 2
    && check_tree_case ["a", "b", "c"] 2
    && check_tree_case five 1
    && check_tree_case five 2
    && check_tree_case five 3
    && check_tree_case seven 2
    && check_tree_case seven 3
    && check_tree_case seven 4

check_int_scans : Unit ->{State, Async} Bool
let check_int_scans () =
  let xs = [10, 20, 30, 40, 50]
  let inc = Parallel.scan_inclusive (Parallel.workers 4 2) (+) xs
  let exc = Parallel.scan_exclusive (Parallel.workers 4 2) 0 (+) xs
  let empty_inc = Parallel.scan_inclusive (Parallel.workers 4 2) (+) []
  let empty_exc = Parallel.scan_exclusive (Parallel.workers 4 2) 0 (+) []
  let single_exc = Parallel.scan_exclusive (Parallel.workers 4 2) 0 (+) [42]
  inc == [10, 30, 60, 100, 150]
    && exc == ([0, 10, 30, 60, 100], 150)
    && empty_inc == []
    && empty_exc == ([], 0)
    && single_exc == ([0], 42)

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let fp = check_float_goldens ()
  let tree = check_tree_goldens ()
  let scans = check_int_scans ()
  Platform.stdout_line ("fp=" ++ show fp ++ " tree=" ++ show tree ++ " scans=" ++ show scans)
"#;

const EXPECTED_STDOUT: &str = "fp=true tree=true scans=true\n";

#[test]
fn parallel_reduce_checks_cleanly_1308() {
    let root = project(
        "parallel_reduce_1308_check",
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
fn parallel_reduce_runs_on_js_1308() {
    let root = project(
        "parallel_reduce_1308_js",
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
fn parallel_reduce_runs_on_go_with_race_1308() {
    let root = project(
        "parallel_reduce_1308_go",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    common::assert_go_race_stdout(&root, EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn parallel_reduce_runs_on_vm_1308() {
    let root = project(
        "parallel_reduce_1308_vm",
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
fn parallel_reduce_runs_on_native_2569() {
    let manifest = APP.replace(
        "[tools]\n",
        "[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\"]\n",
    );
    let root = project(
        "parallel_reduce_2569_native",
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
