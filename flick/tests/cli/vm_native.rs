//! CLI integration tests for integer loops in native code and REPL tier validation.

use std::path::Path;
use std::process::{Command, Output};

use crate::common::{APP, example, project};
use crate::vm::VM_TIERS;

const LOOP_MAIN_SRC: &str = "\
module App.Main exposing (main)

import Host
import Platform

sum_loop : Int -> Int -> Int -> Int
let sum_loop n divisor seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 7 + (i / divisor)
    i = i - 1
  acc

main : Unit ->{Host.Console} Unit
let main () =
  let a = sum_loop 25 3 10
  let b = sum_loop 5 0 1
  let c = sum_loop 4 (-2) 0
  Platform.stdout_line (show a ++ \",\" ++ show b ++ \",\" ++ show c)
";

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn flick_no_path(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .output()
        .expect("flick runs without PATH")
}

#[test]
fn run_integer_loop_default_tier_matches_explicit_tiers() {
    let dir = project(
        "vm_integer_loop_tiers",
        &[("flick.toml", APP), ("src/App/Main.fl", LOOP_MAIN_SRC)],
    );
    let default_out = flick_no_path(&dir, &["run", "--target", "vm"]);
    assert!(
        default_out.status.success(),
        "default tier integer loop failed:\n{}",
        stderr(&default_out)
    );
    let expected = stdout(&default_out);
    assert!(!expected.trim().is_empty());
    for tier in VM_TIERS {
        let out = flick_no_path(&dir, &[&["run", "--target", "vm"], tier].concat());
        assert!(
            out.status.success(),
            "{tier:?} integer loop failed:\n{}",
            stderr(&out)
        );
        assert_eq!(stdout(&out), expected, "{tier:?} stdout mismatch");
    }
}

#[test]
fn test_integer_loop_suite_with_native_code_matches_reference() {
    let suite = "\
module App.LoopTest exposing (tests)

import Test

sum_mod7 : Int -> Int -> Int
let sum_mod7 n seed =
  let mut i = n
  let mut acc = seed
  while i > 0 do
    acc = acc + i % 7
    i = i - 1
  acc

tests : List Test.Test
let tests = [
  Test.group \"native loops\" [
    Test.test \"sum_mod7 positive\" (fun () -> Test.equal 37 (sum_mod7 10 10)),
    Test.test \"sum_mod7 zero\" (fun () -> Test.equal 9 (sum_mod7 0 9)),
  ],
]
";
    let dir = project(
        "vm_test_loop_native",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
            ("test/App/LoopTest.fl", suite),
        ],
    );
    let t2 = flick_no_path(
        &dir,
        &[
            "test",
            "--target",
            "vm",
            "--vm-tier",
            "engine",
            "--native",
            "on",
            "--seed",
            "7",
            "--reporter",
            "json",
        ],
    );
    assert!(
        t2.status.success(),
        "flick test --target vm --vm-tier engine --native on failed:\nstdout={}\nstderr={}",
        stdout(&t2),
        stderr(&t2)
    );
    let parsed: serde_json::Value =
        serde_json::from_str(&stdout(&t2)).expect("valid JSON test report");
    assert_eq!(parsed["passed"], 2);
    assert_eq!(parsed["failed"], 0);

    let t0 = flick_no_path(
        &dir,
        &[
            "test",
            "--target",
            "vm",
            "--vm-tier",
            "reference",
            "--seed",
            "7",
            "--reporter",
            "json",
        ],
    );
    assert!(
        t0.status.success(),
        "flick test --target vm --vm-tier reference failed:\n{}",
        stderr(&t0)
    );
    assert_eq!(
        stdout(&t2),
        stdout(&t0),
        "native code vs Reference test JSON mismatch"
    );
}

#[test]
fn build_and_run_fvm_loop_image_with_native_code() {
    let dir = project(
        "vm_fvm_loop_native",
        &[("flick.toml", APP), ("src/App/Main.fl", LOOP_MAIN_SRC)],
    );
    let build_out = flick_no_path(&dir, &["build", "--target", "vm", "--out-dir", "dist"]);
    assert!(
        build_out.status.success(),
        "flick build --target vm failed:\n{}",
        stderr(&build_out)
    );
    let image = dir.join("dist/main.fvm");
    assert!(image.is_file(), "expected {}", image.display());

    let t2 = flick_no_path(
        &dir,
        &[
            "run",
            "--target",
            "vm",
            "--vm-tier",
            "engine",
            "--native",
            "on",
            &image.to_string_lossy(),
        ],
    );
    assert!(
        t2.status.success(),
        "fvm run --vm-tier engine --native on failed:\n{}",
        stderr(&t2)
    );
    let expected = stdout(&t2);
    assert!(!expected.trim().is_empty());

    let image = image.to_string_lossy();
    for tier in &VM_TIERS[..2] {
        let out = flick_no_path(
            &dir,
            &[&["run", "--target", "vm"], *tier, &[&image]].concat(),
        );
        assert!(
            out.status.success(),
            "fvm run {tier:?} failed:\n{}",
            stderr(&out)
        );
        assert_eq!(stdout(&out), expected, "fvm {tier:?} stdout mismatch");
    }
}

#[test]
fn manifest_engine_with_native_code_executes_integer_loop() {
    let manifest = concat!(
        "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"vm\"

[target.vm]
tier = \"engine\"
native = true
",
        crate::official_packages!()
    );
    let dir = project(
        "vm_manifest_native",
        &[("flick.toml", manifest), ("src/App/Main.fl", LOOP_MAIN_SRC)],
    );
    let manifest_run = flick_no_path(&dir, &["run"]);
    assert!(
        manifest_run.status.success(),
        "manifest [target.vm] tier = \"engine\", native = true failed:\n{}",
        stderr(&manifest_run)
    );
    let reference_run = flick_no_path(&dir, &["run", "--target", "vm", "--vm-tier", "reference"]);
    assert!(
        reference_run.status.success(),
        "Reference comparison failed:\n{}",
        stderr(&reference_run)
    );
    assert_eq!(stdout(&manifest_run), stdout(&reference_run));
}

#[test]
fn repl_rejects_unsupported_vm_tiers_with_p012() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = flick_no_path(&repo, &["repl", "--vm-tier", "engine"]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let err = stderr(&out);
    assert!(
        err.contains("FLICK-P012") && err.contains("--vm-tier engine"),
        "expected FLICK-P012 for repl --vm-tier engine, got:\n{err}"
    );
    for old in ["1", "2"] {
        let out = flick_no_path(&repo, &["repl", "--vm-tier", old]);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let err = stderr(&out);
        assert!(
            err.contains("FLICK-P058") && err.contains(&format!("VM tier `{old}` was renamed")),
            "expected FLICK-P058 for repl --vm-tier {old}, got:\n{err}"
        );
    }
}

#[test]
fn test_timeout_preempts_tight_integer_loop_with_native_code() {
    let suite = "\
module App.LoopTimeoutTest exposing (tests)

import Test

spin_loop : Int -> Int
let spin_loop n =
  let mut i = n
  let mut acc = 0
  while i > 0 do
    acc = acc + 1
  acc

tests : List Test.Test
let tests = [
  Test.timeout 1 (Test.test \"infinite_int_loop\" (fun () -> Test.equal 0 (spin_loop 10))),
]
";
    let dir = project(
        "vm_native_loop_timeout",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
            ("test/App/LoopTimeoutTest.fl", suite),
        ],
    );
    let out = flick_no_path(
        &dir,
        &[
            "test",
            "--target",
            "vm",
            "--vm-tier",
            "engine",
            "--native",
            "on",
            "--reporter",
            "json",
        ],
    );
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 on timed-out integer loop:\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
    let parsed: serde_json::Value =
        serde_json::from_str(&stdout(&out)).expect("valid JSON timeout report");
    assert_eq!(parsed["passed"], 0);
    assert_eq!(parsed["failed"], 1);
    assert_eq!(parsed["tests"][0]["status"], "failed");
    assert_eq!(parsed["tests"][0]["kind"], "timeout");
}

#[test]
fn examples_mtl_planner_and_capabilities_run_with_native_code() {
    let mtl = example("mtl", "vm_native_mtl");
    let test_out = flick_no_path(
        &mtl,
        &[
            "test",
            "test/App/PlanTest.fl",
            "--target",
            "vm",
            "--vm-tier",
            "engine",
            "--native",
            "on",
            "--reporter",
            "json",
        ],
    );
    assert!(
        test_out.status.success(),
        "examples/mtl PlanTest --vm-tier engine --native on failed:\n{}",
        stderr(&test_out)
    );
    let parsed: serde_json::Value =
        serde_json::from_str(&stdout(&test_out)).expect("valid JSON PlanTest report");
    assert_eq!(parsed["passed"], 8);
    assert_eq!(parsed["failed"], 0);

    let cap_out = flick_no_path(
        &mtl,
        &[
            "run",
            "--target",
            "vm",
            "--vm-tier",
            "engine",
            "--native",
            "on",
            "--entry",
            "App.Capabilities",
        ],
    );
    assert!(
        cap_out.status.success(),
        "examples/mtl App.Capabilities --vm-tier engine --native on failed:\n{}",
        stderr(&cap_out)
    );
    assert_eq!(
        stdout(&cap_out),
        "identity ok=5 state=15 log=begin,done\n\
         identity error=negative state=10 log=begin\n\
         eff ok=5 state=15 log=begin,done\n\
         eff error=negative state=10 log=begin\n"
    );
}
