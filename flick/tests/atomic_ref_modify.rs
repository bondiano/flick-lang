//! End-to-end tests for separated one-shot (`AtomicRef.try_modify`) and
//! retrying (`AtomicRef.modify_retry`) callbacks (`#1289`) across JS, Go, VM:
//! - forced conflict (`0 -> 1` paused before CAS while another writer publishes
//!   `10`): `try_modify` returns `Conflict (10)` with exactly 1 attempt and
//!   leaves `10` intact,
//! - same controlled conflict on `modify_retry`: attempt 1 computes `1` from
//!   `0`, conflicts with `10`, retries on attempt 2 from `10`, commits `11`,
//!   and returns only attempt 2's result while keeping the callback pure,
//! - defect thrown inside the callback before CAS leaves the current
//!   publication completely intact.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import AtomicRef
import Effect
import Flick.Defect
import Host
import Platform
import Ref

affine type OneShot = OneShot Int

consume : OneShot -> Int
let consume s =
  match s with
  | OneShot n -> n

test_try_modify_forced_conflict : Unit ->{State} Bool
let test_try_modify_forced_conflict () =
  let ref = AtomicRef.make 0
  let attempts = Ref.make 0
  let token = OneShot 1
  let hook =
    fun _ ->
      Ref.update attempts (+ 1)
      AtomicRef.store 10 ref
  let outcome =
    AtomicRef.try_modify_before_cas hook (fun cur -> (cur + 100, cur + consume token)) ref
  let conflict_ok =
    match outcome with
    | AtomicRef.Conflict obs -> AtomicRef.value obs == 10
    | AtomicRef.Committed _ _ -> false
  conflict_ok && Ref.get attempts == 1 && AtomicRef.get ref == 10

test_try_modify_commit : Unit ->{State} Bool
let test_try_modify_commit () =
  let ref = AtomicRef.make 5
  let token = OneShot 2
  match AtomicRef.try_modify (fun cur -> (cur * 10, cur + consume token)) ref with
  | AtomicRef.Committed out snap -> out == 50 && AtomicRef.value snap == 7 && AtomicRef.get ref == 7
  | AtomicRef.Conflict _ -> false

test_modify_retry_forced_conflict : Unit ->{State} Bool
let test_modify_retry_forced_conflict () =
  let ref = AtomicRef.make 0
  let attempts = Ref.make 0
  let observed_versions = Ref.make []
  let hook =
    fun attempt snap ->
      Ref.update attempts (+ 1)
      Ref.update observed_versions (++ [AtomicRef.value snap])
      if attempt == 1 then AtomicRef.store 10 ref
  let result =
    AtomicRef.modify_retry_before_cas hook (fun cur -> (cur + 1, cur + 1)) ref
  result == 11
    && AtomicRef.get ref == 11
    && Ref.get attempts == 2
    && Ref.get observed_versions == [0, 10]

test_defect_leaves_publication_intact : Unit ->{State, Async} Bool
let test_defect_leaves_publication_intact () =
  let ref = AtomicRef.make 42
  let snap0 = AtomicRef.load ref
  let caught_try =
    Effect.catch_defect
      (fun _ -> -1)
      (task {
        match AtomicRef.try_modify (fun _ -> (Flick.Defect.defect "boom_try", 99)) ref with
        | AtomicRef.Committed v _ -> v
        | AtomicRef.Conflict _ -> -2
      })
  let caught_retry =
    Effect.catch_defect
      (fun _ -> -3)
      (task { AtomicRef.modify_retry (fun _ -> (Flick.Defect.defect "boom_retry", 99)) ref })
  let after = AtomicRef.load ref
  caught_try == -1
    && caught_retry == -3
    && AtomicRef.same_publication snap0 after
    && AtomicRef.get ref == 42

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let try_conflict = test_try_modify_forced_conflict ()
  let try_commit = test_try_modify_commit ()
  let retry_conflict = test_modify_retry_forced_conflict ()
  let defect_ok = test_defect_leaves_publication_intact ()
  Platform.stdout_line
    ("try_conflict="
      ++ show try_conflict
      ++ " try_commit="
      ++ show try_commit
      ++ " retry_conflict="
      ++ show retry_conflict
      ++ " defect="
      ++ show defect_ok)
"#;

const EXPECTED_STDOUT: &str = "try_conflict=true try_commit=true retry_conflict=true defect=true\n";

#[test]
fn atomic_ref_modify_program_checks_cleanly_1289() {
    let root = project(
        "atomic_ref_modify_1289_check",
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
fn atomic_ref_modify_runs_on_js_1289() {
    let root = project(
        "atomic_ref_modify_1289_js",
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
fn atomic_ref_modify_runs_on_go_1289() {
    let root = project(
        "atomic_ref_modify_1289_go",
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
fn atomic_ref_modify_runs_on_vm_1289() {
    let root = project(
        "atomic_ref_modify_1289_vm",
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
