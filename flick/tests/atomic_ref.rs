//! End-to-end tests for versioned `AtomicRef` snapshot publication (`#1288`)
//! across JS, Go, and VM:
//! - concurrent writers publishing `(n, n)` never expose a torn pair,
//! - retained old snapshots stay readable after newer publications,
//! - forced `A -> B -> A` rejects stale tokens while current-token CAS commits,
//!   including on a payload type without an `Eq` instance,
//! - cross-`AtomicRef` tokens never commit against a different ref.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import AtomicRef
import Effect
import Host
import Platform

// Intentionally has NO `Eq` instance.
type NoEq =
  | ValA Int
  | ValB Int
  | ValC Int

decode : NoEq -> Int
let decode v =
  match v with
  | ValA n -> n
  | ValB n -> n + 100
  | ValC n -> n + 200

check_aba_and_retained : Unit ->{State} Bool
let check_aba_and_retained () =
  let r1 = AtomicRef.make (ValA 7)
  let r2 = AtomicRef.make (ValA 7)
  let t0 = AtomicRef.load r1
  let other0 = AtomicRef.load r2
  let cross_ok = AtomicRef.compare_and_set other0 (ValC 9) r1
  let swapped = AtomicRef.swap (ValB 1) r1
  let t2 = AtomicRef.publish (ValA 7) r1
  let stale_cas = AtomicRef.compare_and_set t0 (ValC 3) r1
  let stale_cx_ok =
    match AtomicRef.compare_exchange t0 (ValC 3) r1 with
    | Ok _ -> false
    | Err obs ->
      AtomicRef.same_publication obs t2
        && AtomicRef.version obs == 2i64
        && decode (AtomicRef.value obs) == 7
  let fresh_cx_ok =
    match AtomicRef.compare_exchange t2 (ValC 5) r1 with
    | Ok committed ->
      AtomicRef.version committed == 3i64 && decode (AtomicRef.value committed) == 205
    | Err _ -> false
  let old_intact =
    decode (AtomicRef.value t0) == 7
      && AtomicRef.version t0 == 0i64
      && AtomicRef.same_publication swapped t0
      && not (AtomicRef.same_publication t0 t2)
      && not (AtomicRef.same_publication t0 other0)
  not cross_ok && not stale_cas && stale_cx_ok && fresh_cx_ok && old_intact

quiet : Failure e -> Unit
let quiet _ = ()

write_pairs : AtomicRef.AtomicRef (Int, Int) -> Int -> Int ->{State, Async} Unit
let rec write_pairs ref base remaining =
  if remaining <= 0 then
    ()
  else
    let n = base + remaining
    AtomicRef.store (n, n) ref
    Effect.yield_now ()
    write_pairs ref base (remaining - 1)

read_pairs : AtomicRef.AtomicRef (Int, Int) -> Int -> Bool ->{State, Async} Bool
let rec read_pairs ref remaining all_ok =
  if remaining <= 0 then
    all_ok
  else
    let (pa, pb) = AtomicRef.get ref
    let coherent = pa == pb
    Effect.yield_now ()
    read_pairs ref (remaining - 1) (all_ok && coherent)

check_coherent_pairs : Unit ->{State, Async} Bool
let check_coherent_pairs () = scope sc {
  let ref = AtomicRef.make (0, 0)
  let saved0 = AtomicRef.load ref
  let w1 = Fiber.spawn sc quiet (task { write_pairs ref 100 20 })
  let w2 = Fiber.spawn sc quiet (task { write_pairs ref 200 20 })
  let r1 = Fiber.spawn sc quiet (task { read_pairs ref 30 true })
  let r2 = Fiber.spawn sc quiet (task { read_pairs ref 30 true })
  Fiber.join w1
  Fiber.join w2
  let ok1 = Fiber.join r1
  let ok2 = Fiber.join r2
  let (ca, cb) = AtomicRef.get ref
  ok1 && ok2 && ca == cb && AtomicRef.value saved0 == (0, 0)
}

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let aba_ok = check_aba_and_retained ()
  let pairs_ok = check_coherent_pairs ()
  Platform.stdout_line ("aba=" ++ show aba_ok ++ " pairs=" ++ show pairs_ok)
"#;

const EXPECTED_STDOUT: &str = "aba=true pairs=true\n";

#[test]
fn atomic_ref_program_checks_cleanly_1288() {
    let root = project(
        "atomic_ref_1288_check",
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
fn atomic_ref_runs_on_js_1288() {
    let root = project(
        "atomic_ref_1288_js",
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
fn atomic_ref_runs_on_go_1288() {
    let root = project(
        "atomic_ref_1288_go",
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
fn atomic_ref_runs_on_vm_1288() {
    let root = project(
        "atomic_ref_1288_vm",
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
