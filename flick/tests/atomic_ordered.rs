//! End-to-end tests for validated memory-order arguments (`Atomic.Ordered`,
//! `#1287`) across JS, Go, and VM:
//! - default `Atomic.*` and explicit `Atomic.Ordered.* SeqCst` agree on the
//!   same trace,
//! - acquire-load / release-store publication litmus test satisfies visibility,
//! - exhaustive 40-case executable legality matrix for dynamic orders
//!   (5 loads, 5 stores, 5 RMW, 25 CAS pairs) and no-mutation guarantee on
//!   invalid dynamic orders.

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Atomic
import Atomic.Ordered as Ordered
import Effect
import Host
import List
import Platform
import Record

type alias PubCell = { atomic payload : Int; atomic ready : Bool }

run_default_trace : Unit ->{State} List Int
let run_default_trace () =
  let c : { atomic x : Int } = { x = 10 }
  let a = Atomic.fetch_add_field (Record.label : Record.Label "x") 5 c
  let b = Atomic.swap_field (Record.label : Record.Label "x") 20 c
  let _ = Atomic.compare_and_set_field (Record.label : Record.Label "x") 20 30 c
  let d = Atomic.fetch_sub_field (Record.label : Record.Label "x") 7 c
  Atomic.store_field (Record.label : Record.Label "x") 99 c
  let e = Atomic.load_field (Record.label : Record.Label "x") c
  [a, b, d, e]

run_explicit_seqcst_trace : Unit ->{State} List Int
let run_explicit_seqcst_trace () =
  let c : { atomic x : Int } = { x = 10 }
  let a = Ordered.fetch_add_field Ordered.SeqCst (Record.label : Record.Label "x") 5 c
  let b = Ordered.swap_field Ordered.SeqCst (Record.label : Record.Label "x") 20 c
  let _ =
    Ordered.compare_and_set_field Ordered.SeqCst Ordered.SeqCst (Record.label : Record.Label "x") 20 30 c
  let d = Ordered.fetch_sub_field Ordered.SeqCst (Record.label : Record.Label "x") 7 c
  Ordered.store_field Ordered.SeqCst (Record.label : Record.Label "x") 99 c
  let e = Ordered.load_field Ordered.SeqCst (Record.label : Record.Label "x") c
  [a, b, d, e]

quiet : Failure e -> Unit
let quiet _ = ()

await_publication : PubCell ->{State, Async} Int
let rec await_publication cell =
  if Ordered.load_field Ordered.Acquire (Record.label : Record.Label "ready") cell then
    Ordered.load_field Ordered.Relaxed (Record.label : Record.Label "payload") cell
  else
    Effect.yield_now ()
    await_publication cell

run_publication_litmus : Int ->{State, Async} Bool
let run_publication_litmus expected = scope sc {
  let cell : PubCell = { payload = 0; ready = false }
  let reader = Fiber.spawn sc quiet (task { await_publication cell })
  let writer =
    Fiber.spawn sc quiet (task {
      Ordered.store_field Ordered.Relaxed (Record.label : Record.Label "payload") expected cell
      Ordered.store_field Ordered.Release (Record.label : Record.Label "ready") true cell
    })
  Fiber.join writer
  let observed = Fiber.join reader
  observed == expected
}

all_orders : List Ordered.MemoryOrder
let all_orders =
  [
    Ordered.OrderRelaxed,
    Ordered.OrderAcquire,
    Ordered.OrderRelease,
    Ordered.OrderAcqRel,
    Ordered.OrderSeqCst,
  ]

is_ok : Result e a -> Bool
let is_ok r =
  match r with
  | Ok _ -> true
  | Err _ -> false

count_ok : List Bool -> Int
let count_ok xs = List.length (List.filter identity xs)

check_legality_matrix : Unit ->{State} (Int, Int, Int, Int, Bool)
let check_legality_matrix () =
  let c : { atomic v : Int } = { v = 50 }
  let loads = count_ok (List.map (fun o -> is_ok (Ordered.validate_load_order o)) all_orders)
  let stores = count_ok (List.map (fun o -> is_ok (Ordered.validate_store_order o)) all_orders)
  let rmws = count_ok (List.map (fun o -> is_ok (Ordered.validate_rmw_order o)) all_orders)
  let cas_flags =
    List.flat_map
      (fun s -> List.map (fun f -> is_ok (Ordered.validate_cas_orders s f)) all_orders)
      all_orders
  let cas = count_ok cas_flags
  let bad_load = Ordered.try_load_field Ordered.OrderRelease (Record.label : Record.Label "v") c
  let bad_store =
    Ordered.try_store_field Ordered.OrderAcquire (Record.label : Record.Label "v") 999 c
  let bad_cas =
    Ordered.try_compare_and_set_field Ordered.OrderSeqCst Ordered.OrderRelease (Record.label : Record.Label "v") 50 999 c
  let intact = Atomic.load_field (Record.label : Record.Label "v") c == 50
  let rejected_ok =
    bad_load == Err (Ordered.InvalidLoadOrder Ordered.OrderRelease)
      && bad_store == Err (Ordered.InvalidStoreOrder Ordered.OrderAcquire)
      && bad_cas == Err (Ordered.InvalidCasFailureOrder Ordered.OrderSeqCst Ordered.OrderRelease)
      && intact
  (loads, stores, rmws, cas, rejected_ok)

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let parity = run_default_trace () == run_explicit_seqcst_trace ()
  let litmus =
    run_publication_litmus 42 && run_publication_litmus 777 && run_publication_litmus 1287
  let (loads, stores, rmws, cas, rejected_ok) = check_legality_matrix ()
  Platform.stdout_line
    ("parity="
      ++ show parity
      ++ " litmus="
      ++ show litmus
      ++ " matrix="
      ++ show loads
      ++ "/"
      ++ show stores
      ++ "/"
      ++ show rmws
      ++ "/"
      ++ show cas
      ++ " rejected="
      ++ show rejected_ok)
"#;

const EXPECTED_STDOUT: &str = "parity=true litmus=true matrix=3/3/5/9 rejected=true\n";

#[test]
fn atomic_ordered_program_checks_cleanly_1287() {
    let root = project(
        "atomic_ordered_1287_check",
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
fn atomic_ordered_runs_on_js_1287() {
    let root = project(
        "atomic_ordered_1287_js",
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
fn atomic_ordered_runs_on_go_1287() {
    let root = project(
        "atomic_ordered_1287_go",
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
fn atomic_ordered_runs_on_vm_1287() {
    let root = project(
        "atomic_ordered_1287_vm",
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
