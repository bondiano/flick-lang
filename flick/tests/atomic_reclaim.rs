//! End-to-end paused-reader, writer-churn, reader-cancellation, and backend
//! reclamation-profile gating tests (`#1290`).

mod common;

use std::process::Command;

use common::{APP, flick_in, project};
use flick_backend::host::{Budget, WasmBackend, runtime};
use flick_backend::{Backend, BackendId, BackendPin, sha256};
use flick_backend_go::Go;
use flick_backend_js::Javascript;

const MAIN_FL: &str = r#"module App.Main exposing (main)

import AtomicRef
import Deferred
import Effect
import Host
import Platform

quiet : Failure e -> Unit
let quiet _ = ()

churn_writes : AtomicRef.AtomicRef String -> Int -> Int ->{State, Async} Unit
let rec churn_writes ref current limit =
  if current > limit then
    ()
  else
    AtomicRef.store ("v" ++ show current) ref
    if current % 25 == 0 then Effect.yield_now ()
    churn_writes ref (current + 1) limit

test_paused_reader_and_churn : Unit ->{State, Async} Bool
let test_paused_reader_and_churn () = scope sc {
  let ref = AtomicRef.make "v0"
  let reader_paused = Deferred.make ()
  let churn_done = Deferred.make ()
  let reader =
    Fiber.spawn sc quiet (task {
      let snap0 = AtomicRef.load ref
      let _ = Deferred.succeed () reader_paused
      Deferred.await_ churn_done
      let val_ok = AtomicRef.value snap0 == "v0" && AtomicRef.version snap0 == 0i64
      let stale_rejected = not (AtomicRef.compare_and_set snap0 "stale" ref)
      val_ok && stale_rejected
    })
  let writer =
    Fiber.spawn sc quiet (task {
      Deferred.await_ reader_paused
      churn_writes ref 1 200
      let _ = Deferred.succeed () churn_done
      ()
    })
  Fiber.join writer
  let reader_ok = Fiber.join reader
  let cur_ok = AtomicRef.get ref == "v200"
  reader_ok && cur_ok
}

test_cancelled_reader_and_quiescent_continue : Unit ->{State, Async} Bool
let test_cancelled_reader_and_quiescent_continue () = scope sc {
  let ref = AtomicRef.make "init"
  let loaded = Deferred.make ()
  let hold = Deferred.make ()
  let doomed =
    Fiber.spawn sc quiet (task {
      let snap = AtomicRef.load ref
      let _ = Deferred.succeed () loaded
      Deferred.await_ hold
      AtomicRef.value snap
    })
  Deferred.await_ loaded
  Fiber.interrupt doomed
  churn_writes ref 1 80
  let cur = AtomicRef.load ref
  let committed = AtomicRef.compare_and_set cur "final" ref
  committed && AtomicRef.get ref == "final"
}

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let paused_ok = test_paused_reader_and_churn ()
  let cancel_ok = test_cancelled_reader_and_quiescent_continue ()
  Platform.stdout_line ("paused=" ++ show paused_ok ++ " cancel=" ++ show cancel_ok)
"#;

const EXPECTED_STDOUT: &str = "paused=true cancel=true\n";

#[test]
fn enabled_and_unsupported_profiles_report_publication_reclamation_truthfully_1290() {
    let js_caps: Vec<String> = Javascript
        .describe()
        .capabilities
        .into_iter()
        .map(|c| c.name)
        .collect();
    assert!(
        js_caps
            .iter()
            .any(|c| c == flick_ir::STORAGE_PUBLICATION_CAPABILITY)
    );
    assert!(
        js_caps
            .iter()
            .any(|c| c == flick_ir::STORAGE_PUBLICATION_GC_STRATEGY)
    );

    let go_caps: Vec<String> = Go
        .describe()
        .capabilities
        .into_iter()
        .map(|c| c.name)
        .collect();
    assert!(
        go_caps
            .iter()
            .any(|c| c == flick_ir::STORAGE_PUBLICATION_CAPABILITY)
    );
    assert!(
        go_caps
            .iter()
            .any(|c| c == flick_ir::STORAGE_PUBLICATION_GC_STRATEGY)
    );

    // Wasm backend lacks a verified concurrent publication reclamation strategy:
    // its descriptor must NOT advertise `storage.publication` and check_target rejects it.
    let wasm_bytes = include_bytes!("../../backends/wasm/package/component.wasm");
    let pin = BackendPin {
        identity: BackendId {
            id: "flick/wasm".into(),
            version: env!("CARGO_PKG_VERSION").into(),
        },
        sha256: sha256(wasm_bytes),
    };
    let engine = runtime::engine(None).expect("wasmtime engine");
    let wasm_backend = WasmBackend::load(&engine, pin, wasm_bytes, Budget::default())
        .expect("wasm backend component loads");
    let wasm_caps: Vec<String> = wasm_backend
        .describe()
        .capabilities
        .into_iter()
        .map(|c| c.name)
        .collect();
    assert!(
        !wasm_caps
            .iter()
            .any(|c| c == flick_ir::STORAGE_PUBLICATION_CAPABILITY),
        "wasm profile without verified reclamation strategy must not advertise storage.publication: {wasm_caps:?}"
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn atomic_reclaim_runs_on_js_1290() {
    let root = project(
        "atomic_reclaim_1290_js",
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
fn atomic_reclaim_runs_on_go_1290() {
    let root = project(
        "atomic_reclaim_1290_go",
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
fn atomic_reclaim_runs_on_vm_1290() {
    let root = project(
        "atomic_reclaim_1290_vm",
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
