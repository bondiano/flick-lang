//! Backend descriptor capability alignment and cross-target Flick
//! `Atomic.Progress` preflight tests (`#1291`).

mod common;

use std::process::Command;

use common::{APP, flick_in, project};
use flick_backend::host::{Budget, WasmBackend, runtime};
use flick_backend::{Backend, BackendId, BackendPin, sha256};
use flick_backend_go::Go;
use flick_backend_js::Javascript;
use flick_backend_support::atomic_progress::AtomicProfile;

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Atomic.Progress as Progress
import Host
import Platform

is_satisfied : Progress.PreflightOutcome -> Bool
let is_satisfied out =
  match out with
  | Progress.Satisfied _ -> true
  | _ -> false

is_fallback : Progress.PreflightOutcome -> Bool
let is_fallback out =
  match out with
  | Progress.SatisfiedWithFallback _ _ -> true
  | _ -> false

is_rejected : Progress.PreflightOutcome -> Bool
let is_rejected out =
  match out with
  | Progress.Rejected _ _ -> true
  | _ -> false

main : Unit ->{Host.Console} Unit
let main () =
  let go_scalar_lf =
    is_satisfied
      (Progress.preflight
        Progress.GoNative
        Progress.ScalarFetchAddSub
        Progress.ReprInt64
        Progress.RequireLockFreeStrict)
  let go_snap_load_lf =
    is_satisfied
      (Progress.preflight
        Progress.GoNative
        Progress.SnapshotLoad
        Progress.ReprSnapshotPointer
        Progress.RequireLockFreeStrict)
  let go_retry_strict_rej =
    is_rejected
      (Progress.preflight
        Progress.GoNative
        Progress.SnapshotModifyRetry
        Progress.ReprSnapshotPointer
        Progress.RequireLockFreeStrict)
  let go_retry_fallback =
    is_fallback
      (Progress.preflight
        Progress.GoNative
        Progress.SnapshotModifyRetry
        Progress.ReprSnapshotPointer
        Progress.RequireLockFreeOrFallback)
  let js_strict_rej =
    is_rejected
      (Progress.preflight
        Progress.JsCooperative
        Progress.ScalarFetchAddSub
        Progress.ReprInt32
        Progress.RequireLockFreeStrict)
  let js_fallback =
    is_fallback
      (Progress.preflight
        Progress.JsCooperative
        Progress.ScalarFetchAddSub
        Progress.ReprInt32
        Progress.RequireLockFreeOrFallback)
  let wasm_rej =
    is_rejected
      (Progress.preflight
        Progress.WasmCore
        Progress.ScalarFetchAddSub
        Progress.ReprInt32
        Progress.RequireSemanticAtomic)
  let all_ok =
    go_scalar_lf
      && go_snap_load_lf
      && go_retry_strict_rej
      && go_retry_fallback
      && js_strict_rej
      && js_fallback
      && wasm_rej
  Platform.stdout_line ("progress_ok=" ++ show all_ok)
"#;

const EXPECTED_STDOUT: &str = "progress_ok=true\n";

#[test]
fn backend_descriptors_match_machine_readable_progress_capabilities_1291() {
    let assert_matches = |profile: AtomicProfile, caps: &[String]| {
        for &required in profile.required_descriptor_capabilities() {
            assert!(
                caps.iter().any(|c| c == required),
                "profile `{}` descriptor missing `{required}`: {caps:?}",
                profile.id()
            );
        }
        if profile != AtomicProfile::GoNative {
            assert!(
                !caps
                    .iter()
                    .any(|c| c == flick_ir::ATOMIC_PROGRESS_SCALAR_LOCK_FREE),
                "non-Go profile `{}` must not claim scalar lock-free: {caps:?}",
                profile.id()
            );
        }
    };

    let js_caps: Vec<String> = Javascript
        .describe()
        .capabilities
        .into_iter()
        .map(|c| c.name)
        .collect();
    assert_matches(AtomicProfile::JsCooperative, &js_caps);

    let go_caps: Vec<String> = Go
        .describe()
        .capabilities
        .into_iter()
        .map(|c| c.name)
        .collect();
    assert_matches(AtomicProfile::GoNative, &go_caps);

    let wasm_bytes = include_bytes!("../../backends/wasm/package/component.wasm");
    let pin = BackendPin {
        identity: BackendId {
            id: "flick/wasm".into(),
            version: env!("CARGO_PKG_VERSION").into(),
        },
        sha256: sha256(wasm_bytes),
    };
    let engine = runtime::engine(None).expect("wasmtime engine");
    let wasm_caps: Vec<String> = WasmBackend::load(&engine, pin, wasm_bytes, Budget::default())
        .expect("wasm component loads")
        .describe()
        .capabilities
        .into_iter()
        .map(|c| c.name)
        .collect();
    assert_matches(AtomicProfile::WasmCore, &wasm_caps);
    assert!(
        !wasm_caps
            .iter()
            .any(|c| c == flick_ir::ATOMIC_PROGRESS_COOPERATIVE)
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn atomic_progress_runs_on_js_1291() {
    let root = project(
        "atomic_progress_1291_js",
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
fn atomic_progress_runs_on_go_1291() {
    let root = project(
        "atomic_progress_1291_go",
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
fn atomic_progress_runs_on_vm_1291() {
    let root = project(
        "atomic_progress_1291_vm",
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
