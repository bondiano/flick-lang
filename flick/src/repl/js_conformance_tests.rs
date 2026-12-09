//! Backend-neutral conformance and `#1013` acceptance tests against the real
//! pinned `backends/js/package/component.wasm` running in a persistent Node.js
//! process on Flick's `rt` runtime.

use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use flick_backend::host::{Budget, WasmBackend, runtime};
use flick_backend::{BackendPin, Environment};
use flick_core::repl::PrintOptions;

use super::backend_engine::BackendReplEngine;
use super::engine::{EngineResponse, ReplEngine};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;

fn open_pinned_js_engine(interrupt_grace: Duration) -> BackendReplEngine {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root")
        .to_path_buf();
    let pkg_dir = repo.join("backends/js/package");
    let pin: BackendPin = serde_json::from_slice(
        &fs::read(pkg_dir.join("backend.json")).expect("read js backend.json"),
    )
    .expect("parse js backend.json");
    let wasm = fs::read(pkg_dir.join("component.wasm")).expect("read js component.wasm");
    let engine = runtime::engine(None).expect("wasmtime engine");
    let backend =
        Arc::new(WasmBackend::load(&engine, pin.clone(), &wasm, Budget::default()).expect("load"));
    let environment = Environment {
        backend: "js".to_owned(),
        platform: "node".to_owned(),
    };
    BackendReplEngine::open_with_project(
        "js",
        backend,
        pin,
        environment,
        Vec::new(),
        PrintOptions::default(),
        interrupt_grace,
        Some(&repo),
    )
    .expect("open live js repl session")
}

fn eval_ok(engine: &mut dyn ReplEngine, phrase: &str) -> EngineResponse {
    engine.eval(phrase, Arc::new(AtomicBool::new(false)))
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_live_session_matches_vm_on_five_phrase_conformance_sequence() {
    let phrases = [
        "let x = 10",
        "let y = x + 5",
        "let x = 20",
        "x + y",
        "type error Boom = Boom String",
        "task { Fail.fail (Boom \"oops\") }",
        "x + y",
    ];
    let mut js = open_pinned_js_engine(Duration::from_secs(2));
    let js_results: Vec<EngineResponse> = phrases.iter().map(|p| eval_ok(&mut js, p)).collect();
    assert_eq!(
        js_results[3],
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("35 : Int".to_owned()),
        }
    );
    assert!(
        matches!(&js_results[5], EngineResponse::TypedError { message, .. } if message.contains("Boom")),
        "expected TypedError on phrase 6, got {:?}",
        js_results[5]
    );
    assert_eq!(
        js_results[6],
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("35 : Int".to_owned()),
        }
    );
    js.ping(1).expect("node process stays alive after failure");
    js.shutdown().expect("shutdown js");

    #[cfg(feature = "vm")]
    {
        let mut vm = VmReplEngine::with_print_options(PrintOptions::default());
        let vm_results: Vec<EngineResponse> = phrases.iter().map(|p| eval_ok(&mut vm, p)).collect();
        assert_eq!(js_results[0..5], vm_results[0..5]);
        assert_eq!(js_results[6], vm_results[6]);
        vm.shutdown().expect("shutdown vm");
    }
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_live_session_reuses_bindings_and_runs_let_bang_once_in_node() {
    let mut js = open_pinned_js_engine(Duration::from_secs(2));

    // Acceptance #1: `let xs = [1, 2, 3]`, `List.map (* 2) xs` -> `[2, 4, 6] : List Int`
    assert_eq!(
        eval_ok(&mut js, "let xs = [1, 2, 3]"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    let p1_mtime = fs::metadata(js.session_dir().join("Repl/P1_c1.js"))
        .expect("P1 chunk written")
        .modified()
        .expect("P1 mtime");
    assert_eq!(
        eval_ok(&mut js, "List.map (* 2) xs"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("[2, 4, 6] : List Int".to_owned()),
        }
    );
    assert_eq!(
        fs::metadata(js.session_dir().join("Repl/P1_c1.js"))
            .expect("P1 chunk still present")
            .modified()
            .expect("P1 mtime after P2"),
        p1_mtime,
        "earlier chunk P1 must not be rewritten or reloaded by P2"
    );

    // Acceptance #2: `let!` side effect runs ONCE in Node and bound value is reused
    assert!(matches!(
        eval_ok(&mut js, "import Platform"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(
        eval_ok(
            &mut js,
            "let! count = task { Platform.stdout_line \"once\"; 41 }"
        ),
        EngineResponse::Output {
            stdout: "once\n".to_owned(),
            result: None,
        }
    );
    assert_eq!(
        eval_ok(&mut js, "count + 1"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );
    assert_eq!(
        eval_ok(&mut js, "count + 10"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("51 : Int".to_owned()),
        }
    );

    // Acceptance #3: typed failure prints error and keeps Node alive
    assert_eq!(
        eval_ok(&mut js, "type error Boom = Boom String"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    let failed = eval_ok(&mut js, "task { Fail.fail (Boom \"oops\") }");
    assert!(
        matches!(&failed, EngineResponse::TypedError { message, .. } if message.contains("Boom") && message.contains("oops")),
        "expected typed failure, got {failed:?}"
    );
    js.ping(2)
        .expect("node process stays alive after typed failure");
    assert_eq!(
        eval_ok(&mut js, "count + 2"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("43 : Int".to_owned()),
        }
    );

    // Acceptance #5: runtime error stack trace maps to `<repl:N>`
    let fault = eval_ok(&mut js, "todo \"boom\"");
    match &fault {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("<repl:"),
                "expected source-mapped `<repl:N>` frame in stack trace, got:\n{message}"
            );
        }
        other => panic!("expected runtime fault from `todo`, got {other:?}"),
    }
    js.ping(3).expect("node stays alive after runtime fault");
    assert_eq!(
        eval_ok(&mut js, "1 + 2"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("3 : Int".to_owned()),
        }
    );

    js.shutdown().expect("shutdown js");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_live_session_interrupts_awaited_timer_with_finalization() {
    let mut js = open_pinned_js_engine(Duration::from_secs(2));
    for module in ["Duration", "Effect", "Platform"] {
        assert!(matches!(
            eval_ok(&mut js, &format!("import {module}")),
            EngineResponse::Output { .. }
        ));
    }
    let interrupt = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&interrupt);
    let handle = thread::spawn(move || {
        thread::sleep(Duration::from_millis(250));
        trigger.store(true, Ordering::Release);
    });

    let phrase = "\
scope {
  Scope.add_finalizer (task { Platform.stdout_line \"finalizer ran\" })
  Effect.sleep (Result.with_default Duration.zero (Duration.seconds 30))
}";
    let response = js.eval(phrase, interrupt);
    handle.join().expect("join flipper");

    match response {
        EngineResponse::Interrupted { stdout } => {
            assert!(
                stdout.contains("finalizer ran"),
                "expected Scope finalizer output on interrupt, got stdout: {stdout:?}"
            );
        }
        other => panic!("expected Interrupted on awaited timer, got {other:?}"),
    }
    assert_eq!(js.last_interrupt_finalized(), Some(true));
    assert!(!js.last_killed_after_grace());
    js.ping(4)
        .expect("node remains alive after cooperative interrupt");
    assert_eq!(
        eval_ok(&mut js, "20 + 22"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );
    js.shutdown().expect("shutdown js");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_live_session_kills_sync_infinite_loop_after_grace_and_reports_cleanly() {
    let mut js = open_pinned_js_engine(Duration::from_millis(250));
    let interrupt = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&interrupt);
    let handle = thread::spawn(move || {
        thread::sleep(Duration::from_millis(120));
        trigger.store(true, Ordering::Release);
    });

    let response = js.eval("loop { () }", interrupt);
    handle.join().expect("join flipper");

    assert!(
        matches!(response, EngineResponse::Interrupted { .. }),
        "expected Interrupted for sync infinite loop, got {response:?}"
    );
    assert!(js.last_killed_after_grace());
    assert_eq!(js.last_interrupt_finalized(), Some(false));
    assert!(
        js.interrupt_note()
            .is_some_and(|n| n.contains("terminated after grace period")),
        "expected clear grace-period termination note, got {:?}",
        js.interrupt_note()
    );

    let after = eval_ok(&mut js, "1 + 1");
    assert!(
        matches!(&after, EngineResponse::Error { message, .. } if message.contains("terminated")),
        "expected clear error after runner termination, got {after:?}"
    );
    js.shutdown().expect("shutdown js");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_live_session_supports_handle_provide_and_value_shapes() {
    let mut js = open_pinned_js_engine(Duration::from_secs(2));
    let no_int = Arc::new(AtomicBool::new(false));

    assert_eq!(
        eval_ok(&mut js, "effect Ask =\n  ask : Unit ->{} Int"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    let handled = js.handle("(try _ () with | Ask.ask () -> 42)", Arc::clone(&no_int));
    assert_eq!(
        handled,
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("handling Ask".to_owned()),
        }
    );
    assert_eq!(
        eval_ok(&mut js, "Ask.ask ()"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );

    assert_eq!(
        eval_ok(&mut js, "service Cfg =\n  port : Unit ->{} Int"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    let provided = js.provide(
        "Layer.succeed Cfg { port = fun () -> 8080 }",
        Arc::clone(&no_int),
    );
    assert_eq!(
        provided,
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("provided Cfg".to_owned()),
        }
    );
    assert_eq!(
        eval_ok(&mut js, "Cfg.port ()"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("8080 : Int".to_owned()),
        }
    );

    // Value shapes: tuples, records, functions, BigInt vs Int64
    assert_eq!(
        eval_ok(&mut js, "(1, \"hi\")"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("(1, \"hi\") : (Int, String)".to_owned()),
        }
    );
    assert_eq!(
        eval_ok(&mut js, "(+ 1)"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("<function> : Int -> Int".to_owned()),
        }
    );
    js.shutdown().expect("shutdown js");
}

/// `fold` of `std`'s `Foldable List`, whose `Traversable List` names the
/// language's `Functor List`: the session loads that module of instances too.
#[test]
#[ignore = "needs Node and the installed runtime"]
fn js_session_loads_the_module_of_a_superclass_instance() {
    let mut js = open_pinned_js_engine(Duration::from_secs(2));
    assert_eq!(
        eval_ok(&mut js, "fold (+) 0 [1, 2, 3]"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("6 : Int".to_owned()),
        }
    );
    js.shutdown().expect("shutdown js");
}
