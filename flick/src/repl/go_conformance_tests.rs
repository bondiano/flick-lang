//! Conformance and `#1015` acceptance tests against the real pinned
//! `backends/go/package/component.wasm` running Go `replay` REPL sessions.

use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use flick_backend::host::{Budget, WasmBackend, runtime};
use flick_backend::session::{BackendSession, SessionCapability};
use flick_backend::{BackendPin, Environment, OptionValue};
use flick_core::repl::PrintOptions;

use super::backend_engine::BackendReplEngine;
use super::backend_session::TempSessionDir;
use super::backend_switch::SwitchingReplEngine;
use super::config::ReplayEffectsPolicy;
use super::engine::{EngineResponse, ReplEngine};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;
use super::{LoopOptions, run_loop};

fn open_pinned_go_engine(
    options: Vec<OptionValue>,
    interrupt_grace: Duration,
) -> BackendReplEngine {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repo root")
        .to_path_buf();
    let pkg_dir = repo.join("backends/go/package");
    let pin: BackendPin = serde_json::from_slice(
        &fs::read(pkg_dir.join("backend.json")).expect("read go backend.json"),
    )
    .expect("parse go backend.json");
    let wasm = fs::read(pkg_dir.join("component.wasm")).expect("read go component.wasm");
    let engine = runtime::engine(None).expect("wasmtime engine");
    let backend =
        Arc::new(WasmBackend::load(&engine, pin.clone(), &wasm, Budget::default()).expect("load"));
    assert_eq!(backend.session_capability(), SessionCapability::Replay);
    let environment = Environment {
        backend: "go".to_owned(),
        platform: "native".to_owned(),
    };
    BackendReplEngine::open_with_project(
        "go",
        backend,
        pin,
        environment,
        options,
        PrintOptions::plain(),
        interrupt_grace,
        Some(&repo),
    )
    .expect("open replay go repl session")
}

fn eval_ok(engine: &mut dyn ReplEngine, phrase: &str) -> EngineResponse {
    engine.eval(phrase, Arc::new(AtomicBool::new(false)))
}

#[test]
#[ignore = "needs Go toolchain"]
fn go_replay_type_fn_and_serializable_let_bang_runs_effect_once_and_reuses_literal() {
    let mut go = open_pinned_go_engine(Vec::new(), Duration::from_secs(2));
    assert!(matches!(
        eval_ok(&mut go, "import Platform"),
        EngineResponse::Output { .. }
    ));

    assert!(matches!(
        eval_ok(&mut go, "type Boxed = Boxed Int"),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        eval_ok(
            &mut go,
            "add_boxed : Boxed -> Int -> Int\nlet add_boxed (Boxed a) b = a + b",
        ),
        EngineResponse::Output { .. }
    ));

    // Effectful serializable `let!` runs once on its phrase.
    match eval_ok(
        &mut go,
        "let! n = task { Platform.stdout_line \"asking once\"; 40 }",
    ) {
        EngineResponse::Output { stdout, result } => {
            assert_eq!(stdout.trim(), "asking once");
            assert_eq!(result.as_deref(), Some("40 : Int"));
        }
        other => panic!("expected serializable let! output, got {other:?}"),
    }
    let timing1 = go.last_timing().expect("timing on let!");
    assert!(timing1.build_ms.is_some(), "expected separate build_ms");
    assert!(timing1.run_ms.is_some(), "expected separate run_ms");

    // Subsequent phrase uses `n` via embedded Go literal — effect MUST NOT re-run!
    match eval_ok(&mut go, "add_boxed (Boxed n) 2") {
        EngineResponse::Output { stdout, result } => {
            assert!(
                stdout.is_empty(),
                "serializable let! effect must not re-run on later phrases, got stdout: {stdout:?}"
            );
            assert_eq!(result.as_deref(), Some("42 : Int"));
        }
        other => panic!("expected 42 : Int, got {other:?}"),
    }
    assert!(go.replay_notices().is_empty());

    // Destructuring ADT + tuple `let!` also embeds as a Go literal without re-running.
    match eval_ok(
        &mut go,
        "let! (Boxed k, tag) = task { Platform.stdout_line \"second once\"; (Boxed 7, \"ok\") }",
    ) {
        EngineResponse::Output { stdout, result } => {
            assert_eq!(stdout.trim(), "second once");
            assert_eq!(
                result.as_deref(),
                Some("(Boxed 7, \"ok\") : (Boxed, String)")
            );
        }
        other => panic!("expected destructured let! output, got {other:?}"),
    }

    // Even under `replay-effects refuse`, serializable `let!` bindings stay embedded.
    go.set_replay_effects(ReplayEffectsPolicy::Refuse);
    match eval_ok(&mut go, "add_boxed (Boxed k) n") {
        EngineResponse::Output { stdout, result } => {
            assert!(
                stdout.is_empty(),
                "no prior let! effect may re-run: {stdout:?}"
            );
            assert_eq!(result.as_deref(), Some("47 : Int"));
        }
        other => panic!("expected 47 : Int under refuse policy for embedded data, got {other:?}"),
    }
    match eval_ok(&mut go, "tag") {
        EngineResponse::Output { stdout, result } => {
            assert!(stdout.is_empty());
            assert_eq!(result.as_deref(), Some("\"ok\" : String"));
        }
        other => panic!("expected \"ok\" : String, got {other:?}"),
    }

    go.shutdown().expect("shutdown go");
}

#[test]
#[ignore = "needs Go toolchain"]
fn go_replay_non_data_let_bang_prints_notice_and_refuses_under_replay_effects_refuse() {
    let mut go = open_pinned_go_engine(Vec::new(), Duration::from_secs(2));
    assert!(matches!(
        eval_ok(&mut go, "import Platform\nimport Ref"),
        EngineResponse::Output { .. }
    ));

    // Phrase 2: non-serializable `Ref` bound by an effectful `let!`.
    match eval_ok(
        &mut go,
        "let! cell = task { Platform.stdout_line \"making ref\"; Ref.make 10 }",
    ) {
        EngineResponse::Output { stdout, result } => {
            assert_eq!(stdout.trim(), "making ref");
            assert_eq!(result.as_deref(), Some("ref 10 : Ref Int"));
        }
        other => panic!("expected Ref(10) output, got {other:?}"),
    }

    // Default `warn` policy: re-runs phrase 2 and records a clear notice naming phrase + effects.
    match eval_ok(&mut go, "Ref.get cell") {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("10 : Int"));
        }
        other => panic!("expected 10 : Int, got {other:?}"),
    }
    let notices = go.replay_notices();
    assert_eq!(notices.len(), 1, "expected one replay notice: {notices:?}");
    assert!(
        notices[0].contains("<repl:2>") && notices[0].contains("Console"),
        "expected notice naming phrase <repl:2> and its effect, got: {}",
        notices[0]
    );

    // Under `:set replay-effects refuse`, the next phrase is refused without running!
    go.set_replay_effects(ReplayEffectsPolicy::Refuse);
    match eval_ok(&mut go, "Ref.get cell") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("refused")
                    && message.contains("<repl:2>")
                    && message.contains("Console"),
                "expected refusal naming <repl:2> and Console, got: {message}"
            );
        }
        other => panic!("expected refusal under replay-effects refuse, got {other:?}"),
    }

    // Exercise `:set replay-effects` through the real REPL dispatch loop with a closure `let!`.
    go.shutdown().expect("shutdown first go");
    let resolver = Box::new(|name: &str, _opts: PrintOptions| {
        if name == "go" {
            Ok(Box::new(open_pinned_go_engine(
                Vec::new(),
                Duration::from_secs(2),
            )))
        } else {
            Err(format!("unknown backend `{name}`"))
        }
    });
    let mut host = SwitchingReplEngine::new_backend(
        Box::new(open_pinned_go_engine(Vec::new(), Duration::from_secs(2))),
        PrintOptions::plain(),
        resolver,
    );
    let script = "\
import Platform
let! inc = task { Platform.stdout_line \"mkfn\"; fun x -> x + 1 }
:set replay-effects refuse
inc 41
:set replay-effects warn
inc 41
:quit
";
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let interrupt = Arc::new(AtomicBool::new(false));
    let opts = LoopOptions {
        keep_going: true,
        ..LoopOptions::default()
    };
    run_loop(
        &mut host,
        Cursor::new(script.as_bytes()),
        &mut stdout,
        &mut stderr,
        &opts,
        &interrupt,
    )
    .expect("run loop");
    let out = String::from_utf8(stdout).expect("utf8 stdout");
    let err = String::from_utf8(stderr).expect("utf8 stderr");
    assert!(
        out.contains("replay-effects = refuse")
            && out.contains("replay-effects = warn")
            && out.contains("42 : Int"),
        "expected policy toggles and 42 : Int in stdout:\n{out}\nstderr:\n{err}"
    );
    assert!(
        err.contains("refused")
            && err.contains("<repl:2>")
            && err.contains("re-running phrase <repl:2>"),
        "expected refusal and replay notice in stderr:\n{err}"
    );
}

#[test]
#[ignore = "needs Go toolchain"]
fn go_replay_unchanged_prefix_reuses_cache_and_rebuilds_at_least_5x_faster_than_cold() {
    let cold_cache = TempSessionDir::create("go-cold-gocache").expect("cold cache dir");
    let mut go = open_pinned_go_engine(
        vec![OptionValue {
            key: "session.gocache".to_owned(),
            value: cold_cache.path().display().to_string(),
        }],
        Duration::from_secs(2),
    );

    // Phrase 1: cold build of flickrt + stdlib + Repl.P1 in a clean GOCACHE.
    assert!(matches!(
        eval_ok(&mut go, "let base = 100"),
        EngineResponse::Output { .. }
    ));
    let cold_timing = go.last_timing().expect("cold timing");
    let cold_build_ms = cold_timing.build_ms.expect("cold build_ms");
    assert!(cold_timing.run_ms.is_some());

    // Phrase 2: unchanged prefix `Repl.P1` reuses GOCACHE + per-phrase generation cache.
    match eval_ok(&mut go, "base + 23") {
        EngineResponse::Output { result, .. } => {
            assert_eq!(result.as_deref(), Some("123 : Int"));
        }
        other => panic!("expected 123 : Int, got {other:?}"),
    }
    let warm_timing = go.last_timing().expect("warm timing");
    let warm_build_ms = warm_timing.build_ms.expect("warm build_ms");
    let warm_run_ms = warm_timing.run_ms.expect("warm run_ms");

    // Verify plugin generation cache skipped regenerating Repl.P1.
    let manifest_text =
        fs::read_to_string(go.session_dir().join("prog/phrase_p2.json")).expect("read manifest 2");
    let manifest: serde_json::Value =
        serde_json::from_str(&manifest_text).expect("parse manifest 2");
    assert_eq!(
        manifest["phrase_caches"]["Repl.P1"]["skipped"].as_bool(),
        Some(true),
        "expected Repl.P1 to be skipped by plugin generation cache:\n{manifest_text}"
    );

    let speedup_tenths = cold_build_ms.saturating_mul(10) / warm_build_ms.max(1);
    eprintln!(
        "go replay build timing: cold={cold_build_ms}ms, warm={warm_build_ms}ms \
         (run={warm_run_ms}ms, speedup={}.{}x)",
        speedup_tenths / 10,
        speedup_tenths % 10
    );
    assert!(
        warm_build_ms.saturating_mul(5) <= cold_build_ms,
        "expected warm rebuild ({warm_build_ms}ms) to be >= 5x faster than cold build ({cold_build_ms}ms)"
    );

    go.shutdown().expect("shutdown go");
}

#[test]
#[ignore = "needs Go toolchain"]
fn go_replay_matches_vm_supports_handle_provide_and_wraps_toolchain_errors() {
    let phrases = [
        "import Platform",
        "let x = 10",
        "add_x : Int -> Int\nlet add_x = (x +)",
        "let x = 100",
        "add_x x",
        "type error Boom = Boom String",
        "task { Fail.fail (Boom \"oops\") }",
        "x + 1",
        "(_1, _1)",
        "Platform.stdout_line \"hi\"",
    ];

    let mut go = open_pinned_go_engine(Vec::new(), Duration::from_secs(2));
    let (go_out, go_err) = run_sequence(&mut go, &phrases);

    let expected_out = vec![
        "110 : Int".to_owned(),
        "101 : Int".to_owned(),
        "<function> : a -> (a, a)".to_owned(),
        "hi".to_owned(),
        "() : Unit".to_owned(),
    ];
    assert_eq!(go_out, expected_out);
    assert_eq!(go_err.len(), 1);
    assert!(go_err[0].contains("Boom") && go_err[0].contains("oops"));

    #[cfg(feature = "vm")]
    {
        let mut vm = VmReplEngine::new();
        let (vm_out, vm_err) = run_sequence(&mut vm, &phrases);
        assert_eq!(go_out, vm_out);
        assert_eq!(go_err, vm_err);
        vm.shutdown().expect("vm shutdown");
    }

    // `:handle` + `:provide` work across replay rebuilds.
    assert!(matches!(
        eval_ok(&mut go, "effect Ask =\n  ask : Unit ->{} Int"),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        go.handle(
            "(try _ () with | Ask.ask () -> 41)",
            Arc::new(AtomicBool::new(false)),
        ),
        EngineResponse::Output {
            result: Some(ref label),
            ..
        } if label == "handling Ask"
    ));
    match eval_ok(&mut go, "Ask.ask () + 1") {
        EngineResponse::Output { result, .. } => assert_eq!(result.as_deref(), Some("42 : Int")),
        other => panic!("expected 42 : Int under :handle, got {other:?}"),
    }

    // A Go toolchain build failure must return ONE Flick diagnostic with the toolchain
    // message attached, never raw Go compiler output on stdout.
    let broken_path = go.session_dir().join("prog/repl_wire.go");
    let orig_wire = fs::read_to_string(&broken_path).expect("read repl_wire.go");
    fs::write(&broken_path, "package main\nfunc broken( { syntax error\n")
        .expect("corrupt repl_wire.go");
    match eval_ok(&mut go, "1 + 1") {
        EngineResponse::Error { stdout, message } => {
            assert!(stdout.is_empty(), "raw Go error must not leak to stdout");
            assert!(
                message.starts_with("error[FLICK-P012]: Go toolchain build failed")
                    && message.contains("note: go build output:")
                    && message.contains("repl_wire.go"),
                "expected single Flick diagnostic with attached Go toolchain output, got:\n{message}"
            );
        }
        other => panic!("expected structured toolchain diagnostic, got {other:?}"),
    }
    fs::write(&broken_path, orig_wire).expect("restore repl_wire.go");
    // Session recovers cleanly on next phrase.
    match eval_ok(&mut go, "20 + 22") {
        EngineResponse::Output { result, .. } => assert_eq!(result.as_deref(), Some("42 : Int")),
        other => panic!("expected recovery after toolchain error, got {other:?}"),
    }

    go.shutdown().expect("shutdown go");
}

#[test]
#[ignore = "needs Go toolchain"]
fn go_replay_interrupt_runs_finalizer_and_preserves_earlier_bindings() {
    let mut go = open_pinned_go_engine(Vec::new(), Duration::from_secs(3));
    for module in ["Duration", "Effect", "File", "Platform"] {
        assert!(matches!(
            eval_ok(&mut go, &format!("import {module}")),
            EngineResponse::Output { .. }
        ));
    }
    assert!(matches!(
        eval_ok(&mut go, "let keep = 77"),
        EngineResponse::Output { .. }
    ));
    // Warm up Scope, Effect, Duration, and Platform so interrupt lands during execution.
    match eval_ok(
        &mut go,
        "scope { Scope.add_finalizer (task { () }); Effect.sleep Duration.zero; 1 }",
    ) {
        EngineResponse::Output { result, .. } => assert_eq!(result.as_deref(), Some("1 : Int")),
        other => panic!("warmup failed: {other:?}"),
    }

    let interrupt = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&interrupt);
    let ready_path = go.session_dir().join("interrupt-ready");
    let ready_literal =
        serde_json::to_string(&ready_path.to_string_lossy()).expect("quote readiness path");
    let flipper = thread::spawn(move || {
        // The phrase witnesses registration; an executable may still be linking or starting.
        let mut ready = false;
        for _ in 0..400 {
            if fs::read_to_string(&ready_path).is_ok_and(|contents| contents == "ready") {
                ready = true;
                break;
            }
            thread::sleep(Duration::from_millis(25));
        }
        trigger.store(true, Ordering::Release);
        ready
    });
    let sleep_phrase = format!(
        "\
scope {{
  Scope.add_finalizer (task {{ Platform.stdout_line \"finalizer ran\" }})
  File.node_write_file {ready_literal} \"ready\"
  Effect.sleep (Result.with_default Duration.zero (Duration.seconds 30))
}}"
    );
    let resp = go.eval(&sleep_phrase, Arc::clone(&interrupt));
    assert!(
        flipper.join().expect("join flipper"),
        "phrase did not register its finalizer before the readiness deadline: {resp:?}"
    );

    match resp {
        EngineResponse::Interrupted { stdout } => {
            assert!(
                stdout.contains("finalizer ran"),
                "expected finalizer output on interrupt, got stdout: {stdout:?}"
            );
        }
        other => panic!("expected Interrupted on Go replay, got {other:?}"),
    }
    assert_eq!(go.last_interrupt_finalized(), Some(true));
    assert!(!go.last_killed_after_grace());

    match eval_ok(&mut go, "keep + 1") {
        EngineResponse::Output { result, .. } => assert_eq!(result.as_deref(), Some("78 : Int")),
        other => panic!("expected 78 : Int after interrupt, got {other:?}"),
    }
    go.shutdown().expect("shutdown go");
}

fn run_sequence(engine: &mut dyn ReplEngine, phrases: &[&str]) -> (Vec<String>, Vec<String>) {
    let mut outputs = Vec::new();
    let mut errors = Vec::new();
    for phrase in phrases {
        match eval_ok(engine, phrase) {
            EngineResponse::Output { stdout, result } => {
                if !stdout.is_empty() {
                    outputs.push(stdout.trim_end().to_owned());
                }
                if let Some(line) = result {
                    outputs.push(line);
                }
            }
            EngineResponse::TypedError { message, .. } => {
                errors.push(message);
            }
            other => panic!("unexpected response for `{phrase}`: {other:?}"),
        }
    }
    (outputs, errors)
}
