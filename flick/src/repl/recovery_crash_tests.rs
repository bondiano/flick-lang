//! Crash detection, Ctrl-C grace recovery, and live Node.js recovery tests for `#1016`.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::repl::PrintOptions;
use flick_test_backend::session::LiteralSession;

use super::backend_switch::SwitchingReplEngine;
use super::engine::{EngineResponse, ReplEngine};
use super::recovery_tests::{eval_plain, open_killable_literal};

#[test]
#[allow(clippy::too_many_lines)]
fn simulated_runner_crash_and_unresponsive_interrupt_recover_automatically_without_rerunning_effects()
 {
    let kill_switches: Arc<Mutex<Vec<Arc<AtomicBool>>>> = Arc::new(Mutex::new(Vec::new()));
    let switches_for_test = Arc::clone(&kill_switches);
    let ignore_next = Arc::new(AtomicBool::new(false));
    let ignore_for_resolver = Arc::clone(&ignore_next);

    let (first, first_killed) = open_killable_literal(
        "crash-live",
        LiteralSession::live(),
        false,
        Duration::from_millis(120),
    )
    .expect("open killable literal");
    kill_switches.lock().expect("lock").push(first_killed);
    let resolver = Box::new(move |name: &str, _opts: PrintOptions| {
        if name != "crash-live" {
            return Err(format!("unknown `{name}`"));
        }
        let ignore_int = ignore_for_resolver.load(Ordering::Acquire);
        let (engine, killed) = open_killable_literal(
            "crash-live",
            LiteralSession::live(),
            ignore_int,
            Duration::from_millis(120),
        )?;
        kill_switches.lock().expect("lock").push(killed);
        Ok(Box::new(engine))
    });
    let mut host =
        SwitchingReplEngine::new_backend(Box::new(first), PrintOptions::plain(), resolver);
    assert!(host.active_child_pid().is_none());

    assert!(matches!(
        eval_plain(&mut host, "import Platform"),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        eval_plain(&mut host, "let base = 40"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(
        eval_plain(
            &mut host,
            "let! delta = task { Platform.stdout_line \"crash-once\"; 2 }"
        ),
        EngineResponse::Output {
            stdout: "crash-once\n".to_owned(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(&mut host, "let! cb = task { (+ 1) }"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );

    // 1. Simulate external runner death between phrases (closed pipe / failed heartbeat).
    // Next spawn will use `ignore_interrupt = true` for part 2 below.
    ignore_next.store(true, Ordering::Release);
    switches_for_test
        .lock()
        .expect("lock")
        .last()
        .expect("first switch")
        .store(true, Ordering::Release);

    // Evaluating `base + delta` automatically detects the dead runner, restarts it,
    // restores `base` and `delta` WITHOUT re-running `"crash-once"`, and evaluates!
    assert_eq!(
        eval_plain(&mut host, "base + delta"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );
    let notices = host.replay_notices();
    assert!(
        notices.iter().any(|n| n.contains("crashed")
            && n.contains("restarted crash-live (live)")
            && n.contains("restored 2 declarations, 1 value")
            && n.contains("lost: cb")),
        "expected crash + restore notice on stderr, got: {notices:?}"
    );
    match eval_plain(&mut host, "cb 1") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("`cb`") && message.contains(":rerun 4"),
                "expected :rerun 4 hint for lost `cb`, got: {message}"
            );
        }
        other => panic!("expected error using lost `cb`, got {other:?}"),
    }

    // 2. Simulate Ctrl-C on an unresponsive infinite loop: killed after 120ms grace
    //    and automatically restarted with the session restored!
    ignore_next.store(false, Ordering::Release);
    let interrupt = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&interrupt);
    let flipper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(40));
        trigger.store(true, Ordering::Release);
    });
    let started = Instant::now();
    let resp = host.eval("loop { () }", interrupt);
    flipper.join().expect("join flipper");
    assert!(
        started.elapsed() < Duration::from_secs(2),
        "interrupt + automatic restore took {:?}",
        started.elapsed()
    );
    assert!(matches!(resp, EngineResponse::Interrupted { .. }));
    assert!(
        host.interrupt_note()
            .is_some_and(|n| n.contains("restarted crash-live (live)") && n.contains("lost: cb")),
        "expected automatic restore summary in interrupt_note, got {:?}",
        host.interrupt_note()
    );

    // Session is already live and restored right after the interrupt returns!
    assert_eq!(
        eval_plain(&mut host, "base + delta"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );
    host.shutdown().expect("shutdown");
}

#[cfg(all(unix, feature = "wasm-backends"))]
#[test]
#[allow(clippy::too_many_lines)]
#[ignore = "needs Node and the installed runtime"]
fn js_live_external_sigkill_ctrl_c_and_vm_switch_recover_without_rerunning_effects() {
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;

    use flick_backend::host::{Budget, WasmBackend, runtime};
    use flick_backend::session::BackendSession;
    use flick_backend::{BackendPin, Environment};

    use super::backend_engine::BackendReplEngine;
    use super::backend_session::TempSessionDir;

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
    let rt_engine = runtime::engine(None).expect("wasmtime engine");
    let backend: Arc<dyn BackendSession + Send + Sync> = Arc::new(
        WasmBackend::load(&rt_engine, pin.clone(), &wasm, Budget::default()).expect("load"),
    );

    let open_js = move |grace: Duration| -> Result<Box<BackendReplEngine>, String> {
        let environment = Environment {
            backend: "js".to_owned(),
            platform: "node".to_owned(),
        };
        BackendReplEngine::open_with_project(
            "js",
            Arc::clone(&backend),
            pin.clone(),
            environment,
            Vec::new(),
            PrintOptions::plain(),
            grace,
            Some(&repo),
        )
        .map(Box::new)
    };

    let first_js = open_js(Duration::from_millis(500)).expect("open js");
    let mut host = SwitchingReplEngine::new_backend(
        first_js,
        PrintOptions::plain(),
        Box::new(move |name, _| match name {
            "js" => open_js(Duration::from_millis(500)),
            other => Err(format!("unknown `{other}`")),
        }),
    );

    // 1. Create a file on disk, read its lines via `let!`, then DELETE the file so any
    //    re-read during recovery would fail immediately. Also bind a non-data opaque value!
    let tmp_dir = TempSessionDir::create("js-crash-data").expect("tmp dir");
    let data_path = tmp_dir.path().join("data.txt");
    fs::write(&data_path, "alpha\nbeta\n").expect("write data.txt");
    let data_path_str = data_path.to_string_lossy().replace('\\', "/");

    assert!(matches!(
        eval_plain(&mut host, "import OrderedMap"),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        eval_plain(&mut host, "import File"),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        host.provide("File.node", Arc::new(AtomicBool::new(false))),
        EngineResponse::Output { .. }
    ));
    assert!(matches!(
        eval_plain(&mut host, "let double = (* 2)"),
        EngineResponse::Output { .. }
    ));
    let read_resp = eval_plain(
        &mut host,
        &format!("let! xs = File.read_text \"{data_path_str}\""),
    );
    assert!(
        matches!(read_resp, EngineResponse::Output { .. }),
        "expected File.read_text let! to succeed, got: {read_resp:?}"
    );
    let sock_resp = eval_plain(&mut host, "let! sock = task { OrderedMap.empty }");
    assert!(
        matches!(sock_resp, EngineResponse::Output { .. }),
        "expected opaque let! to succeed, got: {sock_resp:?}"
    );
    fs::remove_file(&data_path).expect("delete data.txt so re-read cannot succeed");

    // Kill the real Node.js child process from outside with SIGKILL!
    let pid = host.active_child_pid().expect("live node pid");
    let kill_status = Command::new("kill")
        .args(["-9", &pid.to_string()])
        .status()
        .expect("kill -9 node");
    assert!(kill_status.success(), "kill -9 failed");
    thread::sleep(Duration::from_millis(100));

    // Evaluating `xs` detects SIGKILL, restarts Node, restores `xs` WITHOUT reading `data.txt`,
    // and marks `sock` lost!
    assert_eq!(
        eval_plain(&mut host, "xs"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("\"alpha\\nbeta\\n\" : String".to_owned()),
        }
    );
    let notices = host.replay_notices();
    assert!(
        notices.iter().any(|n| n.contains("crashed")
            && n.contains("restarted js (live)")
            && n.contains("lost: sock")),
        "expected crash notice naming lost `sock`, got: {notices:?}"
    );
    match eval_plain(&mut host, "sock") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("`sock`") && message.contains(":rerun 6"),
                "expected :rerun 6 hint for lost `sock`, got: {message}"
            );
        }
        other => panic!("expected error using lost `sock`, got {other:?}"),
    }

    // 2. Ctrl-C on `loop { () }` on JS returns within 3s with the session restored!
    let interrupt = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&interrupt);
    let flipper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(150));
        trigger.store(true, Ordering::Release);
    });
    let started = Instant::now();
    let int_resp = host.eval("loop { () }", interrupt);
    flipper.join().expect("join flipper");
    assert!(
        started.elapsed() < Duration::from_secs(3),
        "Ctrl-C recovery on JS exceeded 3s: {:?}",
        started.elapsed()
    );
    assert!(matches!(int_resp, EngineResponse::Interrupted { .. }));
    assert_eq!(
        eval_plain(&mut host, "double 21"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );

    // 3. `:backend vm` then `:backend js` keeps every declaration and `:t` unchanged!
    let double_ty = host.type_of("double");
    let xs_ty = host.type_of("xs");
    let sock_ty = host.type_of("sock");

    assert!(matches!(
        host.switch_backend("vm"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(host.type_of("double"), double_ty);
    assert_eq!(host.type_of("xs"), xs_ty);
    assert_eq!(host.type_of("sock"), sock_ty);

    assert!(matches!(
        host.switch_backend("js"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(host.type_of("double"), double_ty);
    assert_eq!(host.type_of("xs"), xs_ty);
    assert_eq!(host.type_of("sock"), sock_ty);
    assert_eq!(
        eval_plain(&mut host, "double 21"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );

    host.shutdown().expect("shutdown");
}
