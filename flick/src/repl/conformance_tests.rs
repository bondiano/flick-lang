//! Backend-neutral REPL conformance test suite (`#1012`).
//!
//! Exercises identical REPL sequences across:
//! - In-process VM (`VmReplEngine`, default)
//! - External backend session in `live` mode (`BackendReplEngine` + `LiteralSession::live`)
//! - External backend session in `replay` mode (`BackendReplEngine` + `LiteralSession::replay`)
//!
//! Also verifies `:backend` rejection for backends without `session`, Ctrl-C
//! interrupt relay with scope finalization and grace-period termination,
//! protocol-version mismatch errors naming both versions, and `emit-phrase` determinism.

use std::collections::VecDeque;
use std::io::{self, Cursor, Read, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

use flick_backend::session::protocol::PROTOCOL_VERSION;
use flick_backend::session::{SessionCapability, SessionPlan};
use flick_backend::{Backend, BackendPin, Environment};
use flick_core::repl::PrintOptions;
use flick_test_backend::Literal;
use flick_test_backend::session::LiteralSession;
use flick_test_backend::session::runner::{RunnerConfig, serve};

use super::backend_engine::BackendReplEngine;
use super::backend_session::{DEFAULT_INTERRUPT_GRACE, SessionRunner, TempSessionDir};
use super::backend_switch::SwitchingReplEngine;
use super::engine::{EngineResponse, ReplEngine};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;
use super::{LoopOptions, run_loop};

struct PipeWriter(mpsc::Sender<Vec<u8>>);

impl Write for PipeWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0
            .send(buf.to_vec())
            .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "pipe closed"))?;
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

struct PipeReader {
    rx: mpsc::Receiver<Vec<u8>>,
    buf: VecDeque<u8>,
}

impl Read for PipeReader {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        while self.buf.is_empty() {
            match self.rx.recv() {
                Ok(chunk) if !chunk.is_empty() => self.buf.extend(chunk),
                Ok(_) => {}
                Err(_) => return Ok(0),
            }
        }
        let n = out.len().min(self.buf.len());
        for slot in &mut out[..n] {
            *slot = self.buf.pop_front().unwrap_or(0);
        }
        Ok(n)
    }
}

fn pipe_pair() -> (PipeWriter, PipeReader) {
    let (tx, rx) = mpsc::channel();
    (
        PipeWriter(tx),
        PipeReader {
            rx,
            buf: VecDeque::new(),
        },
    )
}

fn literal_pin() -> BackendPin {
    BackendPin {
        identity: Literal.describe().identity,
        sha256: "c".repeat(64),
    }
}

fn open_literal_engine(
    label: &str,
    backend: LiteralSession,
    runner_protocol_version: u32,
    ignore_interrupt: bool,
    grace: Duration,
) -> Result<BackendReplEngine, String> {
    let mode = match backend.capability {
        SessionCapability::Live => "live",
        SessionCapability::Replay => "replay",
        SessionCapability::None => {
            return Err(format!(
                "backend `{}` does not support interactive REPL sessions (session capability: none)",
                literal_pin().identity.id
            ));
        }
    };
    let dir = TempSessionDir::create(label)?;
    let work_dir = dir.path().to_path_buf();
    let (h2r_w, h2r_r) = pipe_pair();
    let (r2h_w, r2h_r) = pipe_pair();
    let cfg = RunnerConfig {
        mode: mode.to_owned(),
        protocol_version: runner_protocol_version,
        ignore_interrupt,
        work_dir,
    };
    thread::spawn(move || {
        let _ = serve(h2r_r, r2h_w, &cfg);
    });
    let runner = SessionRunner::from_io(
        Box::new(h2r_w),
        Box::new(r2h_r),
        mode,
        PROTOCOL_VERSION,
        grace,
    )?;
    BackendReplEngine::open_with_runner(
        label,
        Arc::new(backend),
        literal_pin(),
        Environment {
            backend: "js".into(),
            platform: "node".into(),
        },
        Vec::new(),
        PrintOptions::plain(),
        dir,
        runner,
    )
}

fn run_five_phrase_conformance(engine: &mut dyn ReplEngine) -> (Vec<String>, Vec<String>) {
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
    let mut outputs = Vec::new();
    let mut errors = Vec::new();
    for phrase in phrases {
        let interrupt = Arc::new(AtomicBool::new(false));
        match engine.eval(phrase, interrupt) {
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

#[test]
fn conformance_1_five_phrase_sequence_matches_across_vm_literal_live_and_replay() {
    let mut live = open_literal_engine(
        "literal-live",
        LiteralSession::live(),
        PROTOCOL_VERSION,
        false,
        DEFAULT_INTERRUPT_GRACE,
    )
    .expect("open live");
    live.ping(1).expect("ping live");
    assert!(live.session_dir().exists());
    let (live_out, live_err) = run_five_phrase_conformance(&mut live);
    assert!(live.last_elapsed_ms().is_some());

    let mut replay = open_literal_engine(
        "literal-replay",
        LiteralSession::replay(),
        PROTOCOL_VERSION,
        false,
        DEFAULT_INTERRUPT_GRACE,
    )
    .expect("open replay");
    let (replay_out, replay_err) = run_five_phrase_conformance(&mut replay);

    let expected_out = vec![
        "110 : Int".to_owned(),
        "101 : Int".to_owned(),
        "<function> : a -> (a, a)".to_owned(),
        "hi".to_owned(),
        "() : Unit".to_owned(),
    ];
    assert_eq!(live_out, expected_out);
    assert_eq!(replay_out, expected_out);
    assert_eq!(live_err.len(), 1);
    assert!(live_err[0].contains("Boom") && live_err[0].contains("oops"));
    assert_eq!(live_err, replay_err);

    #[cfg(feature = "vm")]
    {
        let mut vm = VmReplEngine::new();
        let (vm_out, vm_err) = run_five_phrase_conformance(&mut vm);
        assert_eq!(vm_out, expected_out);
        assert_eq!(vm_err, live_err);
        vm.shutdown().expect("vm shutdown");
    }

    live.shutdown().expect("live shutdown");
    replay.shutdown().expect("replay shutdown");
}

#[test]
fn conformance_2_backend_without_session_rejected_and_switching_preserves_session() {
    let resolver = Box::new(|name: &str, _opts: PrintOptions| match name {
        "literal-live" => open_literal_engine(
            "literal-live",
            LiteralSession::live(),
            PROTOCOL_VERSION,
            false,
            DEFAULT_INTERRUPT_GRACE,
        )
        .map(Box::new),
        "no-session" => open_literal_engine(
            "no-session",
            LiteralSession::none(),
            PROTOCOL_VERSION,
            false,
            DEFAULT_INTERRUPT_GRACE,
        )
        .map(Box::new),
        other => Err(format!("unknown backend `{other}`")),
    });

    #[cfg(feature = "vm")]
    let mut host = SwitchingReplEngine::new_vm(PrintOptions::plain(), resolver);
    #[cfg(not(feature = "vm"))]
    let mut host = SwitchingReplEngine::new_backend(
        Box::new(
            open_literal_engine(
                "literal-live",
                LiteralSession::live(),
                PROTOCOL_VERSION,
                false,
                DEFAULT_INTERRUPT_GRACE,
            )
            .expect("open"),
        ),
        PrintOptions::plain(),
        resolver,
    );

    let script = "\
:backend
:backend no-session
:backend literal-live
:backend
let a = 20
a + 22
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
        err.contains("does not support interactive REPL sessions") && err.contains("none"),
        "expected clean rejection for backend without session, got stderr:\n{err}"
    );
    assert!(
        out.contains("switched backend to literal-live (live)"),
        "expected switch confirmation in stdout:\n{out}"
    );
    assert!(
        out.contains("42 : Int"),
        "expected switched literal backend to evaluate `a + 22`, got stdout:\n{out}"
    );
}

#[test]
fn conformance_3_interrupt_sends_frame_runs_finalizer_and_preserves_bindings() {
    for (name, backend) in [
        ("literal-live", LiteralSession::live()),
        ("literal-replay", LiteralSession::replay()),
    ] {
        let mut engine = open_literal_engine(
            name,
            backend,
            PROTOCOL_VERSION,
            false,
            DEFAULT_INTERRUPT_GRACE,
        )
        .expect("open");
        let no_int = Arc::new(AtomicBool::new(false));
        assert!(matches!(
            engine.eval("import Platform", Arc::clone(&no_int)),
            EngineResponse::Output { .. }
        ));
        assert!(matches!(
            engine.eval("let keep = 77", Arc::clone(&no_int)),
            EngineResponse::Output { .. }
        ));
        // Warm up `Scope` and `Platform` in the session cache before timing the interrupt.
        assert!(matches!(
            engine.eval(
                "scope { Scope.add_finalizer (task { () }); 1 }",
                Arc::clone(&no_int)
            ),
            EngineResponse::Output {
                result: Some(ref line),
                ..
            } if line == "1 : Int"
        ));

        let interrupt = Arc::new(AtomicBool::new(false));
        let trigger = Arc::clone(&interrupt);
        let flipper = thread::spawn(move || {
            thread::sleep(Duration::from_millis(250));
            trigger.store(true, Ordering::Release);
        });

        let loop_phrase = "scope {\n  Scope.add_finalizer (task { Platform.stdout_line \"finalizer ran\" })\n  loop { () }\n}";
        let response = engine.eval(loop_phrase, Arc::clone(&interrupt));
        flipper.join().expect("join flipper");

        match response {
            EngineResponse::Interrupted { stdout } => {
                assert_eq!(stdout.trim(), "finalizer ran");
            }
            other => panic!("expected Interrupted on {name}, got {other:?}"),
        }
        assert_eq!(
            engine.last_interrupt_finalized(),
            Some(true),
            "expected fixture runner to report finalized=true on {name}"
        );
        assert!(!engine.last_killed_after_grace());

        // Earlier binding `keep` must still work after interruption!
        match engine.eval("keep + 1", no_int) {
            EngineResponse::Output {
                result: Some(line), ..
            } => assert_eq!(line, "78 : Int"),
            other => panic!("expected `78 : Int` after interrupt on {name}, got {other:?}"),
        }
        engine.shutdown().expect("shutdown");
    }
}

#[test]
fn conformance_3b_unresponsive_runner_is_killed_after_grace_period() {
    let mut engine = open_literal_engine(
        "literal-unresponsive",
        LiteralSession::live(),
        PROTOCOL_VERSION,
        true,
        Duration::from_millis(120),
    )
    .expect("open unresponsive");

    let interrupt = Arc::new(AtomicBool::new(false));
    let trigger = Arc::clone(&interrupt);
    let flipper = thread::spawn(move || {
        thread::sleep(Duration::from_millis(40));
        trigger.store(true, Ordering::Release);
    });

    let response = engine.eval("loop { () }", interrupt);
    flipper.join().expect("join flipper");
    assert!(matches!(response, EngineResponse::Interrupted { .. }));
    assert!(
        engine.last_killed_after_grace(),
        "expected host to terminate unresponsive runner after grace period"
    );
    assert_eq!(engine.last_interrupt_finalized(), Some(false));
}

#[test]
fn conformance_4_protocol_version_mismatch_fails_naming_both_versions() {
    // Runner handshake mismatch (host=1, runner=42)
    let err = open_literal_engine(
        "literal-bad-proto",
        LiteralSession::live(),
        42,
        false,
        DEFAULT_INTERRUPT_GRACE,
    )
    .err()
    .expect("expected startup protocol mismatch");
    assert!(
        err.contains("host version 1") && err.contains("runner version 42"),
        "expected both host and runner versions in startup error, got: {err}"
    );

    // Plan-level protocol version mismatch (host=1, plan=99)
    let bad_plan_backend = LiteralSession {
        capability: SessionCapability::Live,
        unstable: false,
        protocol_version_override: Some(99),
    };
    let err = BackendReplEngine::open(
        "literal-bad-plan",
        Arc::new(bad_plan_backend),
        literal_pin(),
        Environment {
            backend: "js".into(),
            platform: "node".into(),
        },
        Vec::new(),
        PrintOptions::plain(),
        DEFAULT_INTERRUPT_GRACE,
    )
    .err()
    .expect("expected plan mismatch");
    assert!(
        err.contains("host version 1") && err.contains("runner version 99"),
        "expected both versions in plan mismatch error, got: {err}"
    );
}

#[test]
fn conformance_5_unstable_backend_emit_phrase_is_rejected_by_host_determinism_check() {
    let unstable = LiteralSession {
        capability: SessionCapability::Live,
        unstable: true,
        protocol_version_override: None,
    };
    let mut engine = open_literal_engine(
        "literal-unstable",
        unstable,
        PROTOCOL_VERSION,
        false,
        DEFAULT_INTERRUPT_GRACE,
    )
    .expect("open unstable");

    let interrupt = Arc::new(AtomicBool::new(false));
    match engine.eval("1 + 2", interrupt) {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("different results"),
                "expected determinism rejection, got: {message}"
            );
        }
        other => panic!("expected Error for unstable emit-phrase, got {other:?}"),
    }
    let _ = SessionPlan {
        command: String::new(),
        args: Vec::new(),
        env: Vec::new(),
        protocol_version: PROTOCOL_VERSION,
        bootstrap: Vec::new(),
    };
    engine.shutdown().expect("shutdown");
}
