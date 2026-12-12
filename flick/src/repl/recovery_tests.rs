//! Unit and integration tests for `#1016` REPL backend switching, `:restart`,
//! `:rerun <N>`, and automatic crash / Ctrl-C grace-period recovery.

use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

use flick_backend::session::SessionCapability;
use flick_backend::session::protocol::{PROTOCOL_VERSION, WireValue};
use flick_backend::{Backend, BackendPin, Environment};
use flick_core::repl::{PrintOptions, PrintableValue, SessionPhraseKind};
use flick_test_backend::Literal;
use flick_test_backend::session::LiteralSession;
use flick_test_backend::session::runner::{RunnerConfig, serve};

use super::backend_engine::BackendReplEngine;
#[cfg(feature = "vm")]
use super::backend_session::DEFAULT_INTERRUPT_GRACE;
use super::backend_session::{SessionRunner, TempSessionDir};
#[cfg(feature = "vm")]
use super::backend_switch::SwitchingReplEngine;
use super::engine::{EngineResponse, ReplEngine};
use super::recovery::{SessionLog, printable_to_wire_value, wire_value_to_printable};

struct KillablePipeWriter {
    tx: Option<mpsc::Sender<Vec<u8>>>,
    killed: Arc<AtomicBool>,
}

impl Write for KillablePipeWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.killed.load(Ordering::Acquire) {
            self.tx = None;
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "simulated runner crash",
            ));
        }
        let Some(tx) = &self.tx else {
            return Err(io::Error::new(io::ErrorKind::BrokenPipe, "pipe closed"));
        };
        tx.send(buf.to_vec())
            .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "pipe closed"))?;
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

struct KillablePipeReader {
    rx: mpsc::Receiver<Vec<u8>>,
    buf: VecDeque<u8>,
    killed: Arc<AtomicBool>,
}

impl Read for KillablePipeReader {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        while self.buf.is_empty() {
            if self.killed.load(Ordering::Acquire) {
                return Ok(0);
            }
            match self.rx.recv_timeout(Duration::from_millis(20)) {
                Ok(chunk) if !chunk.is_empty() => self.buf.extend(chunk),
                Ok(_) | Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => return Ok(0),
            }
        }
        let n = out.len().min(self.buf.len());
        for slot in &mut out[..n] {
            *slot = self.buf.pop_front().unwrap_or(0);
        }
        Ok(n)
    }
}

fn killable_pipe_pair(killed: Arc<AtomicBool>) -> (KillablePipeWriter, KillablePipeReader) {
    let (tx, rx) = mpsc::channel();
    (
        KillablePipeWriter {
            tx: Some(tx),
            killed: Arc::clone(&killed),
        },
        KillablePipeReader {
            rx,
            buf: VecDeque::new(),
            killed,
        },
    )
}

fn literal_pin() -> BackendPin {
    BackendPin {
        identity: Literal.describe().identity,
        sha256: "d".repeat(64),
    }
}

pub(super) fn open_killable_literal(
    label: &str,
    backend: LiteralSession,
    ignore_interrupt: bool,
    grace: Duration,
) -> Result<(BackendReplEngine, Arc<AtomicBool>), String> {
    let mode = match backend.capability {
        SessionCapability::Live => "live",
        SessionCapability::Replay => "replay",
        SessionCapability::None => return Err("session unsupported".to_owned()),
    };
    let killed = Arc::new(AtomicBool::new(false));
    let dir = TempSessionDir::create(label)?;
    let work_dir = dir.path().to_path_buf();
    let (h2r_w, h2r_r) = killable_pipe_pair(Arc::clone(&killed));
    let (r2h_w, r2h_r) = killable_pipe_pair(Arc::clone(&killed));
    let cfg = RunnerConfig {
        mode: mode.to_owned(),
        protocol_version: PROTOCOL_VERSION,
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
    let engine = BackendReplEngine::open_with_runner(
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
    )?;
    Ok((engine, killed))
}

pub(super) fn eval_plain(engine: &mut dyn ReplEngine, input: &str) -> EngineResponse {
    engine.eval(input, Arc::new(AtomicBool::new(false)))
}

#[test]
fn wire_value_round_trips_with_printable_value_and_session_log_empty_check() {
    let log = SessionLog::default();
    assert!(log.is_empty());

    let sample = PrintableValue::Record {
        fields: vec![
            (
                "nums".to_owned(),
                PrintableValue::List {
                    items: vec![PrintableValue::Number("42".to_owned())],
                    truncated: 0,
                },
            ),
            ("ok".to_owned(), PrintableValue::Bool(true)),
            (
                "pair".to_owned(),
                PrintableValue::Tuple(vec![
                    PrintableValue::Unit,
                    PrintableValue::String("hi".to_owned()),
                ]),
            ),
        ],
        truncated: 0,
    };
    let wire: WireValue = printable_to_wire_value(&sample);
    assert_eq!(wire_value_to_printable(wire), sample);
}

#[cfg(feature = "vm")]
#[test]
#[allow(clippy::too_many_lines)]
fn restart_on_vm_restores_decls_and_plain_data_without_rerunning_effects_and_marks_non_data_lost() {
    let mut host = SwitchingReplEngine::new_vm(
        PrintOptions::plain(),
        Box::new(|name, _| Err(format!("unexpected backend `{name}`"))),
    );

    assert_eq!(
        eval_plain(&mut host, "import OrderedMap"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    assert_eq!(
        // `Ref` and `List` are modules of `std`, which a session without packages imports
        eval_plain(&mut host, "import Platform\nimport Ref\nimport List"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(&mut host, "let double = (* 2)"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(
            &mut host,
            "let! xs = task { Platform.stdout_line \"read-once\"; [1, 2, 3] }"
        ),
        EngineResponse::Output {
            stdout: "read-once\n".to_owned(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(&mut host, "let! r = Ref.make 10"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(
            &mut host,
            "let! f = task { Platform.stdout_line \"fn-once\"; fun n -> n + 1 }"
        ),
        EngineResponse::Output {
            stdout: "fn-once\n".to_owned(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(&mut host, "let read_r () = Ref.get r"),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    // Expression is logged but never replayed.
    assert_eq!(
        eval_plain(&mut host, "double 21"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );

    // Record `:t` for every name before `:restart`.
    let before_types: Vec<(&str, EngineResponse)> = ["double", "xs", "r", "f", "read_r"]
        .into_iter()
        .map(|name| (name, host.type_of(name)))
        .collect();

    // `:restart` must replay decls/imports, restore `xs` as a literal (zero effect re-runs),
    // and mark `r` and `f` lost.
    match host.restart() {
        EngineResponse::Output {
            stdout,
            result: Some(summary),
        } => {
            assert!(
                stdout.is_empty(),
                "no effectful phrase may run during :restart, got stdout: {stdout:?}"
            );
            assert!(
                summary.contains("restarted vm")
                    && summary.contains("restored 3 declarations, 1 value")
                    && summary.contains("lost: f, r"),
                "unexpected :restart summary: {summary}"
            );
        }
        other => panic!("expected Output from :restart, got {other:?}"),
    }

    // `:t` is unchanged for EVERY name including lost bindings and tainted declarations.
    for (name, before) in &before_types {
        assert_eq!(
            host.type_of(name),
            *before,
            "`:t {name}` changed across :restart"
        );
    }

    // Restored declaration and plain-data `let!` work without re-running effects.
    assert_eq!(
        eval_plain(&mut host, "List.map double xs"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("[2, 4, 6] : List Int".to_owned()),
        }
    );

    // Using lost binding `r` fails with `:rerun 5` hint; `f` fails with `:rerun 6`.
    match eval_plain(&mut host, "Ref.get r") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("`r`") && message.contains(":rerun 5"),
                "expected :rerun 5 hint for lost `r`, got: {message}"
            );
        }
        other => panic!("expected error using lost `r`, got {other:?}"),
    }
    match eval_plain(&mut host, "f 1") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("`f`") && message.contains(":rerun 6"),
                "expected :rerun 6 hint for lost `f`, got: {message}"
            );
        }
        other => panic!("expected error using lost `f`, got {other:?}"),
    }

    // Using tainted declaration `read_r` also reports `:rerun 5`.
    match eval_plain(&mut host, "read_r ()") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("read_r") && message.contains(":rerun 5"),
                "expected :rerun 5 hint for tainted `read_r`, got: {message}"
            );
        }
        other => panic!("expected error using tainted `read_r`, got {other:?}"),
    }

    // Running `:rerun 5` recreates `r` and makes `Ref.get r` succeed again!
    assert_eq!(
        host.rerun(5, Arc::new(AtomicBool::new(false))),
        EngineResponse::Output {
            stdout: String::new(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(&mut host, "Ref.get r"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("10 : Int".to_owned()),
        }
    );

    host.shutdown().expect("shutdown");
}

#[cfg(feature = "vm")]
#[test]
fn switch_vm_to_literal_live_and_back_preserves_decls_plain_data_and_types_with_zero_effect_reruns()
{
    let resolver = Box::new(|name: &str, _opts: PrintOptions| match name {
        "literal-live" => open_killable_literal(
            "switch-live",
            LiteralSession::live(),
            false,
            DEFAULT_INTERRUPT_GRACE,
        )
        .map(|(engine, _)| Box::new(engine)),
        other => Err(format!("unknown backend `{other}`")),
    });
    let mut host = SwitchingReplEngine::new_vm(PrintOptions::plain(), resolver);

    assert!(matches!(
        eval_plain(&mut host, "import Platform\nlet inc = (+ 1)"),
        EngineResponse::Output { .. }
    ));
    assert_eq!(
        eval_plain(
            &mut host,
            "let! n = task { Platform.stdout_line \"once-switch\"; 41 }"
        ),
        EngineResponse::Output {
            stdout: "once-switch\n".to_owned(),
            result: None,
        }
    );
    assert_eq!(
        eval_plain(
            &mut host,
            "let! f = task { Platform.stdout_line \"fn-switch\"; fun x -> x + 2 }"
        ),
        EngineResponse::Output {
            stdout: "fn-switch\n".to_owned(),
            result: None,
        }
    );

    let inc_ty = host.type_of("inc");
    let n_ty = host.type_of("n");
    let f_ty = host.type_of("f");

    // Switch VM -> literal-live.
    match host.switch_backend("literal-live") {
        EngineResponse::Output {
            stdout,
            result: Some(summary),
        } => {
            assert!(stdout.is_empty(), "effects must not re-run: {stdout:?}");
            assert!(
                summary.contains("switched backend to literal-live (live)")
                    && summary.contains("restored 1 declaration, 1 value")
                    && summary.contains("lost: f"),
                "unexpected switch summary: {summary}"
            );
        }
        other => panic!("expected Output on switch, got {other:?}"),
    }

    assert_eq!(host.type_of("inc"), inc_ty);
    assert_eq!(host.type_of("n"), n_ty);
    assert_eq!(host.type_of("f"), f_ty);
    assert_eq!(
        eval_plain(&mut host, "inc n"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );
    match eval_plain(&mut host, "f 1") {
        EngineResponse::Error { message, .. } => {
            assert!(
                message.contains("`f`") && message.contains(":rerun 3"),
                "expected :rerun 3 hint on switched backend, got: {message}"
            );
        }
        other => panic!("expected error using lost `f`, got {other:?}"),
    }

    // Switch literal-live -> VM: plain-data `n` STILL restores without re-running effects!
    match host.switch_backend("vm") {
        EngineResponse::Output {
            stdout,
            result: Some(summary),
        } => {
            assert!(stdout.is_empty(), "effects must not re-run: {stdout:?}");
            assert!(
                summary.contains("switched backend to vm")
                    && summary.contains("restored 1 declaration, 1 value")
                    && summary.contains("lost: f"),
                "unexpected switch-back summary: {summary}"
            );
        }
        other => panic!("expected Output on switch back to vm, got {other:?}"),
    }
    assert_eq!(
        eval_plain(&mut host, "inc n"),
        EngineResponse::Output {
            stdout: String::new(),
            result: Some("42 : Int".to_owned()),
        }
    );

    // `:backend` lists engines, modes, versions, and marks `* vm`.
    let listing = host.list_backends();
    assert!(
        listing.contains("* vm") && listing.contains("live"),
        "expected `* vm` with mode in `:backend` listing:\n{listing}"
    );
    host.shutdown().expect("shutdown");
}

#[test]
fn cached_let_bang_binder_fields_preserve_display_type_and_wire_value() {
    let mut log = SessionLog::default();
    let id = log.record(super::recovery::CommittedPhrase {
        kind: SessionPhraseKind::LetBang,
        source: "let! x = task { 42 }".to_owned(),
        let_bang_binders: vec![super::recovery::CachedLetBangBinder {
            name: "x".to_owned(),
            display_type: "Int".to_owned(),
            wire_value: Some(WireValue::Number {
                text: "42".to_owned(),
            }),
            literal_decl: Ok("let x = 42".to_owned()),
        }],
    });
    let entry = log.get(id).expect("entry");
    assert_eq!(entry.let_bang_binders[0].display_type, "Int");
    assert_eq!(
        entry.let_bang_binders[0].wire_value,
        Some(WireValue::Number {
            text: "42".to_owned(),
        })
    );
}
