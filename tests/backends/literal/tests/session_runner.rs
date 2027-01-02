//! Subprocess integration tests for `flick-literal-runner` speaking the
//! versioned framed CBOR stdio protocol over real OS pipes.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process::{self, Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use flick_backend::session::protocol::{
    EvalResult, HostMessage, PROTOCOL_VERSION, RunnerMessage, WireValue, check_protocol_version,
    read_frame, write_frame,
};
use flick_backend::session::{
    BackendSession, PhraseKind, PhraseRequest, SessionCapability, SessionConfig, open_session,
};
use flick_backend::{Backend, BackendPin, Environment, OptionValue, Profile};
use flick_ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module, Param, Pat,
    Program, Span, Stage,
};
use flick_test_backend::Literal;
use flick_test_backend::session::LiteralSession;

fn runner_bin() -> &'static str {
    env!("CARGO_BIN_EXE_flick-literal-runner")
}

fn literal_pin() -> BackendPin {
    BackendPin {
        identity: Literal.describe().identity,
        sha256: "b".repeat(64),
    }
}

fn scope_loop_program_cbor() -> Vec<u8> {
    let span = Span::new(FileId::new(0), 0, 0);
    let add_fin = Expr::new(
        ExprKind::App {
            func: Box::new(Expr::new(
                ExprKind::Global {
                    module: "Scope".into(),
                    name: "add_finalizer".into(),
                    type_args: Vec::new(),
                },
                span,
            )),
            arg: Box::new(Expr::new(
                ExprKind::Task(Box::new(Expr::new(
                    ExprKind::App {
                        func: Box::new(Expr::new(
                            ExprKind::Global {
                                module: "Platform".into(),
                                name: "stdout_line".into(),
                                type_args: Vec::new(),
                            },
                            span,
                        )),
                        arg: Box::new(Expr::new(
                            ExprKind::Lit(Lit::String("finalizer ran".into())),
                            span,
                        )),
                        stage: Stage::Runtime,
                        arg_first: false,
                    },
                    span,
                ))),
                span,
            )),
            stage: Stage::Runtime,
            arg_first: false,
        },
        span,
    );
    let infinite = Expr::new(
        ExprKind::Loop {
            condition: Box::new(Expr::new(ExprKind::Lit(Lit::Bool(true)), span)),
            body: Box::new(Expr::new(ExprKind::Lit(Lit::Unit), span)),
        },
        span,
    );
    let body = Expr::new(
        ExprKind::App {
            func: Box::new(Expr::new(
                ExprKind::Global {
                    module: "Scope".into(),
                    name: "run".into(),
                    type_args: Vec::new(),
                },
                span,
            )),
            arg: Box::new(Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Wild,
                        stage: Stage::Runtime,
                        ty: None,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(Expr::new(
                        ExprKind::Block(vec![flick_ir::Stmt::Expr(add_fin)], Box::new(infinite)),
                        span,
                    )),
                },
                span,
            )),
            stage: Stage::Runtime,
            arg_first: false,
        },
        span,
    );
    let module = Module {
        builtin: false,
        name: "Repl.P1".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "it".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                optimize: None,
                body: Expr::new(ExprKind::Task(Box::new(body)), span),
            },
            span,
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    };
    Program::new("flick test", vec![module], Vec::new(), &|_| "repl:1".into()).to_cbor()
}

#[test]
fn subprocess_handshake_ping_and_protocol_version_mismatch() {
    let mut child = Command::new(runner_bin())
        .args(["--mode", "live", "--protocol-version", "42"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn flick-literal-runner");
    let mut stdin = child.stdin.take().expect("stdin");
    let mut stdout = child.stdout.take().expect("stdout");

    write_frame(
        &mut stdin,
        &HostMessage::Hello {
            protocol_version: PROTOCOL_VERSION,
            mode: "live".into(),
        },
    )
    .expect("send hello");
    let reply: RunnerMessage = read_frame(&mut stdout).expect("read ready");
    let RunnerMessage::Ready { protocol_version } = reply else {
        panic!("expected Ready, got {reply:?}");
    };
    let err =
        check_protocol_version(PROTOCOL_VERSION, protocol_version).expect_err("expected mismatch");
    let text = err.to_string();
    assert!(
        text.contains("host version 1") && text.contains("runner version 42"),
        "{text}"
    );

    let _ = write_frame(&mut stdin, &HostMessage::Shutdown);
    drop(stdin);
    assert!(child.wait().expect("wait").success());
}

#[test]
#[allow(clippy::too_many_lines)]
fn subprocess_interrupt_finalizes_scope_and_keeps_runner_alive() {
    let dir = env::temp_dir().join(format!("flick-lit-subproc-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");

    let config = SessionConfig {
        backend: literal_pin(),
        environment: Environment {
            backend: "js".into(),
            platform: "node".into(),
        },
        tags: Vec::new(),
        profile: Profile::Debug,
        options: vec![OptionValue {
            key: "session.runner".into(),
            value: runner_bin().into(),
        }],
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        protocol_version: PROTOCOL_VERSION,
    };
    let (cap, plan) = open_session(&LiteralSession::live(), &config).expect("open plan");
    assert_eq!(cap, SessionCapability::Live);

    let phrase_out = LiteralSession::live()
        .session_emit_phrase(&PhraseRequest {
            backend: literal_pin(),
            phrase_id: 1,
            module: "Repl.P1".into(),
            kind: PhraseKind::Expression,
            entry: Some("it".into()),
            is_task: true,
            show_entry: None,
            exports: vec!["it".into()],
            program: scope_loop_program_cbor(),
            prior_phrases: Vec::new(),
            options: Vec::new(),
        })
        .expect("emit phrase");
    for art in &phrase_out.artifacts {
        let target = dir.join(&art.path);
        fs::create_dir_all(target.parent().expect("parent")).expect("mkdir");
        fs::write(target, &art.bytes).expect("write artifact");
    }

    let mut child = Command::new(&plan.command)
        .args(&plan.args)
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn runner");
    let mut stdin = child.stdin.take().expect("stdin");
    let mut stdout = child.stdout.take().expect("stdout");

    write_frame(
        &mut stdin,
        &HostMessage::Hello {
            protocol_version: PROTOCOL_VERSION,
            mode: "live".into(),
        },
    )
    .expect("hello");
    assert_eq!(
        read_frame::<_, RunnerMessage>(&mut stdout).expect("ready"),
        RunnerMessage::Ready {
            protocol_version: PROTOCOL_VERSION
        }
    );

    write_frame(
        &mut stdin,
        &HostMessage::Load {
            phrase_id: 1,
            module: "Repl.P1".into(),
            path: phrase_out.entry_artifact,
        },
    )
    .expect("load");
    assert_eq!(
        read_frame::<_, RunnerMessage>(&mut stdout).expect("loaded"),
        RunnerMessage::Loaded { phrase_id: 1 }
    );

    let (tx, rx) = mpsc::channel();
    let reader = thread::spawn(move || {
        let msg: RunnerMessage = read_frame(&mut stdout).expect("read interrupted");
        let _ = tx.send(msg);
        stdout
    });

    write_frame(
        &mut stdin,
        &HostMessage::Eval {
            phrase_id: 1,
            module: "Repl.P1".into(),
            entry: Some("it".into()),
            is_task: true,
            show_entry: None,
            expected_type: None,
            limits: None,
            action: None,
        },
    )
    .expect("eval");

    thread::sleep(Duration::from_millis(60));
    write_frame(&mut stdin, &HostMessage::Interrupt { phrase_id: Some(1) }).expect("interrupt");

    let interrupted = rx
        .recv_timeout(Duration::from_secs(3))
        .expect("receive interrupted");
    match interrupted {
        RunnerMessage::Interrupted {
            finalized, stdout, ..
        } => {
            assert!(finalized, "expected scope finalization flag true");
            assert_eq!(stdout, "finalizer ran\n");
        }
        other => panic!("expected Interrupted, got {other:?}"),
    }

    let mut stdout = reader.join().expect("join reader");
    write_frame(&mut stdin, &HostMessage::Ping { seq: 9 }).expect("ping");
    assert_eq!(
        read_frame::<_, RunnerMessage>(&mut stdout).expect("pong"),
        RunnerMessage::Pong { seq: 9 }
    );
    // Also verify a trivial value expression after interrupt works cleanly.
    let ok_span = Span::new(FileId::new(0), 0, 0);
    let ok_mod = Module {
        builtin: false,
        name: "Repl.P2".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "it".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                optimize: None,
                body: Expr::new(ExprKind::Lit(Lit::Int(7)), ok_span),
            },
            span: ok_span,
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    };
    let ok_cbor =
        Program::new("flick test", vec![ok_mod], Vec::new(), &|_| "repl:2".into()).to_cbor();
    let ok_out = LiteralSession::live()
        .session_emit_phrase(&PhraseRequest {
            backend: literal_pin(),
            phrase_id: 2,
            module: "Repl.P2".into(),
            kind: PhraseKind::Expression,
            entry: Some("it".into()),
            is_task: false,
            show_entry: None,
            exports: vec!["it".into()],
            program: ok_cbor,
            prior_phrases: Vec::new(),
            options: Vec::new(),
        })
        .expect("emit ok phrase");
    for art in &ok_out.artifacts {
        let target = dir.join(&art.path);
        fs::create_dir_all(target.parent().expect("parent")).expect("mkdir");
        fs::write(target, &art.bytes).expect("write ok artifact");
    }
    write_frame(
        &mut stdin,
        &HostMessage::Load {
            phrase_id: 2,
            module: "Repl.P2".into(),
            path: ok_out.entry_artifact,
        },
    )
    .expect("load 2");
    assert_eq!(
        read_frame::<_, RunnerMessage>(&mut stdout).expect("loaded 2"),
        RunnerMessage::Loaded { phrase_id: 2 }
    );
    write_frame(
        &mut stdin,
        &HostMessage::Eval {
            phrase_id: 2,
            module: "Repl.P2".into(),
            entry: Some("it".into()),
            is_task: false,
            show_entry: None,
            expected_type: None,
            limits: None,
            action: None,
        },
    )
    .expect("eval 2");
    let res = read_frame::<_, RunnerMessage>(&mut stdout).expect("result 2");
    assert!(matches!(
        res,
        RunnerMessage::Result {
            outcome: EvalResult::Value {
                value: WireValue::Number { ref text }
            },
            ..
        } if text == "7"
    ));

    write_frame(&mut stdin, &HostMessage::Shutdown).expect("shutdown");
    drop(stdin);
    assert!(child.wait().expect("wait").success());
    let _ = fs::remove_dir_all(&dir);
}
