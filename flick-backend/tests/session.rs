//! Unit and contract tests for `flick:backend/session@0.1.0` and its framed CBOR
//! stdio protocol, determinism gate, and dynamic host probing on shipped components.

#![cfg(feature = "host")]

use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use std::path::PathBuf;

use flick_backend::host::{Budget, WasmBackend, runtime};
use flick_backend::session::protocol::{
    EvalResult, HostMessage, PROTOCOL_VERSION, ProtocolError, RunnerMessage, TypeDescriptor,
    WirePrintLimits, WireValue, check_protocol_version, read_frame, write_frame,
};
use flick_backend::session::{
    BackendSession, PhraseKind, PhraseRequest, SessionCapability, SessionConfig, SessionOpenError,
    emit_phrase, open_session,
};
use flick_backend::{Backend, BackendPin, Environment, OptionValue, Profile, sha256};
use flick_ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module, Program, Span,
};
use flick_test_backend::session::LiteralSession;

fn sample_program_cbor() -> Vec<u8> {
    let span = Span::new(FileId::new(0), 0, 0);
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
                body: Expr::new(ExprKind::Lit(Lit::Int(42)), span),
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

fn literal_pin() -> BackendPin {
    BackendPin {
        identity: flick_test_backend::Literal.describe().identity,
        sha256: "a".repeat(64),
    }
}

fn sample_phrase_request(options: Vec<OptionValue>) -> PhraseRequest {
    PhraseRequest {
        backend: literal_pin(),
        phrase_id: 1,
        module: "Repl.P1".into(),
        kind: PhraseKind::Expression,
        entry: Some("it".into()),
        is_task: false,
        show_entry: None,
        exports: vec!["it".into()],
        program: sample_program_cbor(),
        prior_phrases: Vec::new(),
        options,
    }
}

#[test]
fn framed_cbor_protocol_round_trips_all_messages() {
    let host_messages = vec![
        HostMessage::Hello {
            protocol_version: PROTOCOL_VERSION,
            mode: "live".into(),
        },
        HostMessage::Load {
            phrase_id: 1,
            module: "Repl.P1".into(),
            path: "chunks/p1.cbor".into(),
        },
        HostMessage::Eval {
            phrase_id: 1,
            module: "Repl.P1".into(),
            entry: Some("it".into()),
            is_task: false,
            show_entry: None,
            expected_type: Some(TypeDescriptor {
                display: "Int".into(),
                opaque_name: None,
                is_function: false,
                error_display: None,
                shape: None,
            }),
            limits: Some(WirePrintLimits::default()),
            action: None,
        },
        HostMessage::Interrupt { phrase_id: Some(1) },
        HostMessage::Ping { seq: 7 },
        HostMessage::Shutdown,
    ];
    let mut buf = Vec::new();
    for msg in &host_messages {
        write_frame(&mut buf, msg).expect("write host frame");
    }
    let mut cursor = Cursor::new(buf);
    for expected in &host_messages {
        let decoded: HostMessage = read_frame(&mut cursor).expect("read host frame");
        assert_eq!(&decoded, expected);
    }
    assert!(matches!(
        read_frame::<_, HostMessage>(&mut cursor),
        Err(ProtocolError::Eof)
    ));

    let runner_messages = vec![
        RunnerMessage::Ready {
            protocol_version: PROTOCOL_VERSION,
        },
        RunnerMessage::Loaded { phrase_id: 1 },
        RunnerMessage::Result {
            phrase_id: 1,
            outcome: EvalResult::Value {
                value: WireValue::Tuple {
                    items: vec![
                        WireValue::Number { text: "42".into() },
                        WireValue::Function,
                        WireValue::Opaque {
                            type_name: "OrderedMap".into(),
                        },
                    ],
                },
            },
            stdout: "hi\n".into(),
            stderr: String::new(),
            elapsed_ms: 3,
            build_ms: Some(15),
            run_ms: Some(3),
        },
        RunnerMessage::Pong { seq: 7 },
        RunnerMessage::Interrupted {
            phrase_id: Some(1),
            finalized: true,
            stdout: "finalizer ran\n".into(),
            stderr: String::new(),
            elapsed_ms: 12,
        },
    ];
    let mut rbuf = Vec::new();
    for msg in &runner_messages {
        write_frame(&mut rbuf, msg).expect("write runner frame");
    }
    let mut rcursor = Cursor::new(rbuf);
    for expected in &runner_messages {
        let decoded: RunnerMessage = read_frame(&mut rcursor).expect("read runner frame");
        assert_eq!(&decoded, expected);
    }
}

#[test]
fn protocol_version_mismatch_names_both_host_and_runner_versions() {
    let err = check_protocol_version(1, 99).expect_err("version mismatch");
    let text = err.to_string();
    assert!(
        text.contains("host version 1"),
        "missing host version: {text}"
    );
    assert!(
        text.contains("runner version 99"),
        "missing runner version: {text}"
    );
}

#[test]
fn open_session_rejects_none_capability_and_plan_protocol_mismatch() {
    let config = SessionConfig {
        backend: literal_pin(),
        environment: Environment {
            backend: "js".into(),
            platform: "node".into(),
        },
        tags: Vec::new(),
        profile: Profile::Debug,
        options: Vec::new(),
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        protocol_version: PROTOCOL_VERSION,
    };

    let err = open_session(&LiteralSession::none(), &config).expect_err("none rejected");
    assert!(matches!(err, SessionOpenError::Unsupported { .. }));

    let mismatch_backend = LiteralSession {
        capability: SessionCapability::Live,
        unstable: false,
        protocol_version_override: Some(7),
    };
    let err = open_session(&mismatch_backend, &config).expect_err("mismatch rejected");
    let text = err.to_string();
    assert!(text.contains('1') && text.contains('7'), "{text}");
}

#[test]
fn emit_phrase_determinism_passes_for_stable_and_rejects_unstable() {
    let req = sample_phrase_request(Vec::new());
    let out1 = emit_phrase(&LiteralSession::live(), &req, true).expect("live deterministic");
    let out2 = emit_phrase(&LiteralSession::live(), &req, true).expect("live deterministic 2");
    assert_eq!(out1, out2);

    let replay_out = emit_phrase(&LiteralSession::replay(), &req, true).expect("replay stable");
    assert!(replay_out.entry_artifact.starts_with("replay/"));

    let unstable = LiteralSession {
        capability: SessionCapability::Live,
        unstable: true,
        protocol_version_override: None,
    };
    let err = emit_phrase(&unstable, &req, true).expect_err("unstable must fail");
    assert!(matches!(err, flick_backend::Failure::Unstable));
}

#[test]
fn shipped_components_report_expected_session_capabilities_and_still_load() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let engine = runtime::engine(None).expect("wasmtime engine");
    for (name, expected) in [
        ("js", SessionCapability::Live),
        ("go", SessionCapability::Replay),
    ] {
        let pkg_dir = repo.join("backends").join(name).join("package");
        let manifest_bytes = fs::read(pkg_dir.join("backend.json")).expect("backend.json");
        let pin: BackendPin = serde_json::from_slice(&manifest_bytes).expect("parse backend.json");
        let wasm = fs::read(pkg_dir.join("component.wasm")).expect("component.wasm");
        assert_eq!(sha256(&wasm), pin.sha256);
        let backend =
            WasmBackend::load(&engine, pin.clone(), &wasm, Budget::default()).expect("load wasm");
        assert_eq!(
            backend.session_capability(),
            expected,
            "shipped `{name}` component must report {expected:?}"
        );
        assert_eq!(backend.describe().identity, pin.identity);
    }
}
