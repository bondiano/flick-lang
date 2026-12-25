//! Real WASM component host tests for `flick:backend/session@0.1.0` on `flick_test_backend.wasm`.

use std::collections::BTreeMap;

use flick_backend::host::Budget;
use flick_backend::session::protocol::PROTOCOL_VERSION;
use flick_backend::session::{
    BackendSession, PhraseKind, PhraseRequest, SessionCapability, SessionConfig, emit_phrase,
    open_session,
};
use flick_backend::{Environment, OptionValue, Profile};
use flick_ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module, Program, Span,
};

use super::fixture;

fn phrase_ir_cbor() -> Vec<u8> {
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
                body: Expr::new(ExprKind::Lit(Lit::Int(99)), span),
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
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn wasm_component_exports_optional_session_and_enforces_determinism() {
    let (backend, request) = fixture(Budget::default());
    assert_eq!(backend.session_capability(), SessionCapability::Live);

    let config = SessionConfig {
        backend: request.backend.clone(),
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
    let (cap, plan) = open_session(&backend, &config).expect("open wasm session");
    assert_eq!(cap, SessionCapability::Live);
    assert_eq!(plan.command, "flick-literal-runner");
    assert_eq!(plan.protocol_version, PROTOCOL_VERSION);

    let phrase_req = PhraseRequest {
        backend: request.backend.clone(),
        phrase_id: 1,
        module: "Repl.P1".into(),
        kind: PhraseKind::Expression,
        entry: Some("it".into()),
        is_task: false,
        show_entry: None,
        exports: vec!["it".into()],
        program: phrase_ir_cbor(),
        prior_phrases: Vec::new(),
        options: Vec::new(),
    };
    let out1 = emit_phrase(&backend, &phrase_req, true).expect("live wasm emit-phrase");
    let out2 = emit_phrase(&backend, &phrase_req, true).expect("live wasm emit-phrase repeat");
    assert_eq!(out1, out2);

    let mut replay_req = phrase_req.clone();
    replay_req.options = vec![OptionValue {
        key: "session.mode".into(),
        value: "replay".into(),
    }];
    let replay_out = emit_phrase(&backend, &replay_req, true).expect("replay wasm emit-phrase");
    assert!(replay_out.entry_artifact.starts_with("replay/"));

    // Fresh Wasmtime store instantiation prevents guest static counters from persisting across calls.
    let mut stateful_req = phrase_req;
    stateful_req.options = vec![OptionValue {
        key: "session.unstable".into(),
        value: "true".into(),
    }];
    let s1 =
        emit_phrase(&backend, &stateful_req, true).expect("fresh guest state is deterministic");
    let s2 = emit_phrase(&backend, &stateful_req, true).expect("second call also fresh");
    assert_eq!(s1, s2);
}
