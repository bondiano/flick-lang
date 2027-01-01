use std::collections::BTreeMap;
use std::str;

use flick_backend::session::protocol::{PROTOCOL_VERSION, ValueShape, WireValue};
use flick_backend::session::{
    BackendSession, PhraseKind, PhraseRequest, PriorPhrase, SessionCapability, SessionConfig,
};
use flick_backend::{Backend, BackendPin, Environment, OptionValue, Profile};
use flick_ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module, Program, Span,
};

use super::{Go, PhraseManifest, PriorPhraseMeta};

fn go_pin() -> BackendPin {
    BackendPin {
        identity: Go.describe().identity,
        sha256: "a".repeat(64),
    }
}

fn zero_span() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn dummy_expr(kind: ExprKind) -> Expr {
    Expr {
        kind,
        ty: None,
        span: zero_span(),
    }
}

pub(in crate::component) fn int_lit(n: i32) -> Expr {
    dummy_expr(ExprKind::Lit(Lit::Int(n)))
}

pub(in crate::component) fn value_item(name: &str, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.to_owned(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body,
        },
        span: zero_span(),
    }
}

pub(in crate::component) fn global_expr(module: &str, name: &str) -> Expr {
    dummy_expr(ExprKind::Global {
        module: module.to_owned(),
        name: name.to_owned(),
        type_args: Vec::new(),
    })
}

pub(in crate::component) fn sample_module(name: &str, items: Vec<Item>) -> Module {
    Module {
        builtin: false,
        name: name.to_owned(),
        package: None,
        items,
        types: Vec::new(),
        records: BTreeMap::new(),
        labels: BTreeMap::new(),
        preambles: Vec::new(),
        exports: Exports::default(),
        initialization: Initialization::default(),
    }
}

fn encode_meta(meta: &PriorPhraseMeta) -> Vec<u8> {
    let mut bytes = Vec::new();
    ciborium::into_writer(meta, &mut bytes).expect("encode meta");
    bytes
}

#[test]
fn go_reports_replay_capability_and_opens_bootstrap_plan() {
    assert_eq!(Go.session_capability(), SessionCapability::Replay);
    let config = SessionConfig {
        backend: go_pin(),
        environment: Environment {
            backend: "go".into(),
            platform: "native".into(),
        },
        tags: vec!["go".into()],
        profile: Profile::Debug,
        options: vec![OptionValue {
            key: "session.go".into(),
            value: "/usr/local/bin/go".into(),
        }],
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        protocol_version: PROTOCOL_VERSION,
    };
    let plan = Go.session_open(&config).expect("session_open");
    assert_eq!(plan.command, "/usr/local/bin/go");
    assert_eq!(plan.args, vec!["run", "-C", "runner", "."]);
    assert_eq!(plan.protocol_version, PROTOCOL_VERSION);
    assert!(plan.bootstrap.iter().any(|a| a.path == "runner/main.go"));
    assert!(plan.bootstrap.iter().any(|a| a.path == "runner/cbor.go"));
    assert!(plan.bootstrap.iter().any(|a| a.path == "runner/build.go"));
    assert!(plan.bootstrap.iter().any(|a| a.path == "prog/go.mod"));
    assert!(plan.bootstrap.iter().any(|a| a.path == "prog/repl_wire.go"));
    assert!(
        plan.bootstrap
            .iter()
            .any(|a| a.path == "prog/flickrt/repl.go")
    );
}

#[test]
fn emit_phrase_is_deterministic_and_skips_unchanged_cached_prefix() {
    let p1 = sample_module("Repl.P1", vec![value_item("x", int_lit(10))]);
    let prog1 = Program::new("test", vec![p1.clone()], Vec::new(), &|_| {
        "<repl:1>".to_owned()
    });
    let req1 = PhraseRequest {
        backend: go_pin(),
        phrase_id: 1,
        module: "Repl.P1".into(),
        kind: PhraseKind::Declaration,
        entry: None,
        is_task: false,
        show_entry: None,
        exports: vec!["x".into()],
        program: prog1.to_cbor(),
        prior_phrases: Vec::new(),
        options: Vec::new(),
    };
    let first_out = Go.session_emit_phrase(&req1).expect("emit p1");
    let second_out = Go.session_emit_phrase(&req1).expect("emit p1 again");
    assert_eq!(
        first_out, second_out,
        "emit_phrase must be byte-for-byte deterministic"
    );
    assert!(
        first_out
            .artifacts
            .iter()
            .any(|a| a.path == "prog/m_Repl_P1.go")
    );

    let manifest1_art = first_out
        .artifacts
        .iter()
        .find(|a| a.path == first_out.entry_artifact)
        .expect("manifest 1");
    let manifest1: PhraseManifest =
        serde_json::from_slice(&manifest1_art.bytes).expect("parse manifest 1");
    let p1_cache = manifest1
        .phrase_caches
        .get("Repl.P1")
        .expect("p1 cache")
        .clone();
    assert!(!p1_cache.skipped);
    assert!(!p1_cache.has_type_shapes);

    let p2 = sample_module(
        "Repl.P2",
        vec![value_item("it", global_expr("Repl.P1", "x"))],
    );
    let prog2 = Program::new("test", vec![p1, p2], Vec::new(), &|_| "<repl:2>".to_owned());
    let req2 = PhraseRequest {
        backend: go_pin(),
        phrase_id: 2,
        module: "Repl.P2".into(),
        kind: PhraseKind::Expression,
        entry: Some("it".into()),
        is_task: false,
        show_entry: None,
        exports: vec!["it".into()],
        program: prog2.to_cbor(),
        prior_phrases: vec![PriorPhrase {
            id: 1,
            module: "Repl.P1".into(),
            exports: vec!["x".into()],
            artifact_path: Some(first_out.entry_artifact),
            interface: encode_meta(&PriorPhraseMeta {
                kind: "declaration".into(),
                plugin_cache: Some(p1_cache),
                ..PriorPhraseMeta::default()
            }),
        }],
        options: Vec::new(),
    };
    let out2 = Go.session_emit_phrase(&req2).expect("emit p2");
    assert!(
        !out2.artifacts.iter().any(|a| a.path == "prog/m_Repl_P1.go"),
        "unchanged cached prefix m_Repl_P1.go must not be regenerated"
    );
    assert!(out2.artifacts.iter().any(|a| a.path == "prog/m_Repl_P2.go"));
    let manifest2_art = out2
        .artifacts
        .iter()
        .find(|a| a.path == out2.entry_artifact)
        .expect("manifest 2");
    let manifest2: PhraseManifest =
        serde_json::from_slice(&manifest2_art.bytes).expect("parse manifest 2");
    assert!(manifest2.active_files.iter().any(|f| f == "m_Repl_P1.go"));
    assert!(
        manifest2
            .phrase_caches
            .get("Repl.P1")
            .is_some_and(|c| c.skipped),
        "expected Repl.P1 to report skipped=true on unchanged prefix"
    );
}

#[test]
fn cached_let_bang_embeds_literal_and_omits_rhs() {
    let p1 = sample_module(
        "Repl.P1",
        vec![
            value_item("__repl_let_bang_unwrap", int_lit(0)),
            value_item(
                "__repl_let_bang_rhs",
                dummy_expr(ExprKind::Lit(Lit::String("SHOULD_NOT_RUN".into()))),
            ),
            value_item("__repl_let_bang_val", int_lit(0)),
            value_item("n", global_expr("Repl.P1", "__repl_let_bang_val")),
        ],
    );
    let p2 = sample_module(
        "Repl.P2",
        vec![value_item("it", global_expr("Repl.P1", "n"))],
    );
    let prog = Program::new("test", vec![p1, p2], Vec::new(), &|_| "<repl:2>".to_owned());
    let req = PhraseRequest {
        backend: go_pin(),
        phrase_id: 2,
        module: "Repl.P2".into(),
        kind: PhraseKind::Expression,
        entry: Some("it".into()),
        is_task: false,
        show_entry: None,
        exports: vec!["it".into()],
        program: prog.to_cbor(),
        prior_phrases: vec![PriorPhrase {
            id: 1,
            module: "Repl.P1".into(),
            exports: vec!["n".into()],
            artifact_path: None,
            interface: encode_meta(&PriorPhraseMeta {
                kind: "let_bang".into(),
                entry: Some("__repl_let_bang_rhs".into()),
                is_task: true,
                action: Some("let_bang".into()),
                cached_value: Some(WireValue::Number { text: "42".into() }),
                cached_shape: Some(ValueShape::Dynamic),
                rerun_let_bang: false,
                plugin_cache: None,
            }),
        }],
        options: Vec::new(),
    };
    let out = Go.session_emit_phrase(&req).expect("emit cached let!");
    let p1_go = out
        .artifacts
        .iter()
        .find(|a| a.path == "prog/m_Repl_P1.go")
        .expect("m_Repl_P1.go");
    let text = str::from_utf8(&p1_go.bytes).expect("utf8");
    assert!(
        text.contains("int32(42)"),
        "expected embedded int32(42) literal in m_Repl_P1.go:\n{text}"
    );
    assert!(
        !text.contains("SHOULD_NOT_RUN"),
        "cached let! RHS must not be emitted when literal is embedded:\n{text}"
    );
}
