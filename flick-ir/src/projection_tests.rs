//! Projection summaries: which lambdas are projections, and the summary
//! surviving both wire forms beside the module's other exports.

#[cfg(any(feature = "json", feature = "cbor"))]
use std::collections::BTreeMap;

use super::{PROJECTION_DEPTH, PROJECTION_VERSION, Projection, projection_path};
#[cfg(any(feature = "json", feature = "cbor"))]
use crate::{Exported, Exports, Initialization, Module, Program, RecordField};
use crate::{Expr, ExprKind, FileId, IrType, Param, Pat, Span, Stage, TypeRef};

fn span() -> Span {
    Span::new(FileId::new(0), 0, 1)
}

fn named(name: &str) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "App".to_owned(),
        name: name.to_owned(),
        args: Vec::new(),
    })
}

/// `fun r -> r.l₁.….lₙ` for `labels`, the parameter of `stage`.
fn reads(labels: &[&str], stage: Stage) -> Expr {
    let mut body = Expr::new(ExprKind::Local("r".to_owned()), span());
    for label in labels {
        body = Expr::new(ExprKind::Field(Box::new(body), (*label).into()), span());
    }
    body.ty = Some(named("String"));
    let param = Param {
        pat: Pat::Bind("r".to_owned()),
        stage,
        ty: Some(named("User")),
        binder_types: Vec::new(),
    };
    Expr::new(
        ExprKind::Lambda {
            params: vec![param],
            body: Box::new(body),
        },
        span(),
    )
}

fn path_of(lambda: &Expr) -> Option<Vec<String>> {
    let ExprKind::Lambda { params, body } = &lambda.kind else {
        unreachable!("a lambda")
    };
    projection_path(params, body)
}

#[test]
fn a_projection_reads_a_bounded_path_of_its_one_parameter() {
    assert_eq!(
        path_of(&reads(&["address", "city"], Stage::Pure)),
        Some(vec!["address".to_owned(), "city".to_owned()])
    );
    let deepest: Vec<&str> = ["a"; PROJECTION_DEPTH].to_vec();
    assert!(path_of(&reads(&deepest, Stage::Pure)).is_some());
    let deeper: Vec<&str> = ["a"; PROJECTION_DEPTH + 1].to_vec();
    assert_eq!(path_of(&reads(&deeper, Stage::Pure)), None);
    // the parameter alone reads nothing, and a runtime arrow is no projection
    assert_eq!(path_of(&reads(&[], Stage::Pure)), None);
    assert_eq!(path_of(&reads(&["a"], Stage::Runtime)), None);
}

#[test]
fn a_summary_carries_the_types_and_a_reader_takes_only_its_version() {
    let summary = Projection::of(&["a".to_owned()], &reads(&["address", "city"], Stage::Pure))
        .expect("a projection");
    assert_eq!(summary.version, PROJECTION_VERSION);
    assert_eq!(summary.type_params, ["a"]);
    assert_eq!(summary.param, Some(named("User")));
    assert_eq!(summary.result, Some(named("String")));
    assert!(summary.readable());
    let later = Projection {
        version: PROJECTION_VERSION + 1,
        ..summary.clone()
    };
    assert!(!later.readable());
    let literal = Expr::new(ExprKind::Local("r".to_owned()), span());
    assert_eq!(Projection::of(&[], &literal), None);
}

#[cfg(any(feature = "json", feature = "cbor"))]
fn module(exports: Exports) -> Module {
    Module {
        builtin: false,
        name: "App".to_owned(),
        items: Vec::new(),
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::default(),
        initialization: Initialization::default(),
        records: BTreeMap::default(),
        package: None,
        exports,
    }
}

#[cfg(any(feature = "json", feature = "cbor"))]
fn program_with_projection() -> Program {
    let summary = Projection::of(&[], &reads(&["name"], Stage::Pure)).expect("a projection");
    let exports = Exports {
        values: vec![
            Exported {
                name: "name_of".to_owned(),
                sync: None,
                projection: Some(summary),
                ownership: None,
            },
            Exported {
                name: "plain".to_owned(),
                sync: None,
                projection: None,
                ownership: None,
            },
        ],
        reexports: Vec::new(),
        host: Vec::new(),
        ownership_evidence: Vec::new(),
        no_alloc: Vec::new(),
    };
    Program::new("flick test", vec![module(exports)], Vec::new(), &|_| {
        "file.fl".to_owned()
    })
}

#[cfg(feature = "json")]
#[test]
fn summary_round_trips_in_json_and_absent_summary_reads_as_none() {
    let program = program_with_projection();
    let json = program.to_json();
    assert_eq!(Program::from_json(&json), Ok(program));
    let written: serde_json::Value = serde_json::from_str(&json).expect("JSON");
    assert_eq!(
        written["modules"][0]["exports"]["values"][1],
        serde_json::json!({ "name": "plain", "sync": null })
    );
    let old = serde_json::json!({ "name": "plain", "sync": null });
    let read: Exported = serde_json::from_value(old).expect("an export without a summary");
    assert_eq!(read.projection, None);
}

#[cfg(feature = "cbor")]
#[test]
fn summary_round_trips_in_cbor() {
    let program = program_with_projection();
    assert_eq!(Program::from_cbor(&program.to_cbor()), Ok(program));
}

#[cfg(any(feature = "json", feature = "cbor"))]
fn specialized_field() -> RecordField {
    RecordField {
        label: "x".into(),
        slot: Some(3),
    }
}

#[cfg(feature = "json")]
#[test]
fn a_specialized_field_encodes_as_its_label_in_json() {
    let field = specialized_field();
    assert_eq!(
        serde_json::to_value(&field).expect("serialize field"),
        serde_json::json!("x")
    );
    let plain: RecordField = serde_json::from_str("\"x\"").expect("read portable label");
    assert_eq!(plain.label, "x");
    assert_eq!(plain.slot, None);
}

#[cfg(feature = "cbor")]
#[test]
fn a_specialized_field_encodes_as_its_label_in_cbor() {
    let field = specialized_field();
    let mut bytes = vec![];
    ciborium::into_writer(&field, &mut bytes).expect("serialize field as CBOR");
    let label: String = ciborium::from_reader(bytes.as_slice()).expect("read CBOR as a label");
    assert_eq!(label, "x");
    let decoded: RecordField =
        ciborium::from_reader(bytes.as_slice()).expect("read CBOR as a field");
    assert_eq!(decoded.label, "x");
    assert_eq!(decoded.slot, None);
}

#[test]
fn slots_follow_utf16_order_even_for_an_unsorted_input_row() {
    let row = IrType::Record {
        fields: ["\u{e000}", "a", "\u{10000}"]
            .map(|label| (label.into(), named("Int")))
            .to_vec(),
        tail: None,
    };
    assert_eq!(row.record_field_slot("a"), Some(0));
    assert_eq!(row.record_field_slot("\u{10000}"), Some(1));
    assert_eq!(row.record_field_slot("\u{e000}"), Some(2));
    assert_eq!(row.record_field_slot("absent"), None);
}
