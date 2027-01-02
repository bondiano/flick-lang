//! Unit tests for quantified dictionary evidence (`Dict::Lambda` / `Dict::Apply`)
//! and quantified `Type::Forall` semantic identity stability and discrimination.

use std::collections::BTreeMap;

use flick_ir::{Dict, Expr, ExprKind, FileId, Item, ItemKind, Span};

use super::{
    EvidenceScope, assert_evidence_round_trip, canonical_body, canonical_dict_evidence,
    std_provenance,
};
use crate::ir::identity::{NonCanonical, canonical_type};
use crate::types::{Atom, Binder, Elem, Elided, Kind, Ownership, Row, Type};

#[test]
fn quantified_lambda_alpha_invariance_and_abi_order_sensitivity() {
    let provenance = std_provenance(&[]);
    let scope_a = EvidenceScope::new().with_givens(["$both"]);
    let scope_b = EvidenceScope::new().with_givens(["right_qp_dict"]);

    let make_lam = |outer: &str, p0: &str, p1: &str, arg0: &str, arg1: &str| Dict::Lambda {
        params: vec![p0.into(), p1.into()],
        body: Box::new(Dict::Apply {
            func: Box::new(Dict::Super {
                dict: Box::new(Dict::Given(outer.into())),
                class: "R".into(),
            }),
            args: vec![Dict::Given(arg0.into()), Dict::Given(arg1.into())],
        }),
    };

    let id_a = canonical_dict_evidence(
        &make_lam("$both", "$q0", "$q1", "$q0", "$q1"),
        &scope_a,
        &provenance,
    )
    .expect("id_a");
    let id_b = canonical_dict_evidence(
        &make_lam("right_qp_dict", "p_dict", "q_dict", "p_dict", "q_dict"),
        &scope_b,
        &provenance,
    )
    .expect("id_b");
    let swapped = canonical_dict_evidence(
        &make_lam("$both", "$q0", "$q1", "$q1", "$q0"),
        &scope_a,
        &provenance,
    )
    .expect("swapped");

    assert_evidence_round_trip(&id_a);
    assert_evidence_round_trip(&swapped);
    assert_eq!(id_a.bytes(), id_b.bytes());
    assert_eq!(id_a.hash(), id_b.hash());
    assert_ne!(
        id_a.hash(),
        swapped.hash(),
        "swapping runtime argument ABI order must change EvidenceHash"
    );
}

#[test]
fn quantified_nested_lambda_shadowing_and_duplicate_param_rejection() {
    let provenance = std_provenance(&[]);
    let scope = EvidenceScope::new();

    // Inner binder shadows outer binder of the same name -> resolves to index 0.
    let shadowed = Dict::Lambda {
        params: vec!["$q0".into()],
        body: Box::new(Dict::Lambda {
            params: vec!["$q0".into()],
            body: Box::new(Dict::Given("$q0".into())),
        }),
    };
    let shadowed_alpha = Dict::Lambda {
        params: vec!["outer".into()],
        body: Box::new(Dict::Lambda {
            params: vec!["inner".into()],
            body: Box::new(Dict::Given("inner".into())),
        }),
    };
    let captures_outer = Dict::Lambda {
        params: vec!["outer".into()],
        body: Box::new(Dict::Lambda {
            params: vec!["inner".into()],
            body: Box::new(Dict::Given("outer".into())),
        }),
    };

    let ev_shadowed = canonical_dict_evidence(&shadowed, &scope, &provenance).expect("shadowed");
    let ev_alpha =
        canonical_dict_evidence(&shadowed_alpha, &scope, &provenance).expect("shadowed_alpha");
    let ev_outer =
        canonical_dict_evidence(&captures_outer, &scope, &provenance).expect("captures_outer");
    assert_evidence_round_trip(&ev_shadowed);
    assert_evidence_round_trip(&ev_outer);
    assert_eq!(ev_shadowed.bytes(), ev_alpha.bytes());
    assert_ne!(ev_shadowed.hash(), ev_outer.hash());

    // Duplicate or empty parameters within a single Lambda binder list are rejected.
    let dup = Dict::Lambda {
        params: vec!["$q0".into(), "$q0".into()],
        body: Box::new(Dict::Given("$q0".into())),
    };
    assert!(matches!(
        canonical_dict_evidence(&dup, &scope, &provenance),
        Err(NonCanonical::InvalidIdentity(_))
    ));
    let empty = Dict::Lambda {
        params: vec![String::new()],
        body: Box::new(Dict::Given(String::new())),
    };
    assert!(matches!(
        canonical_dict_evidence(&empty, &scope, &provenance),
        Err(NonCanonical::InvalidIdentity(_))
    ));

    // Executable body encoder enforces the exact same duplicate-param check.
    let origins = BTreeMap::from([("Prelude".to_owned(), "std".to_owned())]);
    let span = Span::new(FileId::new(0), 0, 0);
    let bad_item = Item {
        kind: ItemKind::Value {
            name: "bad".into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
            optimize: None,
            body: Expr::new(
                ExprKind::Method {
                    dict: dup,
                    name: "m".into(),
                    type_args: vec![],
                },
                span,
            ),
        },
        span,
    };
    assert!(
        canonical_body(&bad_item, &origins).is_none(),
        "duplicate lambda parameters in executable body must fail canonicalization"
    );
}

#[test]
fn quantified_diamond_paths_and_explicit_dicts_have_distinct_evidence_hashes() {
    let provenance = std_provenance(&[("App.Trans", "workspace:app")]);
    let scope = EvidenceScope::new()
        .with_givens(["$both", "$m"])
        .with_locals(["K"]);

    let left_path = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Super {
                dict: Box::new(Dict::Given("$both".into())),
                class: "LeftTrans".into(),
            }),
            class: "Monad".into(),
        }),
        args: vec![Dict::Given("$m".into())],
    };
    let right_path = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Super {
                dict: Box::new(Dict::Given("$both".into())),
                class: "RightTrans".into(),
            }),
            class: "Monad".into(),
        }),
        args: vec![Dict::Given("$m".into())],
    };
    let explicit_opened = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Opened {
                binder: "K".into(),
                field: "left".into(),
            }),
            class: "Monad".into(),
        }),
        args: vec![Dict::Given("$m".into())],
    };
    let explicit_value = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Value {
                module: "App.Trans".into(),
                name: "left_dict".into(),
            }),
            class: "Monad".into(),
        }),
        args: vec![Dict::Given("$m".into())],
    };

    let ev_left = canonical_dict_evidence(&left_path, &scope, &provenance).expect("left");
    let ev_right = canonical_dict_evidence(&right_path, &scope, &provenance).expect("right");
    let ev_opened = canonical_dict_evidence(&explicit_opened, &scope, &provenance).expect("opened");
    let ev_value = canonical_dict_evidence(&explicit_value, &scope, &provenance).expect("value");

    assert_ne!(ev_left.hash(), ev_right.hash());
    assert_ne!(ev_left.hash(), ev_opened.hash());
    assert_ne!(ev_opened.hash(), ev_value.hash());
}

#[test]
fn quantified_forall_type_identity_preserves_abi_kinds_ownership_and_captures() {
    let con = |name: &str| Type::con("App.C", name);
    let var = |name: &str| Type::Var(name.to_owned());

    let pq_a = Type::Forall {
        vars: vec![Binder::new("a".into(), Kind::Type)],
        constraints: vec![Type::app(con("P"), var("a")), Type::app(con("Q"), var("a"))],
        body: Box::new(Type::app(con("R"), Type::app(var("t"), var("a")))),
    };
    let pq_b = Type::Forall {
        vars: vec![Binder::new("b".into(), Kind::Type)],
        constraints: vec![Type::app(con("P"), var("b")), Type::app(con("Q"), var("b"))],
        body: Box::new(Type::app(con("R"), Type::app(var("t"), var("b")))),
    };
    let qp_b = Type::Forall {
        vars: vec![Binder::new("b".into(), Kind::Type)],
        constraints: vec![Type::app(con("Q"), var("b")), Type::app(con("P"), var("b"))],
        body: Box::new(Type::app(con("R"), Type::app(var("t"), var("b")))),
    };
    let pq_linear = Type::Forall {
        vars: vec![Binder::with_ownership(
            "a".into(),
            Kind::Type,
            Ownership::Linear,
        )],
        constraints: vec![Type::app(con("P"), var("a")), Type::app(con("Q"), var("a"))],
        body: Box::new(Type::app(con("R"), Type::app(var("t"), var("a")))),
    };
    let pq_unused = Type::Forall {
        vars: vec![
            Binder::new("a".into(), Kind::Type),
            Binder::new("u".into(), Kind::Type),
        ],
        constraints: vec![Type::app(con("P"), var("a")), Type::app(con("Q"), var("a"))],
        body: Box::new(Type::app(con("R"), Type::app(var("t"), var("a")))),
    };
    let pq_captured = Type::Forall {
        vars: vec![
            Binder::new("a".into(), Kind::Type),
            Binder::new("r".into(), Kind::Region),
        ],
        constraints: vec![Type::app(con("P"), var("a"))],
        body: Box::new(Type::app(
            con("R"),
            Type::Captured {
                ty: Box::new(var("a")),
                captures: Box::new(Type::Row(Row::closed(vec![(
                    Elem::Capture(Atom::Var("r".into())),
                    var("r"),
                )]))),
                value: false,
                elided: Elided(false),
            },
        )),
    };
    let pq_captured_renamed = Type::Forall {
        vars: vec![
            Binder::new("x".into(), Kind::Type),
            Binder::new("s".into(), Kind::Region),
        ],
        constraints: vec![Type::app(con("P"), var("x"))],
        body: Box::new(Type::app(
            con("R"),
            Type::Captured {
                ty: Box::new(var("x")),
                captures: Box::new(Type::Row(Row::closed(vec![(
                    Elem::Capture(Atom::Var("s".into())),
                    var("s"),
                )]))),
                value: false,
                elided: Elided(false),
            },
        )),
    };

    let h_pq_a = canonical_type(&pq_a).expect("pq_a");
    let h_pq_b = canonical_type(&pq_b).expect("pq_b");
    let h_qp_b = canonical_type(&qp_b).expect("qp_b");
    let h_linear = canonical_type(&pq_linear).expect("linear");
    let h_unused = canonical_type(&pq_unused).expect("unused");
    let h_cap_a = canonical_type(&pq_captured).expect("cap_a");
    let h_cap_b = canonical_type(&pq_captured_renamed).expect("cap_b");

    // Alpha-renaming preserves exact TypeHash.
    assert_eq!(h_pq_a.bytes(), h_pq_b.bytes());
    assert_eq!(h_cap_a.bytes(), h_cap_b.bytes());
    // Swapped dictionary ABI order, ownership, or unused binders MUST change TypeHash.
    assert_ne!(h_pq_a.hash(), h_qp_b.hash());
    assert_ne!(h_pq_a.hash(), h_linear.hash());
    assert_ne!(h_pq_a.hash(), h_unused.hash());
}

#[test]
fn malformed_quantified_evidence_frames_fail_safely() {
    use crate::ir::identity::{CanonicalEvidence, CborValue, DecodeLimits, encode_frame};

    let cases: [(&str, u8, CborValue); 5] = [
        (
            "unknown evidence node tag 12",
            1,
            CborValue::Array(vec![CborValue::Unsigned(12), CborValue::Unsigned(0)]),
        ),
        (
            "malformed Lambda arity type (text instead of unsigned)",
            1,
            CborValue::Array(vec![
                CborValue::Unsigned(10),
                CborValue::Text("one".into()),
                CborValue::Array(vec![CborValue::Unsigned(1), CborValue::Unsigned(0)]),
            ]),
        ),
        (
            "truncated Lambda node missing body",
            1,
            CborValue::Array(vec![CborValue::Unsigned(10), CborValue::Unsigned(1)]),
        ),
        (
            "malformed Apply args (unsigned instead of array)",
            1,
            CborValue::Array(vec![
                CborValue::Unsigned(11),
                CborValue::Array(vec![CborValue::Unsigned(1), CborValue::Unsigned(0)]),
                CborValue::Unsigned(1),
            ]),
        ),
        (
            "unsupported evidence schema version 2",
            2,
            CborValue::Array(vec![CborValue::Unsigned(1), CborValue::Unsigned(0)]),
        ),
    ];

    for (label, schema, payload) in cases {
        let frame = encode_frame("flick:evidence:v1", schema, &payload).expect("encode frame");
        assert!(
            CanonicalEvidence::decode(&frame, DecodeLimits::DEFAULT).is_err(),
            "{label} must be rejected cleanly"
        );
    }

    // Zero-arity Lambda is valid for premise-free quantified constraints (`forall a. C (f a)`).
    let zero_arity = encode_frame(
        "flick:evidence:v1",
        1,
        &CborValue::Array(vec![
            CborValue::Unsigned(10),
            CborValue::Unsigned(0),
            CborValue::Array(vec![CborValue::Unsigned(1), CborValue::Unsigned(0)]),
        ]),
    )
    .expect("encode zero-arity lambda");
    assert!(CanonicalEvidence::decode(&zero_arity, DecodeLimits::DEFAULT).is_ok());
}
